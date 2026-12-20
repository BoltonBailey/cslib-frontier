/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Determinant
public import CslibFrontier.Computability.Circuit.Arithmetic.PIT
public import CslibFrontier.Computability.Circuit.Arithmetic.SDIT
public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Endpoint
public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Circuit.Arithmetic.BalancedSum
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Polynomial-time reductions between Perfect Matching, `SDIT`, and `PIT`

This module connects general graph perfect matching
(`Cslib.Complexity.Graph.perfectMatchingProblem`), Symbolic Determinant Identity Testing
(`Cslib.Circuits.Arithmetic.SDIT` and `SDITSingular`, Edmonds' problem [Edmonds1967]), and general
rational Polynomial Identity Testing (`Cslib.Circuits.Arithmetic.PIT`) by explicit deterministic
polynomial-time many-one reductions:

1. **Division-free determinant compilation (`SDITSingular ≤_m^p PIT` and `PITInP → SDITInP`):**
   Given a `SymbolicLinearMatrix` `A` with unary dimension `A.dim` and sparse integer linear terms,
   `compileSDITCircuit A` deduplicates the formal variable indices occurring in `A.terms`, builds a
   balanced-addition linear-form circuit for the `A.dim × A.dim` matrix entries over `ℚ`, and
   composes it with an explicit constructive circuit `birdDetCircuit A.dim` executing Bird's
   division-free determinant recurrence [Bird2011]. Because `ℤ →+* ℚ` and the variable-index
   injection `Fin A.vars.length → ℕ` induce injective maps on `MvPolynomial`, the compiled circuit
   computes `0` if and only if `A.toMatrix.det = 0` (`compileSDITCircuit_mem_PIT_iff`). This yields
   `polyTimeReducible_SDITSingular_PIT` and `PITInP.sditInP` [KabanetsImpagliazzo2004].
2. **Tutte's symbolic matrix reduction (`Graph.perfectMatchingProblem ≤_m^p SDIT`):**
   `SymbolicLinearMatrix.ofGraph` maps any encoded `Graph` `G` in deterministic polynomial time to
   the skew-symmetric Tutte matrix on its deduplicated declared vertices `G.distinctVertices`,
   yielding `polyTimeReducible_perfectMatchingProblem_SDIT` [Tutte1947], [Lovasz1979] and, by
   composing complements with `polyTimeReducible_SDITSingular_PIT`,
   `polyTimeReducible_compl_perfectMatchingProblem_PIT`. Unconditional membership
   `Graph.perfectMatchingProblem ∈ P encGraph` already holds via
   `Cslib.Complexity.Graph.perfectMatchingProblem_mem_P` ([Edmonds1965],
   [KazdaKolmogorovRolinek2018]); Tutte and Bird provide the direct algebraic Karp-reduction chain
   into `SDIT` and `PIT`.

## Main definitions

* `Cslib.Circuits.Arithmetic.encRatArithCode`: binary encoding of raw rational arithmetic circuit
  codes.
* `Cslib.Circuits.Arithmetic.birdDetCircuit`: constructive rational arithmetic circuit on `n * n`
  inputs computing the generic `n × n` determinant via Bird's division-free recurrence [Bird2011].
* `Cslib.Circuits.Arithmetic.SymbolicLinearMatrix.vars`: deduplicated variable indices of a
  symbolic linear matrix.
* `Cslib.Circuits.Arithmetic.compileSDITCircuit`: polynomial-time compiler from
  `SymbolicLinearMatrix` to single-output rational arithmetic circuits.
* `Cslib.Circuits.Arithmetic.SymbolicLinearMatrix.ofGraph`: polynomial-time Tutte symbolic matrix
  of an encoded `Cslib.Complexity.Graph`.

## Main results

* `Cslib.Circuits.Arithmetic.polynomial_birdDetCircuit`,
  `Cslib.Circuits.Arithmetic.computableInPolyTime_code_birdDetCircuit`: formal polynomial semantics
  and polynomial-time code generation for `birdDetCircuit`.
* `Cslib.Circuits.Arithmetic.computableInPolyTime_compileSDITCircuit`,
  `Cslib.Circuits.Arithmetic.compileSDITCircuit_mem_PIT_iff`: efficiency and exactness of
  `compileSDITCircuit`.
* `Cslib.Circuits.Arithmetic.polyTimeReducible_SDITSingular_PIT`: `SDITSingular ≤_m^p PIT`.
* `Cslib.Circuits.Arithmetic.PITInP.sditInP`: `PIT ∈ P → SDIT ∈ P`.
* `Cslib.Circuits.Arithmetic.SymbolicLinearMatrix.computableInPolyTime_ofGraph`,
  `Cslib.Circuits.Arithmetic.SymbolicLinearMatrix.ofGraph_mem_SDIT_iff`: efficiency and exactness
  of Tutte's graph reduction.
* `Cslib.Circuits.Arithmetic.polyTimeReducible_perfectMatchingProblem_SDIT`,
  `Cslib.Circuits.Arithmetic.polyTimeReducible_compl_perfectMatchingProblem_PIT`: Karp reductions
  `Graph.perfectMatchingProblem ≤_m^p SDIT` and `Graph.perfectMatchingProblemᶜ ≤_m^p PIT`.

## References

* [R. S. Bird, *A simple division-free algorithm for computing determinants*][Bird2011]
* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [J. Edmonds, *Systems of distinct representatives and linear algebra*][Edmonds1967]
* [V. Kabanets, R. Impagliazzo, *Derandomizing polynomial identity tests means proving circuit
  lower bounds*][KabanetsImpagliazzo2004]
* [A. Kazda, V. Kolmogorov, M. Rolínek, *Even delta-matroids and the complexity of planar Boolean
  CSPs*][KazdaKolmogorovRolinek2018]
* [L. Lovász, *On determinants, matchings, and random algorithms*][Lovasz1979]
* [W. T. Tutte, *The factorization of linear graphs*][Tutte1947]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits Cslib.Complexity Cslib.Encoding MvPolynomial Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-- Binary encoding of raw rational arithmetic circuit codes: framed gate list (tagged `ArithOp ℚ`
operations over `encRat` with framed binary wire lists) followed by framed binary output wires. -/
abbrev encRatArithCode : (List (ArithOp ℚ × List ℕ) × List ℕ) ↪ List Bool :=
  Circuit.encCode (ArithOp.encoding encRat)

private abbrev encRatArithOp : ArithOp ℚ ↪ List Bool :=
  ArithOp.encoding encRat

@[fun_prop]
private theorem computableInPolyTime_arithOp_const :
    ComputableInPolyTime (ArithOp.const : ℚ → ArithOp ℚ) encRat encRatArithOp :=
  (sumInr encBool encRat).of_enc_eq fun _ => rfl

/-! ### Constructive Bird division-free determinant circuit -/

section BirdCircuit

/-- Gate count emitted per matrix entry in each stage of `birdDetCode`. -/
private abbrev birdEntrySize (n : ℕ) : ℕ := 3 * n + 3

/-- Starting wire index of entry `p` in stage `t` (`n > 0`). -/
private def birdEntryBase (n t p : ℕ) : ℕ :=
  n * n + 3 + (t * (n * n) + p) * birdEntrySize n

/-- Wire index holding entry `(i, j)` after `t` Bird stages (`t = 0` reads the row-major input wire
`j + n * i`, matching `finProdFinEquiv`). -/
private def birdStageWire (n t i j : ℕ) : ℕ :=
  match t with
  | 0 => j + n * i
  | s + 1 => birdEntryBase n s (j + n * i) + (3 * n + 2)

/-- Three accumulation gates for summand `r` of entry `p` (`i = p / n`, `j = p % n`) at stage `t`.
Note `finProdFinEquiv (i, j) = j + n * i`, so `p / n = i` and `p % n = j`. -/
private def birdStepGates (n t p r : ℕ) : List (ArithOp ℚ × List ℕ) :=
  let N := n * n
  let i := p / n
  let j := p % n
  let base := birdEntryBase n t p
  let dPrev := if r = 0 then N else base + 3 * (r - 1)
  let tPrev := if r = 0 then N else base + 3 * (r - 1) + 2
  let diagW := if i < r then birdStageWire n t r r else N
  let rowW := if i < r then birdStageWire n t i r else N
  [(ArithOp.add, [dPrev, diagW]),
   (ArithOp.mul, [rowW, birdStageWire n 0 r j]),
   (ArithOp.add, [tPrev, base + 3 * r + 1])]

/-- Prefix of `m` summand-triples for entry `p` at stage `t`. -/
private def birdAccumPrefix (n t p m : ℕ) : List (ArithOp ℚ × List ℕ) :=
  (List.range m).flatMap (birdStepGates n t p)

/-- Finishing gates `(-1) * D`, `((-1) * D) * A i j`, and `((-1) * D) * A i j + T` for entry `p` at
stage `t`. -/
private def birdFinishEntryGates (n t p : ℕ) : List (ArithOp ℚ × List ℕ) :=
  let N := n * n
  let i := p / n
  let j := p % n
  let base := birdEntryBase n t p
  [(ArithOp.mul, [N + 1, base + 3 * (n - 1)]),
   (ArithOp.mul, [base + 3 * n, birdStageWire n 0 i j]),
   (ArithOp.add, [base + 3 * n + 1, base + 3 * (n - 1) + 2])]

/-- Complete `3 * n + 3` gate block for entry `p` (`i = p / n`, `j = p % n`) at stage `t`. -/
private def birdEntryGates (n t p : ℕ) : List (ArithOp ℚ × List ℕ) :=
  birdAccumPrefix n t p n ++ birdFinishEntryGates n t p

/-- Prefix of `P` entries of stage `t`. -/
private def birdStagePrefix (n t P : ℕ) : List (ArithOp ℚ × List ℕ) :=
  (List.range P).flatMap (birdEntryGates n t)

/-- Prefix of `T` complete Bird stages. -/
private def birdStagesPrefix (n T : ℕ) : List (ArithOp ℚ × List ℕ) :=
  (List.range T).flatMap fun t => birdStagePrefix n t (n * n)

/-- Header constant gates `[0, -1, (-1)^(n - 1)]` for positive dimension `n = k + 1`. -/
private def birdHeaderGates (k : ℕ) : List (ArithOp ℚ × List ℕ) :=
  [(ArithOp.const 0, []),
   (ArithOp.const (-1), []),
   (ArithOp.const (if k % 2 = 0 then 1 else -1), [])]

/-- Raw circuit code computing the `n × n` Bird division-free determinant over `ℚ`. -/
private def birdDetCode (n : ℕ) : List (ArithOp ℚ × List ℕ) × List ℕ :=
  if n = 0 then
    ([(ArithOp.const 1, [])], [0])
  else
    let k := n - 1
    let N := n * n
    let finalWire := N + 3 + k * (N * birdEntrySize n)
    (birdHeaderGates k ++ birdStagesPrefix n k ++ [(ArithOp.mul, [N + 2, birdStageWire n k 0 0])],
     [finalWire])

private theorem length_birdAccumPrefix (n t p m : ℕ) :
    (birdAccumPrefix n t p m).length = 3 * m := by
  simp [birdAccumPrefix, List.length_flatMap, birdStepGates, List.map_const', Nat.mul_comm]

private theorem length_birdEntryGates (n t p : ℕ) :
    (birdEntryGates n t p).length = birdEntrySize n := by
  simp only [birdEntryGates, List.length_append, length_birdAccumPrefix, birdFinishEntryGates,
    List.length_cons, List.length_nil, birdEntrySize]

private theorem length_birdStagePrefix (n t P : ℕ) :
    (birdStagePrefix n t P).length = P * birdEntrySize n := by
  simp [birdStagePrefix, List.length_flatMap, length_birdEntryGates, List.map_const']

private theorem length_birdStagesPrefix (n T : ℕ) :
    (birdStagesPrefix n T).length = T * (n * n * birdEntrySize n) := by
  simp [birdStagesPrefix, List.length_flatMap, length_birdStagePrefix, List.map_const']

private theorem birdStageWire_lt_base {n i j : ℕ} (t' t p : ℕ) (ht : t' ≤ t)
    (hi : i < n) (hj : j < n) :
    birdStageWire n t' i j < birdEntryBase n t p := by
  have hprod : j + n * i < n * n := by nlinarith
  cases t' with
  | zero =>
    dsimp only [birdStageWire, birdEntryBase]
    omega
  | succ s =>
    dsimp only [birdStageWire, birdEntryBase, birdEntrySize]
    have hstep : s * (n * n) + (j + n * i) + 1 ≤ t * (n * n) + p := by nlinarith
    have := Nat.mul_le_mul_right (3 * n + 3) hstep
    nlinarith

private theorem pos_div_mod_of_lt_mul_self {p n : ℕ} (hp : p < n * n) :
    0 < n ∧ p / n < n ∧ p % n < n := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hp
  exact ⟨hn, Nat.div_lt_of_lt_mul (by nlinarith), Nat.mod_lt p hn⟩

private theorem isCodeFrom_cons_bin {n k a b : ℕ} {op : ArithOp ℚ}
    (hop : op = .add ∨ op = .mul) (ha : a < n + k) (hb : b < n + k)
    {gs : List (ArithOp ℚ × List ℕ)}
    (hgs : Program.IsCodeFrom (arithSignature ℚ) n (k + 1) gs) :
    Program.IsCodeFrom (arithSignature ℚ) n k ((op, [a, b]) :: gs) := by
  rcases hop with rfl | rfl <;> exact ⟨⟨rfl, by simp [ha, hb]⟩, hgs⟩

private theorem isCodeFrom_birdAccumPrefix {n t p m : ℕ} (hp : p < n * n) (hm : m ≤ n) :
    Program.IsCodeFrom (arithSignature ℚ) (n * n)
      (3 + (t * (n * n) + p) * birdEntrySize n) (birdAccumPrefix n t p m) := by
  obtain ⟨_, hi, hj⟩ := pos_div_mod_of_lt_mul_self hp
  induction m with
  | zero => exact Program.isCodeFrom_nil _
  | succ m ih =>
    have hm_lt : m < n := by omega
    rw [birdAccumPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      Program.isCodeFrom_append]
    refine ⟨ih (by omega), ?_⟩
    rw [← birdAccumPrefix, length_birdAccumPrefix]
    have hwire {u : ℕ} (hu : u < n) :
        (if p / n < m then birdStageWire n t u m else n * n) <
          n * n + (3 + (t * (n * n) + p) * birdEntrySize n + 3 * m) := by
      split_ifs
      · exact (birdStageWire_lt_base t t p le_rfl hu hm_lt).trans_le
          (by dsimp only [birdEntryBase]; omega)
      · omega
    exact isCodeFrom_cons_bin (Or.inl rfl)
      (by dsimp only [birdEntryBase]; split_ifs <;> omega) (hwire hm_lt)
      (isCodeFrom_cons_bin (Or.inr rfl) ((hwire hi).trans (by omega))
        ((birdStageWire_lt_base 0 t p (Nat.zero_le t) hm_lt hj).trans_le
          (by dsimp only [birdEntryBase]; omega))
        (isCodeFrom_cons_bin (Or.inl rfl)
          (by dsimp only [birdEntryBase]; split_ifs <;> omega)
          (by dsimp only [birdEntryBase]; omega) trivial))

private theorem isCodeFrom_birdEntryGates {n t p : ℕ} (hp : p < n * n) :
    Program.IsCodeFrom (arithSignature ℚ) (n * n)
      (3 + (t * (n * n) + p) * birdEntrySize n) (birdEntryGates n t p) := by
  obtain ⟨_, hi, hj⟩ := pos_div_mod_of_lt_mul_self hp
  have hij : p % n + n * (p / n) < n * n := by nlinarith
  rw [birdEntryGates, Program.isCodeFrom_append]
  refine ⟨isCodeFrom_birdAccumPrefix hp le_rfl, ?_⟩
  rw [length_birdAccumPrefix]
  dsimp only [birdFinishEntryGates, birdEntryBase, birdStageWire]
  exact isCodeFrom_cons_bin (Or.inr rfl) (by omega) (by omega)
    (isCodeFrom_cons_bin (Or.inr rfl) (by omega) (by omega)
      (isCodeFrom_cons_bin (Or.inl rfl) (by omega) (by omega) trivial))

private theorem isCodeFrom_birdStagePrefix {n t P : ℕ} (hP : P ≤ n * n) :
    Program.IsCodeFrom (arithSignature ℚ) (n * n)
      (3 + t * (n * n * birdEntrySize n)) (birdStagePrefix n t P) := by
  induction P with
  | zero => exact Program.isCodeFrom_nil _
  | succ P ih =>
    rw [birdStagePrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      Program.isCodeFrom_append]
    refine ⟨ih (by omega), ?_⟩
    rw [← birdStagePrefix, length_birdStagePrefix,
      show 3 + t * (n * n * birdEntrySize n) + P * birdEntrySize n =
        3 + (t * (n * n) + P) * birdEntrySize n by ring]
    exact isCodeFrom_birdEntryGates (by omega)

private theorem isCodeFrom_birdStagesPrefix (n T : ℕ) :
    Program.IsCodeFrom (arithSignature ℚ) (n * n) 3 (birdStagesPrefix n T) := by
  induction T with
  | zero => exact Program.isCodeFrom_nil _
  | succ T ih =>
    rw [birdStagesPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      Program.isCodeFrom_append]
    refine ⟨ih, ?_⟩
    rw [← birdStagesPrefix, length_birdStagesPrefix]
    exact isCodeFrom_birdStagePrefix le_rfl

private theorem isSome_ofCode_birdDetCode (n : ℕ) :
    (Circuit.ofCode (σ := arithSignature ℚ) (n * n) 1 (birdDetCode n)).isSome := by
  rw [Circuit.isSome_ofCode_iff]
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨⟨⟨rfl, by simp⟩, trivial⟩, rfl, by simp [birdDetCode]⟩
  · dsimp only [birdDetCode]
    rw [ite_eq_right hn0, List.append_assoc, Program.isCodeFrom_append]
    refine ⟨⟨⟨⟨rfl, by simp⟩, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩, trivial⟩, ?_⟩, rfl, ?_⟩
    · rw [show (birdHeaderGates (n - 1)).length = 3 from rfl, Program.isCodeFrom_append]
      refine ⟨isCodeFrom_birdStagesPrefix n (n - 1), ?_⟩
      rw [length_birdStagesPrefix]
      have hlt := birdStageWire_lt_base (n - 1) (n - 1) 0 le_rfl
        (Nat.pos_of_ne_zero hn0) (Nat.pos_of_ne_zero hn0)
      dsimp only [birdEntryBase] at hlt
      exact isCodeFrom_cons_bin (Or.inr rfl) (by omega) (by linarith) trivial
    · simp [length_birdStagesPrefix, birdHeaderGates]
      omega

/-- Constructive single-output rational arithmetic circuit on `n * n` inputs computing the generic
`n × n` determinant via Bird's division-free recurrence [Bird2011]. -/
def birdDetCircuit (n : ℕ) : Circuit (arithSignature ℚ) (n * n) 1 :=
  (Circuit.ofCode (σ := arithSignature ℚ) (n * n) 1 (birdDetCode n)).get
    (isSome_ofCode_birdDetCode n)

private theorem code_birdDetCircuit (n : ℕ) : (birdDetCircuit n).code = birdDetCode n :=
  Circuit.code_of_ofCode_eq_some (Option.some_get (isSome_ofCode_birdDetCode n)).symm

@[local fun_prop]
private theorem computableInPolyTime_birdStageWire {α : Type} {enc : α ↪ List Bool}
    {n t i j : α → ℕ}
    (hn : ComputableInPolyTime n enc encNat)
    (ht : ComputableInPolyTime t enc encNat)
    (hi : ComputableInPolyTime i enc encNat)
    (hj : ComputableInPolyTime j enc encNat) :
    ComputableInPolyTime (fun a => birdStageWire (n a) (t a) (i a) (j a)) enc encNat := by
  refine (by polytime [birdEntryBase, birdEntrySize] : ComputableInPolyTime
    (fun a => if t a = 0 then j a + n a * i a
      else birdEntryBase (n a) (t a - 1) (j a + n a * i a) + (3 * n a + 2))
    enc encNat).of_enc_eq fun a => congrArg encNat ?_
  cases t a <;> simp [birdStageWire]

/-- Step input `(size, stage, pos, col)` for `birdStepGates`. -/
private structure BirdStepIn where
  /-- Matrix dimension `n`. -/
  size : ℕ
  /-- Bird stage index `t`. -/
  stage : ℕ
  /-- Flattened entry index `p`. -/
  pos : ℕ
  /-- Accumulation column index `r`. -/
  col : ℕ

private enc_structure encBirdStepIn : BirdStepIn where
  size : encUnary,
  stage : encUnary,
  pos : encUnary,
  col : encUnary

/-- Entry input `(size, stage, pos)` for `birdFinishEntryGates` and `birdEntryGates`. -/
private structure BirdEntryIn where
  /-- Matrix dimension `n`. -/
  size : ℕ
  /-- Bird stage index `t`. -/
  stage : ℕ
  /-- Flattened entry index `p`. -/
  pos : ℕ

private enc_structure encBirdEntryIn : BirdEntryIn where
  size : encUnary,
  stage : encUnary,
  pos : encUnary

@[local fun_prop]
private theorem computableInPolyTime_birdStepGates :
    ComputableInPolyTime
      (fun q : BirdStepIn => birdStepGates q.size q.stage q.pos q.col)
      encBirdStepIn (encList (Circuit.encGate encRatArithOp)) := by
  polytime [birdStepGates, birdEntryBase, birdEntrySize]

@[local fun_prop]
private theorem computableInPolyTime_birdFinishEntryGates :
    ComputableInPolyTime
      (fun q : BirdEntryIn => birdFinishEntryGates q.size q.stage q.pos)
      encBirdEntryIn (encList (Circuit.encGate encRatArithOp)) := by
  polytime [birdFinishEntryGates, birdEntryBase, birdEntrySize]

@[local fun_prop]
private theorem computableInPolyTime_birdEntryGates :
    ComputableInPolyTime
      (fun q : BirdEntryIn => birdEntryGates q.size q.stage q.pos)
      encBirdEntryIn (encList (Circuit.encGate encRatArithOp)) := by
  have _ : ComputableInPolyTime
      (fun er : BirdEntryIn × ℕ => birdStepGates er.1.size er.1.stage er.1.pos er.2)
      (encProd encBirdEntryIn encUnary) (encList (Circuit.encGate encRatArithOp)) :=
    computableInPolyTime_birdStepGates.comp (by polytime : ComputableInPolyTime
      (fun er : BirdEntryIn × ℕ => BirdStepIn.mk er.1.size er.1.stage er.1.pos er.2)
      (encProd encBirdEntryIn encUnary) encBirdStepIn)
  polytime [birdEntryGates, birdAccumPrefix]

@[local fun_prop]
private theorem computableInPolyTime_birdHeaderGates :
    ComputableInPolyTime
      (fun n : ℕ => birdHeaderGates (n - 1))
      encUnary (encList (Circuit.encGate encRatArithOp)) := by
  polytime [birdHeaderGates]

/-- The serialized code of `birdDetCircuit n` is computable in polynomial time from `n` in unary. -/
theorem computableInPolyTime_code_birdDetCircuit :
    ComputableInPolyTime (fun n => (birdDetCircuit n).code) encUnary encRatArithCode := by
  suffices ComputableInPolyTime birdDetCode encUnary encRatArithCode from
    this.of_enc_eq fun n => by rw [code_birdDetCircuit]
  have _ : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => birdEntryGates q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encUnary) (encList (Circuit.encGate encRatArithOp)) :=
    computableInPolyTime_birdEntryGates.comp (by polytime : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × ℕ => BirdEntryIn.mk q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encUnary) encBirdEntryIn)
  polytime [birdDetCode, birdStagesPrefix, birdStagePrefix, birdEntrySize]

private noncomputable abbrev birdPolyInterp (n : ℕ) :
    Interpretation (arithSignature ℚ) (MvPolynomial (Fin (n * n)) ℚ) :=
  arithInterpretationWith ℚ (C : ℚ → MvPolynomial (Fin (n * n)) ℚ)

private theorem evalCode_cons_add {m : ℕ} (xs : List (MvPolynomial (Fin m) ℚ)) (a b : ℕ)
    (gs : List (ArithOp ℚ × List ℕ)) :
    evalCode (arithInterpretationWith ℚ (C : ℚ → MvPolynomial (Fin m) ℚ)) 0 xs
        ((ArithOp.add, [a, b]) :: gs) =
      evalCode (arithInterpretationWith ℚ (C : ℚ → MvPolynomial (Fin m) ℚ)) 0
        (xs ++ [xs.getD a 0 + xs.getD b 0]) gs := rfl

private theorem evalCode_cons_mul {m : ℕ} (xs : List (MvPolynomial (Fin m) ℚ)) (a b : ℕ)
    (gs : List (ArithOp ℚ × List ℕ)) :
    evalCode (arithInterpretationWith ℚ (C : ℚ → MvPolynomial (Fin m) ℚ)) 0 xs
        ((ArithOp.mul, [a, b]) :: gs) =
      evalCode (arithInterpretationWith ℚ (C : ℚ → MvPolynomial (Fin m) ℚ)) 0
        (xs ++ [xs.getD a 0 * xs.getD b 0]) gs := rfl

private theorem evalCode_constGate {m : ℕ} (xs : List (MvPolynomial (Fin m) ℚ)) (q : ℚ) :
    evalCode (arithInterpretationWith ℚ (C : ℚ → MvPolynomial (Fin m) ℚ)) 0 xs
        [(ArithOp.const q, [])] =
      xs ++ [C q] := rfl

private noncomputable def birdGenStage (n t : ℕ) (i j : Fin n) :
    MvPolynomial (Fin (n * n)) ℚ :=
  (BirdDet.Spec.stepEntry (genericMatrix ℚ n))^[t] (genericMatrix ℚ n) i j

private theorem const_sign_eq_neg_one_pow (n k : ℕ) :
    (C (if k % 2 = 0 then (1 : ℚ) else -1) : MvPolynomial (Fin (n * n)) ℚ) = (-1) ^ k := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · simp [pow_mul]
  · simp [show (2 * m + 1) % 2 = 1 by omega, pow_add, pow_mul]

private theorem evalCode_birdStepGates {n t p m : ℕ} (hp : p < n * n) (hm : m < n)
    (vm : List (MvPolynomial (Fin (n * n)) ℚ))
    (hlen_m : vm.length = birdEntryBase n t p + 3 * m) :
    let dPrevW := if m = 0 then n * n else birdEntryBase n t p + 3 * (m - 1)
    let tPrevW := if m = 0 then n * n else birdEntryBase n t p + 3 * (m - 1) + 2
    let diagW := if p / n < m then birdStageWire n t m m else n * n
    let rowW := if p / n < m then birdStageWire n t (p / n) m else n * n
    evalCode (birdPolyInterp n) 0 vm (birdStepGates n t p m) =
      vm ++ [vm.getD dPrevW 0 + vm.getD diagW 0,
        vm.getD rowW 0 * vm.getD (birdStageWire n 0 m (p % n)) 0,
        vm.getD tPrevW 0 + vm.getD rowW 0 * vm.getD (birdStageWire n 0 m (p % n)) 0] := by
  intro dPrevW tPrevW diagW rowW
  obtain ⟨_, hi, hj⟩ := pos_div_mod_of_lt_mul_self hp
  have htPrev_lt : tPrevW < vm.length := by
    dsimp only [tPrevW, birdEntryBase] at hlen_m ⊢
    split_ifs <;> omega
  have hrow_lt : rowW < vm.length := by
    dsimp only [rowW]
    split_ifs
    · exact (birdStageWire_lt_base t t p le_rfl hi hm).trans_le (by omega)
    · dsimp only [birdEntryBase] at hlen_m; omega
  have hcol_lt : birdStageWire n 0 m (p % n) < vm.length :=
    (birdStageWire_lt_base 0 t p (Nat.zero_le t) hm hj).trans_le (by omega)
  dsimp only [birdStepGates]
  rw [evalCode_cons_add, evalCode_cons_mul, List.getD_append _ _ _ _ hrow_lt,
    List.getD_append _ _ _ _ hcol_lt, evalCode_cons_add]
  change vm ++ _ ++ _ ++ [_] = _
  rw [List.append_assoc vm, List.getD_append _ _ _ _ htPrev_lt,
    List.getD_append_right _ _ _ _ (by omega), hlen_m]
  simp only [show birdEntryBase n t p + 3 * m + 1 - (birdEntryBase n t p + 3 * m) = 1 by omega,
    List.getD_cons_succ, List.getD_cons_zero, List.append_assoc, List.cons_append, List.nil_append]
  rfl

private theorem evalCode_birdAccumPrefix {n t p m : ℕ} (hn : 0 < n) (hp : p < n * n)
    (hm : m ≤ n) (vals : List (MvPolynomial (Fin (n * n)) ℚ))
    (hlen : vals.length = birdEntryBase n t p)
    (h0 : vals.getD (n * n) 0 = 0)
    (hA : ∀ u v : Fin n, vals.getD (birdStageWire n 0 u.val v.val) 0 = genericMatrix ℚ n u v)
    (hS : ∀ u v : Fin n, vals.getD (birdStageWire n t u.val v.val) 0 = birdGenStage n t u v)
    (hi : p / n < n := Nat.div_lt_of_lt_mul (by nlinarith))
    (hj : p % n < n := Nat.mod_lt p hn) :
    (evalCode (birdPolyInterp n) 0 vals (birdAccumPrefix n t p m)).length =
        birdEntryBase n t p + 3 * m ∧
      (0 < m →
        (evalCode (birdPolyInterp n) 0 vals (birdAccumPrefix n t p m)).getD
            (birdEntryBase n t p + 3 * (m - 1)) 0 =
          ∑ r ∈ Finset.range m,
            if hlt : p / n < r ∧ r < n then birdGenStage n t ⟨r, hlt.2⟩ ⟨r, hlt.2⟩ else 0) ∧
      (0 < m →
        (evalCode (birdPolyInterp n) 0 vals (birdAccumPrefix n t p m)).getD
            (birdEntryBase n t p + 3 * (m - 1) + 2) 0 =
          ∑ r ∈ Finset.range m,
            if hlt : p / n < r ∧ r < n then
              birdGenStage n t ⟨p / n, hi⟩ ⟨r, hlt.2⟩ *
                genericMatrix ℚ n ⟨r, hlt.2⟩ ⟨p % n, hj⟩
            else 0) := by
  induction m with
  | zero => simp [birdAccumPrefix, hlen]
  | succ m ih =>
    have hm_lt : m < n := by omega
    obtain ⟨hlen_m, hd_m, ht_m⟩ := ih (by omega)
    rw [birdAccumPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      evalCode_append, ← birdAccumPrefix]
    set vm := evalCode (birdPolyInterp n) 0 vals (birdAccumPrefix n t p m)
    have hget_old {w : ℕ} (hw : w < birdEntryBase n t p) : vm.getD w 0 = vals.getD w 0 :=
      Cslib.Circuits.getD_evalCode_of_lt _ _ vals _ (hlen.symm ▸ hw)
    have hbase0 : n * n < birdEntryBase n t p := by dsimp [birdEntryBase]; omega
    have hS_wire {u : ℕ} (hu : u < n) :
        vm.getD (if p / n < m then birdStageWire n t u m else n * n) 0 =
          if p / n < m then birdGenStage n t ⟨u, hu⟩ ⟨m, hm_lt⟩ else 0 := by
      split_ifs
      · rw [hget_old (birdStageWire_lt_base t t p le_rfl hu hm_lt), hS ⟨u, hu⟩ ⟨m, hm_lt⟩]
      · rw [hget_old hbase0, h0]
    have hprev {w : ℕ} {f : ℕ → MvPolynomial (Fin (n * n)) ℚ}
        (hf : 0 < m → vm.getD w 0 = ∑ r ∈ Finset.range m, f r) :
        vm.getD (if m = 0 then n * n else w) 0 = ∑ r ∈ Finset.range m, f r := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [↓reduceIte, Finset.range_zero, Finset.sum_empty, hget_old hbase0, h0]
      · rw [ite_eq_right hm0]
        exact hf (Nat.pos_of_ne_zero hm0)
    rw [evalCode_birdStepGates hp hm_lt vm hlen_m, hprev hd_m, hprev ht_m, hS_wire hm_lt,
      hS_wire hi, hget_old (birdStageWire_lt_base 0 t p (Nat.zero_le t) hm_lt hj),
      hA ⟨m, hm_lt⟩ ⟨p % n, hj⟩]
    refine ⟨by simp [hlen_m]; omega, fun _ => ?_, fun _ => ?_⟩ <;>
      · rw [Nat.add_sub_cancel, List.getD_append_right _ _ _ _ (by omega), hlen_m]
        by_cases him : p / n < m <;> simp [Finset.sum_range_succ, him, hm_lt]

private theorem sum_range_lt_eq_sum_Ioi {α : Type*} [AddCommMonoid α] {n : ℕ} (i : Fin n)
    (f : Fin n → α) :
    (∑ r ∈ Finset.range n, if hlt : i.val < r ∧ r < n then f ⟨r, hlt.2⟩ else 0) =
      ∑ r ∈ Finset.Ioi i, f r := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [Fin.is_lt, ← Finset.sum_filter, Finset.filter_lt_eq_Ioi]

private theorem evalCode_birdFinishEntryGates {n t p : ℕ} (hp : p < n * n)
    (va : List (MvPolynomial (Fin (n * n)) ℚ))
    (hlen_acc : va.length = birdEntryBase n t p + 3 * n)
    {Dsum Tsum aij : MvPolynomial (Fin (n * n)) ℚ}
    (hm1_va : va.getD (n * n + 1) 0 = -1)
    (hd_val : va.getD (birdEntryBase n t p + 3 * (n - 1)) 0 = Dsum)
    (ht_val : va.getD (birdEntryBase n t p + 3 * (n - 1) + 2) 0 = Tsum)
    (hij_va : va.getD (birdStageWire n 0 (p / n) (p % n)) 0 = aij) :
    evalCode (birdPolyInterp n) 0 va (birdFinishEntryGates n t p) =
      va ++ [-1 * Dsum, -1 * Dsum * aij, -1 * Dsum * aij + Tsum] := by
  obtain ⟨_, hi, hj⟩ := pos_div_mod_of_lt_mul_self hp
  have hij_lt : birdStageWire n 0 (p / n) (p % n) < va.length :=
    (birdStageWire_lt_base 0 t p (Nat.zero_le t) hi hj).trans_le (by omega)
  dsimp only [birdFinishEntryGates]
  rw [evalCode_cons_mul, hm1_va, hd_val, evalCode_cons_mul,
    List.getD_append_right _ _ _ _ (by omega), hlen_acc, Nat.sub_self, List.getD_cons_zero,
    List.getD_append _ _ _ _ hij_lt, hij_va, evalCode_cons_add]
  change va ++ _ ++ _ ++ [_] = _
  simp only [List.append_assoc]
  rw [List.getD_append_right va _ _ _ (by omega), List.getD_append va _ _ _ (by omega), hlen_acc,
    ht_val]
  simp [show birdEntryBase n t p + 3 * n + 1 - (birdEntryBase n t p + 3 * n) = 1 by omega]

private theorem evalCode_preserves_birdHeader {n : ℕ}
    (vals : List (MvPolynomial (Fin (n * n)) ℚ)) (gs : List (ArithOp ℚ × List ℕ))
    (hlen : n * n + 2 ≤ vals.length)
    (h0 : vals.getD (n * n) 0 = 0)
    (hm1 : vals.getD (n * n + 1) 0 = -1)
    (hA : ∀ u v : Fin n, vals.getD (birdStageWire n 0 u.val v.val) 0 = genericMatrix ℚ n u v) :
    (evalCode (birdPolyInterp n) 0 vals gs).getD (n * n) 0 = 0 ∧
      (evalCode (birdPolyInterp n) 0 vals gs).getD (n * n + 1) 0 = -1 ∧
      ∀ u v : Fin n,
        (evalCode (birdPolyInterp n) 0 vals gs).getD (birdStageWire n 0 u.val v.val) 0 =
          genericMatrix ℚ n u v :=
  ⟨by rw [Cslib.Circuits.getD_evalCode_of_lt (birdPolyInterp n) 0 vals gs (by omega), h0],
    by rw [Cslib.Circuits.getD_evalCode_of_lt (birdPolyInterp n) 0 vals gs (by omega), hm1],
    fun u v => by
      have : v.val + n * u.val < n * n := by nlinarith [u.isLt, v.isLt]
      rw [Cslib.Circuits.getD_evalCode_of_lt (birdPolyInterp n) 0 vals gs
        (by dsimp [birdStageWire]; omega), hA u v]⟩

private theorem evalCode_birdEntryGates {n t p : ℕ} (hn : 0 < n) (hp : p < n * n)
    (vals : List (MvPolynomial (Fin (n * n)) ℚ))
    (hlen : vals.length = birdEntryBase n t p)
    (h0 : vals.getD (n * n) 0 = 0)
    (hm1 : vals.getD (n * n + 1) 0 = -1)
    (hA : ∀ u v : Fin n, vals.getD (birdStageWire n 0 u.val v.val) 0 = genericMatrix ℚ n u v)
    (hS : ∀ u v : Fin n, vals.getD (birdStageWire n t u.val v.val) 0 = birdGenStage n t u v)
    (hi : p / n < n := Nat.div_lt_of_lt_mul (by nlinarith))
    (hj : p % n < n := Nat.mod_lt p hn) :
    (evalCode (birdPolyInterp n) 0 vals (birdEntryGates n t p)).length =
        birdEntryBase n t p + birdEntrySize n ∧
      (evalCode (birdPolyInterp n) 0 vals (birdEntryGates n t p)).getD
          (birdEntryBase n t p + (3 * n + 2)) 0 =
        birdGenStage n (t + 1) ⟨p / n, hi⟩ ⟨p % n, hj⟩ := by
  obtain ⟨hlen_acc, hd_acc, ht_acc⟩ :=
    evalCode_birdAccumPrefix hn hp le_rfl vals hlen h0 hA hS hi hj
  rw [birdEntryGates, evalCode_append]
  obtain ⟨_, hm1_va, hA_va⟩ := evalCode_preserves_birdHeader vals _
    (by dsimp only [birdEntryBase] at hlen; omega) h0 hm1 hA
  rw [evalCode_birdFinishEntryGates hp _ hlen_acc hm1_va (hd_acc hn) (ht_acc hn)
    (hA_va ⟨p / n, hi⟩ ⟨p % n, hj⟩)]
  refine ⟨by simp [hlen_acc, birdEntrySize]; omega, ?_⟩
  rw [List.getD_append_right _ _ _ _ (by omega), hlen_acc,
    show birdEntryBase n t p + (3 * n + 2) - (birdEntryBase n t p + 3 * n) = 2 by omega]
  simp only [List.getD_cons_succ, List.getD_cons_zero]
  rw [sum_range_lt_eq_sum_Ioi ⟨p / n, hi⟩ (fun r => birdGenStage n t r r),
    sum_range_lt_eq_sum_Ioi ⟨p / n, hi⟩ (fun r => birdGenStage n t ⟨p / n, hi⟩ r *
      genericMatrix ℚ n r ⟨p % n, hj⟩)]
  simp only [birdGenStage, Function.iterate_succ_apply', BirdDet.Spec.stepEntry_eq, Matrix.of_apply]
  ring

private theorem evalCode_birdStagePrefix {n t P : ℕ} (hP : P ≤ n * n)
    (vals : List (MvPolynomial (Fin (n * n)) ℚ))
    (hlen : vals.length = n * n + 3 + t * (n * n * birdEntrySize n))
    (h0 : vals.getD (n * n) 0 = 0)
    (hm1 : vals.getD (n * n + 1) 0 = -1)
    (hA : ∀ u v : Fin n, vals.getD (birdStageWire n 0 u.val v.val) 0 = genericMatrix ℚ n u v)
    (hS : ∀ u v : Fin n, vals.getD (birdStageWire n t u.val v.val) 0 = birdGenStage n t u v) :
    (evalCode (birdPolyInterp n) 0 vals (birdStagePrefix n t P)).length =
        n * n + 3 + t * (n * n * birdEntrySize n) + P * birdEntrySize n ∧
      ∀ u v : Fin n, v.val + n * u.val < P →
        (evalCode (birdPolyInterp n) 0 vals (birdStagePrefix n t P)).getD
            (birdStageWire n (t + 1) u.val v.val) 0 =
          birdGenStage n (t + 1) u v := by
  induction P with
  | zero => simp [birdStagePrefix, hlen]
  | succ P ih =>
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hP
    obtain ⟨hlen_P, hout_P⟩ := ih (by omega)
    rw [birdStagePrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      evalCode_append, ← birdStagePrefix]
    set vP := evalCode (birdPolyInterp n) 0 vals (birdStagePrefix n t P)
    have hlen_base : vP.length = birdEntryBase n t P := by
      rw [hlen_P]; dsimp only [birdEntryBase]; ring
    obtain ⟨h0', hm1', hA'⟩ := evalCode_preserves_birdHeader vals _ (by omega) h0 hm1 hA
    obtain ⟨hlen_next, hval_next⟩ :=
      evalCode_birdEntryGates hn (by omega) vP hlen_base h0' hm1' hA' fun u v => by
        have hbase0 := birdStageWire_lt_base t t 0 le_rfl u.isLt v.isLt
        dsimp only [birdEntryBase] at hbase0
        rw [Cslib.Circuits.getD_evalCode_of_lt _ _ vals _ (by linarith), hS u v]
    refine ⟨by rw [hlen_next]; dsimp only [birdEntryBase]; ring, fun u v huv => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 huv with hlt | heq
    · rw [Cslib.Circuits.getD_evalCode_of_lt _ _ vP _ (by
        rw [hlen_base]
        dsimp only [birdStageWire, birdEntryBase, birdEntrySize]
        nlinarith [Nat.mul_le_mul_right (3 * n + 3)
          (show t * (n * n) + (v.val + n * u.val) + 1 ≤ t * (n * n) + P by omega)])]
      exact hout_P u v hlt
    · dsimp only [birdStageWire]
      rw [heq, hval_next]
      congr 1 <;> ext <;>
        simp [← heq, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt v.isLt, Nat.mod_eq_of_lt v.isLt]

private theorem evalCode_birdStagesPrefix (n T : ℕ)
    (vals : List (MvPolynomial (Fin (n * n)) ℚ))
    (hlen : vals.length = n * n + 3)
    (h0 : vals.getD (n * n) 0 = 0)
    (hm1 : vals.getD (n * n + 1) 0 = -1)
    (hA : ∀ u v : Fin n, vals.getD (birdStageWire n 0 u.val v.val) 0 = genericMatrix ℚ n u v) :
    (evalCode (birdPolyInterp n) 0 vals (birdStagesPrefix n T)).length =
        n * n + 3 + T * (n * n * birdEntrySize n) ∧
      ∀ u v : Fin n,
        (evalCode (birdPolyInterp n) 0 vals (birdStagesPrefix n T)).getD
            (birdStageWire n T u.val v.val) 0 =
          birdGenStage n T u v := by
  induction T with
  | zero =>
    simpa [birdStagesPrefix, birdGenStage] using ⟨hlen, hA⟩
  | succ T ih =>
    obtain ⟨hlen_T, hout_T⟩ := ih
    rw [birdStagesPrefix, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      evalCode_append, ← birdStagesPrefix]
    obtain ⟨h0', hm1', hA'⟩ := evalCode_preserves_birdHeader vals _ (by omega) h0 hm1 hA
    obtain ⟨hlen_next, hout_next⟩ :=
      evalCode_birdStagePrefix le_rfl _ hlen_T h0' hm1' hA' hout_T
    refine ⟨by rw [hlen_next, Nat.succ_mul]; ring, fun u v => hout_next u v (by
      nlinarith [u.isLt, v.isLt])⟩

private theorem evalCode_birdHeaderGates (k : ℕ) :
    let m := k + 1
    let init := List.ofFn (X : Fin (m * m) → MvPolynomial (Fin (m * m)) ℚ)
    let vHdr := evalCode (birdPolyInterp m) 0 init (birdHeaderGates k)
    vHdr.length = m * m + 3 ∧
      vHdr.getD (m * m) 0 = 0 ∧
      vHdr.getD (m * m + 1) 0 = -1 ∧
      vHdr.getD (m * m + 2) 0 = (-1) ^ k ∧
      ∀ u v : Fin m, vHdr.getD (birdStageWire m 0 u.val v.val) 0 = genericMatrix ℚ m u v := by
  intro m init vHdr
  have hvHdr_eq : vHdr = init ++ [0, -1, (-1 : MvPolynomial (Fin (m * m)) ℚ) ^ k] := by
    have hsplit : birdHeaderGates k = ([(ArithOp.const 0, [])] ++ [(ArithOp.const (-1), [])]) ++
        [(ArithOp.const (if k % 2 = 0 then 1 else -1), [])] := rfl
    dsimp only [vHdr]
    rw [hsplit, evalCode_append, evalCode_append, evalCode_constGate, evalCode_constGate,
      evalCode_constGate, const_sign_eq_neg_one_pow]
    simp [List.append_assoc]
  have hlen : init.length = m * m := List.length_ofFn
  refine ⟨by simp only [hvHdr_eq, List.length_append, hlen, List.length_cons, List.length_nil],
    by rw [hvHdr_eq, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self,
      List.getD_cons_zero],
    by rw [hvHdr_eq, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left,
      List.getD_cons_succ, List.getD_cons_zero],
    by rw [hvHdr_eq, List.getD_append_right _ _ _ _ (by omega), hlen, Nat.add_sub_cancel_left,
      List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_zero],
    fun u v => ?_⟩
  rw [hvHdr_eq, birdStageWire, List.getD_append _ _ _ _ (by rw [hlen]; nlinarith [u.isLt, v.isLt])]
  simp only [init, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
    show v.val + m * u.val < m * m by nlinarith [u.isLt, v.isLt], ↓reduceDIte, Option.getD_some,
    genericMatrix, Matrix.of_apply]
  congr 1

/-- `birdDetCircuit n` formally computes `(genericMatrix ℚ n).det` in
`MvPolynomial (Fin (n * n)) ℚ`. -/
theorem polynomial_birdDetCircuit (n : ℕ) :
    (birdDetCircuit n).polynomial 0 = (genericMatrix ℚ n).det := by
  rw [Circuit.polynomial, Circuit.eval_eq_getD _ _ 0,
    congrArg Prod.fst (code_birdDetCircuit n),
    show ((birdDetCircuit n).outputs 0).toNat = (birdDetCode n).2.getD 0 0 by
      simpa [Circuit.code] using congrArg (fun p => p.2.getD 0 0) (code_birdDetCircuit n)]
  cases n with
  | zero =>
    change (evalCode (birdPolyInterp 0) 0 (List.ofFn X) [(ArithOp.const 1, [])]).getD 0 0 = _
    rw [evalCode_constGate]
    simp
  | succ k =>
    let m := k + 1
    simp only [birdDetCode, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getD_cons_zero]
    rw [evalCode_append, evalCode_append]
    obtain ⟨hvHdr_len, hvHdr_0, hvHdr_m1, hvHdr_sign, hvHdr_A⟩ := evalCode_birdHeaderGates k
    set vHdr := evalCode (birdPolyInterp m) 0 (List.ofFn X) (birdHeaderGates k)
    obtain ⟨hlen_S, hout_S⟩ :=
      evalCode_birdStagesPrefix m k vHdr hvHdr_len hvHdr_0 hvHdr_m1 hvHdr_A
    rw [evalCode_cons_mul,
      Cslib.Circuits.getD_evalCode_of_lt _ _ vHdr _ (by rw [hvHdr_len]; omega),
      hvHdr_sign, show (evalCode (birdPolyInterp m) 0 vHdr (birdStagesPrefix m k)).getD
        (birdStageWire m k 0 0) 0 = birdGenStage m k 0 0 from hout_S 0 0]
    change (_ ++ [_]).getD _ 0 = _
    rw [← hlen_S, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
      ← Bird.spec_eq_det, BirdDet.Spec.birdDetSpec_succ]
    rfl

end BirdCircuit

/-! ### Compiling `SymbolicLinearMatrix` to rational arithmetic circuits
(`SDITSingular ≤_m^p PIT`) -/

namespace SymbolicLinearMatrix

/-- Deduplicated formal variable indices occurring in `A.terms`, in order of first appearance. -/
@[expose] def vars (A : SymbolicLinearMatrix) : List ℕ :=
  (A.terms.map SymbolicMatrixTerm.var).eraseDupsBy fun a b => decide (a = b)

/-- `A.vars` contains no duplicate variable indices. -/
theorem nodup_vars (A : SymbolicLinearMatrix) : A.vars.Nodup :=
  List.nodup_eraseDupsBy_eq _

/-- A variable index belongs to `A.vars` iff it appears in `A.terms`. -/
theorem mem_vars {A : SymbolicLinearMatrix} {v : ℕ} :
    v ∈ A.vars ↔ v ∈ A.terms.map SymbolicMatrixTerm.var :=
  List.mem_eraseDupsBy_eq

/-- Extracting `A.vars` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vars :
    ComputableInPolyTime vars encSymbolicLinearMatrix (encList encNat) := by
  unfold vars
  polytime

/-- Formal `dim × dim` linear-form matrix over `MvPolynomial (Fin A.vars.length) ℚ` obtained by
mapping each variable `t.var` of `A.terms` to its index in `A.vars`. -/
noncomputable def toRatFinMatrix (A : SymbolicLinearMatrix) :
    Matrix (Fin A.dim) (Fin A.dim) (MvPolynomial (Fin A.vars.length) ℚ) :=
  Matrix.of fun i j =>
    (A.terms.map fun t =>
      if t.row = i.val ∧ t.col = j.val then
        if h : A.vars.idxOf t.var < A.vars.length then
          C (t.coeff : ℚ) * X ⟨A.vars.idxOf t.var, h⟩
        else 0
      else 0).sum

private theorem rename_toRatFinMatrix_apply (A : SymbolicLinearMatrix) (i j : Fin A.dim) :
    MvPolynomial.rename (fun k : Fin A.vars.length => A.vars[k.val]) (A.toRatFinMatrix i j) =
      MvPolynomial.map (Int.castRingHom ℚ) (A.toMatrix i j) := by
  simp only [toRatFinMatrix, toMatrix, Matrix.of_apply, map_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
  dsimp only [Function.comp_apply]
  split_ifs with hrc hidx
  · simp [List.getElem_idxOf hidx]
  · exact absurd (List.idxOf_lt_length_iff.2 (A.mem_vars.2 (List.mem_map_of_mem ht))) hidx
  · simp

/-- `A.toRatFinMatrix.det = 0` over `ℚ` in `Fin A.vars.length` variables iff `A.toMatrix.det = 0`
over `ℤ` in `ℕ` variables. -/
theorem det_toRatFinMatrix_eq_zero_iff (A : SymbolicLinearMatrix) :
    A.toRatFinMatrix.det = 0 ↔ A.toMatrix.det = 0 := by
  let φ : Fin A.vars.length → ℕ := fun k => A.vars[k.val]
  have hmat : A.toRatFinMatrix.map (MvPolynomial.rename φ) =
      A.toMatrix.map (MvPolynomial.map (Int.castRingHom ℚ)) :=
    Matrix.ext fun i j => A.rename_toRatFinMatrix_apply i j
  have hdet : MvPolynomial.rename φ A.toRatFinMatrix.det =
      MvPolynomial.map (Int.castRingHom ℚ) A.toMatrix.det := by
    rw [(MvPolynomial.rename φ).map_det, (MvPolynomial.map (Int.castRingHom ℚ)).map_det,
      AlgHom.mapMatrix_apply, RingHom.mapMatrix_apply, hmat]
  rw [← (MvPolynomial.rename_injective (R := ℚ) φ
      (List.nodup_iff_injective_get.1 A.nodup_vars)).eq_iff,
    map_zero, hdet, ← map_zero (MvPolynomial.map (Int.castRingHom ℚ)),
    (MvPolynomial.map_injective (σ := ℕ) (Int.castRingHom ℚ) Int.cast_injective).eq_iff]

end SymbolicLinearMatrix

/-- Single-term circuit computing `C q * X ⟨idx, h⟩` when `idx < m`, or `0` otherwise. -/
private def sditTermCircuit (m idx : ℕ) (q : ℚ) : Circuit (arithSignature ℚ) m 1 :=
  if h : idx < m then
    (Circuit.oneGate (σ := arithSignature ℚ) ArithOp.mul _root_.id).comp
      ((Circuit.oneGate (σ := arithSignature ℚ) (ArithOp.const q) Fin.elim0).append
        (Circuit.wiring (arithSignature ℚ) fun _ : Fin 1 => ⟨idx, h⟩))
  else
    Circuit.oneGate (σ := arithSignature ℚ) (ArithOp.const 0) Fin.elim0

private theorem polynomial_sditTermCircuit (m idx : ℕ) (q : ℚ) :
    (sditTermCircuit m idx q).polynomial 0 =
      if h : idx < m then C q * X ⟨idx, h⟩ else 0 := by
  dsimp only [sditTermCircuit]
  split_ifs with h
  · simp only [Circuit.polynomial, Circuit.eval_comp, Circuit.eval_append, Circuit.eval_oneGate,
      Circuit.eval_wiring, id_eq, arithInterpretationWith_mul]
    rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl,
      show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl, Fin.append_left, Fin.append_right]
    simp
  · simp [Circuit.polynomial]

private theorem computableInPolyTime_code_sditTermCircuit {α : Type} {enc : α ↪ List Bool}
    {m idx : α → ℕ} {q : α → ℚ}
    (hm : ComputableInPolyTime m enc encNat)
    (hidx : ComputableInPolyTime idx enc encNat)
    (hq : ComputableInPolyTime q enc encRat) :
    ComputableInPolyTime (fun a => (sditTermCircuit (m a) (idx a) (q a)).code)
      enc encRatArithCode := by
  refine (by polytime : ComputableInPolyTime
      (fun a : α => if idx a < m a then
          ([(ArithOp.const (q a), ([] : List ℕ)), (ArithOp.mul, [m a, idx a])], [m a + 1])
        else ([(ArithOp.const (0 : ℚ), ([] : List ℕ))], [m a]))
      enc encRatArithCode).of_enc_eq fun a => congrArg encRatArithCode ?_
  dsimp only [sditTermCircuit]
  split_ifs with h
  · simp [Circuit.code_comp, Circuit.code_append, Circuit.code_oneGate, Circuit.code_wiring,
      Circuit.appendCode, Circuit.compCode, Circuit.compCodeWire, Circuit.shiftCodeWire, h]
  · simp [Circuit.code_oneGate]

/-- Balanced-addition circuit summing the linear terms of `A` at cell `(row, col)`. -/
private def sditEntryCircuit (A : SymbolicLinearMatrix) (row col : ℕ) :
    Circuit (arithSignature ℚ) A.vars.length 1 :=
  sumCircuit (A.terms.map fun t =>
    if t.row = row ∧ t.col = col then
      sditTermCircuit A.vars.length (A.vars.idxOf t.var) (t.coeff : ℚ)
    else
      Circuit.oneGate (σ := arithSignature ℚ) (ArithOp.const 0) Fin.elim0)

private theorem polynomial_sditEntryCircuit (A : SymbolicLinearMatrix) (i j : Fin A.dim) :
    (sditEntryCircuit A i.val j.val).polynomial 0 = A.toRatFinMatrix i j := by
  rw [sditEntryCircuit, polynomial_sumCircuit, List.map_map]
  simp only [SymbolicLinearMatrix.toRatFinMatrix, Matrix.of_apply]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  dsimp only [Function.comp_apply]
  by_cases hrc : t.row = i.val ∧ t.col = j.val
  · rw [ite_eq_left hrc, ite_eq_left hrc]
    exact polynomial_sditTermCircuit A.vars.length (A.vars.idxOf t.var) (t.coeff : ℚ)
  · rw [ite_eq_right hrc, ite_eq_right hrc]
    simp [Circuit.polynomial]

private theorem computableInPolyTime_code_zeroGate {α : Type} {enc : α ↪ List Bool}
    {m : α → ℕ} (hm : ComputableInPolyTime m enc encNat) :
    ComputableInPolyTime
      (fun a => (Circuit.oneGate (σ := arithSignature ℚ) (n := m a)
        (ArithOp.const 0) Fin.elim0).code) enc encRatArithCode := by
  simpa [Circuit.code_oneGate] using (by polytime : ComputableInPolyTime
    (fun a => ([(ArithOp.const (0 : ℚ), ([] : List ℕ))], [m a])) enc encRatArithCode)

private theorem computableInPolyTime_code_sditEntryCircuit {α : Type} {enc : α ↪ List Bool}
    {mat : α → SymbolicLinearMatrix} {row col : α → ℕ}
    (hmat : ComputableInPolyTime mat enc encSymbolicLinearMatrix)
    (hrow : ComputableInPolyTime row enc encNat)
    (hcol : ComputableInPolyTime col enc encNat) :
    ComputableInPolyTime (fun a => (sditEntryCircuit (mat a) (row a) (col a)).code)
      enc encRatArithCode := by
  have hm : ComputableInPolyTime (fun a => (mat a).vars.length) enc encNat := by polytime
  have hunit := computableInPolyTime_code_zeroGate hm
  have hleaf : ComputableInPolyTime
      (fun p : α × SymbolicMatrixTerm =>
        (if p.2.row = row p.1 ∧ p.2.col = col p.1 then
          sditTermCircuit (mat p.1).vars.length ((mat p.1).vars.idxOf p.2.var) (p.2.coeff : ℚ)
        else
          Circuit.oneGate (σ := arithSignature ℚ) (ArithOp.const 0) Fin.elim0).code)
      (encProd enc encSymbolicMatrixTerm) encRatArithCode :=
    Circuit.computableInPolyTime_code_ite (by polytime)
      (computableInPolyTime_code_sditTermCircuit (hm.comp (fst _ _)) (by polytime) (by polytime))
      (hunit.comp (fst _ _))
  exact Circuit.computableInPolyTime_code_balanced hm
    (const (Circuit.oneGate (σ := arithSignature ℚ) ArithOp.add _root_.id).code) hunit
    (by simpa only [List.map_map, Function.comp_def] using mapWithInput (by polytime) hleaf)

/-- Multi-output circuit computing all `A.dim * A.dim` linear-form entries of `A` in row-major
(`finProdFinEquiv`) order. -/
private def sditLinearEntriesCircuit (A : SymbolicLinearMatrix) :
    Circuit (arithSignature ℚ) A.vars.length (A.dim * A.dim) :=
  Circuit.pi fun p =>
    sditEntryCircuit A (finProdFinEquiv.symm p).1.val (finProdFinEquiv.symm p).2.val

private theorem val_finProdFinEquiv_symm {m n : ℕ} (p : Fin (m * n)) :
    (finProdFinEquiv.symm p).1.val = p.val / n ∧ (finProdFinEquiv.symm p).2.val = p.val % n :=
  ⟨rfl, rfl⟩

private theorem computableInPolyTime_code_sditLinearEntriesCircuit :
    ComputableInPolyTime (fun A => (sditLinearEntriesCircuit A).code)
      encSymbolicLinearMatrix encRatArithCode := by
  refine Circuit.computableInPolyTime_code_pi (by polytime) (by polytime) ?_
  let encQ := Circuit.encWithFinUnary encSymbolicLinearMatrix (fun A => A.dim * A.dim)
  have hA := Circuit.computableInPolyTime_withFinUnary_fst (id' (encIn := encQ))
  have _ := Circuit.computableInPolyTime_withFinUnary_val_binary (id' (encIn := encQ))
  exact computableInPolyTime_code_sditEntryCircuit hA
    ((by polytime : ComputableInPolyTime
      (fun q : Σ A : SymbolicLinearMatrix, Fin (A.dim * A.dim) => q.2.val / q.1.dim)
      encQ encNat).of_enc_eq fun q => by rw [(val_finProdFinEquiv_symm q.2).1])
    ((by polytime : ComputableInPolyTime
      (fun q : Σ A : SymbolicLinearMatrix, Fin (A.dim * A.dim) => q.2.val % q.1.dim)
      encQ encNat).of_enc_eq fun q => by rw [(val_finProdFinEquiv_symm q.2).2])

/-- Typed single-output rational arithmetic circuit on `A.vars.length` inputs computing the Bird
division-free determinant of `A.toRatFinMatrix`. -/
def compileSDITCircuitBody (A : SymbolicLinearMatrix) :
    Circuit (arithSignature ℚ) A.vars.length 1 :=
  (birdDetCircuit A.dim).comp (sditLinearEntriesCircuit A)

/-- Compiles a `SymbolicLinearMatrix` `A` into a single-output rational arithmetic circuit on
`A.vars.length` variables computing the Bird division-free determinant of `A.toRatFinMatrix`. -/
@[expose] def compileSDITCircuit (A : SymbolicLinearMatrix) :
    Σ m, Circuit (arithSignature ℚ) m 1 :=
  ⟨A.vars.length, compileSDITCircuitBody A⟩

/-- `compileSDITCircuit` is computable in deterministic polynomial time under
`encSymbolicLinearMatrix` and `encRatArithCircuit 1`. -/
theorem computableInPolyTime_compileSDITCircuit :
    ComputableInPolyTime compileSDITCircuit encSymbolicLinearMatrix (encRatArithCircuit 1) :=
  ((by polytime : ComputableInPolyTime (fun A : SymbolicLinearMatrix => A.vars.length)
      encSymbolicLinearMatrix encUnary).prod
    (Circuit.computableInPolyTime_code_comp (by polytime)
      (computableInPolyTime_code_birdDetCircuit.comp (by polytime))
      computableInPolyTime_code_sditLinearEntriesCircuit)).of_enc_eq fun A =>
    (Circuit.encCircuit_apply (σ := arithSignature ℚ) encRatArithOp (compileSDITCircuit A)).symm

/-- The formal polynomial computed by `compileSDITCircuit A` equals `A.toRatFinMatrix.det`. -/
theorem polynomial_compileSDITCircuit (A : SymbolicLinearMatrix) :
    (compileSDITCircuit A).2.polynomial 0 = A.toRatFinMatrix.det := by
  dsimp only [compileSDITCircuit, compileSDITCircuitBody]
  rw [show ((birdDetCircuit A.dim).comp (sditLinearEntriesCircuit A)).polynomial 0 =
      aeval (fun p => (sditLinearEntriesCircuit A).polynomial p)
        ((birdDetCircuit A.dim).polynomial 0) by
      rw [Circuit.aeval_polynomial_mvPolynomial]
      simp [Circuit.polynomial, Circuit.eval_comp],
    polynomial_birdDetCircuit, AlgHom.map_det]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [genericMatrix, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X,
    sditLinearEntriesCircuit, Circuit.polynomial, Circuit.eval_pi, Equiv.symm_apply_apply]
  exact polynomial_sditEntryCircuit A i j

/-- Evaluating `compileSDITCircuit A` on a rational input assignment
`x : Fin (compileSDITCircuit A).1 → ℚ` computes the determinant of the instantiated `A.dim × A.dim`
rational matrix. -/
theorem eval_compileSDITCircuit (A : SymbolicLinearMatrix)
    (x : Fin (compileSDITCircuit A).1 → ℚ) :
    (compileSDITCircuit A).2.eval (arithInterpretation ℚ) x 0 =
      (Matrix.of fun i j : Fin A.dim =>
        (A.terms.map fun t =>
          if t.row = i.val ∧ t.col = j.val then
            if h : A.vars.idxOf t.var < (compileSDITCircuit A).1 then
              (t.coeff : ℚ) * x ⟨A.vars.idxOf t.var, h⟩
            else 0
          else 0).sum).det := by
  dsimp only [compileSDITCircuit] at x ⊢
  rw [← Circuit.eval_polynomial,
    show (compileSDITCircuitBody A).polynomial 0 = A.toRatFinMatrix.det from
      polynomial_compileSDITCircuit A,
    (MvPolynomial.eval x).map_det A.toRatFinMatrix, RingHom.mapMatrix_apply]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, SymbolicLinearMatrix.toRatFinMatrix, Matrix.of_apply, map_list_sum,
    List.map_map]
  refine congrArg List.sum (List.map_congr_left fun t _ => ?_)
  dsimp only [Function.comp_apply]
  split_ifs with h1 h2
  · simp [h2]
  · simp [h2]
  · simp

/-- `compileSDITCircuit A` lies in `PIT` if and only if `A` lies in `SDITSingular`. -/
@[simp] theorem compileSDITCircuit_mem_PIT_iff (A : SymbolicLinearMatrix) :
    compileSDITCircuit A ∈ PIT ↔ A ∈ SDITSingular := by
  change (compileSDITCircuitBody A).polynomial 0 = 0 ↔ A.toMatrix.det = 0
  rw [show (compileSDITCircuitBody A).polynomial 0 = A.toRatFinMatrix.det from
    polynomial_compileSDITCircuit A, SymbolicLinearMatrix.det_toRatFinMatrix_eq_zero_iff]

/-- **Polynomial-time Karp reduction `SDITSingular ≤_m^p PIT`** [Bird2011],
[KabanetsImpagliazzo2004]: symbolic determinant vanishing over `ℤ` reduces in deterministic
polynomial time to rational `PIT`. -/
theorem polyTimeReducible_SDITSingular_PIT :
    PolyTimeReducible encSymbolicLinearMatrix (encRatArithCircuit 1) SDITSingular PIT :=
  ⟨compileSDITCircuit, computableInPolyTime_compileSDITCircuit,
    fun A => (compileSDITCircuit_mem_PIT_iff A).symm⟩

/-- **Deterministic `PIT` implies deterministic `SDIT` (`PIT ∈ P → SDIT ∈ P`)**
[KabanetsImpagliazzo2004]: combines `polyTimeReducible_SDITSingular_PIT` with complement closure
`SDITInP_iff_SDITSingular_mem_P`. -/
theorem PITInP.sditInP (h : PITInP) : SDITInP :=
  SDITInP_iff_SDITSingular_mem_P.2 (polyTimeReducible_SDITSingular_PIT.mem_P h)

/-! ### Tutte's polynomial-time Karp reduction `Graph.perfectMatchingProblem ≤_m^p SDIT` -/

namespace SymbolicLinearMatrix

/-- The skew-symmetric **symbolic Tutte matrix** of an encoded `Cslib.Complexity.Graph` `G`
[Tutte1947], [Lovasz1979]: enumerates `G.distinctVertices` (`n` distinct declared vertices) and
places `+X_{n * min u v + max u v}` at `(u, v)` when `u < v` and `-X_{n * min u v + max u v}` when
`v < u` for each adjacency in `G.induced`. -/
@[expose] def ofGraph (G : Graph) : SymbolicLinearMatrix :=
  let vs := G.distinctVertices
  let n := vs.length
  { dim := n
    terms :=
      (List.range n).flatMap fun u =>
        (List.range n).map fun v =>
          { row := u
            col := v
            var := n * min u v + max u v
            coeff :=
              if G.adjBool (vs.getD u 0) (vs.getD v 0) then
                if u < v then 1 else -1
              else 0 } }

/-- Matrix-entry query `(graph, row, col)` for `computableInPolyTime_ofGraphTerm`. -/
private structure GraphTermIn where
  /-- Input graph. -/
  graph : Graph
  /-- Matrix row index. -/
  row : ℕ
  /-- Matrix column index. -/
  col : ℕ

private enc_structure encGraphTermIn : GraphTermIn where
  graph : encGraph,
  row : encUnary,
  col : encUnary

private theorem computableInPolyTime_ofGraphTerm :
    ComputableInPolyTime
      (fun q : GraphTermIn =>
        let vs := q.graph.distinctVertices
        let n := vs.length
        let u := q.row
        let v := q.col
        ({ row := u
           col := v
           var := n * min u v + max u v
           coeff :=
             if q.graph.adjBool (vs.getD u 0) (vs.getD v 0) then
               if u < v then 1 else -1
             else 0 } : SymbolicMatrixTerm))
      encGraphTermIn encSymbolicMatrixTerm := by
  have _ : ComputableInPolyTime (fun q : GraphTermIn => min q.row q.col)
      encGraphTermIn encNat :=
    (by polytime : ComputableInPolyTime
      (fun q : GraphTermIn => if q.row ≤ q.col then q.row else q.col)
      encGraphTermIn encNat).of_enc_eq
      fun q => congrArg encNat (min_def q.row q.col).symm
  have _ : ComputableInPolyTime (fun q : GraphTermIn => max q.row q.col)
      encGraphTermIn encNat :=
    (by polytime : ComputableInPolyTime
      (fun q : GraphTermIn => if q.row ≤ q.col then q.col else q.row)
      encGraphTermIn encNat).of_enc_eq
      fun q => congrArg encNat (max_def q.row q.col).symm
  have _ := Graph.computableInPolyTime_adjBool_comp
    (by polytime : ComputableInPolyTime (fun q : GraphTermIn => q.graph) encGraphTermIn encGraph)
    (by polytime : ComputableInPolyTime
      (fun q : GraphTermIn => q.graph.distinctVertices.getD q.row 0) encGraphTermIn encNat)
    (by polytime : ComputableInPolyTime
      (fun q : GraphTermIn => q.graph.distinctVertices.getD q.col 0) encGraphTermIn encNat)
  have _ : ComputableInPolyTime (fun q : GraphTermIn => if q.row < q.col then (1 : ℤ) else -1)
      encGraphTermIn encIntBin :=
    ite_decide (unary_lt' (by polytime) (by polytime)) (const 1) (const (-1))
  polytime

/-- Constructing `SymbolicLinearMatrix.ofGraph G` from an encoded `Graph` is computable in
deterministic polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ofGraph :
    ComputableInPolyTime ofGraph encGraph encSymbolicLinearMatrix := by
  have _ := computableInPolyTime_ofGraphTerm.comp (by polytime : ComputableInPolyTime
    (fun q : (Graph × ℕ) × ℕ => GraphTermIn.mk q.1.1 q.1.2 q.2)
    (encProd (encProd encGraph encUnary) encUnary) encGraphTermIn)
  polytime [ofGraph]

private def inducedFinGraph (G : Graph) : SimpleGraph (Fin G.distinctVertices.length) :=
  G.induced.comap G.vertexEquiv

private instance instDecidableRelInducedFinGraphAdj (G : Graph) :
    DecidableRel (inducedFinGraph G).Adj := fun u v =>
  inferInstanceAs (Decidable (G.induced.Adj (G.vertexEquiv u) (G.vertexEquiv v)))

private theorem ofGraph_eq_ofTutte_inducedFinGraph (G : Graph) :
    ofGraph G = ofTutte (inducedFinGraph G) := by
  refine SymbolicLinearMatrix.ext rfl ?_
  dsimp only [ofGraph, ofTutte]
  rw [show List.range G.distinctVertices.length =
      (List.finRange G.distinctVertices.length).map Fin.val by simp,
    List.flatMap_map]
  refine List.flatMap_congr fun u _ => ?_
  rw [List.map_map]
  refine List.map_congr_left fun v _ => ?_
  have hadj :
      (G.adjBool (G.distinctVertices.getD u.val 0) (G.distinctVertices.getD v.val 0) = true) ↔
        (inducedFinGraph G).Adj u v := by
    rw [Graph.adjBool_eq_true_iff, ← Graph.vertexEquiv_apply, ← Graph.vertexEquiv_apply]
    rfl
  dsimp only [Function.comp_apply]
  congr 1
  by_cases h : (inducedFinGraph G).Adj u v
  · rw [ite_eq_left (hadj.2 h), ite_eq_left h]
    rfl
  · rw [Bool.eq_false_iff.2 (h ∘ hadj.1), ite_eq_right Bool.false_ne_true, ite_eq_right h]

private theorem exists_isPerfectMatching_of_equiv {V W : Type*}
    {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (e : V ≃ W)
    (he : ∀ u v, G₁.Adj u v ↔ G₂.Adj (e u) (e v))
    (h : ∃ M : G₁.Subgraph, M.IsPerfectMatching) :
    ∃ M : G₂.Subgraph, M.IsPerfectMatching := by
  obtain ⟨M, hM⟩ := h
  refine ⟨{
    verts := Set.univ
    Adj := fun x y => M.Adj (e.symm x) (e.symm y)
    adj_sub := fun hxy => by simpa using (he _ _).1 (M.adj_sub hxy)
    edge_vert := fun _ => Set.mem_univ _
    symm := ⟨fun _ _ hxy => hxy.symm⟩
  }, SimpleGraph.Subgraph.isPerfectMatching_iff.2 fun x => ?_⟩
  obtain ⟨v, hv, huniq⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM (e.symm x)
  exact ⟨e v, by simpa using hv, fun y hy => by rw [← huniq (e.symm y) hy, Equiv.apply_symm_apply]⟩

/-- **Tutte's symbolic matrix characterization on `Graph`** [Tutte1947], [Lovasz1979]:
`SymbolicLinearMatrix.ofGraph G ∈ SDIT` if and only if `G.induced` admits a perfect matching
(`G ∈ Graph.perfectMatchingProblem`). -/
theorem ofGraph_mem_SDIT_iff (G : Graph) :
    ofGraph G ∈ SDIT ↔ G ∈ Graph.perfectMatchingProblem := by
  rw [ofGraph_eq_ofTutte_inducedFinGraph G, ofTutte_mem_SDIT_iff]
  exact ⟨exists_isPerfectMatching_of_equiv G.vertexEquiv fun _ _ => Iff.rfl,
    exists_isPerfectMatching_of_equiv G.vertexEquiv.symm fun u v => by
      simp [inducedFinGraph]⟩

end SymbolicLinearMatrix

/-- **Tutte's polynomial-time Karp reduction `Graph.perfectMatchingProblem ≤_m^p SDIT`**
[Tutte1947], [Lovasz1979]: general graph perfect matching reduces in deterministic polynomial time
to Symbolic Determinant Identity Testing via `SymbolicLinearMatrix.ofGraph`. -/
theorem polyTimeReducible_perfectMatchingProblem_SDIT :
    PolyTimeReducible encGraph encSymbolicLinearMatrix Graph.perfectMatchingProblem SDIT :=
  ⟨SymbolicLinearMatrix.ofGraph, SymbolicLinearMatrix.computableInPolyTime_ofGraph,
    fun G => (SymbolicLinearMatrix.ofGraph_mem_SDIT_iff G).symm⟩

/-- Composing Tutte's skew-symmetric symbolic matrix reduction with Bird's division-free
determinant circuit reduces `Graph.perfectMatchingProblemᶜ` (absence of a perfect matching) in
deterministic polynomial time to rational `PIT`. -/
theorem polyTimeReducible_compl_perfectMatchingProblem_PIT :
    PolyTimeReducible encGraph (encRatArithCircuit 1) Graph.perfectMatchingProblemᶜ PIT :=
  (compl_SDIT ▸ polyTimeReducible_perfectMatchingProblem_SDIT.compl).trans
    polyTimeReducible_SDITSingular_PIT

end Cslib.Circuits.Arithmetic
