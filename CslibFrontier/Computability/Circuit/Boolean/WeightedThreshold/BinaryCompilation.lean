/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Foundations.Data.BitString.Weight
public import CslibFrontier.Init
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Data.Nat.Log
import CslibFrontier.Computability.Circuit.Boolean.BitListSynthesis
import CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.Muroga
import CslibFrontier.Foundations.Data.Nat.Bitwise.SumTree
import CslibFrontier.Foundations.Data.Nat.Radix.Digit

/-!
# Binary Full-Basis Compilation of Threshold, Symmetric, and Modular Gates

Original formalization of binary full-basis (`fullInterpretation (k := 2)`) circuit-size
(`complexity`) bounds for arbitrary real-weight linear threshold gates, symmetric gates,
integer-weight linear and exact threshold gates, and unbounded-weight modular
threshold/range gates, together with unbounded-depth total-fan-in (`Circuit.totalFanIn`)
simulation bounds:

1. **Symmetric, integer-weight `LTF`/`ETHR`, and arbitrary real-weight `LTF` compilation
   (`complexity_evalSym_lt`, `complexity_evalLTF_le_popcount`, `complexity_evalETHR_le_popcount`,
   `complexity_evalLTF_lt`, `complexity_evalETHR_lt`, `complexity_ltfEval_lt`,
   `complexity_ltfEval_le`, `complexity_le_weightedThreshold_totalFanIn`):**
   Pairs classical Wallace/Dadda full-adder column compression with a Shannon multiplexer tree for
   symmetric gates (`< 8 * k` binary gates for `1 ≤ k`) and carry-chain comparators for
   integer-weight threshold gates (`≤ 6 * ∑ i, (w i).natAbs.bitIndices.length +
   Nat.log 2 (∑ i, (w i).natAbs) + 1` binary gates for arbitrary `f` and `w`, specializing to
   `< 8 * f * (Nat.log 2 W + 1)` binary gates for `1 ≤ f` and weight bound `W`).
   Combining with `WeightedThreshold.exists_intLtfEval_eq_ltfEval` (which supplies the factorial
   integer weight bound `(f + 1)!`, after [Muroga1971], Section 9.3.2) bounds every `f`-ary
   arbitrary real-weight linear threshold function `ltfEval w θ` (`1 ≤ f`) by strictly fewer than
   `8 * f * (ltfBitWidth f + 1)` binary gates (`O(f^2 log (f + 2))` gates with zero dependence on
   the magnitudes of `w` and `θ`), and simulates arbitrary unbounded-depth real-weight threshold
   circuits of bounded gate fan-in `F` with binary size linear in `Circuit.totalFanIn` and
   `Circuit.size`.
2. **Unbounded-weight modular threshold (`MOD_{q, ∞}`) and modular range compilation
   (`evalMod`, `evalModRange`, `complexity_mod_le`, `complexity_modRange_le`):**
   Reduces arbitrary integer weights `w : Fin f → ℤ` and threshold `θ : ℤ` to canonical residues in
   `[0, q)` and accumulates `(∑_i w_i x_i - θ) mod q` across `f` carry-safe `⌈log₂ q⌉`-bit modular
   additions, proving `B₂` gate-count bounds with explicit constants: at most
   `14 * f * Nat.clog 2 q` binary gates for `evalMod q w θ` and at most `16 * f * Nat.clog 2 q`
   binary gates for `evalModRange q w θ lo hi` (with zero dependence on the magnitudes of `w` and
   `θ`).
3. **Unbounded-depth `B₂ ∪ SYM ∪ LTF_W ∪ ETHR_W ∪ ⋃_{2 ≤ q ≤ Q} MOD_{q, ∞}` simulation
   (`ThresholdModOp`, `thresholdModSignature`, `complexity_le_thresholdMod_totalFanIn`):**
   Simulates unbounded-depth circuits over symmetric, weight-`W` threshold, and modulus-`≤ Q`
   unbounded-weight modular gates with multiplicative total-fan-in overhead
   `14 * max (Nat.log 2 W + 1) (Nat.clog 2 Q)`.

The curried computable evaluators `evalLTF` (non-strict `θ ≤ ∑`), `evalETHR` (exact `∑ = θ`),
and `evalSym` (indexed by a finite Hamming-weight table `Fin (k + 1) → Bool`) use the conditional
sum `∑ i, if y i then w i else 0` matching `evalMod`/`evalModRange` here rather than reusing
`Cslib.Circuits.Boolean.IntLTF.eval` (`CslibFrontier.Computability.Circuit.Boolean.ACC0.Threshold`,
which bundles parameters into a structure and carries heavier Turing-machine encoding public
imports), `WeightedThreshold.intLtfEval`
(`CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF`, which uses the
extensionally equal `.toNat`-product form `∑ i, w i * (x i).toNat` mirroring `ltfEval`),
`exactIntLtfEval`
(`CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.ApproxSum.Discriminators`,
`.toNat`-product form for algebraic discriminator expansions),
`Cslib.Circuits.Boolean.IntThreshold.interpretation`
(`CslibFrontier.Computability.Circuit.Boolean.IntThreshold`, which uses strict inequality
`bias < ∑`), or `CslibFrontier.Computability.Circuit.Boolean.SymmetricNC1` (which indexes symmetric
functions by `ℕ → Bool`).

## Main definitions

* `Cslib.Circuits.Boolean.WeightedThreshold.ltfBitWidth`: explicit `O(f log (f + 2))` bit-width
  bound `f * (Nat.log 2 (f + 1) + 1)` satisfying `(f + 1).factorial ≤ 2 ^ ltfBitWidth f`.
* `Cslib.Circuits.Boolean.WeightedThreshold.evalSym`: arbitrary symmetric Boolean gate specified by
  its Hamming-weight table `h : Fin (k + 1) → Bool`.
* `Cslib.Circuits.Boolean.WeightedThreshold.evalLTF`: integer-weight linear threshold gate
  `y ↦ decide (θ ≤ ∑ i, if y i then w i else 0)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.evalETHR`: integer-weight exact threshold gate
  `y ↦ decide ((∑ i, if y i then w i else 0) = θ)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.realLtfGateCost`: per-gate `B₂` simulation cost for
  arbitrary real-weight threshold gates via `ltfBitWidth`.
* `Cslib.Circuits.Boolean.WeightedThreshold.evalMod`: unbounded-weight modular threshold gate
  `MOD_{q, ∞}` testing `(∑ i, if x i then w i else 0) ≡ θ [ZMOD q]`.
* `Cslib.Circuits.Boolean.WeightedThreshold.evalModRange`: unbounded-weight modular range gate
  testing `(((∑ i, if x i then w i else 0) - θ) % q).toNat ∈ [lo, hi)`.
* `Cslib.Circuits.Boolean.WeightedThreshold.ThresholdModOp`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thresholdModSignature`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thresholdModInterpretation`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thresholdModScale`,
  `Cslib.Circuits.Boolean.WeightedThreshold.thresholdModGateCost`: signature, semantics, and
  per-gate simulation cost for unbounded-depth
  `B₂ ∪ SYM ∪ LTF_W ∪ ETHR_W ∪ ⋃_{2 ≤ q ≤ Q} MOD_{q, ∞}` circuits.

## Main results

* `Cslib.Circuits.Boolean.WeightedThreshold.complexity_evalSym_lt`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_evalLTF_le_popcount`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_evalETHR_le_popcount`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_evalLTF_lt`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_evalETHR_lt`: `B₂` gate-count bounds
  for symmetric gates and integer-weight linear and exact threshold gates (charging six gates
  per set coefficient bit plus the total-weight bit width, and specializing to bounded-weight
  gates).
* `Cslib.Circuits.Boolean.WeightedThreshold.complexity_ltfEval_lt`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_ltfEval_le`: sharp `B₂` gate-count bounds
  for arbitrary real-weight `LTF` gates.
* `Cslib.Circuits.Boolean.WeightedThreshold.fullInterpretation_simulatesWithCost_weightedThreshold`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_le_weightedThreshold_totalFanIn`:
  unbounded-depth real-weight `LTF` simulation and total-fan-in compilation bound.
* `Cslib.Circuits.Boolean.WeightedThreshold.evalMod_eq_evalModRange`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_modRange_le`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_mod_le`: `B₂` gate-count bounds with
  explicit constants for `evalModRange` and `evalMod` with arbitrary unbounded integer weights.
* `Cslib.Circuits.Boolean.WeightedThreshold.fullInterpretation_simulatesWithCost_thresholdMod`,
  `Cslib.Circuits.Boolean.WeightedThreshold.complexity_le_thresholdMod_totalFanIn`:
  unbounded-depth `B₂ ∪ SYM ∪ LTF_W ∪ ETHR_W ∪ ⋃_{2 ≤ q ≤ Q} MOD_{q, ∞}` simulation and
  total-fan-in compilation bound.

## References

* [S. Muroga, *Threshold Logic and Its Applications*, Section 9.3.2][Muroga1971]
-/

public section

open Finset Cslib.Circuits Cslib.Circuits.Boolean.BitListSynthesis

namespace Cslib.Circuits.Boolean.WeightedThreshold

private abbrev B2 : Interpretation (fullSignature 2 Bool) Bool :=
  fullInterpretation (k := 2)

private abbrev BFun (n : ℕ) : Type := (Fin n → Bool) → Bool

/-! ### Bit-width, gate definitions, and elementary `B₂` synthesis helpers -/

/-- Explicit `O(f log (f + 2))` bit-width bound `f * (Nat.log 2 (f + 1) + 1)` satisfying
`(f + 1).factorial ≤ 2 ^ ltfBitWidth f`. -/
@[expose]
def ltfBitWidth (f : ℕ) : ℕ :=
  f * (Nat.log 2 (f + 1) + 1)

/-- Arbitrary symmetric Boolean gate specified by its Hamming-weight table
`h : Fin (k + 1) → Bool`. -/
@[expose]
def evalSym {k : ℕ} (h : Fin (k + 1) → Bool) (y : BitString k) : Bool :=
  h ⟨BitString.weight y, Nat.lt_succ_of_le (BitString.weight_le_length y)⟩

/-- Integer-weight linear threshold gate `y ↦ decide (θ ≤ ∑ i, if y i then w i else 0)`.
Extensionally equal to `WeightedThreshold.intLtfEval`
(`CslibFrontier.Computability.Circuit.Boolean.WeightedThreshold.LTF`, which uses
`w i * (x i).toNat`); kept in `if`-sum form to match `evalMod`/`evalModRange`. -/
@[expose]
def evalLTF {f : ℕ} (w : Fin f → ℤ) (θ : ℤ) (y : BitString f) : Bool :=
  decide (θ ≤ ∑ i : Fin f, if y i then w i else 0)

/-- Integer-weight exact threshold gate `y ↦ decide ((∑ i, if y i then w i else 0) = θ)`.
Extensionally equal to `exactIntLtfEval`
(`CslibFrontier.Computability.Circuit.Boolean.HardnessAmplification.ApproxSum.Discriminators`,
which uses `c j * (v j).toNat`); kept in `if`-sum form to match `evalLTF`/`evalMod`. -/
@[expose]
def evalETHR {f : ℕ} (w : Fin f → ℤ) (θ : ℤ) (y : BitString f) : Bool :=
  decide ((∑ i : Fin f, if y i then w i else 0) = θ)

@[local simp] private theorem b2n_false : b2n false = 0 := rfl

@[local simp] private theorem b2n_true : b2n true = 1 := rfl

private theorem b2n_eq_toNat (b : Bool) : b2n b = b.toNat := by cases b <;> rfl

private theorem listSet_nil {n : ℕ} : listSet (n := n) [] = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun _ => List.not_mem_nil

private theorem listSet_cons {n : ℕ} (a : BFun n) (l : List (BFun n)) :
    listSet (a :: l) = {a} ∪ listSet l :=
  Set.ext fun _ => List.mem_cons

attribute [local simp] bitsListVal

private theorem synthesis_congr {n : ℕ} {s : Set (BFun n)} {f g : BFun n} {a b : ℕ}
    (h : Synthesis B2 s {f} a) (heq : ∀ x, g x = f x) (hab : a ≤ b := by exact le_rfl) :
    Synthesis B2 s {g} b :=
  (funext heq : g = f) ▸ h.mono Set.Subset.rfl Set.Subset.rfl hab

private theorem complexity_of_const {f m : ℕ} {g : BitString f → Bool} (b : Bool)
    (h : ∀ x, g x = b) (hm : 1 ≤ m := by exact le_rfl) :
    complexity B2 (single g) ≤ m :=
  (funext h : g = fun _ => b) ▸
    (Synthesis.full_const (k := 2) (s := inputs f) b).complexity_le.trans hm

private theorem ha_spec (a b : Bool) :
    b2n (xor a b) + 2 * b2n (a && b) = b2n a + b2n b := by
  cases a <;> cases b <;> decide

private theorem full_unary {n : ℕ} {s : Set (BFun n)} {f : BFun n} (hf : f ∈ s)
    (op : Bool → Bool) :
    Synthesis B2 s {fun x => op (f x)} 1 :=
  full_bin_mem hf hf (fun a _ => op a)

private theorem complexity_zero_arity_le (g : BitString 0 → Bool) :
    complexity B2 (single g) ≤ 1 :=
  complexity_of_const (g Fin.elim0) fun x => congrArg g (Subsingleton.elim x Fin.elim0)

private theorem program_cost_linear {σ : Signature} {n g : ℕ} (p : Program σ n g) (a : ℕ) :
    p.cost (fun op => a * σ.Arity op + 1) = a * p.cost σ.Arity + g := by
  induction p with
  | empty => simp
  | gate _ _ ih =>
    simp only [Program.cost_gate, ih, Nat.mul_add]
    omega

private theorem synthesis_cmpGeAux {n : ℕ} :
    ∀ (bits : List (BFun n)) (t : ℕ) (carry : BFun n) {s : Set (BFun n)},
      carry ∈ s → listSet bits ⊆ s → t < 2 ^ bits.length →
      Synthesis B2 s
        {fun x => decide (2 * t + 1 ≤ 2 * bitsListVal bits x + b2n (carry x))}
        bits.length
  | [], t, carry, _, hcarry, _, ht => by
    obtain rfl := Nat.lt_one_iff.mp (by simpa only [List.length_nil, pow_zero] using ht)
    exact synthesis_congr (Synthesis.of_mem hcarry) fun x => by cases carry x <;> rfl
  | b :: rest, t, carry, s, hcarry, hbits, ht => by
    simp only [listSet_cons, Set.union_subset_iff, Set.singleton_subset_iff] at hbits
    let carry' : BFun n := fun x => (if t % 2 = 0 then or else and) (b x) (carry x)
    have hrec := synthesis_cmpGeAux rest (t / 2) carry' (s := s ∪ {carry'})
      (Set.mem_union_right _ rfl) (hbits.2.trans Set.subset_union_left)
      (by simp only [List.length_cons, pow_succ] at ht; omega)
    refine synthesis_congr ((full_bin_mem hbits.1 hcarry _).trans hrec) (fun x => ?_)
      (by simp only [List.length_cons]; omega)
    rw [decide_eq_decide]
    simp only [bitsListVal, carry']
    rcases Nat.mod_two_eq_zero_or_one t with h | h <;>
      cases b x <;> cases carry x <;>
      simp only [h, b2n_false, b2n_true, ↓reduceIte, one_ne_zero, Bool.false_or, Bool.true_or,
        Bool.false_and, Bool.true_and] <;> omega

/-- One-gate-per-bit little-endian `≥` comparator against a compile-time constant `t`. -/
private theorem synthesis_cmpGe {n : ℕ} (bits : List (BFun n)) (t : ℕ)
    {s : Set (BFun n)} (hT : (fun _ => true) ∈ s) (hbits : listSet bits ⊆ s)
    (ht : t < 2 ^ bits.length) :
    Synthesis B2 s {fun x => decide (t ≤ bitsListVal bits x)} bits.length := by
  refine synthesis_congr (synthesis_cmpGeAux bits t (fun _ => true) hT hbits ht) fun x => ?_
  rw [decide_eq_decide, b2n_true]
  omega

/-! ### Classical Wallace/Dadda column compression and Shannon multiplexer tree -/

private def colSum {n : ℕ} (col : List (BFun n)) (x : Fin n → Bool) : ℕ :=
  (col.map fun f => b2n (f x)).sum

private def colsVal {n : ℕ} : List (List (BFun n)) → (Fin n → Bool) → ℕ
  | [], _ => 0
  | col :: rest, x => colSum col x + 2 * colsVal rest x

private def colsSet {n : ℕ} (cols : List (List (BFun n))) : Set (BFun n) :=
  {f | ∃ col ∈ cols, f ∈ col}

private def totalBits {n : ℕ} (cols : List (List (BFun n))) : ℕ :=
  (cols.map List.length).sum

private theorem colSum_nil {n : ℕ} (x : Fin n → Bool) : colSum [] x = 0 := rfl

private theorem colSum_cons {n : ℕ} (a : BFun n) (l : List (BFun n))
    (x : Fin n → Bool) : colSum (a :: l) x = b2n (a x) + colSum l x := rfl

private theorem colsSet_nil {n : ℕ} : colsSet (n := n) [] = ∅ :=
  Set.ext fun _ => by
    simp only [colsSet, Set.mem_ofPred_eq, List.not_mem_nil, false_and, exists_false,
      Set.mem_empty_iff_false]

private theorem colsSet_cons {n : ℕ} (c : List (BFun n))
    (rest : List (List (BFun n))) : colsSet (c :: rest) = listSet c ∪ colsSet rest :=
  Set.ext fun _ => by
    simp only [colsSet, listSet, Set.mem_ofPred_eq, List.mem_cons, exists_eq_or_imp, Set.mem_union]

private theorem totalBits_nil {n : ℕ} : totalBits (n := n) [] = 0 := rfl

private theorem totalBits_cons {n : ℕ} (c : List (BFun n))
    (rest : List (List (BFun n))) : totalBits (c :: rest) = c.length + totalBits rest := rfl

private theorem colSum_append {n : ℕ} (a b : List (BFun n)) (x : Fin n → Bool) :
    colSum (a ++ b) x = colSum a x + colSum b x := by
  simp only [colSum, List.map_append, List.sum_append]

private theorem synthesis_reduceCol_aux {n : ℕ} :
    ∀ (m : ℕ) (col : List (BFun n)) {s : Set (BFun n)},
      col.length ≤ m → (fun _ => false) ∈ s → listSet col ⊆ s →
      ∃ (out : BFun n) (carries : List (BFun n)) (cost : ℕ),
        (∀ x, b2n (out x) + 2 * colSum carries x = colSum col x) ∧
        cost + 5 * carries.length + (if col = [] then 0 else 3) ≤ 5 * col.length ∧
        Synthesis B2 s ({out} ∪ listSet carries) cost
  | _, [], _, _, hF, _ =>
    ⟨fun _ => false, [], 0, fun _ => by simp only [b2n_false, colSum_nil, mul_zero, add_zero],
      by simp only [List.length_nil, ↓reduceIte, mul_zero, add_zero, le_rfl],
      by simpa only [listSet_nil, Set.union_empty] using Synthesis.of_mem hF⟩
  | _, [a], _, _, _, hcol =>
    ⟨a, [], 0, fun _ => by simp only [colSum_cons, colSum_nil, mul_zero, add_zero],
      by simp only [List.length_nil, List.length_singleton, List.cons_ne_nil, ↓reduceIte]; omega,
      by simpa only [listSet_nil, Set.union_empty] using
        Synthesis.of_mem (hcol (List.mem_cons_self ..))⟩
  | _, [a, b], _, _, _, hcol => by
    simp only [listSet_cons, listSet_nil, Set.union_empty, Set.union_subset_iff,
      Set.singleton_subset_iff] at hcol
    exact ⟨fun x => xor (a x) (b x), [fun x => a x && b x], 2,
      fun x => by simpa only [colSum_cons, colSum_nil, add_zero] using ha_spec (a x) (b x),
      by simp only [List.length_cons, List.length_nil, List.cons_ne_nil, ↓reduceIte]; omega,
      by simpa only [listSet_cons, listSet_nil, Set.union_empty] using
        (full_bin_mem hcol.1 hcol.2 xor).union (full_bin_mem hcol.1 hcol.2 and)⟩
  | m + 1, a :: b :: c :: rest, s, hlen, hF, hcol => by
    simp only [listSet_cons, Set.union_subset_iff, Set.singleton_subset_iff] at hcol
    let sm : BFun n := fun x => faSum (a x) (b x) (c x)
    let cy : BFun n := fun x => faCarry (a x) (b x) (c x)
    obtain ⟨out, carries', cost', hval', hcost', hsyn'⟩ :=
      synthesis_reduceCol_aux m (sm :: rest) (s := s ∪ ({sm} ∪ {cy}))
        (by simp only [List.length_cons] at hlen ⊢; omega) (Set.mem_union_left _ hF)
        (listSet_cons sm rest ▸ Set.union_subset
          (Set.singleton_subset_iff.mpr (Set.mem_union_right _ (Set.mem_union_left _ rfl)))
          (hcol.2.2.2.trans Set.subset_union_left))
    exact ⟨out, cy :: carries', 5 + cost', fun x => by
        have := hval' x
        have := fa_spec (a x) (b x) (c x)
        simp only [colSum_cons, sm, cy] at *
        omega,
      by simp only [List.cons_ne_nil, ↓reduceIte, List.length_cons] at hcost' ⊢; omega,
      ((synthesis_fullAdder hcol.1 hcol.2.1 hcol.2.2.1).comp hsyn').mono Set.Subset.rfl
        (by rw [listSet_cons]; grind) le_rfl⟩

private def addCarries {n : ℕ} : List (BFun n) → List (List (BFun n)) → List (List (BFun n))
  | [], [] => []
  | a :: as, [] => [a :: as]
  | carries, c :: rest => (carries ++ c) :: rest

private theorem totalBits_addCarries {n : ℕ} :
    ∀ (carries : List (BFun n)) (rest : List (List (BFun n))),
      totalBits (addCarries carries rest) = carries.length + totalBits rest
  | [], [] => rfl
  | _ :: _, [] => by simp only [addCarries, totalBits_cons, totalBits_nil, add_zero]
  | _, _ :: _ => by simp only [addCarries, totalBits_cons, List.length_append, add_assoc]

private theorem colsVal_addCarries {n : ℕ} :
    ∀ (carries : List (BFun n)) (rest : List (List (BFun n))) (x : Fin n → Bool),
      colsVal (addCarries carries rest) x = colSum carries x + colsVal rest x
  | [], [], _ => rfl
  | _ :: _, [], _ => by simp only [addCarries, colsVal, mul_zero, add_zero]
  | _, _ :: _, _ => by simp only [addCarries, colsVal, colSum_append, add_assoc]

private theorem colsSet_addCarries_subset {n : ℕ} :
    ∀ (carries : List (BFun n)) (rest : List (List (BFun n))),
      colsSet (addCarries carries rest) ⊆ listSet carries ∪ colsSet rest
  | [], [] => by simp only [addCarries, colsSet_nil, Set.empty_subset]
  | _ :: _, [] => by simp only [addCarries, colsSet_cons, colsSet_nil, Set.union_empty, le_rfl]
  | _, _ :: _ => fun _ hg => by
      simp only [addCarries, colsSet_cons, listSet, Set.mem_union, Set.mem_ofPred_eq,
        List.mem_append] at hg ⊢
      grind

private theorem length_addCarries_le {n : ℕ} :
    ∀ (carries : List (BFun n)) (rest : List (List (BFun n))),
      (addCarries carries rest).length ≤ rest.length + 1
  | [], [] => Nat.zero_le _
  | _ :: _, [] => le_rfl
  | carries, _ :: _ => by cases carries <;> exact Nat.le_succ _

private theorem synthesis_compressAll_aux {n : ℕ} :
    ∀ (N : ℕ) (cols : List (List (BFun n))) {s : Set (BFun n)},
      2 * totalBits cols + cols.length ≤ N →
      (fun _ => false) ∈ s → colsSet cols ⊆ s →
      ∃ (bits : List (BFun n)) (cost : ℕ),
        (∀ x, bitsListVal bits x = colsVal cols x) ∧
        cost + (if totalBits cols = 0 then 0 else 3) ≤ 5 * totalBits cols ∧
        Synthesis B2 s (listSet bits) cost
  | _, [], _, _, _, _ =>
    ⟨[], 0, fun _ => rfl, by simp only [totalBits_nil, ↓reduceIte, mul_zero, add_zero, le_rfl],
      Synthesis.of_subset (by simp only [listSet_nil, Set.empty_subset])⟩
  | N + 1, c :: rest, s, hN, hF, hcols => by
    rw [colsSet_cons, Set.union_subset_iff] at hcols
    by_cases hc_nil : c = []
    · subst hc_nil
      obtain ⟨bits', cost', hval', hcost', hsyn'⟩ :=
        synthesis_compressAll_aux N rest
          (by simp only [totalBits_cons, List.length_nil, zero_add, List.length_cons] at hN; omega)
          hF hcols.2
      exact ⟨(fun _ => false) :: bits', cost',
        fun x => by simp only [bitsListVal, b2n_false, zero_add, hval' x, colsVal, colSum_nil],
        by simpa only [totalBits_cons, List.length_nil, zero_add] using hcost',
        by simpa only [listSet_cons, zero_add] using (Synthesis.of_mem hF).union hsyn'⟩
    · obtain ⟨out, carries, cost₁, hval₁, hcost₁, hsyn₁⟩ :=
        synthesis_reduceCol_aux c.length c le_rfl hF hcols.1
      simp only [hc_nil, ↓reduceIte] at hcost₁
      have := List.length_pos_of_ne_nil hc_nil
      have := totalBits_addCarries carries rest
      have := length_addCarries_le carries rest
      obtain ⟨bits', cost₂, hval₂, hcost₂, hsyn₂⟩ :=
        synthesis_compressAll_aux N (addCarries carries rest)
          (by simp only [totalBits_cons, List.length_cons] at hN; omega) (Set.mem_union_left _ hF)
          ((colsSet_addCarries_subset carries rest).trans (Set.union_subset
            (Set.subset_union_right.trans Set.subset_union_right)
            (hcols.2.trans Set.subset_union_left)))
      exact ⟨out :: bits', cost₁ + cost₂, fun x => by
          have := hval₁ x
          simp only [bitsListVal, hval₂ x, colsVal_addCarries, colsVal]
          omega,
        by
          simp only [totalBits_cons, show c.length + totalBits rest ≠ 0 by omega, ↓reduceIte]
          split_ifs at hcost₂ <;> omega,
        (hsyn₁.comp hsyn₂).mono Set.Subset.rfl (listSet_cons out bits' ▸ Set.union_subset
          (Set.subset_union_left.trans Set.subset_union_left) Set.subset_union_right) le_rfl⟩

private theorem bitsListVal_append_replicate_false {n : ℕ} (bits : List (BFun n)) (m : ℕ)
    (x : Fin n → Bool) :
    bitsListVal (bits ++ List.replicate m (fun _ => false)) x = bitsListVal bits x := by
  induction bits with
  | nil =>
    simp only [List.nil_append]
    induction m <;> simp [List.replicate_succ, *]
  | cons _ _ ih => simp [ih]

private theorem bitsListVal_take_of_lt {n : ℕ} :
    ∀ (L : ℕ) (bits : List (BFun n)) (x : Fin n → Bool),
      bitsListVal bits x < 2 ^ L → bitsListVal (bits.take L) x = bitsListVal bits x
  | 0, _, _, hlt => (Nat.lt_one_iff.mp (by simpa only [pow_zero] using hlt)).symm
  | _ + 1, [], _, _ => rfl
  | L + 1, _ :: rest, x, hlt => by
    simp only [bitsListVal, pow_succ] at hlt
    simp [bitsListVal_take_of_lt L rest x (by omega)]

/-- Compress non-empty bit columns bounded below `2 ^ L` into an exact `L`-bit representation. -/
private theorem synthesis_compressPad {n : ℕ} (cols : List (List (BFun n))) (L : ℕ)
    {s : Set (BFun n)} (hF : (fun _ => false) ∈ s) (hcols : colsSet cols ⊆ s)
    (htb : totalBits cols ≠ 0) (hlt : ∀ x, colsVal cols x < 2 ^ L) :
    ∃ (bits : List (BFun n)) (cost : ℕ),
      bits.length = L ∧
      (∀ x, bitsListVal bits x = colsVal cols x) ∧
      cost + 3 ≤ 5 * totalBits cols ∧
      Synthesis B2 s (listSet bits) cost := by
  obtain ⟨raw, cost, hval, hcost, hsyn⟩ :=
    synthesis_compressAll_aux (2 * totalBits cols + cols.length) cols le_rfl hF hcols
  exact ⟨raw.take L ++ List.replicate (L - raw.length) (fun _ => false), cost,
    by simp only [List.length_append, List.length_take, List.length_replicate]; omega,
    fun x => by rw [bitsListVal_append_replicate_false,
      bitsListVal_take_of_lt L raw x (hval x ▸ hlt x), hval x],
    by simpa only [htb, ↓reduceIte] using hcost,
    ((Synthesis.of_mem hF).union hsyn).mono Set.Subset.rfl (fun _ hg =>
      (List.mem_append.mp hg).elim (fun h => Set.mem_union_right _ (List.mem_of_mem_take h))
        fun h => (List.mem_replicate.mp h).2 ▸ Set.mem_union_left _ rfl) (by omega)⟩

/-- Shannon multiplexer tree over `sel` with 1-bit leaf functions from `{false, true, s₀, !s₀}`. -/
private theorem synthesis_muxTree {n : ℕ} :
    ∀ (sel : List (BFun n)) (s₀ : BFun n) (tbl : Bool → ℕ → Bool) {s : Set (BFun n)},
      (fun _ => false) ∈ s → (fun _ => true) ∈ s → s₀ ∈ s → (fun x => !(s₀ x)) ∈ s →
      listSet sel ⊆ s →
      Synthesis B2 s {fun x => tbl (s₀ x) (bitsListVal sel x)} (3 * (2 ^ sel.length - 1))
  | [], s₀, tbl, s, hF, hT, hs₀, hns₀, _ => by
    let leaf (f : BFun n) (hf : f ∈ s) (heq : ∀ x, tbl (s₀ x) (bitsListVal [] x) = f x) :=
      synthesis_congr (Synthesis.of_mem hf) heq (le_rfl : 0 ≤ 0)
    cases h0 : tbl false 0 <;> cases h1 : tbl true 0
    · exact leaf _ hF fun x => by cases s₀ x <;> simp only [bitsListVal, h0, h1]
    · exact leaf _ hs₀ fun x => by cases s₀ x <;> simp only [bitsListVal, h0, h1]
    · exact leaf _ hns₀ fun x => by
        cases s₀ x <;> simp only [bitsListVal, h0, h1, Bool.not_false, Bool.not_true]
    · exact leaf _ hT fun x => by cases s₀ x <;> simp only [bitsListVal, h0, h1]
  | b :: rest, s₀, tbl, s, hF, hT, hs₀, hns₀, hsel => by
    simp only [listSet_cons, Set.union_subset_iff, Set.singleton_subset_iff] at hsel
    refine synthesis_congr
      (((synthesis_muxTree rest s₀ (fun a m => tbl a (2 * m)) hF hT hs₀ hns₀ hsel.2).union
        (synthesis_muxTree rest s₀ (fun a m => tbl a (1 + 2 * m)) hF hT hs₀ hns₀ hsel.2)).trans
        (synthesis_mux (Set.mem_union_left _ hsel.1)
          (Set.mem_union_right _ (Set.mem_union_left _ rfl))
          (Set.mem_union_right _ (Set.mem_union_right _ rfl))))
      (fun x => by simp only [bitsListVal]; cases b x <;>
        simp only [b2n_false, b2n_true, Bool.false_eq_true, ↓reduceIte, zero_add]) ?_
    have := Nat.one_le_two_pow (n := rest.length)
    simp only [List.length_cons, pow_succ]
    omega

private theorem exists_b2_of_pos_bound {f a B : ℕ} {g : BitString f → Bool}
    (hpos : 1 ≤ f → complexity B2 (single g) ≤ a) (haB : a ≤ B) :
    ∃ c : Circuit (fullSignature 2 Bool) f 1, c.Computes B2 (single g) ∧ c.size ≤ B + 1 :=
  complexity_le_iff.mp <| match f, g, hpos with
    | 0, g, _ => (complexity_zero_arity_le g).trans (by omega)
    | _ + 1, _, hpos => (hpos (Nat.succ_pos _)).trans (by omega)

/-- **Sharp `B₂` compilation of an arbitrary symmetric Boolean gate (`1 ≤ k`).**
Every `k`-input (`1 ≤ k`) symmetric Boolean function `evalSym h` compiles to strictly fewer than
`8 * k` binary full-basis gates. -/
theorem complexity_evalSym_lt {k : ℕ} (hk : 1 ≤ k) (h : Fin (k + 1) → Bool) :
    complexity (fullInterpretation (k := 2)) (single (evalSym h)) < 8 * k := by
  by_cases hk1 : k = 1
  · subst hk1
    exact (synthesis_congr (g := evalSym h)
      (full_unary (n := 1) (s := inputs 1) ⟨0, rfl⟩ fun b => h ⟨b2n b, by cases b <;> decide⟩)
      fun y => by simp only [evalSym, BitString.weight_eq_sum_toNat, Fin.sum_univ_one,
        b2n_eq_toNat]).complexity_le.trans_lt (by omega)
  · set L := Nat.clog 2 (k + 1)
    have hL2 : 2 ≤ L := Nat.succ_le_of_lt ((Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by omega))
    have hpow_le_k : 2 ^ (L - 1) ≤ k :=
      Nat.le_of_lt_succ ((Nat.lt_clog_iff_pow_lt one_lt_two).mp (by omega : L - 1 < L))
    let col0 : List (BFun k) := (List.finRange k).map fun i y => y i
    have htb : totalBits [col0] = k := by
      simp only [totalBits_cons, totalBits_nil, col0, List.length_map, List.length_finRange,
        add_zero]
    have hcol (y : BitString k) : colsVal [col0] y = BitString.weight y := by
      simp only [colsVal, colSum, col0, List.map_map, Function.comp_def, b2n_eq_toNat,
        BitString.weight_eq_sum_toNat, Fin.sum_univ_def, mul_zero, add_zero]
    obtain ⟨bits, cost₁, hbits_len, hbits_val, hcost₁, hsyn₁⟩ :=
      synthesis_compressPad [col0] L (s := inputs k ∪ ({fun _ => false} ∪ {fun _ => true}))
        (Set.mem_union_right _ (Set.mem_union_left _ rfl))
        (by
          rw [colsSet_cons, colsSet_nil, Set.union_empty]
          exact fun _ hg =>
            let ⟨i, _, hi⟩ := List.mem_map.mp hg
            hi ▸ Set.mem_union_left _ ⟨i, rfl⟩)
        (by omega) (fun y => (hcol y ▸ Nat.lt_succ_of_le (BitString.weight_le_length y)).trans_le
          (Nat.le_pow_clog one_lt_two (k + 1)))
    obtain ⟨s₀, rest, rfl⟩ := List.exists_cons_of_ne_nil (l := bits) fun h =>
      absurd (h ▸ hbits_len) (by simp only [List.length_nil]; omega)
    let s₁ := inputs k ∪ (({fun _ => false} ∪ {fun _ => true}) ∪ listSet (s₀ :: rest))
    have hs₀ : s₀ ∈ s₁ := Set.mem_union_right _ (Set.mem_union_right _ (List.mem_cons_self ..))
    let tbl : Bool → ℕ → Bool := fun a m =>
      if hlt : b2n a + 2 * m < k + 1 then h ⟨b2n a + 2 * m, hlt⟩ else false
    have hmux := synthesis_muxTree rest s₀ tbl (s := s₁ ∪ {fun x => !(s₀ x)})
      (by simp only [s₁, Set.mem_union, Set.mem_singleton_iff, true_or, or_true])
      (by simp only [s₁, Set.mem_union, Set.mem_singleton_iff, true_or, or_true])
      (Set.mem_union_left _ hs₀) (Set.mem_union_right _ rfl)
      (fun _ hg => Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_union_right _
        (List.mem_cons_of_mem s₀ hg))))
    have hrest : rest.length = L - 1 := by simp only [List.length_cons] at hbits_len; omega
    refine (synthesis_congr (g := evalSym h)
      ((((Synthesis.full_const false).union (Synthesis.full_const true)).comp hsyn₁).trans
        ((full_unary hs₀ not).trans hmux)) fun x => by
          have hwt : b2n (s₀ x) + 2 * bitsListVal rest x = BitString.weight x :=
            (hbits_val x).trans (hcol x)
          simp only [tbl, hwt, Nat.lt_succ_of_le (BitString.weight_le_length x), ↓reduceDIte,
            evalSym]).complexity_le.trans_lt ?_
    rw [hrest]
    omega

/-! ### Integer-weight `LTF` and `ETHR` compilation -/

private theorem colsVal_buildCols {f : ℕ} (u : Fin f → ℕ) (z : Fin f → BFun f) :
    ∀ (B : ℕ) (x : BitString f), (∀ i, u i < 2 ^ B) →
      colsVal ((List.range B).map fun b =>
        ((List.finRange f).filter fun i => (u i).testBit b).map fun i => z i) x =
      ∑ i : Fin f, u i * b2n (z i x) := by
  have hcol (k : ℕ) (x : BitString f) :
      colSum (((List.finRange f).filter fun i => (u i).testBit k).map fun i => z i) x =
        ∑ i : Fin f, ((u i).testBit k).toNat * b2n (z i x) := by
    rw [colSum, List.map_map, ← List.sum_toFinset _ ((List.nodup_finRange f).filter _),
      List.toFinset_filter, List.toFinset_finRange, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by cases (u i).testBit k <;> simp
  have haux (B : ℕ) : ∀ (offset : ℕ) (x : BitString f),
      colsVal ((List.range' offset B).map fun b =>
        ((List.finRange f).filter fun i => (u i).testBit b).map z) x =
      ∑ i : Fin f,
        (∑ b ∈ Finset.range B, 2 ^ b * ((u i).testBit (offset + b)).toNat) * b2n (z i x) := by
    induction B with
    | zero => intro _ _; simp only [List.range'_zero, List.map_nil, colsVal, Finset.range_zero,
        Finset.sum_empty, zero_mul, Finset.sum_const_zero]
    | succ B ih =>
      intro offset x
      rw [List.range'_succ, List.map_cons, colsVal, hcol, ih (offset + 1) x, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range_succ', add_zero, pow_zero, one_mul, add_mul, add_comm, ← mul_assoc,
        Finset.mul_sum]
      exact congrArg (· + _) (congrArg (· * _) (Finset.sum_congr rfl fun b _ => by
        rw [Nat.add_right_comm, Nat.add_assoc, pow_succ', mul_assoc]))
  intro B x hu
  rw [List.range_eq_range', haux B 0 x]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [zero_add, ← Fin.sum_univ_eq_sum_range, Nat.sum_two_pow_mul_testBit (hu i)]

private theorem bitIndices_length_pos {m : ℕ} (hm : m ≠ 0) : 0 < m.bitIndices.length :=
  List.length_pos_of_ne_nil fun hnil => hm
    (by simpa only [hnil, List.map_nil, List.sum_nil] using (Nat.sum_map_two_pow_bitIndices m).symm)

private theorem synthesis_literals {f : ℕ} (w : Fin f → ℤ) :
    Synthesis B2 (inputs f) (Set.range fun i y => if w i < 0 then !(y i) else y i)
      (∑ i : Fin f, (w i).natAbs.bitIndices.length) :=
  Synthesis.family _ _ fun i => by
    have hi : (fun y : BitString f => y i) ∈ inputs f := ⟨i, rfl⟩
    split_ifs with h
    · exact (full_unary hi not).mono Set.Subset.rfl Set.Subset.rfl
        (bitIndices_length_pos (Int.natAbs_ne_zero.mpr h.ne))
    · exact (Synthesis.of_mem hi).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)

private theorem shifted_sum_eq {f : ℕ} (w : Fin f → ℤ) (y : BitString f) :
    (∑ i : Fin f, if y i then w i else 0) +
        ((∑ i : Fin f, if w i < 0 then (w i).natAbs else 0 : ℕ) : ℤ) =
      ((∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i) : ℕ) : ℤ) := by
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hwi : w i < 0
  · cases y i <;> simp [hwi, abs_of_neg hwi]
  · cases y i <;> simp [hwi, abs_of_nonneg (not_lt.mp hwi)]

private theorem weightedSum_lt_two_pow {f : ℕ} (w : Fin f → ℤ) (y : BitString f) :
    (∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i)) <
      2 ^ (Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1) :=
  lt_of_le_of_lt
    (Finset.sum_le_sum fun i _ =>
      (Nat.mul_le_mul_left _ (by cases if w i < 0 then !(y i) else y i <;> decide)).trans_eq
        (mul_one _))
    (Nat.lt_pow_succ_log_self one_lt_two _)

private theorem synthesis_weightedSumBits {f : ℕ} (w : Fin f → ℤ) (hnonzero : ∃ i, w i ≠ 0) :
    let M := Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1
    let S : BitString f → ℕ := fun y =>
      ∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i)
    ∃ (bits : List (BFun f)) (cost : ℕ),
      bits.length = M ∧
      (∀ y, bitsListVal bits y = S y) ∧
      cost + 1 ≤ 6 * ∑ i : Fin f, (w i).natAbs.bitIndices.length ∧
      Synthesis B2 (inputs f) (({fun _ => false} ∪ {fun _ => true}) ∪ listSet bits) cost := by
  intro M S
  have hu_lt (i : Fin f) : (w i).natAbs < 2 ^ M :=
    (Finset.single_le_sum (f := fun j : Fin f => (w j).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans_lt (Nat.lt_pow_succ_log_self one_lt_two _)
  let z : Fin f → BFun f := fun i y => if w i < 0 then !(y i) else y i
  let cols : List (List (BFun f)) := (List.range M).map fun b =>
    ((List.finRange f).filter fun i => ((w i).natAbs).testBit b).map fun i => z i
  have htb : totalBits cols = ∑ i : Fin f, (w i).natAbs.bitIndices.length := by
    simp only [totalBits, cols, List.map_map]
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range,
      Finset.sum_congr rfl fun b _ =>
        show (List.length ∘ fun b => (((List.finRange f).filter fun i =>
            (w i).natAbs.testBit b).map z)) b = ∑ i : Fin f, ((w i).natAbs.testBit b).toNat by
          simp only [Function.comp_apply, List.length_map]
          rw [← List.toFinset_card_of_nodup ((List.nodup_finRange f).filter _),
            List.toFinset_filter, List.toFinset_finRange, Finset.card_filter]
          exact Finset.sum_congr rfl fun i _ => by cases (w i).natAbs.testBit b <;> rfl,
      Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Nat.sum_testBit_eq_length_bitIndices (hu_lt i)
  obtain ⟨bits, cost₁, hlen, hval₁, hcost₁, hsyn₁⟩ :=
    synthesis_compressPad cols M
      (s := inputs f ∪ (({fun _ => false} ∪ {fun _ => true}) ∪ Set.range z))
      (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_left _ rfl)))
      (fun _ ⟨_, hc, hg⟩ =>
        let ⟨_, _, hc⟩ := List.mem_map.mp hc
        let ⟨i, _, hi⟩ := List.mem_map.mp (hc ▸ hg)
        hi ▸ Set.mem_union_right _ (Set.mem_union_right _ ⟨i, rfl⟩))
      (let ⟨i, hi⟩ := hnonzero
       (htb ▸ Finset.sum_pos' (fun _ _ => Nat.zero_le _)
         ⟨i, Finset.mem_univ _, bitIndices_length_pos (Int.natAbs_ne_zero.mpr hi)⟩).ne')
      (fun y => colsVal_buildCols (fun i => (w i).natAbs) z M y hu_lt ▸
        weightedSum_lt_two_pow w y)
  exact ⟨bits, 2 + (∑ i : Fin f, (w i).natAbs.bitIndices.length) + cost₁, hlen,
    fun y => (hval₁ y).trans (colsVal_buildCols (fun i => (w i).natAbs) z M y hu_lt),
    by omega,
    ((((Synthesis.full_const false).union (Synthesis.full_const true)).union
      (synthesis_literals w)).comp hsyn₁).mono Set.Subset.rfl
      (Set.union_subset (Set.subset_union_left.trans Set.subset_union_left)
        Set.subset_union_right) le_rfl⟩

private theorem complexity_weightedCmp_le {f : ℕ} (w : Fin f → ℤ) (pred : ℕ → Bool)
    (hpred : ∀ (bits : List (BFun f)) {s : Set (BFun f)},
      bits.length = Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1 →
      (fun _ => true) ∈ s → listSet bits ⊆ s →
      Synthesis B2 s {fun y => pred (bitsListVal bits y)} bits.length) :
    complexity B2
      (single fun y : BitString f =>
        pred (∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i))) ≤
      6 * (∑ i : Fin f, (w i).natAbs.bitIndices.length) +
        Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1 := by
  by_cases hall : ∀ i, w i = 0
  · exact complexity_of_const (pred 0)
      (fun y => congrArg pred (Finset.sum_eq_zero fun i _ => by simp [hall i])) (by omega)
  · push Not at hall
    obtain ⟨bits, cost₁, hlen, hval, hcost₁, hsyn₁⟩ := synthesis_weightedSumBits w hall
    exact (synthesis_congr (hsyn₁.trans (hpred bits hlen
      (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
      (Set.subset_union_right.trans Set.subset_union_right)))
      (fun y => congrArg pred (hval y).symm)).complexity_le.trans (by omega)

/-- Shifted-sum overflow/range bridge for `w : Fin f → ℤ`:
either every input has `θ < ∑ i, if y i then w i else 0`, or every input has
`(∑ i, if y i then w i else 0) < θ`, or there is a shifted natural threshold
`t < 2 ^ (Nat.log 2 (∑ i, (w i).natAbs) + 1)` with `(∑ i, if y i then w i else 0) - θ`
matching the shifted nonnegative sum minus `t`. -/
private theorem shifted_threshold_trichotomy {f : ℕ} (w : Fin f → ℤ) (θ : ℤ) :
    (∀ y : BitString f, θ < ∑ i : Fin f, if y i then w i else 0) ∨
    (∀ y : BitString f, (∑ i : Fin f, if y i then w i else 0) < θ) ∨
    ∃ t : ℕ, t < 2 ^ (Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1) ∧
      ∀ y : BitString f,
        (∑ i : Fin f, if y i then w i else 0) - θ =
          ((∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i) : ℕ) : ℤ) - t := by
  set M := Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1
  set T : ℤ := θ + ((∑ i : Fin f, if w i < 0 then (w i).natAbs else 0 : ℕ) : ℤ)
  by_cases hneg : T < 0
  · exact Or.inl fun y => by have := shifted_sum_eq w y; omega
  · by_cases hbig : ((2 ^ M : ℕ) : ℤ) ≤ T
    · exact Or.inr <| Or.inl fun y => by
        have := shifted_sum_eq w y
        have : ((∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i) : ℕ) : ℤ) <
            (2 ^ M : ℕ) := by exact_mod_cast weightedSum_lt_two_pow w y
        omega
    · exact Or.inr <| Or.inr ⟨T.toNat, by omega, fun y => by
        have := shifted_sum_eq w y
        omega⟩

/-- Original sparse `B₂` compilation bound for an arbitrary integer-weight linear threshold gate.
Complementing each negative literal costs one gate covered by a set bit of its magnitude, column
compression costs at most five gates per set bit, and constant comparison costs the bit width
`Nat.log 2 (∑ i, (w i).natAbs) + 1` of the total weight magnitude. -/
theorem complexity_evalLTF_le_popcount {f : ℕ} (w : Fin f → ℤ) (θ : ℤ) :
    complexity (fullInterpretation (k := 2)) (single (evalLTF w θ)) ≤
      6 * (∑ i : Fin f, (w i).natAbs.bitIndices.length) +
        Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1 := by
  rcases shifted_threshold_trichotomy w θ with hgt | hlt | ⟨t, ht, hdiff⟩
  · exact complexity_of_const true (fun y => decide_eq_true (hgt y).le) (by omega)
  · exact complexity_of_const false (fun y => decide_eq_false (not_le.mpr (hlt y))) (by omega)
  · rw [show evalLTF w θ = fun y => decide (t ≤
        ∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i)) from funext fun y => by
      have := hdiff y; simp only [evalLTF, decide_eq_decide]; omega]
    exact complexity_weightedCmp_le w (fun m => decide (t ≤ m))
      (fun bits {_} hlen hT hbits => synthesis_cmpGe bits t hT hbits (hlen ▸ ht))

/-- Original sparse `B₂` compilation bound for an arbitrary integer-weight exact threshold gate.
Complementing each negative literal costs one gate covered by a set bit of its magnitude, column
compression costs at most five gates per set bit, and equality comparison costs the bit width
`Nat.log 2 (∑ i, (w i).natAbs) + 1` of the total weight magnitude. -/
theorem complexity_evalETHR_le_popcount {f : ℕ} (w : Fin f → ℤ) (θ : ℤ) :
    complexity (fullInterpretation (k := 2)) (single (evalETHR w θ)) ≤
      6 * (∑ i : Fin f, (w i).natAbs.bitIndices.length) +
        Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1 := by
  rcases shifted_threshold_trichotomy w θ with hgt | hlt | ⟨t, ht, hdiff⟩
  · exact complexity_of_const false (fun y => decide_eq_false (hgt y).ne') (by omega)
  · exact complexity_of_const false (fun y => decide_eq_false (hlt y).ne) (by omega)
  · rw [show evalETHR w θ = fun y => decide (
        (∑ i : Fin f, (w i).natAbs * b2n (if w i < 0 then !(y i) else y i)) = t) from
      funext fun y => by have := hdiff y; simp only [evalETHR, decide_eq_decide]; omega]
    exact complexity_weightedCmp_le w (fun m => decide (m = t))
      (fun bits {_} hlen hT hbits => synthesis_cmpEq bits t hT hbits (hlen ▸ ht))

private theorem popcount_cost_lt {f W : ℕ} (hf : 1 ≤ f) {w : Fin f → ℤ}
    (hw : ∀ i, (w i).natAbs ≤ W) :
    6 * (∑ i : Fin f, (w i).natAbs.bitIndices.length) +
      Nat.log 2 (∑ i : Fin f, (w i).natAbs) + 1 < 8 * f * (Nat.log 2 W + 1) := by
  set B := Nat.log 2 W + 1
  have hu_lt (i : Fin f) : (w i).natAbs < 2 ^ B :=
    (hw i).trans_lt (Nat.lt_pow_succ_log_self one_lt_two W)
  have hp : (∑ i : Fin f, (w i).natAbs.bitIndices.length) ≤ f * B := by
    simpa using Finset.sum_le_card_nsmul Finset.univ
      (fun i : Fin f => (w i).natAbs.bitIndices.length) B fun i _ => by
        rw [← Nat.sum_testBit_eq_length_bitIndices (hu_lt i)]
        simpa using Finset.sum_le_card_nsmul (Finset.range B)
          (fun b => ((w i).natAbs.testBit b).toNat) 1 fun b _ => Bool.toNat_le _
  have hfB : f ≤ f * B := Nat.le_mul_of_pos_right f (Nat.succ_pos _)
  have hBfB : B ≤ f * B := Nat.le_mul_of_pos_left B hf
  rw [mul_assoc]
  by_cases hS : (∑ i : Fin f, (w i).natAbs) = 0
  · simp only [hS, Nat.log_zero_right]; omega
  · have hsum_le : (∑ i : Fin f, (w i).natAbs) ≤ f * (2 ^ B - 1) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun i : Fin f => (w i).natAbs)
        (2 ^ B - 1) fun i _ => Nat.le_sub_one_of_lt (hu_lt i)
    have := Nat.log_lt_of_lt_pow hS (x := f - 1 + B) <| by
      rw [pow_add]
      exact (hsum_le.trans_lt (Nat.mul_lt_mul_of_pos_left
        (Nat.sub_lt (Nat.two_pow_pos B) one_pos) hf)).trans_le
        (Nat.mul_le_mul_right _ (by have := Nat.lt_two_pow_self (n := f - 1); omega))
    omega

/-- **Sharp `B₂` compilation of a bounded-weight integer `LTF` gate (`1 ≤ f`).**
Every `f`-input (`1 ≤ f`) integer-weight linear threshold function `evalLTF w θ` with
`∀ i, (w i).natAbs ≤ W` has binary full-basis complexity strictly less than
`8 * f * (Nat.log 2 W + 1)`. -/
theorem complexity_evalLTF_lt {f W : ℕ} (hf : 1 ≤ f) (w : Fin f → ℤ)
    (hw : ∀ i, (w i).natAbs ≤ W) (θ : ℤ) :
    complexity (fullInterpretation (k := 2)) (single (evalLTF w θ)) <
      8 * f * (Nat.log 2 W + 1) :=
  (complexity_evalLTF_le_popcount w θ).trans_lt (popcount_cost_lt hf hw)

/-- **Sharp `B₂` compilation of a bounded-weight integer exact threshold gate (`1 ≤ f`).**
Every `f`-input (`1 ≤ f`) integer-weight exact threshold function `evalETHR w θ` with
`∀ i, (w i).natAbs ≤ W` has binary full-basis complexity strictly less than
`8 * f * (Nat.log 2 W + 1)`. -/
theorem complexity_evalETHR_lt {f W : ℕ} (hf : 1 ≤ f) (w : Fin f → ℤ)
    (hw : ∀ i, (w i).natAbs ≤ W) (θ : ℤ) :
    complexity (fullInterpretation (k := 2)) (single (evalETHR w θ)) <
      8 * f * (Nat.log 2 W + 1) :=
  (complexity_evalETHR_le_popcount w θ).trans_lt (popcount_cost_lt hf hw)

/-! ### Part 1: Real-weight `LTF` compilation and unbounded-depth total-fan-in simulation -/

/-- **Full-basis `B₂` compilation of an arbitrary real-weight `LTF` gate (`1 ≤ f`).**
Every `f`-input (`1 ≤ f`) linear threshold function `ltfEval w θ` with arbitrary real weights
`w : Fin f → ℝ` and threshold `θ : ℝ` has binary full-basis complexity strictly less than
`8 * f * (ltfBitWidth f + 1)` (`= 8 * f * (f * (Nat.log 2 (f + 1) + 1) + 1)`). -/
theorem complexity_ltfEval_lt {f : ℕ} (hf : 1 ≤ f) (w : Fin f → ℝ) (θ : ℝ) :
    complexity (fullInterpretation (k := 2)) (single (ltfEval w θ)) <
      8 * f * (ltfBitWidth f + 1) := by
  obtain ⟨w_int, θ_int, heq, _, _, hw, _, _⟩ := exists_intLtfEval_eq_ltfEval w θ
  have hfn : ltfEval w θ = evalLTF w_int θ_int := funext fun x => by
    rw [← heq x, intLtfEval, evalLTF, decide_eq_decide]
    rw [Finset.sum_congr rfl fun i _ =>
      show w_int i * (x i).toNat = if x i then w_int i else 0 by cases x i <;> simp]
  rw [hfn, ← Nat.log_pow one_lt_two (ltfBitWidth f)]
  exact complexity_evalLTF_lt hf w_int (fun i => (hw i).trans (factorial_succ_le_two_pow f)) θ_int

/-- **Uniform full-basis `B₂` compilation of an arbitrary real-weight `LTF` gate (`∀ f : ℕ`).**
For every `f : ℕ`, `w : Fin f → ℝ`, and `θ : ℝ`, `ltfEval w θ` is computed by a binary full-basis
circuit of at most `max 1 (8 * f * (ltfBitWidth f + 1))` gates. -/
theorem complexity_ltfEval_le {f : ℕ} (w : Fin f → ℝ) (θ : ℝ) :
    complexity (fullInterpretation (k := 2)) (single (ltfEval w θ)) ≤
      max 1 (8 * f * (ltfBitWidth f + 1)) := by
  rcases Nat.eq_zero_or_pos f with rfl | hf
  · exact (complexity_zero_arity_le _).trans (le_max_left _ _)
  · exact (complexity_ltfEval_lt hf w θ).le.trans (le_max_right _ _)

private theorem ltfBitWidth_mono : Monotone ltfBitWidth := fun _ _ hab =>
  Nat.mul_le_mul hab (Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right hab 1)) 1)

/-- Per-gate `B₂` simulation budget for an arbitrary real-weight threshold operation
`op : WeightedThreshold.Op`. -/
@[expose]
def realLtfGateCost (op : Op) : ℕ :=
  8 * op.arity * (ltfBitWidth op.arity + 1) + 1

/-- `fullInterpretation (k := 2)` simulates every arbitrary real-weight threshold operation of
`WeightedThreshold.interpretation` within `realLtfGateCost op` binary gates. -/
theorem fullInterpretation_simulatesWithCost_weightedThreshold :
    (fullInterpretation (k := 2)).SimulatesWithCost interpretation realLtfGateCost := fun op => by
  rw [show interpretation op = ltfEval op.weight op.threshold from
    funext (interpretation_eq_ltfEval op)]
  exact complexity_le_iff.mp ((complexity_ltfEval_le op.weight op.threshold).trans (by
    rw [realLtfGateCost]; omega))

private theorem program_cost_realLtf_le_of_fanInAtMost {n g F : ℕ}
    (p : Program signature n g) (hF : p.FanInAtMost F) :
    p.cost realLtfGateCost ≤ 8 * (ltfBitWidth F + 1) * p.cost signature.Arity + g := by
  induction p with
  | empty => simp
  | gate q line ih =>
    have hq := ih hF.1
    have hgate : realLtfGateCost line.op ≤ 8 * (ltfBitWidth F + 1) * line.op.arity + 1 :=
      mul_right_comm 8 _ _ ▸ Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.add_le_add_right (ltfBitWidth_mono hF.2) 1)) 1
    rw [Program.cost_gate, Program.cost_gate, Nat.mul_add]
    exact (Nat.add_le_add hq hgate).trans_eq (by dsimp only [signature]; omega)

/-- **Unbounded-depth arbitrary real-weight `LTF` circuit compilation.**
Every unbounded-depth real-weight threshold circuit `c : Circuit WeightedThreshold.signature n m`
whose gates have fan-in at most `F` (`c.FanInAtMost F`) compiles to an equivalent binary full-basis
circuit of size at most `8 * (ltfBitWidth F + 1) * c.totalFanIn + c.size`
(`= O(c.totalFanIn * F * log (F + 2) + c.size)` binary gates, completely independent of the real
weights). -/
theorem complexity_le_weightedThreshold_totalFanIn {F n m : ℕ}
    {f : (Fin n → Bool) → Fin m → Bool} (c : Circuit signature n m) (hF : c.FanInAtMost F)
    (hc : c.Computes interpretation f) :
    complexity (fullInterpretation (k := 2)) f ≤
      8 * (ltfBitWidth F + 1) * c.totalFanIn + c.size := by
  obtain ⟨d, hdeval, hdsize⟩ := c.exists_simulationWithCost realLtfGateCost
    fullInterpretation_simulatesWithCost_weightedThreshold
  exact (complexity_le_of_computes d fun x => (congrFun hdeval x).trans (hc x)).trans
    (hdsize.trans (program_cost_realLtf_le_of_fanInAtMost c.program hF))

/-! ### Part 2: Unbounded-weight modular threshold (`MOD_{q, ∞}`) and modular range compilation -/

/-- Unbounded-weight modular threshold gate `MOD_{q, ∞}`: outputs `true` iff
`(∑ i, if x i then w i else 0) ≡ θ [ZMOD q]`. -/
@[expose]
def evalMod {f : ℕ} (q : ℕ) (w : Fin f → ℤ) (θ : ℤ) (x : BitString f) : Bool :=
  decide ((∑ i : Fin f, if x i then w i else 0) ≡ θ [ZMOD (q : ℤ)])

/-- Unbounded-weight modular range gate: outputs `true` iff the canonical residue
`(((∑ i, if x i then w i else 0) - θ) % (q : ℤ)).toNat` lies in `[lo, hi)` (for `q ≥ 1`; for
`q = 0`, `Int.emod` is the identity and `.toNat` clamps non-positive values to `0`). -/
@[expose]
def evalModRange {f : ℕ} (q : ℕ) (w : Fin f → ℤ) (θ : ℤ) (lo hi : ℕ) (x : BitString f) : Bool :=
  let r := (((∑ i : Fin f, if x i then w i else 0) - θ) % (q : ℤ)).toNat
  decide (lo ≤ r ∧ r < hi)

/-- For every `q ≥ 1`, `evalMod q w θ` coincides with `evalModRange q w θ 0 1`. -/
theorem evalMod_eq_evalModRange {f : ℕ} {q : ℕ} (hq : 1 ≤ q) (w : Fin f → ℤ) (θ : ℤ) :
    evalMod q w θ = evalModRange q w θ 0 1 := funext fun x => by
  simp only [evalMod, evalModRange, decide_eq_decide]
  rw [Int.modEq_comm, Int.modEq_iff_dvd, Int.dvd_iff_emod_eq_zero]
  have := Int.emod_nonneg ((∑ i : Fin f, if x i then w i else 0) - θ) (by omega : (q : ℤ) ≠ 0)
  omega

private theorem toNat_emod_lt {q : ℕ} (hq : 0 < q) (z : ℤ) :
    (z % (q : ℤ)).toNat < q := by
  have := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < q)
  omega

/-! #### Carry-safe modular residue synthesis over `fullInterpretation (k := 2)` -/

private theorem b2n_decide_mod_two (k : ℕ) : b2n (decide (k % 2 = 1)) = k % 2 := by
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

private def constBits {n : ℕ} : ℕ → ℕ → List (BFun n)
  | 0, _ => []
  | B + 1, c => (fun _ => decide (c % 2 = 1)) :: constBits B (c / 2)

private theorem constBits_length {n : ℕ} :
    ∀ (B c : ℕ), (constBits (n := n) B c).length = B
  | 0, _ => rfl
  | B + 1, c => by simp only [constBits, List.length_cons, constBits_length B (c / 2)]

private theorem constBits_subset {n : ℕ} {s : Set (BFun n)}
    (hF : (fun _ => false) ∈ s) (hT : (fun _ => true) ∈ s) :
    ∀ (B c : ℕ), listSet (constBits B c) ⊆ s
  | 0, _ => by simp only [constBits, listSet_nil, Set.empty_subset]
  | B + 1, c => by
    rw [constBits, listSet_cons]
    exact Set.union_subset (by cases decide (c % 2 = 1) <;> simpa)
      (constBits_subset hF hT B (c / 2))

private theorem bitsListVal_constBits {n : ℕ} :
    ∀ (B c : ℕ) (x : Fin n → Bool), c < 2 ^ B → bitsListVal (constBits B c) x = c
  | 0, _, _, hc => (Nat.lt_one_iff.mp (by simpa only [pow_zero] using hc)).symm
  | B + 1, c, x, hc => by
    simp only [pow_succ] at hc
    simp only [constBits, bitsListVal, b2n_decide_mod_two,
      bitsListVal_constBits B (c / 2) x (by omega)]
    omega

/-- Ripple-carry addition of `c` (if `u = none`, `2` gates/bit) or `if g x then c else 0`
(if `u = some g`, `5` gates/bit) plus `cin` to `acc`. -/
private theorem synthesis_rippleAdd {n : ℕ} (u : Option (BFun n)) :
    ∀ (acc : List (BFun n)) (c : ℕ) (cin : BFun n) {s : Set (BFun n)},
      (∀ g ∈ u, g ∈ s) → listSet acc ⊆ s → cin ∈ s → c < 2 ^ acc.length →
      ∃ (out : List (BFun n)) (cout : BFun n),
        out.length = acc.length ∧
        (∀ x, bitsListVal out x + 2 ^ acc.length * b2n (cout x) =
          bitsListVal acc x + u.elim c (fun g => if g x then c else 0) + b2n (cin x)) ∧
        Synthesis B2 s ({cout} ∪ listSet out) (u.elim 2 (fun _ => 5) * acc.length)
  | [], _, cin, _, _, _, hcin, hc => by
    obtain rfl := Nat.lt_one_iff.mp (by simpa only [List.length_nil, pow_zero] using hc)
    exact ⟨[], cin, rfl, fun _ => by cases u <;> simp only [Option.elim, bitsListVal,
      List.length_nil, pow_zero, one_mul, zero_add, ite_self, add_zero],
      by
        simpa only [listSet_nil, Set.union_empty, List.length_nil, mul_zero] using
          Synthesis.of_mem hcin⟩
  | a :: rest, c, cin, s, hu, hacc, hcin, hc => by
    simp only [listSet_cons, Set.union_subset_iff, Set.singleton_subset_iff] at hacc
    obtain ⟨sm, cy, hval₁, hstep⟩ : ∃ sm cy : BFun n,
        (∀ x, b2n (sm x) + 2 * b2n (cy x) =
          b2n (a x) + u.elim (c % 2) (fun g => if g x then c % 2 else 0) + b2n (cin x)) ∧
        Synthesis B2 s ({sm} ∪ {cy}) (u.elim 2 fun _ => 5) := match u, hu with
      | none, _ =>
        let kb := decide (c % 2 = 1)
        ⟨fun x => faSum (a x) kb (cin x), fun x => faCarry (a x) kb (cin x),
          fun x => by
            simpa only [Option.elim, kb, b2n_decide_mod_two] using fa_spec (a x) kb (cin x),
          (full_bin_mem hacc.1 hcin (faSum · kb ·)).union
            (full_bin_mem hacc.1 hcin (faCarry · kb ·))⟩
      | some g, hu => match Nat.mod_two_eq_zero_or_one c with
        | Or.inl h => ⟨fun x => xor (a x) (cin x), fun x => a x && cin x,
            fun x => by simpa only [Option.elim, h, ite_self, add_zero] using ha_spec (a x) (cin x),
            ((full_bin_mem hacc.1 hcin xor).union (full_bin_mem hacc.1 hcin and)).mono
              Set.Subset.rfl Set.Subset.rfl (by dsimp only [Option.elim]; omega)⟩
        | Or.inr h => ⟨fun x => faSum (a x) (g x) (cin x), fun x => faCarry (a x) (g x) (cin x),
            fun x => by simpa only [Option.elim, h, b2n] using fa_spec (a x) (g x) (cin x),
            synthesis_fullAdder hacc.1 (hu g rfl) hcin⟩
    obtain ⟨out', cout, hlen', hval', hsyn'⟩ :=
      synthesis_rippleAdd u rest (c / 2) cy (s := s ∪ ({sm} ∪ {cy}))
        (fun g hg => Set.mem_union_left _ (hu g hg)) (hacc.2.trans Set.subset_union_left)
        (Set.mem_union_right _ (Set.mem_union_right _ rfl))
        (by simp only [List.length_cons, pow_succ] at hc; omega)
    refine ⟨sm :: out', cout, by simp only [List.length_cons, hlen'], fun x => ?_,
      (hstep.comp hsyn').mono Set.Subset.rfl (by rw [listSet_cons]; grind)
        (by simp only [List.length_cons, Nat.mul_succ]; omega)⟩
    have hv₁ := hval₁ x
    have hv' := hval' x
    simp only [bitsListVal, List.length_cons, pow_succ', mul_assoc]
    cases u <;> dsimp only [Option.elim] at hv₁ hv' ⊢
    · omega
    · split_ifs at hv₁ hv' ⊢ <;> omega

/-- Bitwise `2`-to-`1` multiplexer across two equal-length bit lists in `3 * lo.length` gates. -/
private theorem synthesis_muxList {n : ℕ} :
    ∀ (lo hi : List (BFun n)) (sel : BFun n) {s : Set (BFun n)},
      lo.length = hi.length → sel ∈ s → listSet lo ⊆ s → listSet hi ⊆ s →
      ∃ out : List (BFun n),
        out.length = lo.length ∧
        (∀ x, bitsListVal out x = if sel x then bitsListVal hi x else bitsListVal lo x) ∧
        Synthesis B2 s (listSet out) (3 * lo.length)
  | [], [], _, _, _, _, _, _ =>
    ⟨[], rfl, fun _ => by simp only [bitsListVal, ite_self],
      Synthesis.of_subset (by simp only [listSet_nil, Set.empty_subset])⟩
  | [], _ :: _, _, _, h, _, _, _ | _ :: _, [], _, _, h, _, _, _ => by simp at h
  | a :: lo', b :: hi', sel, s, hlen, hsel, hlo, hhi => by
    simp only [listSet_cons, Set.union_subset_iff, Set.singleton_subset_iff] at hlo hhi
    obtain ⟨out', hout_len, hout_val, hout_syn⟩ :=
      synthesis_muxList lo' hi' sel (Nat.succ.inj hlen) hsel hlo.2 hhi.2
    exact ⟨(fun x => if sel x then b x else a x) :: out', by simp only [List.length_cons, hout_len],
      fun x => by simp only [bitsListVal, hout_val x]; cases sel x <;>
        simp only [Bool.false_eq_true, ↓reduceIte],
      ((synthesis_mux hsel hlo.1 hhi.1).union hout_syn).mono Set.Subset.rfl
        (by rw [listSet_cons]) (by simp only [List.length_cons, Nat.mul_succ]; omega)⟩

/-- Single modular accumulation step: given `q ≥ 2`, `B = Nat.clog 2 q`, `acc` of length `B` with
`bitsListVal acc x < q`, and `c < q`, synthesizes `acc'` of length `B` with
`bitsListVal acc' x = (bitsListVal acc x + if u x then c else 0) % q` in at most `11 * B` binary
gates. -/
private theorem synthesis_modAddStep {n q c : ℕ} (hq : 2 ≤ q) (hc : c < q)
    (acc : List (BFun n)) (u : BFun n) {s : Set (BFun n)}
    (hF : (fun _ => false) ∈ s) (hacc_len : acc.length = Nat.clog 2 q)
    (hacc_lt : ∀ x, bitsListVal acc x < q) (hacc_sub : listSet acc ⊆ s) (hu : u ∈ s) :
    ∃ acc' : List (BFun n),
      acc'.length = Nat.clog 2 q ∧
      (∀ x, bitsListVal acc' x = (bitsListVal acc x + if u x then c else 0) % q) ∧
      Synthesis B2 s (listSet acc') (11 * Nat.clog 2 q) := by
  set B := Nat.clog 2 q
  have hB_pos : 1 ≤ B := Nat.clog_pos one_lt_two hq
  have hq_le : q ≤ 2 ^ B := Nat.le_pow_clog one_lt_two q
  obtain ⟨L, sB, hL_len, hL_val, hL_syn⟩ :=
    synthesis_rippleAdd (some u) acc c (fun _ => false) (fun _ h => Option.some.inj h ▸ hu)
      hacc_sub hF (hacc_len.symm ▸ hc.trans_le hq_le)
  rw [hacc_len] at hL_len hL_val hL_syn
  dsimp only [Option.elim] at hL_val hL_syn
  obtain ⟨D, cB, hD_len, hD_val, hD_syn⟩ :=
    synthesis_rippleAdd none L (2 ^ B - q) (fun _ => false) (s := s ∪ ({sB} ∪ listSet L))
      (fun _ h => nomatch h) (Set.subset_union_right.trans Set.subset_union_right)
      (Set.mem_union_left _ hF) (hL_len.symm ▸ by omega)
  rw [hL_len] at hD_len hD_val hD_syn
  dsimp only [Option.elim] at hD_val hD_syn
  let ge_q : BFun n := fun x => sB x || cB x
  obtain ⟨acc', hacc'_len, hacc'_val, hacc'_syn⟩ :=
    synthesis_muxList L D ge_q
      (s := s ∪ ((({sB} ∪ listSet L) ∪ ({cB} ∪ listSet D)) ∪ {ge_q}))
      (hL_len.trans hD_len.symm) (Set.mem_union_right _ (Set.mem_union_right _ rfl))
      (fun _ h => by simp only [Set.mem_union, h, true_or, or_true])
      (fun _ h => by simp only [Set.mem_union, h, true_or, or_true])
  rw [hL_len] at hacc'_len hacc'_syn
  refine ⟨acc', hacc'_len, fun x => ?_,
    (((hL_syn.comp hD_syn).comp (full_bin_mem
      (by simp only [Set.mem_union, Set.mem_singleton_iff, true_or, or_true])
      (by simp only [Set.mem_union, Set.mem_singleton_iff, true_or, or_true]) or)).trans
      hacc'_syn).mono Set.Subset.rfl Set.Subset.rfl (by omega)⟩
  have hvL := hL_val x
  have hvD := hD_val x
  simp only [b2n_false, add_zero] at hvL hvD
  have := hD_len ▸ bitsListVal_lt_two_pow D x
  have hS_bound : bitsListVal acc x + (if u x then c else 0) < 2 * q :=
    two_mul q ▸ Nat.add_lt_add (hacc_lt x) (show (if u x then c else 0) < q by split_ifs <;> omega)
  rw [hacc'_val x]
  rcases Bool.eq_false_or_eq_true (sB x) with hsB | hsB <;>
    rcases Bool.eq_false_or_eq_true (cB x) with hcB | hcB <;>
    simp only [ge_q, hsB, hcB, b2n_false, b2n_true, Bool.false_or, Bool.true_or, ↓reduceIte,
      Bool.false_eq_true, mul_zero, mul_one, add_zero] at hvL hvD ⊢
  · omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [hvL, Nat.mod_eq_of_lt (by omega)]

private def linSum {n : ℕ} : List (ℤ × BFun n) → (Fin n → Bool) → ℤ
  | [], _ => 0
  | (wt, u) :: rest, x => (if u x then wt else 0) + linSum rest x

private theorem synthesis_modAccumList {n q : ℕ} (hq : 2 ≤ q) :
    ∀ (ws : List (ℤ × BFun n)) (acc : List (BFun n)) (base : (Fin n → Bool) → ℤ)
      {s : Set (BFun n)},
      (fun _ => false) ∈ s →
      (∀ p ∈ ws, p.2 ∈ s) →
      acc.length = Nat.clog 2 q →
      (∀ x, bitsListVal acc x = (base x % (q : ℤ)).toNat) →
      listSet acc ⊆ s →
      ∃ acc' : List (BFun n),
        acc'.length = Nat.clog 2 q ∧
        (∀ x, bitsListVal acc' x = ((base x + linSum ws x) % (q : ℤ)).toNat) ∧
        Synthesis B2 s (listSet acc') (ws.length * (11 * Nat.clog 2 q))
  | [], acc, _, _, _, _, hlen, hval, hsub =>
    ⟨acc, hlen, fun x => by simp [linSum, hval x],
      (Synthesis.of_subset hsub).mono Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)⟩
  | (wt, u) :: rest, acc, base, s, hF, hws, hlen, hval, hsub => by
    obtain ⟨acc₁, hlen₁, hval₁, hsyn₁⟩ :=
      synthesis_modAddStep hq (toNat_emod_lt (by omega) wt) acc u hF hlen
        (fun x => hval x ▸ toNat_emod_lt (by omega) (base x)) hsub (hws _ (List.mem_cons_self ..))
    have hval₁_mod (x : Fin n → Bool) :
        bitsListVal acc₁ x = ((base x + if u x then wt else 0) % (q : ℤ)).toNat := by
      rw [hval₁ x, hval x]
      apply Int.natCast_inj.mp
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (q : ℤ) ≠ 0)), Int.natCast_emod]
      cases u x <;> simp [Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega : (q : ℤ) ≠ 0))]
    obtain ⟨acc₂, hlen₂, hval₂, hsyn₂⟩ :=
      synthesis_modAccumList hq rest acc₁ (fun x => base x + if u x then wt else 0)
        (Set.mem_union_left _ hF)
        (fun p hp => Set.mem_union_left _ (hws p (List.mem_cons_of_mem _ hp)))
        hlen₁ hval₁_mod Set.subset_union_right
    exact ⟨acc₂, hlen₂, fun x => by rw [hval₂ x, linSum, add_assoc],
      (hsyn₁.trans hsyn₂).mono Set.Subset.rfl Set.Subset.rfl
        (by simp only [List.length_cons, Nat.succ_mul]; omega)⟩

private theorem linSum_finRange {f : ℕ} (w : Fin f → ℤ) (x : Fin f → Bool) :
    linSum ((List.finRange f).map fun i => (w i, fun y : Fin f → Bool => y i)) x =
      ∑ i : Fin f, if x i then w i else 0 := by
  rw [Fin.sum_univ_def]
  induction List.finRange f with
  | nil => rfl
  | cons _ _ ih => simp [linSum, ih]

/-- Synthesize the canonical `⌈log₂ q⌉`-bit modular residue
`(((∑ i, if x i then w i else 0) - θ) % q).toNat` together with `{false, true}` in
`2 + 11 * f * Nat.clog 2 q` binary gates. -/
private theorem synthesis_modResidue {f q : ℕ} (hq : 2 ≤ q) (w : Fin f → ℤ) (θ : ℤ) :
    let B := Nat.clog 2 q
    ∃ acc : List (BFun f),
      acc.length = B ∧
      (∀ x, bitsListVal acc x =
        (((∑ i : Fin f, if x i then w i else 0) - θ) % (q : ℤ)).toNat) ∧
      Synthesis B2 (inputs f) (({fun _ => false} ∪ {fun _ => true}) ∪ listSet acc)
        (2 + 11 * f * B) := by
  intro B
  let r₀ : ℕ := ((-θ) % (q : ℤ)).toNat
  obtain ⟨acc, hlen, hval, hsyn⟩ :=
    synthesis_modAccumList hq ((List.finRange f).map fun i => (w i, fun y => y i))
      (constBits B r₀) (fun _ => -θ) (s := inputs f ∪ ({fun _ => false} ∪ {fun _ => true}))
      (Set.mem_union_right _ (Set.mem_union_left _ rfl))
      (fun _ hp => let ⟨i, _, hi⟩ := List.mem_map.mp hp; hi ▸ Set.mem_union_left _ ⟨i, rfl⟩)
      (constBits_length B r₀)
      (fun x => bitsListVal_constBits B r₀ x
        ((toNat_emod_lt (by omega) (-θ)).trans_le (Nat.le_pow_clog one_lt_two q)))
      (constBits_subset (Set.mem_union_right _ (Set.mem_union_left _ rfl))
        (Set.mem_union_right _ (Set.mem_union_right _ rfl)) B r₀)
  exact ⟨acc, hlen, fun x => by rw [hval x, linSum_finRange, sub_eq_neg_add],
    (((Synthesis.full_const false).union (Synthesis.full_const true)).comp hsyn).mono
      Set.Subset.rfl Set.Subset.rfl
      (by
        simp only [List.length_map, List.length_finRange, ← mul_assoc, mul_comm f 11]
        exact le_rfl)⟩

/-- **Sharp `B₂` compilation of the unbounded-weight modular threshold gate `MOD_{q, ∞}`
(`1 ≤ f`, `2 ≤ q`).**
For arbitrary integer weights `w : Fin f → ℤ` and threshold `θ : ℤ`, `evalMod q w θ` compiles to
at most `14 * f * Nat.clog 2 q` binary full-basis gates (hence `≤ 14 * f * (Nat.log 2 q + 1)`),
completely independent of the magnitudes of `w` and `θ`. -/
theorem complexity_mod_le {f q : ℕ} (hf : 1 ≤ f) (hq : 2 ≤ q) (w : Fin f → ℤ) (θ : ℤ) :
    complexity (fullInterpretation (k := 2)) (single (evalMod q w θ)) ≤
      14 * f * Nat.clog 2 q := by
  have := Nat.mul_pos hf (Nat.clog_pos one_lt_two hq)
  have : Nat.clog 2 q ≤ f * Nat.clog 2 q := Nat.le_mul_of_pos_left _ hf
  obtain ⟨acc, hlen, hval, hsyn⟩ := synthesis_modResidue hq w θ
  have hzero := synthesis_cmpEq acc 0
    (s := inputs f ∪ (({fun _ => false} ∪ {fun _ => true}) ∪ listSet acc))
    (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
    (Set.subset_union_right.trans Set.subset_union_right) (Nat.two_pow_pos _)
  exact (synthesis_congr (g := evalMod q w θ) (hsyn.trans hzero) fun x => by
    rw [evalMod_eq_evalModRange (by omega)]
    simp only [evalModRange, hval x, decide_eq_decide]
    omega).complexity_le.trans (by rw [hlen, mul_assoc 11, mul_assoc 14]; omega)

/-- **Sharp `B₂` compilation of the unbounded-weight modular range gate (`1 ≤ f`, `2 ≤ q`).**
For arbitrary integer weights `w : Fin f → ℤ`, threshold `θ : ℤ`, and bounds `lo, hi : ℕ`,
`evalModRange q w θ lo hi` compiles to at most `16 * f * Nat.clog 2 q` binary full-basis gates. -/
theorem complexity_modRange_le {f q : ℕ} (hf : 1 ≤ f) (hq : 2 ≤ q) (w : Fin f → ℤ) (θ : ℤ)
    (lo hi : ℕ) :
    complexity (fullInterpretation (k := 2)) (single (evalModRange q w θ lo hi)) ≤
      16 * f * Nat.clog 2 q := by
  have hfB : 1 ≤ f * Nat.clog 2 q := Nat.mul_pos hf (Nat.clog_pos one_lt_two hq)
  have hBfB : Nat.clog 2 q ≤ f * Nat.clog 2 q := Nat.le_mul_of_pos_left _ hf
  by_cases hempty : hi ≤ lo ∨ q ≤ lo
  · exact complexity_of_const false (fun x => by
      have := toNat_emod_lt (by omega : 0 < q) ((∑ i : Fin f, if x i then w i else 0) - θ)
      simp only [evalModRange, decide_eq_false_iff_not]
      omega) (by rw [mul_assoc]; omega)
  · obtain ⟨acc, hlen, hval, hsyn⟩ := synthesis_modResidue hq w θ
    have hcmp (k : ℕ) (hk : k < q) := synthesis_cmpGe acc k
      (s := inputs f ∪ (({fun _ => false} ∪ {fun _ => true}) ∪ listSet acc))
      (Set.mem_union_right _ (Set.mem_union_left _ (Set.mem_union_right _ rfl)))
      (Set.subset_union_right.trans Set.subset_union_right)
      (hlen ▸ hk.trans_le (Nat.le_pow_clog one_lt_two q))
    by_cases hhi_ge : q ≤ hi
    · exact (synthesis_congr (g := evalModRange q w θ lo hi) (hsyn.trans (hcmp lo (by omega)))
        fun x => by
          have := hval x ▸ toNat_emod_lt (by omega : 0 < q)
            ((∑ i : Fin f, if x i then w i else 0) - θ)
          simp only [evalModRange, ← hval x, decide_eq_decide]
          omega).complexity_le.trans (by rw [hlen, mul_assoc 11, mul_assoc 16]; omega)
    · exact (hsyn.trans (synthesis_congr (g := evalModRange q w θ lo hi)
        ((hcmp lo (by omega)).full_binary (hcmp hi (by omega)) fun a b => a && !b) fun x => by
          rw [evalModRange, ← hval x, Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_true_iff, decide_eq_true_iff, decide_eq_false_iff_not]
          omega)).complexity_le.trans (by rw [hlen, mul_assoc 11, mul_assoc 16]; omega)

/-! ### Part 3: Unbounded-depth `B₂ ∪ SYM ∪ LTF_W ∪ ETHR_W ∪ ⋃_{2 ≤ q ≤ Q} MOD_{q, ∞}` circuits -/

/-- Primitive operations of an unbounded-depth circuit over
`B₂ ∪ SYM ∪ LTF_W ∪ ETHR_W ∪ ⋃_{2 ≤ q ≤ Q} MOD_{q, ∞}`:
constants, arbitrary binary Boolean gates, arbitrary-arity symmetric gates, weight-`W` linear and
exact threshold gates, and unbounded-weight modular threshold gates of modulus `2 ≤ q ≤ Q`. -/
inductive ThresholdModOp (W Q : ℕ) : Type
  | con (b : Bool)
  | bin (op : (Fin 2 → Bool) → Bool)
  | sym (k : ℕ) (h : Fin (k + 1) → Bool)
  | ltf (f : ℕ) (w : Fin f → ℤ) (hw : ∀ i, (w i).natAbs ≤ W) (θ : ℤ)
  | ethr (f : ℕ) (w : Fin f → ℤ) (hw : ∀ i, (w i).natAbs ≤ W) (θ : ℤ)
  | mod (f q : ℕ) (hq2 : 2 ≤ q) (hqQ : q ≤ Q) (w : Fin f → ℤ) (θ : ℤ)

/-- Signature of unbounded-depth `B₂ ∪ SYM ∪ LTF_W ∪ ETHR_W ∪ ⋃_{2 ≤ q ≤ Q} MOD_{q, ∞}`
circuits. -/
@[expose]
def thresholdModSignature (W Q : ℕ) : Signature where
  Op := ThresholdModOp W Q
  Arity
    | .con _ => 0
    | .bin _ => 2
    | .sym k _ => k
    | .ltf f _ _ _ => f
    | .ethr f _ _ _ => f
    | .mod f _ _ _ _ _ => f

/-- Standard Boolean semantics of `thresholdModSignature W Q`. -/
@[expose]
def thresholdModInterpretation (W Q : ℕ) : Interpretation (thresholdModSignature W Q) Bool
  | .con b => fun _ => b
  | .bin op => op
  | .sym _ h => evalSym h
  | .ltf _ w _ θ => evalLTF w θ
  | .ethr _ w _ θ => evalETHR w θ
  | .mod _ q _ _ w θ => evalMod q w θ

/-- Joint logarithmic weight/modulus factor `max (Nat.log 2 W + 1) (Nat.clog 2 Q)`. -/
@[expose]
def thresholdModScale (W Q : ℕ) : ℕ :=
  max (Nat.log 2 W + 1) (Nat.clog 2 Q)

/-- Per-gate `B₂` simulation budget for `thresholdModSignature W Q`. -/
@[expose]
def thresholdModGateCost (W Q : ℕ) (op : ThresholdModOp W Q) : ℕ :=
  14 * thresholdModScale W Q * (thresholdModSignature W Q).Arity op + 1

/-- `fullInterpretation (k := 2)` simulates every primitive of `thresholdModInterpretation W Q`
within `thresholdModGateCost W Q op` binary gates. -/
theorem fullInterpretation_simulatesWithCost_thresholdMod (W Q : ℕ) :
    (fullInterpretation (k := 2)).SimulatesWithCost
      (thresholdModInterpretation W Q) (thresholdModGateCost W Q)
  | .con b =>
    complexity_le_iff.mp ((Synthesis.full_const (k := 2) (s := inputs 0) b).complexity_le.trans
      (by simp only [thresholdModGateCost, thresholdModSignature]; omega))
  | .bin fn =>
    complexity_le_iff.mp ((Synthesis.full_gate (k := 2) (s := inputs 2) le_rfl fn (fun j x => x j)
      fun j => ⟨j, rfl⟩).complexity_le.trans
      (by simp only [thresholdModGateCost, thresholdModSignature]; omega))
  | .sym k h =>
    exists_b2_of_pos_bound (fun hk => (complexity_evalSym_lt hk h).le)
      (Nat.mul_le_mul_right k
        (by have : 1 ≤ thresholdModScale W Q := (Nat.succ_pos _).trans_le (le_max_left _ _); omega))
  | .ltf f w hw θ =>
    exists_b2_of_pos_bound (fun hf => (complexity_evalLTF_lt hf w hw θ).le)
      (mul_right_comm 8 f _ ▸
        Nat.mul_le_mul_right f (Nat.mul_le_mul (by decide : 8 ≤ 14) (le_max_left _ _)))
  | .ethr f w hw θ =>
    exists_b2_of_pos_bound (fun hf => (complexity_evalETHR_lt hf w hw θ).le)
      (mul_right_comm 8 f _ ▸
        Nat.mul_le_mul_right f (Nat.mul_le_mul (by decide : 8 ≤ 14) (le_max_left _ _)))
  | .mod f q hq2 hqQ w θ =>
    exists_b2_of_pos_bound (fun hf => complexity_mod_le hf hq2 w θ)
      (mul_right_comm 14 (thresholdModScale W Q) f ▸
        Nat.mul_le_mul_left (14 * f) ((Nat.clog_mono_right 2 hqQ).trans (le_max_right _ _)))

/-- **Unbounded-depth `B₂ ∪ SYM ∪ LTF_W ∪ ETHR_W ∪ ⋃_{2 ≤ q ≤ Q} MOD_{q, ∞}` circuit
compilation.**
Every unbounded-depth circuit `c` over `thresholdModSignature W Q` compiles to an equivalent
binary full-basis circuit of size at most
`14 * thresholdModScale W Q * c.totalFanIn + c.size`. -/
theorem complexity_le_thresholdMod_totalFanIn {W Q n m : ℕ}
    {f : (Fin n → Bool) → Fin m → Bool} (c : Circuit (thresholdModSignature W Q) n m)
    (hc : c.Computes (thresholdModInterpretation W Q) f) :
    complexity (fullInterpretation (k := 2)) f ≤
      14 * thresholdModScale W Q * c.totalFanIn + c.size := by
  obtain ⟨d, hdeval, hdsize⟩ := c.exists_simulationWithCost (thresholdModGateCost W Q)
    (fullInterpretation_simulatesWithCost_thresholdMod W Q)
  exact (complexity_le_of_computes d fun x => (congrFun hdeval x).trans (hc x)).trans
    (program_cost_linear c.program (14 * thresholdModScale W Q) ▸ hdsize)

/-! ### Boundary evaluation witnesses -/

private example :
    evalMod 5 (![(7 : ℤ), -11, 13]) (3 : ℤ) (![true, false, true]) = false := by
  decide

private example :
    evalModRange 5 (![(7 : ℤ), -11, 13]) (3 : ℤ) 1 4 (![false, true, false]) = true := by
  decide

end Cslib.Circuits.Boolean.WeightedThreshold
