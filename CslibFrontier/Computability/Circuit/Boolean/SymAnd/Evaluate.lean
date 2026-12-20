/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Yates
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.ListLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OCountedIteration
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.NatLog

/-!
# Evaluating a `SYM ∘ AND` circuit on all inputs

Williams's **Evaluation Lemma** ([Williams2014], Lemma 4.2, numbered as in the author's full
version of 31 July 2012): a `SYM ∘ AND` circuit with `s` AND gates on `n` inputs can be evaluated on
all `2 ^ n` inputs in `(2 ^ n + poly(s)) · poly(n)` time, given a `poly(s)`-time evaluator for its
symmetric gate. This file formalizes the source's first proof (dynamic programming, after
Björklund), both as a pure Lean algorithm (`multiplicity`, `truthTable`) and on multi-tape Turing
machines (`Turing.MultiTapeTM.ComputableInOWithOutput`).

Let `f S` be the number of AND gates reading exactly the positions `S` (`gateMultiplicity`). The
number of AND gates satisfied by the input with true positions `T` is
`g T = ∑_{S ⊆ T} f S`, the zeta transform of `f` (`count_eq_subsetZeta`).

## Source-to-Lean mapping

* The source's `SYM⁺` circuit `C''` with `s''` AND gates `G_j ⊆ [n]` is a
  `C : Circuits.Boolean.SymAnd (Fin n)` with `C.size = s`. On multi-tape Turing machines, instances
  are given by `SymAndInstance` (`encSymAndInstance`), pairing the unary input arity `n` with the
  framed list of characteristic bit-vector gate masks (`encList encBits`).
* The pure specification `truthTable gates out` builds the multiplicity vector `multiplicity gates`,
  evaluates `subsetZeta` at each cell `maskSet n k`, and reads `out`.
* The `k`-th entry of `SymAndInstance.truthTableList` is the output at
  `(BitString.equivFin n).symm k` (coordinate `0` least significant bit).
* The multi-tape Turing-machine realization (`computableInO_truthTableList_of_computableInO` and
  `computableInO_truthTableList`) proceeds in four streaming/radix-sort stages:
  1. Generate all `2 ^ n` input masks in LSB-first order by `n` doubling passes, normalize each gate
     to length `n`, radix-sort the tagged union by LSB bits `0, …, n - 1`, and stream-count gate
     multiplicities `[c₀, …, c_{2^n - 1}]`.
  2. Run `n` cyclic butterfly passes of Yates's fast zeta transform over `List ℕ`, producing
     `[g₀, …, g_{2^n - 1}]` where `g_k ≤ s`.
  3. Tabulate `(j, out j)` for `j = 0, …, s` using the supplied binary-input Turing-machine
     evaluator `out`.
  4. Look up `[out g₀, …, out g_{2^n - 1}]` against the tabulated pairs via
     `Turing.MultiTapeTM.gatherByKey` (LSB radix-sorting the tagged table and queries on
     `Nat.size s` bits, streaming `out g_k` onto query positions, and LSB radix-sorting back into
     mask order).
* The source's hypothesis `s ≤ 2^{0.1 n}` is not assumed: in Proof 1 it only absorbs `s · poly(n)`
  into `O(2 ^ n)`, and `(2 ^ n + poly(|enc x|)) · poly(n)` keeps the circuit-size term explicit.
  Any `2 ^ n · (log₂ s + 2)^d` binary-length factors are absorbed unconditionally via
  `two_pow_mul_log2_pow_le`. On well-formed gate masks of length at most `n`,
  `(encSymAndInstance x).length ≤ (s + 2) * (2 * n + 2)` (`length_encSymAndInstance_le`).

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.gateMultiplicity`: the number of AND gates reading exactly `S`.
* `Cslib.Circuits.Boolean.SymAnd.multiplicity`, `.truthTable`: pure multiplicity and truth-table
  evaluation.
* `Cslib.Circuits.Boolean.SymAnd.SymAndInstance`, `.encSymAndInstance`: circuit instance and
  binary-tape encoding.
* `Cslib.Circuits.Boolean.SymAnd.SymAndInstance.countList`: the satisfied-AND counts across all
  `2 ^ x.n` inputs, independent of `out`.
* `Cslib.Circuits.Boolean.SymAnd.SymAndInstance.truthTableList`: the truth table as a `List Bool`.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.count_eq_subsetZeta`: the AND count is a zeta transform.
* `Cslib.Circuits.Boolean.SymAnd.truthTable_eq`: correctness of pure `truthTable`.
* `Cslib.Circuits.Boolean.SymAnd.computableInO_countList`: multi-tape Turing machine Yates zeta
  evaluation of `SymAndInstance.countList` in time and space
  `O((2 ^ n + (|enc x| + 1) ^ c) * (n + 1) ^ c)`.
* `Cslib.Circuits.Boolean.SymAnd.computableInO_truthTableList_of_computableInO`: Williams's
  Evaluation Lemma on multi-tape Turing machines, parametric in a `ComputableInOWithOutput`
  evaluator `out`.
* `Cslib.Circuits.Boolean.SymAnd.computableInO_truthTableList`: Williams's Evaluation Lemma for any
  polynomial-time symmetric gate evaluator `out`, in time and space
  `O((2 ^ n + (|enc x| + 1) ^ c) * (n + 1) ^ c)`.

## References

* [A. Björklund, T. Husfeldt, M. Koivisto, *Set Partitioning via
  Inclusion–Exclusion*][BjorklundHusfeldtKoivisto2009]
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014]
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd

open Finset Cslib.BitString Cslib.Algorithms.Lean Cslib.Algorithms.Lean.Yates
open Turing.MultiTapeTM

section Count

variable {ι : Type*} [DecidableEq ι]

/-- The number of AND gates of `C` reading exactly the positions `S`. -/
@[expose] def gateMultiplicity (C : SymAnd ι) (S : Finset ι) : ℕ :=
  C.gates.count S

/-- **The AND count is a zeta transform**: the number of AND gates satisfied by the input with
true positions `T` is `∑_{S ⊆ T} gateMultiplicity C S`. -/
theorem count_eq_subsetZeta (C : SymAnd ι) (T : Finset ι) :
    C.count (fun i => decide (i ∈ T)) = subsetZeta C.gateMultiplicity T := by
  obtain ⟨gates, out⟩ := C
  simp only [count, subsetZeta, gateMultiplicity]
  induction gates using Multiset.induction_on with
  | empty => simp
  | cons G gs ih =>
    rw [Multiset.countP_cons, ih]
    simp only [Multiset.count_cons, sum_add_distrib, sum_ite_eq', mem_powerset]
    congr 1
    simp [Finset.subset_iff]

/-- The AND count at an arbitrary input, over finitely many positions, as a zeta transform. -/
theorem count_eq_subsetZeta_filter [Fintype ι] (C : SymAnd ι) (x : ι → Bool) :
    C.count x = subsetZeta C.gateMultiplicity (univ.filter fun i => x i = true) := by
  rw [← count_eq_subsetZeta]
  congr 1 with i : 1
  cases h : x i <;> simp [h]

end Count

section Pure

variable {n : ℕ}

/-- The table of multiplicities: start from `2 ^ n` zeros, then for each AND gate increment the
cell of its position set. -/
@[expose] def multiplicity (gates : List (Finset (Fin n))) : Vector ℕ (2 ^ n) :=
  gates.foldl (fun t G =>
    t.set (maskIndex G : ℕ) (t[(maskIndex G : ℕ)] + 1) (maskIndex G).isLt)
    (Vector.replicate (2 ^ n) 0)

private theorem getElem_foldl_multiplicity (gates : List (Finset (Fin n)))
    (t : Vector ℕ (2 ^ n)) (k : ℕ) (hk : k < 2 ^ n) :
    (gates.foldl (fun t G =>
      t.set (maskIndex G : ℕ) (t[(maskIndex G : ℕ)] + 1) (maskIndex G).isLt) t)[k] =
      t[k] + gates.count (maskSet n k) := by
  induction gates generalizing t with
  | nil => simp
  | cons G gs ih =>
    rw [List.foldl_cons, ih, List.count_cons, Vector.getElem_set]
    have hiff : (maskIndex G : ℕ) = k ↔ G = maskSet n k :=
      ⟨fun h => by rw [← h, maskSet_maskIndex],
       fun h => h ▸ congrArg Fin.val (maskIndex_maskSet ⟨k, hk⟩)⟩
    by_cases h : (maskIndex G : ℕ) = k
    · rw [ite_eq_left h, ite_eq_left (beq_iff_eq.2 (hiff.1 h))]
      subst h
      omega
    · simp [h, mt hiff.2 h]

/-- The cell of `S` in the table of multiplicities holds the number of gates reading `S`. -/
theorem getElem_multiplicity (gates : List (Finset (Fin n))) (k : ℕ) (hk : k < 2 ^ n) :
    (multiplicity gates)[k] = gates.count (maskSet n k) := by
  simp [multiplicity, getElem_foldl_multiplicity]

/-- Pure evaluation of the truth table: compute gate multiplicities, take their zeta transform at
each input mask, and evaluate `out` at every cell. -/
@[expose] def truthTable (gates : List (Finset (Fin n))) (out : ℕ → Bool) :
    Vector Bool (2 ^ n) :=
  let m := multiplicity gates
  Vector.ofFn fun k => out (subsetZeta (fun T => m[(maskIndex T : ℕ)]) (maskSet n k.val))

/-- **Cell correctness of `truthTable`**: entry `k` agrees with `C.eval` at
`(BitString.equivFin n).symm k`. -/
theorem getElem_truthTable (C : SymAnd (Fin n)) (gates : List (Finset (Fin n)))
    (hgates : (gates : Multiset (Finset (Fin n))) = C.gates) (out : ℕ → Bool)
    (hout : ∀ j ≤ C.size, out j = C.out j) (k : Fin (2 ^ n)) :
    (truthTable gates out)[k.val] = C.eval ((BitString.equivFin n).symm k) := by
  have hg : subsetZeta (fun T => (multiplicity gates)[(maskIndex T : ℕ)]) (maskSet n k.val) =
      C.count ((BitString.equivFin n).symm k) := by
    rw [equivFin_symm_eq_decide_mem_maskSet, count_eq_subsetZeta]
    exact Finset.sum_congr rfl fun T _ => by
      dsimp only
      rw [getElem_multiplicity, maskSet_maskIndex, gateMultiplicity, ← hgates, Multiset.coe_count]
  simp only [truthTable, Vector.getElem_ofFn, hg]
  exact hout _ (C.count_le_size _)

/-- **Correctness of `truthTable`**: when `gates` lists `C.gates` and `out` agrees with `C.out` on
`0, …, C.size`, `truthTable gates out` equals the truth table of `C` in the order of
`BitString.equivFin`. -/
theorem truthTable_eq (C : SymAnd (Fin n)) (gates : List (Finset (Fin n)))
    (hgates : (gates : Multiset (Finset (Fin n))) = C.gates) (out : ℕ → Bool)
    (hout : ∀ j ≤ C.size, out j = C.out j) :
    truthTable gates out = Vector.ofFn fun k => C.eval ((BitString.equivFin n).symm k) := by
  ext k hk
  simpa only [Vector.getElem_ofFn] using getElem_truthTable C gates hgates out hout ⟨k, hk⟩

end Pure

section InstanceEncoding

/-- Input instance for evaluating a `SYM ∘ AND` circuit on all `2 ^ n` inputs: the unary input
arity `n` together with the list of AND gates, each given as a characteristic bit vector `g` whose
`i`-th entry is `true` iff input `i` feeds into the gate (`g.getD i false = true`). -/
structure SymAndInstance where
  /-- Number of Boolean inputs to the circuit. -/
  n : ℕ
  /-- List of AND gates, each represented as a bit vector of positive input positions. -/
  gates : List (List Bool)
  deriving DecidableEq

/-- Binary-tape encoding of `SymAndInstance`: framed unary arity `n` (`encUnary`) followed by the
framed list of raw bit-vector gate masks (`encList encBits`). -/
enc_structure encSymAndInstance : SymAndInstance where
  n : encUnary, gates : (encList encBits)

/-- The set of input positions `i : Fin n` read by a bit-vector gate mask `g`. -/
@[expose] def gateSet (n : ℕ) (g : List Bool) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => g.getD i.val false = true

/-- The `SYM ∘ AND` circuit represented by `x : SymAndInstance` and symmetric gate `out`. -/
@[expose] def SymAndInstance.toSymAnd (x : SymAndInstance) (out : ℕ → Bool) :
    SymAnd (Fin x.n) where
  gates := (x.gates.map (gateSet x.n) : Multiset (Finset (Fin x.n)))
  out := out

/-- The list of satisfied-AND counts of `x` across all `2 ^ x.n` inputs, in the
`BitString.equivFin x.n` order `0, …, 2 ^ x.n - 1`. -/
@[expose] def SymAndInstance.countList (x : SymAndInstance) : List ℕ :=
  List.ofFn fun k : Fin (2 ^ x.n) =>
    (x.toSymAnd fun _ => false).count ((BitString.equivFin x.n).symm k)

/-- `x.countList` has length `2 ^ x.n`. -/
@[simp] theorem SymAndInstance.length_countList (x : SymAndInstance) :
    x.countList.length = 2 ^ x.n := by
  simp [SymAndInstance.countList]

/-- Entry `k` of `x.countList` is the number of AND gates satisfied by
`(BitString.equivFin x.n).symm k`, independent of the symmetric output gate `out`. -/
theorem SymAndInstance.getElem_countList (x : SymAndInstance) (out : ℕ → Bool)
    (k : ℕ) (hk : k < x.countList.length) :
    x.countList[k] =
      (x.toSymAnd out).count ((BitString.equivFin x.n).symm ⟨k, by simpa using hk⟩) := by
  simp [SymAndInstance.countList, SymAnd.count, SymAndInstance.toSymAnd]

/-- Every entry of `x.countList` is at most the number of AND gates `x.gates.length`. -/
theorem SymAndInstance.countList_le_gates_length (x : SymAndInstance) {c : ℕ}
    (hc : c ∈ x.countList) : c ≤ x.gates.length := by
  rw [SymAndInstance.countList, List.mem_ofFn] at hc
  obtain ⟨k, rfl⟩ := hc
  simpa [SymAnd.size, SymAndInstance.toSymAnd] using
    (x.toSymAnd fun _ => false).count_le_size ((BitString.equivFin x.n).symm k)

/-- The truth table of `x.toSymAnd out`, listed in the `BitString.equivFin x.n` order
`0, …, 2 ^ x.n - 1`. -/
@[expose] def SymAndInstance.truthTableList (x : SymAndInstance) (out : ℕ → Bool) : List Bool :=
  List.ofFn fun k : Fin (2 ^ x.n) => (x.toSymAnd out).eval ((BitString.equivFin x.n).symm k)

/-- The truth table of `x.toSymAnd out` is `out` mapped over `x.countList`. -/
theorem SymAndInstance.truthTableList_eq_map_countList (x : SymAndInstance) (out : ℕ → Bool) :
    x.truthTableList out = x.countList.map out := by
  refine List.ext_getElem (by simp [SymAndInstance.truthTableList]) fun k hk1 hk2 => ?_
  simp [SymAndInstance.truthTableList, SymAndInstance.countList, SymAnd.eval, SymAnd.count,
    SymAndInstance.toSymAnd]

/-- Agreement between the list truth table `x.truthTableList out` and pure `truthTable`. -/
theorem SymAndInstance.truthTableList_eq_truthTable (x : SymAndInstance) (out : ℕ → Bool) :
    x.truthTableList out = (truthTable (x.gates.map (gateSet x.n)) out).toList := by
  rw [truthTable_eq (x.toSymAnd out) (x.gates.map (gateSet x.n)) rfl out (fun _ _ => rfl)]
  refine List.ext_getElem (by simp [SymAndInstance.truthTableList]) fun k hk1 hk2 => ?_
  simp [SymAndInstance.truthTableList]

/-- Well-formed gate masks of length at most `x.n` give an instance encoding of length
`O((s + 1) * (n + 1))`. -/
theorem length_encSymAndInstance_le (x : SymAndInstance)
    (hgates : ∀ g ∈ x.gates, g.length ≤ x.n) :
    (encSymAndInstance x).length ≤ (x.gates.length + 2) * (2 * x.n + 2) := by
  have hlist := Turing.MultiTapeTM.length_encList_le encBits x.gates fun g hg => by
    simpa [encBits_apply] using hgates g hg
  rw [encSymAndInstance_apply, length_encProd,
    show (encUnary x.n).length = x.n by simp [encUnary_apply]]
  nlinarith

end InstanceEncoding

section MultiTapeTM

open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Stage 1 & 2: Enumerating all `2 ^ n` masks and counting gate multiplicities -/

private theorem length_of_mem_allMasks {n : ℕ} {bs : List Bool} (hbs : bs ∈ allMasks n) :
    bs.length = n := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 (allMasks_eq n ▸ hbs)
  exact length_lowBits n j

private theorem computableInO_n_nat :
    ComputableInOWithOutput (fun x : SymAndInstance => x.n) encSymAndInstance encNat
      (fun x => (encSymAndInstance x).length) (fun x => (encSymAndInstance x).length) :=
  (ComputableInOWithOutput.unaryToNat.mono_le (fun _ => by simp [encUnary_apply])
    (fun _ => by simp [encUnary_apply])).comp_linear encSymAndInstance_n_inO

/-! ### Stage 2b: Counting gate multiplicities across sorted masks -/

private def normGates (x : SymAndInstance) : List (List Bool) :=
  x.gates.map fun g => (List.range x.n).map fun i => g.getD i false

private theorem normGate_eq_lowBits_iff {n : ℕ} {g : List Bool} {k : ℕ} :
    ((List.range n).map fun i => g.getD i false) = lowBits n k ↔ gateSet n g = maskSet n k := by
  rw [List.ext_getElem_iff, Finset.ext_iff]
  simp only [lowBits, gateSet, mem_maskSet, Finset.mem_filter, Finset.mem_univ, true_and,
    List.length_map, List.length_range, List.getElem_map, List.getElem_range,
    List.getD_eq_getElem?_getD]
  exact ⟨fun h i => by rw [← Bool.eq_iff_iff]; exact h i.val i.isLt i.isLt,
    fun h i hi _ => Bool.eq_iff_iff.2 (h ⟨i, hi⟩)⟩

private def taggedMasks (x : SymAndInstance) : List (List Bool × Bool) :=
  (normGates x).map (·, false) ++ (allMasks x.n).map (·, true)

private def countMasks (x : SymAndInstance) : List ℕ :=
  countEmitted 0 (radixSortLSB x.n (taggedMasks x))

private theorem countMasks_eq (x : SymAndInstance) :
    countMasks x = (List.range (2 ^ x.n)).map fun k =>
      (x.gates.map (gateSet x.n)).count (maskSet x.n k) := by
  rw [countMasks, radixSortLSB_eq,
    show (List.range (2 ^ x.n)).flatMap
          (fun k => (taggedMasks x).filter fun p => evalBits x.n p.1 == k) =
      ((List.range (2 ^ x.n)).map fun k =>
        (taggedMasks x).filter fun p => evalBits x.n p.1 == k).flatMap id by
        rw [List.flatMap_map]
        rfl,
    countEmitted_flatMap_eq]
  · rw [List.map_map]
    refine List.map_congr_left fun k hk => ?_
    have hk_lt : k < 2 ^ x.n := List.mem_range.1 hk
    have hev (g : List Bool) :
        evalBits x.n ((List.range x.n).map fun i => g.getD i false) = k ↔
          gateSet x.n g = maskSet x.n k := by
      rw [← normGate_eq_lowBits_iff]
      exact ⟨fun h => evalBits_of_len_eq (by simp) (length_lowBits x.n k)
          (h.trans (evalBits_lowBits x.n k hk_lt).symm),
        fun h => by rw [h, evalBits_lowBits x.n k hk_lt]⟩
    simp only [Function.comp_apply, taggedMasks, normGates, List.filter_append, List.filter_filter,
      List.map_map, List.filter_map, List.count_eq_countP, List.countP_eq_length_filter]
    rw [(List.filter_eq_nil_iff (l := allMasks x.n)).2 (by simp), List.map_nil, List.append_nil,
      List.length_map, List.length_map]
    exact congrArg List.length (List.filter_congr fun g _ =>
      Bool.eq_iff_iff.2 (by
        simp only [Function.comp_apply, Bool.not_false, Bool.true_and, beq_iff_eq, hev g]))
  · intro l hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    have hk_lt : k < 2 ^ x.n := List.mem_range.1 hk
    refine ⟨((normGates x).map (·, false)).filter (fun p => evalBits x.n p.1 == k),
      lowBits x.n k, fun p hp => by
        obtain ⟨⟨_, _, rfl⟩, _⟩ := (List.mem_filter.1 hp).imp_left List.mem_map.1
        rfl,
      ?_⟩
    simp only [taggedMasks, List.filter_append]
    congr 1
    rw [allMasks_eq, List.map_map, List.filter_map]
    change ((List.range (2 ^ x.n)).filter
        (fun j => evalBits x.n (lowBits x.n j) == k)).map (fun j => (lowBits x.n j, true)) =
      [(lowBits x.n k, true)]
    rw [list_range_filter_unique hk_lt _ (by simp [evalBits_lowBits x.n k hk_lt])
      (fun j hj hne => by simp [evalBits_lowBits x.n j hj, hne]), List.map_singleton]

private theorem two_pow_mul_log2_pow_le (n s d : ℕ) :
    2 ^ n * (Nat.log2 s + 2) ^ d ≤ (2 ^ n + (s + 2) ^ (d + 1)) * (n + 2) ^ d := by
  by_cases h : Nat.log2 s ≤ n
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)).trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · have hlt : n < Nat.log2 s := by omega
    have hs_pos : s ≠ 0 := by rintro rfl; simp at hlt
    have hpow : 2 ^ n ≤ s := by nat_log
    have hlog : Nat.log2 s ≤ s := by nat_log
    exact ((Nat.mul_le_mul (show 2 ^ n ≤ s + 2 by omega)
      (Nat.pow_le_pow_left (show Nat.log2 s + 2 ≤ s + 2 by omega) d)).trans_eq
      (by ring : (s + 2) * (s + 2) ^ d = (s + 2) ^ (d + 1))).trans ((Nat.le_add_left _ _).trans
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))))

private theorem gates_length_le_encSymAndInstance (x : SymAndInstance) :
    x.gates.length ≤ (encSymAndInstance x).length :=
  (length_le_length_encList encBits x.gates).trans (encSymAndInstance_gates_length_le x)

private theorem countMasks_length (x : SymAndInstance) : (countMasks x).length = 2 ^ x.n := by
  rw [countMasks_eq, List.length_map, List.length_range]

private theorem countMasks_mem_le (x : SymAndInstance) {v : ℕ} (hv : v ∈ countMasks x) :
    v ≤ x.gates.length := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.1 (countMasks_eq x ▸ hv)
  exact List.count_le_length.trans (by simp)

private abbrev symBox (c : ℕ) (F : ℕ → ℕ) (x : SymAndInstance) : ℕ :=
  (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c * (F x.gates.length + 1)) * (x.n + 1) ^ c

private theorem symBox_mono {c₁ c₂ : ℕ} {F₁ F₂ : ℕ → ℕ} (hc : c₁ ≤ c₂)
    (hF : ∀ s, F₁ s ≤ F₂ s) (x : SymAndInstance) : symBox c₁ F₁ x ≤ symBox c₂ F₂ x :=
  Nat.mul_le_mul
    (Nat.add_le_add_left (Nat.mul_le_mul
      (Nat.pow_le_pow_right (Nat.succ_pos _) hc) (Nat.succ_le_succ (hF _))) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) hc)

private theorem A_pow_mul_le_symBox {d c : ℕ} (hdc : d ≤ c) (F : ℕ → ℕ) (x : SymAndInstance) :
    ((encSymAndInstance x).length + 1) ^ d * (F x.gates.length + 1) ≤ symBox c F x :=
  ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos _) hdc)).trans
    (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _)))

private theorem A_pow_le_symBox {d c : ℕ} (hdc : d ≤ c) (F : ℕ → ℕ) (x : SymAndInstance) :
    ((encSymAndInstance x).length + 1) ^ d ≤ symBox c F x :=
  (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (A_pow_mul_le_symBox hdc F x)

private theorem symBox_zero_le_symBox {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) (F : ℕ → ℕ) (x : SymAndInstance) :
    (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c₁) * (x.n + 1) ^ c₁ ≤ symBox c₂ F x := by
  simpa only [symBox, Nat.zero_add, Nat.mul_one] using
    symBox_mono hc (F₁ := fun _ => 0) (F₂ := F) (fun _ => Nat.zero_le _) x

private theorem enc_le_symBox {c : ℕ} (hc : 1 ≤ c) (F : ℕ → ℕ) (x : SymAndInstance) :
    (encSymAndInstance x).length ≤ symBox c F x :=
  ((Nat.le_succ _).trans (Nat.pow_one _).symm.le).trans (A_pow_le_symBox hc F x)

private theorem symBox_log_le {r k c : ℕ} (hrc : k + r ≤ c) (hkc : k + 1 ≤ c) (F : ℕ → ℕ)
    (x : SymAndInstance) :
    (2 ^ x.n + ((encSymAndInstance x).length + 1)) * (x.n + 1) ^ r *
        (Nat.log2 ((encSymAndInstance x).length + 1) + 2) ^ k ≤
      2 * 3 ^ (k + 1) * 2 ^ k * symBox c F x := by
  set A := (encSymAndInstance x).length + 1
  have hlog : Nat.log2 A ≤ A := Nat.lt_two_pow_self.le.trans (Nat.log2_self_le (Nat.succ_ne_zero _))
  have hAp : A * (Nat.log2 A + 2) ^ k ≤ (2 ^ x.n + (A + 2) ^ (k + 1)) * (x.n + 2) ^ k :=
    ((Nat.mul_le_mul (show A ≤ A + 2 by omega)
        (Nat.pow_le_pow_left (by omega : Nat.log2 A + 2 ≤ A + 2) k)).trans_eq
      (by ring)).trans ((Nat.le_add_left _ _).trans
        (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ (by omega))))
  have hstep : (2 ^ x.n + (A + 2) ^ (k + 1)) * (x.n + 2) ^ k ≤
      3 ^ (k + 1) * 2 ^ k * ((2 ^ x.n + A ^ (k + 1)) * (x.n + 1) ^ k) :=
    (Nat.mul_le_mul
      (Nat.add_le_add (Nat.le_mul_of_pos_left _ (Nat.one_le_pow (k + 1) 3 (by decide)))
        ((Nat.pow_le_pow_left (by omega : A + 2 ≤ 3 * A) _).trans_eq (Nat.mul_pow _ _ _)))
      ((Nat.pow_le_pow_left (by omega : x.n + 2 ≤ 2 * (x.n + 1)) _).trans_eq
        (Nat.mul_pow _ _ _))).trans_eq (by ring)
  have hbox : (2 ^ x.n + A ^ (k + 1)) * (x.n + 1) ^ (k + r) ≤ symBox c F x :=
    Nat.mul_le_mul (Nat.add_le_add_left ((Nat.pow_le_pow_right (Nat.succ_pos _) hkc).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) _) (Nat.pow_le_pow_right (Nat.succ_pos _) hrc)
  have habs : (2 ^ x.n + A) * (Nat.log2 A + 2) ^ k ≤
      2 * 3 ^ (k + 1) * 2 ^ k * (2 ^ x.n + A ^ (k + 1)) * (x.n + 1) ^ k := by
    rw [Nat.add_mul]
    nlinarith [two_pow_mul_log2_pow_le x.n A k]
  calc
    (2 ^ x.n + A) * (x.n + 1) ^ r * (Nat.log2 A + 2) ^ k
        = (x.n + 1) ^ r * ((2 ^ x.n + A) * (Nat.log2 A + 2) ^ k) := by ring
    _ ≤ (x.n + 1) ^ r *
          (2 * 3 ^ (k + 1) * 2 ^ k * (2 ^ x.n + A ^ (k + 1)) * (x.n + 1) ^ k) :=
        Nat.mul_le_mul_left _ habs
    _ = 2 * 3 ^ (k + 1) * 2 ^ k * ((2 ^ x.n + A ^ (k + 1)) * (x.n + 1) ^ (k + r)) := by
        rw [pow_add]
        ring
    _ ≤ 2 * 3 ^ (k + 1) * 2 ^ k * symBox c F x := Nat.mul_le_mul_left _ hbox

private theorem symBox_zero_weaken {α : Type} {f : SymAndInstance → α} {encOut : α ↪ List Bool}
    {c : ℕ} (h : ComputableInOWithOutput f encSymAndInstance encOut
      (symBox c fun _ => 0) (symBox c fun _ => 0)) :
    ComputableInOWithOutput f encSymAndInstance encOut
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c) :=
  h.weaken (BigOLe.of_le fun _ => by simp [symBox]) (BigOLe.of_le fun _ => by simp [symBox])

-- Absorb the number of records times any fixed power of their encoded width.
private theorem symBox_stream_work {entries width : SymAndInstance → ℕ} {k e C : ℕ}
    (hlen : ∀ x, entries x ≤ 2 * (2 ^ x.n + ((encSymAndInstance x).length + 1)))
    (hwidth : ∀ x, width x ≤ k * (x.n + 1) * (Nat.log2 ((encSymAndInstance x).length + 1) + 2))
    (he : e + e ≤ C) (he₁ : e + 1 ≤ C) (G : ℕ → ℕ) :
    (fun x => entries x * width x ^ e) ≼ symBox C G :=
  BigOLe.of_le_linear (2 * k ^ e * (2 * 3 ^ (e + 1) * 2 ^ e)) 0 fun x => by
    have h1 := Nat.mul_le_mul (hlen x) (Nat.pow_le_pow_left (hwidth x) e)
    rw [Nat.mul_pow, Nat.mul_pow] at h1
    exact ((h1.trans_eq (by ring)).trans
      (Nat.mul_le_mul_left (2 * k ^ e) (symBox_log_le he he₁ G x))).trans_eq (by ring)

-- Compose a stream with a producer, keeping the producer's time and space parameters independent.
private theorem symBox_stream_comp {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {src : SymAndInstance → List α} {pass : List α → β} {width space : List α → ℕ} {d c k : ℕ}
    {T S : ℕ → ℕ}
    (hsrc : ComputableInOWithOutput src encSymAndInstance (encList encA) (symBox c T) (symBox c S))
    (hpass : ComputableInOWithOutput pass (encList encA) encB
      (fun l => (encList encA l).length + (l.length + 1) * (width l + 1) ^ d) space)
    (hspace : ∀ l, space l ≤ (encList encA l).length +
      (l.length + 1) * (width l + 1) ^ d + (l.length + 1) * (width l + 1))
    (helem : ∀ l, listMax (fun a => (encA a).length) l ≤ width l)
    (hlen : ∀ x, (src x).length + 1 ≤ 2 * (2 ^ x.n + ((encSymAndInstance x).length + 1)))
    (hwidth : ∀ x, width (src x) + 1 ≤
      k * (x.n + 1) * (Nat.log2 ((encSymAndInstance x).length + 1) + 2)) :
    ∃ C, ComputableInOWithOutput (fun x => pass (src x)) encSymAndInstance encB
      (symBox C T) (symBox C S) := by
  let C := c + 2 * (d + 1) + 1
  have hwork (G : ℕ → ℕ) (e : ℕ) (he : e ≤ d + 1) :=
    symBox_stream_work (C := C) (e := e) hlen hwidth (by dsimp [C]; omega) (by dsimp [C]; omega) G
  have hlin (G : ℕ → ℕ) : (fun x => ((src x).length + 1) * (width (src x) + 1)) ≼ symBox C G := by
    simpa only [pow_one] using hwork G 1 (by omega)
  have htime (G : ℕ → ℕ) :=
    ((BigOLe.of_le (u := fun x => (encList encA (src x)).length) fun x => by
      have := length_encList_le encA (src x) (b := width (src x)) fun a ha =>
        (le_listMax (f := fun b => (encA b).length) ha).trans (helem _)
      nlinarith).trans ((hlin G).const_mul 2)).add (hwork G d (Nat.le_succ _))
  have hbox (G : ℕ → ℕ) := BigOLe.of_le (symBox_mono (by omega : c ≤ C) (F₁ := G) fun _ => le_rfl)
  exact ⟨C, (hpass.comp hsrc).weaken ((hbox T).add (htime T))
    ((hbox S).add ((BigOLe.of_le fun x => hspace (src x)).trans ((htime S).add (hlin S))))⟩

private theorem fst_length_mem_taggedMasks {x : SymAndInstance} {p : List Bool × Bool}
    (hp : p ∈ taggedMasks x) : p.1.length = x.n := by
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨_, hg, rfl⟩ := List.mem_map.1 hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hg
    simp
  · obtain ⟨_, hbs, rfl⟩ := List.mem_map.1 hp
    exact length_of_mem_allMasks hbs

-- Radix sorting on the `x.n` key bits via `computableInO_radixSortLSB_box` stays inside `symBox`.
private theorem symBox_arity_radixSort {α : Type} {enc : α ↪ List Bool}
    {L : SymAndInstance → List (List Bool × α)} {c : ℕ} {T S : ℕ → ℕ}
    (hL : ComputableInOWithOutput L encSymAndInstance (encList (encProd encBits enc))
      (symBox c T) (symBox c S))
    (hlen : ∀ x, (L x).length + 1 ≤ 2 * (2 ^ x.n + ((encSymAndInstance x).length + 1)))
    (hitem : ∀ x, ∀ p ∈ L x, (encProd encBits enc p).length ≤ 2 * x.n + 8) :
    ∃ C, ComputableInOWithOutput (fun x => radixSortLSB x.n (L x)) encSymAndInstance
      (encList (encProd encBits enc)) (symBox C T) (symBox C S) := by
  let N (x : SymAndInstance) := 2 ^ x.n + ((encSymAndInstance x).length + 1)
  have henc (G : ℕ → ℕ) := BigOLe.of_le (enc_le_symBox (by omega : 1 ≤ max c 1) G)
  have hbase (G : ℕ → ℕ) : symBox c G ≼ fun x => linearPolyBox (symBox (max c 1) G x) (N x) x.n 0 :=
    BigOLe.of_le fun x =>
      (symBox_mono (le_max_left c 1) (fun _ => le_rfl) x).trans (Nat.le_add_right _ _)
  obtain ⟨d, _, hsort⟩ := computableInO_radixSortLSB_box (db := 0)
    (ET := symBox (max c 1) T) (ES := symBox (max c 1) S) (N := N) (W := fun x => x.n)
    (computableInO_n_nat.weaken ((henc T).trans BigOLe.linearPolyBox_base)
      ((henc S).trans BigOLe.linearPolyBox_base))
    (hL.weaken (hbase T) (hbase S)) (henc T) (BigOLe.refl _)
    ⟨2, fun x => ((Nat.le_succ _).trans (hlen x)).trans (Nat.mul_le_mul_left 2 (Nat.le_succ _))⟩
    ⟨8, fun x p hp => (hitem x p hp).trans (by omega)⟩
  let C := max c (2 * d + 1)
  have hweaken (G : ℕ → ℕ) :
      (fun x => linearPolyBox (symBox (max c 1) G x) (N x) x.n d) ≼ symBox C G :=
    (BigOLe.of_le fun x => symBox_mono (by dsimp [C]; omega) (F₁ := G) (fun _ => le_rfl) x).add
      (symBox_stream_work (k := 1) (e := d) (C := C)
        (fun x => by
          have := Nat.two_pow_pos x.n
          dsimp only [N]
          omega)
        (fun x => by simpa only [one_mul] using Nat.le_mul_of_pos_right (x.n + 1) (by omega))
        (by dsimp [C]; omega) (by dsimp [C]; omega) G)
  exact ⟨C, hsort.weaken (hweaken T) (hweaken S)⟩

private theorem computableInO_countMasks :
    ∃ c, ComputableInOWithOutput countMasks encSymAndInstance (encList encNat)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c) := by
  have hnorm : ComputableInPolyTime (fun x : SymAndInstance => (normGates x).map (·, false))
      encSymAndInstance (encList (encProd encBits encBool)) := by
    have hbody : ComputableInPolyTime
        (fun p : ℕ × List Bool => ((List.range p.1).map fun i => p.2.getD i false, false))
        (encProd encUnary encBits) (encProd encBits encBool) :=
      (ComputableInPolyTime.mapToBitsWithInput (by fun_prop) (by fun_prop)).prod (const false)
    simpa [normGates, List.map_map, List.getD_eq_getElem?_getD, Function.comp_def] using
      mapWith hbody (by fun_prop) (by fun_prop)
  obtain ⟨d₁, _, hdeg₁⟩ := hnorm.exists_degree
  obtain ⟨d_masks, hmasks0⟩ := Turing.MultiTapeTM.computableInO_allMasks
  have hmasks : ComputableInOWithOutput (fun x : SymAndInstance => allMasks x.n) encSymAndInstance
      (encList encBits) _ _ := hmasks0.comp computableInO_n_nat
  obtain ⟨_, hmap_pair⟩ := ComputableInOWithOutput.streamMap
    (f := fun bs : List Bool => (bs, true)) ((id' (encIn := encBits)).prod (const true))
  have hmask := (BigOLe.of_le (enc_le_symBox (le_max_right d_masks 1) (fun _ => 0))).add
    (BigOLe.of_le fun x => Nat.mul_le_mul (Nat.le_add_right _ _)
      (Nat.pow_le_pow_right (by omega : 1 ≤ x.n + 1) (le_max_left d_masks 1)))
  obtain ⟨c_r, hright⟩ := symBox_stream_comp (k := 1) (hmasks.weaken hmask hmask)
    hmap_pair (fun _ => Nat.le_add_right _ _) (fun _ => le_rfl)
    (fun x => by rw [length_allMasks]; omega)
    fun x => by
      have : listMax (fun bs : List Bool => (encBits bs).length) (allMasks x.n) ≤ x.n :=
        listMax_le fun _ hbs => (length_of_mem_allMasks hbs).le
      nlinarith
  have htw := (BigOLe.of_le (A_pow_le_symBox (le_max_left d₁ c_r) (fun _ => 0))).add
    (BigOLe.of_le (symBox_mono (le_max_right d₁ c_r) (F₁ := fun _ => 0) fun _ => le_rfl))
  have htagged :
      ComputableInOWithOutput taggedMasks encSymAndInstance (encList (encProd encBits encBool))
        _ _ :=
    ((ComputableInOWithOutput.of_linear
      (ComputableInDegree.listAppend (encProd encBits encBool))).comp_linear
      (hdeg₁.inO.prod hright)).weaken htw htw
  have hM (x : SymAndInstance) :
      ∀ p ∈ taggedMasks x, (encProd encBits encBool p).length ≤ 2 * x.n + 8 :=
    fun p hp => by
      have hp1 := fst_length_mem_taggedMasks hp
      enc_len [hp1]
  have hlen_tag (x : SymAndInstance) :
      (taggedMasks x).length + 1 ≤ 2 ^ x.n + ((encSymAndInstance x).length + 1) := by
    have := gates_length_le_encSymAndInstance x
    simp only [taggedMasks, normGates, List.length_append, List.length_map, length_allMasks]
    omega
  obtain ⟨_, hsort⟩ := symBox_arity_radixSort htagged (fun x => (hlen_tag x).trans (by omega)) hM
  let width (l : List (List Bool × Bool)) :=
    Nat.log2 (l.length + 1) + listMax (fun p => (encProd encBits encBool p).length) l + 8
  obtain ⟨_, hfold⟩ := ComputableInOWithOutput.streamFold_const (encA := encProd encBits encBool)
    (encS := encNat) (encB := encNat) 0 (by fun_prop) (by fun_prop) (g := countEmitted 0)
    (countEmitted_streamEmit 0) (lMax := width) (B := fun l => (l.length + 1) * (width l + 1)) 1
    (fun l j _ => (length_encNat_le_log2
      ((streamState_count_le 0 l j).trans (by omega : 0 + l.length ≤ l.length + 1))).trans
      (by dsimp only [width]; omega))
    (fun l j hj => (le_listMax (f := fun p => (encProd encBits encBool p).length)
      (List.getElem_mem hj)).trans (by dsimp only [width]; omega))
    ⟨3, fun l => by
      obtain ⟨hl, hm⟩ := countEmitted_bounds 0 l
      have := (length_encList_le encNat (countEmitted 0 l) (b := width l) fun v hv =>
        (length_encNat_le_log2 ((hm v hv).trans (by omega : 0 + l.length ≤ l.length + 1))).trans
          (by dsimp [width]; omega)).trans (Nat.mul_le_mul_right _ hl)
      nlinarith⟩
  have hlen_sort (x : SymAndInstance) :
      (radixSortLSB x.n (taggedMasks x)).length + 1 ≤
        2 ^ x.n + ((encSymAndInstance x).length + 1) := by
    simpa only [radixSortLSB, (perm_radixStep _ _ _).length_eq] using hlen_tag x
  obtain ⟨C, h⟩ := symBox_stream_comp (src := fun x => radixSortLSB x.n (taggedMasks x))
    (k := 11) (width := width) hsort hfold
    (fun _ => Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _) _)
    (fun _ => by dsimp [width]; omega) (fun x => (hlen_sort x).trans (by omega))
    fun x => by
      have hl := hlen_sort x
      have hlog : Nat.log2 ((radixSortLSB x.n (taggedMasks x)).length + 1) ≤
          x.n + Nat.log2 ((encSymAndInstance x).length + 1) + 1 := by nat_log
      have hmax : listMax (fun p => (encProd encBits encBool p).length)
          (radixSortLSB x.n (taggedMasks x)) ≤ 2 * x.n + 8 :=
        listMax_le fun p hp => hM x p ((perm_radixStep _ _ _).subset hp)
      dsimp only [width]
      nlinarith
  exact ⟨C, symBox_zero_weaken h⟩

/-! ### Stage 3: Cyclic butterfly fast zeta transform over `List ℕ` -/

private abbrev passOddsAdd : List ℕ → List ℕ := Turing.MultiTapeTM.pairAdjacent (· + ·)

private def yatesStep (L : List ℕ) : List ℕ :=
  streamEvens L ++ passOddsAdd L

private def yatesZeta (n : ℕ) (L : List ℕ) : List ℕ :=
  yatesStep^[n] L

private theorem length_passOddsAdd_two_mul {L : List ℕ} {m : ℕ} (h : L.length = 2 * m) :
    (passOddsAdd L).length = m := by
  induction L using list_two_step_ind generalizing m with
  | h0 => simp [passOddsAdd, pairAdjacent] at h ⊢; omega
  | h1 _ => simp at h; omega
  | h2 _ _ _ ih =>
    rcases m with _ | m
    · simp at h
    · exact congrArg (· + 1) (ih (by simp at h; omega))

private theorem getElem_passOddsAdd {L : List ℕ} (k : ℕ) (hk : k < (passOddsAdd L).length) :
    ∃ h : 2 * k + 1 < L.length, (passOddsAdd L)[k] = L[2 * k]'(by omega) + L[2 * k + 1]'h := by
  induction L using list_two_step_ind generalizing k with
  | h0 | h1 _ => simp [passOddsAdd, pairAdjacent] at hk
  | h2 _ _ _ ih =>
    rcases k with _ | k
    · simp [passOddsAdd, pairAdjacent]
    · obtain ⟨hl, he⟩ := ih k (by simpa [passOddsAdd, pairAdjacent] using hk)
      exact ⟨by simp; omega,
        by simpa [passOddsAdd, pairAdjacent, Nat.mul_add, Nat.add_assoc] using he⟩

private theorem length_yatesStep_iter_two_pow {n i : ℕ} {L : List ℕ} (hL : L.length = 2 ^ n)
    (hi : i ≤ n) : (yatesStep^[i] L).length = 2 ^ n := by
  induction i with
  | zero => exact hL
  | succ i ih =>
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hlen := (ih (by omega)).trans hpow
    rw [Function.iterate_succ_apply', yatesStep, List.length_append, length_evens_two_mul hlen,
      length_passOddsAdd_two_mul hlen, hpow]
    omega

private def rotMaskSet (n i k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => k.testBit ((j.val + (n - i)) % n) = true

private theorem yatesStep_iter_correct {n : ℕ} (F : Finset (Fin n) → ℕ)
    (L₀ : List ℕ) (hLen : L₀.length = 2 ^ n)
    (hL₀ : ∀ k (hk : k < 2 ^ n), L₀[k]'(by omega) = F (maskSet n k)) :
    ∀ i (hi : i ≤ n), ∀ k (hk : k < 2 ^ n),
      (yatesStep^[i] L₀)[k]'((length_yatesStep_iter_two_pow hLen hi).symm ▸ hk) =
        yatesTransform (1 : ℕ) ((List.finRange n).take i) F (rotMaskSet n i k) := by
  intro i hi
  induction i with
  | zero => intro k hk; simpa [rotMaskSet, maskSet, Nat.mod_eq_of_lt] using hL₀ k hk
  | succ i ih =>
    intro k hk
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hLen_i : (yatesStep^[i] L₀).length = 2 * 2 ^ (n - 1) :=
      (length_yatesStep_iter_two_pow hLen (by omega)).trans hpow
    set L := yatesStep^[i] L₀
    set ci : Fin n := ⟨i, by omega⟩
    set S := rotMaskSet n (i + 1) k
    let m := k % 2 ^ (n - 1)
    have hm_lt : m < 2 ^ (n - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hrot_other (j : Fin n) (hj : j ≠ ci) (b : ℕ) (hb : b < 2) :
        j ∈ rotMaskSet n i (2 * m + b) ↔ j ∈ S := by
      have hne : j.val ≠ i := fun h => hj (Fin.ext h)
      have hr : (j.val + (n - (i + 1))) % n < n - 1 ∧
          (j.val + (n - i)) % n = (j.val + (n - (i + 1))) % n + 1 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [show j.val + (n - (i + 1)) = n + (j.val - i - 1) by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega), show j.val + (n - i) = n + (j.val - i) by omega,
            Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          omega
      simp only [rotMaskSet, S, Finset.mem_filter, Finset.mem_univ, true_and, hr.2]
      rw [Nat.testBit_succ, show (2 * m + b) / 2 = m by omega, Nat.testBit_mod_two_pow]
      simp [hr.1]
    have hrot0 : rotMaskSet n i (2 * m) = S.erase ci := Finset.ext fun j =>
      if hj : j = ci then by subst hj; simp [ci, rotMaskSet, Nat.add_sub_of_le (by omega : i ≤ n)]
      else by simpa [Finset.mem_erase, hj] using hrot_other j hj 0 (by decide)
    have hrot1 : rotMaskSet n i (2 * m + 1) = insert ci S := Finset.ext fun j =>
      if hj : j = ci then by subst hj; simp [ci, rotMaskSet, Nat.add_sub_of_le (by omega : i ≤ n)]
      else by simpa [Finset.mem_insert, hj] using hrot_other j hj 1 (by decide)
    have hci_next : ci ∈ S ↔ k.testBit (n - 1) = true := by
      simp [S, ci, rotMaskSet, show i + (n - (i + 1)) = n - 1 by omega,
        Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    rw [List.take_succ_eq_append_getElem (by simp; omega),
      show (List.finRange n)[i]'(by simp; omega) = ci by simp [ci],
      yatesTransform_append, yatesTransform_cons, yatesTransform_nil, yatesPass, one_smul]
    simp only [Function.iterate_succ_apply']
    change (yatesStep L)[k]'_ = _
    have hev_len := length_evens_two_mul hLen_i
    have ih₀ := ih (by omega) (2 * m) (by omega)
    have ih₁ := ih (by omega) (2 * m + 1) (by omega)
    by_cases hbit : k < 2 ^ (n - 1)
    · have hci_not : ci ∉ S := by rw [hci_next]; simp [Nat.testBit_lt_two_pow hbit]
      rw [ite_eq_right hci_not]
      simp only [yatesStep]
      rw [List.getElem_append_left (by omega), (getElem_evens (L := L) k (by omega)).2]
      simpa only [L, m, Nat.mod_eq_of_lt hbit, Finset.erase_eq_of_notMem hci_not] using
        ih₀.trans (congrArg _ hrot0)
    · have hci_mem : ci ∈ S := by
        rw [hci_next, Nat.testBit_eq_decide_div_mod_eq,
          show k = 2 ^ (n - 1) + (k - 2 ^ (n - 1)) by omega,
          Nat.add_div_left _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (by omega)]
        decide
      have hm_eq : k - 2 ^ (n - 1) = m :=
        (Nat.mod_eq_of_lt (by omega)).symm.trans (Nat.mod_eq_sub_mod (by omega)).symm
      rw [ite_eq_left hci_mem]
      simp only [yatesStep]
      rw [List.getElem_append_right (by omega)]
      simp only [hev_len]
      rw [(getElem_passOddsAdd (L := L) (k - 2 ^ (n - 1))
        (by rw [length_passOddsAdd_two_mul hLen_i]; omega)).2]
      simp only [hm_eq, L, ih₀, ih₁, hrot0, hrot1, Finset.insert_eq_of_mem hci_mem]
      rw [Nat.add_comm]

private theorem yatesZeta_eq_countList (x : SymAndInstance) :
    yatesZeta x.n (countMasks x) = x.countList := by
  have hlen_cm := countMasks_length x
  refine List.ext_getElem (by
      rw [yatesZeta, length_yatesStep_iter_two_pow hlen_cm le_rfl, x.length_countList])
    fun k _ hk' => ?_
  have hk : k < 2 ^ x.n := by simpa using hk'
  simp only [yatesZeta]
  have hrot : rotMaskSet x.n x.n k = maskSet x.n k := by
    ext j
    simp [rotMaskSet, mem_maskSet, Nat.mod_eq_of_lt j.isLt]
  rw [x.getElem_countList (fun _ => false) k hk',
    yatesStep_iter_correct (fun S => (x.gates.map (gateSet x.n)).count S) (countMasks x) hlen_cm
      (fun j hj => by simp only [countMasks_eq, List.getElem_map, List.getElem_range])
      x.n le_rfl k hk,
    List.take_of_length_le (by simp), hrot,
    yatesTransform_one_apply (List.nodup_finRange x.n) _ (by simp),
    equivFin_symm_eq_decide_mem_maskSet, count_eq_subsetZeta]
  exact Finset.sum_congr rfl fun T _ => by simp [gateMultiplicity, SymAndInstance.toSymAnd]

private theorem yatesZeta_mem_le (x : SymAndInstance) {v : ℕ}
    (hv : v ∈ yatesZeta x.n (countMasks x)) : v ≤ x.gates.length :=
  x.countList_le_gates_length (yatesZeta_eq_countList x ▸ hv)

private theorem yatesStep_mem_le {L : List ℕ} {M : ℕ} (hL : ∀ v ∈ L, v ≤ M) :
    ∀ v ∈ yatesStep L, v ≤ 2 * M := by
  intro v hv
  rcases List.mem_append.1 hv with hv | hv
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
    obtain ⟨h, he⟩ := getElem_evens k hk
    have := hL _ (List.getElem_mem h)
    omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hv
    obtain ⟨h, he⟩ := getElem_passOddsAdd k hk
    have := hL _ (List.getElem_mem (by omega : 2 * k < L.length))
    have := hL _ (List.getElem_mem h)
    omega

private theorem yatesStep_iter_mem_le (x : SymAndInstance) (i : ℕ) :
    ∀ v ∈ yatesStep^[i] (countMasks x), v ≤ 2 ^ i * x.gates.length := by
  induction i with
  | zero => simpa using fun v hv => countMasks_mem_le x hv
  | succ i ih =>
    intro v hv
    rw [Function.iterate_succ_apply'] at hv
    exact (yatesStep_mem_le ih v hv).trans_eq (by ring)

private theorem computableInO_yatesZeta :
    ∃ c, ComputableInOWithOutput (fun x : SymAndInstance => yatesZeta x.n (countMasks x))
      encSymAndInstance (encList encNat)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c) := by
  let F (d : ℕ) (L : List ℕ) :=
    (encList encNat L).length + (L.length + 1) * (listMax (fun v => (encNat v).length) L + 1) ^ d
  obtain ⟨d_ev, hev⟩ := ComputableInOWithOutput.streamEvens encNat
  obtain ⟨d_po, hpo0⟩ := ComputableInOWithOutput.streamPairAdjacentWith
    (encP := encUnit) (encA := encNat) (encB := encNat)
    (f := fun (_ : Unit) x y => x + y) (by fun_prop)
  have hpo :
      ComputableInOWithOutput passOddsAdd (encList encNat) (encList encNat) (F d_po) (F d_po) :=
    (hpo0.comp ((ComputableInOWithOutput.constZero (encMid := encUnit) ()).prod
      (ComputableInOWithOutput.id' (encMid := encList encNat)))).mono 3
      (fun _ => by enc_len [F, encStreamInput, encUnit_apply, zero_add])
      (fun _ => by enc_len [F, encStreamInput, encUnit_apply, zero_add])
  let D_st := max d_ev (max d_po 2)
  have hyst :
      ComputableInOWithOutput yatesStep (encList encNat) (encList encNat) (F D_st) (F D_st) := by
    refine ((ComputableInOWithOutput.of_linear (ComputableInDegree.listAppend encNat)).comp_linear
      (hev.prod hpo)).weaken ⟨2, fun L => ?_⟩ ⟨2, fun L => ?_⟩ <;>
    · dsimp only [F, D_st]
      set B := listMax (fun v => (encNat v).length) L + 1
      have h1 := Nat.mul_le_mul_left (L.length + 1)
        (Nat.pow_le_pow_right (n := B) (by omega) (by omega : d_ev ≤ max d_ev (max d_po 2)))
      have h2 := Nat.mul_le_mul_left (L.length + 1)
        (Nat.pow_le_pow_right (n := B) (by omega) (by omega : d_po ≤ max d_ev (max d_po 2)))
      nlinarith [Nat.le_mul_of_pos_left (B ^ d_ev) (Nat.succ_pos L.length)]
  obtain ⟨c_cm, hcm⟩ := computableInO_countMasks
  let W (x : SymAndInstance) := x.n + Nat.log2 ((encSymAndInstance x).length + 1) + 2
  have hmax_k (x : SymAndInstance) (k : ℕ) (hk : k ≤ x.n) :
      listMax (fun v => (encNat v).length) (yatesStep^[k] (countMasks x)) + 1 ≤ W x := by
    have := listMax_le fun v hv => (length_encNat_mono <| (yatesStep_iter_mem_le x k v hv).trans <|
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk)
        ((gates_length_le_encSymAndInstance x).trans (Nat.le_succ _))).trans
      (by rw [encNat_apply, Nat.size_eq_bits_len]; nat_log :
        (encNat (2 ^ x.n * ((encSymAndInstance x).length + 1))).length ≤
          x.n + Nat.log2 ((encSymAndInstance x).length + 1) + 1)
    dsimp only [W]
    omega
  have henc_k (x : SymAndInstance) (k : ℕ) (hk : k ≤ x.n) :
      (encList encNat (yatesStep^[k] (countMasks x))).length ≤ 2 ^ x.n * (2 * W x + 1) :=
    (length_encList_le encNat _ fun v hv => by
      have := (le_listMax hv).trans (Nat.le_of_succ_le (hmax_k x k hk))
      omega).trans (by rw [length_yatesStep_iter_two_pow (countMasks_length x) hk])
  let R_y (x : SymAndInstance) := 2 ^ x.n * (2 * W x + 1) + (2 ^ x.n + 1) * W x ^ D_st
  have hstep_R (x : SymAndInstance) (k : ℕ) (hk : k ≤ x.n) :
      F D_st (yatesStep^[k] (countMasks x)) ≤ R_y x := by
    have := henc_k x k hk
    have := Nat.mul_le_mul_left (2 ^ x.n + 1) (Nat.pow_le_pow_left (hmax_k x k hk) D_st)
    dsimp only [F, R_y]
    rw [length_yatesStep_iter_two_pow (countMasks_length x) hk]
    omega
  let C_y := max c_cm (2 * D_st + 3)
  have hNR : (fun x => (x.n + 1) * (R_y x + 2 ^ x.n * (2 * W x + 1) +
      ((encNat x.n).length + 1) ^ 2)) ≼ symBox C_y (fun _ => 0) :=
    (BigOLe.of_le fun x => by
      have hW1 : W x ≤ W x ^ D_st := Nat.le_self_pow (by dsimp [D_st]; omega) _
      have hsq : ((encNat x.n).length + 1) ^ 2 ≤ (2 ^ x.n + 1) * W x ^ D_st :=
        ((Nat.pow_le_pow_left (show (encNat x.n).length + 1 ≤ W x by
            have := length_encNat_le_self x.n
            dsimp only [W]
            omega) 2).trans
          (Nat.pow_le_pow_right (by dsimp only [W]; omega) (by dsimp only [D_st]; omega))).trans
          (Nat.le_mul_of_pos_left _ (Nat.add_pos_left (Nat.two_pow_pos _) _))
      have h1 : 2 ^ x.n * (2 * W x + 1) ≤ 3 * ((2 ^ x.n + 1) * W x ^ D_st) :=
        (Nat.mul_le_mul (show 2 ^ x.n ≤ 2 ^ x.n + 1 by omega)
          (by dsimp only [W] at hW1 ⊢; omega : 2 * W x + 1 ≤ 3 * W x ^ D_st)).trans_eq (by ring)
      exact (Nat.mul_le_mul (show x.n + 1 ≤ W x by dsimp only [W]; omega)
        (by
          dsimp only [R_y]
          omega : R_y x + 2 ^ x.n * (2 * W x + 1) + ((encNat x.n).length + 1) ^ 2 ≤
            8 * ((2 ^ x.n + 1) * W x ^ D_st))).trans_eq (by rw [pow_succ]; ring)).trans
      ((symBox_stream_work (entries := fun x => 2 ^ x.n + 1) (width := W) (k := 1) (e := D_st + 1)
        (fun _ => by omega) (fun x => by
        have := Nat.le_mul_of_pos_right x.n
          (show 0 < Nat.log2 ((encSymAndInstance x).length + 1) + 2 by omega)
        dsimp only [W]
        nlinarith) (by dsimp [C_y]; omega) (by dsimp [C_y]; omega) (fun _ => 0)).const_mul 8)
  have hT := ((BigOLe.of_le (enc_le_symBox (by omega : 1 ≤ C_y) (fun _ => 0))).add
    (BigOLe.of_le (symBox_zero_le_symBox (le_max_left c_cm _) (fun _ => 0)))).add hNR
  have hit := ComputableInOWithOutput.iterate computableInO_n_nat hcm hyst
    (R := R_y) (Q := R_y) (B := fun x => 2 ^ x.n * (2 * W x + 1)) hstep_R hstep_R henc_k
  exact ⟨C_y, symBox_zero_weaken (hit.weaken hT ((BigOLe.of_le fun x => by
    have := (show (encNat x.n).length ≤ (encNat x.n).length + 1 by omega).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    have := Nat.le_mul_of_pos_left (R_y x + 2 ^ x.n * (2 * W x + 1) + ((encNat x.n).length + 1) ^ 2)
      (by omega : 0 < x.n + 1)
    omega).trans hT))⟩

/-! ### Stage 4: Tabulating `out` and batched lookup via `gatherByKey` -/

private def tabulateStep (out : ℕ → Bool) (p : ℕ × List (ℕ × Bool)) : ℕ × List (ℕ × Bool) :=
  (p.1 + 1, (p.1, out p.1) :: p.2)

private def tabulateOut (out : ℕ → Bool) (s : ℕ) : List (ℕ × Bool) :=
  (s, out s) :: ((tabulateStep out)^[s] (0, [])).2

private theorem tabulateStep_iter (out : ℕ → Bool) (k : ℕ) :
    ((tabulateStep out)^[k] (0, [])).1 = k ∧
      ((tabulateStep out)^[k] (0, [])).2 =
        (List.range k).reverse.map fun j => (j, out j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [Function.iterate_succ_apply', tabulateStep, ih.1, ih.2, List.range_succ]

private theorem tabulateOut_eq (out : ℕ → Bool) (s : ℕ) :
    tabulateOut out s = (List.range (s + 1)).reverse.map fun j => (j, out j) := by
  simp [tabulateOut, (tabulateStep_iter out s).2, List.range_succ]

private theorem truthTableList_eq_gatherByKey (x : SymAndInstance) (out : ℕ → Bool) :
    gatherByKey x.gates.length.size false (tabulateOut out x.gates.length)
        (yatesZeta x.n (countMasks x)) =
      x.truthTableList out := by
  set s := x.gates.length
  have hnodup : ((tabulateOut out s).map Prod.fst).Nodup := by
    simpa [tabulateOut_eq, List.map_map, Function.comp_def] using List.nodup_range
  rw [gatherByKey_eq s.size false _ _ hnodup
      (fun p hp => by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (tabulateOut_eq out s ▸ hp)
        exact (Nat.lt_succ_iff.mp (List.mem_range.1 (List.mem_reverse.1 hj))).trans_lt
          (Nat.lt_size_self s))
      (fun v hv => (yatesZeta_mem_le x hv).trans_lt (Nat.lt_size_self s)),
    SymAndInstance.truthTableList_eq_map_countList, ← yatesZeta_eq_countList x]
  refine List.map_congr_left fun v hv => ?_
  rw [tabulateOut_eq, List.find?_map]
  cases hf : (List.range (s + 1)).reverse.find? (fun j => j == v) with
  | none => exact absurd (List.find?_eq_none.mp hf v (List.mem_reverse.2 <|
      List.mem_range.2 <| Nat.lt_succ_of_le <| yatesZeta_mem_le x hv)) (by simp)
  | some j =>
    obtain rfl : j = v := by simpa using List.find?_some hf
    simp [hf]

private theorem computableInO_tabulateOut {out : ℕ → Bool} {T S : ℕ → ℕ}
    (hT_mono : Monotone T) (hS_mono : Monotone S)
    (hout : ComputableInOWithOutput out encNat encBool T S) :
    ∃ c, ComputableInOWithOutput (fun x : SymAndInstance => tabulateOut out x.gates.length)
      encSymAndInstance (encList (encProd encNat encBool))
      (fun x => ((encSymAndInstance x).length + 1) ^ c * (T x.gates.length + 1))
      (fun x => ((encSymAndInstance x).length + 1) ^ c * (S x.gates.length + 1)) := by
  let encE := encProd encNat encBool
  let A (x : SymAndInstance) := (encSymAndInstance x).length + 1
  have hfst := ComputableInOWithOutput.fst encNat (encList encE)
  have hcons : ComputableInOWithOutput (fun p : ℕ × List (ℕ × Bool) => (p.1, out p.1) :: p.2)
      (encProd encNat (encList encE)) (encList encE)
      (fun p => (encProd encNat (encList encE) p).length + T p.1)
      (fun p => (encProd encNat (encList encE) p).length + S p.1) :=
    ((ComputableInOWithOutput.of_linear (ComputableInDegree.cons encE)).comp_linear
      ((hfst.prod (hout.comp hfst)).prod
        (ComputableInOWithOutput.snd encNat (encList encE)))).mono 4
      (fun _ => by omega) (fun _ => by omega)
  have hstep : ComputableInOWithOutput (tabulateStep out) (encProd encNat (encList encE))
      (encProd encNat (encList encE))
      (fun p => (encProd encNat (encList encE) p).length + ((encNat p.1).length + 1) ^ 2 + T p.1)
      (fun p => (encProd encNat (encList encE) p).length + ((encNat p.1).length + 1) ^ 2 + S p.1) :=
    ((ComputableInOWithOutput.natSucc.comp hfst).prod hcons).mono 2 (fun _ => by omega) fun p => by
      have := Nat.le_self_pow (by decide : 2 ≠ 0) ((encNat p.1).length + 1)
      omega
  have hk_len (x : SymAndInstance) {k : ℕ} (hk : k ≤ x.gates.length) :
      (encNat k).length + 1 ≤ A x :=
    Nat.succ_le_succ
      ((length_encNat_le_self k).trans (hk.trans (gates_length_le_encSymAndInstance x)))
  have hstep_enc_le (x : SymAndInstance) (k : ℕ) (hk : k ≤ x.gates.length) :
      (encProd encNat (encList encE) ((tabulateStep out)^[k] (0, []))).length ≤ 14 * A x ^ 2 := by
    obtain ⟨hf, hl⟩ := tabulateStep_iter out k
    have hkn : (encNat k).length ≤ A x := by have := hk_len x hk; omega
    have hlist := length_encList_le encE ((List.range k).reverse.map fun j => (j, out j))
      (b := 2 * A x + 3) fun p hp => by
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hp
        have := (length_encNat_mono
          (Nat.le_of_lt (List.mem_range.mp (List.mem_reverse.mp hm)))).trans hkn
        have := encBool_length_le_two (out m)
        enc_len [encE]
    simp only [List.length_map, List.length_reverse, List.length_range] at hlist
    have : k ≤ A x := (hk.trans (gates_length_le_encSymAndInstance x)).trans (Nat.le_succ _)
    rw [length_encProd, hf, hl]
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (A x), show 1 ≤ A x from Nat.succ_pos _]
  have hgl :
      ComputableInOWithOutput (fun x : SymAndInstance => x.gates.length) encSymAndInstance encNat
        (fun x => (encSymAndInstance x).length) (fun x => (encSymAndInstance x).length) :=
    (ComputableInOWithOutput.listLengthBin encBits).comp_linear encSymAndInstance_gates_inO
  have htab :
      ComputableInOWithOutput (fun x => tabulateOut out x.gates.length) encSymAndInstance
        (encList encE) _ _ :=
    (hcons.comp (ComputableInOWithOutput.iterate hgl
      (ComputableInOWithOutput.const (encIn := encSymAndInstance)
        (encMid := encProd encNat (encList encE)) ((0 : ℕ), ([] : List (ℕ × Bool))))
      hstep (R := fun x => 15 * A x ^ 2 + T x.gates.length)
      (Q := fun x => 15 * A x ^ 2 + S x.gates.length)
      (fun x k hk => by rw [(tabulateStep_iter out k).1]; linarith [hstep_enc_le x k hk,
        Nat.pow_le_pow_left (hk_len x hk) 2, hT_mono hk])
      (fun x k hk => by rw [(tabulateStep_iter out k).1]; linarith [hstep_enc_le x k hk,
        Nat.pow_le_pow_left (hk_len x hk) 2, hS_mono hk])
      hstep_enc_le)).of_enc_eq fun x => congrArg (encList encE) <| by
        simp only [Function.comp_apply, tabulateOut, (tabulateStep_iter out x.gates.length).1]
  have hmain (F : ℕ → ℕ) :
      (fun x : SymAndInstance => (encSymAndInstance x).length + (encSymAndInstance x).length +
        (x.gates.length + 1) * (15 * A x ^ 2 + F x.gates.length + 14 * A x ^ 2 +
          ((encNat x.gates.length).length + 1) ^ 2) +
        ((encProd encNat (encList encE) ((tabulateStep out)^[x.gates.length] (0, []))).length +
          F ((tabulateStep out)^[x.gates.length] (0, [])).1)) ≼
      fun x => A x ^ 3 * (F x.gates.length + 1) :=
    BigOLe.of_le_linear 48 0 fun x => by
      have hA1 : 1 ≤ A x ^ 3 := Nat.one_le_pow 3 (A x) (Nat.succ_pos _)
      have hA2 : A x ^ 2 ≤ A x ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      have hstep_b : (x.gates.length + 1) * (15 * A x ^ 2 + F x.gates.length + 14 * A x ^ 2 +
          ((encNat x.gates.length).length + 1) ^ 2) ≤ 30 * (A x ^ 3 * (F x.gates.length + 1)) :=
        (Nat.mul_le_mul
          (show x.gates.length + 1 ≤ A x from
            Nat.succ_le_succ (gates_length_le_encSymAndInstance x))
          (show _ ≤ 30 * A x ^ 2 * (F x.gates.length + 1) by
            nlinarith [Nat.pow_le_pow_left (hk_len x le_rfl) 2,
              Nat.one_le_pow 2 (A x) (Nat.succ_pos _)])).trans_eq (by ring)
      rw [(tabulateStep_iter out x.gates.length).1]
      have : (encSymAndInstance x).length ≤ A x := Nat.le_succ _
      nlinarith [hstep_enc_le x x.gates.length le_rfl, Nat.le_self_pow (by decide : 3 ≠ 0) (A x)]
  exact ⟨3, htab.weaken (hmain T) ((BigOLe.of_le fun x => by
    have := (show (encNat x.gates.length).length ≤ (encNat x.gates.length).length + 1 by omega)
      |>.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _)
    have := Nat.le_mul_of_pos_left (15 * A x ^ 2 + S x.gates.length + 14 * A x ^ 2 +
      ((encNat x.gates.length).length + 1) ^ 2) (by omega : 0 < x.gates.length + 1)
    omega).trans (hmain S))⟩

/-- **Williams's Evaluation Lemma on multi-tape Turing machines** ([Williams2014], Lemma 4.2,
Proof 1): given any monotonic binary-input Turing-machine evaluator `out` running in time `T` and
space `S`, `x.truthTableList out` is computed in time
`O((2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c * (T x.gates.length + 1)) * (x.n + 1) ^ c)`
and space
`O((2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c * (S x.gates.length + 1)) * (x.n + 1) ^ c)`. -/
theorem computableInO_truthTableList_of_computableInO {out : ℕ → Bool} {T S : ℕ → ℕ}
    (hT_mono : Monotone T) (hS_mono : Monotone S)
    (hout : ComputableInOWithOutput out encNat encBool T S) :
    ∃ c,
      ComputableInOWithOutput
      (fun x : SymAndInstance => x.truthTableList out) encSymAndInstance encBits
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c * (T x.gates.length + 1)) *
        (x.n + 1) ^ c)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c * (S x.gates.length + 1)) *
        (x.n + 1) ^ c) := by
  obtain ⟨c_sz, _, hsz⟩ := (ComputableInPolyTime.unary_to_binary.comp
    (ComputableInPolyTime.binary_size.comp
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop :
        ComputableInPolyTime (fun x : SymAndInstance => x.gates.length)
          encSymAndInstance encUnary)))).exists_degree
  obtain ⟨c_tab, htab⟩ := computableInO_tabulateOut hT_mono hS_mono hout
  obtain ⟨c_y, hyates⟩ := computableInO_yatesZeta
  let M (x : SymAndInstance) := Nat.log2 ((encSymAndInstance x).length + 1) + 2
  have hlog (x : SymAndInstance) {v : ℕ} (hv : v ≤ x.gates.length) : (encNat v).length ≤ M x :=
    (length_encNat_le_log2 (hv.trans ((gates_length_le_encSymAndInstance x).trans
      (Nat.le_succ _)))).trans (Nat.le_succ _)
  obtain ⟨d, hgather⟩ := computableInO_gatherByKey false hsz.inO htab hyates
    (fun x p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (tabulateOut_eq out x.gates.length ▸ hp)
      exact ⟨hlog x (Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_reverse.mp hj))),
        (encBool_length_le_two _).trans (Nat.le_add_left _ _)⟩)
    (fun x q hq => hlog x (yatesZeta_mem_le x hq))
  let C := c_sz + c_tab + c_y + 2 * (d + 1) + 1
  let g (x : SymAndInstance) := yatesZeta x.n (countMasks x)
  let N_g (x : SymAndInstance) := (tabulateOut out x.gates.length).length + (g x).length
  let W_g (x : SymAndInstance) := (encNat x.gates.length.size).length + (g x).length.size + M x + 1
  let K_g (x : SymAndInstance) := x.gates.length.size + (g x).length.size + 1
  have hwork (G : ℕ → ℕ) : (fun x => K_g x * ((N_g x + 1) * W_g x ^ d + 1)) ≼ symBox C G :=
    (BigOLe.of_le fun x => by
      have hm := Nat.mul_le_mul (Nat.le_add_left (K_g x) (W_g x))
        (Nat.add_le_add
          (Nat.mul_le_mul_left (N_g x + 1)
            (Nat.pow_le_pow_left (Nat.le_add_right (W_g x) (K_g x)) d))
          (Nat.mul_pos (Nat.add_pos_right (N_g x) Nat.one_pos)
            (Nat.one_le_pow d (W_g x + K_g x) (by dsimp only [K_g]; omega))))
      exact hm.trans_eq (by ring)).trans ((symBox_stream_work (entries := fun x => N_g x + 1)
      (width := fun x => W_g x + K_g x) (k := 8) (e := d + 1) (C := C)
      (fun x => by
        have := gates_length_le_encSymAndInstance x
        have := Nat.two_pow_pos x.n
        simp only [N_g, g, tabulateOut_eq, yatesZeta_eq_countList, List.length_map,
          List.length_reverse, List.length_range, SymAndInstance.length_countList]
        omega)
      (fun x => by
        have hg := gates_length_le_encSymAndInstance x
        have hsz_le : x.gates.length.size ≤ Nat.log2 ((encSymAndInstance x).length + 1) + 1 := by
          nat_log
        have hgs : (g x).length.size ≤ x.n + 1 := by
          rw [show (g x).length = 2 ^ x.n by simp [g, yatesZeta_eq_countList]]
          nat_log
        have := hlog x (Nat.size_le_self _)
        dsimp only [W_g, K_g, M] at this ⊢
        nlinarith)
      (by omega) (by omega) G).const_mul 2)
  have hbound (G : ℕ → ℕ) :=
    ((((BigOLe.of_le (enc_le_symBox (by omega : 1 ≤ C) G)).add
      (BigOLe.of_le (A_pow_le_symBox (by omega : c_sz ≤ C) G))).add
      (BigOLe.of_le (A_pow_mul_le_symBox (by omega : c_tab ≤ C) G))).add
      (BigOLe.of_le (symBox_zero_le_symBox (by omega : c_y ≤ C) G))).add (hwork G)
  exact ⟨C, (((ComputableInOWithOutput.of_linear ComputableInDegree.listToBits).comp_linear
    hgather).weaken (hbound T) ((BigOLe.of_le fun x => Nat.add_le_add_left
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) _).trans
        (hbound S))).of_enc_eq
    fun x => congrArg encBits (truthTableList_eq_gatherByKey x out).symm⟩

/-- **Williams's Evaluation Lemma on multi-tape Turing machines** ([Williams2014], Lemma 4.2,
Proof 1): for any polynomial-time symmetric gate evaluator `out`, evaluating `x.truthTableList out`
across all `2 ^ x.n` inputs runs in time and space
`O((2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c)`. -/
theorem computableInO_truthTableList {out : ℕ → Bool}
    (hout : ComputableInPolyTime out encNat encBool) :
    ∃ c,
      ComputableInOWithOutput
      (fun x : SymAndInstance => x.truthTableList out) encSymAndInstance encBits
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c) := by
  obtain ⟨d, _, hdeg⟩ := hout.exists_degree
  have hmono : Monotone fun n => ((encNat n).length + 1) ^ d := fun _ _ hab =>
    Nat.pow_le_pow_left (Nat.succ_le_succ (length_encNat_mono hab)) d
  obtain ⟨c, hc⟩ := computableInO_truthTableList_of_computableInO hmono hmono hdeg.inO
  refine ⟨c + d, hc.mono 2 (fun x => ?_) (fun x => ?_)⟩ <;>
  · set A := (encSymAndInstance x).length + 1
    have hB : ((encNat x.gates.length).length + 1) ^ d + 1 ≤ 2 * A ^ d := by
      have := length_encNat_le_self x.gates.length
      have := gates_length_le_encSymAndInstance x
      have := Nat.pow_le_pow_left (show (encNat x.gates.length).length + 1 ≤ A by omega) d
      have := Nat.one_le_pow d A (by omega)
      omega
    have h1 := Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul_left (A ^ c) hB) (2 ^ x.n))
      (Nat.pow_le_pow_right (by omega : 1 ≤ x.n + 1) (Nat.le_add_right c d))
    have hpow : A ^ c * (2 * A ^ d) = 2 * A ^ (c + d) := by rw [pow_add]; ring
    rw [hpow] at h1
    have := Nat.two_pow_pos x.n
    exact h1.trans ((Nat.mul_le_mul_right ((x.n + 1) ^ (c + d))
      (show 2 ^ x.n + 2 * A ^ (c + d) ≤ 2 * (2 ^ x.n + A ^ (c + d)) by omega)).trans
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 (Nat.le_succ _)))

/-- **Yates zeta count table on multi-tape Turing machines**: computing the satisfied-AND count for
all `2 ^ x.n` inputs (`SymAndInstance.countList`, independent of any symmetric output gate `out`)
runs in time and space `O((2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c)`. -/
theorem computableInO_countList :
    ∃ c, ComputableInOWithOutput SymAndInstance.countList encSymAndInstance (encList encNat)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c)
      (fun x => (2 ^ x.n + ((encSymAndInstance x).length + 1) ^ c) * (x.n + 1) ^ c) := by
  obtain ⟨c, hc⟩ := computableInO_yatesZeta
  exact ⟨c, hc.of_enc_eq fun x => congrArg (encList encNat) (yatesZeta_eq_countList x).symm⟩

end MultiTapeTM
end Cslib.Circuits.Boolean.SymAnd
