/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: candidate

public import Cslib.Computability.Encoding.Delimit
public import CslibFrontier.Computability.Circuit.Boolean.SizeAtTop
public import CslibFrontier.Computability.Circuit.Boolean.SortedSearch
public import CslibFrontier.Computability.Languages.QSparse
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import Cslib.Computability.Encoding.Basic
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Data.BitString.List.LowBits
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Nat.LogRpow

/-!
# Sparse witness bits for magnification

Fixed-width encoding of the witness language in the warm-up of
[Atserias and Müller, Theorem 12][AtseriasMuller2025], and the circuit half of that argument.
An input carries a length `n`, a count `t`, and an address `(j, p)`. The bit is `1` when `j` is
past `t`, the all-`true` sentinel, or when `j < t` and bit `p` of the augmented `j`-th string is
`1` in some strictly lexicographic list of `t` members of `Q` at length `n`. When `t` is the
number of such members, that list is unique, so the bit is the corresponding bit of
`paddingEntry`, and binary search over those bits (`Cslib.Circuits.Boolean.sortedMem`) decides
`Q`.

## Main definitions

* `Cslib.Magnification.sparseBound`: the sparsity bound `⌊2^{n^γ}⌋`.
* `Cslib.Magnification.encQuery`: the fixed-width address of bit `p` of row `j`.
* `Cslib.Magnification.BitTrue`: the witness bit at an address.
* `Cslib.Magnification.witnessLanguage`: the encodings of in-range addresses whose bit is `1`.
* `Cslib.Magnification.witnessCost`: the gate count of the binary-search circuit for `Q`.

## Main results

* `Cslib.Magnification.mem_witnessLanguage_iff`: membership of an encoded address is its bit.
* `Cslib.Magnification.complexity_slice_le_witnessCost`: a circuit of size `m ^ c` for the
  witness slice gives a circuit for `Q` of size `witnessCost`.
* `Cslib.Magnification.eventually_queryLen_le`: the address length is `O(n^{max(γ,0)+ε})`.
* `Cslib.Magnification.witnessCost_le`: `witnessCost` is at most `84 n q^(c+1) + 2` for address
  length `q`.
* `Cslib.Magnification.eventually_witnessCost_le`: `witnessCost` is eventually at most
  `⌊n^{1+δ}⌋` when `γ (c + 1) < δ`.
* `Cslib.Magnification.sizeAtTop_of_witness_sizeAtTop`: the circuit half of Theorem 12.

## Deviations from the source

The circuit queries the witness language at width `fieldWidth γ n`. The verifier in
`SparseWitnessNE` reads the width from the address and uses it to bound each row certificate.
The paper's `SIZE[n^c]` holds for all large `n`; the library's `SIZE` holds at every length, so
the statement uses eventual size (`Cslib.Circuits.Boolean.SizeAtTop`). The paper indexes a flat
position in the concatenation; here the address is a pair `(j, p)` and rows past the list are the
all-`true` sentinel. Gate constants, including the two gates for each hardwired bit, are absorbed
by the strict gap `γ (c + 1) < δ`.

## References

* [A. Atserias, M. Müller, *Simple general magnification of circuit lower bounds*,
  Theorem 12][AtseriasMuller2025]
-/

public section

namespace Cslib.Magnification

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Encoding Filter Language
open Cslib.ForMathlib.Language (sliceFinset mem_sliceFinset IsQSparse)

/-- `⌊2^{n^γ}⌋` for `n ≥ 1`, and `1` at `n = 0`. -/
@[expose] noncomputable def sparseBound (γ : ℝ) (n : ℕ) : ℕ :=
  if n = 0 then 1 else ⌊(2 : ℝ) ^ ((n : ℝ) ^ γ)⌋₊

/-- Width of the `t`, `j`, and `p` fields. At least one bit, and enough for `n` and the bound. -/
@[expose] noncomputable def fieldWidth (γ : ℝ) (n : ℕ) : ℕ :=
  max 1 (max (Nat.clog 2 (n + 1)) (Nat.clog 2 (sparseBound γ n + 1)))

/-- A canonical count field can represent the entire sparse slice. -/
lemma fieldWidth_gt_sparse (γ : ℝ) (n : ℕ) : sparseBound γ n < 2 ^ fieldWidth γ n :=
  Nat.lt_of_succ_le <| (Nat.clog_le_iff_le_pow one_lt_two).mp (by grind [fieldWidth])

/-- Length of an address at string length `n`: the self-delimiting header carrying `n`, plus
three fields. -/
@[expose] noncomputable def queryLen (γ : ℝ) (n : ℕ) : ℕ :=
  (delimit n.bits).length + 3 * fieldWidth γ n

/-- Address of bit `p` of row `j` in a table of `t` strings of length `n`. -/
@[expose] def encQuery (k n t j p : ℕ) : List Bool :=
  delimit n.bits ++ (BitString.lowBits k t ++
    (BitString.lowBits k j ++ BitString.lowBits k p))

lemma encQuery_length (γ : ℝ) (n t j p : ℕ) :
    (encQuery (fieldWidth γ n) n t j p).length = queryLen γ n := by
  simp only [encQuery, queryLen, BitString.length_lowBits, List.length_append]
  omega

/-- `t`, `j`, and `p` fit in one field. -/
@[expose] def InRange (k t j p : ℕ) : Prop :=
  t < 2 ^ k ∧ j < 2 ^ k ∧ p < 2 ^ k

/-- Bit `p` of `augment x`, and `false` once `p` passes the row. -/
@[expose] def augBit {n : ℕ} (x : BitString n) (p : ℕ) : Bool :=
  if p = 0 then false else if h : p - 1 < n then x ⟨p - 1, h⟩ else false

lemma augBit_augment {n : ℕ} (x : BitString n) (i : Fin (n + 1)) :
    augBit x i.val = augment x i := by
  cases i using Fin.cases <;> simp [augBit, augment_zero, augment_succ]

/-- The witness bit: the all-`true` sentinel past `t`, or bit `p` of the augmented `j`-th
string in some list of `t` members of `Q` whose binary values, most significant bit first,
strictly increase (so the list is strictly lexicographic, by `lexLE_iff_binaryValue_ofFn_le`). -/
@[expose] def BitTrue (Q : Language Bool) (n t j p : ℕ) : Prop :=
  t ≤ j ∨ ∃ (xs : List (BitString n)) (hj : j < xs.length),
    xs.length = t ∧
    List.Pairwise
      (fun a b => BitString.binaryValue (List.ofFn a) < BitString.binaryValue (List.ofFn b)) xs ∧
    (∀ x ∈ xs, List.ofFn x ∈ Q) ∧
    augBit (xs.get ⟨j, hj⟩) p = true

/-- A query has three fields of a common width after its self-delimiting header.
The width determines which rows the verifier can certify. -/
@[expose] def witnessLanguage (rows : ℕ → Language Bool) : Language Bool :=
  {w | ∃ k n t j p, InRange k t j p ∧ encQuery k n t j p = w ∧ BitTrue (rows k) n t j p}

lemma mem_witnessLanguage_iff {rows : ℕ → Language Bool} {k n t j p : ℕ}
    (hr : InRange k t j p) :
    encQuery k n t j p ∈ witnessLanguage rows ↔ BitTrue (rows k) n t j p := by
  refine ⟨?_, fun h => ⟨k, n, t, j, p, hr, rfl, h⟩⟩
  rintro ⟨k', n', t', j', p', hr', henc, hbit⟩
  obtain ⟨hbits, hsuf⟩ := delimit_append_inj henc
  obtain rfl := Nat.bits_injective hbits
  have hl := congrArg List.length hsuf
  simp only [List.length_append, BitString.length_lowBits] at hl
  obtain rfl : k' = k := by omega
  obtain ⟨ht, hrest⟩ := List.append_inj hsuf (by simp [BitString.length_lowBits])
  obtain ⟨hj, hp⟩ := List.append_inj hrest (by simp [BitString.length_lowBits])
  rw [BitString.lowBits_injective_of_lt hr'.1 hr.1 ht,
    BitString.lowBits_injective_of_lt hr'.2.1 hr.2.1 hj,
    BitString.lowBits_injective_of_lt hr'.2.2 hr.2.2 hp] at hbit
  exact hbit

/-- `encQuery` with the row field read from the hardwired index `idx`. -/
private noncomputable def wire (γ : ℝ) (n t : ℕ) (idx : BitString (fieldWidth γ n)) (p : ℕ) :
    BitString (queryLen γ n) :=
  BitString.ofList _ (encQuery (fieldWidth γ n) n t (BitString.equivFin _ idx) p)

private lemma sort_pairwise_lt {n : ℕ} (s : Finset (BitString n)) :
    List.Pairwise (fun a b => BitString.binaryValue (List.ofFn a) <
      BitString.binaryValue (List.ofFn b)) (s.sort lexLE) :=
  List.pairwise_iff_get.mpr fun i j hij =>
    lt_of_le_of_ne (lexLE_iff_binaryValue_ofFn_le.mp <|
        List.pairwise_iff_get.mp (Finset.pairwise_sort s lexLE) i j hij) fun h =>
      List.pairwise_iff_get.mp (Finset.sort_nodup s lexLE) i j hij <|
        lexLE_antisymm (lexLE_iff_binaryValue_ofFn_le.mpr h.le)
          (lexLE_iff_binaryValue_ofFn_le.mpr h.ge)

/-- The `j`-field of a wired input is the index, and every other field is constant. -/
private noncomputable def indexSubst (γ : ℝ) (n t p : ℕ) (k : Fin (queryLen γ n)) :
    Fin (fieldWidth γ n) ⊕ Bool :=
  if h : (delimit n.bits).length + fieldWidth γ n ≤ k.val ∧
      k.val < (delimit n.bits).length + 2 * fieldWidth γ n then
    .inl ⟨k.val - ((delimit n.bits).length + fieldWidth γ n), by omega⟩
  else
    .inr ((encQuery (fieldWidth γ n) n t 0 p).getD k.val false)

/-- One hardwired witness bit costs two gates more than the slice. -/
private lemma complexity_wireBit_le {γ : ℝ} {rows : ℕ → Language Bool} {n t p c : ℕ}
    (hs : complexity interpretation (single ((witnessLanguage rows).slice (queryLen γ n))) ≤
      (queryLen γ n) ^ c) :
    complexity interpretation (single fun idx : BitString (fieldWidth γ n) =>
      (witnessLanguage rows).slice (queryLen γ n) (wire γ n t idx p)) ≤
      (queryLen γ n) ^ c + 2 := by
  have hw (idx : BitString (fieldWidth γ n)) :
      substitute (indexSubst γ n t p) idx = wire γ n t idx p := by
    funext k
    simp only [substitute, wire, BitString.ofList, indexSubst, encQuery, List.getD_eq_getElem?_getD]
    split_ifs with hk
    · rw [Sum.elim_inl, List.getElem?_append_right (by omega),
        List.getElem?_append_right ((BitString.length_lowBits _ _).symm ▸ by omega),
        BitString.length_lowBits,
        List.getElem?_append_left ((BitString.length_lowBits _ _).symm ▸ by omega),
        ← List.getD_eq_getElem?_getD, BitString.getD_lowBits (by omega),
        BitString.testBit_equivFin idx ⟨_, by omega⟩]
      congr 2
      omega
    · simp only [Sum.elim_inr, List.getElem?_append, BitString.length_lowBits]
      split_ifs <;> first | rfl | omega
  simpa only [hw] using
    (complexity_substitute_le (indexSubst γ n t p)
      ((witnessLanguage rows).slice (queryLen γ n))).trans (Nat.add_le_add_right hs 2)

/-- The augmented row read off the witness slice. -/
private noncomputable def entryOf (γ : ℝ) (rows : ℕ → Language Bool) (n t : ℕ) :
    BitString (fieldWidth γ n) → BitString (n + 1) :=
  fun idx i => (witnessLanguage rows).slice (queryLen γ n) (wire γ n t idx i.val)

/-- Membership in the wired table, including the two gates that prepend the leading `false`. -/
@[expose] noncomputable def witnessCost (γ : ℝ) (c n : ℕ) : ℕ :=
  (fieldWidth γ n + 2) *
    rowCost ((n + 1) * ((queryLen γ n) ^ c + 2)) (n + 1) + 2

/-- Hardwires the leading `false` of `augment`, leaving the remaining `n` bits free. -/
private def augmentSubst (n : ℕ) : Fin (n + 1) → Fin n ⊕ Bool :=
  fun i => if h : i.val = 0 then .inr false else .inl ⟨i.val - 1, by have := i.isLt; omega⟩

/-- At the true cardinality, the wired row is the padded sorted row. -/
private lemma entryOf_eq_paddingEntry {γ : ℝ} {Q : Language Bool} {rows : ℕ → Language Bool} {n : ℕ}
    (hrows : ∀ x : BitString n, List.ofFn x ∈ rows (fieldWidth γ n) ↔ List.ofFn x ∈ Q)
    (hcard : (sliceFinset Q n).card < 2 ^ fieldWidth γ n) :
    entryOf γ rows n (sliceFinset Q n).card = paddingEntry (sliceFinset Q n) := by
  funext idx i
  set s := sliceFinset Q n
  have hp : i.val < 2 ^ fieldWidth γ n :=
    lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt)
      (Nat.lt_of_succ_le <| (Nat.clog_le_iff_le_pow one_lt_two).mp (by grind [fieldWidth]))
  rw [Bool.eq_iff_iff, entryOf, slice_eq_true_iff, wire,
    BitString.ofFn_ofList (encQuery_length γ n _ _ _),
    mem_witnessLanguage_iff ⟨hcard, (BitString.equivFin _ idx).isLt, hp⟩, BitTrue]
  simp only [hrows]
  by_cases hlt : (BitString.equivFin _ idx : ℕ) < s.card
  · rw [paddingEntry_of_lt hlt, ← augBit_augment]
    refine ⟨?_, fun haug => Or.inr ⟨s.sort lexLE, by rwa [Finset.length_sort],
      Finset.length_sort lexLE, sort_pairwise_lt s, fun x hx => by
        simpa [s, mem_sliceFinset, slice_eq_true_iff] using (Finset.mem_sort lexLE).mp hx, haug⟩⟩
    rintro (hge | ⟨xs, hjxs, hlen, hpw, hmem, haug⟩)
    · omega
    · have : Std.Irrefl (fun a b : BitString n =>
          BitString.binaryValue (List.ofFn a) < BitString.binaryValue (List.ofFn b)) :=
        ⟨fun _ => lt_irrefl _⟩
      have : Std.Antisymm (fun a b : BitString n =>
          BitString.binaryValue (List.ofFn a) < BitString.binaryValue (List.ofFn b)) :=
        ⟨fun _ _ hab hba => (lt_asymm hab hba).elim⟩
      have hset : xs.toFinset = s := Finset.eq_of_subset_of_card_le
        (fun x hx => by
          simpa [s, mem_sliceFinset, slice_eq_true_iff] using hmem x (List.mem_toFinset.mp hx))
        (by rw [List.toFinset_card_of_nodup hpw.nodup, hlen])
      have hxs : xs = s.sort lexLE := hpw.eq_of_mem_iff (sort_pairwise_lt s) fun a => by
        rw [← List.mem_toFinset, hset, Finset.mem_sort]
      subst hxs
      exact haug
  · rw [paddingEntry_of_ge (by omega)]
    simp [show s.card ≤ (BitString.equivFin _ idx : ℕ) by omega]

/-- A circuit for the witness slice is a circuit for `Q`, at the cost `witnessCost`. -/
lemma complexity_slice_le_witnessCost {γ : ℝ} {Q : Language Bool} {rows : ℕ → Language Bool}
    {n c : ℕ}
    (hs : complexity interpretation (single ((witnessLanguage rows).slice (queryLen γ n))) ≤
      (queryLen γ n) ^ c)
    (hrows : ∀ x : BitString n, List.ofFn x ∈ rows (fieldWidth γ n) ↔ List.ofFn x ∈ Q)
    (hcard : (sliceFinset Q n).card < 2 ^ fieldWidth γ n) :
    complexity interpretation (single (Q.slice n)) ≤ witnessCost γ c n := by
  have hent_eq := entryOf_eq_paddingEntry (γ := γ) (Q := Q) (n := n) hrows hcard
  have heq : single (Q.slice n) = single fun x : BitString n =>
      sortedMem (entryOf γ rows n (sliceFinset Q n).card) (substitute (augmentSubst n) x) := by
    funext x _
    have haug : substitute (augmentSubst n) x = augment x := funext fun i => by
      cases i using Fin.cases <;> simp [substitute, augmentSubst, augment_zero, augment_succ]
    simp only [single, haug, hent_eq]
    rw [eq_comm, Bool.eq_iff_iff, sortedMem_iff (paddingEntry_mono _) (augment x),
      paddingEntry_mem_iff hcard.le, mem_sliceFinset]
  have hent : complexity interpretation (entryOf γ rows n (sliceFinset Q n).card) ≤
      (n + 1) * ((queryLen γ n) ^ c + 2) :=
    (complexity_pi_le _).trans <|
      (Finset.sum_le_sum fun i _ => complexity_wireBit_le (p := i.val) hs).trans_eq (by simp)
  rw [heq]
  refine (complexity_substitute_le (augmentSubst n) _).trans (Nat.add_le_add_right ?_ 2)
  exact (complexity_sortedMem_le _).trans <|
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hent _) _)

private lemma queryLen_le (γ : ℝ) {n : ℕ} (hn : 0 < n) :
    queryLen γ n ≤ 5 * n.size + 3 * ⌊(n : ℝ) ^ γ⌋₊ + 10 := by
  have ha : Nat.clog 2 (n + 1) ≤ n.size :=
    (Nat.clog_le_iff_le_pow one_lt_two).mpr (Nat.lt_size_self n)
  have hb : Nat.clog 2 (sparseBound γ n + 1) ≤ ⌊(n : ℝ) ^ γ⌋₊ + 1 := by
    simp only [sparseBound, hn.ne', ↓reduceIte]
    refine (Nat.clog_le_iff_le_pow one_lt_two).mpr ?_
    rw [← Nat.lt_iff_add_one_le, Nat.floor_lt (by positivity), Nat.cast_pow, Nat.cast_ofNat,
      ← Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (Nat.lt_floor_add_one _)
  have hh : (delimit n.bits).length = 2 * n.size + 1 := by
    simp [length_delimit, Nat.size_eq_bits_len]
  simp only [queryLen, hh, fieldWidth]
  omega

/-- The gate count `witnessCost` is at most `84 n q^(c+1) + 2` for address length `q`. -/
theorem witnessCost_le {γ : ℝ} {c n : ℕ} (hn : 0 < n) :
    witnessCost γ c n ≤ 84 * n * queryLen γ n ^ (c + 1) + 2 := by
  set q := queryLen γ n
  have hfw : fieldWidth γ n + 2 ≤ 2 * q := by
    have : 1 ≤ fieldWidth γ n := le_max_left ..
    simp only [q, queryLen, length_delimit]
    omega
  have h1 : 1 ≤ q ^ c := Nat.one_le_pow c q (by omega)
  have hrow : rowCost ((n + 1) * (q ^ c + 2)) (n + 1) ≤ 42 * n * q ^ c := by
    dsimp only [rowCost]
    nlinarith [Nat.mul_le_mul hn h1]
  have hmul := Nat.mul_le_mul hfw hrow
  have hcoef : 2 * q * (42 * n * q ^ c) = 84 * n * q ^ (c + 1) := by
    rw [pow_succ]
    ring
  exact Nat.add_le_add_right (hmul.trans_eq hcoef) 2

/-- The address length is `O(n^{max(γ,0)+ε})`. -/
theorem eventually_queryLen_le {γ ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (queryLen γ n : ℝ) ≤ 4 * (n : ℝ) ^ (max γ 0 + ε) := by
  filter_upwards [Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 0 3 1
      (K := (5 : ℝ)) (by norm_num) hε, eventually_gt_atTop 0] with n hlog hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : (queryLen γ n : ℝ) ≤ 5 * (n.size : ℝ) + 3 * (⌊(n : ℝ) ^ γ⌋₊ : ℝ) + 10 := by
    exact_mod_cast queryLen_le γ hn
  have hs : (n.size : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
    exact_mod_cast Nat.size_le_log_two_add_one n
  have hfloor : (⌊(n : ℝ) ^ γ⌋₊ : ℝ) ≤ (n : ℝ) ^ (max γ 0 + ε) :=
    (Nat.floor_le (by positivity)).trans <|
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [le_max_left γ 0])
  have hεle : (n : ℝ) ^ ε ≤ (n : ℝ) ^ (max γ 0 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [le_max_right γ 0])
  simp only [pow_one, Nat.add_zero, Nat.cast_ofNat] at hlog
  linarith

/-- `witnessCost` is eventually at most `⌊n^{1+δ}⌋` when `γ (c + 1) < δ`. -/
theorem eventually_witnessCost_le {γ δ : ℝ} {c : ℕ} (hδ : 0 < δ)
    (hγ : γ * ((c : ℝ) + 1) < δ) :
    ∀ᶠ n : ℕ in atTop, witnessCost γ c n ≤ ⌊(n : ℝ) ^ (1 + δ)⌋₊ := by
  set β : ℝ := max γ 0
  have hβ : β * ((c : ℝ) + 1) < δ := by
    rcases max_choice γ 0 with h | h <;> simp only [β, h, zero_mul] <;> assumption
  set ε : ℝ := (δ - β * ((c : ℝ) + 1)) / (2 * ((c : ℝ) + 1))
  have hε : 0 < ε := div_pos (sub_pos.mpr hβ) (by positivity)
  set α : ℝ := 1 + (β + ε) * ((c : ℝ) + 1)
  have hα : α < 1 + δ := by
    dsimp only [α, ε]
    field_simp
    linarith
  filter_upwards [eventually_mul_rpow_le_rpow hα ((84 : ℝ) * 4 ^ (c + 1) + 2),
    eventually_queryLen_le (γ := γ) hε, eventually_gt_atTop 0] with n habs hqle hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hwc : (witnessCost γ c n : ℝ) ≤ 84 * n * (queryLen γ n : ℝ) ^ (c + 1) + 2 := by
    exact_mod_cast witnessCost_le (γ := γ) (c := c) hn
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ α :=
    Real.one_le_rpow hn1 (by nlinarith [le_max_right γ 0])
  have hpow : (4 * (n : ℝ) ^ (β + ε)) ^ (c + 1) * n = 4 ^ (c + 1) * (n : ℝ) ^ α := by
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (β + ε)), ← Real.rpow_mul (by positivity),
      Nat.cast_add, Nat.cast_one, mul_assoc, mul_comm _ (n : ℝ),
      ← Real.rpow_one_add' (by positivity) (by positivity)]
  refine Nat.le_floor (le_trans ?_ habs)
  have hqpow : (queryLen γ n : ℝ) ^ (c + 1) ≤ (4 * (n : ℝ) ^ (β + ε)) ^ (c + 1) := by gcongr
  nlinarith [mul_le_mul_of_nonneg_left hqpow (by positivity : (0 : ℝ) ≤ 84 * n)]

/-- The circuit half of [Atserias and Müller, Theorem 12][AtseriasMuller2025].
When certified rows agree with `Q` at the canonical widths, circuits of size `m ^ c` for all
long witness slices give `Q` eventual circuit size `⌊n^{1+δ}⌋`. -/
theorem sizeAtTop_of_witness_sizeAtTop {rows : ℕ → Language Bool} {γ δ : ℝ} {c : ℕ}
    {Q : Language Bool}
    (hδ : 0 < δ) (hγ : γ * ((c : ℝ) + 1) < δ) (hsparse : IsQSparse (sparseBound γ) Q)
    (hrows : ∀ n (x : BitString n), List.ofFn x ∈ rows (fieldWidth γ n) ↔ List.ofFn x ∈ Q)
    (hK : witnessLanguage rows ∈ SizeAtTop (fun m => m ^ c)) :
    Q ∈ SizeAtTop (fun n => ⌊(n : ℝ) ^ (1 + δ)⌋₊) := by
  simp only [SizeAtTop, Set.mem_ofPred_eq] at hK ⊢
  have htend : Tendsto (queryLen γ) atTop atTop := tendsto_atTop_atTop.mpr fun N =>
    ⟨2 ^ N, fun n hn => by
      have : N ≤ Nat.clog 2 (n + 1) :=
        (Nat.clog_pow 2 N one_lt_two).symm.trans_le (Nat.clog_mono_right 2 (by omega))
      simp only [queryLen, fieldWidth]
      omega⟩
  filter_upwards [htend.eventually hK, eventually_witnessCost_le hδ hγ] with n hs hc
  exact (complexity_slice_le_witnessCost hs (hrows n)
    (lt_of_le_of_lt (hsparse.card_le n) (fieldWidth_gt_sparse γ n))).trans hc

end Cslib.Magnification
