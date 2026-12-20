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
import Mathlib.Data.List.GetD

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

private lemma floor_rpow_lt_two_pow (γ : ℝ) (n : ℕ) :
    ⌊(2 : ℝ) ^ ((n : ℝ) ^ γ)⌋₊ < 2 ^ (⌊(n : ℝ) ^ γ⌋₊ + 1) := by
  have hr : (n : ℝ) ^ γ < (⌊(n : ℝ) ^ γ⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hpow : (2 : ℝ) ^ ((n : ℝ) ^ γ) < (2 : ℝ) ^ ((⌊(n : ℝ) ^ γ⌋₊ : ℝ) + 1) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two hr
  have hnat : (2 : ℝ) ^ ((⌊(n : ℝ) ^ γ⌋₊ : ℝ) + 1) =
      (2 ^ (⌊(n : ℝ) ^ γ⌋₊ + 1) : ℕ) := by
    have hcast : (⌊(n : ℝ) ^ γ⌋₊ : ℝ) + 1 = (⌊(n : ℝ) ^ γ⌋₊ + 1 : ℕ) := by
      simp
    rw [hcast, Real.rpow_natCast]
    norm_cast
  rw [Nat.floor_lt (by positivity), ← hnat]
  exact hpow

/-- A canonical count field can represent the entire sparse slice. -/
lemma fieldWidth_gt_sparse (γ : ℝ) (n : ℕ) : sparseBound γ n < 2 ^ fieldWidth γ n := by
  have hclog : Nat.clog 2 (sparseBound γ n + 1) ≤ fieldWidth γ n := by
    simp only [fieldWidth]; omega
  have hle := (Nat.clog_le_iff_le_pow (by decide)).mp hclog
  omega

private lemma fieldWidth_gt_index (γ : ℝ) (n : ℕ) : n < 2 ^ fieldWidth γ n := by
  have hclog : Nat.clog 2 (n + 1) ≤ fieldWidth γ n := by
    simp only [fieldWidth]; omega
  have hle := (Nat.clog_le_iff_le_pow (by decide)).mp hclog
  omega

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
  simp only [encQuery, queryLen,  BitString.length_lowBits, List.length_append, length_delimit,
    Nat.size_eq_bits_len]
  omega

private lemma queryLen_tendsto (γ : ℝ) : Tendsto (queryLen γ) atTop atTop := by
  rw [tendsto_atTop]
  intro N
  rw [eventually_atTop]
  refine ⟨2 ^ N, fun n hn => ?_⟩
  have hclog : N ≤ Nat.clog 2 (n + 1) := by
    by_contra hlt
    have hle : Nat.clog 2 (n + 1) ≤ N := by omega
    have := (Nat.clog_le_iff_le_pow (by decide)).mp hle
    omega
  have : Nat.clog 2 (n + 1) ≤ fieldWidth γ n := by simp only [fieldWidth]; omega
  have : fieldWidth γ n ≤ queryLen γ n := by simp only [queryLen]; omega
  omega

/-- `t`, `j`, and `p` fit in one field. -/
@[expose] def InRange (k t j p : ℕ) : Prop :=
  t < 2 ^ k ∧ j < 2 ^ k ∧ p < 2 ^ k

private lemma encQuery_inj {k n t j p k' n' t' j' p' : ℕ}
    (hr : InRange k t j p) (hr' : InRange k' t' j' p')
    (h : encQuery k n t j p = encQuery k' n' t' j' p') :
    k = k' ∧ n = n' ∧ t = t' ∧ j = j' ∧ p = p' := by
  obtain ⟨hbits, hsuf⟩ := delimit_append_inj h
  obtain rfl := Nat.bits_injective hbits
  have hl := congrArg List.length hsuf
  simp only [List.length_append, BitString.length_lowBits] at hl
  obtain rfl : k = k' := by omega
  obtain ⟨ht, hrest⟩ := List.append_inj hsuf (by simp [BitString.length_lowBits])
  obtain ⟨hj, hp⟩ := List.append_inj hrest (by simp [BitString.length_lowBits])
  exact ⟨rfl, rfl, BitString.lowBits_injective_of_lt hr.1 hr'.1 ht,
    BitString.lowBits_injective_of_lt hr.2.1 hr'.2.1 hj,
    BitString.lowBits_injective_of_lt hr.2.2 hr'.2.2 hp⟩

/-- Bit `p` of `augment x`, and `false` once `p` passes the row. -/
@[expose] def augBit {n : ℕ} (x : BitString n) (p : ℕ) : Bool :=
  if p = 0 then false else if h : p - 1 < n then x ⟨p - 1, h⟩ else false

lemma augBit_augment {n : ℕ} (x : BitString n) (i : Fin (n + 1)) :
    augBit x i.val = augment x i := by
  induction i using Fin.cases with
  | zero => simp [augBit, augment_zero]
  | succ i => simp [augBit, augment_succ, i.isLt]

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
  constructor
  · rintro ⟨_, _, _, _, _, hr', henc, hbit⟩
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := encQuery_inj hr' hr henc
    exact hbit
  · exact fun h => ⟨k, n, t, j, p, hr, rfl, h⟩

/-- `encQuery` with the row field read from the hardwired index `idx`. -/
private noncomputable def wire (γ : ℝ) (n t : ℕ) (idx : BitString (fieldWidth γ n)) (p : ℕ) :
    BitString (queryLen γ n) :=
  BitString.ofList _ (encQuery (fieldWidth γ n) n t (BitString.equivFin _ idx) p)

/-- Inside the row field, an address bit is a bit of the row index. -/
private lemma getD_encQuery_row {w n t j p k : ℕ} (h1 : (delimit n.bits).length + w ≤ k)
    (h2 : k < (delimit n.bits).length + 2 * w) :
    (encQuery w n t j p).getD k false = j.testBit (k - ((delimit n.bits).length + w)) := by
  set X := delimit n.bits ++ BitString.lowBits w t
  have hX : X.length = (delimit n.bits).length + w := by simp [X]
  have he : encQuery w n t j p = X ++ (BitString.lowBits w j ++ BitString.lowBits w p) := by
    simp [encQuery, X]
  rw [he, List.getD_append_right X _ false k (by omega), hX,
    List.getD_append (BitString.lowBits w j) _ false (k - ((delimit n.bits).length + w))
      (by rw [BitString.length_lowBits]; omega),
    BitString.getD_lowBits (by omega)]

/-- Outside the row field, an address bit does not depend on the row index. -/
private lemma getD_encQuery_of_not_row {w n t j j' p k : ℕ}
    (hk : ¬ ((delimit n.bits).length + w ≤ k ∧ k < (delimit n.bits).length + 2 * w)) :
    (encQuery w n t j p).getD k false = (encQuery w n t j' p).getD k false := by
  set X := delimit n.bits ++ BitString.lowBits w t
  have hX : X.length = (delimit n.bits).length + w := by simp [X]
  have he (j) : encQuery w n t j p = X ++ (BitString.lowBits w j ++ BitString.lowBits w p) := by
    simp [encQuery, X]
  rw [he, he]
  by_cases h : k < X.length
  · rw [List.getD_append X _ _ _ h, List.getD_append X _ _ _ h]
  have hj (j : ℕ) : (BitString.lowBits w j).length ≤ k - X.length := by
    rw [BitString.length_lowBits]; omega
  rw [List.getD_append_right X _ false k (by omega), List.getD_append_right X _ false k (by omega),
    List.getD_append_right _ _ false _ (hj j), List.getD_append_right _ _ false _ (hj j')]
  simp

private lemma sort_pairwise_lt {n : ℕ} (s : Finset (BitString n)) :
    List.Pairwise (fun a b => BitString.binaryValue (List.ofFn a) <
      BitString.binaryValue (List.ofFn b)) (s.sort lexLE) := by
  rw [List.pairwise_iff_get]
  intro i j hij
  have hle := (List.pairwise_iff_get.mp (Finset.pairwise_sort s lexLE)) i j hij
  have hne : (s.sort lexLE).get i ≠ (s.sort lexLE).get j :=
    (List.pairwise_iff_get.mp (Finset.sort_nodup s lexLE)) i j hij
  rw [lexLE_iff_binaryValue_ofFn_le] at hle
  exact lt_of_le_of_ne hle fun h => hne <| lexLE_antisymm
    (lexLE_iff_binaryValue_ofFn_le.mpr h.le) (lexLE_iff_binaryValue_ofFn_le.mpr h.ge)

private lemma bitTrue_of_padding {γ : ℝ} {n : ℕ} {Q : Language Bool} {j : ℕ} {i : Fin (n + 1)}
    (hj : j < 2 ^ fieldWidth γ n) :
    let s := sliceFinset Q n
    paddingEntry s ((BitString.equivFin _).symm ⟨j, hj⟩) i = true →
      BitTrue Q n s.card j i.val := by
  intro s hbit
  by_cases hge : s.card ≤ j
  · exact Or.inl hge
  · have hlt : j < s.card := by omega
    have hlen : j < (s.sort lexLE).length := by
      rw [Finset.length_sort (s := s) (r := lexLE)]
      exact hlt
    right
    refine ⟨s.sort lexLE, hlen, Finset.length_sort (s := s) (r := lexLE),
      sort_pairwise_lt s, ?_, ?_⟩
    · intro x hx
      simpa [s, mem_sliceFinset, slice_eq_true_iff] using (Finset.mem_sort lexLE).mp hx
    · rw [paddingEntry_of_lt (by simpa using hlt)] at hbit
      rw [augBit_augment]
      simpa using hbit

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
  have hsub := complexity_substitute_le (indexSubst γ n t p)
    ((witnessLanguage rows).slice (queryLen γ n))
  have hw (idx : BitString (fieldWidth γ n)) : substitute (indexSubst γ n t p) idx =
      wire γ n t idx p := by
    funext k
    simp only [substitute, wire, BitString.ofList, indexSubst]
    split_ifs with hk
    · rw [Sum.elim_inl, getD_encQuery_row hk.1 hk.2, BitString.testBit_equivFin idx ⟨_, _⟩]
    · exact getD_encQuery_of_not_row hk
  have heq : single (fun idx : BitString (fieldWidth γ n) =>
      (witnessLanguage rows).slice (queryLen γ n) (wire γ n t idx p)) =
      single (fun idx => (witnessLanguage rows).slice (queryLen γ n)
        (substitute (indexSubst γ n t p) idx)) := by
    funext idx _
    simp [single, hw idx]
  rw [heq]
  exact hsub.trans (Nat.add_le_add_right hs 2)

/-- The augmented row read off the witness slice. -/
private noncomputable def entryOf (γ : ℝ) (rows : ℕ → Language Bool) (n t : ℕ) :
    BitString (fieldWidth γ n) → BitString (n + 1) :=
  fun idx i => (witnessLanguage rows).slice (queryLen γ n) (wire γ n t idx i.val)

private lemma complexity_entryOf_le {γ : ℝ} {rows : ℕ → Language Bool} {n t c : ℕ}
    (hs : complexity interpretation (single ((witnessLanguage rows).slice (queryLen γ n))) ≤
      (queryLen γ n) ^ c) :
    complexity interpretation (entryOf γ rows n t) ≤ (n + 1) * ((queryLen γ n) ^ c + 2) := by
  have hpi := complexity_pi_le (I := interpretation) (fun i : Fin (n + 1) =>
    fun idx : BitString (fieldWidth γ n) =>
      (witnessLanguage rows).slice (queryLen γ n) (wire γ n t idx i.val))
  refine hpi.trans ?_
  have hbit : ∀ i : Fin (n + 1),
      complexity interpretation (single fun idx : BitString (fieldWidth γ n) =>
        (witnessLanguage rows).slice (queryLen γ n) (wire γ n t idx i.val)) ≤
      (queryLen γ n) ^ c + 2 :=
    fun i => complexity_wireBit_le (p := i.val) hs
  refine (Finset.sum_le_sum fun i _ => hbit i).trans ?_
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Membership in the wired table, including the two gates that prepend the leading `false`. -/
@[expose] noncomputable def witnessCost (γ : ℝ) (c n : ℕ) : ℕ :=
  (fieldWidth γ n + 2) *
    rowCost ((n + 1) * ((queryLen γ n) ^ c + 2)) (n + 1) + 2

/-- Hardwires the leading `false` of `augment`, leaving the remaining `n` bits free. -/
private def augmentSubst (n : ℕ) : Fin (n + 1) → Fin n ⊕ Bool :=
  fun i => if h : i.val = 0 then .inr false else .inl ⟨i.val - 1, by have := i.isLt; omega⟩

private lemma substitute_augmentSubst {n : ℕ} (x : BitString n) :
    substitute (augmentSubst n) x = augment x := by
  funext i
  induction i using Fin.cases with
  | zero => simp [substitute, augmentSubst, augment_zero]
  | succ i => simp [substitute, augmentSubst, augment_succ]

private lemma complexity_augmentedMem_le {γ : ℝ} {rows : ℕ → Language Bool} {n t c : ℕ}
    (hs : complexity interpretation (single ((witnessLanguage rows).slice (queryLen γ n))) ≤
      (queryLen γ n) ^ c) :
    complexity interpretation (single fun x : BitString n =>
      sortedMem (entryOf γ rows n t) (augment x)) ≤ witnessCost γ c n := by
  have hent := complexity_entryOf_le (γ := γ) (rows := rows) (n := n) (t := t) (c := c) hs
  have hsearch := complexity_sortedMem_le (entryOf γ rows n t)
  have hsub := complexity_substitute_le (augmentSubst n) (sortedMem (entryOf γ rows n t))
  have heq : single (fun x : BitString n => sortedMem (entryOf γ rows n t) (augment x)) =
      single (fun x => sortedMem (entryOf γ rows n t) (substitute (augmentSubst n) x)) := by
    funext x _
    simp [single, substitute_augmentSubst x]
  rw [heq]
  refine hsub.trans ?_
  refine Nat.add_le_add_right ?_ 2
  refine hsearch.trans ?_
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_right hent _) _)

/-- A strictly lexicographic list of every member of `s` is the sorted list. -/
private lemma eq_sort_of_pairwise {n : ℕ} {s : Finset (BitString n)} {xs : List (BitString n)}
    (hlen : xs.length = s.card)
    (hpw : List.Pairwise
      (fun a b => BitString.binaryValue (List.ofFn a) < BitString.binaryValue (List.ofFn b)) xs)
    (hmem : ∀ x ∈ xs, x ∈ s) : xs = s.sort lexLE := by
  let r : BitString n → BitString n → Prop := fun a b =>
    BitString.binaryValue (List.ofFn a) < BitString.binaryValue (List.ofFn b)
  have : Std.Irrefl r := ⟨fun _ => lt_irrefl _⟩
  have : Std.Antisymm r := ⟨fun _ _ hab hba => False.elim (lt_asymm hab hba)⟩
  have hnodup : xs.Nodup := hpw.nodup
  have hcard : xs.toFinset.card = s.card := by rw [List.toFinset_card_of_nodup hnodup, hlen]
  have hsub : xs.toFinset ⊆ s := fun x hx => hmem x (List.mem_toFinset.mp hx)
  have heq : xs.toFinset = s := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  apply List.Pairwise.eq_of_mem_iff (r := r) hpw (sort_pairwise_lt s)
  intro a
  rw [← List.mem_toFinset, heq, Finset.mem_sort]

/-- `BitTrue` at the true cardinality is the padded-table bit. -/
private lemma padding_of_bitTrue {γ : ℝ} {n : ℕ} {Q : Language Bool} {j : ℕ} {i : Fin (n + 1)}
    (hj : j < 2 ^ fieldWidth γ n) (hbit : BitTrue Q n (sliceFinset Q n).card j i.val) :
    paddingEntry (sliceFinset Q n) ((BitString.equivFin _).symm ⟨j, hj⟩) i = true := by
  rcases hbit with hge | ⟨xs, hjxs, hlen, hpw, hmem, haug⟩
  · rw [paddingEntry_of_ge (by simpa using hge)]
  · have hxs : xs = (sliceFinset Q n).sort lexLE :=
      eq_sort_of_pairwise hlen hpw fun x hx => by
        simpa [mem_sliceFinset, slice_eq_true_iff] using hmem x hx
    subst hxs
    have hlt : j < (sliceFinset Q n).card := by
      rwa [Finset.length_sort (s := sliceFinset Q n) (r := lexLE)] at hjxs
    have hbitlt : (BitString.equivFin _ ((BitString.equivFin _).symm ⟨j, hj⟩) : ℕ) <
        (sliceFinset Q n).card := by
      simpa using hlt
    rw [paddingEntry_of_lt hbitlt]
    have hidx :
        (⟨BitString.equivFin _ ((BitString.equivFin _).symm ⟨j, hj⟩),
            by rw [Finset.length_sort]; exact hbitlt⟩ :
          Fin ((sliceFinset Q n).sort lexLE).length) = ⟨j, hjxs⟩ :=
      Fin.ext (by simp)
    rw [hidx, ← augBit_augment]
    exact haug

/-- At the true cardinality, the wired row is the padded sorted row. -/
private lemma entryOf_eq_paddingEntry {γ : ℝ} {Q : Language Bool} {rows : ℕ → Language Bool} {n : ℕ}
    (hrows : ∀ x : BitString n, List.ofFn x ∈ rows (fieldWidth γ n) ↔ List.ofFn x ∈ Q)
    (hcard : (sliceFinset Q n).card < 2 ^ fieldWidth γ n) :
    entryOf γ rows n (sliceFinset Q n).card = paddingEntry (sliceFinset Q n) := by
  funext idx i
  have hbit : (entryOf γ rows n (sliceFinset Q n).card idx i = true) ↔
      paddingEntry (sliceFinset Q n) idx i = true := by
    have hidx : (BitString.equivFin _).symm
        ⟨BitString.equivFin _ idx, (BitString.equivFin _ idx).isLt⟩ = idx := by
      simp
    have hp : i.val < 2 ^ fieldWidth γ n :=
      lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) (fieldWidth_gt_index γ n)
    rw [entryOf, slice_eq_true_iff, wire, BitString.ofFn_ofList (encQuery_length γ n _ _ _),
      mem_witnessLanguage_iff ⟨hcard, (BitString.equivFin _ idx).isLt, hp⟩, BitTrue]
    simp only [hrows]
    constructor
    · intro h
      simpa [hidx] using padding_of_bitTrue (j := BitString.equivFin _ idx) (i := i)
        (BitString.equivFin _ idx).isLt h
    · intro h
      rw [← hidx] at h
      exact bitTrue_of_padding (j := BitString.equivFin _ idx) (BitString.equivFin _ idx).isLt h
  exact Bool.eq_iff_iff.mpr hbit

/-- Stripping the leading `false` of `augment`, membership in `Q` is the table bit. -/
private lemma sortedMem_augment_eq_slice {γ : ℝ} {Q : Language Bool} {rows : ℕ → Language Bool}
    {n : ℕ}
    (hrows : ∀ x : BitString n, List.ofFn x ∈ rows (fieldWidth γ n) ↔ List.ofFn x ∈ Q)
    (hcard : (sliceFinset Q n).card < 2 ^ fieldWidth γ n) (x : BitString n) :
    sortedMem (entryOf γ rows n (sliceFinset Q n).card) (augment x) = Q.slice n x := by
  have hent := entryOf_eq_paddingEntry (γ := γ) (Q := Q) (n := n) hrows hcard
  have hmono : lexMono (entryOf γ rows n (sliceFinset Q n).card) := by
    simpa [hent] using paddingEntry_mono (sliceFinset Q n)
  have hmem := sortedMem_iff hmono (augment x)
  rw [hent] at hmem
  have hpad := paddingEntry_mem_iff (b := fieldWidth γ n) (le_of_lt hcard) x
  have hiff : sortedMem (entryOf γ rows n (sliceFinset Q n).card) (augment x) = true ↔
      Q.slice n x = true := by
    rw [hent, hmem, hpad, mem_sliceFinset]
  exact Bool.eq_iff_iff.mpr hiff

/-- A circuit for the witness slice is a circuit for `Q`, at the cost `witnessCost`. -/
lemma complexity_slice_le_witnessCost {γ : ℝ} {Q : Language Bool} {rows : ℕ → Language Bool}
    {n c : ℕ}
    (hs : complexity interpretation (single ((witnessLanguage rows).slice (queryLen γ n))) ≤
      (queryLen γ n) ^ c)
    (hrows : ∀ x : BitString n, List.ofFn x ∈ rows (fieldWidth γ n) ↔ List.ofFn x ∈ Q)
    (hcard : (sliceFinset Q n).card < 2 ^ fieldWidth γ n) :
    complexity interpretation (single (Q.slice n)) ≤ witnessCost γ c n := by
  have heq : single (Q.slice n) = single fun x : BitString n =>
      sortedMem (entryOf γ rows n (sliceFinset Q n).card) (augment x) := by
    funext x _
    simp [single, sortedMem_augment_eq_slice hrows hcard x]
  rw [heq]
  exact complexity_augmentedMem_le (t := (sliceFinset Q n).card) hs

private lemma queryLen_le (γ : ℝ) {n : ℕ} (hn : 0 < n) :
    queryLen γ n ≤ 5 * n.size + 3 * ⌊(n : ℝ) ^ γ⌋₊ + 10 := by
  have ha : Nat.clog 2 (n + 1) ≤ n.size :=
    (Nat.clog_le_iff_le_pow (by decide)).mpr (by have := Nat.lt_size_self n; omega)
  have hb : Nat.clog 2 (sparseBound γ n + 1) ≤ ⌊(n : ℝ) ^ γ⌋₊ + 1 := by
    have hpow := floor_rpow_lt_two_pow γ n
    simp only [sparseBound, hn.ne', ↓reduceIte]
    exact (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
  have hh : (delimit n.bits).length = 2 * n.size + 1 := by
    simp [length_delimit, Nat.size_eq_bits_len]
  simp only [queryLen, hh, fieldWidth]
  omega

/-- The gate count `witnessCost` is at most `84 n q^(c+1) + 2` for address length `q`. -/
theorem witnessCost_le {γ : ℝ} {c n : ℕ} (hn : 0 < n) :
    witnessCost γ c n ≤ 84 * n * queryLen γ n ^ (c + 1) + 2 := by
  set q := queryLen γ n
  have hq : 4 ≤ q := by
    have hh : 1 ≤ (delimit n.bits).length := by simp [length_delimit]
    have hw : 1 ≤ fieldWidth γ n := by simp [fieldWidth]
    simp only [q, queryLen]
    omega
  have hfw : fieldWidth γ n + 2 ≤ 2 * q := by
    have : fieldWidth γ n ≤ q := by simp only [q, queryLen]; omega
    omega
  have hrow : rowCost ((n + 1) * (q ^ c + 2)) (n + 1) ≤ (n + 1) * (q ^ c + 20) := by
    unfold rowCost
    calc (n + 1) * (q ^ c + 2) + 10 * (n + 1) + 8
        ≤ (n + 1) * (q ^ c + 2) + 10 * (n + 1) + 8 * (n + 1) :=
          Nat.add_le_add_left (Nat.le_mul_of_pos_right 8 (by omega)) _
      _ = (n + 1) * (q ^ c + 20) := by ring
  have hpow : q ^ c + 20 ≤ 21 * q ^ c := by
    have h1 : 1 ≤ q ^ c := Nat.one_le_pow c q (by omega)
    omega
  have hmul : (n + 1) * (q ^ c + 20) ≤ 2 * n * (21 * q ^ c) :=
    Nat.mul_le_mul (by omega) hpow
  have hcoef : (2 * q) * (2 * n * (21 * q ^ c)) = 84 * n * q ^ (c + 1) := by
    have hsucc : q * q ^ c = q ^ (c + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
    calc (2 * q) * (2 * n * (21 * q ^ c))
        = 84 * n * (q * q ^ c) := by ring
      _ = 84 * n * q ^ (c + 1) := by rw [hsucc]
  simp only [witnessCost]
  calc (fieldWidth γ n + 2) * rowCost ((n + 1) * ((q) ^ c + 2)) (n + 1) + 2
      ≤ (2 * q) * ((n + 1) * (q ^ c + 20)) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul hfw hrow) _
    _ ≤ (2 * q) * (2 * n * (21 * q ^ c)) + 2 := Nat.add_le_add_right
        (Nat.mul_le_mul_left _ hmul) _
    _ = 84 * n * q ^ (c + 1) + 2 := by rw [hcoef]

/-- The address length is `O(n^{max(γ,0)+ε})`. -/
theorem eventually_queryLen_le {γ ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (queryLen γ n : ℝ) ≤ 4 * (n : ℝ) ^ (max γ 0 + ε) := by
  have hlog := Nat.eventually_mul_log_add_pow_le_rpow (b := 2) Nat.one_lt_two 0 3 1
    (K := (5 : ℝ)) (by norm_num) hε
  filter_upwards [hlog, eventually_gt_atTop 0] with n hlog hn
  have hq := queryLen_le γ hn
  have hsize := Nat.size_le_log_two_add_one n
  have hfloor : (⌊(n : ℝ) ^ γ⌋₊ : ℝ) ≤ (n : ℝ) ^ max γ 0 :=
    (Nat.floor_le (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_max_left γ 0))
  have hcast : (queryLen γ n : ℝ) ≤
      5 * ((n.size : ℝ)) + 3 * (⌊(n : ℝ) ^ γ⌋₊ : ℝ) + 10 := by exact_mod_cast hq
  have hs : (n.size : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hsize
  have hlog' : 5 * ((Nat.log 2 n : ℝ) + 1) + 10 ≤ (n : ℝ) ^ ε := by
    simp only [pow_one, Nat.add_zero] at hlog
    calc 5 * ((Nat.log 2 n : ℝ) + 1) + 10
        = 5 * ((Nat.log 2 n : ℝ) + 3) := by ring
      _ ≤ (n : ℝ) ^ ε := hlog
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hεle : (n : ℝ) ^ ε ≤ (n : ℝ) ^ (max γ 0 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (le_add_of_nonneg_left (le_max_right γ 0))
  have hβle : (n : ℝ) ^ max γ 0 ≤ (n : ℝ) ^ (max γ 0 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (le_add_of_nonneg_right hε.le)
  calc (queryLen γ n : ℝ)
      ≤ 5 * (n.size : ℝ) + 3 * (⌊(n : ℝ) ^ γ⌋₊ : ℝ) + 10 := hcast
    _ ≤ 5 * ((Nat.log 2 n : ℝ) + 1) + 3 * (n : ℝ) ^ max γ 0 + 10 := by
        gcongr
    _ = 5 * ((Nat.log 2 n : ℝ) + 1) + 10 + 3 * (n : ℝ) ^ max γ 0 := by ring
    _ ≤ (n : ℝ) ^ ε + 3 * (n : ℝ) ^ max γ 0 := by gcongr
    _ ≤ (n : ℝ) ^ (max γ 0 + ε) + 3 * (n : ℝ) ^ (max γ 0 + ε) := by gcongr
    _ = 4 * (n : ℝ) ^ (max γ 0 + ε) := by ring

/-- `witnessCost` is eventually at most `⌊n^{1+δ}⌋` when `γ (c + 1) < δ`. -/
theorem eventually_witnessCost_le {γ δ : ℝ} {c : ℕ} (hδ : 0 < δ)
    (hγ : γ * ((c : ℝ) + 1) < δ) :
    ∀ᶠ n : ℕ in atTop, witnessCost γ c n ≤ ⌊(n : ℝ) ^ (1 + δ)⌋₊ := by
  set β : ℝ := max γ 0
  have hβ : β * ((c : ℝ) + 1) < δ := by
    by_cases hpos : 0 < γ
    · rw [show β = γ from max_eq_left hpos.le]
      exact hγ
    · rw [show β = 0 from max_eq_right (le_of_not_gt hpos), zero_mul]
      exact hδ
  set ε : ℝ := (δ - β * ((c : ℝ) + 1)) / (2 * ((c : ℝ) + 1))
  have hc : (0 : ℝ) < (c : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos (sub_pos.mpr hβ) (mul_pos (by norm_num) hc)
  have hα : 1 + (β + ε) * ((c : ℝ) + 1) < 1 + δ := by
    have hhalf : (β + ε) * ((c : ℝ) + 1) =
        β * ((c : ℝ) + 1) + (δ - β * ((c : ℝ) + 1)) / 2 := by
      simp only [ε]
      field_simp
    linarith [hβ]
  set α : ℝ := 1 + (β + ε) * ((c : ℝ) + 1)
  have habs := eventually_mul_rpow_le_rpow (a := α) (b := 1 + δ) hα
    ((84 : ℝ) * (4 : ℝ) ^ (c + 1) + 2)
  have hqle := eventually_queryLen_le (γ := γ) hε
  filter_upwards [habs, hqle, eventually_gt_atTop 0] with n habs hqle hn
  have hwc := witnessCost_le (γ := γ) (c := c) hn
  have hpow : (queryLen γ n : ℝ) ^ (c + 1) ≤
      (4 * (n : ℝ) ^ (β + ε)) ^ (c + 1) :=
    pow_le_pow_left₀ (by positivity) hqle _
  have hsplit : (4 * (n : ℝ) ^ (β + ε)) ^ (c + 1) =
      (4 : ℝ) ^ (c + 1) * (n : ℝ) ^ ((β + ε) * ((c : ℝ) + 1)) := by
    rw [mul_pow]
    congr 1
    rw [← Real.rpow_natCast]
    rw [show ((c + 1 : ℕ) : ℝ) = (c : ℝ) + 1 by norm_cast]
    rw [← Real.rpow_mul (by exact_mod_cast hn.le)]
  have hreal : (witnessCost γ c n : ℝ) ≤
      84 * (n : ℝ) * (queryLen γ n : ℝ) ^ (c + 1) + 2 := by exact_mod_cast hwc
  have hbound : (witnessCost γ c n : ℝ) ≤
      ((84 : ℝ) * (4 : ℝ) ^ (c + 1) + 2) * (n : ℝ) ^ α := by
    calc (witnessCost γ c n : ℝ)
        ≤ 84 * (n : ℝ) * (queryLen γ n : ℝ) ^ (c + 1) + 2 := hreal
      _ ≤ 84 * (n : ℝ) * (4 * (n : ℝ) ^ (β + ε)) ^ (c + 1) + 2 := by gcongr
      _ = 84 * (4 : ℝ) ^ (c + 1) * ((n : ℝ) * (n : ℝ) ^ ((β + ε) * ((c : ℝ) + 1))) + 2 := by
          rw [hsplit]; ring
      _ = 84 * (4 : ℝ) ^ (c + 1) * (n : ℝ) ^ α + 2 := by
          have hadd : (n : ℝ) * (n : ℝ) ^ ((β + ε) * ((c : ℝ) + 1)) =
              (n : ℝ) ^ α := by
            conv_lhs => arg 1; rw [← Real.rpow_one (n : ℝ)]
            exact (Real.rpow_add (by exact_mod_cast hn) 1 ((β + ε) * ((c : ℝ) + 1))).symm
          rw [hadd]
      _ ≤ ((84 : ℝ) * (4 : ℝ) ^ (c + 1) + 2) * (n : ℝ) ^ α := by
          have h1 : (1 : ℝ) ≤ (n : ℝ) ^ α :=
            Real.one_le_rpow (by exact_mod_cast hn) (by nlinarith [hε, le_max_right γ 0, hc])
          nlinarith
  exact Nat.le_floor (hbound.trans habs)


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
  filter_upwards [(queryLen_tendsto γ).eventually hK, eventually_witnessCost_le hδ hγ]
    with n hs hc
  exact (complexity_slice_le_witnessCost hs (hrows n)
    (lt_of_le_of_lt (hsparse.card_le n) (fieldWidth_gt_sparse γ n))).trans hc

end Cslib.Magnification
