/-
Copyright (c) 2026 Dan Borkhus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Magnification.SparseWitness
public import CslibFrontier.Computability.Complexity.Classes.EXP
import CslibFrontier.Computability.Complexity.Classes.EasyWitness.NEVerifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Data.List.GetD
import CslibFrontier.Tactic.PolyTime

/-!
# Certificate tables for the sparse witness language

The self-delimiting binary header gives the row length. Three fields of equal width
encode the count, row index and bit index. The field width clocks the certificate
for each row. At canonical queries this clock covers the source machine's time bound
in [Atserias and Müller, Theorem 12, p. 6][AtseriasMuller2025].

For a query with width `k`, each row pairs `n` data bits with `L = c * 2 ^ k + c` replay bits.
Framing the data word and then framing the whole pair gives exactly `2 * (2 * n + 1 + L) + 1`
bits per row. A table of `t` rows has exponential length in the query length, and checking
the decoded table takes polynomial time in its encoded length. Sentinel queries accept any
witness of the prescribed length.

## Main definitions

* `Cslib.Magnification.certifiedRows`: the rows a verifier accepts with a replay of the length
  allocated by the address width. Its interface lemma `Cslib.Magnification.mem_certifiedRows_iff`
  gives that length, `c * 2 ^ k + c`, in closed form.

## Main results

* `Cslib.Magnification.witnessLanguage_mem_NE`: the witness language of certified rows is in
  `NE`.
* `Cslib.Magnification.exists_witnessLanguage_mem_NE`: an `NTIME[2^⌊n^γ⌋]` language has an `NE`
  witness language that agrees with it at the canonical widths.
* `Cslib.Magnification.sizeAtTop_of_NE_subset`: [Atserias and Müller,
  Theorem 12][AtseriasMuller2025] with eventual circuit size.

## References

* [A. Atserias, M. Müller, *Simple general magnification of circuit lower bounds*,
  Theorem 12][AtseriasMuller2025]
-/

public section

namespace Cslib.Magnification

open Cslib.Complexity Cslib.Complexity.EasyWitness Turing Turing.MultiTapeTM
open Cslib.Circuits.Boolean
open Cslib.Encoding (delimit undelimit dropDelimited dropDelimited_delimit_append
  undelimit_delimit_append)

private def width (w : List Bool) := (dropDelimited w).length / 3
private def rowSize (w : List Bool) := ofBits (undelimit w)
private def field (i : ℕ) (w : List Bool) :=
  ofBits (((dropDelimited w).drop (i * width w)).take (width w))

private lemma read_query {k n t j p : ℕ} (hr : InRange k t j p) :
    let w := encQuery k n t j p
    width w = k ∧ rowSize w = n ∧ field 0 w = t ∧ field 1 w = j ∧ field 2 w = p := by
  have hw : width (encQuery k n t j p) = k := by
    simp only [width, encQuery, dropDelimited_delimit_append, List.length_append,
      BitString.length_lowBits]
    omega
  refine ⟨hw, by simp [rowSize, encQuery, undelimit_delimit_append], ?_⟩
  simp only [field, hw]
  have ht := BitString.length_lowBits k t
  have hj := BitString.length_lowBits k j
  have hp := BitString.length_lowBits k p
  simp [encQuery, dropDelimited_delimit_append, two_mul, ← List.drop_drop,
    List.take_left' ht, List.take_left' hj, List.drop_left' ht, List.drop_left' hj,
    List.take_of_length_le hp.le, ofBits_lowBits hr.1, ofBits_lowBits hr.2.1, ofBits_lowBits hr.2.2]

private def certLen (c k : ℕ) := c * 2 ^ k + c

/-- Rows certified by a replay of exactly the length allocated by the address width. -/
def certifiedRows (V : List Bool × List Bool → Bool) (c k : ℕ) : Language Bool :=
  {x | ∃ z : List Bool, z.length = certLen c k ∧ V (x, z) = true}

/-- A row is certified at width `k` when some replay of length `c * 2 ^ k + c` is accepted. -/
theorem mem_certifiedRows_iff {V : List Bool × List Bool → Bool} {c k : ℕ} {x : List Bool} :
    x ∈ certifiedRows V c k ↔ ∃ z : List Bool, z.length = c * 2 ^ k + c ∧ V (x, z) = true :=
  Iff.rfl

private abbrev Row := List Bool × List Bool
private abbrev encRow := encProd encBits encBits
private abbrev tableDecoder := (Decoder.bits.pair Decoder.bits).list

private def tableLen (c : ℕ) (w : List Bool) :=
  field 0 w * (2 * (2 * rowSize w + 1 + certLen c (width w)) + 1)

private def ordered (rs : List Row) : Bool :=
  (List.range rs.length).all fun i => (List.range rs.length).all fun j =>
    decide (j ≤ i) || decide (BitString.binaryValue (rs.getD i ([], [])).1 <
      BitString.binaryValue (rs.getD j ([], [])).1)

private def checkRows (V : Row → Bool) (c : ℕ) (w : List Bool) (rs : List Row) : Bool :=
  (rs.length == field 0 w) && ordered rs &&
    (rs.all fun r => (r.1.length == rowSize w) && (r.2.length == certLen c (width w)) && V r) &&
    ((false :: (rs.getD (field 1 w) ([], [])).1).getD (field 2 w) false)

private def repack (w : List Bool) : List Bool :=
  let bits := fun i => (BitString.binaryWord (width w) (field i w)).reverse
  delimit (rowSize w).bits ++ (bits 0 ++ (bits 1 ++ bits 2))

private def verifyTable (V : Row → Bool) (c : ℕ) (q : List Bool × List Bool) : Bool :=
  (q.1 == repack q.1) && (decide (field 0 q.1 ≤ field 1 q.1) ||
    checkRows V c q.1 (tableDecoder.decode q.2))

private lemma field_lt (i : ℕ) (w : List Bool) : field i w < 2 ^ width w :=
  (ofBits_lt_two_pow _).trans_le (Nat.pow_le_pow_right (by decide)
    (List.length_take_le _ _))

private lemma repack_eq (w : List Bool) :
    repack w = encQuery (width w) (rowSize w) (field 0 w) (field 1 w) (field 2 w) := by
  simp only [repack, encQuery, BitString.binaryWord_reverse_eq_lowBits (field_lt _ _)]

private lemma ordered_iff (rs : List Row) :
    ordered rs = true ↔ rs.Pairwise (fun a b =>
      BitString.binaryValue a.1 < BitString.binaryValue b.1) := by
  simp only [ordered, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij
    simpa [List.getD_eq_getElem, hi, hj] using (h i hi j hj).resolve_left (by omega)
  · intro h i hi j hj
    by_cases hji : j ≤ i
    · exact Or.inl hji
    · simpa [List.getD_eq_getElem, hi, hj] using Or.inr (a := j ≤ i) (h i j hi hj (by omega))

private lemma augBit_eq {n : ℕ} (x : BitString n) (p : ℕ) :
    augBit x p = (false :: List.ofFn x).getD p false := by
  cases p with
  | zero => simp [augBit]
  | succ p =>
    by_cases hp : p < n <;> simp [augBit, List.getD_eq_getElem?_getD, hp]

private lemma checkRows_sound {V c w rs} (hv : checkRows V c w rs = true)
    (hj : field 1 w < field 0 w) :
    BitTrue (certifiedRows V c (width w)) (rowSize w) (field 0 w) (field 1 w) (field 2 w) := by
  simp only [checkRows, Bool.and_eq_true, beq_iff_eq, ordered_iff, List.all_eq_true] at hv
  obtain ⟨⟨⟨hlen, hord⟩, hall⟩, hbit⟩ := hv
  let liftRow := fun r : Row => BitString.ofList (rowSize w) r.1
  have hword (r : Row) (hr : r ∈ rs) : List.ofFn (liftRow r) = r.1 :=
    BitString.ofFn_ofList (hall r hr).1.1
  have hidx : field 1 w < rs.length := hlen ▸ hj
  refine Or.inr ⟨rs.map liftRow, by simpa using hidx, by simpa using hlen, ?_, ?_, ?_⟩
  · rw [List.pairwise_map]
    exact hord.imp_of_mem fun ha hb h => by
      rwa [hword _ ha, hword _ hb]
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    rw [hword r hr]
    exact ⟨r.2, (hall r hr).1.2, (hall r hr).2⟩
  · simpa only [augBit_eq, List.get_eq_getElem, List.getElem_map,
      hword _ (List.getElem_mem ..), List.getD_eq_getElem _ _ hidx] using hbit

private lemma checkRows_complete {V c w}
    (h : BitTrue (certifiedRows V c (width w)) (rowSize w) (field 0 w) (field 1 w) (field 2 w))
    (hj : field 1 w < field 0 w) :
    ∃ z : List Bool, z.length = tableLen c w ∧
      checkRows V c w (tableDecoder.decode z) = true := by
  classical
  obtain hge | ⟨xs, hi, hlen, hord, hmem, hb⟩ := h
  · omega
  let cert (x : BitString (rowSize w)) := if hx : x ∈ xs then (hmem x hx).choose else []
  let pack := fun x => (List.ofFn x, cert x)
  have hc (x) (hx : x ∈ xs) :
      (cert x).length = certLen c (width w) ∧ V (pack x) = true := by
    simpa [pack, cert, hx] using (hmem x hx).choose_spec
  refine ⟨encList encRow (xs.map pack), ?_, ?_⟩
  · rw [MultiTapeTM.length_encList_of_forall encRow _
      (k := 2 * rowSize w + 1 + certLen c (width w))]
    · simp [tableLen, hlen]
    · intro r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      simp [encRow, pack, (hc x hx).1]
  · rw [tableDecoder.decode_enc]
    simp only [checkRows, Bool.and_eq_true, beq_iff_eq, ordered_iff, List.all_eq_true]
    refine ⟨⟨⟨by simpa using hlen, ?_⟩, ?_⟩, ?_⟩
    · simpa [List.pairwise_map, pack] using hord
    · intro r hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
      exact ⟨⟨List.length_ofFn, (hc x hx).1⟩, (hc x hx).2⟩
    · rw [List.getD_eq_getElem (xs.map pack) ([], []) (by simpa using hi), List.getElem_map]
      exact (augBit_eq _ _ ▸ hb)

private lemma mem_iff_table (V c) (w : List Bool) :
    w ∈ witnessLanguage (certifiedRows V c) ↔
      ∃ z : List Bool, z.length = tableLen c w ∧ verifyTable V c (w, z) = true := by
  have hr : InRange (width w) (field 0 w) (field 1 w) (field 2 w) :=
    ⟨field_lt .., field_lt .., field_lt ..⟩
  constructor
  · rintro ⟨k, n, t, j, p, hfit, rfl, hb⟩
    let w := encQuery k n t j p
    obtain ⟨hk, hn, ht, hj, hp⟩ := read_query hfit
    have he : repack w = w := by rw [repack_eq, hk, hn, ht, hj, hp]
    by_cases hge : field 0 w ≤ field 1 w
    · refine ⟨List.replicate (tableLen c w) false, List.length_replicate, ?_⟩
      change verifyTable V c (w, _) = true
      simp [verifyTable, he, hge]
    · have hh : BitTrue (certifiedRows V c (width w)) (rowSize w) (field 0 w)
          (field 1 w) (field 2 w) := by rwa [hk, hn, ht, hj, hp]
      obtain ⟨z, hl, hz⟩ := checkRows_complete hh (by omega)
      refine ⟨z, hl, ?_⟩
      change verifyTable V c (w, z) = true
      simp [verifyTable, he, hz]
  · rintro ⟨z, _, hz⟩
    simp only [verifyTable, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hz
    refine ⟨_, _, _, _, _, hr, (repack_eq w).symm.trans hz.1.symm, ?_⟩
    by_cases hge : field 0 w ≤ field 1 w
    · exact Or.inl hge
    · exact checkRows_sound (hz.2.resolve_left hge) (by omega)

open ComputableInPolyTime

private lemma width_poly : ComputableInPolyTime width encBits encUnary := by
  polytime [width]

private lemma rowSize_poly : ComputableInPolyTime rowSize encBits encNat := by
  polytime [rowSize]

private lemma field_poly (i : ℕ) : ComputableInPolyTime (field i) encBits encNat := by
  have := width_poly
  polytime [field]

private lemma certLen_poly (c : ℕ) :
    ComputableInPolyTime (fun w => certLen c (width w)) encBits encNat := by
  have := width_poly
  polytime [certLen]

private lemma tableLen_poly (c : ℕ) : ComputableInPolyTime (tableLen c) encBits encNat :=
  binary_mul' (field_poly 0) (binary_add' (binary_mul' (const 2)
    (binary_add' (binary_add' (binary_mul' (const 2) rowSize_poly) (const 1)) (certLen_poly c)))
      (const 1))

private lemma repack_poly : ComputableInPolyTime repack encBits encBits := by
  have hb (i : ℕ) := bitsReverse.comp (binaryWord_polyTime width_poly (field_poly i))
  exact bitsAppend (ComputableInPolyTime.delimit.comp (encoding_comp rowSize_poly))
    (bitsAppend (hb 0) (bitsAppend (hb 1) (hb 2)))

private lemma ordered_poly : ComputableInPolyTime ordered (encList encRow) encBool := by
  polytime [ordered]

private lemma verify_poly {V : Row → Bool} (c : ℕ)
    (hV : ComputableInPolyTime V encRow encBool) :
    ComputableInPolyTime (verifyTable V c) encRow encBool := by
  have hw := fst encBits encBits
  have hrs := tableDecoder.computableInPolyTime.comp (snd encBits encBits)
  have hlen := (unary_to_binary.comp (length_list encRow)).comp hrs
  have hrow := (listGetD_binary (encA := encRow) (encL := encList encRow) ([], []) hrs
    ((field_poly 1).comp hw)).fst'
  have hbit := listGetD_binary (encA := encBool) (encL := encBits) false
    (bitsCons (const false) hrow) ((field_poly 2).comp hw)
  apply bool_and' (beq hw (repack_poly.comp hw))
  apply bool_or' (binary_le' ((field_poly 0).comp hw) ((field_poly 1).comp hw))
  apply bool_and' _ hbit
  apply bool_and' (bool_and' (beq hlen ((field_poly 0).comp hw)) (ordered_poly.comp hrs))
  apply allWithInput hrs
  have hr := snd encRow encRow
  have hquery := hw.comp (fst encRow encRow)
  exact bool_and' (bool_and'
    (beq ((unary_to_binary.comp length_bits).comp hr.fst') (rowSize_poly.comp hquery))
    (beq ((unary_to_binary.comp length_bits).comp hr.snd') ((certLen_poly c).comp hquery)))
    (hV.comp hr)

private lemma tableLen_bound (c : ℕ) (w : List Bool) :
    tableLen c w + 1 ≤ (4 * c + 8) * 2 ^ (2 * w.length) := by
  let M := 2 ^ w.length
  have hM : 1 ≤ M := Nat.one_le_two_pow
  have hk : width w ≤ w.length :=
    (Nat.div_le_self ..).trans (Cslib.Encoding.length_dropDelimited_le w)
  have hpow : 2 ^ width w ≤ M := Nat.pow_le_pow_right (by decide) hk
  have ht : field 0 w ≤ M := (field_lt 0 w).le.trans hpow
  have hn : rowSize w ≤ M := (ofBits_lt_two_pow _).le.trans
    (Nat.pow_le_pow_right (by decide) (Cslib.Encoding.length_undelimit_le w))
  have hc : certLen c (width w) ≤ 2 * c * M := by
    unfold certLen
    nlinarith [Nat.mul_le_mul_left c hpow, Nat.mul_le_mul_left c hM]
  have hrow : 2 * (2 * rowSize w + 1 + certLen c (width w)) + 1 ≤ (4 * c + 7) * M := by
    nlinarith
  have htab := Nat.mul_le_mul ht hrow
  rw [two_mul, pow_add]
  change tableLen c w + 1 ≤ (4 * c + 8) * (M * M)
  unfold tableLen
  nlinarith [Nat.one_le_pow 2 M hM]

/-- The bit language for a polynomial-time row verifier is in NE. Its certificates are lists of
framed pairs containing a word and its replay bits, checked in strict lexicographic order. -/
theorem witnessLanguage_mem_NE {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encProd encBits encBits) encBool) (c : ℕ) :
    witnessLanguage (certifiedRows V c) ∈ NE encBits := by
  obtain ⟨d, _, hverify⟩ := (verify_poly c hV).exists_degree
  let A := 4 * c + 8
  let verifier : NEVerifier := {
    witnessLen := tableLen c
    verify := verifyTable V c
    time := _
    space := _
    witnessLen_polyTime := tableLen_poly c
    verify_computableInO := hverify.inO
    witnessLen_lt := by
      refine ⟨A + 2, fun w => (tableLen_bound c w).trans ?_⟩
      calc A * 2 ^ (2 * w.length) ≤ 2 ^ A * 2 ^ (2 * w.length) :=
            Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
        _ ≤ 2 ^ ((A + 2) * (w.length + 1)) := by
          rw [← pow_add]
          apply Nat.pow_le_pow_right (by decide)
          nlinarith
    time_le := by
      refine ⟨(A + 4) ^ d, 2 * d, fun w z hz => ?_⟩
      have h := tableLen_bound c w
      have hn : w.length + 1 ≤ 2 ^ (2 * w.length) :=
        Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      change ((encRow (w, z)).length + 1) ^ d ≤ _
      have hb : (encRow (w, z)).length + 1 ≤ (A + 4) * 2 ^ (2 * w.length) := by
        simp only [encRow, length_encProd, encBits_apply, hz]
        dsimp only [A]
        nlinarith
      refine (Nat.pow_le_pow_left hb d).trans_eq ?_
      rw [mul_pow, ← pow_mul]
      congr 2
      ring }
  have heq : witnessLanguage (certifiedRows V c) = verifier.language :=
    Set.ext fun w => (mem_iff_table V c w).trans (verifier.mem_language_iff w).symm
  exact heq ▸ verifier.language_mem_NE

/-- An NTIME machine for the source language yields an NE witness language that agrees with
its row bits at every canonical width of [Atserias and Müller, Theorem 12][AtseriasMuller2025]. -/
theorem exists_witnessLanguage_mem_NE {γ : ℝ} {Q : Language Bool}
    (hQ : Q ∈ NTIME encBits (fun n => 2 ^ ⌊(n : ℝ) ^ γ⌋₊)) :
    ∃ rows : ℕ → Language Bool, witnessLanguage rows ∈ NE encBits ∧
      ∀ n (x : BitString n), List.ofFn x ∈ rows (fieldWidth γ n) ↔ List.ofFn x ∈ Q := by
  obtain ⟨V, c, hV, hspec⟩ := exists_verifier_of_mem_NTIME hQ
  refine ⟨certifiedRows V c, witnessLanguage_mem_NE
    (hV.computableInPolyTime (by growth_poly) (by growth_poly)) c,
    fun n x => (hspec (List.ofFn x) _ ?_).symm⟩
  simp only [encBits_apply, List.length_ofFn, certLen]
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left
  by_cases hn : n = 0
  · subst n
    have h1 : ⌊((0 : ℕ) : ℝ) ^ γ⌋₊ ≤ 1 := Nat.floor_le_one_of_le_one (by
      simpa using Real.zero_rpow_le_one γ)
    have h2 : 1 ≤ fieldWidth γ 0 := le_max_left _ _
    exact Nat.pow_le_pow_right (by decide) (h1.trans h2)
  · have hreal : (2 : ℝ) ^ ⌊(n : ℝ) ^ γ⌋₊ ≤ (2 : ℝ) ^ ((n : ℝ) ^ γ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    have hb : 2 ^ ⌊(n : ℝ) ^ γ⌋₊ ≤ sparseBound γ n := by
      rw [sparseBound, ite_eq_right_iff.mpr (fun h => (hn h).elim)]
      exact Nat.le_floor (by exact_mod_cast hreal)
    exact hb.trans (fieldWidth_gt_sparse γ n).le

/-- The sparse source language has the circuit bound of Theorem 12 if every NE language has
eventual circuits of size `m ^ c`. -/
theorem sizeAtTop_of_NE_subset {γ δ : ℝ} {c : ℕ} {Q : Language Bool}
    (hδ : 0 < δ) (hgap : γ * ((c : ℝ) + 1) < δ)
    (hsparse : Cslib.ForMathlib.Language.IsQSparse (sparseBound γ) Q)
    (hQ : Q ∈ NTIME encBits (fun n => 2 ^ ⌊(n : ℝ) ^ γ⌋₊))
    (hall : NE encBits ⊆ SizeAtTop (fun m => m ^ c)) :
    Q ∈ SizeAtTop (fun n => ⌊(n : ℝ) ^ (1 + δ)⌋₊) := by
  obtain ⟨rows, hne, hrows⟩ := exists_witnessLanguage_mem_NE hQ
  exact sizeAtTop_of_witness_sizeAtTop hδ hgap hsparse hrows (hall hne)

end Cslib.Magnification
