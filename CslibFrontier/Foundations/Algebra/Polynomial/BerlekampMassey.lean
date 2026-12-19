/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `Mathlib/Algebra/LinearRecurrence.lean`)

public import CslibFrontier.Foundations.Algebra.Polynomial.LinearRecurringPrefix
public import CslibFrontier.Foundations.Data.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The linear-complexity profile and the Berlekamp–Massey algorithm

The *linear-complexity profile* of a sequence `u : ℕ → K` over a field is the sequence
`n ↦ L n`, where `L n = Cslib.LinearRecurringSeq.prefixLinearComplexity n u` is the linear
complexity of the first `n` terms. It is monotone with `L n ≤ n`, and it obeys the
*length-change rule* (compare [Massey1969], locator not verified): if a generator of least
degree of the first `n` terms
also generates the first `n + 1`, then `L (n + 1) = L n`, and otherwise
`L (n + 1) = max (L n) (n + 1 - L n)`. When the minimal polynomial of `u` is nonzero the profile
is eventually the linear complexity of `u`.

The lower bound `n + 1 - L n ≤ L (n + 1)` (compare [Massey1969], locator not verified)
is proved here from the extension of generators to whole
sequences (`Cslib.LinearRecurringSeq.GeneratesPrefix.exists_extension`): two generators of
degrees `L₁ + L₂ ≤ n` of the first `n` and `n + 1` terms extend to sequences that agree on `n`
terms, hence are equal, so the first generator also generates the first `n + 1` terms. The upper
bound comes from the Berlekamp–Massey algorithm, which builds a generator of that degree.
The proofs are written for this file as named steps (not registered in `CslibFrontierResults/`,
pending an independent primary-source check). Massey credits the algorithm to Berlekamp; the name
*length-change rule* is this file's.

## The algorithm

`Cslib.LinearRecurringSeq.berlekampMassey` takes a finite sequence, a list `s`, over a field with
decidable equality and returns a coefficient list (constant term first) and a length `L`: the list
is the coefficient list of a monic polynomial of degree `L` (`Polynomial.ofCoeffList`)
that generates `s`, and `L` is the linear complexity of `s`
(`Cslib.LinearRecurringSeq.berlekampMassey_correct`). Polynomials are characteristic polynomials,
as in `Cslib.LinearRecurringSeq.GeneratesPrefix`: `X ^ L + ∑ cᵢ X ^ i` generates `s` when
`s (j + L) = -∑ cᵢ s (j + i)` for `j + L < length s`. Massey's connection polynomial
`1 + c₁ D + ⋯ + c_L D ^ L` (compare [Massey1969], locator not verified) is its reverse with respect
to the degree `L`; Massey allows `c_L = 0`, so a register is the pair of the connection polynomial
and `L`. The algorithm is a fold over the indices of `s` with list arithmetic, so the kernel
evaluates it. This file proves correctness only; no machine running-time or operation-count bound
is formalized here.

Run on the first `2k` terms of a sequence of linear complexity at most `k`, the algorithm returns
the minimal polynomial and the linear complexity of the whole sequence
(`Cslib.LinearRecurringSeq.berlekampMassey_eq_minpoly`); for an `N`-periodic sequence `2N` terms
suffice (`Cslib.LinearRecurringSeq.berlekampMassey_eq_minpoly_of_periodic`). Compare
[Massey1969] (locator not verified): the shortest register for
the first `n` terms is unique if and only if `2L ≤ n`. The step to the minimal polynomial of the
whole sequence, and the periodic case, are this file's.

This gives a second way to certify a linear complexity in the kernel, next to the Hankel
certificates of `CslibFrontier.Foundations.FieldTheory.Finite.LinearComplexity`, whose checks run
on data produced by an untrusted tool. The algorithm needs no external data and no certificate;
the certificate checks are faster in the kernel and scale better to long sequences, and they also
cover the case where a certificate is already at hand.

## Main definitions

* `Cslib.LinearRecurringSeq.seqOfList`: the sequence of the terms of a list, then zeros.
* `Cslib.LinearRecurringSeq.berlekampMassey`: the Berlekamp–Massey algorithm.
* `Cslib.LinearRecurringSeq.linearComplexityProfile`: the profile of a list, computed by the
  algorithm.
* `Cslib.LinearRecurringSeq.revPoly`, `Cslib.LinearRecurringSeq.BMState.connPoly`,
  `Cslib.LinearRecurringSeq.BMState.prevPoly`, `Cslib.LinearRecurringSeq.connDisc`: truncated
  degree-`L` polynomial reversal and Massey's connection-polynomial view of `BMState`.

## Main results

* `Cslib.LinearRecurringSeq.prefixLinearComplexity_mono`: the profile is monotone.
* `Cslib.LinearRecurringSeq.GeneratesPrefix.le_natDegree_add`: the lower bound of the length-change
  rule.
* `Cslib.LinearRecurringSeq.prefixLinearComplexity_succ_of_generatesPrefix`,
  `Cslib.LinearRecurringSeq.prefixLinearComplexity_succ_of_not_generatesPrefix`: the
  length-change rule.
* `Cslib.LinearRecurringSeq.eventually_prefixLinearComplexity_eq`: the profile is eventually the
  linear complexity.
* `Cslib.LinearRecurringSeq.berlekampMassey_correct`: the algorithm returns a generator of least
  degree.
* `Cslib.LinearRecurringSeq.prefixLinearComplexity_eq_berlekampMassey`,
  `Cslib.LinearRecurringSeq.linearComplexityProfile_eq`: the algorithm computes the profile.
* `Cslib.LinearRecurringSeq.berlekampMassey_eq_minpoly`,
  `Cslib.LinearRecurringSeq.berlekampMassey_eq_minpoly_of_periodic`: it computes the minimal
  polynomial from enough terms.
* `Cslib.LinearRecurringSeq.connPoly_bmRun_succ`,
  `Cslib.LinearRecurringSeq.bmRun_map_range_eq_revPoly_minpoly`: connection-polynomial recurrence
  and minimal-polynomial recovery along `bmRun`.

## References

* [J. L. Massey, *Shift-register synthesis and BCH decoding*][Massey1969], IEEE Trans. Inform.
  Theory 15(1) (1969), 122–127.
* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997], 2nd ed., Ch. 8, §6
  (locator not verified).
-/

@[expose] public section

namespace Cslib.LinearRecurringSeq

open Polynomial

variable {K : Type*} [Field K]

/-! ### The linear-complexity profile -/

/-- A generator of the first `n` terms generates every shorter prefix. -/
theorem GeneratesPrefix.mono {m n : ℕ} {u : ℕ → K} {p : K[X]} (h : GeneratesPrefix n u p)
    (hmn : m ≤ n) : GeneratesPrefix m u p :=
  ⟨h.1, fun j hj => h.2 j (by omega)⟩

/-- **The linear-complexity profile is monotone.** -/
theorem prefixLinearComplexity_mono (u : ℕ → K) :
    Monotone fun n => prefixLinearComplexity n u := fun m n hmn => by
  obtain ⟨p, hp, hpd⟩ := exists_generatesPrefix n u
  change prefixLinearComplexity m u ≤ prefixLinearComplexity n u
  rw [← hpd]
  exact prefixLinearComplexity_le (hp.mono hmn)

/-- **Two short generators of consecutive prefixes agree on the next term**: if `p` generates
the first `n` terms, `q` generates the first `n + 1`, and `deg p + deg q ≤ n`, then `p` also
generates the first `n + 1` terms. Both extend to whole sequences that agree on `n` terms, and
such sequences are equal. -/
theorem GeneratesPrefix.succ_of_natDegree_add_le {n : ℕ} {u : ℕ → K} {p q : K[X]}
    (hp : GeneratesPrefix n u p) (hq : GeneratesPrefix (n + 1) u q)
    (h : p.natDegree + q.natDegree ≤ n) : GeneratesPrefix (n + 1) u p := by
  obtain ⟨v, hv, hvu⟩ := hq.exists_extension
  obtain ⟨w, hw, hwu⟩ := hp.exists_extension
  have hvq : linearComplexity v ≤ q.natDegree :=
    natDegree_le_of_dvd (minpoly_dvd_iff.2 hv) hq.1.ne_zero
  have hwp : linearComplexity w ≤ p.natDegree :=
    natDegree_le_of_dvd (minpoly_dvd_iff.2 hw) hp.1.ne_zero
  have e : w = v := eq_of_forall_lt_linearComplexity_add (minpoly_ne_zero hp.1.ne_zero hw)
    (minpoly_ne_zero hq.1.ne_zero hv) fun j hj => by rw [hwu j (by omega), hvu j (by omega)]
  exact (generatesPrefix_of_aeval_shift hp.1 (e ▸ hw)).congr hvu

/-- **The lower bound of the length-change rule** (step; compare [Massey1969], locator not
verified): if `p` generates the first `n` terms but not the first `n + 1`, every generator `q` of
the first `n + 1` terms has `deg p + deg q ≥ n + 1`. -/
theorem GeneratesPrefix.le_natDegree_add {n : ℕ} {u : ℕ → K} {p q : K[X]}
    (hp : GeneratesPrefix n u p) (hp' : ¬GeneratesPrefix (n + 1) u p)
    (hq : GeneratesPrefix (n + 1) u q) : n + 1 ≤ p.natDegree + q.natDegree := by
  by_contra h
  exact hp' (hp.succ_of_natDegree_add_le hq (by omega))

/-- If a generator of least degree of the first `n` terms fails on the first `n + 1`, the linear
complexity of the first `n + 1` terms is at least `n + 1 - L n`. -/
theorem le_prefixLinearComplexity_succ {n : ℕ} {u : ℕ → K} {p : K[X]}
    (hp : GeneratesPrefix n u p) (hp' : ¬GeneratesPrefix (n + 1) u p) :
    n + 1 - p.natDegree ≤ prefixLinearComplexity (n + 1) u := by
  obtain ⟨q, hq, hqd⟩ := exists_generatesPrefix (n + 1) u
  have := hp.le_natDegree_add hp' hq
  omega

/-- **The length-change rule, first case** (step; compare [Massey1969], locator not verified): if a
generator of least degree of the first `n` terms also generates the first `n + 1`, the linear
complexity does not change. -/
theorem prefixLinearComplexity_succ_of_generatesPrefix {n : ℕ} {u : ℕ → K} {p : K[X]}
    (hpd : p.natDegree = prefixLinearComplexity n u) (hp' : GeneratesPrefix (n + 1) u p) :
    prefixLinearComplexity (n + 1) u = prefixLinearComplexity n u :=
  le_antisymm (hpd ▸ prefixLinearComplexity_le hp')
    (prefixLinearComplexity_mono u (Nat.le_succ n))

/-- **The profile is eventually the linear complexity** of a sequence with a nonzero minimal
polynomial, from index `2 * linearComplexity u` on. -/
theorem eventually_prefixLinearComplexity_eq {u : ℕ → K} (hu : minpoly u ≠ 0) :
    ∀ᶠ n in Filter.atTop, prefixLinearComplexity n u = linearComplexity u :=
  Filter.eventually_atTop.2 ⟨2 * linearComplexity u, fun _ hn =>
    prefixLinearComplexity_eq hu (Nat.le_succ_of_le hn)⟩

/-! ### Coefficient lists

The polynomial of a coefficient list is Mathlib's `Polynomial.ofCoeffList`. The entrywise
difference of two lists, the shorter padded with zeros, is `List.zipWithAll` of subtraction
(`Polynomial.ofCoeffList_zipWithAll_sub`). -/

/-- The sum `∑ lᵢ sᵢ` over the common length of two lists. -/
def dotCoeffs (l s : List K) : K := (List.zipWith (· * ·) l s).sum

/-- The sequence of the terms of a list, followed by zeros. -/
def seqOfList (s : List K) : ℕ → K := fun j => s.getD j 0

theorem seqOfList_map_range {n j : ℕ} (u : ℕ → K) (hj : j < n) :
    seqOfList ((List.range n).map u) j = u j := by
  simp [seqOfList, List.getD_eq_getElem?_getD, hj]

/-- Term `j` of `aeval shift p` applied to a polynomial with coefficient list `a :: l`. -/
theorem aeval_shift_ofCoeffList_cons (a : K) (l : List K) (u : ℕ → K) (j : ℕ) :
    aeval shift (ofCoeffList (a :: l)) u j = a * u j + aeval shift (ofCoeffList l) u (j + 1) := by
  have h1 := shift_pow_apply 1 (aeval shift (ofCoeffList l) u) j
  rw [pow_one] at h1
  rw [ofCoeffList_cons, map_add, map_mul, aeval_C, aeval_X, LinearMap.add_apply, Pi.add_apply,
    mul_apply_eq_comp, Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, h1]

/-- **The discrepancy is an inner product**: term `j` of `aeval shift (ofCoeffList l)` applied to
the sequence of `s` is the inner product of `l` with the terms of `s` from index `j` on. -/
theorem dotCoeffs_drop (l s : List K) (j : ℕ) :
    dotCoeffs l (s.drop j) = aeval shift (ofCoeffList l) (seqOfList s) j := by
  induction l generalizing j with
  | nil => simp [dotCoeffs]
  | cons a l ih =>
    rw [aeval_shift_ofCoeffList_cons, ← ih]
    by_cases hj : j < s.length
    · rw [List.drop_eq_getElem_cons hj, dotCoeffs, dotCoeffs, List.zipWith_cons_cons,
        List.sum_cons, seqOfList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj,
        Option.getD_some]
    · rw [List.drop_eq_nil_of_le (by omega), List.drop_eq_nil_of_le (by omega), seqOfList,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      simp [dotCoeffs]

/-! ### The Berlekamp–Massey algorithm -/

/-- The state of the Berlekamp–Massey algorithm after `n` steps: the current generator `conn`
(a coefficient list) and its degree `len`; the generator `prev` of degree at most `prevLen` that
was current before the last change of length, its discrepancy `prevDisc`, and the number `gap` of
steps since that change. -/
structure BMState (K : Type*) where
  /-- The coefficient list of the current generator. -/
  conn : List K
  /-- Its degree, the linear complexity of the terms seen so far. -/
  len : ℕ
  /-- The coefficient list of the generator before the last change of length. -/
  prev : List K
  /-- The length before the last change. -/
  prevLen : ℕ
  /-- The discrepancy of `prev` at the step of the last change. -/
  prevDisc : K
  /-- The number of steps since the last change. -/
  gap : ℕ

/-- The initial state: the generator `1` of the empty sequence. The previous generator `1` with
discrepancy `1` one step before the start is a placeholder: it is only used at the first nonzero
term, where any monic polynomial of the new degree is a generator. -/
def bmInit : BMState K := ⟨[1], 0, [1], 0, 1, 1⟩

/-- Term `j` of `aeval shift (X ^ a * p)` is term `j + a` of `aeval shift p`. -/
private theorem aeval_shift_X_pow_mul (a : ℕ) (p : K[X]) (u : ℕ → K) (j : ℕ) :
    aeval shift (X ^ a * p) u j = aeval shift p u (j + a) := by
  rw [map_mul, mul_apply_eq_comp, map_pow, aeval_X, shift_pow_apply]

section Algorithm

variable [DecidableEq K]

/-- **One step of the Berlekamp–Massey algorithm**, at index `n` of `s`. With the current
generator `p` of degree `L`, the discrepancy `d` is term `n - L` of `aeval shift p` (the window
ending at index `n`). If `d = 0`, `p` also generates the next term. Otherwise the new generator,
of degree `D = max L (n + 1 - L)`, is `X ^ (D - L) * p - (d / d') * X ^ e * p'`, where `p'` and
`d'` are the previous generator and its discrepancy, and the shift `e` lines up the two
discrepancies; when `D > L` the current generator becomes the previous one. This is the
reversed-polynomial update corresponding to [Massey1969] (locator not verified), with the
length-update branch selected by `2 * L ≤ n`. -/
def bmStep (s : List K) (st : BMState K) (n : ℕ) : BMState K :=
  let d := dotCoeffs st.conn (s.drop (n - st.len))
  if d = 0 then { st with gap := st.gap + 1 } else
    let D := max st.len (n + 1 - st.len)
    let q := List.zipWithAll (fun a b => a.getD 0 - b.getD 0)
      (List.replicate (D - st.len) 0 ++ st.conn)
      (List.replicate (D - st.gap - st.prevLen) 0 ++ st.prev.map (d / st.prevDisc * ·))
    if 2 * st.len ≤ n then ⟨q, D, st.conn, st.len, d, 1⟩
    else { st with conn := q, gap := st.gap + 1 }

/-- The state after the first `n` steps on `s`. -/
def bmRun (s : List K) (n : ℕ) : BMState K := (List.range n).foldl (bmStep s) bmInit

/-- **The Berlekamp–Massey algorithm** (compare [Massey1969], locator not verified): the
coefficient list of a generator of least degree of the list `s`, constant term first, and its
degree. -/
def berlekampMassey (s : List K) : List K × ℕ :=
  let st := bmRun s s.length
  (st.conn, st.len)

/-- **The linear-complexity profile of a list**, by the algorithm: entry `n` is the linear
complexity of the first `n` terms, for `n ≤ length s`. -/
def linearComplexityProfile (s : List K) : List ℕ :=
  (List.range (s.length + 1)).map fun n => (bmRun s n).len

/-- The initial state after `0` steps is `bmInit`. -/
@[simp, scoped grind =]
theorem bmRun_zero (s : List K) : bmRun s 0 = bmInit := rfl

theorem bmRun_succ (s : List K) (n : ℕ) : bmRun s (n + 1) = bmStep s (bmRun s n) n := by
  rw [bmRun, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

/-- A step keeps the length or changes it to `max L (n + 1 - L)`. -/
theorem bmStep_len (s : List K) (st : BMState K) (n : ℕ) :
    (bmStep s st n).len = st.len ∨ (bmStep s st n).len = max st.len (n + 1 - st.len) := by
  unfold bmStep
  dsimp only
  split_ifs with h0 h2
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The invariant of the algorithm after `n` steps on the sequence `u`. -/
private structure BMInv (u : ℕ → K) (n : ℕ) (st : BMState K) : Prop where
  monic : (ofCoeffList st.conn).Monic
  natDegree : (ofCoeffList st.conn).natDegree = st.len
  generates : GeneratesPrefix n u (ofCoeffList st.conn)
  len_eq : st.len = prefixLinearComplexity n u
  gap_pos : 1 ≤ st.gap
  gap_add : st.gap + st.prevLen + st.len = n + 1
  prev_natDegree : (ofCoeffList st.prev).natDegree ≤ st.prevLen
  prevDisc_ne : st.prevDisc ≠ 0
  prev_two_mul_le : 2 * st.prevLen ≤ n - st.gap
  prev : st.len ≠ 0 →
    (∀ i, i + st.prevLen + st.gap < n → aeval shift (ofCoeffList st.prev) u i = 0) ∧
    aeval shift (ofCoeffList st.prev) u (n - st.gap - st.prevLen) = st.prevDisc

omit [DecidableEq K] in
private theorem bmInv_init (u : ℕ → K) : BMInv u 0 bmInit := by
  have h1 : ofCoeffList [(1 : K)] = 1 := by simp [ofCoeffList_cons]
  refine ⟨?_, ?_, ⟨?_, fun j hj => by omega⟩, ?_, le_rfl, rfl, ?_, one_ne_zero, Nat.zero_le _,
    fun h => absurd rfl h⟩
  · simp [bmInit, h1]
  · simp [bmInit, h1]
  · simp [bmInit, h1]
  · exact (Nat.le_zero.1 (prefixLinearComplexity_le_length 0 u)).symm
  · simp [bmInit, h1]

omit [DecidableEq K] in
/-- The polynomial built in the nonzero-discrepancy branch of `bmStep` is monic of degree
`D = max st.len (n + 1 - st.len)`, generates the first `n + 1` terms, and achieves the new linear
complexity. -/
private theorem bmUpdate_spec {s : List K} {n : ℕ} {st : BMState K}
    (h : BMInv (seqOfList s) n st)
    (h0 : aeval shift (ofCoeffList st.conn) (seqOfList s) (n - st.len) ≠ 0) :
    let D := max st.len (n + 1 - st.len)
    let d := aeval shift (ofCoeffList st.conn) (seqOfList s) (n - st.len)
    let q := List.zipWithAll (fun a b => a.getD 0 - b.getD 0)
      (List.replicate (D - st.len) 0 ++ st.conn)
      (List.replicate (D - st.gap - st.prevLen) 0 ++ st.prev.map (d / st.prevDisc * ·))
    (ofCoeffList q).Monic ∧ (ofCoeffList q).natDegree = D ∧
      GeneratesPrefix (n + 1) (seqOfList s) (ofCoeffList q) ∧
      D = prefixLinearComplexity (n + 1) (seqOfList s) := by
  set u := seqOfList s
  obtain ⟨hmon, hdeg, hgen, hlen, hgap, hgapadd, hprevdeg, hdisc, -, hprev⟩ := h
  have hLn : st.len ≤ n := hlen ▸ prefixLinearComplexity_le_length n u
  set d := aeval shift (ofCoeffList st.conn) u (n - st.len) with hd_def
  set D := max st.len (n + 1 - st.len)
  have hD1 : st.len ≤ D := le_max_left _ _
  have hD2 : n + 1 - st.len ≤ D := le_max_right _ _
  set e := D - st.gap - st.prevLen
  set c := d / st.prevDisc
  dsimp only
  have hq : ofCoeffList (List.zipWithAll (fun a b => a.getD 0 - b.getD 0)
      (List.replicate (D - st.len) 0 ++ st.conn)
      (List.replicate e 0 ++ st.prev.map (c * ·))) =
      X ^ (D - st.len) * ofCoeffList st.conn - X ^ e * (C c * ofCoeffList st.prev) := by
    rw [ofCoeffList_zipWithAll_sub, ofCoeffList_replicate_append, ofCoeffList_replicate_append,
      ofCoeffList_map_mul]
  rw [hq]
  have hm1 : (X ^ (D - st.len) * ofCoeffList st.conn).Monic := (monic_X_pow _).mul hmon
  have hd1 : (X ^ (D - st.len) * ofCoeffList st.conn).natDegree = D := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hmon.ne_zero, natDegree_X_pow, hdeg]; omega
  have hd2 : (X ^ e * (C c * ofCoeffList st.prev)).natDegree < D := by
    refine (natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le e)
      (natDegree_C_mul_le c _))).trans_lt ?_
    omega
  have hqm : (X ^ (D - st.len) * ofCoeffList st.conn -
      X ^ e * (C c * ofCoeffList st.prev)).Monic :=
    hm1.sub_of_left (degree_lt_degree (hd2.trans_eq hd1.symm))
  have hqd : (X ^ (D - st.len) * ofCoeffList st.conn -
      X ^ e * (C c * ofCoeffList st.prev)).natDegree = D :=
    (natDegree_sub_eq_left_of_natDegree_lt (hd2.trans_eq hd1.symm)).trans hd1
  have hqgen : GeneratesPrefix (n + 1) u (X ^ (D - st.len) * ofCoeffList st.conn -
      X ^ e * (C c * ofCoeffList st.prev)) := by
    refine ⟨hqm, fun j hj => ?_⟩
    rw [hqd] at hj
    rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, aeval_shift_X_pow_mul,
      aeval_shift_X_pow_mul, map_mul, aeval_C, mul_apply_eq_comp,
      Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul]
    have hL : st.len ≠ 0 := by
      rintro hL
      rw [hL] at hD2
      omega
    obtain ⟨hz, hdv⟩ := hprev hL
    rcases Nat.lt_or_ge (j + D) n with hjD | hjD
    · rw [hgen.2 _ (by rw [hdeg]; omega), hz _ (by omega), mul_zero, sub_zero]
    · rw [show j + (D - st.len) = n - st.len by omega,
        show j + e = n - st.gap - st.prevLen by omega, hdv, div_mul_cancel₀ _ hdisc,
        ← hd_def, sub_self]
  have hnot : ¬GeneratesPrefix (n + 1) u (ofCoeffList st.conn) := fun hg =>
    h0 (hg.2 (n - st.len) (by rw [hdeg]; omega))
  have hge := le_prefixLinearComplexity_succ hgen hnot
  have hle := prefixLinearComplexity_le hqgen
  rw [hqd] at hle
  rw [hdeg] at hge
  have hmono : prefixLinearComplexity n u ≤ prefixLinearComplexity (n + 1) u :=
    prefixLinearComplexity_mono u (Nat.le_succ n)
  exact ⟨hqm, hqd, hqgen, by omega⟩

private theorem bmInv_step {s : List K} {n : ℕ} {st : BMState K}
    (h : BMInv (seqOfList s) n st) : BMInv (seqOfList s) (n + 1) (bmStep s st n) := by
  set u := seqOfList s
  have hLn : st.len ≤ n := h.len_eq ▸ prefixLinearComplexity_le_length n u
  unfold bmStep
  dsimp only
  rw [dotCoeffs_drop]
  have hprev' : st.len ≠ 0 →
      (∀ i, i + st.prevLen + (st.gap + 1) < n + 1 →
        aeval shift (ofCoeffList st.prev) u i = 0) ∧
      aeval shift (ofCoeffList st.prev) u (n + 1 - (st.gap + 1) - st.prevLen) = st.prevDisc :=
    fun hL => by
      obtain ⟨h2, h3⟩ := h.prev hL
      exact ⟨fun i hi => h2 i (by omega), by
        rwa [show n + 1 - (st.gap + 1) = n - st.gap by omega]⟩
  split_ifs with h0 h2
  · have hgen' : GeneratesPrefix (n + 1) u (ofCoeffList st.conn) := ⟨h.monic, fun j hj => by
      rw [h.natDegree] at hj
      rcases Nat.lt_or_ge (j + st.len) n with hjL | hjL
      · exact h.generates.2 j (by rw [h.natDegree]; exact hjL)
      · rw [show j = n - st.len by omega]; exact h0⟩
    have hgapadd' : st.gap + 1 + st.prevLen + st.len = n + 1 + 1 := by
      have := h.gap_add; omega
    exact ⟨h.monic, h.natDegree, hgen',
      h.len_eq.trans (prefixLinearComplexity_succ_of_generatesPrefix
        (h.natDegree.trans h.len_eq) hgen').symm,
      Nat.le_succ_of_le h.gap_pos, hgapadd', h.prev_natDegree, h.prevDisc_ne,
      Nat.succ_sub_succ n st.gap ▸ h.prev_two_mul_le, hprev'⟩
  · obtain ⟨hqm, hqd, hqgen, hlenD⟩ := bmUpdate_spec h h0
    have hgapadd := h.gap_add
    refine ⟨hqm, hqd, hqgen, hlenD, le_rfl, ?_, h.natDegree.le, h0,
      Nat.add_sub_cancel n 1 ▸ h2, fun _ => ⟨fun i hi => ?_, ?_⟩⟩
    · change 1 + st.len + max st.len (n + 1 - st.len) = n + 1 + 1
      omega
    · change i + st.len + 1 < n + 1 at hi
      exact h.generates.2 i (by rw [h.natDegree]; omega)
    · change aeval shift (ofCoeffList st.conn) u (n + 1 - 1 - st.len) = _
      rw [show n + 1 - 1 - st.len = n - st.len by omega]
  · obtain ⟨hqm, hqd, hqgen, hlenD⟩ := bmUpdate_spec h h0
    have hgapadd := h.gap_add
    have hDL : max st.len (n + 1 - st.len) = st.len := max_eq_left (by omega)
    exact ⟨hqm, hqd.trans hDL, hqgen, hDL.symm.trans hlenD, Nat.le_succ_of_le h.gap_pos,
      by change st.gap + 1 + st.prevLen + st.len = n + 1 + 1; omega, h.prev_natDegree,
      h.prevDisc_ne, Nat.succ_sub_succ n st.gap ▸ h.prev_two_mul_le, hprev'⟩

private theorem bmInv_run (s : List K) (n : ℕ) : BMInv (seqOfList s) n (bmRun s n) := by
  induction n with
  | zero => exact bmInv_init _
  | succ n ih => rw [bmRun_succ]; exact bmInv_step ih

/-- The state after `n` steps holds a monic generator of the first `n` terms of degree their
linear complexity. -/
theorem bmRun_correct (s : List K) (n : ℕ) :
    GeneratesPrefix n (seqOfList s) (ofCoeffList (bmRun s n).conn) ∧
      (ofCoeffList (bmRun s n).conn).natDegree = (bmRun s n).len ∧
      (bmRun s n).len = prefixLinearComplexity n (seqOfList s) :=
  let h := bmInv_run s n
  ⟨h.generates, h.natDegree, h.len_eq⟩

/-- **Correctness of the Berlekamp–Massey algorithm**: it returns the coefficient list of a monic
generator of the list `s` and its degree, which is the linear complexity of `s`; so the generator
has least degree. -/
theorem berlekampMassey_correct (s : List K) :
    GeneratesPrefix s.length (seqOfList s) (ofCoeffList (berlekampMassey s).1) ∧
      (ofCoeffList (berlekampMassey s).1).natDegree = (berlekampMassey s).2 ∧
      (berlekampMassey s).2 = prefixLinearComplexity s.length (seqOfList s) :=
  bmRun_correct s s.length

/-- **The algorithm computes the linear complexity of a prefix**: run on the first `n` terms of
`u`, it returns their linear complexity. -/
theorem prefixLinearComplexity_eq_berlekampMassey (n : ℕ) (u : ℕ → K) :
    prefixLinearComplexity n u = (berlekampMassey ((List.range n).map u)).2 := by
  rw [(berlekampMassey_correct _).2.2, List.length_map, List.length_range,
    prefixLinearComplexity_congr fun j hj => seqOfList_map_range u hj]

/-- Run on the first `n` terms of `u`, the algorithm returns a generator of them. -/
theorem generatesPrefix_berlekampMassey (n : ℕ) (u : ℕ → K) :
    GeneratesPrefix n u (ofCoeffList (berlekampMassey ((List.range n).map u)).1) := by
  have h := (berlekampMassey_correct ((List.range n).map u)).1
  rw [List.length_map, List.length_range] at h
  exact h.congr fun j hj => seqOfList_map_range u hj

/-- **The profile computed by the algorithm**: entry `n` of `linearComplexityProfile s` is the
linear complexity of the first `n` terms of `s`. -/
theorem linearComplexityProfile_eq (s : List K) :
    linearComplexityProfile s =
      (List.range (s.length + 1)).map fun n => prefixLinearComplexity n (seqOfList s) :=
  List.map_congr_left fun n _ => (bmRun_correct s n).2.2

/-- The profile of `u` up to `n`, from the algorithm run on the first `n` terms. -/
theorem linearComplexityProfile_map_range (n : ℕ) (u : ℕ → K) :
    (List.range (n + 1)).map (fun k => prefixLinearComplexity k u) =
      linearComplexityProfile ((List.range n).map u) := by
  rw [linearComplexityProfile_eq, List.length_map, List.length_range]
  refine List.map_congr_left fun k hk => prefixLinearComplexity_congr fun j hj => ?_
  rw [List.mem_range] at hk
  exact (seqOfList_map_range u (by omega)).symm

end Algorithm

/-! ### The length-change rule -/

/-- **The upper bound of the length-change rule** (step; compare [Massey1969], locator not
verified): `L (n + 1) ≤ max (L n) (n + 1 - L n)`, from the generator that the algorithm builds. -/
theorem prefixLinearComplexity_succ_le_max (n : ℕ) (u : ℕ → K) :
    prefixLinearComplexity (n + 1) u ≤
      max (prefixLinearComplexity n u) (n + 1 - prefixLinearComplexity n u) := by
  classical
  set s := (List.range (n + 1)).map u
  have hs : ∀ k ≤ n + 1, prefixLinearComplexity k u = (bmRun s k).len := fun k hk => by
    rw [(bmRun_correct s k).2.2]
    exact prefixLinearComplexity_congr fun j hj => (seqOfList_map_range u (by omega)).symm
  rw [hs n (Nat.le_succ n), hs (n + 1) le_rfl, bmRun_succ]
  rcases bmStep_len s (bmRun s n) n with h | h <;> rw [h]
  · exact le_max_left _ _

/-- **The length-change rule, second case** (step; compare [Massey1969], locator not verified):
if a generator of least degree of the first `n` terms does not generate the first `n + 1`, then
`L (n + 1) = max (L n) (n + 1 - L n)`. -/
theorem prefixLinearComplexity_succ_of_not_generatesPrefix {n : ℕ} {u : ℕ → K} {p : K[X]}
    (hp : GeneratesPrefix n u p) (hpd : p.natDegree = prefixLinearComplexity n u)
    (hp' : ¬GeneratesPrefix (n + 1) u p) :
    prefixLinearComplexity (n + 1) u =
      max (prefixLinearComplexity n u) (n + 1 - prefixLinearComplexity n u) := by
  refine le_antisymm (prefixLinearComplexity_succ_le_max n u) (max_le
    (prefixLinearComplexity_mono u (Nat.le_succ n)) ?_)
  rw [← hpd]
  exact le_prefixLinearComplexity_succ hp hp'

/-! ### The minimal polynomial from enough terms -/

section Minpoly

variable [DecidableEq K]

/-- **The algorithm finds the minimal polynomial**: run on the first `n ≥ 2 * linearComplexity u`
terms of a sequence `u` with a nonzero minimal polynomial, it returns the coefficient list of the
minimal polynomial and the linear complexity. -/
theorem berlekampMassey_eq_minpoly {u : ℕ → K} (hu : minpoly u ≠ 0) {n : ℕ}
    (hn : 2 * linearComplexity u ≤ n) :
    ofCoeffList (berlekampMassey ((List.range n).map u)).1 = minpoly u ∧
      (berlekampMassey ((List.range n).map u)).2 = linearComplexity u := by
  have hgen := generatesPrefix_berlekampMassey n u
  have hdeg : (ofCoeffList (berlekampMassey ((List.range n).map u)).1).natDegree =
      linearComplexity u := by
    rw [(berlekampMassey_correct _).2.1, ← prefixLinearComplexity_eq_berlekampMassey,
      prefixLinearComplexity_eq hu (Nat.le_succ_of_le hn)]
  have hann := aeval_shift_eq_zero_of_generatesPrefix hu hgen (by omega)
  refine ⟨eq_of_monic_of_dvd_of_natDegree_le (monic_minpoly hu) hgen.1
    (minpoly_dvd_iff.2 hann) hdeg.le, ?_⟩
  rw [← prefixLinearComplexity_eq_berlekampMassey,
    prefixLinearComplexity_eq hu (Nat.le_succ_of_le hn)]

/-- **For an `N`-periodic sequence, `2N` terms suffice**: run on them, the algorithm returns the
minimal polynomial and the linear complexity. No certificate is needed. -/
theorem berlekampMassey_eq_minpoly_of_periodic {u : ℕ → K} {N : ℕ} (hN : 0 < N)
    (hu : Function.Periodic u N) :
    ofCoeffList (berlekampMassey ((List.range (2 * N)).map u)).1 = minpoly u ∧
      (berlekampMassey ((List.range (2 * N)).map u)).2 = linearComplexity u := by
  refine berlekampMassey_eq_minpoly (minpoly_ne_zero_of_periodic hN hu) ?_
  have : linearComplexity u ≤ N :=
    (natDegree_le_of_dvd (minpoly_dvd_X_pow_sub_one hu) (X_pow_sub_C_ne_zero hN 1)).trans
      ((natDegree_sub_le _ _).trans (by simp))
  omega

end Minpoly

/-! ### Polynomial reversal and Massey's connection-polynomial view -/

/-- Degree-`L` truncated polynomial reversal `∑_{k=0}^L p_{L - k} X^k`. When `p.natDegree ≤ L`,
this agrees with Mathlib's `Polynomial.reflect L p`. -/
noncomputable def revPoly {R : Type*} [Semiring R] (L : ℕ) (p : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (L + 1), Polynomial.monomial k (p.coeff (L - k))

/-- Coefficient formula for `revPoly L p`. -/
@[scoped grind =]
theorem revPoly_coeff {R : Type*} [Semiring R] (L : ℕ) (p : R[X]) (k : ℕ) :
    (revPoly L p).coeff k = if k ≤ L then p.coeff (L - k) else 0 := by
  simp [revPoly, Finsupp.single_apply]

/-- The constant term of `revPoly L p` is `p.coeff L`. -/
@[simp, scoped grind =]
theorem revPoly_coeff_zero {R : Type*} [Semiring R] (L : ℕ) (p : R[X]) :
    (revPoly L p).coeff 0 = p.coeff L := by
  simp [revPoly_coeff]

/-- Degree-`0` reversal is the constant term `C (p.coeff 0)`. -/
@[simp, scoped grind =]
theorem revPoly_zero {R : Type*} [Semiring R] (p : R[X]) : revPoly 0 p = C (p.coeff 0) := by
  ext k; cases k <;> simp [revPoly_coeff]

/-- The degree of `revPoly L p` is at most `L`. -/
theorem natDegree_revPoly_le {R : Type*} [Semiring R] (L : ℕ) (p : R[X]) :
    (revPoly L p).natDegree ≤ L :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by rw [revPoly_coeff, ite_eq_right (by omega)]

scoped grind_pattern natDegree_revPoly_le => (revPoly L p).natDegree

/-- Whenever `p.natDegree ≤ L`, `revPoly L p` agrees with Mathlib's `Polynomial.reflect L p`. -/
theorem revPoly_eq_reflect {R : Type*} [Semiring R] {L : ℕ} {p : R[X]} (hdeg : p.natDegree ≤ L) :
    revPoly L p = p.reflect L := by
  ext k
  rw [revPoly_coeff, coeff_reflect]
  split_ifs with hk
  · rw [revAt_le hk]
  · rw [revAt_eq_self_of_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- If `p.coeff 0 = 1`, then `revPoly L p` is monic of exact degree `L`. -/
theorem revPoly_monic {R : Type*} [Semiring R] [Nontrivial R] {L : ℕ} {p : R[X]}
    (hc0 : p.coeff 0 = 1) : (revPoly L p).Monic ∧ (revPoly L p).natDegree = L := by
  have hL : (revPoly L p).coeff L = 1 := by simp [revPoly_coeff, hc0]
  have hdeg : (revPoly L p).natDegree = L :=
    le_antisymm (natDegree_revPoly_le L p) (le_natDegree_of_ne_zero (hL ▸ one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hL], hdeg⟩

/-- Double reversal `revPoly L (revPoly L p) = p` whenever `p.natDegree ≤ L`. -/
@[scoped grind =]
theorem revPoly_revPoly {R : Type*} [Semiring R] {L : ℕ} {p : R[X]} (hdeg : p.natDegree ≤ L) :
    revPoly L (revPoly L p) = p := by
  rw [revPoly_eq_reflect (natDegree_revPoly_le L p), revPoly_eq_reflect hdeg, reflect_reflect]

/-- Horner recurrence step `revPoly (j + 1) p = X * revPoly j p + C (p.coeff (j + 1))`. -/
theorem revPoly_succ {R : Type*} [Semiring R] (p : R[X]) (j : ℕ) :
    revPoly (j + 1) p = X * revPoly j p + C (p.coeff (j + 1)) := by
  ext k
  cases k with
  | zero => simp
  | succ k' =>
    simp only [revPoly_coeff, coeff_add, coeff_X_mul, coeff_C_succ, add_zero]
    split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- Reversing `revPoly p.natDegree p` at degree `p.natDegree - 1` recovers `p.divX`. -/
theorem revPoly_pred_revPoly {R : Type*} [Semiring R] {p : R[X]} (hpos : 1 ≤ p.natDegree) :
    revPoly (p.natDegree - 1) (revPoly p.natDegree p) = p.divX := by
  ext k
  rw [revPoly_coeff, coeff_divX]
  split_ifs with hk
  · simp only [revPoly_coeff, show p.natDegree - 1 - k ≤ p.natDegree by omega, ↓reduceIte,
      show p.natDegree - (p.natDegree - 1 - k) = k + 1 by omega]
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

/-- Massey's connection polynomial `revPoly st.len (ofCoeffList st.conn)` of a `BMState`. -/
noncomputable def BMState.connPoly (st : BMState K) : K[X] :=
  revPoly st.len (ofCoeffList st.conn)

/-- Massey's previous connection polynomial `revPoly st.prevLen (ofCoeffList st.prev)`. -/
noncomputable def BMState.prevPoly (st : BMState K) : K[X] :=
  revPoly st.prevLen (ofCoeffList st.prev)

/-- The initial connection polynomial is `1`. -/
@[simp, scoped grind =]
theorem connPoly_bmInit : (bmInit : BMState K).connPoly = 1 := by
  simp [BMState.connPoly, bmInit, ofCoeffList_cons]

/-- The initial previous connection polynomial is `1`. -/
@[simp, scoped grind =]
theorem prevPoly_bmInit : (bmInit : BMState K).prevPoly = 1 := by
  simp [BMState.prevPoly, bmInit, ofCoeffList_cons]

/-- The connection polynomial of any `BMState` has degree at most `st.len`. -/
theorem natDegree_connPoly_le (st : BMState K) : st.connPoly.natDegree ≤ st.len :=
  natDegree_revPoly_le st.len _

scoped grind_pattern natDegree_connPoly_le => st.connPoly.natDegree

/-- The previous connection polynomial of any `BMState` has degree at most `st.prevLen`. -/
theorem natDegree_prevPoly_le (st : BMState K) : st.prevPoly.natDegree ≤ st.prevLen :=
  natDegree_revPoly_le st.prevLen _

scoped grind_pattern natDegree_prevPoly_le => st.prevPoly.natDegree

/-- Connection-polynomial discrepancy `∑_{j=0}^L C_j u_{n - j}`. -/
def connDisc {R : Type*} [Semiring R] (u : ℕ → R) (C : R[X]) (L n : ℕ) : R :=
  ∑ j ∈ Finset.range (L + 1), C.coeff j * u (n - j)

/-- Connection-polynomial discrepancy depends only on sequence values up to index `n`. -/
theorem connDisc_congr {R : Type*} [Semiring R] {u v : ℕ → R} {C : R[X]} {L n : ℕ}
    (h : ∀ j ≤ n, u j = v j) :
    connDisc u C L n = connDisc v C L n :=
  Finset.sum_congr rfl fun _ _ => by rw [h _ (Nat.sub_le _ _)]

/-- Reversing a polynomial of degree at most `L` turns its shift evaluation at `n - L` into
`connDisc`. -/
theorem connDisc_revPoly_eq_aeval_shift {u : ℕ → K} {p : K[X]} {L n : ℕ}
    (hdeg : p.natDegree ≤ L) (hLn : L ≤ n) :
    connDisc u (revPoly L p) L n = aeval shift p u (n - L) := by
  have hsum : ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * u (n - L + i) =
      ∑ i ∈ Finset.range (L + 1), p.coeff i * u (n - L + i) :=
    Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg)) fun i _ hi => by
      simp only [Finset.mem_range] at hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [connDisc, aeval_shift_apply, hsum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [revPoly_coeff, Nat.add_sub_cancel, ite_eq_left (Nat.sub_le L j),
    show L - (L - j) = j by omega, show n - (L - j) = n - L + j by omega]

section ConnectionView

variable [DecidableEq K]

/-- The gap counter in `bmRun` is always at least `1`. -/
theorem bmRun_gap_pos (s : List K) (n : ℕ) : 1 ≤ (bmRun s n).gap := (bmInv_run s n).gap_pos

scoped grind_pattern bmRun_gap_pos => (bmRun s n).gap

/-- Step-index invariant `gap + prevLen + len = n + 1` along `bmRun`. -/
@[scoped grind =]
theorem bmRun_gap_add (s : List K) (n : ℕ) :
    (bmRun s n).gap + (bmRun s n).prevLen + (bmRun s n).len = n + 1 :=
  (bmInv_run s n).gap_add

/-- The previous discrepancy in `bmRun` is always nonzero. -/
theorem bmRun_prevDisc_ne_zero (s : List K) (n : ℕ) : (bmRun s n).prevDisc ≠ 0 :=
  (bmInv_run s n).prevDisc_ne

/-- Twice the previous length never exceeds `n - gap` along `bmRun`. -/
theorem bmRun_two_mul_prevLen_le (s : List K) (n : ℕ) :
    2 * (bmRun s n).prevLen ≤ n - (bmRun s n).gap :=
  (bmInv_run s n).prev_two_mul_le

scoped grind_pattern bmRun_two_mul_prevLen_le => (bmRun s n).prevLen

/-- The register length `(bmRun s n).len` is monotone in the step count `n`. -/
theorem bmRun_len_mono (s : List K) : Monotone fun n => (bmRun s n).len := fun m n hmn => by
  change (bmRun s m).len ≤ (bmRun s n).len
  rw [(bmRun_correct s m).2.2, (bmRun_correct s n).2.2]
  exact prefixLinearComplexity_mono _ hmn

/-- The connection polynomial along `bmRun` has constant term `1`. -/
@[simp, scoped grind =]
theorem connPoly_coeff_zero_bmRun (s : List K) (n : ℕ) : (bmRun s n).connPoly.coeff 0 = 1 := by
  have h := bmInv_run s n
  rw [BMState.connPoly, revPoly_coeff_zero, ← h.natDegree]
  exact h.monic.leadingCoeff

/-- At step `n` of `bmRun s`, the connection-polynomial discrepancy equals `dotCoeffs`. -/
theorem connDisc_bmRun_eq_dotCoeffs (s : List K) (n : ℕ) :
    connDisc (seqOfList s) (bmRun s n).connPoly (bmRun s n).len n =
      dotCoeffs (bmRun s n).conn (s.drop (n - (bmRun s n).len)) := by
  have h := bmInv_run s n
  have hLn : (bmRun s n).len ≤ n := h.len_eq ▸ prefixLinearComplexity_le_length n _
  rw [BMState.connPoly, connDisc_revPoly_eq_aeval_shift h.natDegree.le hLn, dotCoeffs_drop]

/-- Connection-polynomial recurrence step along `bmRun`: when the discrepancy `Δ` is zero,
`connPoly` is unchanged; otherwise `connPoly` updates by
`C - C (Δ * prevDisc⁻¹) * X ^ gap * prevPoly`. -/
theorem connPoly_bmRun_succ (s : List K) (n : ℕ) :
    let st := bmRun s n
    let Δ := connDisc (seqOfList s) st.connPoly st.len n
    (bmRun s (n + 1)).connPoly =
      if Δ = 0 then st.connPoly
      else st.connPoly - C (Δ * st.prevDisc⁻¹) * X ^ st.gap * st.prevPoly := by
  have h := bmInv_run s n
  have hgapadd := h.gap_add
  have hdisc := connDisc_bmRun_eq_dotCoeffs s n
  dsimp only
  rw [bmRun_succ, bmStep]
  dsimp only
  rw [← hdisc]
  set st := bmRun s n
  set Δ := connDisc (seqOfList s) st.connPoly st.len n
  by_cases hΔ : Δ = 0
  · simp [hΔ, BMState.connPoly]
  · simp only [hΔ, ↓reduceIte]
    set D := max st.len (n + 1 - st.len)
    set q := List.zipWithAll (fun a b => a.getD 0 - b.getD 0)
      (List.replicate (D - st.len) 0 ++ st.conn)
      (List.replicate (D - st.gap - st.prevLen) 0 ++ st.prev.map (Δ / st.prevDisc * ·))
    have hconn : (if 2 * st.len ≤ n then (⟨q, D, st.conn, st.len, Δ, 1⟩ : BMState K)
        else { st with conn := q, gap := st.gap + 1 }).connPoly = revPoly D (ofCoeffList q) := by
      split_ifs with h2
      · rfl
      · simp only [BMState.connPoly, D, max_eq_left (by omega : n + 1 - st.len ≤ st.len)]
    have hq : ofCoeffList q =
        X ^ (D - st.len) * ofCoeffList st.conn -
          X ^ (D - st.gap - st.prevLen) * (C (Δ / st.prevDisc) * ofCoeffList st.prev) := by
      simp only [q, ofCoeffList_zipWithAll_sub, ofCoeffList_replicate_append, ofCoeffList_map_mul]
    have hD1 : st.len ≤ D := le_max_left _ _
    have hD2 : n + 1 - st.len ≤ D := le_max_right _ _
    rw [hconn, hq]
    ext k
    simp only [BMState.connPoly, BMState.prevPoly, mul_assoc, revPoly_coeff, coeff_sub,
      coeff_X_pow_mul', coeff_C_mul, div_eq_mul_inv]
    by_cases hk : k ≤ D
    · simp only [hk, ↓reduceIte]
      congr 1
      · split_ifs <;> first | rfl | omega | (congr 1; omega)
      · split_ifs with h1 h2 h3
        · congr 3
          omega
        · omega
        · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt h.prev_natDegree (by omega))]
        · omega
        · simp
        · simp
    · simp only [hk, ↓reduceIte]
      split_ifs <;> first | omega | simp

/-- Along `bmRun` on the first `N` terms of `u`, every intermediate register length is at most
`linearComplexity u`. -/
theorem bmRun_map_range_len_le {u : ℕ → K} (hu : minpoly u ≠ 0) {N n : ℕ} (hn : n ≤ N) :
    (bmRun ((List.range N).map u) n).len ≤ linearComplexity u := by
  rw [(bmRun_correct _ n).2.2,
    prefixLinearComplexity_congr fun j hj => seqOfList_map_range u (by omega)]
  exact prefixLinearComplexity_le
    (generatesPrefix_of_aeval_shift (monic_minpoly hu) (aeval_minpoly u))

/-- Once `2 * linearComplexity u ≤ n ≤ N`, the connection-polynomial discrepancy of `bmRun` on `u`
vanishes. -/
theorem bmRun_map_range_connDisc_eq_zero {u : ℕ → K} (hu : minpoly u ≠ 0) {N n : ℕ}
    (hn : n ≤ N) (h2d : 2 * linearComplexity u ≤ n) :
    connDisc u (bmRun ((List.range N).map u) n).connPoly
      (bmRun ((List.range N).map u) n).len n = 0 := by
  set s := (List.range N).map u
  have hcor := bmRun_correct s n
  have hlen_le : (bmRun s n).len ≤ linearComplexity u := bmRun_map_range_len_le hu hn
  have hgen_u : GeneratesPrefix n u (ofCoeffList (bmRun s n).conn) :=
    hcor.1.congr fun j hj => seqOfList_map_range u (by omega)
  have hann_p := aeval_shift_eq_zero_of_generatesPrefix hu hgen_u (by rw [hcor.2.1]; omega)
  rw [BMState.connPoly, connDisc_revPoly_eq_aeval_shift hcor.2.1.le (by omega), hann_p]
  rfl

/-- Run on `n ≥ 2 * linearComplexity u` terms of `u`, `bmRun` recovers `linearComplexity u` and the
reversed minimal polynomial `revPoly (linearComplexity u) (minpoly u)`. -/
theorem bmRun_map_range_eq_revPoly_minpoly {u : ℕ → K} (hu : minpoly u ≠ 0) {n : ℕ}
    (hn : 2 * linearComplexity u ≤ n) :
    (bmRun ((List.range n).map u) n).len = linearComplexity u ∧
      (bmRun ((List.range n).map u) n).connPoly = revPoly (linearComplexity u) (minpoly u) := by
  have hrec := berlekampMassey_eq_minpoly hu hn
  simp only [berlekampMassey, List.length_map, List.length_range] at hrec
  exact ⟨hrec.2, by rw [BMState.connPoly, hrec.2, hrec.1]⟩

end ConnectionView

end Cslib.LinearRecurringSeq
