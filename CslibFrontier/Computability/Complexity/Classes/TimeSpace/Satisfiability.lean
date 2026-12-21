/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.NondeterministicPolynomial
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.GoldenRatio
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Separation
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Speedup
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.GenerationTime
import CslibFrontier.Computability.Complexity.CookLevin.Quasilinear.TimeBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.Nat.SizePow
import CslibFrontier.Foundations.Data.Rat.Approximation
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# A time–space lower bound for satisfiability

Neither `SAT` nor `ThreeSAT` is decided by a deterministic multitape machine in time
`O(n ^ (p / q))` and work space `O(n ^ (r / q))` when `p + 2 * r < 2 * q` and
`p * (p + 2 * r) < 2 * q ^ 2`, where `n` is the length of the code of the formula. This includes the
bound `SAT ∉ TISP(n ^ 1.1, n ^ 0.1)` of [Arora and Barak, Theorem 5.13][AroraBarak07]. The region of
exponents is that of the bound for nondeterministic linear time
(`Cslib.Complexity.NTIME_id_not_subset_TISP_of_mul_add_lt`); it reaches time exponents up to `√2`
with small space. As noted there, the theorem of [Lipton and Viglas][LiptonViglas1999] is about
machines with random access, so these multitape bounds are not that theorem, and for
sequential-input machines crossing-sequence arguments already give `T · S = Ω(n ^ 2)` (for instance
for palindromes). Theorem 5.13 is stated for Turing machines; that it also holds for machines with
random access to their tapes (Remark 5.14 there) is not proved here.

The argument is the speedup and slowdown of `Cslib.Complexity.NTIME_id_not_subset_DTIME_of_speedup`,
with the quasi-linear Cook–Levin reduction in two places. A fast machine for satisfiability gives a
fast machine for nondeterministic linear time, since the reduction runs in quasi-linear time; this
feeds the slowdown. The speedup runs the machine for satisfiability on the formula of a
nondeterministic problem as a virtual input: the variables are moved up by a power of two, so that
every clause has a code of the same length, and a bit of the code is computed from the instance and
its position.

A second argument goes up to the golden ratio: for every `c < φ` there is `d > 0` with
`SAT ∉ TISP(n ^ c, n ^ d)`. This is a step towards [Arora and Barak, Remark 5.14][AroraBarak07],
which states it for both models of access, with a `d` that tends to `1` as `c` tends to `1` from
above; here the machines are multitape machines and `d` is only some positive number. The induction
is Fortnow and van Melkebeek's [van Melkebeek, Lemma 4.1][VanMelkebeek2007]
(`Cslib.Complexity.exists_TISP_succ_pow_subset_NTIME_succ_pow`). Here the machine for satisfiability
runs on the virtual formula both for the speedup and as a deterministic run, which puts a problem of
padded nondeterministic time into a time–space class that the induction simulates in less
nondeterministic time.

## Main results

* `Cslib.Complexity.SAT_notMem_TISP`, `Cslib.Complexity.ThreeSAT_notMem_TISP`.
* `Cslib.Complexity.SAT_notMem_TISP_rpow`: real exponents.
* `Cslib.Complexity.notMem_TISP_of_mem_iff_satisfiable`: the same for every set of formulas that
  agrees with satisfiability on formulas of width three.
* `Cslib.Complexity.exists_SAT_notMem_TISP_rpow_of_lt_goldenRatio` and
  `Cslib.Complexity.exists_notMem_TISP_of_mem_iff_satisfiable_of_sq_lt`: the bounds up to the golden
  ratio, a step.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft
  2007-01-08][AroraBarak07]
* [R. J. Lipton, A. Viglas, *On the complexity of SAT*][LiptonViglas1999]
* [D. van Melkebeek, *A Survey of Lower Bounds for Satisfiability and Related Problems*]
  [VanMelkebeek2007]
* [R. Williams, *Inductive Time-Space Lower Bounds for SAT and Related Problems*][Williams2006]
-/

namespace Cslib.Complexity

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Cslib.Logic.PL
  CookLevin.Quasilinear
open Cslib.ForMathlib.Nat (size_pow_le_const_mul)

/-! ### Polylogarithmic factors -/

/-- A power of `(n + 1) ^ e` times a polylogarithm loses at most one in the exponent. -/
private theorem exists_polylog_pow_le (e d j : ℕ) :
    ∃ C, ∀ n : ℕ, ((n + 1) ^ e * (n.size + 1) ^ d) ^ j ≤ C * (n + 1) ^ (e * j + 1) := by
  obtain ⟨C, hC⟩ := size_pow_le_const_mul (d * j)
  refine ⟨C, fun n => ?_⟩
  rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ]
  exact (Nat.mul_le_mul_left _ (hC n)).trans_eq (by ring)

private theorem exists_pow_le_of_polylog {v : ℕ → ℕ} {q r C : ℕ}
    (hv : ∀ m, v m ^ q ≤ C * (m + 1) ^ r) (K e N d : ℕ) :
    ∃ D, ∀ n m : ℕ, m + 1 ≤ N * ((n + 1) ^ e * (n.size + 1) ^ d) →
      v m ^ (q * K) ≤ D * (n + 1) ^ (e * (r * K) + 1) := by
  obtain ⟨C', hC'⟩ := exists_polylog_pow_le e d (r * K)
  refine ⟨C ^ K * N ^ (r * K) * C', fun n m hm => ?_⟩
  rw [pow_mul]
  calc (v m ^ q) ^ K ≤ (C * (m + 1) ^ r) ^ K := Nat.pow_le_pow_left (hv m) K
    _ = C ^ K * (m + 1) ^ (r * K) := by rw [mul_pow, ← pow_mul]
    _ ≤ C ^ K * (N * ((n + 1) ^ e * (n.size + 1) ^ d)) ^ (r * K) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm _)
    _ ≤ C ^ K * N ^ (r * K) * C' * (n + 1) ^ (e * (r * K) + 1) := by
      rw [mul_pow N]
      exact ((Nat.mul_assoc ..).symm.trans_le
        (Nat.mul_le_mul_left (C ^ K * N ^ (r * K)) (hC' n))).trans_eq (Nat.mul_assoc ..).symm

/-- If `v(m) ^ q ≤ C (m + 1) ^ r` and `m` is at most `n ^ e` up to a polylogarithm, then
`v(m) = O(n ^ u)` for the exponent `u` with `u q K = e (r K + 1)`: the extra one absorbs the
polylogarithm. -/
private theorem exists_le_pow_of_polylog {v : ℕ → ℕ} {q r C : ℕ}
    (hv : ∀ m, v m ^ q ≤ C * (m + 1) ^ r) (hq : 0 < q) {K e u : ℕ} (hK : 0 < K) (he : 0 < e)
    (hu : e * (r * K + 1) = u * (q * K)) (N d : ℕ) :
    ∃ K', ∀ n m : ℕ, m + 1 ≤ N * ((n + 1) ^ e * (n.size + 1) ^ d) → v m ≤ K' * (n + 1) ^ u := by
  obtain ⟨D, hD⟩ := exists_pow_le_of_polylog hv K e N d
  refine ⟨D + 1, fun n m hm => le_of_pow_le_mul_pow (Nat.mul_pos hq hK) <| (hD n m hm).trans ?_⟩
  rw [← pow_mul, ← hu, Nat.mul_add_one]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))

/-! ### Sizes of the formula

The formula of an instance of length `n` of a problem in time `O((n + 1) ^ e)`. -/

/-- A quantity `c T log³ T` with `T < 2 ^ (k + 1)` is below `2 ^ (c + 4 k + 1)`. -/
private theorem mul_log_pow_lt_two_pow (c : ℕ) {T k : ℕ} (hT : T < 2 ^ (k + 1)) :
    c * T * Nat.log 2 T ^ 3 < 2 ^ (c + 4 * k + 1) := by
  have hlog : Nat.log 2 T ≤ k := by nat_log
  nat_log

/-- The code of the formula has length `O((n + 1) ^ e)` up to a polylogarithm. -/
private theorem exists_length_le {e : ℕ} (he : 0 < e) (c K₀ : ℕ) (len : List Bool → ℕ)
    (h : ∀ x, len x ≤
      (24 * (c + 4 * (max ((x.length + 1) ^ e).size (x.length + 2).size + K₀) + 1) + 55) *
        (c * ((x.length + 1) ^ e + x.length + 2) *
          Nat.log 2 ((x.length + 1) ^ e + x.length + 2) ^ 3)) :
    ∃ N, ∀ x, len x + 1 ≤ N * ((x.length + 1) ^ e * (x.length.size + 1) ^ 4) := by
  refine ⟨3 * c * (24 * c + 96 * (e + K₀ + 2) + 79) * (e + 2) ^ 3 + 1, fun x => ?_⟩
  set n := x.length
  have hexp : (e + 2) * (n.size + 1) = e * n.size + (e + 2 * n.size + 2) := by ring
  have hW : n + 1 ≤ (n + 1) ^ e := Nat.le_self_pow he.ne' _
  have hlt : n < 2 ^ n.size := Nat.lt_size_self n
  have hlt1 : n + 1 ≤ 2 ^ n.size := hlt
  have hW2 : (n + 1) ^ e ≤ 2 ^ (e * n.size) := by nat_log
  have hmax : max ((n + 1) ^ e).size (n + 2).size ≤ (e + 2) * (n.size + 1) :=
    max_le (Nat.size_le.2 (by nat_log)) (Nat.size_le.2 (by nat_log))
  have hfac : 24 * (c + 4 * (max ((n + 1) ^ e).size (n + 2).size + K₀) + 1) + 55 ≤
      (24 * c + 96 * (e + K₀ + 2) + 79) * (n.size + 1) := by nlinarith
  have hlog : Nat.log 2 ((n + 1) ^ e + n + 2) ≤ (e + 2) * (n.size + 1) := by nat_log
  have hmain := (h x).trans (Nat.mul_le_mul hfac (Nat.mul_le_mul
    (Nat.mul_le_mul_left c (by omega : (n + 1) ^ e + n + 2 ≤ 3 * (n + 1) ^ e))
    (Nat.pow_le_pow_left hlog 3)))
  rw [Nat.add_one_mul]
  exact Nat.add_le_add (hmain.trans_eq (by ring))
    (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _)))

/-- A number at most `N (n + 1) ^ e` up to a polylogarithm has `O(log n)` bits. -/
private theorem size_le_of_le_polylog {N e n j : ℕ}
    (h : j ≤ N * ((n + 1) ^ e * (n.size + 1) ^ 4) + 1) :
    j.size ≤ (N.size + e + 6) * (n.size + 1) := by
  have : N < 2 ^ N.size := Nat.lt_size_self N
  have : n + 1 ≤ 2 ^ n.size := Nat.lt_size_self n
  have : (N.size + e + 6) * (n.size + 1) =
      N.size + N.size * n.size + e + e * n.size + 6 * (n.size + 1) := by ring
  exact Nat.size_le.2 (by nat_log)

/-! ### Clauses with codes of equal length -/

/-- With variables below `2 ^ B` moved up by `2 ^ B`, a clause of three literals has a code of
`12 B + 27` bits. -/
private theorem length_encClause_relabel {B : ℕ} {d : Clause ℕ} (hd : d.length = 3)
    (hv : ∀ l ∈ d, l.1 < 2 ^ B) :
    (encClause encNat (d.relabel (2 ^ B + ·))).length = 12 * B + 27 := by
  have hlit : ∀ l ∈ d,
      2 * (encProd encNat encBool (Prod.map (2 ^ B + ·) id l)).length + 1 = 4 * B + 9 := by
    intro l hl
    have hsize : (2 ^ B + l.1).size = B + 1 :=
      le_antisymm (Nat.size_le.2 (by linarith [hv l hl, pow_succ (2 : ℕ) B]))
        (Nat.lt_size.2 (Nat.le_add_right _ _))
    simp only [length_encProd, Prod.map_fst, Prod.map_snd, id_eq, encNat_apply,
      Nat.size_eq_bits_len, hsize, encBool_apply, List.length_singleton]
    omega
  change (encList (encProd encNat encBool) (d.map (Prod.map (2 ^ B + ·) id))).length = _
  rw [length_encList, List.map_map, Function.comp_def,
    List.map_congr_left (g := fun _ => 4 * B + 9) hlit, List.map_const', List.sum_replicate, hd,
    smul_eq_mul]
  omega

/-! ### The formula as a virtual input -/

/-- The formula whose clause `i`, for `i < 2 ^ clauseBits κ`, is computed from `κ`, `i` and the
symbol of the instance `x` at `pos (κ, i)`, with `2 ^ B κ` added to every variable; `κ` depends on
the length of `x`. -/
private def virtualFormula (clauseBits : ℕ → ℕ) (pos : ℕ × ℕ → ℕ)
    (clause : (ℕ × ℕ) × Option Bool → Clause ℕ) (κ B : ℕ → ℕ) (x : List Bool) : CNF ℕ :=
  CNF.relabel (2 ^ B (κ x.length) + ·) <|
    (List.range (2 ^ clauseBits (κ x.length))).map
      fun i => clause ((κ x.length, i), x[pos (κ x.length, i)]?)

/-- Private located bit descriptor returned by `locate`: the parameter `κ`, clause index, bit
position within the clause code, and in-bounds flag. -/
private structure LocatedBit where
  /-- Length-dependent parameter `κ(n)` (unary `encUnary`). -/
  level : ℕ
  /-- Clause index `i` (binary `encNat`). -/
  clauseIdx : ℕ
  /-- Bit position within the clause's delimited encoding (binary `encNat`). -/
  bitPos : ℕ
  /-- Whether bit `j` lies inside the encoded formula (`encBool`). -/
  inBounds : Bool

/-- Purely private flat right-nested encoding of `LocatedBit`: framed unary `level`, framed binary
`clauseIdx`, framed binary `bitPos`, then `encBool` `inBounds`. -/
private enc_structure encLocatedBit : LocatedBit where
  level : encUnary,
  clauseIdx : encNat,
  bitPos : encNat,
  inBounds : encBool

/-- Where bit `j` of the code lies, for an instance of length `n`: the located bit descriptor
`LocatedBit` and the position of the instance's symbol that the clause reads. -/
private def locate (clauseBits : ℕ → ℕ) (pos : ℕ × ℕ → ℕ) (κ B : ℕ → ℕ) (v : ℕ × ℕ) :
    LocatedBit × ℕ :=
  let w := 24 * B (κ v.1) + 55
  let i := (v.2 - 1) / w
  (⟨κ v.1, i, (v.2 - 1) % w, if v.2 < 1 then false else decide (i < 2 ^ clauseBits (κ v.1))⟩,
    pos (κ v.1, i))

/-- The symbol at a located position, from the instance's symbol that its clause reads. -/
private def symbolAt (clause : (ℕ × ℕ) × Option Bool → Clause ℕ) (B : ℕ → ℕ)
    (q : LocatedBit × Option Bool) : Option ℕ :=
  if q.1.inBounds then
    ((delimit (encClause encNat
      ((clause ((q.1.level, q.1.clauseIdx), q.2)).relabel (2 ^ B q.1.level + ·))))[q.1.bitPos]?).map
      eBit
  else none

attribute [local fun_prop] ComputableInPolyTime.binary_div' ComputableInPolyTime.binary_mod'
  ComputableInPolyTime.binary_lt'

private theorem polyTime_locate {clauseBits : ℕ → ℕ} {pos : ℕ × ℕ → ℕ} {κ B : ℕ → ℕ}
    (hbits : ComputableInPolyTime clauseBits encUnary encUnary)
    (hpos : ComputableInPolyTime pos (encProd encUnary encNat) encNat)
    (hκ : ComputableInPolyTime κ encNat encUnary)
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime (locate clauseBits pos κ B) (encProd encNat encNat)
      (encProd encLocatedBit encNat) := by
  have := ComputableInPolyTime.binary_two_pow
  polytime [locate]

private theorem polyTime_symbolAt {clause : (ℕ × ℕ) × Option Bool → Clause ℕ} {B : ℕ → ℕ}
    (hclause : ComputableInPolyTime clause (encProd (encProd encUnary encNat)
      (encSilentOption encBool)) (encClause encNat))
    (hB : ComputableInPolyTime B encUnary encUnary) :
    ComputableInPolyTime (symbolAt clause B)
      (encProd encLocatedBit (encSilentOption encBool)) eSym := by
  let E := encProd encLocatedBit (encSilentOption encBool)
  have hcl : ComputableInPolyTime
      (fun q : LocatedBit × Option Bool => clause ((q.1.level, q.1.clauseIdx), q.2)) E
      (encClause encNat) := by polytime
  have hword : ComputableInPolyTime (fun q : LocatedBit × Option Bool =>
      encClause encNat
        ((clause ((q.1.level, q.1.clauseIdx), q.2)).relabel (2 ^ B q.1.level + ·))) E encBits :=
    (ComputableInPolyTime.mapWithInput
      (f := fun (q : LocatedBit × Option Bool) (l : ℕ × Bool) =>
        (2 ^ B q.1.level + l.1, l.2)) hcl (by polytime)).of_enc_eq fun _ => rfl
  have hsym := ComputableInPolyTime.listGetElem?_binary_with
    (ComputableInPolyTime.bitsToList.comp (by polytime : ComputableInPolyTime
      (fun q : LocatedBit × Option Bool =>
        delimit (encClause encNat
          ((clause ((q.1.level, q.1.clauseIdx), q.2)).relabel (2 ^ B q.1.level + ·)))) E encBits))
    (by polytime)
  have := ComputableInPolyTime.of_finite (encIn := encSilentOption encBool) (encOut := eSym)
    (Option.map eBit)
  polytime [symbolAt]

/-- Reading the symbol of a word at a position in binary takes polynomial time. -/
private theorem polyTime_read : ComputableInPolyTime (fun y : List Bool × ℕ => y.1[y.2]?)
    (encProd encBits encNat) (encSilentOption encBool) :=
  ComputableInPolyTime.listGetElem?_binary_with
    (ComputableInPolyTime.bitsToList.comp (.fst _ _)) (.snd _ _)

/-- Bit `j` of the code of the formula is found by locating it, reading one symbol of the instance
and computing one clause. -/
private theorem symbolAt_locate {clauseBits : ℕ → ℕ} {pos : ℕ × ℕ → ℕ}
    {clause : (ℕ × ℕ) × Option Bool → Clause ℕ} {κ B : ℕ → ℕ} {x : List Bool}
    (hcode : ∀ d ∈ virtualFormula clauseBits pos clause κ B x,
      (encClause encNat d).length = 12 * B (κ x.length) + 27) (j : ℕ) :
    symbolAt clause B ((locate clauseBits pos κ B (x.length, j)).1,
        x[(locate clauseBits pos κ B (x.length, j)).2]?) =
      inputSymbol ((encCNF (virtualFormula clauseBits pos clause κ B x)).map eBit) j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rfl
  simp only [inputSymbol, symbolAt, locate, show ¬ j < 1 by omega, hj.ne', ↓reduceIte,
    decide_eq_true_eq, List.head?_drop, List.getElem?_map]
  change _ = ((encList (encClause encNat)
    (virtualFormula clauseBits pos clause κ B x))[j - 1]?).map eBit
  rw [getElem?_encList_of_forall _ _ hcode,
    show 2 * (12 * B (κ x.length) + 27) + 1 = 24 * B (κ x.length) + 55 by omega]
  by_cases h : (j - 1) / (24 * B (κ x.length) + 55) < 2 ^ clauseBits (κ x.length)
  · simp [virtualFormula, CNF.relabel, h]
  · have hget :
        (virtualFormula clauseBits pos clause κ B x)[(j - 1) / (24 * B (κ x.length) + 55)]? =
          none :=
      List.getElem?_eq_none (by simpa [virtualFormula, CNF.relabel] using Nat.le_of_not_lt h)
    simp [ite_eq_right h, hget]

/-- What the costs of computing a symbol of the formula add up: the lengths of the instance and the
position, and powers of the lengths of what is located, of the query to the instance, and of the
data from which the symbol is computed. -/
private def symbolCost (clauseBits : ℕ → ℕ) (pos : ℕ × ℕ → ℕ) (κ B : ℕ → ℕ) (dL d₀ dS : ℕ)
    (y : List Bool × ℕ) : ℕ :=
  let v := (y.1.length, y.2)
  let l := locate clauseBits pos κ B v
  (encProd encBits encNat y).length + ((encProd encNat encNat v).length + 1) ^ dL +
    ((encProd encBits encNat (y.1, l.2)).length + 1) ^ d₀ +
    ((encProd encLocatedBit (encSilentOption encBool) (l.1, y.1[l.2]?)).length + 1) ^ dS

/-- A symbol of the formula is computed from the instance by locating it, reading one symbol of the
instance and computing one clause. -/
private theorem symbol_inO {d₀ e₀ dL eL dS eS : ℕ}
    (hread : ComputableInDegree (fun y : List Bool × ℕ => y.1[y.2]?) (encProd encBits encNat)
      (encSilentOption encBool) d₀ e₀)
    {clauseBits : ℕ → ℕ} {pos : ℕ × ℕ → ℕ} {clause : (ℕ × ℕ) × Option Bool → Clause ℕ}
    {κ B : ℕ → ℕ}
    (hL : ComputableInDegree (locate clauseBits pos κ B) (encProd encNat encNat)
      (encProd encLocatedBit encNat) dL eL)
    (hS : ComputableInDegree (symbolAt clause B)
      (encProd encLocatedBit (encSilentOption encBool)) eSym dS eS) :
    ComputableInOWithOutput
      (fun y => symbolAt clause B ((locate clauseBits pos κ B (y.1.length, y.2)).1,
        y.1[(locate clauseBits pos κ B (y.1.length, y.2)).2]?)) (encProd encBits encNat) eSym
      (symbolCost clauseBits pos κ B dL d₀ dS) (symbolCost clauseBits pos κ B dL d₀ dS) := by
  let EV := encProd encLocatedBit encNat
  let L1 (y : List Bool × ℕ) := (encProd encBits encNat y).length
  let L2 (z : (List Bool × ℕ) × LocatedBit × ℕ) := (encProd (encProd encBits encNat) EV z).length
  have hlen : ComputableInOWithOutput (fun y : List Bool × ℕ => (y.1.length, y.2))
      (encProd encBits encNat) (encProd encNat encNat) L1 L1 :=
    ((ComputableInOWithOutput.lengthNat.comp_linear (.fst encBits encNat)).prod
      (.snd encBits encNat)).mono 2 (fun _ => by dsimp only [L1]; omega)
      (fun _ => by dsimp only [L1]; omega)
  have hpair := (ComputableInOWithOutput.of_eq fun _ => rfl).prod (hL.inO.comp hlen)
  have hquery : ComputableInOWithOutput (fun z : (List Bool × ℕ) × LocatedBit × ℕ => (z.1.1, z.2.2))
      (encProd (encProd encBits encNat) EV) (encProd encBits encNat) L2 L2 :=
    (((ComputableInOWithOutput.fst encBits encNat).comp_linear (.fst _ EV)).prod
      ((ComputableInOWithOutput.snd encLocatedBit encNat).comp_linear (.snd _ EV))).mono 2
      (fun _ => by dsimp only [L2]; omega) (fun _ => by dsimp only [L2]; omega)
  have hall := hS.inO.comp (((ComputableInOWithOutput.fst encLocatedBit encNat).comp_linear
    ((ComputableInOWithOutput.snd _ EV).comp_linear hpair)).prod
    (hread.inO.comp (hquery.comp_linear hpair)))
  refine (hall.of_enc_eq (g := fun y => symbolAt clause B
    ((locate clauseBits pos κ B (y.1.length, y.2)).1,
      y.1[(locate clauseBits pos κ B (y.1.length, y.2)).2]?)) (fun _ => rfl)).mono 4
        (fun y => ?_) fun y => ?_
  all_goals simp only [Function.comp_apply, symbolCost, L1]; omega

/-- For a position of `O(log n)` bits, what is located has polylogarithmically many bits. -/
private theorem exists_length_locate_le {dL eL : ℕ} (Cj : ℕ) {clauseBits : ℕ → ℕ}
    {pos : ℕ × ℕ → ℕ} {κ B : ℕ → ℕ}
    (hL : ComputableInDegree (locate clauseBits pos κ B) (encProd encNat encNat)
      (encProd encLocatedBit encNat) dL eL) :
    ∃ A, ∀ n j : ℕ, j.size ≤ Cj * (n.size + 1) →
      ((encProd encNat encNat (n, j)).length + 1) ^ dL ≤ (Cj + 4) ^ dL * (n.size + 1) ^ dL ∧
        (encProd encLocatedBit encNat
          (locate clauseBits pos κ B (n, j))).length ≤ A * (n.size + 1) ^ dL := by
  obtain ⟨cL, hcL⟩ := hL.inO.length_le
  refine ⟨cL * ((Cj + 4) ^ dL + 1), fun n j hj => ?_⟩
  have hv : (encProd encNat encNat (n, j)).length + 1 ≤ (Cj + 4) * (n.size + 1) := by
    simp only [length_encProd, encNat_apply, Nat.size_eq_bits_len]
    nlinarith
  have hvpow := (Nat.pow_le_pow_left hv dL).trans_eq (mul_pow ..)
  refine ⟨hvpow, (hcL (n, j)).trans ?_⟩
  rw [Nat.mul_assoc, Nat.add_one_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add hvpow (Nat.one_le_pow _ _ (Nat.succ_pos _)))

/-- **A symbol of the formula is cheap**: for positions of `O(log n)` bits its cost is
`O(n ^ (d₀ + 1))`, where `d₀` is the degree of reading one symbol of a word. The parts that depend
on the problem cost only a polylogarithm. -/
private theorem exists_symbolCost_le {dL eL : ℕ} (d₀ dS Cj : ℕ) {clauseBits : ℕ → ℕ}
    {pos : ℕ × ℕ → ℕ} {κ B : ℕ → ℕ}
    (hL : ComputableInDegree (locate clauseBits pos κ B) (encProd encNat encNat)
      (encProd encLocatedBit encNat) dL eL) :
    ∃ G, ∀ (x : List Bool) (j : ℕ), j.size ≤ Cj * (x.length.size + 1) →
      symbolCost clauseBits pos κ B dL d₀ dS (x, j) ≤ G * (x.length + 1) ^ (d₀ + 1) := by
  obtain ⟨A, hA⟩ := exists_length_locate_le Cj hL
  obtain ⟨P, hP⟩ := size_pow_le_const_mul dL
  obtain ⟨Q, hQ⟩ := size_pow_le_const_mul (dL * dS)
  refine ⟨(Cj + 4) + (Cj + 4) ^ dL * P + (A * P + 4) ^ d₀ + (3 * A + 4) ^ dS * Q,
    fun x j hjσ => ?_⟩
  set n := x.length with hn
  set σ := n.size + 1 with hσ
  set l := locate clauseBits pos κ B (n, j) with hl
  have hσn : n.size ≤ n := Nat.size_le_self n
  obtain ⟨hvpow, hloc⟩ := hA n j hjσ
  rw [← hσ] at hvpow hloc
  rw [← hl] at hloc
  have hσpow : σ ^ dL ≤ P * (n + 1) := hP n
  have hy : (encProd encBits encNat (x, j)).length ≤ (Cj + 4) * (n + 1) := by
    simp only [length_encProd, encBits_apply, encNat_apply, Nat.size_eq_bits_len, ← hn]
    nlinarith
  simp only [length_encProd, encNat_apply, Nat.size_eq_bits_len] at hloc
  have hq : ((encProd encBits encNat (x, l.2)).length + 1) ^ d₀ ≤
      (A * P + 4) ^ d₀ * (n + 1) ^ d₀ := by
    refine (Nat.pow_le_pow_left (m := (A * P + 4) * (n + 1)) ?_ d₀).trans_eq (mul_pow ..)
    simp only [length_encProd, encBits_apply, encNat_apply, Nat.size_eq_bits_len, ← hn]
    nlinarith [Nat.mul_le_mul_left A hσpow]
  have hd : ((encProd encLocatedBit (encSilentOption encBool) (l.1, x[l.2]?)).length + 1) ^ dS ≤
      (3 * A + 4) ^ dS * Q * (n + 1) := by
    have ho : (encSilentOption encBool x[l.2]?).length ≤ 2 := by
      cases x[l.2]? <;> simp [encSilentOption]
    have h2 : (encProd encLocatedBit (encSilentOption encBool) (l.1, x[l.2]?)).length + 1 ≤
        (3 * A + 4) * σ ^ dL := by
      rw [length_encProd]
      nlinarith [Nat.one_le_pow dL σ (Nat.succ_pos _)]
    exact ((Nat.pow_le_pow_left h2 dS).trans_eq (by rw [mul_pow, ← pow_mul])).trans <|
      (Nat.mul_le_mul_left _ (hQ n)).trans_eq (Nat.mul_assoc ..).symm
  have hv_le : ((encProd encNat encNat (n, j)).length + 1) ^ dL ≤ (Cj + 4) ^ dL * P * (n + 1) :=
    hvpow.trans <| (Nat.mul_le_mul_left _ (hP n)).trans_eq (Nat.mul_assoc ..).symm
  have hW : n + 1 ≤ (n + 1) ^ (d₀ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
  dsimp only [symbolCost]
  rw [← hn, ← hl]
  nlinarith [Nat.mul_le_mul_left (Cj + 4) hW, Nat.mul_le_mul_left ((Cj + 4) ^ dL * P) hW,
    Nat.mul_le_mul_left ((A * P + 4) ^ d₀)
      (Nat.pow_le_pow_right (Nat.add_one_pos n) (Nat.le_add_right d₀ 1)),
    Nat.mul_le_mul_left ((3 * A + 4) ^ dS * Q) hW]

/-- A symbol of the formula is computed from the instance within time and space
`O(n ^ (d₀ + 1))` for every position of the formula's code, if those have `O(log n)` bits. -/
private theorem exists_symbol_inO {d₀ e₀ : ℕ}
    (hread : ComputableInDegree (fun y : List Bool × ℕ => y.1[y.2]?) (encProd encBits encNat)
      (encSilentOption encBool) d₀ e₀)
    {clauseBits : ℕ → ℕ} {pos : ℕ × ℕ → ℕ} {clause : (ℕ × ℕ) × Option Bool → Clause ℕ}
    {κ B : ℕ → ℕ} (hbits : ComputableInPolyTime clauseBits encUnary encUnary)
    (hpos : ComputableInPolyTime pos (encProd encUnary encNat) encNat)
    (hclause : ComputableInPolyTime clause (encProd (encProd encUnary encNat)
      (encSilentOption encBool)) (encClause encNat))
    (hκ : ComputableInPolyTime κ encNat encUnary) (hB : ComputableInPolyTime B encUnary encUnary)
    {Cj : ℕ} (hj : ∀ (x : List Bool) (j : ℕ),
      j ≤ (encCNF (virtualFormula clauseBits pos clause κ B x)).length + 1 →
        j.size ≤ Cj * (x.length.size + 1)) :
    ∃ (TL SL : List Bool × ℕ → ℕ) (G : ℕ),
      ComputableInOWithOutput
        (fun y => symbolAt clause B ((locate clauseBits pos κ B (y.1.length, y.2)).1,
          y.1[(locate clauseBits pos κ B (y.1.length, y.2)).2]?)) (encProd encBits encNat) eSym
        TL SL ∧
      ∀ (x : List Bool) (j : ℕ),
        j ≤ (encCNF (virtualFormula clauseBits pos clause κ B x)).length + 1 →
          TL (x, j) + SL (x, j) ≤ G * (x.length + 1) ^ (d₀ + 1) := by
  obtain ⟨dL, eL, hL⟩ := (polyTime_locate hbits hpos hκ hB).exists_degree
  obtain ⟨dS, eS, hS⟩ := (polyTime_symbolAt hclause hB).exists_degree
  obtain ⟨G, hG⟩ := exists_symbolCost_le d₀ dS Cj hL
  exact ⟨_, _, 2 * G, symbol_inO hread hL hS, fun x j hjx => by
    have := hG x j (hj x j hjx)
    rw [Nat.mul_assoc]
    omega⟩

/-! ### The two uses of the reduction -/

/-- Deciding membership in `L` for the formulas of a reduction to `3SAT` decides the reduced set,
when `L` agrees with satisfiability on formulas of width three. -/
private theorem indicator_eq_indicator_comp {α : Type} {L : Set (CNF ℕ)}
    (hL : ∀ φ : CNF ℕ, (∀ d ∈ φ, d.length ≤ 3) → (φ ∈ L ↔ φ.Satisfiable)) {H : Set α}
    {f : α → CNF ℕ} (hsat : ∀ a, a ∈ H ↔ f a ∈ ThreeSAT) (hthree : ∀ a, ∀ d ∈ f a, d.length = 3) :
    indicator H = indicator L ∘ f := by
  funext a
  have hw : ∀ d ∈ f a, d.length ≤ 3 := fun d hd => (hthree a d hd).le
  rw [Bool.eq_iff_iff, Function.comp_apply, ← indicator_eq_iff.mp rfl a,
    ← indicator_eq_iff.mp rfl (f a), hsat a, hL _ hw]
  exact ⟨And.right, fun hs => ⟨hw, hs⟩⟩

/-- The size of the code of a bit string, times a polylogarithm of it, is at most twice the
length of the bit string, times a polylogarithm of the length. -/
private theorem encBits_mul_log_pow_le (d : ℕ) (a : List Bool) :
    ((encBits a).length + 2) * Nat.log 2 ((encBits a).length + 2) ^ d ≤
      2 * ((a.length + 1) ^ 1 * (a.length.size + 1) ^ d) := by
  have hlog : Nat.log 2 (a.length + 2) ≤ a.length.size + 1 := by
    have := Nat.lt_size_self a.length
    nat_log
  change (a.length + 2) * Nat.log 2 (a.length + 2) ^ d ≤ _
  rw [pow_one, ← Nat.mul_assoc]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hlog d)

/-- **A fast machine for satisfiability gives one for nondeterministic linear time.** `L` is any set
of formulas that agrees with satisfiability on formulas of width three. -/
private theorem NTIME_linear_subset_DTIME_of_mem {L : Set (CNF ℕ)}
    (hL : ∀ φ : CNF ℕ, (∀ d ∈ φ, d.length ≤ 3) → (φ ∈ L ↔ φ.Satisfiable)) {t : ℕ → ℕ}
    {u q C : ℕ} (hq : 0 < q) (hqu : q ≤ u) (ht : ∀ n, t n ^ q ≤ C * (n + 1) ^ u)
    (h : L ∈ DTIME encCNF t) {K : ℕ} (hK : 0 < K) :
    NTIME encBits id ⊆ DTIME encBits fun n => Nat.nthRoot (q * K) ((n + 1) ^ (u * K + 1)) := by
  intro H hH
  obtain ⟨c, d, f, hf, hfa⟩ := exists_cnf_quasilinear_of_mem_NTIME_id hH
  rw [← TISP_self_eq_DTIME] at h ⊢
  have hcomp := (mem_TISP_iff_computableInO.mp h).comp hf
  have hind := indicator_eq_indicator_comp hL (fun a => (hfa a).1) fun a => (hfa a).2.2.2
  obtain ⟨c₀, hc₀⟩ := hf.length_le
  let Λ (n : ℕ) := (n + 1) ^ 1 * (n.size + 1) ^ d
  have hQ : q * K ≠ 0 := (Nat.mul_pos hq hK).ne'
  obtain ⟨C₁, hC₁⟩ := exists_polylog_pow_le 1 d (q * K)
  obtain ⟨D₂, hD₂⟩ := exists_pow_le_of_polylog ht K 1 (3 * c₀ + 3) d
  have hroot {n v D : ℕ} (hv : v ^ (q * K) ≤ D * (n + 1) ^ (u * K + 1)) :
      v ≤ (D + 1) * (Nat.nthRoot (q * K) ((n + 1) ^ (u * K + 1)) + 1) :=
    le_of_pow_le_mul_pow (Nat.pos_of_ne_zero hQ)
      (hv.trans (Nat.mul_le_mul_left _ (Nat.lt_pow_nthRoot_add_one hQ _).le))
  have h1 (a : List Bool) : ((encBits a).length + 2) * Nat.log 2 ((encBits a).length + 2) ^ d ≤
      (2 ^ (q * K) * C₁ + 1) * (Nat.nthRoot (q * K) ((a.length + 1) ^ (u * K + 1)) + 1) := by
    refine hroot ((Nat.pow_le_pow_left (encBits_mul_log_pow_le d a) _).trans ?_)
    rw [mul_pow, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ <| (hC₁ a.length).trans <| Nat.mul_le_mul_left _ <|
      Nat.pow_le_pow_right (Nat.succ_pos _) (by linarith [Nat.mul_le_mul_right K hqu])
  have h2 (a : List Bool) : t (encCNF (f a)).length ≤
      (D₂ + 1) * (Nat.nthRoot (q * K) ((a.length + 1) ^ (u * K + 1)) + 1) := by
    have hM : (encCNF (f a)).length + 1 ≤ (3 * c₀ + 3) * Λ a.length := by
      have hΛ : 1 ≤ Λ a.length :=
        Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.pow_pos (Nat.succ_pos _))
      have h1 := (hc₀ a).trans
        (Nat.mul_le_mul_left c₀ (Nat.succ_le_succ (encBits_mul_log_pow_le d a)))
      dsimp only [Λ] at hΛ ⊢
      nlinarith
    exact hroot (by simpa only [Nat.one_mul] using hD₂ a.length _ hM)
  rw [mem_TISP_iff_computableInO, hind]
  exact (fun hb => hcomp.mono ((2 ^ (q * K) * C₁ + 1) + (D₂ + 1)) hb hb) fun a =>
    (Nat.add_le_add (h1 a) (h2 a)).trans_eq (Nat.add_mul ..).symm

/-- The width `κ` of the numbering of the clauses of the virtual formula and the exponent `B` of its
relabelling are computable in polynomial time. -/
private theorem polyTime_kappa_B (e c K₀ : ℕ) :
    ComputableInPolyTime (fun n : ℕ => max ((n + 1) ^ e).size (n + 2).size + K₀) encNat encUnary ∧
      ComputableInPolyTime (fun k : ℕ => c + 4 * k + 1) encUnary encUnary := by
  refine ⟨?_, by polytime⟩
  have := ComputableInPolyTime.binary_size
  polytime

/-- A bound on a value gives a bound on its successor times a constant. -/
private theorem mul_succ_le_of_le {c' K u n v : ℕ} (h : v ≤ K * (n + 1) ^ u) :
    c' * (v + 1) ≤ c' * (K + 1) * (n + 1) ^ u := by
  rw [Nat.mul_assoc c', Nat.add_one_mul K]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add h (Nat.one_le_pow _ _ (Nat.succ_pos _)))

/-- The numbering of the clauses of the virtual formula has width `κ`, enough for the length of the
instance and for the largest variable of the formula. -/
private theorem pow_add_lt_two_pow (n e K₀ : ℕ) :
    (n + 1) ^ e + n + 2 < 2 ^ (max ((n + 1) ^ e).size (n + 2).size + K₀ + 1) := by
  have h1 : (n + 1) ^ e < 2 ^ (max ((n + 1) ^ e).size (n + 2).size + K₀) :=
    (Nat.lt_size_self _).trans_le
      (Nat.pow_le_pow_right Nat.two_pos ((Nat.le_max_left _ _).trans (Nat.le_add_right _ _)))
  have h2 : n + 2 < 2 ^ (max ((n + 1) ^ e).size (n + 2).size + K₀) :=
    (Nat.lt_size_self _).trans_le
      (Nat.pow_le_pow_right Nat.two_pos ((Nat.le_max_right _ _).trans (Nat.le_add_right _ _)))
  rw [pow_succ]
  omega

/-- The clauses of the virtual formula have three literals, and codes of equal length, once the
variables are moved up by a power of two that exceeds them. -/
private theorem relabelled_formula_facts {Ψ : CNF ℕ} {c κ T : ℕ} (hT : T < 2 ^ (κ + 1))
    (hthree : ∀ d ∈ Ψ, d.length = 3) (hvar : ∀ d ∈ Ψ, ∀ l ∈ d, l.1 < c * T * Nat.log 2 T ^ 3) :
    (∀ d ∈ CNF.relabel (2 ^ (c + 4 * κ + 1) + ·) Ψ, d.length = 3) ∧
      ∀ d ∈ CNF.relabel (2 ^ (c + 4 * κ + 1) + ·) Ψ,
        (encClause encNat d).length = 12 * (c + 4 * κ + 1) + 27 := by
  have hbound := mul_log_pow_lt_two_pow c hT
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact (List.length_map _).trans (hthree d' hd')
  · obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hd
    exact length_encClause_relabel (hthree d' hd') fun l hl =>
      (hvar d' hd' l hl).trans hbound

/-- The time and the space of the machine on the virtual formula, whose length is at most
`N (n + 1) ^ e` up to a polylogarithm, are bounded by powers of the instance's length. -/
private theorem exists_time_space_bounds {t s : ℕ → ℕ} {p q r Ct Cs c' K e m N : ℕ}
    {len : List Bool → ℕ} (ht : ∀ n, t n ^ q ≤ Ct * (n + 1) ^ p)
    (hs : ∀ n, s n ^ q ≤ Cs * (n + 1) ^ r) (hq : 0 < q) (hK : 0 < K) (he0 : 0 < e)
    (he : e = 2 * (q * K) * m)
    (hN : ∀ x : List Bool, len x + 1 ≤ N * ((x.length + 1) ^ e * (x.length.size + 1) ^ 4)) :
    ∃ Kt Ks : ℕ,
      (∀ x : List Bool, c' * (t (len x) + 1) ≤
        c' * (Kt + 1) * (x.length + 1) ^ (2 * (m * (p * K + 1)))) ∧
      ∀ x : List Bool, c' * (s (len x) + 1) ≤
        c' * (Ks + 1) * (x.length + 1) ^ (2 * m * (r * K + 1)) := by
  obtain ⟨Kt, hKt⟩ := exists_le_pow_of_polylog ht hq hK he0
    (u := 2 * (m * (p * K + 1))) (by simp only [he]; ring) N 4
  obtain ⟨Ks, hKs⟩ := exists_le_pow_of_polylog hs hq hK he0
    (u := 2 * m * (r * K + 1)) (by simp only [he]; ring) N 4
  exact ⟨Kt, Ks, fun x => mul_succ_le_of_le (hKt _ _ (hN x)),
    fun x => mul_succ_le_of_le (hKs _ _ (hN x))⟩

/-- A length that is at most `N (n + 1) ^ e` up to a polylogarithm is at most a multiple of the next
power. -/
private theorem exists_length_le_pow_succ {N e : ℕ} {len : List Bool → ℕ}
    (hN : ∀ x : List Bool, len x + 1 ≤ N * ((x.length + 1) ^ e * (x.length.size + 1) ^ 4)) :
    ∃ C, ∀ x : List Bool, len x ≤ C * (x.length + 1) ^ (e + 1) := by
  obtain ⟨C₄, hC₄⟩ := exists_polylog_pow_le e 4 1
  exact ⟨N * C₄, fun x => (Nat.le_succ _).trans <| (hN x).trans <| by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by simpa only [pow_one, Nat.mul_one] using hC₄ x.length)⟩

/-- **The speedup and the simulation of padded nondeterministic time from a fast machine for
satisfiability.** `L` is any set of formulas that agrees with satisfiability on formulas of width
three. The machine for `L` runs on the formula of a nondeterministic problem as a virtual input,
which gives both the speedup, in `Σ₂`-time, and the deterministic run in time and space. -/
private theorem exists_simulations_of_mem {L : Set (CNF ℕ)}
    (hL : ∀ φ : CNF ℕ, (∀ d ∈ φ, d.length ≤ 3) → (φ ∈ L ↔ φ.Satisfiable)) {t s : ℕ → ℕ}
    {p q r Ct Cs : ℕ} (hq : 0 < q) (ht : ∀ n, t n ^ q ≤ Ct * (n + 1) ^ p)
    (hs : ∀ n, s n ^ q ≤ Cs * (n + 1) ^ r) (h : L ∈ TISP encCNF t s) {K : ℕ} (hK : 0 < K) :
    ∃ D, ∀ m, 0 < m → NTIME encBits (fun n => (n + 1) ^ (2 * (q * K) * m)) ⊆
      SigmaTwoTIME encBits
          (fun n => (n + 1) ^ (m * (p * K + 1) + 2 * m * (r * K + 1) + D)) ∩
        TISP encBits (fun n => (n + 1) ^ (2 * (m * (p * K + 1)) + 2 * m * (r * K + 1) + D))
          fun n => (n + 1) ^ (2 * m * (r * K + 1) + D) := by
  obtain ⟨d₀, e₀, hread⟩ := polyTime_read.exists_degree
  obtain ⟨c₁, hrunDet⟩ := mem_TISP_succ_pow_of_virtualRun
  refine ⟨d₀ + 1 + c₁, fun m hm A hA => ?_⟩
  set e := 2 * (q * K) * m with he
  have he0 : 0 < e := by positivity
  obtain ⟨K₀, c, clauseBits, pos, clause, hbits, hpos, hclause, hφ⟩ :=
    exists_local_cnf_of_mem_NTIME hA
  let κ (n : ℕ) := max ((n + 1) ^ e).size (n + 2).size + K₀
  let B (k : ℕ) := c + 4 * k + 1
  let Φ := virtualFormula clauseBits pos clause κ B
  obtain ⟨hκ, hB⟩ := polyTime_kappa_B e c K₀
  have hform (x : List Bool) : (x ∈ A ↔ (Φ x).Satisfiable) ∧ (∀ d ∈ Φ x, d.length = 3) ∧
      (∀ d ∈ Φ x, (encClause encNat d).length = 12 * B (κ x.length) + 27) ∧
      (encCNF (Φ x)).length ≤ (24 * B (κ x.length) + 55) *
        (c * ((x.length + 1) ^ e + x.length + 2) *
          Nat.log 2 ((x.length + 1) ^ e + x.length + 2) ^ 3) := by
    obtain ⟨hsat, hthree, hcount, hvar⟩ := hφ x
    obtain ⟨h3, hcode⟩ := relabelled_formula_facts (c := c) (pow_add_lt_two_pow x.length e K₀)
      hthree hvar
    refine ⟨hsat.trans (CNF.satisfiable_relabel (add_right_injective _) _).symm, h3, hcode, ?_⟩
    have hcode' : ∀ d ∈ Φ x, (encClause encNat d).length = 12 * B (κ x.length) + 27 := hcode
    change (encList (encClause encNat) (Φ x)).length ≤ _
    rw [length_encList_of_forall _ _ hcode',
      show (Φ x).length = 2 ^ clauseBits (κ x.length) by simp [Φ, virtualFormula, CNF.relabel],
      show 2 * (12 * B (κ x.length) + 27) + 1 = 24 * B (κ x.length) + 55 by omega, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by simpa using hcount)
  obtain ⟨N, hN⟩ :=
    exists_length_le he0 c K₀ (fun x => (encCNF (Φ x)).length) fun x => (hform x).2.2.2
  obtain ⟨TL, SL, G, hlook, hcost⟩ := exists_symbol_inO hread hbits hpos hclause hκ hB
    fun x j hjx =>
      size_le_of_le_polylog (hjx.trans (Nat.add_le_add_right ((Nat.le_succ _).trans (hN x)) 1))
  obtain ⟨c', ⟨k, State, hfin, M, hM⟩, -⟩ := mem_TISP_iff_computableInO.mp h
  obtain ⟨Kt, Ks, hT, hS⟩ := exists_time_space_bounds (c' := c') (m := m)
    (len := fun x => (encCNF (Φ x)).length) ht hs hq hK he0 he hN
  obtain ⟨C₄, hpoly⟩ := exists_length_le_pow_succ hN
  have hcost' (x : List Bool) (j : ℕ) (hjx : j ≤ (encCNF (Φ x)).length + 1) :
      TL (x, j) + SL (x, j) ≤ G * (x.length + 1) ^ (d₀ + 1 + c₁) :=
    (hcost x j hjx).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)))
  have hMΦ (x : List Bool) : M.ComputesInTimeAndSpace (encCNF (Φ x)) [indicator L (Φ x)]
      (c' * (t (encCNF (Φ x)).length + 1)) (c' * (s (encCNF (Φ x)).length + 1)) := by
    simpa only [encBool_apply] using hM (Φ x)
  have hsym (x : List Bool) (j : ℕ) (_ : j ≤ (encCNF (Φ x)).length + 1) :=
    symbolAt_locate (hform x).2.2.1 j
  rw [show A = {x | indicator L (Φ x) = true} from Set.ext fun x =>
    ((hform x).1.trans (hL _ fun d hd => ((hform x).2.1 d hd).le).symm).trans
      (indicator_eq_iff.mp rfl (Φ x))]
  exact ⟨mem_SigmaTwoTIME_succ_pow_of_virtualRun (M := M) (ι := fun x => encCNF (Φ x)) hMΦ hlook
      hsym hcost' hpoly hT hS,
    hrunDet (M := M) (ι := fun x => encCNF (Φ x)) hMΦ hlook hsym (by omega) hcost' hpoly hT hS⟩

/-! ### The lower bounds -/

/-- **Time–space lower bound for sets of formulas.** Let `L` agree with satisfiability on formulas
of width three, and let `t(n) ^ q ≤ C (n + 1) ^ p` and `s(n) ^ q ≤ C (n + 1) ^ r` with
`p + 2 * r < 2 * q` and `p * (p + 2 * r) < 2 * q ^ 2`. Then `L` is not decided by a deterministic
multitape machine in time `O(t)` and work space `O(s)`, where `n` is the length of the code of the
formula. -/
public theorem notMem_TISP_of_mem_iff_satisfiable {L : Set (CNF ℕ)}
    (hL : ∀ φ : CNF ℕ, (∀ d ∈ φ, d.length ≤ 3) → (φ ∈ L ↔ φ.Satisfiable)) {t s : ℕ → ℕ}
    {p r q C : ℕ} (ht : ∀ n, t n ^ q ≤ C * (n + 1) ^ p) (hs : ∀ n, s n ^ q ≤ C * (n + 1) ^ r)
    (hlin : p + 2 * r < 2 * q) (hquad : p * (p + 2 * r) < 2 * q ^ 2) :
    L ∉ TISP encCNF t s := by
  have hq : 0 < q := by omega
  intro h
  let u := max p q
  have hgap : u * (p + 2 * r) + 1 ≤ 2 * q ^ 2 := by
    rcases le_total p q with h' | h' <;> simp only [u, h', max_eq_right, max_eq_left] <;> nlinarith
  let K := 3 * u + p + 2 * r + 4
  have hgap' : (u * K + 1) * ((p * K + 1) + 2 * (r * K + 1)) < 2 * (q * K) ^ 2 := by
    have h1 := Nat.mul_le_mul_right (K ^ 2) hgap
    have h2 : K * (3 * u + p + 2 * r) + 3 < K ^ 2 := by dsimp only [K]; nlinarith
    nlinarith
  have hdet := NTIME_linear_subset_DTIME_of_mem hL hq (le_max_right p q)
    (fun n => (ht n).trans
      (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left p q))))
    (TISP_subset_DTIME h) (by omega : 0 < K)
  obtain ⟨D, hsimul⟩ := exists_simulations_of_mem hL hq ht hs h (by omega : 0 < K)
  exact NTIME_id_not_subset_DTIME_of_speedup (u := u * K + 1) (q := q * K) (C := 1)
    (fun n => by
      simpa only [Nat.one_mul] using (Nat.le_nthRoot_iff (by positivity : q * K ≠ 0)).1 le_rfl)
    ((Nat.mul_le_mul_right K (le_max_right p q)).trans (Nat.le_succ _)) hgap'
    (fun m hm => (Set.subset_inter_iff.1 (hsimul m hm)).1) hdet

/-- **Time–space lower bound for `SAT`** ([Arora and Barak, Theorem 5.13][AroraBarak07], for all
rational exponents with `p + 2 * r < 2 * q` and `p * (p + 2 * r) < 2 * q ^ 2`): `SAT` is not decided
by a deterministic multitape machine in time `O(n ^ (p / q))` and work space `O(n ^ (r / q))`, where
`n` is the length of the code of the formula. The rational exponents are expressed as inequalities
between natural powers. -/
public theorem SAT_notMem_TISP {t s : ℕ → ℕ} {p r q C : ℕ}
    (ht : ∀ n, t n ^ q ≤ C * (n + 1) ^ p) (hs : ∀ n, s n ^ q ≤ C * (n + 1) ^ r)
    (hlin : p + 2 * r < 2 * q) (hquad : p * (p + 2 * r) < 2 * q ^ 2) :
    SAT ∉ TISP encCNF t s :=
  notMem_TISP_of_mem_iff_satisfiable (fun _ _ => mem_SAT) ht hs hlin hquad

/-- **Time–space lower bound for `3SAT`**: `Cslib.Complexity.SAT_notMem_TISP` for formulas of
width three. -/
public theorem ThreeSAT_notMem_TISP {t s : ℕ → ℕ} {p r q C : ℕ}
    (ht : ∀ n, t n ^ q ≤ C * (n + 1) ^ p) (hs : ∀ n, s n ^ q ≤ C * (n + 1) ^ r)
    (hlin : p + 2 * r < 2 * q) (hquad : p * (p + 2 * r) < 2 * q ^ 2) :
    ThreeSAT ∉ TISP encCNF t s :=
  notMem_TISP_of_mem_iff_satisfiable (L := ThreeSAT) (fun _ h => ⟨And.right, fun hs => ⟨h, hs⟩⟩) ht
    hs hlin hquad

/-- **Time–space lower bound for `SAT` with real exponents**: for `0 ≤ β`, `α + 2 * β < 2` and
`α * (α + 2 * β) < 2`, `SAT` is not decided by a deterministic multitape machine in time `O(n ^ α)`
and work space `O(n ^ β)`. -/
public theorem SAT_notMem_TISP_rpow {α β : ℝ} (hβ : 0 ≤ β) (hlin : α + 2 * β < 2)
    (hquad : α * (α + 2 * β) < 2) :
    SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ α⌋₊) (fun n => ⌊(n : ℝ) ^ β⌋₊) := by
  obtain ⟨t, s, p, r, q, ht, hs, -, hlin', hquad', hsub⟩ :=
    exists_nat_bounds_of_rpow hβ hlin hquad
  exact fun h => SAT_notMem_TISP ht hs hlin' hquad' (hsub _ h)

/-! ### Up to the golden ratio -/

/-- The arithmetic of the last step of the argument up to the golden ratio: with the simulation
exponents `x` and `y`, the padding `M = 3 * J + 2 * x` and the padded degree `m`, a counter that is
long enough, and a simulation of deterministic time `N * x` and space `N` of nondeterministic time
below the padded degree. -/
private theorem golden_arith {p q x y J D N m : ℕ} (hx : 0 < x)
    (hxy : y * (p * J + 1) < x * (q * J)) (hm : y * (D + x) + D * x + x + 1 ≤ m)
    (hNx : N * x ≤ 2 * m * (p * (3 * J + 2 * x) + 3) + D + x)
    (hNx' : 2 * m * (p * (3 * J + 2 * x) + 3) + D < N * x) (hJ : 2 ≤ J) (hp : 1 ≤ p) :
    4 * m + D ≤ N ∧ N * y < 2 * (q * (3 * J + 2 * x)) * m := by
  set M := 3 * J + 2 * x with hM
  have hδ : p * y + 1 ≤ q * x := Nat.lt_of_mul_lt_mul_right (a := J) (by nlinarith)
  have hδM : p * M * y + 3 * y + 3 + 2 * x ≤ q * M * x := by
    have : y * (p * J) + y + 1 ≤ x * (q * J) := by nlinarith
    nlinarith [hM, Nat.mul_le_mul_left (2 * x) hδ]
  have hpM : 2 * x + 6 ≤ p * M := by nlinarith [hM]
  refine ⟨Nat.le_of_mul_le_mul_right (by nlinarith) hx,
    Nat.lt_of_mul_lt_mul_right (a := x) (by nlinarith [Nat.mul_le_mul_right y hNx])⟩

/-- A step towards [Arora and Barak, Remark 5.14][AroraBarak07], not that remark, which also covers
machines with random access and has a space exponent that tends to `1`. **The bound up to the golden
ratio for sets of formulas.** Let `L` agree with satisfiability on formulas of width three, and let
`p ^ 2 < p * q + q ^ 2`, that is, `p / q` below the golden ratio (this forces `q > 0`). There is
`Q > 0` such that `L` is not decided by a deterministic multitape machine in time `O(n ^ (p / q))`
and work space `O(n ^ (1 / Q))`, where `n` is the length of the code of the formula. This applies to
`SAT` and to `3SAT`. For `SAT` on a sequential input tape this is not a frontier bound:
[Williams][Williams2006] (§1.5, footnote 1) reports `T · S = Ω(n ^ 2 / polylog n)` for it on
multitape machines, by Santhanam's reduction from palindromes; that is neither proved here nor
checked for `encCNF`. -/
public theorem exists_notMem_TISP_of_mem_iff_satisfiable_of_sq_lt {L : Set (CNF ℕ)}
    (hL : ∀ φ : CNF ℕ, (∀ d ∈ φ, d.length ≤ 3) → (φ ∈ L ↔ φ.Satisfiable)) {p q : ℕ}
    (hgap : p ^ 2 < p * q + q ^ 2) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ {t s : ℕ → ℕ} {Ct Cs : ℕ}, (∀ n, t n ^ q ≤ Ct * (n + 1) ^ p) →
      (∀ n, s n ^ Q ≤ Cs * (n + 1)) → L ∉ TISP encCNF t s := by
  have hq : 0 < q := Nat.pos_of_ne_zero fun h => by simp [h] at hgap
  wlog hqp : q ≤ p generalizing p
  · obtain ⟨Q, hQ, h⟩ := this (p := q) (by nlinarith) le_rfl
    exact ⟨Q, hQ, fun ht hs => h (fun n => (ht n).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)))) hs⟩
  set J := 2 * p + 2 with hJ
  have hgapJ : (p * J + 1) ^ 2 < (p * J + 1) * (q * J) + (q * J) ^ 2 := by
    have : J ^ 2 = 2 * p * J + 2 * J := by dsimp only [J]; ring
    nlinarith [hJ, Nat.mul_le_mul_right (J ^ 2) (show p ^ 2 + 1 ≤ p * q + q ^ 2 by omega)]
  obtain ⟨x, y, hx, hy, hxy, hsim⟩ := exists_TISP_succ_pow_subset_NTIME_succ_pow hgapJ
  set M := 3 * J + 2 * x
  refine ⟨q * M, by positivity, fun {t s Ct Cs} ht hs h => ?_⟩
  have hdet :=
    NTIME_linear_subset_DTIME_of_mem hL hq hqp ht (TISP_subset_DTIME h) (K := J) (by positivity)
  have hsimN := hsim (C := 1) (fun m => by
    simpa only [Nat.one_mul] using (Nat.le_nthRoot_iff (by positivity : q * J ≠ 0)).1 le_rfl) hdet
  obtain ⟨D, hsimul⟩ := exists_simulations_of_mem (p := p * M) (q := q * M) (r := 1)
    (Ct := Ct ^ M) (Cs := Cs) hL (by positivity)
    (fun n => by
      rw [pow_mul, pow_mul, ← mul_pow]
      exact Nat.pow_le_pow_left (ht n) M)
    (fun n => by simpa only [pow_one] using hs n) h (K := 1) Nat.one_pos
  set m := y * (D + x) + D * x + x + 1
  set K₀ := 2 * m * (p * M + 3) + D
  set N := K₀ / x + 1
  have hNx' : K₀ < N * x := by
    dsimp only [N]
    nlinarith [Nat.div_add_mod K₀ x, Nat.mod_lt K₀ hx]
  obtain ⟨hcount, hNy⟩ := golden_arith (m := m) (N := N) hx hxy le_rfl
    (show N * x ≤ K₀ + x by dsimp only [N]; nlinarith [Nat.div_mul_le_self K₀ x])
    hNx' (by omega) (hq.trans_le hqp)
  obtain ⟨A, hA, hA'⟩ := Set.exists_of_ssubset <|
    NTIME_succ_pow_ssubset_NTIME_succ_pow (Nat.mul_pos (Nat.succ_pos _) hy)
      (by rwa [Nat.mul_one] : N * y < 2 * (q * M * 1) * m)
  refine hA' (hsimN N encBits <| TISP_mono
    (fun n => Nat.pow_le_pow_right (Nat.succ_pos n) (by
      linarith [hNx', show 2 * (m * (p * M * 1 + 1)) + 2 * m * (1 * 1 + 1) + D = K₀ by
        dsimp only [K₀]; ring]))
    (fun n => Nat.pow_le_pow_right (Nat.succ_pos n) (by omega))
    ((Set.subset_inter_iff.1 (hsimul m (Nat.succ_pos _))).2 hA))

/-- Rational exponents for a real exponent below the golden ratio: there are `p` and `q > 0` with
`p ^ 2 < p * q + q ^ 2` and `c ≤ p / q`. -/
private theorem exists_nat_exponents_of_lt_goldenRatio {c : ℝ} (hc : c < Real.goldenRatio) :
    ∃ p q : ℕ, 0 < q ∧ p ^ 2 < p * q + q ^ 2 ∧ c ≤ (p : ℝ) / q := by
  obtain ⟨p, q, hq, hlo, hhi⟩ := exists_nat_div_nat_btwn Real.goldenRatio_pos hc
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  refine ⟨p, q, hq, ?_, hlo.le⟩
  have hpq : (p : ℝ) < Real.goldenRatio * q := (div_lt_iff₀ hq0).mp hhi
  exact_mod_cast (by
    nlinarith [Real.goldenRatio_sq,
      mul_pos (sub_pos.mpr hpq) (show (0 : ℝ) < Real.goldenRatio * q + p - q by
        nlinarith [Real.one_lt_goldenRatio])] : (p : ℝ) ^ 2 < p * q + q ^ 2)

/-- A step towards [Arora and Barak, Remark 5.14][AroraBarak07]: its first assertion for the
multitape machines here, **for every real `c < φ` there is `d > 0` such that `SAT` is not decided by
a deterministic multitape machine in time `O(n ^ c)` and work space `O(n ^ d)`**. The remark states
this for machines with random access to their tapes too, and adds that `d` approaches `1` from below
as `c` approaches `1` from above; neither is proved here. On a sequential input tape the bound is
not a frontier bound: [Williams][Williams2006] (§1.5, footnote 1) reports
`T · S = Ω(n ^ 2 / polylog n)` for `SAT` on multitape machines, by Santhanam's reduction from
palindromes; that is neither proved here nor checked for `encCNF`. -/
public theorem exists_SAT_notMem_TISP_rpow_of_lt_goldenRatio {c : ℝ} (hc : c < Real.goldenRatio) :
    ∃ d : ℝ, 0 < d ∧
      SAT ∉ TISP encCNF (fun n => ⌊(n : ℝ) ^ c⌋₊) (fun n => ⌊(n : ℝ) ^ d⌋₊) := by
  obtain ⟨p, q, hq, hgap, hcp⟩ := exists_nat_exponents_of_lt_goldenRatio hc
  obtain ⟨Q, hQ, hmain⟩ := exists_notMem_TISP_of_mem_iff_satisfiable_of_sq_lt (L := SAT)
    (fun _ _ => mem_SAT) hgap
  refine ⟨1 / Q, by positivity, hmain (Ct := 1) (Cs := 1) (fun n => ?_) fun n => ?_⟩
  · rw [Nat.one_mul]
    exact floor_rpow_pow_le_succ_pow ((le_div_iff₀ (Nat.cast_pos.mpr hq)).mp hcp) n
  · rw [Nat.one_mul]
    simpa only [pow_one] using floor_rpow_pow_le_succ_pow (α := 1 / (Q : ℝ)) (p := 1) (q := Q)
      (by rw [Nat.cast_one, one_div_mul_cancel (Nat.cast_ne_zero.mpr hQ.ne')]) n

end Cslib.Complexity
