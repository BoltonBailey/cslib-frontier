/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Zip
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Linear Algebra over `ZMod p`

Executable pivot-reduced basis maintenance over `ZMod p` (with modulus `p` encoded in binary
`encNat`, vectors as `List ℕ` in `encList encNat`, and pivot rows as `PivotRow` records with unary
pivot indices `index` and binary row entries `row`), together with exact
`Submodule.span (ZMod p)` equivalence and `ComputableInPolyTime` certificates.

A pivot-reduced basis `B : PivotBasis` (`List PivotRow`) of length-`N` vectors modulo a prime `p`
maintains entries strictly below `p`, unit diagonal `row[index] = 1`, and zero entries at all
earlier pivots. Reducing a length-`N` candidate vector `v` against a valid pivot basis `B`
(`IsPivotBasis p N B`) with `0 < p` preserves the coset modulo `spanOfBasis p N B` and zeroes every
pivot coordinate; hence `v` lies in the span if and only if its reduction is the zero vector.
When `p` is prime, inserting a non-zero reduced vector normalized by `BinaryGcd.modInv` preserves
the pivot-basis invariant, updates the span by adjoining `toZModVec p N v`, keeps all entries `< p`
(avoiding coefficient blowup), and strictly grows the basis length up to at most `N`.

## Main definitions

* `Cslib.Complexity.ZModLinAlg.PivotRow`, `Cslib.Complexity.ZModLinAlg.PivotBasis`:
  pivot-reduced basis rows (`index` and `row`) and basis lists `List PivotRow`.
* `Cslib.Complexity.ZModLinAlg.encZModVec`, `Cslib.Complexity.ZModLinAlg.encPivotRow`,
  `Cslib.Complexity.ZModLinAlg.encPivotBasis`, `Cslib.Complexity.ZModLinAlg.encPivotBasisVec`:
  encodings for binary-entry vectors, pivot rows, pivot-reduced bases, and `(p, B, v)` triples.
* `Cslib.Complexity.ZModLinAlg.modVec`, `subScaledMod`, `reduceVec`, `firstNonzero`, `scaleMod`,
  `insertBasis`, `inSpanBool`, `vecMulMod`, `vecSumMod`, `vecListInsert`.
* `Cslib.Complexity.ZModLinAlg.toZModVec`, `spanOfBasis`, `IsPivotBasis`.

## Main results

* `Cslib.Complexity.ZModLinAlg.inSpanBool_eq_true_iff`: exact `ZMod p`-span membership decision for
  `0 < p`, a valid pivot basis (`IsPivotBasis p N B`), and a length-`N` vector.
* `Cslib.Complexity.ZModLinAlg.isPivotBasis_insertBasis`,
  `Cslib.Complexity.ZModLinAlg.spanOfBasis_insertBasis`: pivot-basis preservation and span update
  for a prime modulus `p` and length-`N` vector.
* `Cslib.Complexity.ZModLinAlg.IsPivotBasis.length_le`: every pivot basis of dimension `N` has at
  most `N` rows.
* `Cslib.Complexity.ZModLinAlg.computableInPolyTime_reduceVec`,
  `Cslib.Complexity.ZModLinAlg.computableInPolyTime_insertBasis`,
  `Cslib.Complexity.ZModLinAlg.computableInPolyTime_inSpanBool`,
  `Cslib.Complexity.ZModLinAlg.computableInPolyTime_vecListInsert`: polynomial-time Turing machine
  certificates.
-/

public section

namespace Cslib.Complexity.ZModLinAlg

open Turing.MultiTapeTM

/-! ### Core executable `ZMod p` vector and basis operations -/

/-- A row of a pivot-reduced basis over `ZMod p`, pairing its pivot coordinate `index` with its
normalized coordinate vector `row`. -/
structure PivotRow where
  /-- The distinguished pivot coordinate index (encoded in unary). -/
  index : ℕ
  /-- The normalized row vector over `ZMod p` (encoded with binary entries). -/
  row : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- A pivot-reduced basis over `ZMod p` represented as a list of `PivotRow`s. -/
abbrev PivotBasis := List PivotRow

/-- Encoding of a `ZMod p` vector (`List ℕ` as a framed list of binary `encNat` entries). -/
abbrev encZModVec : List ℕ ↪ List Bool := encList encNat

/-- Encoding of a `PivotRow`: framed unary `index` followed by framed binary-entry `row`
(`encZModVec`), matching the exact bit layout of `encPair encUnary encZModVec`. -/
enc_structure encPivotRow : PivotRow where
  index : encUnary,
  row : encZModVec

/-- Encoding of a pivot-reduced basis as a framed list of `encPivotRow` entries (unary pivot
indices and binary row entries). -/
abbrev encPivotBasis : PivotBasis ↪ List Bool :=
  encList encPivotRow

/-- Encoding of a `((p, B), v)` input triple: framed pair of binary modulus `encNat` and framed
pivot basis `encPivotBasis`, followed by framed binary-entry vector `encZModVec`. -/
abbrev encPivotBasisVec : ((ℕ × PivotBasis) × List ℕ) ↪ List Bool :=
  encPair (encPair encNat encPivotBasis) encZModVec

/-- Reduce every coordinate of a vector modulo `p`. -/
@[expose] def modVec (p : ℕ) (v : List ℕ) : List ℕ :=
  v.map (· % p)

/-- Subtract `c` times `row` from `v` coordinatewise modulo `p`, keeping entries in `[0, p)`. -/
@[expose] def subScaledMod (p c : ℕ) (v row : List ℕ) : List ℕ :=
  (v.zip row).map fun ab => (ab.1 + (p - (c * ab.2) % p)) % p

/-- Reduce a vector `v` against a pivot basis `B` modulo `p`. -/
@[expose] def reduceVec (p : ℕ) (B : PivotBasis) (v : List ℕ) : List ℕ :=
  B.foldl (fun cur pr => subScaledMod p (cur.getD pr.index 0) cur pr.row) (modVec p v)

/-- Index of the first nonzero coordinate of `v`, or `none` if all entries vanish. -/
@[expose] def firstNonzero (v : List ℕ) : Option ℕ :=
  (v.zipIdx.find? fun x => x.1 != 0).map Prod.snd

/-- Scale every coordinate of `v` by `c` modulo `p`. -/
@[expose] def scaleMod (p c : ℕ) (v : List ℕ) : List ℕ :=
  v.map fun x => (c * x) % p

/-- Reduce `v` against `B` modulo `p`; if nonzero at first pivot `piv`, normalize the residual by
`BinaryGcd.modInv` and append it as a new `PivotRow`. Preserves `IsPivotBasis p N` and adjoins
`toZModVec p N v` to the span when `p` is prime, `IsPivotBasis p N B`, and `v.length = N`. -/
@[expose] def insertBasis (p : ℕ) (B : PivotBasis) (v : List ℕ) : PivotBasis :=
  let r := reduceVec p B v
  match firstNonzero r with
  | none => B
  | some piv =>
    let inv := BinaryGcd.modInv (r.getD piv 0) p
    B ++ [⟨piv, scaleMod p inv r⟩]

/-- Test whether reducing `v` against `B` modulo `p` yields the all-zero vector. When `0 < p`,
`IsPivotBasis p N B`, and `v.length = N`, this decides membership of `toZModVec p N v` in
`spanOfBasis p N B` (`inSpanBool_eq_true_iff`). -/
@[expose] def inSpanBool (p : ℕ) (B : PivotBasis) (v : List ℕ) : Bool :=
  (firstNonzero (reduceVec p B v)).isNone

/-- Coordinatewise (Hadamard / Schur) product of two vectors modulo `p`. -/
@[expose] def vecMulMod (p : ℕ) (u v : List ℕ) : List ℕ :=
  (u.zip v).map fun ab => (ab.1 * ab.2) % p

/-- Sum of coordinates of a vector modulo `p`. -/
@[expose] def vecSumMod (p : ℕ) (v : List ℕ) : ℕ :=
  v.sum % p

/-- Insert a list of candidate vectors sequentially into a pivot basis modulo `p`. -/
@[expose] def vecListInsert (p : ℕ) (B : PivotBasis) (vs : List (List ℕ)) : PivotBasis :=
  vs.foldl (insertBasis p) B

/-! ### Algebraic semantics over `ZMod p` -/

/-- Interpret a `List ℕ` as a vector in `Fin N → ZMod p` by zero-padding out-of-range indices. -/
def toZModVec (p N : ℕ) (v : List ℕ) : Fin N → ZMod p :=
  fun i => (v.getD i.val 0 : ZMod p)

/-- Evaluation of `toZModVec` at a coordinate `i : Fin N`. -/
@[simp]
lemma toZModVec_apply (p N : ℕ) (v : List ℕ) (i : Fin N) :
    toZModVec p N v i = (v.getD i.val 0 : ZMod p) := by rfl

/-- The `ZMod p`-submodule of `Fin N → ZMod p` spanned by the rows of `B`. -/
@[expose] def spanOfBasis (p N : ℕ) (B : PivotBasis) : Submodule (ZMod p) (Fin N → ZMod p) :=
  Submodule.span (ZMod p) { w | ∃ pr ∈ B, w = toZModVec p N pr.row }

/-- Structural invariant for a pivot-reduced basis `B` of dimension `N` over `ZMod p`:
each row has length `N`, entries `< p`, unit pivot `row[index] = 1`, and later rows vanish at
all earlier pivots (with pairwise distinct pivots). -/
@[expose] def IsPivotBasis (p N : ℕ) (B : PivotBasis) : Prop :=
  (∀ pr ∈ B, pr.index < N ∧ pr.row.length = N ∧ (∀ x ∈ pr.row, x < p) ∧
    pr.row.getD pr.index 0 = 1) ∧
  B.Pairwise (fun pr₁ pr₂ => pr₁.index ≠ pr₂.index ∧ pr₂.row.getD pr₁.index 0 = 0)

/-! ### Elementary length, range, and `getD` lemmas -/

lemma modVec_length (p : ℕ) (v : List ℕ) : (modVec p v).length = v.length := by
  simp [modVec]

lemma modVec_getD (p : ℕ) (v : List ℕ) (i : ℕ) :
    (modVec p v).getD i 0 = v.getD i 0 % p := by
  by_cases hi : i < v.length
  · simp [modVec, hi]
  · have hi' : ¬ i < (modVec p v).length := by simpa [modVec_length] using hi
    simp [Nat.le_of_not_lt hi, Nat.le_of_not_lt hi']

lemma modVec_mem_lt {p : ℕ} (hp : 0 < p) (v : List ℕ) {x : ℕ} (hx : x ∈ modVec p v) :
    x < p := by
  rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
  exact Nat.mod_lt a hp

lemma modVec_zero (v : List ℕ) : modVec 0 v = v := by
  simp [modVec]

lemma subScaledMod_length (p c : ℕ) (v row : List ℕ) :
    (subScaledMod p c v row).length = min v.length row.length := by
  simp [subScaledMod]

lemma subScaledMod_getD {p c : ℕ} {v row : List ℕ} {i : ℕ}
    (hv : i < v.length) (hr : i < row.length) :
    (subScaledMod p c v row).getD i 0 =
      (v.getD i 0 + (p - (c * row.getD i 0) % p)) % p := by
  simp [subScaledMod, hv, hr]

lemma subScaledMod_mem_lt {p : ℕ} (hp : 0 < p) (c : ℕ) (v row : List ℕ)
    {x : ℕ} (hx : x ∈ subScaledMod p c v row) : x < p := by
  rcases List.mem_map.mp hx with ⟨ab, _, rfl⟩
  exact Nat.mod_lt _ hp

lemma subScaledMod_zero_mem (c : ℕ) (v row : List ℕ)
    {x : ℕ} (hx : x ∈ subScaledMod 0 c v row) : x ∈ v := by
  rcases List.mem_map.mp hx with ⟨⟨a, b⟩, hab, rfl⟩
  simpa using (List.of_mem_zip hab).1

lemma scaleMod_length (p c : ℕ) (v : List ℕ) : (scaleMod p c v).length = v.length := by
  simp [scaleMod]

lemma scaleMod_getD (p c : ℕ) (v : List ℕ) (i : ℕ) :
    (scaleMod p c v).getD i 0 = (c * v.getD i 0) % p := by
  by_cases hi : i < v.length
  · simp [scaleMod, hi]
  · have hi' : ¬ i < (scaleMod p c v).length := by simpa [scaleMod_length] using hi
    simp [Nat.le_of_not_lt hi, Nat.le_of_not_lt hi']

lemma scaleMod_mem_lt {p : ℕ} (hp : 0 < p) (c : ℕ) (v : List ℕ)
    {x : ℕ} (hx : x ∈ scaleMod p c v) : x < p := by
  rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
  exact Nat.mod_lt _ hp

lemma vecMulMod_length (p : ℕ) (u v : List ℕ) :
    (vecMulMod p u v).length = min u.length v.length := by
  simp [vecMulMod]

lemma vecMulMod_getD {p : ℕ} {u v : List ℕ} {i : ℕ}
    (hu : i < u.length) (hv : i < v.length) :
    (vecMulMod p u v).getD i 0 = (u.getD i 0 * v.getD i 0) % p := by
  simp [vecMulMod, hu, hv]

lemma vecSumMod_lt {p : ℕ} (hp : 0 < p) (v : List ℕ) : vecSumMod p v < p :=
  Nat.mod_lt _ hp

private lemma foldl_reduce_length_le (p : ℕ) (B : PivotBasis) (cur : List ℕ) :
    (B.foldl (fun c pr => subScaledMod p (c.getD pr.index 0) c pr.row) cur).length ≤
      cur.length := by
  induction B generalizing cur with
  | nil => exact le_rfl
  | cons pr B ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (by simp [subScaledMod_length])

private lemma foldl_reduce_length_eq {p N : ℕ} (B : PivotBasis)
    (hB : ∀ pr ∈ B, pr.row.length = N) (cur : List ℕ) (hcur : cur.length = N) :
    (B.foldl (fun c pr => subScaledMod p (c.getD pr.index 0) c pr.row) cur).length = N := by
  induction B generalizing cur with
  | nil => exact hcur
  | cons pr B ih =>
    simp only [List.foldl_cons]
    refine ih (fun q hq => hB q (List.mem_cons_of_mem _ hq)) _ ?_
    rw [subScaledMod_length, hcur, hB pr (List.mem_cons_self ..), min_self]

lemma reduceVec_length_le (p : ℕ) (B : PivotBasis) (v : List ℕ) :
    (reduceVec p B v).length ≤ v.length :=
  (foldl_reduce_length_le p B (modVec p v)).trans (by rw [modVec_length])

lemma reduceVec_length {p N : ℕ} {B : PivotBasis} {v : List ℕ}
    (hB : ∀ pr ∈ B, pr.row.length = N) (hv : v.length = N) :
    (reduceVec p B v).length = N :=
  foldl_reduce_length_eq B hB (modVec p v) (by rw [modVec_length, hv])

private lemma foldl_reduce_mem_lt {p : ℕ} (hp : 0 < p) (B : PivotBasis) (cur : List ℕ)
    (hcur : ∀ x ∈ cur, x < p) :
    ∀ x ∈ B.foldl (fun c pr => subScaledMod p (c.getD pr.index 0) c pr.row) cur, x < p := by
  induction B generalizing cur with
  | nil => exact hcur
  | cons pr B ih =>
    simp only [List.foldl_cons]
    exact ih _ (fun x hx => subScaledMod_mem_lt hp _ _ _ hx)

lemma reduceVec_mem_lt {p : ℕ} (hp : 0 < p) (B : PivotBasis) (v : List ℕ) :
    ∀ x ∈ reduceVec p B v, x < p :=
  foldl_reduce_mem_lt hp B (modVec p v) (fun _ hx => modVec_mem_lt hp v hx)

private lemma foldl_reduce_zero_mem (B : PivotBasis) (cur : List ℕ) :
    ∀ x ∈ B.foldl (fun c pr => subScaledMod 0 (c.getD pr.index 0) c pr.row) cur, x ∈ cur := by
  induction B generalizing cur with
  | nil => intro _ hx; exact hx
  | cons pr B ih =>
    intro x hx
    simp only [List.foldl_cons] at hx
    exact subScaledMod_zero_mem _ _ _ (ih _ x hx)

/-! ### Semantics of `firstNonzero` -/

lemma firstNonzero_eq_none_iff (v : List ℕ) :
    firstNonzero v = none ↔ ∀ x ∈ v, x = 0 := by
  unfold firstNonzero
  simp only [Option.map_eq_none_iff, List.find?_eq_none, bne_iff_ne, ne_eq, Decidable.not_not]
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hmem : (v[i], i) ∈ v.zipIdx := by
      have hi' : i < v.zipIdx.length := by simpa [List.length_zipIdx] using hi
      simpa [List.getElem_zipIdx] using List.getElem_mem hi'
    exact h (v[i], i) hmem
  · intro h p hp
    rcases p with ⟨x, i⟩
    obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hp
    simp only [List.length_zipIdx] at hj
    simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hjeq
    exact h x (hjeq.1 ▸ List.getElem_mem hj)

lemma of_firstNonzero_eq_some {v : List ℕ} {piv : ℕ}
    (h : firstNonzero v = some piv) :
    piv < v.length ∧ v.getD piv 0 ≠ 0 := by
  unfold firstNonzero at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨x, idx⟩, hfind, rfl⟩
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred := List.find?_some hfind
  simp only [bne_iff_ne, ne_eq] at hpred
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
  simp only [List.length_zipIdx] at hj
  simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hjeq
  rcases hjeq with ⟨hx, rfl⟩
  refine ⟨hj, ?_⟩
  rw [List.getD_eq_getElem _ _ hj, hx]
  exact hpred

/-! ### Exact `ZMod p` linear-algebraic bridge -/

lemma toZModVec_modVec (p N : ℕ) (v : List ℕ) :
    toZModVec p N (modVec p v) = toZModVec p N v := by
  ext i
  simp only [toZModVec_apply, modVec_getD, ZMod.natCast_mod]

lemma toZModVec_subScaledMod {p N : ℕ} (hp : 0 < p) (c : ℕ) {v row : List ℕ}
    (hv : v.length = N) (hr : row.length = N) :
    toZModVec p N (subScaledMod p c v row) =
      toZModVec p N v - (c : ZMod p) • toZModVec p N row := by
  ext i
  have hvi : i.val < v.length := hv ▸ i.isLt
  have hri : i.val < row.length := hr ▸ i.isLt
  simp only [toZModVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    subScaledMod_getD hvi hri]
  have hle : (c * row.getD i.val 0) % p ≤ p := (Nat.mod_lt _ hp).le
  rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub hle, ZMod.natCast_self, ZMod.natCast_mod,
    Nat.cast_mul]
  ring

lemma toZModVec_scaleMod (p N c : ℕ) (v : List ℕ) :
    toZModVec p N (scaleMod p c v) = (c : ZMod p) • toZModVec p N v := by
  ext i
  simp only [toZModVec_apply, Pi.smul_apply, smul_eq_mul, scaleMod_getD, ZMod.natCast_mod,
    Nat.cast_mul]

lemma toZModVec_vecMulMod (p N : ℕ) {u v : List ℕ} (hu : u.length = N) (hv : v.length = N) :
    toZModVec p N (vecMulMod p u v) = toZModVec p N u * toZModVec p N v := by
  ext i
  have hui : i.val < u.length := hu ▸ i.isLt
  have hvi : i.val < v.length := hv ▸ i.isLt
  simp only [toZModVec_apply, Pi.mul_apply, vecMulMod_getD hui hvi, ZMod.natCast_mod, Nat.cast_mul]

lemma toZModVec_sum (p N : ℕ) {v : List ℕ} (hv : v.length = N) :
    (vecSumMod p v : ZMod p) = ∑ i : Fin N, toZModVec p N v i := by
  simp only [vecSumMod, ZMod.natCast_mod, toZModVec_apply]
  subst hv
  induction v with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, Nat.cast_add, ih, List.length_cons, Fin.sum_univ_succ]
    simp

lemma spanOfBasis_nil (p N : ℕ) : spanOfBasis p N [] = ⊥ := by
  simp [spanOfBasis]

lemma spanOfBasis_cons (p N : ℕ) (pr : PivotRow) (B : PivotBasis) :
    spanOfBasis p N (pr :: B) =
      Submodule.span (ZMod p) {toZModVec p N pr.row} ⊔ spanOfBasis p N B := by
  unfold spanOfBasis
  rw [← Submodule.span_union]
  congr 1
  ext w
  simp [eq_comm]

lemma spanOfBasis_append (p N : ℕ) (B₁ B₂ : PivotBasis) :
    spanOfBasis p N (B₁ ++ B₂) = spanOfBasis p N B₁ ⊔ spanOfBasis p N B₂ := by
  unfold spanOfBasis
  rw [← Submodule.span_union]
  congr 1
  ext w
  simp [or_and_right, exists_or]

lemma mem_spanOfBasis_of_mem {p N : ℕ} {B : PivotBasis} {pr : PivotRow} (hpr : pr ∈ B) :
    toZModVec p N pr.row ∈ spanOfBasis p N B :=
  Submodule.subset_span ⟨pr, hpr, rfl⟩

lemma spanOfBasis_mono {p N : ℕ} {B₁ B₂ : PivotBasis} (h : ∀ pr ∈ B₁, pr ∈ B₂) :
    spanOfBasis p N B₁ ≤ spanOfBasis p N B₂ :=
  Submodule.span_mono fun _ ⟨pr, hpr, hw⟩ => ⟨pr, h pr hpr, hw⟩

private lemma foldl_reduce_sub_mem_span {p N : ℕ} (hp : 0 < p) (B : PivotBasis)
    (hB : ∀ pr ∈ B, pr.row.length = N) (cur : List ℕ) (hcur : cur.length = N) :
    toZModVec p N (B.foldl (fun c pr => subScaledMod p (c.getD pr.index 0) c pr.row) cur) -
      toZModVec p N cur ∈ spanOfBasis p N B := by
  induction B generalizing cur with
  | nil => simp [spanOfBasis_nil]
  | cons pr B ih =>
    simp only [List.foldl_cons]
    have hpr_len : pr.row.length = N := hB pr (List.mem_cons_self ..)
    have hB' : ∀ q ∈ B, q.row.length = N := fun q hq => hB q (List.mem_cons_of_mem _ hq)
    set cur₁ := subScaledMod p (cur.getD pr.index 0) cur pr.row
    have hcur₁_len : cur₁.length = N := by
      rw [subScaledMod_length, hcur, hpr_len, min_self]
    have h1 := ih hB' cur₁ hcur₁_len
    have h1' : toZModVec p N (B.foldl (fun c q => subScaledMod p (c.getD q.index 0) c q.row) cur₁) -
        toZModVec p N cur₁ ∈ spanOfBasis p N (pr :: B) :=
      spanOfBasis_mono (fun _ hq => List.mem_cons_of_mem _ hq) h1
    have hstep : toZModVec p N cur₁ - toZModVec p N cur ∈ spanOfBasis p N (pr :: B) := by
      rw [toZModVec_subScaledMod hp _ hcur hpr_len]
      have hmem : toZModVec p N pr.row ∈ spanOfBasis p N (pr :: B) :=
        mem_spanOfBasis_of_mem (List.mem_cons_self ..)
      have hneg : -((cur.getD pr.index 0 : ZMod p) • toZModVec p N pr.row) ∈
          spanOfBasis p N (pr :: B) :=
        Submodule.neg_mem _ (Submodule.smul_mem _ _ hmem)
      simpa only [sub_sub_cancel_left] using hneg
    have hsum := Submodule.add_mem _ h1' hstep
    simpa only [sub_add_sub_cancel] using hsum

/-- Reducing `v` against `B` leaves its coset modulo `spanOfBasis p N B` unchanged. -/
theorem reduceVec_sub_mem_span {p N : ℕ} (hp : 0 < p) {B : PivotBasis} {v : List ℕ}
    (hB : ∀ pr ∈ B, pr.row.length = N) (hv : v.length = N) :
    toZModVec p N (reduceVec p B v) - toZModVec p N v ∈ spanOfBasis p N B := by
  have h := foldl_reduce_sub_mem_span hp B hB (modVec p v) (by rw [modVec_length, hv])
  simpa only [reduceVec, toZModVec_modVec] using h

private lemma foldl_reduce_preserves_zero {p N : ℕ} (hp : 0 < p) (B : PivotBasis)
    (hB : ∀ pr ∈ B, pr.row.length = N) (idx : ℕ) (hidx : idx < N)
    (hzero : ∀ pr ∈ B, pr.row.getD idx 0 = 0)
    (cur : List ℕ) (hcur : cur.length = N) (hcur_lt : ∀ x ∈ cur, x < p)
    (hcur0 : cur.getD idx 0 = 0) :
    (B.foldl (fun c pr => subScaledMod p (c.getD pr.index 0) c pr.row) cur).getD idx 0 = 0 := by
  induction B generalizing cur with
  | nil => exact hcur0
  | cons pr B ih =>
    simp only [List.foldl_cons]
    have hpr_len : pr.row.length = N := hB pr (List.mem_cons_self ..)
    have hcur₁_len : (subScaledMod p (cur.getD pr.index 0) cur pr.row).length = N := by
      rw [subScaledMod_length, hcur, hpr_len, min_self]
    have hcur₁_0 : (subScaledMod p (cur.getD pr.index 0) cur pr.row).getD idx 0 = 0 := by
      rw [subScaledMod_getD (hcur ▸ hidx) (hpr_len ▸ hidx), hcur0,
        hzero pr (List.mem_cons_self ..)]
      simp
    exact ih (fun q hq => hB q (List.mem_cons_of_mem _ hq))
      (fun q hq => hzero q (List.mem_cons_of_mem _ hq)) _ hcur₁_len
      (fun _ hx => subScaledMod_mem_lt hp _ _ _ hx) hcur₁_0

private lemma foldl_reduce_pivots_zero {p N : ℕ} (hp : 0 < p) (B : PivotBasis)
    (hB : IsPivotBasis p N B) (cur : List ℕ) (hcur : cur.length = N)
    (hcur_lt : ∀ x ∈ cur, x < p) :
    ∀ pr ∈ B,
      (B.foldl (fun c q => subScaledMod p (c.getD q.index 0) c q.row) cur).getD pr.index 0 = 0 := by
  induction B generalizing cur with
  | nil => intro _ h; cases h
  | cons pr B ih =>
    simp only [List.foldl_cons]
    rcases hB with ⟨hmem, hpair⟩
    rw [List.pairwise_cons] at hpair
    obtain ⟨hrel, hpairB⟩ := hpair
    have hpr := hmem pr (List.mem_cons_self ..)
    have hB_piv : IsPivotBasis p N B := ⟨fun q hq => hmem q (List.mem_cons_of_mem _ hq), hpairB⟩
    set cur₁ := subScaledMod p (cur.getD pr.index 0) cur pr.row
    have hcur₁_len : cur₁.length = N := by
      rw [subScaledMod_length, hcur, hpr.2.1, min_self]
    have hcur₁_lt : ∀ x ∈ cur₁, x < p := fun _ hx => subScaledMod_mem_lt hp _ _ _ hx
    have hcur₁_piv : cur₁.getD pr.index 0 = 0 := by
      rw [subScaledMod_getD (hcur ▸ hpr.1) (hpr.2.1 ▸ hpr.1), hpr.2.2.2, mul_one]
      have hlt : cur.getD pr.index 0 < p := by
        rw [List.getD_eq_getElem _ _ (hcur ▸ hpr.1)]
        exact hcur_lt _ (List.getElem_mem _)
      rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le hlt.le, Nat.mod_self]
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hqB
    · exact foldl_reduce_preserves_zero hp B (fun r hr => (hB_piv.1 r hr).2.1)
        q.index hpr.1 (fun r hr => (hrel r hr).2) cur₁ hcur₁_len hcur₁_lt hcur₁_piv
    · exact ih hB_piv cur₁ hcur₁_len hcur₁_lt q hqB

/-- After reducing `v` against a pivot basis `B`, every pivot coordinate of `B` is zero. -/
theorem reduceVec_pivot_zero {p N : ℕ} (hp : 0 < p) {B : PivotBasis} {v : List ℕ}
    (hB : IsPivotBasis p N B) (hv : v.length = N) :
    ∀ pr ∈ B, (reduceVec p B v).getD pr.index 0 = 0 :=
  foldl_reduce_pivots_zero hp B hB (modVec p v) (by rw [modVec_length, hv])
    (fun _ hx => modVec_mem_lt hp v hx)

/-- Any vector in `spanOfBasis p N B` vanishing at all pivot coordinates of a pivot basis `B`
is identically zero. -/
theorem eq_zero_of_mem_spanOfBasis_of_pivots_zero {p N : ℕ} {B : PivotBasis}
    (hB : IsPivotBasis p N B) {u : Fin N → ZMod p}
    (hu : u ∈ spanOfBasis p N B)
    (hpiv : ∀ pr ∈ B, ∀ h : pr.index < N, u ⟨pr.index, h⟩ = 0) : u = 0 := by
  induction B generalizing u with
  | nil =>
    rw [spanOfBasis_nil, Submodule.mem_bot] at hu
    exact hu
  | cons pr B ih =>
    rcases hB with ⟨hmem, hpair⟩
    rw [List.pairwise_cons] at hpair
    obtain ⟨hrel, hpairB⟩ := hpair
    have hpr := hmem pr (List.mem_cons_self ..)
    have hB_piv : IsPivotBasis p N B :=
      ⟨fun q hq => hmem q (List.mem_cons_of_mem _ hq), hpairB⟩
    rw [spanOfBasis_cons, Submodule.mem_sup] at hu
    rcases hu with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rw [Submodule.mem_span_singleton] at hw₁
    rcases hw₁ with ⟨c, rfl⟩
    have hw₂_zero : w₂ ⟨pr.index, hpr.1⟩ = 0 := by
      let ker : Submodule (ZMod p) (Fin N → ZMod p) :=
        LinearMap.ker (LinearMap.proj (R := ZMod p) ⟨pr.index, hpr.1⟩)
      have hsub : spanOfBasis p N B ≤ ker := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨q, hq, rfl⟩
        change toZModVec p N q.row ⟨pr.index, hpr.1⟩ = 0
        simp only [toZModVec_apply, (hrel q hq).2, Nat.cast_zero]
      exact hsub hw₂
    have hsum0 : (c • toZModVec p N pr.row + w₂) ⟨pr.index, hpr.1⟩ = 0 :=
      hpiv pr (List.mem_cons_self ..) hpr.1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₂_zero, add_zero,
      toZModVec_apply, hpr.2.2.2, Nat.cast_one, mul_one] at hsum0
    subst hsum0
    simp only [zero_smul, zero_add] at hpiv ⊢
    exact ih hB_piv hw₂ (fun q hq h => hpiv q (List.mem_cons_of_mem _ hq) h)

/-- For `0 < p`, a valid pivot basis `B` of dimension `N` (`IsPivotBasis p N B`), and a length-`N`
vector `v`, `inSpanBool p B v = true` holds iff `toZModVec p N v ∈ spanOfBasis p N B`. -/
theorem inSpanBool_eq_true_iff {p N : ℕ} (hp : 0 < p) {B : PivotBasis} {v : List ℕ}
    (hB : IsPivotBasis p N B) (hv : v.length = N) :
    inSpanBool p B v = true ↔ toZModVec p N v ∈ spanOfBasis p N B := by
  unfold inSpanBool
  rw [Option.isNone_iff_eq_none, firstNonzero_eq_none_iff]
  have hBlen : ∀ pr ∈ B, pr.row.length = N := fun pr hpr => (hB.1 pr hpr).2.1
  have hsub := reduceVec_sub_mem_span hp hBlen hv
  have hrlen := reduceVec_length (p := p) hBlen hv
  constructor
  · intro hall
    have hr0 : toZModVec p N (reduceVec p B v) = 0 := by
      ext i
      have hi : i.val < (reduceVec p B v).length := hrlen ▸ i.isLt
      simp only [toZModVec_apply, Pi.zero_apply, List.getD_eq_getElem _ _ hi]
      rw [hall _ (List.getElem_mem hi), Nat.cast_zero]
    rw [hr0, zero_sub, Submodule.neg_mem_iff] at hsub
    exact hsub
  · intro hvmem
    have hrmem : toZModVec p N (reduceVec p B v) ∈ spanOfBasis p N B := by
      have := Submodule.add_mem _ hsub hvmem
      simpa only [sub_add_cancel] using this
    have hpiv : ∀ pr ∈ B, ∀ h : pr.index < N,
        toZModVec p N (reduceVec p B v) ⟨pr.index, h⟩ = 0 := by
      intro pr hpr _
      simp only [toZModVec_apply, reduceVec_pivot_zero hp hB hv pr hpr, Nat.cast_zero]
    have hr0 := eq_zero_of_mem_spanOfBasis_of_pivots_zero hB hrmem hpiv
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have hiN : i < N := hrlen ▸ hi
    have hcast : (((reduceVec p B v)[i] : ℕ) : ZMod p) = 0 := by
      have := congrFun hr0 ⟨i, hiN⟩
      simpa only [toZModVec_apply, Pi.zero_apply, List.getD_eq_getElem _ _ hi] using this
    have hlt : (reduceVec p B v)[i] < p := reduceVec_mem_lt hp B v _ (List.getElem_mem hi)
    have hval := congrArg ZMod.val hcast
    have : NeZero p := ⟨hp.ne'⟩
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    exact hval

private lemma coprime_reduceVec_firstNonzero {p : ℕ} (hp : p.Prime) {B : PivotBasis} {v : List ℕ}
    {piv : ℕ} (hfn : firstNonzero (reduceVec p B v) = some piv) :
    Nat.Coprime ((reduceVec p B v).getD piv 0) p := by
  obtain ⟨hpiv_lt_r, hpiv_ne0⟩ := of_firstNonzero_eq_some hfn
  have hrpiv_lt : (reduceVec p B v).getD piv 0 < p := by
    rw [List.getD_eq_getElem _ _ hpiv_lt_r]
    exact reduceVec_mem_lt hp.pos B v _ (List.getElem_mem hpiv_lt_r)
  exact ((hp.coprime_iff_not_dvd).mpr
    (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hpiv_ne0) hrpiv_lt)).symm

/-- Inserting a length-`N` vector into a pivot basis over a prime modulus `p` preserves
`IsPivotBasis p N`. -/
theorem isPivotBasis_insertBasis {p N : ℕ} (hp : p.Prime) {B : PivotBasis} {v : List ℕ}
    (hB : IsPivotBasis p N B) (hv : v.length = N) :
    IsPivotBasis p N (insertBasis p B v) := by
  unfold insertBasis
  dsimp only
  set r := reduceVec p B v
  cases hfn : firstNonzero r with
  | none => exact hB
  | some piv =>
    have hBlen : ∀ pr ∈ B, pr.row.length = N := fun pr hpr => (hB.1 pr hpr).2.1
    have hrlen : r.length = N := reduceVec_length (p := p) hBlen hv
    obtain ⟨hpiv_lt_r, hpiv_ne0⟩ := of_firstNonzero_eq_some hfn
    have hpiv_lt : piv < N := hrlen ▸ hpiv_lt_r
    have hcop : Nat.Coprime (r.getD piv 0) p := coprime_reduceVec_firstNonzero hp hfn
    set inv := BinaryGcd.modInv (r.getD piv 0) p
    set newRow := scaleMod p inv r
    have hinv_mul : (inv * r.getD piv 0) % p = 1 := by
      have hmod : inv * r.getD piv 0 ≡ 1 [MOD p] := by
        rw [Nat.mul_comm]
        exact BinaryGcd.mul_modInv_modEq_one hp.pos hcop
      rw [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt] at hmod
      exact hmod
    have hnew_entry : piv < N ∧ newRow.length = N ∧
        (∀ x ∈ newRow, x < p) ∧ newRow.getD piv 0 = 1 := by
      refine ⟨hpiv_lt, by rw [scaleMod_length, hrlen],
        fun _ hx => scaleMod_mem_lt hp.pos inv r hx, ?_⟩
      rw [scaleMod_getD, hinv_mul]
    refine ⟨?_, ?_⟩
    · intro pr hpr
      rcases List.mem_append.mp hpr with hprB | hprS
      · exact hB.1 pr hprB
      · rw [List.mem_singleton] at hprS
        subst hprS
        exact hnew_entry
    · rw [List.pairwise_append]
      refine ⟨hB.2, List.pairwise_singleton _ _, ?_⟩
      intro pr₁ hpr₁ pr₂ hpr₂
      rw [List.mem_singleton] at hpr₂
      subst hpr₂
      have hzero : r.getD pr₁.index 0 = 0 := reduceVec_pivot_zero hp.pos hB hv pr₁ hpr₁
      refine ⟨fun heq => hpiv_ne0 (by simpa [heq] using hzero), ?_⟩
      rw [scaleMod_getD, hzero, mul_zero, Nat.zero_mod]

/-- Inserting a length-`N` vector `v` into a valid pivot basis `B` modulo a prime `p` replaces the
span by `spanOfBasis p N B ⊔ span {toZModVec p N v}`. -/
theorem spanOfBasis_insertBasis {p N : ℕ} (hp : p.Prime) {B : PivotBasis} {v : List ℕ}
    (hB : IsPivotBasis p N B) (hv : v.length = N) :
    spanOfBasis p N (insertBasis p B v) =
      spanOfBasis p N B ⊔ Submodule.span (ZMod p) {toZModVec p N v} := by
  unfold insertBasis
  dsimp only
  set r := reduceVec p B v
  have hBlen : ∀ pr ∈ B, pr.row.length = N := fun pr hpr => (hB.1 pr hpr).2.1
  have hsub := reduceVec_sub_mem_span hp.pos hBlen hv
  cases hfn : firstNonzero r with
  | none =>
    have hin : toZModVec p N v ∈ spanOfBasis p N B := by
      refine (inSpanBool_eq_true_iff hp.pos hB hv).mp ?_
      simp [inSpanBool, r, hfn]
    symm
    exact sup_eq_left.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hin))
  | some piv =>
    have hcop : Nat.Coprime (r.getD piv 0) p := coprime_reduceVec_firstNonzero hp hfn
    have hmul1 :
        ((r.getD piv 0 : ZMod p) * (BinaryGcd.modInv (r.getD piv 0) p : ZMod p)) = 1 := by
      have hmod := BinaryGcd.mul_modInv_modEq_one hp.pos hcop
      have := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod
      simpa only [Nat.cast_mul, Nat.cast_one] using this
    rw [spanOfBasis_append, spanOfBasis_cons, spanOfBasis_nil, sup_bot_eq]
    apply le_antisymm
    · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
      rintro _ rfl
      rw [toZModVec_scaleMod]
      refine Submodule.smul_mem _ _ ?_
      have hv_in : toZModVec p N v ∈
          spanOfBasis p N B ⊔ Submodule.span (ZMod p) {toZModVec p N v} :=
        Submodule.mem_sup_right (Submodule.subset_span rfl)
      have hsub_in : toZModVec p N r - toZModVec p N v ∈
          spanOfBasis p N B ⊔ Submodule.span (ZMod p) {toZModVec p N v} :=
        Submodule.mem_sup_left hsub
      simpa only [sub_add_cancel] using Submodule.add_mem _ hsub_in hv_in
    · refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
      rintro _ rfl
      have hnew_in : (BinaryGcd.modInv (r.getD piv 0) p : ZMod p) • toZModVec p N r ∈
          spanOfBasis p N B ⊔ Submodule.span (ZMod p)
            {toZModVec p N (scaleMod p (BinaryGcd.modInv (r.getD piv 0) p) r)} := by
        rw [← toZModVec_scaleMod]
        exact Submodule.mem_sup_right (Submodule.subset_span rfl)
      have hr_in : toZModVec p N r ∈
          spanOfBasis p N B ⊔ Submodule.span (ZMod p)
            {toZModVec p N (scaleMod p (BinaryGcd.modInv (r.getD piv 0) p) r)} := by
        have := Submodule.smul_mem _ (r.getD piv 0 : ZMod p) hnew_in
        rwa [smul_smul, hmul1, one_smul] at this
      have hsub_in : toZModVec p N r - toZModVec p N v ∈
          spanOfBasis p N B ⊔ Submodule.span (ZMod p)
            {toZModVec p N (scaleMod p (BinaryGcd.modInv (r.getD piv 0) p) r)} :=
        Submodule.mem_sup_left hsub
      exact SetLike.mem_coe.mpr
        (by simpa only [sub_sub_cancel] using Submodule.sub_mem _ hr_in hsub_in)

/-- A pivot basis of dimension `N` has at most `N` rows (since all pivot indices are distinct
elements of `Fin N`). -/
theorem IsPivotBasis.length_le {p N : ℕ} {B : PivotBasis} (hB : IsPivotBasis p N B) :
    B.length ≤ N := by
  have hnodup : (B.map PivotRow.index).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact hB.2.imp fun h => h.1
  have hsub : (B.map PivotRow.index).toFinset ⊆ Finset.range N := by
    intro i hi
    rw [List.mem_toFinset, List.mem_map] at hi
    rcases hi with ⟨pr, hpr, rfl⟩
    exact Finset.mem_range.mpr (hB.1 pr hpr).1
  calc B.length = (B.map PivotRow.index).length := (List.length_map _).symm
    _ = (B.map PivotRow.index).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ (Finset.range N).card := Finset.card_le_card hsub
    _ = N := Finset.card_range N

/-- Encoded bit-length bound for any valid pivot basis of dimension `N` modulo `p`. -/
theorem IsPivotBasis.enc_length_le {p N : ℕ} {B : PivotBasis} (hB : IsPivotBasis p N B) :
    (encPivotBasis B).length ≤
      N * (2 * (2 * N + 1 + N * (2 * (encNat p).length + 1)) + 1) := by
  have helem : ∀ pr ∈ B,
      (encPivotRow pr).length ≤
        2 * N + 1 + N * (2 * (encNat p).length + 1) := by
    intro pr hpr
    obtain ⟨hpiv, hlen, hlt, _⟩ := hB.1 pr hpr
    have hrow : (encZModVec pr.row).length ≤ N * (2 * (encNat p).length + 1) := by
      have h1 := length_encList_le encNat pr.row (b := (encNat p).length) (fun x hx => by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hlt x hx).le)
      simpa [hlen] using h1
    simp only [encPivotRow_apply, length_encPair, encUnary_apply, List.length_replicate]
    omega
  exact (length_encList_le encPivotRow B helem).trans
    (Nat.mul_le_mul_right _ hB.length_le)

lemma length_le_insertBasis (p : ℕ) (B : PivotBasis) (v : List ℕ) :
    B.length ≤ (insertBasis p B v).length := by
  unfold insertBasis
  dsimp only
  cases firstNonzero (reduceVec p B v) <;> simp

lemma insertBasis_eq_self_iff {p N : ℕ} (hp : 0 < p) {B : PivotBasis} {v : List ℕ}
    (hB : IsPivotBasis p N B) (hv : v.length = N) :
    insertBasis p B v = B ↔ toZModVec p N v ∈ spanOfBasis p N B := by
  rw [← inSpanBool_eq_true_iff hp hB hv]
  unfold insertBasis inSpanBool
  dsimp only
  cases hfn : firstNonzero (reduceVec p B v) with
  | none => simp
  | some piv =>
    simp only [Option.isNone_some, Bool.false_eq_true, iff_false]
    intro heq
    have := congrArg List.length heq
    simp at this

lemma insertBasis_length_eq_iff {p N : ℕ} (hp : 0 < p) {B : PivotBasis} {v : List ℕ}
    (hB : IsPivotBasis p N B) (hv : v.length = N) :
    (insertBasis p B v).length = B.length ↔ toZModVec p N v ∈ spanOfBasis p N B := by
  rw [← inSpanBool_eq_true_iff hp hB hv]
  unfold insertBasis inSpanBool
  dsimp only
  cases firstNonzero (reduceVec p B v) <;> simp

lemma isPivotBasis_vecListInsert {p N : ℕ} (hp : p.Prime) {B : PivotBasis}
    {vs : List (List ℕ)} (hB : IsPivotBasis p N B) (hvs : ∀ v ∈ vs, v.length = N) :
    IsPivotBasis p N (vecListInsert p B vs) := by
  unfold vecListInsert
  induction vs generalizing B with
  | nil => exact hB
  | cons v vs ih =>
    simp only [List.foldl_cons]
    exact ih (isPivotBasis_insertBasis hp hB (hvs v (List.mem_cons_self ..)))
      (fun u hu => hvs u (List.mem_cons_of_mem _ hu))

lemma spanOfBasis_vecListInsert {p N : ℕ} (hp : p.Prime) {B : PivotBasis}
    {vs : List (List ℕ)} (hB : IsPivotBasis p N B) (hvs : ∀ v ∈ vs, v.length = N) :
    spanOfBasis p N (vecListInsert p B vs) =
      spanOfBasis p N B ⊔ Submodule.span (ZMod p) { w | ∃ v ∈ vs, w = toZModVec p N v } := by
  unfold vecListInsert
  induction vs generalizing B with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldl_cons]
    have hv := hvs v (List.mem_cons_self ..)
    have hvs' : ∀ u ∈ vs, u.length = N := fun u hu => hvs u (List.mem_cons_of_mem _ hu)
    rw [ih (isPivotBasis_insertBasis hp hB hv) hvs', spanOfBasis_insertBasis hp hB hv,
      sup_assoc, ← Submodule.span_union]
    congr 2
    ext w
    simp [eq_comm]

lemma length_le_vecListInsert (p : ℕ) (B : PivotBasis) (vs : List (List ℕ)) :
    B.length ≤ (vecListInsert p B vs).length := by
  unfold vecListInsert
  induction vs generalizing B with
  | nil => exact le_rfl
  | cons v vs ih =>
    simp only [List.foldl_cons]
    exact (length_le_insertBasis p B v).trans (ih _)

lemma vecListInsert_length_eq_iff {p N : ℕ} (hp : p.Prime) {B : PivotBasis}
    {vs : List (List ℕ)} (hB : IsPivotBasis p N B) (hvs : ∀ v ∈ vs, v.length = N) :
    (vecListInsert p B vs).length = B.length ↔
      ∀ v ∈ vs, toZModVec p N v ∈ spanOfBasis p N B := by
  unfold vecListInsert
  induction vs generalizing B with
  | nil => simp
  | cons v vs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    have hv := hvs v (List.mem_cons_self ..)
    have hvs' : ∀ u ∈ vs, u.length = N := fun u hu => hvs u (List.mem_cons_of_mem _ hu)
    have h1 := length_le_insertBasis p B v
    have h2 := length_le_vecListInsert p (insertBasis p B v) vs
    unfold vecListInsert at h2
    constructor
    · intro heq
      have hB1 : (insertBasis p B v).length = B.length := by omega
      have hvin := (insertBasis_length_eq_iff hp.pos hB hv).mp hB1
      have hBeq : insertBasis p B v = B := (insertBasis_eq_self_iff hp.pos hB hv).mpr hvin
      rw [hBeq] at heq
      exact ⟨hvin, (ih hB hvs').mp heq⟩
    · rintro ⟨hvin, hrest⟩
      have hBeq : insertBasis p B v = B := (insertBasis_eq_self_iff hp.pos hB hv).mpr hvin
      rw [hBeq]
      exact (ih hB hvs').mpr hrest

lemma vecListInsert_eq_self {p N : ℕ} (hp : 0 < p) {B : PivotBasis} (hB : IsPivotBasis p N B)
    {vs : List (List ℕ)}
    (hvs : ∀ v ∈ vs, v.length = N ∧ toZModVec p N v ∈ spanOfBasis p N B) :
    vecListInsert p B vs = B := by
  unfold vecListInsert
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.foldl_cons]
    have hv := hvs v (List.mem_cons_self ..)
    rw [(insertBasis_eq_self_iff hp hB hv.1).mpr hv.2]
    exact ih (fun u hu => hvs u (List.mem_cons_of_mem _ hu))

/-! ### Polynomial-time certificates -/

open ComputableInPolyTime

/-- Computing `modVec p v` is polynomial-time on binary `p` and binary-entry vectors `v`. -/
@[fun_prop]
theorem computableInPolyTime_modVec :
    ComputableInPolyTime (fun x : ℕ × List ℕ => modVec x.1 x.2)
      (encPair encNat encZModVec) encZModVec := by
  unfold modVec
  exact mapWithInput (snd _ _)
    (binary_mod' (snd (encPair encNat encZModVec) encNat)
      (fst (encPair encNat encZModVec) encNat).fst')

/-- Computing `subScaledMod p c v row` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_subScaledMod :
    ComputableInPolyTime (fun x : ((ℕ × ℕ) × List ℕ) × List ℕ =>
        subScaledMod x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encPair (encPair (encPair encNat encNat) encZModVec) encZModVec) encZModVec := by
  unfold subScaledMod
  have hzip : ComputableInPolyTime
      (fun x : ((ℕ × ℕ) × List ℕ) × List ℕ => x.1.2.zip x.2)
      (encPair (encPair (encPair encNat encNat) encZModVec) encZModVec)
      (encList (encPair encNat encNat)) :=
    (zip encNat encNat).comp ((fst _ _).snd'.prod (snd _ _))
  refine mapWithInput hzip ?_
  have hp : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.1.1)
      (encPair (encPair (encPair (encPair encNat encNat) encZModVec) encZModVec)
        (encPair encNat encNat)) encNat := (fst _ _).fst'.fst'.fst'
  have hc : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.1.2)
      (encPair (encPair (encPair (encPair encNat encNat) encZModVec) encZModVec)
        (encPair encNat encNat)) encNat := (fst _ _).fst'.fst'.snd'
  have ha : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × (ℕ × ℕ) => q.2.1)
      (encPair (encPair (encPair (encPair encNat encNat) encZModVec) encZModVec)
        (encPair encNat encNat)) encNat := (snd _ _).fst'
  have hb : ComputableInPolyTime
      (fun q : (((ℕ × ℕ) × List ℕ) × List ℕ) × (ℕ × ℕ) => q.2.2)
      (encPair (encPair (encPair (encPair encNat encNat) encZModVec) encZModVec)
        (encPair encNat encNat)) encNat := (snd _ _).snd'
  exact binary_mod' (binary_add' ha (binary_sub' hp (binary_mod' (binary_mul' hc hb) hp))) hp

/-- Reducing a vector `v` against a pivot basis `B` modulo `p` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_reduceVec :
    ComputableInPolyTime (fun x : (ℕ × PivotBasis) × List ℕ => reduceVec x.1.1 x.1.2 x.2)
      encPivotBasisVec encZModVec := by
  unfold reduceVec
  have hstep : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × PivotRow =>
        subScaledMod q.1.1 (q.1.2.getD q.2.index 0) q.1.2 q.2.row)
      (encPair (encPair encNat encZModVec) encPivotRow) encZModVec := by
    have hp := (fst (encPair encNat encZModVec) encPivotRow).fst'
    have hcur := (fst (encPair encNat encZModVec) encPivotRow).snd'
    have hpiv := encPivotRow_index_polyTime (snd (encPair encNat encZModVec) encPivotRow)
    have hrow := encPivotRow_row_polyTime (snd (encPair encNat encZModVec) encPivotRow)
    have hc := listGetDWithInput hcur hpiv 0
    exact computableInPolyTime_subScaledMod.comp (((hp.prod hc).prod hcur).prod hrow)
  refine foldlWith (encIn := encPivotBasisVec) (encA := encPivotRow)
    (encB := encZModVec) (encL := encPivotBasis) (encP := encNat)
    (par := fun x => x.1.1) (list := fun x => x.1.2) (init := fun x => modVec x.1.1 x.2)
    (step := fun p cur pr => subScaledMod p (cur.getD pr.index 0) cur pr.row)
    (fst _ _).fst' (fst _ _).snd'
    (computableInPolyTime_modVec.comp ((fst _ _).fst'.prod (snd _ _)))
    hstep
    (B := fun x => (encPivotBasisVec x).length * (2 * (encPivotBasisVec x).length + 1))
    (PolyBounded.self.mul (((PolyBounded.const 2).mul .self).add (.const 1))) ?_
  intro x i _
  rcases x with ⟨⟨p, B⟩, v⟩
  set cur := ((B.take i).foldl (fun c pr => subScaledMod p (c.getD pr.index 0) c pr.row)
    (modVec p v))
  have hlen : cur.length ≤ (encPivotBasisVec ((p, B), v)).length := by
    have h1 : cur.length ≤ v.length :=
      (foldl_reduce_length_le p (B.take i) (modVec p v)).trans (by rw [modVec_length])
    have h2 : v.length ≤ (encZModVec v).length := SizedListEncoding.length_le (encA := encNat) v
    have h3 : (encZModVec v).length ≤ (encPivotBasisVec ((p, B), v)).length :=
      length_le_encPair_right (encPair encNat encPivotBasis) encZModVec ((p, B), v)
    exact h1.trans (h2.trans h3)
  have helem : ∀ a ∈ cur, (encNat a).length ≤ (encPivotBasisVec ((p, B), v)).length := by
    intro a ha
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · have hav : a ∈ v := by
        have := foldl_reduce_zero_mem (B.take i) (modVec 0 v) a ha
        simpa [modVec_zero] using this
      exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encZModVec) v a hav).trans
        (length_le_encPair_right (encPair encNat encPivotBasis) encZModVec ((0, B), v))
    · have hlt : a < p :=
        foldl_reduce_mem_lt hp (B.take i) (modVec p v) (fun _ h => modVec_mem_lt hp v h) a ha
      have hs : (encNat a).length ≤ (encNat p).length := by
        simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hlt.le
      exact hs.trans ((length_le_encPair_left encNat encPivotBasis (p, B)).trans
        (length_le_encPair_left (encPair encNat encPivotBasis) encZModVec ((p, B), v)))
  exact (length_encList_le encNat cur helem).trans (Nat.mul_le_mul_right _ hlen)

/-- Finding the first nonzero coordinate of a binary-entry vector is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_firstNonzero :
    ComputableInPolyTime firstNonzero encZModVec (encOption encUnary) := by
  unfold firstNonzero
  have hfind : ComputableInPolyTime
      (fun v : List ℕ => v.zipIdx.find? fun x => x.1 != 0)
      encZModVec (encOption (encPair encNat encUnary)) := by
    refine findWithInput (zipIdx encNat) ?_
    have hval : ComputableInPolyTime
        (fun q : List ℕ × (ℕ × ℕ) => q.2.1)
        (encPair encZModVec (encPair encNat encUnary)) encNat := (snd _ _).fst'
    exact ComputableInPolyTime.bne hval (const 0)
  exact optionMapWithInput hfind (snd _ _).snd'

/-- Scaling a vector by `c` modulo `p` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_scaleMod :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × List ℕ => scaleMod x.1.1 x.1.2 x.2)
      (encPair (encPair encNat encNat) encZModVec) encZModVec := by
  unfold scaleMod
  refine mapWithInput (snd _ _) ?_
  have hp := (fst (encPair (encPair encNat encNat) encZModVec) encNat).fst'.fst'
  have hc := (fst (encPair (encPair encNat encNat) encZModVec) encNat).fst'.snd'
  have hx := snd (encPair (encPair encNat encNat) encZModVec) encNat
  exact binary_mod' (binary_mul' hc hx) hp

/-- Inserting a vector into a pivot basis modulo `p` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_insertBasis :
    ComputableInPolyTime (fun x : (ℕ × PivotBasis) × List ℕ => insertBasis x.1.1 x.1.2 x.2)
      encPivotBasisVec encPivotBasis := by
  have heq (x : (ℕ × PivotBasis) × List ℕ) :
      insertBasis x.1.1 x.1.2 x.2 =
        (firstNonzero (reduceVec x.1.1 x.1.2 x.2)).elim x.1.2 (fun piv =>
          x.1.2 ++ [⟨piv, scaleMod x.1.1 (BinaryGcd.modInv
            ((reduceVec x.1.1 x.1.2 x.2).getD piv 0) x.1.1) (reduceVec x.1.1 x.1.2 x.2)⟩]) := by
    unfold insertBasis
    dsimp only
    cases firstNonzero (reduceVec x.1.1 x.1.2 x.2) <;> rfl
  simp_rw [heq]
  have hfn : ComputableInPolyTime
      (fun x : (ℕ × PivotBasis) × List ℕ => firstNonzero (reduceVec x.1.1 x.1.2 x.2))
      encPivotBasisVec (encOption encUnary) :=
    computableInPolyTime_firstNonzero.comp computableInPolyTime_reduceVec
  refine optionElimWithInput hfn (fst _ _).snd' ?_
  have hp : ComputableInPolyTime
      (fun q : ((ℕ × PivotBasis) × List ℕ) × ℕ => q.1.1.1)
      (encPair encPivotBasisVec encUnary) encNat := (fst _ _).fst'.fst'
  have hB : ComputableInPolyTime
      (fun q : ((ℕ × PivotBasis) × List ℕ) × ℕ => q.1.1.2)
      (encPair encPivotBasisVec encUnary) encPivotBasis := (fst _ _).fst'.snd'
  have hpiv : ComputableInPolyTime
      (fun q : ((ℕ × PivotBasis) × List ℕ) × ℕ => q.2)
      (encPair encPivotBasisVec encUnary) encUnary := snd _ _
  have hr : ComputableInPolyTime
      (fun q : ((ℕ × PivotBasis) × List ℕ) × ℕ => reduceVec q.1.1.1 q.1.1.2 q.1.2)
      (encPair encPivotBasisVec encUnary) encZModVec :=
    computableInPolyTime_reduceVec.comp (fst _ _)
  have hget : ComputableInPolyTime
      (fun q : ((ℕ × PivotBasis) × List ℕ) × ℕ => (reduceVec q.1.1.1 q.1.1.2 q.1.2).getD q.2 0)
      (encPair encPivotBasisVec encUnary) encNat := listGetDWithInput hr hpiv 0
  have hinv : ComputableInPolyTime
      (fun q : ((ℕ × PivotBasis) × List ℕ) × ℕ =>
        BinaryGcd.modInv ((reduceVec q.1.1.1 q.1.1.2 q.1.2).getD q.2 0) q.1.1.1)
      (encPair encPivotBasisVec encUnary) encNat := binary_modInv' hget hp
  have hrow : ComputableInPolyTime
      (fun q : ((ℕ × PivotBasis) × List ℕ) × ℕ =>
        scaleMod q.1.1.1 (BinaryGcd.modInv ((reduceVec q.1.1.1 q.1.1.2 q.1.2).getD q.2 0)
          q.1.1.1) (reduceVec q.1.1.1 q.1.1.2 q.1.2))
      (encPair encPivotBasisVec encUnary) encZModVec :=
    computableInPolyTime_scaleMod.comp ((hp.prod hinv).prod hr)
  have hpr : ComputableInPolyTime
      (fun q : ((ℕ × PivotBasis) × List ℕ) × ℕ =>
        PivotRow.mk q.2 (scaleMod q.1.1.1 (BinaryGcd.modInv
          ((reduceVec q.1.1.1 q.1.1.2 q.1.2).getD q.2 0) q.1.1.1)
          (reduceVec q.1.1.1 q.1.1.2 q.1.2)))
      (encPair encPivotBasisVec encUnary) encPivotRow :=
    encPivotRow_mk_polyTime hpiv hrow
  have hsing : ComputableInPolyTime
      (fun q : ((ℕ × PivotBasis) × List ℕ) × ℕ =>
        [PivotRow.mk q.2 (scaleMod q.1.1.1 (BinaryGcd.modInv
          ((reduceVec q.1.1.1 q.1.1.2 q.1.2).getD q.2 0) q.1.1.1)
          (reduceVec q.1.1.1 q.1.1.2 q.1.2))])
      (encPair encPivotBasisVec encUnary) encPivotBasis :=
    (cons encPivotRow).comp (hpr.prod (const []))
  exact (listAppend encPivotRow).comp (hB.prod hsing)

/-- Testing span membership via `inSpanBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_inSpanBool :
    ComputableInPolyTime (fun x : (ℕ × PivotBasis) × List ℕ => inSpanBool x.1.1 x.1.2 x.2)
      encPivotBasisVec encBool := by
  unfold inSpanBool
  have h : ComputableInPolyTime
      (fun x : (ℕ × PivotBasis) × List ℕ => !(firstNonzero (reduceVec x.1.1 x.1.2 x.2)).isSome)
      encPivotBasisVec encBool :=
    bool_not.comp (optionIsSome (computableInPolyTime_firstNonzero.comp
      computableInPolyTime_reduceVec))
  convert h using 1
  funext x
  cases firstNonzero (reduceVec x.1.1 x.1.2 x.2) <;> rfl

/-- Coordinatewise product of two vectors modulo `p` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_vecMulMod :
    ComputableInPolyTime (fun x : (ℕ × List ℕ) × List ℕ => vecMulMod x.1.1 x.1.2 x.2)
      (encPair (encPair encNat encZModVec) encZModVec) encZModVec := by
  unfold vecMulMod
  have hzip := (zip encNat encNat).comp
    ((fst (encPair encNat encZModVec) encZModVec).snd'.prod (snd _ _))
  refine mapWithInput hzip ?_
  have hp := (fst (encPair (encPair encNat encZModVec) encZModVec)
    (encPair encNat encNat)).fst'.fst'
  have ha := (snd (encPair (encPair encNat encZModVec) encZModVec)
    (encPair encNat encNat)).fst'
  have hb := (snd (encPair (encPair encNat encZModVec) encZModVec)
    (encPair encNat encNat)).snd'
  exact binary_mod' (binary_mul' ha hb) hp

/-- Sum of entries of a vector modulo `p` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_vecSumMod :
    ComputableInPolyTime (fun x : ℕ × List ℕ => vecSumMod x.1 x.2)
      (encPair encNat encZModVec) encNat := by
  unfold vecSumMod
  exact binary_mod' (binary_sum.comp (snd encNat encZModVec)) (fst encNat encZModVec)

private lemma encNat_length_le_of_mem_scaleMod_modInv (p x : ℕ) (r : List ℕ)
    {a : ℕ} (ha : a ∈ scaleMod p (BinaryGcd.modInv x p) r) :
    (encNat a).length ≤ (encNat p).length := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hinv0 : BinaryGcd.modInv x 0 = 0 := Nat.le_zero.mp (BinaryGcd.modInv_le _ 0)
    rcases List.mem_map.mp ha with ⟨y, _, rfl⟩
    simp [hinv0]
  · have hlt := scaleMod_mem_lt hp _ r ha
    simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size hlt.le

/-- Unconditional additive growth bound for one `insertBasis` step (even for arbitrary `p`). -/
theorem enc_length_insertBasis_le (p : ℕ) (B : PivotBasis) (v : List ℕ) :
    (encPivotBasis (insertBasis p B v)).length ≤
      (encPivotBasis B).length +
        (2 * (2 * v.length + 1 + v.length * (2 * (encNat p).length + 1)) + 1) := by
  unfold insertBasis
  dsimp only
  set r := reduceVec p B v
  cases hfn : firstNonzero r with
  | none =>
    dsimp only
    omega
  | some piv =>
    dsimp only
    obtain ⟨hpiv_lt, _⟩ := of_firstNonzero_eq_some hfn
    have hrlen : r.length ≤ v.length := reduceVec_length_le p B v
    have hpiv_le : piv ≤ v.length := hpiv_lt.le.trans hrlen
    set inv := BinaryGcd.modInv (r.getD piv 0) p
    set row := scaleMod p inv r
    have hrow_len : row.length ≤ v.length := by rw [scaleMod_length]; exact hrlen
    have hrow_elem : ∀ a ∈ row, (encNat a).length ≤ (encNat p).length :=
      fun _ ha => encNat_length_le_of_mem_scaleMod_modInv p (r.getD piv 0) r ha
    have hrow_enc : (encZModVec row).length ≤ v.length * (2 * (encNat p).length + 1) :=
      (length_encList_le encNat row hrow_elem).trans (Nat.mul_le_mul_right _ hrow_len)
    have hpair_enc : (encPivotRow ⟨piv, row⟩).length ≤
        2 * v.length + 1 + v.length * (2 * (encNat p).length + 1) := by
      simp only [encPivotRow_apply, length_encPair, encUnary_apply, List.length_replicate]
      omega
    change (encList encPivotRow (B ++ [⟨piv, row⟩])).length ≤
      (encList encPivotRow B).length +
        (2 * (2 * v.length + 1 + v.length * (2 * (encNat p).length + 1)) + 1)
    simp only [encList_append, List.length_append, encList_cons, encList_nil,
      List.append_nil, length_frame]
    omega

/-- Inserting a list of candidate vectors sequentially into a pivot basis is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_vecListInsert :
    ComputableInPolyTime (fun x : (ℕ × PivotBasis) × List (List ℕ) =>
        vecListInsert x.1.1 x.1.2 x.2)
      (encPair (encPair encNat encPivotBasis) (encList encZModVec)) encPivotBasis := by
  unfold vecListInsert
  let encIn := encPair (encPair encNat encPivotBasis) (encList encZModVec)
  refine foldlWith_of_bounded_growth (encIn := encIn) (encA := encZModVec)
    (encB := encPivotBasis) (encL := encList encZModVec) (encP := encNat)
    (par := fun x => x.1.1) (list := fun x => x.2) (init := fun x => x.1.2)
    (step := insertBasis) (fst _ _).fst' (snd _ _) (fst _ _).snd'
    computableInPolyTime_insertBasis
    (growth := fun x => 2 * (2 * (encIn x).length + 1 +
      (encIn x).length * (2 * (encIn x).length + 1)) + 1)
    (((PolyBounded.const 2).mul
      ((((PolyBounded.const 2).mul .self).add (.const 1)).add
        (PolyBounded.self.mul (((PolyBounded.const 2).mul .self).add (.const 1))))).add (.const 1))
    ?_
  intro x B v hv
  rcases x with ⟨⟨p, B₀⟩, vs⟩
  have hv_le : v.length ≤ (encIn ((p, B₀), vs)).length :=
    (SizedListEncoding.length_le (encA := encNat) (encL := encZModVec) v).trans
      ((SizedListEncoding.length_elem_le (encA := encZModVec)
        (encL := encList encZModVec) vs v hv).trans
        (length_le_encPair_right (encPair encNat encPivotBasis) (encList encZModVec)
          ((p, B₀), vs)))
  have hp_le : (encNat p).length ≤ (encIn ((p, B₀), vs)).length := by
    dsimp only [encIn]
    exact (length_le_encPair_left encNat encPivotBasis (p, B₀)).trans
      (length_le_encPair_left (encPair encNat encPivotBasis) (encList encZModVec) ((p, B₀), vs))
  have hmul : v.length * (2 * (encNat p).length + 1) ≤
      (encIn ((p, B₀), vs)).length * (2 * (encIn ((p, B₀), vs)).length + 1) :=
    Nat.mul_le_mul hv_le (by omega)
  exact (enc_length_insertBasis_le p B v).trans (by omega)

lemma insertBasis_mem_bound {p N : ℕ} {B : PivotBasis} {v : List ℕ}
    (hB : ∀ pr ∈ B, pr.index ≤ N ∧ pr.row.length ≤ N ∧
      ∀ a ∈ pr.row, (encNat a).length ≤ (encNat p).length)
    (hv : v.length ≤ N) :
    ∀ pr ∈ insertBasis p B v, pr.index ≤ N ∧ pr.row.length ≤ N ∧
      ∀ a ∈ pr.row, (encNat a).length ≤ (encNat p).length := by
  unfold insertBasis
  dsimp only
  set r := reduceVec p B v
  cases hfn : firstNonzero r with
  | none => exact hB
  | some piv =>
    intro pr hpr
    rcases List.mem_append.mp hpr with hprB | hprS
    · exact hB pr hprB
    · rw [List.mem_singleton] at hprS
      subst hprS
      obtain ⟨hpiv_lt, _⟩ := of_firstNonzero_eq_some hfn
      have hrlen : r.length ≤ N := (reduceVec_length_le p B v).trans hv
      exact ⟨hpiv_lt.le.trans hrlen, by rw [scaleMod_length]; exact hrlen,
        fun _ ha => encNat_length_le_of_mem_scaleMod_modInv p (r.getD piv 0) r ha⟩

lemma vecListInsert_mem_bound {p N : ℕ} {B : PivotBasis} {vs : List (List ℕ)}
    (hB : ∀ pr ∈ B, pr.index ≤ N ∧ pr.row.length ≤ N ∧
      ∀ a ∈ pr.row, (encNat a).length ≤ (encNat p).length)
    (hvs : ∀ v ∈ vs, v.length ≤ N) :
    ∀ pr ∈ vecListInsert p B vs, pr.index ≤ N ∧ pr.row.length ≤ N ∧
      ∀ a ∈ pr.row, (encNat a).length ≤ (encNat p).length := by
  unfold vecListInsert
  induction vs generalizing B with
  | nil => exact hB
  | cons v vs ih =>
    simp only [List.foldl_cons]
    exact ih (insertBasis_mem_bound hB (hvs v (List.mem_cons_self ..)))
      (fun u hu => hvs u (List.mem_cons_of_mem _ hu))

lemma insertBasis_nil_length_le (p : ℕ) (v : List ℕ) :
    (insertBasis p [] v).length ≤ v.length := by
  unfold insertBasis
  dsimp only
  cases hfn : firstNonzero (reduceVec p [] v) with
  | none => simp
  | some piv =>
    obtain ⟨hpiv, _⟩ := of_firstNonzero_eq_some hfn
    have hrlen := reduceVec_length_le p [] v
    simp only [List.nil_append, List.length_singleton]
    omega

end Cslib.Complexity.ZModLinAlg
