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
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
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
  `insertBasis`, `inSpanBool`, `vecListInsert`.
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
(`encZModVec`), matching the exact bit layout of `encProd encUnary encZModVec`. -/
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
  encProd (encProd encNat encPivotBasis) encZModVec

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
  · simp [modVec, Nat.le_of_not_lt hi]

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
  · simp [scaleMod, Nat.le_of_not_lt hi]

lemma scaleMod_mem_lt {p : ℕ} (hp : 0 < p) (c : ℕ) (v : List ℕ)
    {x : ℕ} (hx : x ∈ scaleMod p c v) : x < p := by
  rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
  exact Nat.mod_lt _ hp

lemma reduceVec_length_le (p : ℕ) (B : PivotBasis) (v : List ℕ) :
    (reduceVec p B v).length ≤ v.length :=
  List.foldlRecOn (motive := fun (c : List ℕ) => c.length ≤ v.length) B _ (modVec_length p v).le
    fun _ hc _ _ => (subScaledMod_length ..).le.trans ((min_le_left _ _).trans hc)

lemma reduceVec_length {p N : ℕ} {B : PivotBasis} {v : List ℕ}
    (hB : ∀ pr ∈ B, pr.row.length = N) (hv : v.length = N) :
    (reduceVec p B v).length = N :=
  List.foldlRecOn (motive := fun (c : List ℕ) => c.length = N) B _ (by rw [modVec_length, hv])
    fun _ hc pr hpr => by rw [subScaledMod_length, hc, hB pr hpr, min_self]

lemma reduceVec_mem_lt {p : ℕ} (hp : 0 < p) (B : PivotBasis) (v : List ℕ) :
    ∀ x ∈ reduceVec p B v, x < p :=
  List.foldlRecOn (motive := fun c => ∀ x ∈ c, x < p) B _ (fun _ => modVec_mem_lt hp v)
    fun _ _ _ _ _ => subScaledMod_mem_lt hp _ _ _

/-! ### Semantics of `firstNonzero` -/

lemma firstNonzero_eq_none_iff (v : List ℕ) :
    firstNonzero v = none ↔ ∀ x ∈ v, x = 0 := by
  simp only [firstNonzero, Option.map_eq_none_iff, List.find?_eq_none, bne_iff_ne, ne_eq,
    Decidable.not_not]
  refine ⟨fun h x hx => ?_, fun h p hp => h p.1 (List.fst_mem_of_mem_zipIdx hp)⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' : i < v.zipIdx.length := by simpa using hi
  exact h (v[i], i) (by simpa [List.getElem_zipIdx] using List.getElem_mem hi')

lemma of_firstNonzero_eq_some {v : List ℕ} {piv : ℕ}
    (h : firstNonzero v = some piv) :
    piv < v.length ∧ v.getD piv 0 ≠ 0 := by
  rcases Option.map_eq_some_iff.mp h with ⟨⟨x, idx⟩, hfind, rfl⟩
  have hmem := List.mem_of_find?_eq_some hfind
  have hpred : x ≠ 0 := by simpa using List.find?_some hfind
  obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hmem
  simp only [List.length_zipIdx, List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at hj hjeq
  rcases hjeq with ⟨rfl, rfl⟩
  exact ⟨hj, by rwa [List.getD_eq_getElem _ _ hj]⟩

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
    subScaledMod_getD hvi hri, ZMod.natCast_mod, Nat.cast_add,
    Nat.cast_sub (Nat.mod_lt _ hp).le, ZMod.natCast_self, Nat.cast_mul]
  ring

lemma toZModVec_scaleMod (p N c : ℕ) (v : List ℕ) :
    toZModVec p N (scaleMod p c v) = (c : ZMod p) • toZModVec p N v := by
  ext i
  simp only [toZModVec_apply, Pi.smul_apply, smul_eq_mul, scaleMod_getD, ZMod.natCast_mod,
    Nat.cast_mul]

lemma spanOfBasis_nil (p N : ℕ) : spanOfBasis p N [] = ⊥ := by
  simp [spanOfBasis]

lemma spanOfBasis_cons (p N : ℕ) (pr : PivotRow) (B : PivotBasis) :
    spanOfBasis p N (pr :: B) =
      Submodule.span (ZMod p) {toZModVec p N pr.row} ⊔ spanOfBasis p N B := by
  rw [spanOfBasis, spanOfBasis, ← Submodule.span_union]
  exact congrArg _ (Set.ext fun w => by simp [eq_comm])

lemma spanOfBasis_append (p N : ℕ) (B₁ B₂ : PivotBasis) :
    spanOfBasis p N (B₁ ++ B₂) = spanOfBasis p N B₁ ⊔ spanOfBasis p N B₂ := by
  rw [spanOfBasis, spanOfBasis, spanOfBasis, ← Submodule.span_union]
  exact congrArg _ (Set.ext fun w => by simp [or_and_right, exists_or])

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
    have hpr_len : pr.row.length = N := hB pr (List.mem_cons_self ..)
    have hcur₁_len : (subScaledMod p (cur.getD pr.index 0) cur pr.row).length = N := by
      rw [subScaledMod_length, hcur, hpr_len, min_self]
    have h1 := spanOfBasis_mono (B₂ := pr :: B) (fun _ => List.mem_cons_of_mem _)
      (ih (fun q hq => hB q (List.mem_cons_of_mem _ hq)) _ hcur₁_len)
    have hstep : toZModVec p N (subScaledMod p (cur.getD pr.index 0) cur pr.row) -
        toZModVec p N cur ∈ spanOfBasis p N (pr :: B) := by
      rw [toZModVec_subScaledMod hp _ hcur hpr_len, sub_sub_cancel_left]
      exact Submodule.neg_mem _
        (Submodule.smul_mem _ _ (mem_spanOfBasis_of_mem (List.mem_cons_self ..)))
    simpa only [List.foldl_cons, sub_add_sub_cancel] using Submodule.add_mem _ h1 hstep

/-- Reducing `v` against `B` leaves its coset modulo `spanOfBasis p N B` unchanged. -/
theorem reduceVec_sub_mem_span {p N : ℕ} (hp : 0 < p) {B : PivotBasis} {v : List ℕ}
    (hB : ∀ pr ∈ B, pr.row.length = N) (hv : v.length = N) :
    toZModVec p N (reduceVec p B v) - toZModVec p N v ∈ spanOfBasis p N B := by
  simpa only [reduceVec, toZModVec_modVec] using
    foldl_reduce_sub_mem_span hp B hB (modVec p v) (by rw [modVec_length, hv])

private lemma foldl_reduce_pivots_zero {p N : ℕ} (hp : 0 < p) (B : PivotBasis)
    (hB : IsPivotBasis p N B) (cur : List ℕ) (hcur : cur.length = N)
    (hcur_lt : ∀ x ∈ cur, x < p) :
    ∀ pr ∈ B,
      (B.foldl (fun c q => subScaledMod p (c.getD q.index 0) c q.row) cur).getD pr.index 0 = 0 := by
  induction B generalizing cur with
  | nil =>
    intro _ h
    cases h
  | cons pr B ih =>
    rcases hB with ⟨hmem, hpair⟩
    obtain ⟨hrel, hpairB⟩ := List.pairwise_cons.mp hpair
    have hpr := hmem pr (List.mem_cons_self ..)
    have hB_piv : IsPivotBasis p N B := ⟨fun q hq => hmem q (List.mem_cons_of_mem _ hq), hpairB⟩
    set cur₁ := subScaledMod p (cur.getD pr.index 0) cur pr.row
    have hcur₁_len : cur₁.length = N := by rw [subScaledMod_length, hcur, hpr.2.1, min_self]
    have hcur₁_piv : cur₁.getD pr.index 0 = 0 := by
      have hlt : cur.getD pr.index 0 < p :=
        List.getD_eq_getElem _ _ (hcur ▸ hpr.1) ▸ hcur_lt _ (List.getElem_mem _)
      rw [subScaledMod_getD (hcur ▸ hpr.1) (hpr.2.1 ▸ hpr.1), hpr.2.2.2, mul_one,
        Nat.mod_eq_of_lt hlt, Nat.add_sub_of_le hlt.le, Nat.mod_self]
    intro q hq
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hq with rfl | hqB
    · exact (List.foldlRecOn (motive := fun (c : List ℕ) => c.length = N ∧ c.getD q.index 0 = 0) B _
        ⟨hcur₁_len, hcur₁_piv⟩ fun c ⟨hcl, hc0⟩ r hr =>
          ⟨by rw [subScaledMod_length, hcl, (hB_piv.1 r hr).2.1, min_self], by
            rw [subScaledMod_getD (hcl ▸ hpr.1) ((hB_piv.1 r hr).2.1 ▸ hpr.1), hc0, (hrel r hr).2]
            simp⟩).2
    · exact ih hB_piv cur₁ hcur₁_len (fun _ => subScaledMod_mem_lt hp _ _ _) q hqB

/-- After reducing `v` against a pivot basis `B`, every pivot coordinate of `B` is zero. -/
theorem reduceVec_pivot_zero {p N : ℕ} (hp : 0 < p) {B : PivotBasis} {v : List ℕ}
    (hB : IsPivotBasis p N B) (hv : v.length = N) :
    ∀ pr ∈ B, (reduceVec p B v).getD pr.index 0 = 0 :=
  foldl_reduce_pivots_zero hp B hB (modVec p v) (by rw [modVec_length, hv])
    (fun _ => modVec_mem_lt hp v)

/-- Any vector in `spanOfBasis p N B` vanishing at all pivot coordinates of a pivot basis `B`
is identically zero. -/
theorem eq_zero_of_mem_spanOfBasis_of_pivots_zero {p N : ℕ} {B : PivotBasis}
    (hB : IsPivotBasis p N B) {u : Fin N → ZMod p}
    (hu : u ∈ spanOfBasis p N B)
    (hpiv : ∀ pr ∈ B, ∀ h : pr.index < N, u ⟨pr.index, h⟩ = 0) : u = 0 := by
  induction B generalizing u with
  | nil => simpa [spanOfBasis_nil] using hu
  | cons pr B ih =>
    rcases hB with ⟨hmem, hpair⟩
    obtain ⟨hrel, hpairB⟩ := List.pairwise_cons.mp hpair
    have hpr := hmem pr (List.mem_cons_self ..)
    rw [spanOfBasis_cons, Submodule.mem_sup] at hu
    rcases hu with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    rcases Submodule.mem_span_singleton.mp hw₁ with ⟨c, rfl⟩
    have hw₂_zero : w₂ ⟨pr.index, hpr.1⟩ = 0 :=
      (Submodule.span_le.mpr (by
        rintro _ ⟨q, hq, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.proj_apply,
          toZModVec_apply, (hrel q hq).2, Nat.cast_zero]) :
        spanOfBasis p N B ≤ LinearMap.ker (LinearMap.proj (R := ZMod p) ⟨pr.index, hpr.1⟩)) hw₂
    have hc : c = 0 := by
      have h0 := hpiv pr (List.mem_cons_self ..) hpr.1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw₂_zero, add_zero,
        toZModVec_apply, hpr.2.2.2, Nat.cast_one, mul_one] at h0
      exact h0
    subst hc
    simp only [zero_smul, zero_add] at hpiv ⊢
    exact ih ⟨fun q hq => hmem q (List.mem_cons_of_mem _ hq), hpairB⟩ hw₂
      fun q hq => hpiv q (List.mem_cons_of_mem _ hq)

/-- For `0 < p`, a valid pivot basis `B` of dimension `N` (`IsPivotBasis p N B`), and a length-`N`
vector `v`, `inSpanBool p B v = true` holds iff `toZModVec p N v ∈ spanOfBasis p N B`. -/
theorem inSpanBool_eq_true_iff {p N : ℕ} (hp : 0 < p) {B : PivotBasis} {v : List ℕ}
    (hB : IsPivotBasis p N B) (hv : v.length = N) :
    inSpanBool p B v = true ↔ toZModVec p N v ∈ spanOfBasis p N B := by
  rw [inSpanBool, Option.isNone_iff_eq_none, firstNonzero_eq_none_iff]
  have hBlen : ∀ pr ∈ B, pr.row.length = N := fun pr hpr => (hB.1 pr hpr).2.1
  have hsub := reduceVec_sub_mem_span hp hBlen hv
  have hrlen := reduceVec_length (p := p) hBlen hv
  constructor
  · intro hall
    have hr0 : toZModVec p N (reduceVec p B v) = 0 := by
      ext i
      rw [toZModVec_apply, List.getD_eq_getElem _ _ (hrlen ▸ i.isLt),
        hall _ (List.getElem_mem _), Nat.cast_zero, Pi.zero_apply]
    simpa [hr0] using hsub
  · intro hvmem x hx
    have hrmem : toZModVec p N (reduceVec p B v) ∈ spanOfBasis p N B := by
      simpa only [sub_add_cancel] using Submodule.add_mem _ hsub hvmem
    have hr0 := eq_zero_of_mem_spanOfBasis_of_pivots_zero hB hrmem fun pr hpr _ => by
      simp only [toZModVec_apply, reduceVec_pivot_zero hp hB hv pr hpr, Nat.cast_zero]
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have : NeZero p := ⟨hp.ne'⟩
    have hval := congrArg ZMod.val (congrFun hr0 ⟨i, hrlen ▸ hi⟩)
    simpa only [toZModVec_apply, Pi.zero_apply, List.getD_eq_getElem _ _ hi,
      ZMod.val_natCast_of_lt (reduceVec_mem_lt hp B v _ (List.getElem_mem hi)),
      ZMod.val_zero] using hval

private lemma coprime_reduceVec_firstNonzero {p : ℕ} (hp : p.Prime) {B : PivotBasis} {v : List ℕ}
    {piv : ℕ} (hfn : firstNonzero (reduceVec p B v) = some piv) :
    Nat.Coprime ((reduceVec p B v).getD piv 0) p := by
  obtain ⟨hpiv_lt, hpiv_ne0⟩ := of_firstNonzero_eq_some hfn
  have hrpiv_lt : (reduceVec p B v).getD piv 0 < p := by
    rw [List.getD_eq_getElem _ _ hpiv_lt]
    exact reduceVec_mem_lt hp.pos B v _ (List.getElem_mem hpiv_lt)
  exact (hp.coprime_iff_not_dvd.mpr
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
    have hrlen : r.length = N := reduceVec_length (p := p) (fun pr hpr => (hB.1 pr hpr).2.1) hv
    obtain ⟨hpiv_lt, hpiv_ne0⟩ := of_firstNonzero_eq_some hfn
    have hinv_mul : (BinaryGcd.modInv (r.getD piv 0) p * r.getD piv 0) % p = 1 := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt hp.one_lt, Nat.mul_comm] using
        BinaryGcd.mul_modInv_modEq_one hp.pos (coprime_reduceVec_firstNonzero hp hfn)
    refine ⟨fun pr hpr => ?_, List.pairwise_append.mpr ⟨hB.2, List.pairwise_singleton _ _, ?_⟩⟩
    · rcases List.mem_append.mp hpr with hprB | hprS
      · exact hB.1 pr hprB
      · rcases List.mem_singleton.mp hprS with rfl
        exact ⟨hrlen ▸ hpiv_lt, by rw [scaleMod_length, hrlen],
          fun _ => scaleMod_mem_lt hp.pos _ r, by rw [scaleMod_getD, hinv_mul]⟩
    · intro pr₁ hpr₁ pr₂ hpr₂
      rcases List.mem_singleton.mp hpr₂ with rfl
      have hzero : r.getD pr₁.index 0 = 0 := reduceVec_pivot_zero hp.pos hB hv pr₁ hpr₁
      exact ⟨fun heq => hpiv_ne0 (by simpa [heq] using hzero),
        by rw [scaleMod_getD, hzero, mul_zero, Nat.zero_mod]⟩

/-- Inserting a length-`N` vector `v` into a valid pivot basis `B` modulo a prime `p` replaces the
span by `spanOfBasis p N B ⊔ span {toZModVec p N v}`. -/
theorem spanOfBasis_insertBasis {p N : ℕ} (hp : p.Prime) {B : PivotBasis} {v : List ℕ}
    (hB : IsPivotBasis p N B) (hv : v.length = N) :
    spanOfBasis p N (insertBasis p B v) =
      spanOfBasis p N B ⊔ Submodule.span (ZMod p) {toZModVec p N v} := by
  unfold insertBasis
  dsimp only
  set r := reduceVec p B v
  have hsub : toZModVec p N r - toZModVec p N v ∈ spanOfBasis p N B :=
    reduceVec_sub_mem_span hp.pos (fun pr hpr => (hB.1 pr hpr).2.1) hv
  cases hfn : firstNonzero r with
  | none =>
    exact (sup_eq_left.mpr (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr <|
      (inSpanBool_eq_true_iff hp.pos hB hv).mp (by simp [inSpanBool, r, hfn]))).symm
  | some piv =>
    have hmul1 : (r.getD piv 0 : ZMod p) * (BinaryGcd.modInv (r.getD piv 0) p : ZMod p) = 1 := by
      simpa only [Nat.cast_mul, Nat.cast_one] using
        (ZMod.natCast_eq_natCast_iff _ _ p).mpr
          (BinaryGcd.mul_modInv_modEq_one hp.pos (coprime_reduceVec_firstNonzero hp hfn))
    rw [spanOfBasis_append, spanOfBasis_cons, spanOfBasis_nil, sup_bot_eq]
    refine le_antisymm
      (sup_le le_sup_left (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr ?_))
      (sup_le le_sup_left (Submodule.span_le.mpr <| Set.singleton_subset_iff.mpr ?_))
    · rw [SetLike.mem_coe, toZModVec_scaleMod]
      exact Submodule.smul_mem _ _ (by
        simpa only [sub_add_cancel] using Submodule.add_mem _ (Submodule.mem_sup_left hsub)
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton (toZModVec p N v)))))
    · let S := spanOfBasis p N B ⊔ Submodule.span (ZMod p)
        {toZModVec p N (scaleMod p (BinaryGcd.modInv (r.getD piv 0) p) r)}
      have hnew : (BinaryGcd.modInv (r.getD piv 0) p : ZMod p) • toZModVec p N r ∈ S := by
        rw [← toZModVec_scaleMod]
        exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
      have hr_in : toZModVec p N r ∈ S := by
        have h := Submodule.smul_mem S (r.getD piv 0 : ZMod p) hnew
        rwa [smul_smul, hmul1, one_smul] at h
      exact SetLike.mem_coe.mpr (by
        simpa only [sub_sub_cancel] using Submodule.sub_mem S hr_in (Submodule.mem_sup_left hsub))

/-- A pivot basis of dimension `N` has at most `N` rows (since all pivot indices are distinct
elements of `Fin N`). -/
theorem IsPivotBasis.length_le {p N : ℕ} {B : PivotBasis} (hB : IsPivotBasis p N B) :
    B.length ≤ N := by
  have hnodup : (B.map PivotRow.index).Nodup := List.pairwise_map.mpr (hB.2.imp fun h => h.1)
  have hsub : (B.map PivotRow.index).toFinset ⊆ Finset.range N := fun i hi => by
    rcases List.mem_map.mp (List.mem_toFinset.mp hi) with ⟨pr, hpr, rfl⟩
    exact Finset.mem_range.mpr (hB.1 pr hpr).1
  simpa [List.toFinset_card_of_nodup hnodup] using Finset.card_le_card hsub

/-- Encoded bit-length bound for any valid pivot basis of dimension `N` modulo `p`. -/
theorem IsPivotBasis.enc_length_le {p N : ℕ} {B : PivotBasis} (hB : IsPivotBasis p N B) :
    (encPivotBasis B).length ≤
      N * (2 * (2 * N + 1 + N * (2 * (encNat p).length + 1)) + 1) := by
  refine (length_encList_le encPivotRow B fun pr hpr => ?_).trans
    (Nat.mul_le_mul_right _ hB.length_le)
  obtain ⟨hpiv, hlen, hlt, _⟩ := hB.1 pr hpr
  have hrow : (encZModVec pr.row).length ≤ N * (2 * (encNat p).length + 1) :=
    hlen ▸ length_encList_le encNat pr.row fun x hx => by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using Nat.size_le_size (hlt x hx).le
  enc_len [encPivotRow_apply]

lemma length_le_insertBasis (p : ℕ) (B : PivotBasis) (v : List ℕ) :
    B.length ≤ (insertBasis p B v).length := by
  dsimp only [insertBasis]
  cases firstNonzero (reduceVec p B v) <;> simp

lemma insertBasis_eq_self_iff {p N : ℕ} (hp : 0 < p) {B : PivotBasis} {v : List ℕ}
    (hB : IsPivotBasis p N B) (hv : v.length = N) :
    insertBasis p B v = B ↔ toZModVec p N v ∈ spanOfBasis p N B := by
  rw [← inSpanBool_eq_true_iff hp hB hv]
  unfold insertBasis inSpanBool
  dsimp only
  cases firstNonzero (reduceVec p B v) <;> simp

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
  induction vs generalizing B with
  | nil => exact hB
  | cons v vs ih =>
    exact ih (isPivotBasis_insertBasis hp hB (hvs v (List.mem_cons_self ..)))
      fun u hu => hvs u (List.mem_cons_of_mem _ hu)

lemma spanOfBasis_vecListInsert {p N : ℕ} (hp : p.Prime) {B : PivotBasis}
    {vs : List (List ℕ)} (hB : IsPivotBasis p N B) (hvs : ∀ v ∈ vs, v.length = N) :
    spanOfBasis p N (vecListInsert p B vs) =
      spanOfBasis p N B ⊔ Submodule.span (ZMod p) { w | ∃ v ∈ vs, w = toZModVec p N v } := by
  induction vs generalizing B with
  | nil => simp [vecListInsert]
  | cons v vs ih =>
    have hv := hvs v (List.mem_cons_self ..)
    rw [vecListInsert, List.foldl_cons, ← vecListInsert,
      ih (isPivotBasis_insertBasis hp hB hv) (fun u hu => hvs u (List.mem_cons_of_mem _ hu)),
      spanOfBasis_insertBasis hp hB hv, sup_assoc, ← Submodule.span_union]
    exact congrArg (spanOfBasis p N B ⊔ ·) (congrArg _ (Set.ext fun w => by simp [eq_comm]))

lemma length_le_vecListInsert (p : ℕ) (B : PivotBasis) (vs : List (List ℕ)) :
    B.length ≤ (vecListInsert p B vs).length := by
  induction vs generalizing B with
  | nil => exact le_rfl
  | cons v vs ih => exact (length_le_insertBasis p B v).trans (ih _)

lemma vecListInsert_length_eq_iff {p N : ℕ} (hp : p.Prime) {B : PivotBasis}
    {vs : List (List ℕ)} (hB : IsPivotBasis p N B) (hvs : ∀ v ∈ vs, v.length = N) :
    (vecListInsert p B vs).length = B.length ↔
      ∀ v ∈ vs, toZModVec p N v ∈ spanOfBasis p N B := by
  induction vs generalizing B with
  | nil => simp [vecListInsert]
  | cons v vs ih =>
    have hv := hvs v (List.mem_cons_self ..)
    have hvs' : ∀ u ∈ vs, u.length = N := fun u hu => hvs u (List.mem_cons_of_mem _ hu)
    have h1 := length_le_insertBasis p B v
    have h2 := length_le_vecListInsert p (insertBasis p B v) vs
    simp only [vecListInsert, List.foldl_cons, List.mem_cons, forall_eq_or_imp] at h2 ⊢
    constructor
    · intro heq
      have hvin := (insertBasis_length_eq_iff hp.pos hB hv).mp (by omega)
      rw [(insertBasis_eq_self_iff hp.pos hB hv).mpr hvin] at heq
      exact ⟨hvin, (ih hB hvs').mp heq⟩
    · rintro ⟨hvin, hrest⟩
      rw [(insertBasis_eq_self_iff hp.pos hB hv).mpr hvin]
      exact (ih hB hvs').mpr hrest

lemma vecListInsert_eq_self {p N : ℕ} (hp : 0 < p) {B : PivotBasis} (hB : IsPivotBasis p N B)
    {vs : List (List ℕ)}
    (hvs : ∀ v ∈ vs, v.length = N ∧ toZModVec p N v ∈ spanOfBasis p N B) :
    vecListInsert p B vs = B := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hv := hvs v (List.mem_cons_self ..)
    rw [vecListInsert, List.foldl_cons, (insertBasis_eq_self_iff hp hB hv.1).mpr hv.2]
    exact ih fun u hu => hvs u (List.mem_cons_of_mem _ hu)

/-! ### Polynomial-time certificates -/

open ComputableInPolyTime

/-- Computing `modVec p v` is polynomial-time on binary `p` and binary-entry vectors `v`. -/
@[fun_prop]
theorem computableInPolyTime_modVec :
    ComputableInPolyTime (fun x : ℕ × List ℕ => modVec x.1 x.2)
      (encProd encNat encZModVec) encZModVec := by
  polytime [modVec]

/-- Computing `subScaledMod p c v row` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_subScaledMod :
    ComputableInPolyTime (fun x : ((ℕ × ℕ) × List ℕ) × List ℕ =>
        subScaledMod x.1.1.1 x.1.1.2 x.1.2 x.2)
      (encProd (encProd (encProd encNat encNat) encZModVec) encZModVec) encZModVec := by
  polytime [subScaledMod]

/-- Reducing a vector `v` against a pivot basis `B` modulo `p` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_reduceVec :
    ComputableInPolyTime (fun x : (ℕ × PivotBasis) × List ℕ => reduceVec x.1.1 x.1.2 x.2)
      encPivotBasisVec encZModVec := by
  refine foldlWith (encIn := encPivotBasisVec) (encA := encPivotRow)
    (encB := encZModVec) (encL := encPivotBasis) (encP := encNat)
    (par := fun x => x.1.1) (list := fun x => x.1.2) (init := fun x => modVec x.1.1 x.2)
    (step := fun p cur pr => subScaledMod p (cur.getD pr.index 0) cur pr.row)
    (by polytime) (by polytime) (by polytime)
    (computableInPolyTime_subScaledMod.comp
      (g := fun q : (ℕ × List ℕ) × PivotRow => (((q.1.1, q.1.2.getD q.2.index 0), q.1.2), q.2.row))
      (by polytime))
    (B := fun x => (encPivotBasisVec x).length * (2 * (encPivotBasisVec x).length + 1))
    (by growth_poly) fun ⟨⟨p, B⟩, v⟩ i _ => ?_
  have hlen : (reduceVec p (B.take i) v).length ≤ (encPivotBasisVec ((p, B), v)).length :=
    (reduceVec_length_le p (B.take i) v).trans <|
      (SizedListEncoding.length_le (encA := encNat) v).trans
        (length_le_encProd_right (encProd encNat encPivotBasis) encZModVec ((p, B), v))
  refine (length_encList_le encNat (reduceVec p (B.take i) v) fun a ha => ?_).trans
    (Nat.mul_le_mul_right _ hlen)
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hav : a ∈ v := List.foldlRecOn (motive := fun c => ∀ x ∈ c, x ∈ v) (B.take i) _
      (fun _ h => modVec_zero v ▸ h)
      (fun _ hc _ _ _ hx => hc _ (subScaledMod_zero_mem _ _ _ hx)) a ha
    exact (SizedListEncoding.length_elem_le (encA := encNat) (encL := encZModVec) v a hav).trans
      (length_le_encProd_right (encProd encNat encPivotBasis) encZModVec ((0, B), v))
  · have hs : (encNat a).length ≤ (encNat p).length := by
      simpa only [encNat_apply, Nat.size_eq_bits_len] using
        Nat.size_le_size (reduceVec_mem_lt hp (B.take i) v a ha).le
    exact hs.trans ((length_le_encProd_left encNat encPivotBasis (p, B)).trans
      (length_le_encProd_left (encProd encNat encPivotBasis) encZModVec ((p, B), v)))

/-- Finding the first nonzero coordinate of a binary-entry vector is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_firstNonzero :
    ComputableInPolyTime firstNonzero encZModVec (encSilentOption encUnary) := by
  polytime [firstNonzero]

/-- Scaling a vector by `c` modulo `p` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_scaleMod :
    ComputableInPolyTime (fun x : (ℕ × ℕ) × List ℕ => scaleMod x.1.1 x.1.2 x.2)
      (encProd (encProd encNat encNat) encZModVec) encZModVec := by
  polytime [scaleMod]

/-- Inserting a vector into a pivot basis modulo `p` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_insertBasis :
    ComputableInPolyTime (fun x : (ℕ × PivotBasis) × List ℕ => insertBasis x.1.1 x.1.2 x.2)
      encPivotBasisVec encPivotBasis := by
  have hfn : ComputableInPolyTime
      (fun x : (ℕ × PivotBasis) × List ℕ => firstNonzero (reduceVec x.1.1 x.1.2 x.2))
      encPivotBasisVec (encSilentOption encUnary) :=
    computableInPolyTime_firstNonzero.comp computableInPolyTime_reduceVec
  have _ : ComputableInPolyTime
      (fun q : ((ℕ × PivotBasis) × List ℕ) × ℕ => reduceVec q.1.1.1 q.1.1.2 q.1.2)
      (encProd encPivotBasisVec encUnary) encZModVec :=
    computableInPolyTime_reduceVec.comp (fst _ _)
  have _ : ComputableInPolyTime
      (fun q : ((ℕ × PivotBasis) × List ℕ) × ℕ =>
        scaleMod q.1.1.1 (BinaryGcd.modInv ((reduceVec q.1.1.1 q.1.1.2 q.1.2).getD q.2 0) q.1.1.1)
          (reduceVec q.1.1.1 q.1.1.2 q.1.2))
      (encProd encPivotBasisVec encUnary) encZModVec :=
    computableInPolyTime_scaleMod.comp
      (g := fun q : ((ℕ × PivotBasis) × List ℕ) × ℕ =>
        ((q.1.1.1, BinaryGcd.modInv ((reduceVec q.1.1.1 q.1.1.2 q.1.2).getD q.2 0) q.1.1.1),
          reduceVec q.1.1.1 q.1.1.2 q.1.2)) (by polytime)
  refine (optionElimWithInput hfn (fst _ _).snd'
    (body := fun x piv => x.1.2 ++ [⟨piv, scaleMod x.1.1 (BinaryGcd.modInv
      ((reduceVec x.1.1 x.1.2 x.2).getD piv 0) x.1.1) (reduceVec x.1.1 x.1.2 x.2)⟩])
    (by polytime)).of_enc_eq fun x => ?_
  unfold insertBasis
  dsimp only
  cases firstNonzero (reduceVec x.1.1 x.1.2 x.2) <;> simp

/-- Testing span membership via `inSpanBool` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_inSpanBool :
    ComputableInPolyTime (fun x : (ℕ × PivotBasis) × List ℕ => inSpanBool x.1.1 x.1.2 x.2)
      encPivotBasisVec encBool :=
  (by polytime : ComputableInPolyTime
    (fun x : (ℕ × PivotBasis) × List ℕ => !(firstNonzero (reduceVec x.1.1 x.1.2 x.2)).isSome)
    encPivotBasisVec encBool).of_enc_eq fun x => by
    unfold inSpanBool
    cases firstNonzero (reduceVec x.1.1 x.1.2 x.2) <;> rfl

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
    have hpiv_le : piv ≤ v.length :=
      (of_firstNonzero_eq_some hfn).1.le.trans (reduceVec_length_le p B v)
    set row := scaleMod p (BinaryGcd.modInv (r.getD piv 0) p) r
    have hrow_elem : ∀ a ∈ row, (encNat a).length ≤ (encNat p).length := fun _ ha => by
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
        simp [Nat.le_zero.mp (BinaryGcd.modInv_le _ 0)]
      · simpa only [encNat_apply, Nat.size_eq_bits_len] using
          Nat.size_le_size (scaleMod_mem_lt hp _ r ha).le
    have hrow_enc : (encZModVec row).length ≤ v.length * (2 * (encNat p).length + 1) :=
      (length_encList_le encNat row hrow_elem).trans
        (Nat.mul_le_mul_right _ ((scaleMod_length ..).le.trans (reduceVec_length_le p B v)))
    change (encList encPivotRow (B ++ [⟨piv, row⟩])).length ≤
      (encList encPivotRow B).length +
        (2 * (2 * v.length + 1 + v.length * (2 * (encNat p).length + 1)) + 1)
    enc_len [encPivotRow_apply, encList_append, List.append_nil]

/-- Inserting a list of candidate vectors sequentially into a pivot basis is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_vecListInsert :
    ComputableInPolyTime (fun x : (ℕ × PivotBasis) × List (List ℕ) =>
        vecListInsert x.1.1 x.1.2 x.2)
      (encProd (encProd encNat encPivotBasis) (encList encZModVec)) encPivotBasis := by
  let encIn := encProd (encProd encNat encPivotBasis) (encList encZModVec)
  refine foldlWith_of_bounded_growth (encIn := encIn) (encA := encZModVec)
    (encB := encPivotBasis) (encL := encList encZModVec) (encP := encNat)
    (par := fun x => x.1.1) (list := fun x => x.2) (init := fun x => x.1.2)
    (step := insertBasis) (fst _ _).fst' (snd _ _) (fst _ _).snd'
    computableInPolyTime_insertBasis
    (growth := fun x => 2 * (2 * (encIn x).length + 1 +
      (encIn x).length * (2 * (encIn x).length + 1)) + 1)
    (by growth_poly) fun ⟨⟨p, B₀⟩, vs⟩ B v hv => ?_
  have hv_le : v.length ≤ (encIn ((p, B₀), vs)).length :=
    (SizedListEncoding.length_le (encA := encNat) (encL := encZModVec) v).trans <|
      (SizedListEncoding.length_elem_le (encA := encZModVec) vs v hv).trans
        (length_le_encProd_right (encProd encNat encPivotBasis) (encList encZModVec) ((p, B₀), vs))
  have hp_le : (encNat p).length ≤ (encIn ((p, B₀), vs)).length :=
    (length_le_encProd_left encNat encPivotBasis (p, B₀)).trans
      (length_le_encProd_left (encProd encNat encPivotBasis) (encList encZModVec) ((p, B₀), vs))
  have := Nat.mul_le_mul hv_le
    (by omega : 2 * (encNat p).length + 1 ≤ 2 * (encIn ((p, B₀), vs)).length + 1)
  exact (enc_length_insertBasis_le p B v).trans (by omega)

end Cslib.Complexity.ZModLinAlg
