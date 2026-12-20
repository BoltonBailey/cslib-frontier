/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Computability.PolyTime.FieldOps
public import CslibFrontier.Foundations.LinearAlgebra.KernelVector
public import CslibFrontier.Foundations.LinearAlgebra.LinearSolve
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinarySizeFacts
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.LinearAlgebra.FiniteCount
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import Mathlib.Data.List.GetD

/-!
# Executable represented-field kernel extraction, linear solving, and binary `ZMod p` operations

Executable Gaussian kernel extraction (`Cslib.FieldOps.kernelBasisWord`,
`Cslib.FieldOps.kernelVec`, `Cslib.FieldOps.kernelVecAtWord`), left linear system solving
(`Cslib.FieldOps.vecMulSolveWord`), binary exponentiation (`Cslib.FieldOps.pow`),
characteristic-free binary natural casting (`Cslib.FieldOps.natCast`), binary-encoded `ZMod p`
operations (`Cslib.FieldOps.zmodBinOps`) with residue-bound lemmas, and row-major word matrix
encoding `Cslib.encWordMatrix` over `Cslib.FieldOps`, with algebraic correctness and
polynomial-time certificates. `Cslib.FieldOps.zmodBinOps` overrides only the inverse field of
`Cslib.FieldOps.zmodOps` (`CslibFrontier/Computability/PolyTime/FieldOps.lean`) with
`BinaryGcd.modInv` so binary `encNat` polynomial-time arithmetic is certified without adding
`Nat.Gcd` and `BinaryDiv` to `FieldOps.lean`'s transitive importers. Intermediate infrastructure
toward executable polynomial-time Sudan and Guruswami–Sudan interpolation [Sudan1997],
[GuruswamiRudraSudan2019] (#13700) and word-level linear algebra (#5293).

## Main definitions & results

* `Cslib.encWordMatrix`.
* `Cslib.FieldOps.zmodBinOps`, `zmodBinOps_ringLawful`, `zmodBinOps_lawful`,
  `zmodBinOps_isPolyTime`, and `zmodBinOps_{zero,one,norm,add,sub,mul,dot}_lt`.
* `Cslib.FieldOps.pow`, `natCast`, `dot` with `RingLawful.toRing_pow`,
  `RingLawful.toRing_natCast`, `RingLawful.toRing_dot`.
* `Cslib.FieldOps.kernelBasisWord`, `kernelVec`, `kernelVecAtWord`, `vecMulSolveWord`,
  length/closure lemmas, `Lawful.map_toField_kernelVec`, `Lawful.mulVec_kernelVec`,
  `Lawful.toField_kernelVec_ne_zero`, `Lawful.exists_ne_zero_kernelVec_of_lt`,
  `Lawful.map_toField_kernelVecAtWord`, `Lawful.toField_getD_kernelVecAtWord`,
  `Lawful.map_toField_vecMulSolveWord`, `Lawful.toField_getD_vecMulSolveWord`.
* `Cslib.FieldOps.IsPolyTime.pow`, `.natCast`, `.dot`, `.kernelVec`, `.kernelVecAtWord`,
  `.vecMulSolveWord`.

## References

* [M. Sudan, *Decoding of Reed Solomon codes beyond the error-correction bound*][Sudan1997]
* [V. Guruswami, A. Rudra, M. Sudan, *Essential Coding Theory*][GuruswamiRudraSudan2019]
-/

public section

namespace Cslib

/-- Binary-compatible framed encoding of a row-major list matrix (or party share vector) over
`encα`. -/
abbrev encWordMatrix {α : Type} (encα : α ↪ List Bool) : List (List α) ↪ List Bool :=
  Turing.MultiTapeTM.encList (Turing.MultiTapeTM.encList encα)

end Cslib

namespace Cslib.FieldOps

open Finset Turing.MultiTapeTM
open scoped Matrix

/-! ### Binary-encoded `ZMod p` field operations -/

/-- Binary-encoded `FieldOps ℕ` for `ZMod p`, overriding only `inv` on `Cslib.FieldOps.zmodOps`
with `BinaryGcd.modInv` so every operation runs in time polynomial in `log p`. Kept separate from
`zmodOps` in `CslibFrontier/Computability/PolyTime/FieldOps.lean` to avoid pulling `Nat.Gcd` and
`BinaryDiv` into `FieldOps.lean`'s transitive importers. -/
@[expose] def zmodBinOps (p : ℕ) : FieldOps ℕ :=
  { zmodOps p with inv a := BinaryGcd.modInv a (p - 1 + 1) }

private theorem encNat_length_mod_posMod_le (p a : ℕ) :
    (encNat (a % (p - 1 + 1))).length ≤ (encNat p).length := by
  have hlt := Nat.mod_lt a (by omega : 0 < p - 1 + 1)
  exact length_encNat_mono (by omega)

/-- Ring-homomorphism correctness of `zmodBinOps p` into `ZMod p` for every nonzero modulus `p`. -/
theorem zmodBinOps_ringLawful {p : ℕ} [NeZero p] :
    (zmodBinOps p).RingLawful (Nat.cast : ℕ → ZMod p) :=
  let hz := zmodOps_ringLawful (p := p)
  { toRing_zero := hz.toRing_zero, toRing_one := hz.toRing_one, toRing_norm := hz.toRing_norm
    toRing_add := hz.toRing_add, toRing_sub := hz.toRing_sub, toRing_mul := hz.toRing_mul }

/-- Field correctness of `zmodBinOps p` into `ZMod p` for every prime `p`. -/
theorem zmodBinOps_lawful {p : ℕ} [Fact p.Prime] :
    (zmodBinOps p).Lawful (Nat.cast : ℕ → ZMod p) p := by
  have hp : p.Prime := Fact.out
  have hz := zmodOps_lawful (p := p)
  refine
    { toRingLawful := zmodBinOps_ringLawful, norm_eq_iff := hz.norm_eq_iff
      toField_inv := fun {a} ha => ?_, toField_node_zero := hz.toField_node_zero
      toField_node_one := hz.toField_node_one, node_injOn := hz.node_injOn }
  have hcop : Nat.Coprime a p :=
    (hp.coprime_iff_not_dvd.2 fun hdvd => ha ((ZMod.natCast_eq_zero_iff a p).2 hdvd)).symm
  simpa only [zmodBinOps, Nat.sub_add_cancel hp.pos] using
    BinaryGcd.natCast_modInv_eq_inv hp.pos hcop

/-- Polynomial-time certificate for `zmodBinOps` on binary naturals `encNat`. -/
theorem zmodBinOps_isPolyTime : FieldOps.IsPolyTime zmodBinOps encNat encNat := by
  open ComputableInPolyTime in
  refine
    { zero_pt := const 0, one_pt := by polytime [zmodBinOps, zmodOps]
      norm_pt := by polytime [zmodBinOps, zmodOps], inv_pt := by polytime [zmodBinOps]
      add_pt := by polytime [zmodBinOps, zmodOps, encBinOpArgs]
      sub_pt := by polytime [zmodBinOps, zmodOps, encBinOpArgs]
      mul_pt := by polytime [zmodBinOps, zmodOps, encBinOpArgs]
      node_pt := unary_to_binary.comp (snd encNat encUnary)
      elemBound := ⟨fun p => (encNat p).length, PolyBounded.self, encNat_length_mod_posMod_le,
        fun p _ _ => encNat_length_mod_posMod_le p _, fun p _ _ => encNat_length_mod_posMod_le p _,
        fun p _ _ => encNat_length_mod_posMod_le p _⟩ }

/-! ### Binary exponentiation, natural casting, dot product, and kernel elimination -/

section Ops

variable {α : Type}

/-- Binary square-and-multiply exponentiation `a ^ e` using `ops.mul` and `ops.one`. -/
@[expose] def pow (ops : FieldOps α) (a : α) (e : ℕ) : α :=
  e.bits.reverse.foldl
    (fun acc bit => if bit then ops.mul (ops.mul acc acc) a else ops.mul acc acc) ops.one

/-- Characteristic-free binary double-and-add natural cast `(n : R)` using `ops.add`, `ops.zero`,
and `ops.one`. -/
@[expose] def natCast (ops : FieldOps α) (n : ℕ) : α :=
  n.bits.reverse.foldl
    (fun acc bit => if bit then ops.add (ops.add acc acc) ops.one else ops.add acc acc) ops.zero

/-- Dot product of two representative lists, truncating to the shorter length. -/
@[expose] def dot (ops : FieldOps α) (u v : List α) : α :=
  (List.range (min u.length v.length)).foldl
    (fun acc i => ops.add acc (ops.mul (u.getD i ops.zero) (v.getD i ops.zero))) ops.zero

/-- One straight-line Gaussian kernel elimination step on candidate basis `N` along row `a`,
mirroring `Cslib.LinearAlgebra.kernelStep`. -/
@[expose] def kernelStep [DecidableEq α] (ops : FieldOps α)
    (a : List α) (N : List (List α)) : List (List α) :=
  let b := N.map (ops.dot a)
  let z0 := ops.norm ops.zero
  ((List.range b.length).find? fun j => !decide (ops.norm (b.getD j ops.zero) = z0)).elim N
    fun j =>
      let P := N.getD j []
      let invβ := ops.inv (b.getD j ops.zero)
      (List.range N.length).map fun i =>
        let c := ops.mul (b.getD i ops.zero) invβ
        let ni := N.getD i []
        (List.range ni.length).map fun col =>
          ops.sub (ni.getD col ops.zero) (ops.mul c (P.getD col ops.zero))

/-- Full candidate kernel basis `N` computed over `ops` by folding `ops.kernelStep` over `rows`
starting from the `cols × cols` identity matrix. -/
@[expose] def kernelBasisWord [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (rows : List (List α)) : List (List α) :=
  let init := (List.range cols).map fun i =>
    (List.range cols).map fun j => if i = j then ops.one else ops.zero
  rows.foldl (fun acc a => ops.kernelStep a acc) init

/-- Straight-line Gaussian kernel vector extraction over `ops` for a matrix with `cols` columns
and rows `rows`, mirroring `Cslib.LinearAlgebra.kernelVec`. -/
@[expose] def kernelVec [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (rows : List (List α)) : List α :=
  let N := ops.kernelBasisWord cols rows
  let z0 := ops.norm ops.zero
  ((List.range N.length).find? fun i =>
    (N.getD i []).any fun v => !decide (ops.norm v = z0)).elim
    (List.replicate cols ops.zero) fun i => N.getD i []

/-- Straight-line extraction over `ops` of a kernel vector whose coordinate `j` is normalized to
`1`, mirroring `Cslib.LinearAlgebra.kernelVecAt`. Returns the zero vector when no kernel vector
has a nonzero `j`-th entry. -/
@[expose] def kernelVecAtWord [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (rows : List (List α)) (j : ℕ) : List α :=
  let basis := ops.kernelBasisWord cols rows
  let z0 := ops.norm ops.zero
  ((List.range basis.length).find? fun i =>
    !decide (ops.norm ((basis.getD i []).getD j ops.zero) = z0)).elim
    (List.replicate cols ops.zero)
    fun i =>
      let row := basis.getD i []
      row.map (ops.mul (ops.inv (row.getD j ops.zero)))

/-- Straight-line left linear solver `w ᵥ* M = b` over `ops`, mirroring
`Cslib.LinearAlgebra.vecMulSolve`. Given `rows` representing `M : Fin rows.length → Fin cols → F`
and target `b : List α`, returns a vector of length `rows.length`. -/
@[expose] def vecMulSolveWord [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (rows : List (List α)) (b : List α) : List α :=
  let augCols := (List.range cols).map fun l =>
    b.getD l ops.zero :: rows.map fun row => row.getD l ops.zero
  let sol := ops.kernelVecAtWord (rows.length + 1) augCols 0
  (List.range rows.length).map fun k => ops.sub ops.zero (sol.getD (k + 1) ops.zero)

private def MatrixInv (P : α → Prop) (cols : ℕ) (N : List (List α)) : Prop :=
  N.length = cols ∧ ∀ row ∈ N, row.length = cols ∧ ∀ v ∈ row, P v

private theorem matrixInv_init (ops : FieldOps α) {P : α → Prop}
    (hzero : P ops.zero) (hone : P ops.one) (cols : ℕ) :
    MatrixInv P cols ((List.range cols).map fun i =>
      (List.range cols).map fun j => if i = j then ops.one else ops.zero) := by
  exact ⟨by simp, fun _ hrow => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hrow
    exact ⟨by simp, fun _ hv => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hv
      split_ifs <;> assumption⟩⟩

private theorem matrixInv_kernelStep [DecidableEq α] (ops : FieldOps α) {P : α → Prop}
    (hsub : ∀ x y, P (ops.sub x y)) {cols : ℕ} (a : List α) {N : List (List α)}
    (hN : MatrixInv P cols N) : MatrixInv P cols (ops.kernelStep a N) := by
  dsimp only [kernelStep]
  cases hfind : (List.range (N.map (ops.dot a)).length).find? _ with
  | none => exact hN
  | some j =>
    refine ⟨by simp [hN.1], fun row hrow => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hrow
    have hilt : i < N.length := List.mem_range.1 hi
    have hni : (N.getD i []).length = cols :=
      List.getD_eq_getElem N [] hilt ▸ (hN.2 N[i] (List.getElem_mem hilt)).1
    exact ⟨by simp only [List.length_map, List.length_range, hni], fun _ hv => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hv
      exact hsub _ _⟩

private theorem matrixInv_kernelBasisWord [DecidableEq α] (ops : FieldOps α) {P : α → Prop}
    (hzero : P ops.zero) (hone : P ops.one) (hsub : ∀ x y, P (ops.sub x y))
    (cols : ℕ) (rows : List (List α)) : MatrixInv P cols (ops.kernelBasisWord cols rows) :=
  rows.foldlRecOn (motive := MatrixInv P cols) _ (matrixInv_init ops hzero hone cols)
    fun _ hN a _ => matrixInv_kernelStep ops hsub a hN

private theorem kernelVec_inv [DecidableEq α] (ops : FieldOps α) {P : α → Prop}
    (hzero : P ops.zero) (hone : P ops.one) (hsub : ∀ x y, P (ops.sub x y))
    (cols : ℕ) (rows : List (List α)) :
    (ops.kernelVec cols rows).length = cols ∧ ∀ v ∈ ops.kernelVec cols rows, P v := by
  have hinv := matrixInv_kernelBasisWord ops hzero hone hsub cols rows
  dsimp only [kernelVec]
  cases hfind : (List.range _).find? _ with
  | none => exact ⟨by simp, fun _ hv => (List.mem_replicate.1 hv).2 ▸ hzero⟩
  | some i =>
    have hilt := List.mem_range.1 (List.mem_of_find?_eq_some hfind)
    rw [Option.elim_some, List.getD_eq_getElem _ _ hilt]
    exact hinv.2 _ (List.getElem_mem hilt)

/-- `ops.kernelVec cols rows` always has length `cols`. -/
@[simp] theorem length_kernelVec [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (rows : List (List α)) : (ops.kernelVec cols rows).length = cols :=
  (kernelVec_inv ops (P := fun _ => True) trivial trivial (fun _ _ => trivial) cols rows).1

/-- Every entry of `ops.kernelVec cols rows` satisfies any predicate preserved by `ops.zero`,
`ops.one`, and `ops.sub`. -/
theorem mem_kernelVec_closed [DecidableEq α] (ops : FieldOps α) {P : α → Prop}
    (hzero : P ops.zero) (hone : P ops.one) (hsub : ∀ x y, P (ops.sub x y))
    (cols : ℕ) (rows : List (List α)) {v : α} (hv : v ∈ ops.kernelVec cols rows) : P v :=
  (kernelVec_inv ops hzero hone hsub cols rows).2 v hv

/-- Every vector in `ops.kernelBasisWord cols rows` has length `cols`, as does the outer list. -/
theorem length_kernelBasisWord [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (rows : List (List α)) :
    (ops.kernelBasisWord cols rows).length = cols ∧
      ∀ row ∈ ops.kernelBasisWord cols rows, row.length = cols :=
  let h := matrixInv_kernelBasisWord ops (P := fun _ => True) trivial trivial (fun _ _ => trivial)
    cols rows
  ⟨h.1, fun r hr => (h.2 r hr).1⟩

/-- `ops.kernelVecAtWord cols rows j` always has length `cols`. -/
@[simp] theorem length_kernelVecAtWord [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (rows : List (List α)) (j : ℕ) :
    (ops.kernelVecAtWord cols rows j).length = cols := by
  have hlen := length_kernelBasisWord ops cols rows
  dsimp only [kernelVecAtWord]
  cases hfind : (List.range (ops.kernelBasisWord cols rows).length).find? _ with
  | none => simp
  | some i =>
    have hi : i < (ops.kernelBasisWord cols rows).length :=
      List.mem_range.1 (List.mem_of_find?_eq_some hfind)
    simp only [Option.elim_some, List.length_map, List.getD_eq_getElem _ _ hi]
    exact hlen.2 _ (List.getElem_mem hi)

/-- Every entry of `ops.kernelVecAtWord cols rows j` satisfies any predicate closed under
`ops.zero` and `ops.mul`. -/
theorem mem_kernelVecAtWord_closed [DecidableEq α] (ops : FieldOps α) {P : α → Prop}
    (h0 : P ops.zero) (hmul : ∀ x y, P (ops.mul x y))
    (cols : ℕ) (rows : List (List α)) (j : ℕ) {v : α}
    (hv : v ∈ ops.kernelVecAtWord cols rows j) : P v := by
  dsimp only [kernelVecAtWord] at hv
  cases hopt : (List.range (ops.kernelBasisWord cols rows).length).find? _ with
  | none =>
    rw [hopt, Option.elim_none] at hv
    exact (List.mem_replicate.1 hv).2 ▸ h0
  | some i =>
    rw [hopt, Option.elim_some] at hv
    rcases List.mem_map.1 hv with ⟨y, _, rfl⟩
    exact hmul _ y

/-- `ops.vecMulSolveWord cols rows b` always has length `rows.length`. -/
@[simp] theorem length_vecMulSolveWord [DecidableEq α] (ops : FieldOps α)
    (cols : ℕ) (rows : List (List α)) (b : List α) :
    (ops.vecMulSolveWord cols rows b).length = rows.length := by
  simp [vecMulSolveWord]

/-- Every entry of `ops.vecMulSolveWord cols rows b` satisfies any predicate closed under
`ops.sub`. -/
theorem mem_vecMulSolveWord_closed [DecidableEq α] (ops : FieldOps α) {P : α → Prop}
    (hsub : ∀ x y, P (ops.sub x y))
    (cols : ℕ) (rows : List (List α)) (b : List α) {v : α}
    (hv : v ∈ ops.vecMulSolveWord cols rows b) : P v := by
  unfold vecMulSolveWord at hv
  rcases List.mem_map.1 hv with ⟨_, _, rfl⟩
  exact hsub _ _

end Ops

section ZModBinBounds

/-- `(zmodBinOps q).zero < q` whenever `0 < q`. -/
theorem zmodBinOps_zero_lt {q : ℕ} (hq : 0 < q) : (zmodBinOps q).zero < q :=
  hq

/-- `(zmodBinOps q).one < q` whenever `0 < q`. -/
theorem zmodBinOps_one_lt {q : ℕ} (hq : 0 < q) : (zmodBinOps q).one < q := by
  simpa [zmodBinOps, zmodOps, Nat.sub_add_cancel hq] using Nat.mod_lt 1 hq

/-- `(zmodBinOps q).norm a < q` whenever `0 < q`. -/
theorem zmodBinOps_norm_lt {q : ℕ} (hq : 0 < q) (a : ℕ) : (zmodBinOps q).norm a < q := by
  simpa [zmodBinOps, zmodOps, Nat.sub_add_cancel hq] using Nat.mod_lt a hq

/-- `(zmodBinOps q).add a b < q` whenever `0 < q`. -/
theorem zmodBinOps_add_lt {q : ℕ} (hq : 0 < q) (a b : ℕ) : (zmodBinOps q).add a b < q := by
  simpa [zmodBinOps, zmodOps, Nat.sub_add_cancel hq] using Nat.mod_lt _ hq

/-- `(zmodBinOps q).sub a b < q` whenever `0 < q`. -/
theorem zmodBinOps_sub_lt {q : ℕ} (hq : 0 < q) (a b : ℕ) : (zmodBinOps q).sub a b < q := by
  simpa [zmodBinOps, zmodOps, Nat.sub_add_cancel hq] using Nat.mod_lt _ hq

/-- `(zmodBinOps q).mul a b < q` whenever `0 < q`. -/
theorem zmodBinOps_mul_lt {q : ℕ} (hq : 0 < q) (a b : ℕ) : (zmodBinOps q).mul a b < q := by
  simpa [zmodBinOps, zmodOps, Nat.sub_add_cancel hq] using Nat.mod_lt _ hq

/-- `(zmodBinOps q).dot u v < q` whenever `0 < q`. -/
theorem zmodBinOps_dot_lt {q : ℕ} (hq : 0 < q) (u v : List ℕ) : (zmodBinOps q).dot u v < q := by
  unfold dot
  induction (List.range (min u.length v.length)) using List.reverseRecOn with
  | nil => exact zmodBinOps_zero_lt hq
  | append_singleton _ _ _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact zmodBinOps_add_lt hq _ _

end ZModBinBounds

/-! ### Algebraic correctness of `pow`, `natCast`, `dot`, and `kernelVec` -/

namespace RingLawful

variable {α : Type} {R : Type*} [CommRing R] {ops : FieldOps α} {toRing : α → R}

omit [CommRing R] in
private theorem foldl_bits_eq {f : ℕ → R} {step : α → Bool → α} {init : α}
    (h0 : toRing init = f 0)
    (hs : ∀ acc b k, toRing acc = f k → toRing (step acc b) = f (2 * k + b.toNat)) (n : ℕ) :
    toRing (n.bits.reverse.foldl step init) = f n := by
  suffices ∀ w, toRing (w.foldl step init) = f (Cslib.BitString.binaryValue w) by
    simpa [Cslib.BitString.binaryValue_reverse_bits] using this n.bits.reverse
  intro w
  induction w using List.reverseRecOn with
  | nil => simpa [Cslib.BitString.binaryValue] using h0
  | append_singleton w b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Cslib.BitString.binaryValue_snoc]
    exact hs _ b _ ih

/-- `ops.pow a e` represents `(toRing a) ^ e` in any commutative ring. -/
theorem toRing_pow (h : ops.RingLawful toRing) (a : α) (e : ℕ) :
    toRing (ops.pow a e) = (toRing a) ^ e :=
  foldl_bits_eq (f := (toRing a ^ ·)) (by simp [h.toRing_one])
    (fun _ b _ ih => by cases b <;> simp [h.toRing_mul, ih, pow_add, two_mul]) e

/-- `ops.natCast n` represents `(n : R)` in any commutative ring, regardless of characteristic. -/
theorem toRing_natCast (h : ops.RingLawful toRing) (n : ℕ) :
    toRing (ops.natCast n) = (n : R) :=
  foldl_bits_eq (f := Nat.cast) (by simp [h.toRing_zero])
    (fun _ b _ ih => by cases b <;> simp [h.toRing_add, h.toRing_one, ih, two_mul, add_assoc]) n

/-- `ops.dot u v` represents the dot product of `u` and `v` over `Fin cols` whenever
`min u.length v.length ≤ cols` (entries past a list's length default to `ops.zero`). -/
theorem toRing_dot (h : ops.RingLawful toRing) {cols : ℕ} (u v : List α)
    (hmin : min u.length v.length ≤ cols) :
    toRing (ops.dot u v) =
      (fun j : Fin cols => toRing (u.getD j.val ops.zero)) ⬝ᵥ
        (fun j : Fin cols => toRing (v.getD j.val ops.zero)) := by
  have hpref : ∀ k : ℕ, toRing ((List.range k).foldl
      (fun acc i => ops.add acc (ops.mul (u.getD i ops.zero) (v.getD i ops.zero))) ops.zero) =
      ∑ i ∈ range k, toRing (u.getD i ops.zero) * toRing (v.getD i ops.zero) := fun k => by
    induction k with
    | zero => simp [h.toRing_zero]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        h.toRing_add, h.toRing_mul, ih, sum_range_succ]
  rw [dot, hpref, dotProduct,
    Fin.sum_univ_eq_sum_range (fun i => toRing (u.getD i ops.zero) * toRing (v.getD i ops.zero))]
  exact Finset.sum_subset (Finset.range_mono hmin) fun i _ hnot => by
    by_cases hu : u.length ≤ i
    · rw [List.getD_eq_default u ops.zero hu, h.toRing_zero, zero_mul]
    · have hv : v.length ≤ i := Nat.le_of_not_lt fun hlt =>
        hnot (Finset.mem_range.2 (lt_min (Nat.lt_of_not_le hu) hlt))
      rw [List.getD_eq_default v ops.zero hv, h.toRing_zero, mul_zero]

end RingLawful

namespace Lawful

variable {α : Type} {F : Type*} [Field F] {ops : FieldOps α} {toField : α → F} {q : ℕ}

private def RepresentsMatrix (ops : FieldOps α) (toField : α → F) {cols : ℕ}
    (N : List (List α)) (NF : Fin cols → Fin cols → F) : Prop :=
  N.length = cols ∧ ∀ i : Fin cols, (N.getD i.val []).length = cols ∧
    ∀ j : Fin cols, toField ((N.getD i.val []).getD j.val ops.zero) = NF i j

private theorem find?_range_firstFlags {M : Type*} [AddCommMonoid M] [Module F M] [DecidableEq F]
    {n : ℕ} {p : ℕ → Bool} {b : Fin n → F} (g : Fin n → M)
    (hp : ∀ i : Fin n, p i.val = decide (b i ≠ 0)) :
    ((List.range n).find? p = none ∧ ∑ i, LinearAlgebra.firstFlags b i • g i = 0) ∨
      ∃ j : Fin n, (List.range n).find? p = some j.val ∧ b j ≠ 0 ∧
        ∑ i, LinearAlgebra.firstFlags b i • g i = g j := by
  rcases LinearAlgebra.sum_firstFlags_smul_eq b g with ⟨hb0, hsum⟩ | ⟨j, hjne, hjlt, hsum⟩
  · refine Or.inl ⟨List.find?_range_eq_none.2 fun i hi => ?_, hsum⟩
    simp [hp ⟨i, hi⟩, hb0]
  · refine Or.inr ⟨j, List.find?_range_eq_some.2 ⟨?_, List.mem_range.2 j.isLt, fun i hi => ?_⟩,
      hjne, hsum⟩
    · simpa [hp j] using hjne
    · simp [hp ⟨i, hi.trans j.isLt⟩, hjlt ⟨i, hi.trans j.isLt⟩ hi]

private theorem representsMatrix_kernelStep [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) {cols : ℕ} (a : List α) {N : List (List α)}
    {NF : Fin cols → Fin cols → F} (hN : RepresentsMatrix ops toField N NF) :
    RepresentsMatrix ops toField (ops.kernelStep a N)
      (LinearAlgebra.kernelStep (fun j : Fin cols => toField (a.getD j.val ops.zero)) NF) := by
  set aF : Fin cols → F := fun j => toField (a.getD j.val ops.zero)
  set bF := LinearAlgebra.rowValues aF NF
  have hb : ∀ i : Fin cols, toField ((N.map (ops.dot a)).getD i.val ops.zero) = bF i := fun i => by
    have hi : i.val < N.length := hN.1.symm ▸ i.isLt
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map,
      ← List.getD_eq_getElem N [] hi,
      h.toRingLawful.toRing_dot a _ ((Nat.min_le_right _ _).trans (hN.2 i).1.le)]
    exact congrArg (aF ⬝ᵥ ·) (funext (hN.2 i).2)
  dsimp only [kernelStep]
  rw [show (N.map (ops.dot a)).length = cols by simp [hN.1]]
  rcases find?_range_firstFlags (b := bF) NF
      (p := fun j => !decide (ops.norm ((N.map (ops.dot a)).getD j ops.zero) = ops.norm ops.zero))
      (fun i => by
        rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
          h.norm_eq_iff, h.toRing_zero, hb i]) with
    ⟨hfind, hpiv⟩ | ⟨j₀, hfind, hj₀ne, hpiv⟩
  · rw [hfind, Option.elim_none]
    refine ⟨hN.1, fun i => ⟨(hN.2 i).1, fun j => ?_⟩⟩
    rw [(hN.2 i).2 j, LinearAlgebra.kernelStep, show LinearAlgebra.pivotVec aF NF = 0 from hpiv]
    simp
  · rw [hfind, Option.elim_some]
    have hinv : toField (ops.inv ((N.map (ops.dot a)).getD j₀.val ops.zero)) = (bF j₀)⁻¹ := by
      rw [h.toField_inv (hb j₀ ▸ hj₀ne), hb j₀]
    refine ⟨by simp [hN.1], fun i => ?_⟩
    have hiN : i.val < N.length := hN.1.symm ▸ i.isLt
    refine ⟨by rw [List.getD_map_range _ _ hiN, List.length_map, List.length_range, (hN.2 i).1],
      fun j => ?_⟩
    rw [List.getD_map_range _ _ hiN, List.getD_map_range _ _ ((hN.2 i).1.symm ▸ j.isLt),
      h.toRing_sub, h.toRing_mul, h.toRing_mul, (hN.2 i).2 j, (hN.2 j₀).2 j, hb i, hinv]
    simp only [LinearAlgebra.kernelStep, show LinearAlgebra.pivotVec aF NF = NF j₀ from hpiv,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    rfl

private theorem representsMatrix_foldl [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) (cols : ℕ) (rows : List (List α)) (k : ℕ) (hk : k ≤ rows.length) :
    RepresentsMatrix ops toField
      ((rows.take k).foldl (fun acc a => ops.kernelStep a acc)
        ((List.range cols).map fun i =>
          (List.range cols).map fun j => if i = j then ops.one else ops.zero))
      (LinearAlgebra.kernelBasisUpTo
        (Matrix.of fun (r : Fin rows.length) (c : Fin cols) =>
          toField (rows[r].getD c.val ops.zero)) k) := by
  induction k with
  | zero =>
    simp only [List.take_zero, List.foldl_nil]
    refine ⟨by simp, fun i => ⟨by simp [i.isLt], fun j => ?_⟩⟩
    rw [List.getD_map_range _ _ i.isLt, List.getD_map_range _ _ j.isLt]
    simp only [LinearAlgebra.kernelBasisUpTo, Pi.single_apply]
    by_cases hij : i = j
    · simp [hij, h.toRing_one]
    · simp [hij, Fin.val_inj, Ne.symm hij, h.toRing_zero]
  | succ k ih =>
    have hklt : k < rows.length := hk
    rw [List.take_succ_eq_append_getElem hklt, List.foldl_append, List.foldl_cons, List.foldl_nil,
      LinearAlgebra.kernelBasisUpTo, dite_eq_left hklt]
    exact representsMatrix_kernelStep h rows[k] (ih (Nat.le_of_succ_le hk))

private theorem any_ne_norm_zero_eq [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) {cols : ℕ} {row : List α} {v : Fin cols → F}
    (hlen : row.length = cols) (hent : ∀ j : Fin cols, toField (row.getD j.val ops.zero) = v j) :
    (row.any fun x => !decide (ops.norm x = ops.norm ops.zero)) = decide (v ≠ 0) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  refine ⟨fun ⟨_, hx, hne⟩ hv0 => ?_, fun hv0 => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hx
    simp [h.norm_eq_iff, h.toRing_zero, List.getD_eq_getElem _ _ hj ▸ hent ⟨j, hlen ▸ hj⟩, hv0]
      at hne
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
    have hjl : j.val < row.length := hlen.symm ▸ j.isLt
    exact ⟨row[j.val], List.getElem_mem hjl, by
      simpa [h.norm_eq_iff, h.toRing_zero, List.getD_eq_getElem _ _ hjl ▸ hent j] using hj⟩

private theorem representsMatrix_kernelBasisWord [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) (cols : ℕ) (rows : List (List α)) :
    RepresentsMatrix ops toField (ops.kernelBasisWord cols rows)
      (LinearAlgebra.kernelBasis (Matrix.of fun (i : Fin rows.length) (j : Fin cols) =>
        toField (rows[i].getD j.val ops.zero))) := by
  have := representsMatrix_foldl h cols rows rows.length le_rfl
  rwa [List.take_length] at this

/-- Exact entrywise agreement of `ops.kernelVec cols rows` (mapped via `toField`) with
`Cslib.LinearAlgebra.kernelVec` on the decoded matrix. -/
theorem map_toField_kernelVec [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) (cols : ℕ) (rows : List (List α)) :
    (ops.kernelVec cols rows).map toField =
      List.ofFn (LinearAlgebra.kernelVec
        (Matrix.of fun (i : Fin rows.length) (j : Fin cols) =>
          toField (rows[i].getD j.val ops.zero))) := by
  set A : Matrix (Fin rows.length) (Fin cols) F :=
    Matrix.of fun i j => toField (rows[i].getD j.val ops.zero)
  dsimp only [kernelVec]
  set N := ops.kernelBasisWord cols rows
  have hN : RepresentsMatrix ops toField N (LinearAlgebra.kernelBasis A) :=
    representsMatrix_kernelBasisWord h cols rows
  rw [hN.1]
  rcases find?_range_firstFlags
      (b := fun i => if LinearAlgebra.kernelBasis A i = 0 then (0 : F) else 1)
      (LinearAlgebra.kernelBasis A)
      (p := fun i => (N.getD i []).any fun v => !decide (ops.norm v = ops.norm ops.zero))
      (fun i => by
        rw [any_ne_norm_zero_eq h (hN.2 i).1 (hN.2 i).2]
        split_ifs <;> simp [*]) with
    ⟨hfind, hkv⟩ | ⟨j₀, hfind, _, hkv⟩
  · rw [hfind, Option.elim_none, show LinearAlgebra.kernelVec A = 0 from hkv]
    refine List.ext_getElem (by simp) fun col hcol _ => ?_
    simp [h.toRing_zero]
  · rw [hfind, Option.elim_some,
      show LinearAlgebra.kernelVec A = LinearAlgebra.kernelBasis A j₀ from hkv]
    refine List.ext_getElem (by rw [List.length_map, (hN.2 j₀).1, List.length_ofFn])
      fun col hcol _ => ?_
    have hcol' : col < (N.getD j₀.val []).length := by simpa using hcol
    rw [List.getElem_map, ← List.getD_eq_getElem _ ops.zero hcol',
      (hN.2 j₀).2 ⟨col, (hN.2 j₀).1 ▸ hcol'⟩, List.getElem_ofFn]

/-- Exact entrywise agreement of `ops.kernelVecAtWord cols rows j.val` (mapped via `toField`) with
`Cslib.LinearAlgebra.kernelVecAt` on the decoded matrix. -/
theorem map_toField_kernelVecAtWord [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) (cols : ℕ) (rows : List (List α)) (j : Fin cols) :
    (ops.kernelVecAtWord cols rows j.val).map toField =
      List.ofFn (LinearAlgebra.kernelVecAt
        (Matrix.of fun (i : Fin rows.length) (c : Fin cols) =>
          toField (rows[i].getD c.val ops.zero)) j) := by
  set A : Matrix (Fin rows.length) (Fin cols) F :=
    Matrix.of fun i c => toField (rows[i].getD c.val ops.zero)
  have hB := representsMatrix_kernelBasisWord h cols rows
  dsimp only [kernelVecAtWord]
  rw [hB.1]
  rcases find?_range_firstFlags (b := fun i : Fin cols => LinearAlgebra.kernelBasis A i j)
      (LinearAlgebra.kernelBasis A)
      (p := fun i => !decide (ops.norm (((ops.kernelBasisWord cols rows).getD i []).getD
        j.val ops.zero) = ops.norm ops.zero))
      (fun i => by
        rw [Bool.eq_iff_iff, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
          h.norm_eq_iff, h.toRing_zero, (hB.2 i).2 j]) with
    ⟨hfind, hpiv⟩ | ⟨i₀, hfind, hi₀_ne, hpiv⟩
  · rw [hfind, Option.elim_none]
    have hkv : LinearAlgebra.kernelVecAt A j = 0 := by
      simp [LinearAlgebra.kernelVecAt, LinearAlgebra.kernelPivotAt, hpiv]
    rw [hkv]
    refine List.ext_getElem (by simp) fun col hcol _ => ?_
    simp [h.toRing_zero]
  · rw [hfind, Option.elim_some]
    have hinv : toField (ops.inv (((ops.kernelBasisWord cols rows).getD i₀.val []).getD j.val
        ops.zero)) = (LinearAlgebra.kernelBasis A i₀ j)⁻¹ := by
      rw [h.toField_inv (((hB.2 i₀).2 j).symm ▸ hi₀_ne), (hB.2 i₀).2 j]
    refine List.ext_getElem (by simp only [List.length_map, (hB.2 i₀).1, List.length_ofFn])
      fun col hcol _ => ?_
    have hcol' : col < ((ops.kernelBasisWord cols rows).getD i₀.val []).length := by
      simpa using hcol
    rw [List.getElem_map, List.getElem_map, ← List.getD_eq_getElem _ ops.zero hcol',
      h.toRing_mul, hinv, (hB.2 i₀).2 ⟨col, (hB.2 i₀).1 ▸ hcol'⟩, List.getElem_ofFn]
    dsimp only [LinearAlgebra.kernelVecAt]
    rw [show LinearAlgebra.kernelPivotAt A j = LinearAlgebra.kernelBasis A i₀ from hpiv,
      Pi.smul_apply, smul_eq_mul]

/-- Entrywise decoded agreement between `ops.kernelVecAtWord cols rows j.val` and
`Cslib.LinearAlgebra.kernelVecAt`. -/
theorem toField_getD_kernelVecAtWord [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) (cols : ℕ) (rows : List (List α)) (j c : Fin cols) :
    toField ((ops.kernelVecAtWord cols rows j.val).getD c.val ops.zero) =
      LinearAlgebra.kernelVecAt
        (Matrix.of fun (i : Fin rows.length) (col : Fin cols) =>
          toField (rows[i].getD col.val ops.zero)) j c := by
  have hc : c.val < (ops.kernelVecAtWord cols rows j.val).length := by simp
  have hget := congrArg (fun l => l[c.val]?) (h.map_toField_kernelVecAtWord cols rows j)
  rw [List.getD_eq_getElem _ _ hc]
  simpa [List.getElem?_map, List.getElem?_eq_getElem hc, List.getElem?_ofFn, c.isLt] using hget

/-- Exact entrywise agreement of `ops.vecMulSolveWord cols rows b` (mapped via `toField`) with
`Cslib.LinearAlgebra.vecMulSolve` on the decoded matrix and target vector. -/
theorem map_toField_vecMulSolveWord [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) (cols : ℕ) (rows : List (List α)) (b : List α) :
    (ops.vecMulSolveWord cols rows b).map toField =
      List.ofFn (LinearAlgebra.vecMulSolve
        (Matrix.of fun (i : Fin rows.length) (c : Fin cols) =>
          toField (rows[i].getD c.val ops.zero))
        (fun c : Fin cols => toField (b.getD c.val ops.zero))) := by
  let M : Matrix (Fin rows.length) (Fin cols) F :=
    Matrix.of fun i c => toField (rows[i].getD c.val ops.zero)
  let bF : Fin cols → F := fun c => toField (b.getD c.val ops.zero)
  let augCols : List (List α) := (List.range cols).map fun l =>
    b.getD l ops.zero :: rows.map fun row => row.getD l ops.zero
  have haug_len : augCols.length = cols := by simp [augCols]
  have haug_eq (l : Fin augCols.length) (k : Fin (rows.length + 1)) :
      toField (augCols[l].getD k.val ops.zero) =
        LinearAlgebra.vecMulSolveMatrix M bF (l.cast haug_len) k := by
    simp only [augCols]
    refine Fin.cases ?_ (fun r => ?_) k
    · simp [LinearAlgebra.vecMulSolveMatrix, bF]
    · simp [LinearAlgebra.vecMulSolveMatrix, M, r.isLt]
  have hker := h.map_toField_kernelVecAtWord (rows.length + 1) augCols 0
  have h0 : ((0 : Fin (rows.length + 1)) : ℕ) = 0 := rfl
  rw [h0] at hker
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  have hk' : k < rows.length := by simpa using hk
  have hsol_len : k + 1 < (ops.kernelVecAtWord (rows.length + 1) augCols 0).length := by simp [hk']
  have hsol := congrArg (fun xs => xs[k + 1]?) hker
  rw [List.getElem?_map, List.getElem?_eq_getElem hsol_len, Option.map_some, List.getElem?_ofFn,
    dite_eq_left (Nat.succ_lt_succ hk')] at hsol
  have hmat :
      LinearAlgebra.kernelVecAt
          (Matrix.of fun (l : Fin augCols.length) (c : Fin (rows.length + 1)) =>
            toField (augCols[l].getD c.val ops.zero))
          0 ⟨k + 1, Nat.succ_lt_succ hk'⟩ =
        LinearAlgebra.kernelVecAt (LinearAlgebra.vecMulSolveMatrix M bF) 0
          (Fin.succ ⟨k, hk'⟩) :=
    LinearAlgebra.kernelVecAt_reindex haug_len rfl
      (Matrix.of fun (l : Fin augCols.length) (c : Fin (rows.length + 1)) =>
        toField (augCols[l].getD c.val ops.zero))
      (LinearAlgebra.vecMulSolveMatrix M bF) 0 0 rfl haug_eq ⟨k + 1, Nat.succ_lt_succ hk'⟩
  dsimp only [vecMulSolveWord] at hk ⊢
  rw [List.getElem_map, List.getElem_map, List.getElem_range, h.toRing_sub, h.toRing_zero,
    zero_sub, List.getD_eq_getElem _ _ hsol_len, Option.some.inj hsol, hmat, List.getElem_ofFn]
  rfl

/-- Entrywise decoded agreement between `ops.vecMulSolveWord cols rows b` and
`Cslib.LinearAlgebra.vecMulSolve`. -/
theorem toField_getD_vecMulSolveWord [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) (cols : ℕ) (rows : List (List α)) (b : List α)
    (k : Fin rows.length) :
    toField ((ops.vecMulSolveWord cols rows b).getD k.val ops.zero) =
      LinearAlgebra.vecMulSolve
        (Matrix.of fun (i : Fin rows.length) (c : Fin cols) =>
          toField (rows[i].getD c.val ops.zero))
        (fun c : Fin cols => toField (b.getD c.val ops.zero)) k := by
  have hk : k.val < (ops.vecMulSolveWord cols rows b).length := by simp
  have hget := congrArg (fun l => l[k.val]?) (h.map_toField_vecMulSolveWord cols rows b)
  rw [List.getD_eq_getElem _ _ hk]
  simpa [List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_ofFn, k.isLt] using hget

private theorem toField_getD_kernelVec_eq [DecidableEq α] [DecidableEq F]
    (h : ops.Lawful toField q) (cols : ℕ) (rows : List (List α)) :
    (fun j : Fin cols => toField ((ops.kernelVec cols rows).getD j.val ops.zero)) =
      LinearAlgebra.kernelVec (Matrix.of fun (i : Fin rows.length) (c : Fin cols) =>
        toField (rows[i].getD c.val ops.zero)) := funext fun j => by
  have hjl : j.val < (ops.kernelVec cols rows).length :=
    (ops.length_kernelVec cols rows).symm ▸ j.isLt
  rw [List.getD_eq_getElem _ _ hjl]
  simpa [List.getElem?_eq_getElem, hjl, j.isLt] using
    congrArg (fun l => l[j.val]?) (h.map_toField_kernelVec cols rows)

/-- The decoded vector of `ops.kernelVec cols rows` lies in the kernel of the decoded matrix. -/
theorem mulVec_kernelVec [DecidableEq α] (h : ops.Lawful toField q) (cols : ℕ)
    (rows : List (List α)) :
    (Matrix.of fun (i : Fin rows.length) (j : Fin cols) => toField (rows[i].getD j.val ops.zero)) *ᵥ
      (fun j : Fin cols => toField ((ops.kernelVec cols rows).getD j.val ops.zero)) = 0 := by
  classical
  exact (toField_getD_kernelVec_eq h cols rows).symm ▸ LinearAlgebra.mulVec_kernelVec _

/-- The decoded vector of `ops.kernelVec cols rows` is nonzero whenever the decoded matrix has a
nontrivial kernel. -/
theorem toField_kernelVec_ne_zero [DecidableEq α] (h : ops.Lawful toField q) (cols : ℕ)
    (rows : List (List α))
    (hker : ∃ v : Fin cols → F, v ≠ 0 ∧ (Matrix.of fun (i : Fin rows.length) (j : Fin cols) =>
      toField (rows[i].getD j.val ops.zero)) *ᵥ v = 0) :
    (fun j : Fin cols => toField ((ops.kernelVec cols rows).getD j.val ops.zero)) ≠ 0 := by
  classical
  exact (toField_getD_kernelVec_eq h cols rows).symm ▸ LinearAlgebra.kernelVec_ne_zero _ hker

/-- Whenever `rows.length < cols`, `ops.kernelVec cols rows` has a nonzero decoded entry. -/
theorem exists_ne_zero_kernelVec_of_lt [DecidableEq α] (h : ops.Lawful toField q)
    {cols : ℕ} {rows : List (List α)} (hlt : rows.length < cols) :
    ∃ j : Fin cols, toField ((ops.kernelVec cols rows).getD j.val ops.zero) ≠ 0 :=
  Function.ne_iff.1 <| h.toField_kernelVec_ne_zero cols rows <|
    LinearMap.exists_ne_zero_map_eq_zero_of_card_lt
      (Matrix.of fun (i : Fin rows.length) (j : Fin cols) =>
        toField (rows[i].getD j.val ops.zero)).mulVecLin (by simpa using hlt)

end Lawful

/-! ### Polynomial-time certificates -/

namespace IsPolyTime

open ComputableInPolyTime

variable {π α γ : Type} {ops : π → FieldOps α} {encπ : π ↪ List Bool} {encα : α ↪ List Bool}
  {encIn : γ ↪ List Bool}

attribute [local fun_prop] listGetD_dyn zero one norm inv add sub mul

private lemma foldlBits {s : γ → π} {init : γ → α} {n : γ → ℕ} {step : γ → α → Bool → α}
    {B : π → ℕ} (hs : ComputableInPolyTime s encIn encπ)
    (hinit : ComputableInPolyTime init encIn encα) (hn : ComputableInPolyTime n encIn encNat)
    (hstep : ComputableInPolyTime (fun q : (γ × α) × Bool => step q.1.1 q.1.2 q.2)
      (encProd (encProd encIn encα) encBool) encα)
    (hB : PolyBounded (fun p => (encπ p).length) B)
    (hle : ∀ x acc b, (encα (step x acc b)).length ≤ B (s x)) :
    ComputableInPolyTime (fun x => (n x).bits.reverse.foldl (step x) (init x)) encIn encα :=
  foldlWithInput_of_bounded_growth (encA := encBool) (encL := encBits) hinit
    ⟨by polytime, hstep, inferInstance, inferInstance⟩
    ⟨hB.comp hs.polyBounded_length, fun x acc b _ => (hle x acc b).trans (Nat.le_add_left _ _)⟩

/-- Compositional polynomial-time certificate for `FieldOps.pow` on binary exponents `encNat`. -/
theorem pow (h : IsPolyTime ops encπ encα) {s : γ → π} {a : γ → α} {e : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ) (ha : ComputableInPolyTime a encIn encα)
    (he : ComputableInPolyTime e encIn encNat) :
    ComputableInPolyTime (fun x => (ops (s x)).pow (a x) (e x)) encIn encα :=
  let ⟨_, hB, _, _, _, hmul_le⟩ := h.elemBound
  foldlBits hs (h.one hs) he (by polytime) hB fun x _ b => by
    cases b <;> exact hmul_le (s x) _ _

/-- Compositional polynomial-time certificate for `FieldOps.natCast` on binary naturals `encNat`. -/
theorem natCast (h : IsPolyTime ops encπ encα) {s : γ → π} {n : γ → ℕ}
    (hs : ComputableInPolyTime s encIn encπ) (hn : ComputableInPolyTime n encIn encNat) :
    ComputableInPolyTime (fun x => (ops (s x)).natCast (n x)) encIn encα :=
  let ⟨_, hB, _, hadd_le, _, _⟩ := h.elemBound
  foldlBits hs (h.zero hs) hn (by polytime) hB fun x _ b => by
    cases b <;> exact hadd_le (s x) _ _

/-- Compositional polynomial-time certificate for `FieldOps.dot`. -/
theorem dot (h : IsPolyTime ops encπ encα) {s : γ → π} {u v : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ) (hu : ComputableInPolyTime u encIn (encList encα))
    (hv : ComputableInPolyTime v encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).dot (u x) (v x)) encIn encα := by
  obtain ⟨B, hB, _, hadd_le, _, _⟩ := h.elemBound
  exact foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (step := fun x acc i => (ops (s x)).add acc
      ((ops (s x)).mul ((u x).getD i (ops (s x)).zero) ((v x).getD i (ops (s x)).zero)))
    (by polytime) ⟨by polytime, by polytime, inferInstance, inferInstance⟩
    ⟨hB.comp hs.polyBounded_length, fun x _ _ _ => (hadd_le (s x) _ _).trans (Nat.le_add_left _ _)⟩

attribute [local fun_prop] dot

private theorem decide_ne_norm_zero [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {a : γ → α} (hs : ComputableInPolyTime s encIn encπ)
    (ha : ComputableInPolyTime a encIn encα) :
    ComputableInPolyTime (fun x =>
      !decide ((ops (s x)).norm (a x) = (ops (s x)).norm (ops (s x)).zero)) encIn encBool := by
  have _ := decide_eq' (h.norm hs ha) (h.norm hs (h.zero hs))
  polytime

private theorem kernelStep [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π}
    {a : γ → List α} {N : γ → List (List α)} (hs : ComputableInPolyTime s encIn encπ)
    (ha : ComputableInPolyTime a encIn (encList encα))
    (hN : ComputableInPolyTime N encIn (encList (encList encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).kernelStep (a x) (N x))
      encIn (encList (encList encα)) := by
  have hb : ComputableInPolyTime (fun x => (N x).map ((ops (s x)).dot (a x)))
      encIn (encList encα) := by polytime
  unfold FieldOps.kernelStep
  exact optionElimWithInput (findWithInput (range.comp hb.length_list')
      (decide_ne_norm_zero h (hs.comp (fst encIn encUnary)) (by polytime))) hN (by polytime)

attribute [local fun_prop] kernelStep

private theorem kernelBasisWord_pt [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {cols : γ → ℕ} {rows : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ) (hcols : ComputableInPolyTime cols encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn (encList (encList encα))) :
    ComputableInPolyTime (fun x => (ops (s x)).kernelBasisWord (cols x) (rows x))
      encIn (encList (encList encα)) := by
  obtain ⟨B, hB, _, _, hsub_le, _⟩ := h.elemBound
  let B' (x : γ) := B (s x) + (encα (ops (s x)).zero).length + (encα (ops (s x)).one).length
  have hB' : PolyBounded (fun x => (encIn x).length) B' :=
    ((hB.comp hs.polyBounded_length).add (h.zero hs).polyBounded_length).add
      (h.one hs).polyBounded_length
  let init (x : γ) := (List.range (cols x)).map fun i =>
    (List.range (cols x)).map fun j => if i = j then (ops (s x)).one else (ops (s x)).zero
  have hfold := (foldlWith_spec (encA := encList encα) (encL := encList (encList encα))
    (encB := encList (encList encα)) (par := fun x => x) (init := init)
    (step := fun x acc a => (ops (s x)).kernelStep a acc)
    id' hrows (by polytime [init]) (by polytime)
    (fun x _ N => MatrixInv (fun v => (encα v).length ≤ B' x) (cols x) N)
    (fun x => matrixInv_init (ops (s x))
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) (Nat.le_add_left _ _) (cols x))
    (fun x _ _ a _ hN => matrixInv_kernelStep (ops (s x))
      (fun u v => (hsub_le (s x) u v).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
      a hN)
    (size := fun x => (cols x) * (2 * ((cols x) * (2 * B' x + 1)) + 1)) (by growth_poly)
    (fun x _ N _ hN =>
      (length_encList_le (encList encα) N (b := cols x * (2 * B' x + 1)) fun row hrow =>
        (length_encList_le encα row (hN.2 row hrow).2).trans (by rw [(hN.2 row hrow).1])).trans
        (by simp [hN.1]))).1
  simpa [FieldOps.kernelBasisWord] using hfold

attribute [local fun_prop] kernelBasisWord_pt

/-- Compositional polynomial-time certificate for `FieldOps.kernelVec`. -/
theorem kernelVec [DecidableEq α] (h : IsPolyTime ops encπ encα) {s : γ → π} {cols : γ → ℕ}
    {rows : γ → List (List α)} (hs : ComputableInPolyTime s encIn encπ)
    (hcols : ComputableInPolyTime cols encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn (encWordMatrix encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).kernelVec (cols x) (rows x))
      encIn (encList encα) := by
  dsimp only [encWordMatrix] at hrows
  have hbasis := kernelBasisWord_pt h hs hcols hrows
  unfold FieldOps.kernelVec
  exact optionElimWithInput (findWithInput (range.comp hbasis.length_list')
    (anyWithInput (by polytime)
      (decide_ne_norm_zero h (hs.comp ((fst encIn encUnary).comp (fst _ _))) (snd _ _))))
    (replicate hcols (h.zero hs)) (by polytime)

/-- Compositional polynomial-time certificate for `FieldOps.kernelVecAtWord`. -/
@[fun_prop]
theorem kernelVecAtWord [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {cols j : γ → ℕ} {rows : γ → List (List α)}
    (hs : ComputableInPolyTime s encIn encπ)
    (hcols : ComputableInPolyTime cols encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn (encWordMatrix encα))
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => (ops (s x)).kernelVecAtWord (cols x) (rows x) (j x))
      encIn (encList encα) := by
  dsimp only [encWordMatrix] at hrows
  have hbasis := kernelBasisWord_pt h hs hcols hrows
  have hpred : ComputableInPolyTime (fun p : γ × ℕ =>
      !decide ((ops (s p.1)).norm
        ((((ops (s p.1)).kernelBasisWord (cols p.1) (rows p.1)).getD p.2 []).getD (j p.1)
          (ops (s p.1)).zero) = (ops (s p.1)).norm (ops (s p.1)).zero))
      (encProd encIn encUnary) encBool :=
    decide_ne_norm_zero h (hs.comp (fst encIn encUnary)) (by polytime)
  unfold FieldOps.kernelVecAtWord
  exact optionElimWithInput (findWithInput (range.comp hbasis.length_list') hpred)
    (replicate hcols (h.zero hs)) (by polytime)

/-- Compositional polynomial-time certificate for `FieldOps.vecMulSolveWord`. -/
@[fun_prop]
theorem vecMulSolveWord [DecidableEq α] (h : IsPolyTime ops encπ encα)
    {s : γ → π} {cols : γ → ℕ} {rows : γ → List (List α)} {b : γ → List α}
    (hs : ComputableInPolyTime s encIn encπ)
    (hcols : ComputableInPolyTime cols encIn encUnary)
    (hrows : ComputableInPolyTime rows encIn (encWordMatrix encα))
    (hb : ComputableInPolyTime b encIn (encList encα)) :
    ComputableInPolyTime (fun x => (ops (s x)).vecMulSolveWord (cols x) (rows x) (b x))
      encIn (encList encα) := by
  dsimp only [encWordMatrix] at hrows
  have haug : ComputableInPolyTime (fun x => (List.range (cols x)).map fun l =>
      (b x).getD l (ops (s x)).zero :: (rows x).map fun row => row.getD l (ops (s x)).zero)
      encIn (encList (encList encα)) := by
    realize_ppt
  have hsol : ComputableInPolyTime (fun x => (ops (s x)).kernelVecAtWord ((rows x).length + 1)
      ((List.range (cols x)).map fun l =>
        (b x).getD l (ops (s x)).zero :: (rows x).map fun row => row.getD l (ops (s x)).zero) 0)
      encIn (encList encα) :=
    h.kernelVecAtWord hs (unary_add.comp (hrows.length_list'.prod (const 1))) haug (const 0)
  unfold FieldOps.vecMulSolveWord
  dsimp only
  realize_ppt

end IsPolyTime

/-! ### Concrete evaluation witnesses -/

private example :
    (zmodBinOps 7).kernelVec 3 [[1, 2, 3], [0, 1, 2]] = [1, 5, 1] ∧
    (zmodBinOps 7).kernelVec 3 [[8, 9, 10], [7, 8, 9]] = [1, 5, 1] ∧
    (zmodBinOps 7).kernelVec 2 [[1, 0], [0, 1]] = [0, 0] ∧
    (zmodBinOps 7).kernelVec 2 [[1, 2], [2, 4]] = [5, 1] := by
  unfold kernelVec kernelBasisWord kernelStep zmodBinOps zmodOps BinaryGcd.modInv
  decide

private example :
    (zmodBinOps 7).kernelVec 0 [[1, 2]] = [] ∧ (zmodBinOps 7).kernelVec 3 [] = [1, 0, 0] ∧
    (zmodBinOps 7).pow 3 5 = 5 ∧ (zmodBinOps 7).natCast 100 = 2 := by decide

end Cslib.FieldOps
