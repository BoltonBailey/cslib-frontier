/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Crypto.Computational.DiffieHellman
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Foundations.FieldTheory.Finite.Basic
import CslibFrontier.Tactic.RealizePPT

/-!
# Generic Word-Level Modular Arithmetic and Multi-Scalar Group Multiplication

Shared word-level `ℕ`-arithmetic and group multi-scalar operations over a `PrimeOrderGroupFamily`,
with `ZMod q` correctness lemmas and uniform `ComputableInPolyTime` certificates:

* `Cslib.Crypto.PrimeOrderGroupFamily.invModNat`: modular inverse modulo prime `q` via Fermat's
  little theorem `(x % q) ^ (q - 2) % q`.
* `Cslib.Crypto.PrimeOrderGroupFamily.negModNat`: modular negation `(q - a % q) % q`.
* `Cslib.Crypto.PrimeOrderGroupFamily.subModNat`: modular subtraction `(a % q + q - b % q) % q`.
* `Cslib.Crypto.PrimeOrderGroupFamily.vecSubMod`, `vecAddMod`, `vecMulMod`, `vecSMulMod`:
  entrywise modular subtraction, addition, multiplication, and scalar multiplication of
  natural-number lists.
* `Cslib.Crypto.PrimeOrderGroupFamily.powVecWord`: modular geometric power vector
  `[c ^ 0 mod q, ..., c ^ (len - 1) mod q]`.
* `Cslib.Crypto.PrimeOrderGroupFamily.dotProductNat`: modular dot product `∑ a_i * b_i % q`.
* `Cslib.Crypto.PrimeOrderGroupFamily.groupMsmWord`: multi-scalar multiplication over encoded
  group elements and natural-number scalars.
* `Cslib.Crypto.PrimeOrderGroupFamily.addScaledList`: fixed-arity unrolled word-level group linear
  combination over `F.Desc`.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Turing.MultiTapeTM

/-- Multiplicative inverse modulo prime `q`, computed via Fermat's little theorem. -/
@[expose] def invModNat (q x : ℕ) : ℕ :=
  (x % q) ^ (q - 2) % q

/-- Modulo a prime `q`, `invModNat q x` equals `(x : ZMod q)⁻¹` whenever `(x : ZMod q) ≠ 0`. -/
theorem invModNat_cast {q : ℕ} [Fact q.Prime] {x : ℕ} (hx : (x : ZMod q) ≠ 0) :
    (invModNat q x : ZMod q) = (x : ZMod q)⁻¹ := by
  simp only [invModNat, ZMod.natCast_mod, Nat.cast_pow]
  exact Cslib.ForMathlib.ZMod.pow_card_sub_two_eq_inv hx

/-- Modulo a prime `q`, `invModNat q a.val` equals the canonical `a⁻¹.val` for nonzero `a`. -/
theorem invModNat_zmod_val {q : ℕ} (hq : q.Prime) {a : ZMod q} (ha : a ≠ 0) :
    invModNat q a.val = a⁻¹.val := by
  let : Fact q.Prime := ⟨hq⟩
  have hne : ((a.val : ℕ) : ZMod q) ≠ 0 := by rwa [ZMod.natCast_zmod_val]
  have hlt : invModNat q a.val < q := by
    simp only [invModNat]
    exact Nat.mod_lt _ hq.pos
  have hv := congrArg ZMod.val (invModNat_cast hne)
  rwa [ZMod.natCast_zmod_val, ZMod.val_natCast_of_lt hlt] at hv

/-- Modulo a prime `q`, `invModNat q x.val.val` equals the canonical `(x⁻¹).val.val`. -/
theorem invModNat_unit_val {q : ℕ} (hq : q.Prime) (x : (ZMod q)ˣ) :
    invModNat q x.val.val = (x⁻¹ : _).val.val := by
  let : Fact q.Prime := ⟨hq⟩
  rw [invModNat_zmod_val hq x.ne_zero, Units.val_inv_eq_inv_val]

/-- Modular negation on natural numbers reduced modulo `q`. -/
@[expose] def negModNat (q a : ℕ) : ℕ :=
  (q - a % q) % q

/-- Modulo any `q > 0`, `negModNat q a` casts to `-(a : ZMod q)`. -/
theorem negModNat_natCast {q : ℕ} [NeZero q] (a : ℕ) :
    ((negModNat q a : ℕ) : ZMod q) = -(a : ZMod q) := by
  simp only [negModNat, ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg]

/-- Modulo any `q > 0`, `negModNat q a.val` equals `(-a).val`. -/
theorem negModNat_cast {q : ℕ} [NeZero q] (a : ZMod q) :
    negModNat q a.val = (-a).val := by
  have hcast : ((negModNat q a.val : ℕ) : ZMod q) = -a := by
    rw [negModNat_natCast, ZMod.natCast_zmod_val]
  have hv := congrArg ZMod.val hcast
  rwa [ZMod.val_natCast_of_lt (show negModNat q a.val < q from Nat.mod_lt _ (NeZero.pos q))] at hv

/-- Modular subtraction on natural numbers reduced modulo `q`. -/
@[expose] def subModNat (q a b : ℕ) : ℕ :=
  (a % q + q - b % q) % q

/-- On canonical `ZMod q` representatives, `subModNat` computes `(a - b).val`. -/
theorem subModNat_cast {q : ℕ} [NeZero q] (a b : ZMod q) :
    subModNat q a.val b.val = (a - b).val := by
  have hcast : ((subModNat q a.val b.val : ℕ) : ZMod q) = a - b := by
    rw [subModNat, ZMod.natCast_add_sub_mod_eq_sub, ZMod.natCast_mod, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]
  have hv := congrArg ZMod.val hcast
  exact (ZMod.val_natCast_of_lt
    (show subModNat q a.val b.val < q from Nat.mod_lt _ (NeZero.pos q))).symm.trans hv

/-- On an arbitrary natural `a` and canonical `b : ZMod q`, `subModNat q a b.val` computes
`((a : ZMod q) - b).val`. -/
theorem subModNat_natCast {q : ℕ} [NeZero q] (a : ℕ) (b : ZMod q) :
    subModNat q a b.val = ((a : ZMod q) - b).val := by
  have heq : subModNat q a b.val = subModNat q (a : ZMod q).val b.val := by
    simp [subModNat, ZMod.val_natCast]
  rw [heq, subModNat_cast]

/-- Entrywise modular subtraction of natural-number lists. -/
@[expose] def vecSubMod (q : ℕ) (u v : List ℕ) : List ℕ :=
  (u.zip v).map fun p => subModNat q p.1 p.2

/-- `vecSubMod` matches pointwise subtraction on `Fin n → ZMod q`. -/
theorem vecSubMod_ofFn {q n : ℕ} [NeZero q] (u v : Fin n → ZMod q) :
    vecSubMod q (List.ofFn fun i => (u i).val) (List.ofFn fun i => (v i).val) =
      List.ofFn fun i => (u i - v i).val := by
  refine List.ext_getElem (by simp [vecSubMod]) fun i _ hi => ?_
  simp only [List.length_ofFn] at hi
  simp [vecSubMod, subModNat_cast]

/-- Entrywise modular multiplication of natural-number lists. -/
def vecMulMod (q : ℕ) (u v : List ℕ) : List ℕ :=
  (u.zip v).map fun p => (p.1 * p.2) % q

/-- `vecMulMod` matches pointwise multiplication on `Fin n → ZMod q`. -/
theorem vecMulMod_ofFn {q n : ℕ} (u v : Fin n → ZMod q) :
    vecMulMod q (List.ofFn fun i => (u i).val) (List.ofFn fun i => (v i).val) =
      List.ofFn fun i => (u i * v i).val := by
  refine List.ext_getElem (by simp [vecMulMod]) fun i _ hi => ?_
  simp only [List.length_ofFn] at hi
  simp [vecMulMod, ZMod.val_mul]

/-- Entrywise modular addition of natural-number lists. -/
@[expose] def vecAddMod (q : ℕ) (u v : List ℕ) : List ℕ :=
  (u.zip v).map fun p => (p.1 + p.2) % q

/-- `vecAddMod` matches pointwise addition on `Fin n → ZMod q`. -/
theorem vecAddMod_ofFn {q n : ℕ} [NeZero q] (u v : Fin n → ZMod q) :
    vecAddMod q (List.ofFn fun i => (u i).val) (List.ofFn fun i => (v i).val) =
      List.ofFn fun i => (u i + v i).val := by
  refine List.ext_getElem (by simp [vecAddMod]) fun i _ hi => ?_
  simp only [List.length_ofFn] at hi
  simp [vecAddMod, ZMod.val_add]

/-- Entrywise modular scalar multiplication `c * u_i mod q` of a natural-number list. -/
@[expose] def vecSMulMod (q c : ℕ) (u : List ℕ) : List ℕ :=
  u.map fun v => (c * v) % q

/-- `vecSMulMod` matches scalar multiplication on `Fin n → ZMod q`. -/
theorem vecSMulMod_ofFn {q n : ℕ} (c : ZMod q) (u : Fin n → ZMod q) :
    vecSMulMod q c.val (List.ofFn fun i => (u i).val) = List.ofFn fun i => (c * u i).val := by
  refine List.ext_getElem (by simp [vecSMulMod]) fun i _ hi => ?_
  simp only [List.length_ofFn] at hi
  simp [vecSMulMod, ZMod.val_mul]

/-- Geometric power vector `[c ^ 0 mod q, c ^ 1 mod q, ..., c ^ (len - 1) mod q]`; at `q = 0`
every entry is `1` (matching `powMod 0 c i = 1`). -/
def powVecWord (q len c : ℕ) : List ℕ :=
  (List.range len).map fun i => powMod q c i

/-- For nonzero `q`, `powVecWord q len c` encodes `(c : ZMod q) ^ i`. -/
theorem powVecWord_ofFn {q : ℕ} [NeZero q] (len c : ℕ) :
    powVecWord q len c = List.ofFn fun i : Fin len => ((c : ZMod q) ^ (i : ℕ)).val := by
  refine List.ext_getElem (by simp [powVecWord]) fun i hi _ => ?_
  have hcast := natCast_powMod (NeZero.ne q) c i
  have hv := congrArg ZMod.val hcast
  have hlt : powMod q c i < q := by
    rw [powMod_of_ne_zero (NeZero.ne q)]
    exact Nat.mod_lt _ (NeZero.pos q)
  rw [ZMod.val_natCast_of_lt hlt] at hv
  simpa only [powVecWord, List.getElem_map, List.getElem_range, List.getElem_ofFn] using hv

/-- Modulo a prime `q`, the powers of `invModNat q y.val.val` are the powers of `y⁻¹`. -/
theorem powVecWord_inv_unit {q : ℕ} (hq : q.Prime) (len : ℕ) (y : (ZMod q)ˣ) :
    powVecWord q len (invModNat q y.val.val) =
      List.ofFn fun i : Fin len => ((y⁻¹ : _).val ^ (i : ℕ)).val := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hyi : (invModNat q y.val.val : ZMod q) = (y⁻¹ : _).val := by
    rw [invModNat_unit_val hq, ZMod.natCast_zmod_val]
  simpa [hyi] using powVecWord_ofFn (q := q) len (invModNat q y.val.val)

/-- Concrete evaluation of `powVecWord` modulo `7`. -/
private example : powVecWord 7 3 3 = [1, 3, 2] := rfl

/-- Modular dot product `∑ a_i * b_i % q` on natural-number lists. -/
@[expose] def dotProductNat (q : ℕ) (a b : List ℕ) : ℕ :=
  (a.zip b).foldl (fun acc p => (acc + p.1 * p.2) % q) 0

/-- For `0 < q`, `dotProductNat q a b` is always strictly less than `q`. -/
theorem dotProductNat_lt {q : ℕ} (hq : 0 < q) (a b : List ℕ) : dotProductNat q a b < q := by
  unfold dotProductNat
  have aux : ∀ (l : List (ℕ × ℕ)) (acc : ℕ), acc < q →
      l.foldl (fun acc p => (acc + p.1 * p.2) % q) acc < q := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons _ l ih => intro acc _; exact ih _ (Nat.mod_lt _ hq)
  exact aux _ 0 hq

/-- Casting `dotProductNat q u v` into `ZMod q` equals the sum of elementwise products. -/
theorem dotProductNat_cast (q : ℕ) (u v : List ℕ) :
    (dotProductNat q u v : ZMod q) =
      ((u.zip v).map fun p => (p.1 : ZMod q) * p.2).sum := by
  have aux (l : List (ℕ × ℕ)) (init : ℕ) :
      ((l.foldl (fun acc p => (acc + p.1 * p.2) % q) init : ℕ) : ZMod q) =
        (init : ZMod q) + (l.map fun p => (p.1 : ZMod q) * p.2).sum := by
    induction l generalizing init with
    | nil => simp
    | cons p l ih =>
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons, ZMod.natCast_mod, Nat.cast_add,
        Nat.cast_mul, add_assoc]
  simpa only [dotProductNat, Nat.cast_zero, zero_add] using aux (u.zip v) 0

/-- On canonical `Fin n` `ZMod q` vectors, `dotProductNat` computes `dotProduct a b`. -/
theorem dotProductNat_ofFn (q n : ℕ) [NeZero q] (a b : Fin n → ZMod q) :
    (dotProductNat q (List.ofFn fun i => (a i).val) (List.ofFn fun i => (b i).val) : ZMod q) =
      dotProduct a b := by
  rw [dotProductNat_cast]
  simp only [dotProduct]
  have hzip : (List.ofFn fun i => (a i).val).zip (List.ofFn fun i => (b i).val) =
      List.ofFn fun i => ((a i).val, (b i).val) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_zip, List.length_ofFn, min_self] at hi
    simp only [List.getElem_zip, List.getElem_ofFn]
  rw [hzip, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [Function.comp_apply, ZMod.natCast_zmod_val]

/-- On canonical `Fin n` `ZMod q` vectors, `dotProductNat` computes `(dotProduct a b).val`. -/
theorem dotProductNat_ofFn_val (q n : ℕ) [NeZero q] (a b : Fin n → ZMod q) :
    dotProductNat q (List.ofFn fun i => (a i).val) (List.ofFn fun i => (b i).val) =
      (dotProduct a b).val := by
  have hc := congrArg ZMod.val (dotProductNat_ofFn q n a b)
  rwa [ZMod.val_natCast_of_lt (dotProductNat_lt (NeZero.pos q) _ _)] at hc

variable (F : PrimeOrderGroupFamily)

/-- `invModNat` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_invModNat {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {x : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hx : ComputableInPolyTime x enc encNat) :
    ComputableInPolyTime (fun a => invModNat (F.order (d a)) (x a)) enc encNat :=
  .binary_powMod (by realize_ppt) (by realize_ppt) (by realize_ppt) fun a =>
    (F.prime_order (d a)).pos

/-- `negModNat` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_negModNat {α : Type} {enc : α ↪ List Bool}
    {q a : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc encNat) :
    ComputableInPolyTime (fun x => negModNat (q x) (a x)) enc encNat := by
  realize_ppt [negModNat]

/-- `subModNat` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_subModNat {α : Type} {enc : α ↪ List Bool}
    {q a b : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun x => subModNat (q x) (a x) (b x)) enc encNat := by
  realize_ppt [subModNat]

/-- `vecSubMod` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vecSubMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {u v : α → List ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hu : ComputableInPolyTime u enc (encList encNat))
    (hv : ComputableInPolyTime v enc (encList encNat)) :
    ComputableInPolyTime (fun a => vecSubMod (q a) (u a) (v a)) enc (encList encNat) := by
  realize_ppt [vecSubMod]

/-- `vecMulMod` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vecMulMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {u v : α → List ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hu : ComputableInPolyTime u enc (encList encNat))
    (hv : ComputableInPolyTime v enc (encList encNat)) :
    ComputableInPolyTime (fun a => vecMulMod (q a) (u a) (v a)) enc (encList encNat) := by
  realize_ppt [vecMulMod]

/-- `vecAddMod` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vecAddMod {α : Type} {enc : α ↪ List Bool}
    {q : α → ℕ} {u v : α → List ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hu : ComputableInPolyTime u enc (encList encNat))
    (hv : ComputableInPolyTime v enc (encList encNat)) :
    ComputableInPolyTime (fun a => vecAddMod (q a) (u a) (v a)) enc (encList encNat) := by
  realize_ppt [vecAddMod]

/-- `vecSMulMod` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_vecSMulMod {α : Type} {enc : α ↪ List Bool}
    {q c : α → ℕ} {u : α → List ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hc : ComputableInPolyTime c enc encNat)
    (hu : ComputableInPolyTime u enc (encList encNat)) :
    ComputableInPolyTime (fun a => vecSMulMod (q a) (c a) (u a)) enc (encList encNat) := by
  realize_ppt [vecSMulMod]

/-- `powVecWord` is uniformly computable in polynomial time (with `len` in unary). -/
@[fun_prop]
theorem computableInPolyTime_powVecWord {α : Type} {enc : α ↪ List Bool}
    {q len c : α → ℕ} (hq : ComputableInPolyTime q enc encNat)
    (hlen : ComputableInPolyTime len enc encUnary)
    (hc : ComputableInPolyTime c enc encNat) :
    ComputableInPolyTime (fun a => powVecWord (q a) (len a) (c a)) enc (encList encNat) :=
  ComputableInPolyTime.mapWith (encP := encProd encNat encNat) (encA := encNat) (encB := encNat)
    (f := fun p => powMod p.1.1 p.1.2 p.2)
    (computableInPolyTime_powMod (by realize_ppt) (by realize_ppt) (by realize_ppt))
    (hq.prod hc) (ComputableInPolyTime.range_binary.comp hlen)

/-- `dotProductNat` is uniformly computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_dotProductNat {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {u v : α → List ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hu : ComputableInPolyTime u enc (encList encNat))
    (hv : ComputableInPolyTime v enc (encList encNat)) :
    ComputableInPolyTime (fun a => dotProductNat (F.order (d a)) (u a) (v a)) enc encNat := by
  have hq : ComputableInPolyTime (fun a => F.order (d a)) enc encNat := by realize_ppt
  refine ComputableInPolyTime.foldlWith_of_bounded_growth
    (encA := encProd encNat encNat) (encL := encList (encProd encNat encNat))
    (encB := encNat) (encP := encNat)
    (par := fun a => F.order (d a)) (list := fun a => (u a).zip (v a)) (init := fun _ => 0)
    (step := fun q acc p => (acc + p.1 * p.2) % q) hq (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (growth := fun a => (encNat (F.order (d a))).length) hq.polyBounded_length ?_
  intro a state value _
  have hlt := Nat.mod_lt (state + value.1 * value.2) (F.prime_order (d a)).pos
  simp only [encNat_apply, Nat.size_eq_bits_len] at *
  exact (Nat.size_le_size hlt.le).trans (Nat.le_add_left _ _)

/-- Multi-scalar group multiplication on encoded element words and natural-number scalars. -/
@[expose] def groupMsmWord (d : F.Desc) (scalars : List ℕ) (elems : List (List Bool)) : List Bool :=
  (scalars.zip elems).foldl (fun acc p => F.add (d, acc, F.smul (d, p.1, p.2))) (F.encode d 0)

private theorem foldl_groupMsmWord_encode (d : F.Desc) (pairs : List (ℕ × F.Carrier d))
    (init : F.Carrier d) :
    (pairs.map fun p => (p.1, F.encode d p.2)).foldl
        (fun acc p => F.add (d, acc, F.smul (d, p.1, p.2))) (F.encode d init) =
      F.encode d (init + (pairs.map fun p => (p.1 : ZMod (F.order d)) • p.2).sum) := by
  induction pairs generalizing init with
  | nil => simp
  | cons p pairs ih =>
    rw [List.map_cons, List.foldl_cons, F.smul_encode, F.add_encode, ih, List.map_cons,
      List.sum_cons, add_assoc]

/-- On encoded `Fin n` vectors, `groupMsmWord` computes `∑ s_i • g_i`. -/
theorem groupMsmWord_ofFn (d : F.Desc) {n : ℕ} (s : Fin n → ZMod (F.order d))
    (g : Fin n → F.Carrier d) :
    F.groupMsmWord d (List.ofFn fun i => (s i).val) (List.ofFn fun i => F.encode d (g i)) =
      F.encode d (∑ i : Fin n, s i • g i) := by
  rw [groupMsmWord]
  have hzip : (List.ofFn fun i => (s i).val).zip (List.ofFn fun i => F.encode d (g i)) =
      (List.ofFn fun i => ((s i).val, g i)).map fun p => (p.1, F.encode d p.2) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_zip, List.length_ofFn, min_self] at hi
    simp only [List.getElem_zip, List.getElem_map, List.getElem_ofFn]
  rw [hzip, foldl_groupMsmWord_encode, zero_add, List.map_ofFn, List.sum_ofFn]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by simp

private theorem zip_map_encode (d : F.Desc) (s : List ℕ) (e : List (F.Carrier d)) :
    s.zip (e.map (F.encode d)) = (s.zip e).map fun p => (p.1, F.encode d p.2) := by
  induction s generalizing e with
  | nil => simp
  | cons a s ih =>
    cases e with
    | nil => simp
    | cons b e => simp [ih]

/-- Multi-scalar multiplication of a natural-number list against a `Fin n` vector of encoded
elements pads missing scalars with `0` and ignores trailing scalars past `n`. -/
theorem groupMsmWord_ofFn_nat (d : F.Desc) {n : ℕ} (coeffs : List ℕ) (g : Fin n → F.Carrier d) :
    F.groupMsmWord d coeffs (List.ofFn fun i => F.encode d (g i)) =
      F.encode d (∑ i : Fin n, (coeffs.getD i.val 0 : ZMod (F.order d)) • g i) := by
  have hgens : (List.ofFn fun i => F.encode d (g i)) = (List.ofFn g).map (F.encode d) := by
    simp [List.ofFn_eq_map]
  rw [groupMsmWord, hgens, zip_map_encode, foldl_groupMsmWord_encode, zero_add]
  congr 1
  let termFn : ℕ → F.Carrier d := fun i =>
    if hi : i < n then (coeffs.getD i 0 : ZMod (F.order d)) • g ⟨i, hi⟩ else 0
  have hzip : ((coeffs.zip (List.ofFn g)).map fun p => (p.1 : ZMod (F.order d)) • p.2) =
      List.ofFn fun i : Fin (min coeffs.length n) => termFn i.val := by
    apply List.ext_getElem (by simp)
    intro i hi _
    simp only [List.length_map, List.length_zip, List.length_ofFn] at hi
    have hi1 : i < coeffs.length := lt_of_lt_of_le hi (Nat.min_le_left _ _)
    have hi2 : i < n := lt_of_lt_of_le hi (Nat.min_le_right _ _)
    simp [termFn, hi1, hi2, List.getD_eq_getElem?_getD]
  rw [hzip, List.sum_ofFn, Fin.sum_univ_eq_sum_range termFn,
    show (∑ i : Fin n, (coeffs.getD i.val 0 : ZMod (F.order d)) • g i) =
      ∑ i ∈ Finset.range n, termFn i by
      rw [← Fin.sum_univ_eq_sum_range termFn]
      exact Finset.sum_congr rfl fun i _ => by simp [termFn, i.isLt]]
  refine Finset.sum_subset (Finset.range_mono (Nat.min_le_right _ _)) fun i hi hni => ?_
  simp only [Finset.mem_range, not_lt] at hi hni
  have hge : coeffs.length ≤ i := by omega
  simp [termFn, hi, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

/-- `groupMsmWord` distributes over list append when the prefix lengths match. -/
theorem groupMsmWord_append (d : F.Desc) (s₁ s₂ : List ℕ) (e₁ e₂ : List (F.Carrier d))
    (hlen : s₁.length = e₁.length) :
    F.groupMsmWord d (s₁ ++ s₂) ((e₁ ++ e₂).map (F.encode d)) =
      F.add (d, F.groupMsmWord d s₁ (e₁.map (F.encode d)),
        F.groupMsmWord d s₂ (e₂.map (F.encode d))) := by
  have hz := fun l init => foldl_groupMsmWord_encode F d l init
  have hA : (s₁ ++ s₂).zip ((e₁ ++ e₂).map (F.encode d)) =
      (s₁.zip e₁ ++ s₂.zip e₂).map fun p => (p.1, F.encode d p.2) := by
    rw [zip_map_encode, List.zip_append hlen, List.map_append]
  rw [groupMsmWord, groupMsmWord, groupMsmWord, hA, zip_map_encode, zip_map_encode,
    hz, hz, hz, zero_add, zero_add, zero_add, List.map_append, List.sum_append, F.add_encode]

/-- `groupMsmWord` is uniformly computable in polynomial time on valid encoded elements. -/
theorem computableInPolyTime_groupMsmWord_on {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {scalars : α → List ℕ} {elems : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hscalars : ComputableInPolyTime scalars enc (encList encNat))
    (helems : ComputableInPolyTime elems enc (encList encBits))
    (hvalid : ∀ a, ∀ e ∈ elems a, e ∈ Set.range (F.encode (d a))) :
    ComputableInPolyTime (fun a => F.groupMsmWord (d a) (scalars a) (elems a)) enc encBits := by
  obtain ⟨c, k, hlen⟩ := F.exists_length_encode_le
  exact (ComputableInPolyTime.foldlWith_spec
    (encA := encProd encNat encBits) (encL := encList (encProd encNat encBits))
    (encB := encBits) (encP := F.encDesc)
    (par := d) (list := fun a => (scalars a).zip (elems a))
    (init := fun a => F.encode (d a) 0)
    (step := fun d' acc p => F.add (d', acc, F.smul (d', p.1, p.2)))
    hd (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun a _ state => state ∈ Set.range (F.encode (d a)))
    (fun a => ⟨0, rfl⟩)
    (by
      rintro a consumed _ ⟨s, e⟩ hprefix ⟨g, rfl⟩
      have hmem : (s, e) ∈ (scalars a).zip (elems a) :=
        hprefix.subset (List.mem_append_right _ (List.mem_singleton_self _))
      have he : e ∈ elems a := (List.of_mem_zip hmem).2
      obtain ⟨x, rfl⟩ := hvalid a e he
      exact ⟨g + (s : ZMod (F.order (d a))) • x, by simp [F.smul_encode, F.add_encode]⟩)
    (size := fun a => c * ((F.encDesc (d a)).length + 1) ^ k)
    (by growth_poly)
    (fun a _ _ _ ⟨g, hg⟩ => by simpa [← hg] using hlen (d a) g)).1.of_enc_eq fun _ => rfl

/-- Fixed-arity word-level linear combination `acc + ∑ i < k, ms[i] • elems[i]` over `F.Desc`,
unrolling `k` steps without requiring `Set.range (F.encode d)` on `elems`. -/
@[expose] def addScaledList (d : F.Desc) :
    ℕ → List Bool → List ℕ → List (List Bool) → List Bool
  | 0, acc, _, _ => acc
  | k + 1, acc, ms, elems =>
    let term := F.smul (d, ms.headD 0, elems.headD [])
    addScaledList d k (F.add (d, acc, term)) ms.tail elems.tail

/-- `addScaledList` is uniformly computable in polynomial time for each fixed arity `k`. -/
@[fun_prop]
theorem computableInPolyTime_addScaledList {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {acc : α → List Bool} {ms : α → List ℕ} {elems : α → List (List Bool)} :
    ∀ k : ℕ,
      ComputableInPolyTime d enc F.encDesc →
      ComputableInPolyTime acc enc encBits →
      ComputableInPolyTime ms enc (encList encNat) →
      ComputableInPolyTime elems enc (encList encBits) →
      ComputableInPolyTime (fun x => F.addScaledList (d x) k (acc x) (ms x) (elems x)) enc encBits
  | 0, _, hacc, _, _ => by simpa [addScaledList] using hacc
  | k + 1, hd, hacc, hms, helems => by
    unfold addScaledList
    exact computableInPolyTime_addScaledList k hd (by realize_ppt) (by realize_ppt)
      (by realize_ppt)

/-- On canonically encoded `Fin k` scalar and element vectors, `addScaledList` computes
`acc + ∑ i : Fin k, m i • g i`. -/
theorem addScaledList_ofFn (d : F.Desc) :
    ∀ (k : ℕ) (acc : F.Carrier d) (m : Fin k → ZMod (F.order d)) (g : Fin k → F.Carrier d),
      F.addScaledList d k (F.encode d acc)
          (List.ofFn fun i => (m i).val) (List.ofFn fun i => F.encode d (g i)) =
        F.encode d (acc + ∑ i : Fin k, m i • g i)
  | 0, acc, _, _ => by simp [addScaledList]
  | k + 1, acc, m, g => by
    have hhead_m : (List.ofFn fun i : Fin (k + 1) => (m i).val).headD 0 = (m 0).val := by
      rw [List.headD_eq_head?, List.ofFn_succ]; rfl
    have hhead_g :
        (List.ofFn fun i : Fin (k + 1) => F.encode d (g i)).headD [] = F.encode d (g 0) := by
      rw [List.headD_eq_head?, List.ofFn_succ]; rfl
    have htail_m :
        (List.ofFn fun i : Fin (k + 1) => (m i).val).tail =
          List.ofFn fun i : Fin k => (m i.succ).val := by
      rw [List.ofFn_succ, List.tail_cons]
    have htail_g :
        (List.ofFn fun i : Fin (k + 1) => F.encode d (g i)).tail =
          List.ofFn fun i : Fin k => F.encode d (g i.succ) := by
      rw [List.ofFn_succ, List.tail_cons]
    have hstep :
        F.add (d, F.encode d acc, F.smul (d, (m 0).val, F.encode d (g 0))) =
          F.encode d (acc + m 0 • g 0) := by
      rw [F.smul_encode, ZMod.natCast_zmod_val, F.add_encode]
    simp only [addScaledList, hhead_m, hhead_g, htail_m, htail_g, hstep]
    rw [addScaledList_ofFn d k (acc + m 0 • g 0) (fun i => m i.succ) (fun i => g i.succ),
      Fin.sum_univ_succ, add_assoc]

end Cslib.Crypto.PrimeOrderGroupFamily
