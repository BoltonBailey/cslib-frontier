/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.SIS.Polynomial.Coefficients
public import CslibFrontier.Computability.PolyTime.Int.Negacyclic
public import Mathlib.Data.ZMod.ValMinAbs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Tactic.RealizePPT

/-!
# Native coefficient arithmetic for the existing Module-SIS ring

Polynomials of `ℤ_q[X] / (X^n + 1)` in coefficient form `Fin n → ZMod q` are represented natively
by the list of their canonical residues (`polyResidues`), and vectors of polynomials by lists of
such lists (`polyVecResidues`). The total list operations `negacyclicMulResidues`, `addResidues`
and `negacyclicInnerResidues` are identified with `negacyclicMul`, polynomial addition and
`innerPoly`, including degree zero and positive composite coefficient moduli, and have plain
polynomial-time certificates with a unary degree and a binary modulus. This is original supporting
representation algebra; it supplies neither a new encryption algorithm nor a security claim.

## Main definitions

* `Cslib.Crypto.polyResidues`, `Cslib.Crypto.decodePolyResidues`, `Cslib.Crypto.polyVecResidues`:
  residue lists of a polynomial, total decoding back to `Negacyclic (ZMod q) d`, residue lists of a
  vector of polynomials, and `Cslib.Crypto.encPolyVecResidues`, the words of the latter.
* `Cslib.Crypto.addResidues`, `Cslib.Crypto.subResidues`, `Cslib.Crypto.scaleResidues`,
  `Cslib.Crypto.padResidues`, `Cslib.Crypto.negacyclicInnerResidues`,
  `Cslib.Crypto.valMinAbsResidue`: coefficientwise addition, subtraction, scaling, padding to `d`
  canonical residues, inner product `∑ⱼ aⱼ · rⱼ`, and centered representative on residue lists.

## Main results

* `negacyclicMulResidues_ofFn`: exact canonical coefficients for positive moduli.
* `addResidues_polyResidues`, `scaleResidues_polyResidues`, `padResidues_eq_polyResidues`,
  `negacyclicInnerResidues_polyVecResidues`, `valMinAbsResidue_eq`, `valMinAbsResidue_val`: the
  list and centered-residue operations match algebraic operations.
* `Turing.MultiTapeTM.ComputableInPolyTime.addResidues`,
  `Turing.MultiTapeTM.ComputableInPolyTime.scaleResidues`,
  `Turing.MultiTapeTM.ComputableInPolyTime.padResidues`,
  `Turing.MultiTapeTM.ComputableInPolyTime.negacyclicInnerResidues`,
  `Turing.MultiTapeTM.ComputableInPolyTime.valMinAbsResidue`: their certificates.
-/

public section

namespace Cslib.Crypto

open Polynomial Turing.MultiTapeTM

/-- The native list product returns precisely the canonical coefficients of the existing
negacyclic multiplication. Positive composite moduli and modulus one are allowed. -/
theorem negacyclicMulResidues_ofFn {n q : ℕ} (hq : 0 < q)
    (a b : Fin n → ZMod q) :
    negacyclicMulResidues n q (List.ofFn fun i => (a i).val)
      (List.ofFn fun i => (b i).val) =
        List.ofFn fun i => (negacyclicMul a b i).val := by
  let : NeZero q := ⟨by omega⟩
  let ai : Fin n → ℤ := fun i => (a i).val
  let bi : Fin n → ℤ := fun i => (b i).val
  have hcast (i : Fin n) : ((negacyclicMul ai bi i : ℤ) : ZMod q) = negacyclicMul a b i := by
    simpa [ai, bi, Function.comp_def] using
      congrFun (map_negacyclicMul (Int.castRingHom (ZMod q)) ai bi) i
  apply List.ext_getElem (by simp) fun i hi _ => ?_
  have hin : i < n := by simpa using hi
  have hget := getD_negacyclicMulResidues n q (List.ofFn fun i => (a i).val)
    (List.ofFn fun i => (b i).val) i
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some,
    ite_eq_left hin] at hget
  rw [hget]
  simp only [List.take_of_length_le List.length_ofFn.le, List.map_ofFn, List.getElem_ofFn]
  change (((mulZJet (2 * n) (List.ofFn ai) (List.ofFn bi)).getD i 0 -
    (mulZJet (2 * n) (List.ofFn ai) (List.ofFn bi)).getD (n + i) 0) % (q : ℤ)).toNat = _
  rw [← coeff_ofCoeffList, coeff_ofCoeffList_mulZJet (by omega),
    ← coeff_ofCoeffList, coeff_ofCoeffList_mulZJet (by omega),
    ← negacyclicMul_eq_coeff_mul ai bi ⟨i, hin⟩, ← ZMod.val_intCast]
  simpa only [Int.toNat_natCast] using congrArg ZMod.val (hcast ⟨i, hin⟩)

/-- The canonical residues `f₀.val, …, f_{n-1}.val` of a polynomial in coefficient form. -/
@[expose] def polyResidues {n m : ℕ} (f : Fin n → ZMod m) : List ℕ :=
  List.ofFn fun i => (f i).val

/-- Canonical residue lists determine a polynomial in coefficient form when `m ≠ 0`. -/
theorem polyResidues_injective {n m : ℕ} [NeZero m] :
    Function.Injective (polyResidues (n := n) (m := m)) := by
  intro f g h
  funext i
  exact ZMod.val_injective m (congrFun (List.ofFn_inj.mp h) i)

/-- Total reading of a residue list as a polynomial in `Negacyclic (ZMod q) d`, reducing each entry
modulo `q` and padding missing entries with `0`. -/
@[expose] def decodePolyResidues (d q : ℕ) (l : List ℕ) : Negacyclic (ZMod q) d :=
  Negacyclic.ofCoeffs fun i => (l.getD i.val 0 : ZMod q)

/-- Reading back the canonical residues of `v` recovers `Negacyclic.ofCoeffs v` when `q ≠ 0`. -/
theorem decodePolyResidues_polyResidues {d q : ℕ} [NeZero q] (v : Fin d → ZMod q) :
    decodePolyResidues d q (polyResidues v) = Negacyclic.ofCoeffs v := by
  ext i
  simp [decodePolyResidues, polyResidues, List.getD_eq_getElem?_getD]

/-- Decoding the empty residue list yields the zero polynomial. -/
theorem decodePolyResidues_nil (d q : ℕ) : decodePolyResidues d q [] = 0 := by
  ext i
  simp [decodePolyResidues]

/-- The residue lists of the polynomials of a vector, in order. -/
@[expose] def polyVecResidues {k n m : ℕ} (v : Fin k → Fin n → ZMod m) : List (List ℕ) :=
  List.ofFn fun j => polyResidues (v j)

/-- The words of residue lists of polynomial vectors: the framed list of the framed residue lists
of the polynomials, each residue in binary. -/
abbrev encPolyVecResidues : List (List ℕ) ↪ List Bool :=
  encList (encList encNat)

/-- Coefficientwise addition modulo `q` of two residue lists, truncated to the shorter one. -/
@[expose] def addResidues (q : ℕ) (a b : List ℕ) : List ℕ :=
  (a.zip b).map fun x => (x.1 + x.2) % q

/-- Coefficientwise subtraction modulo `q` of two residue lists, truncated to the shorter one. -/
@[expose] def subResidues (q : ℕ) (a b : List ℕ) : List ℕ :=
  (a.zip b).map fun x => (((x.1 : ℤ) - x.2) % (q : ℤ)).toNat

/-- Coefficientwise multiplication by `c` modulo `q` of a residue list. -/
@[expose] def scaleResidues (q c : ℕ) (a : List ℕ) : List ℕ :=
  a.map fun x => c * x % q

/-- The first `d` entries of a residue list reduced modulo `q`, missing entries read as `0`: the
canonical residues of `decodePolyResidues d q l` (`padResidues_eq_polyResidues`). -/
@[expose] def padResidues (d q : ℕ) (l : List ℕ) : List ℕ :=
  (List.range d).map fun i => l.getD i 0 % q

/-- Centered representative of a natural number `r` modulo `m`, returning `r` when `m = 0` and the
unique value in `(-m/2, m/2]` congruent to `r` modulo `m` when `m > 0`. Matches `ZMod.valMinAbs`
for every `m : ℕ` (`valMinAbsResidue_eq`). -/
@[expose] def valMinAbsResidue (m r : ℕ) : ℤ :=
  if m = 0 then (r : ℤ)
  else
    let x := r % m
    if x ≤ m / 2 then (x : ℤ) else (x : ℤ) - (m : ℤ)

/-- `valMinAbsResidue` computes `ZMod.valMinAbs` for every modulus `m` (including `m = 0`). -/
theorem valMinAbsResidue_eq (m r : ℕ) :
    valMinAbsResidue m r = ((r : ℤ) : ZMod m).valMinAbs := by
  cases m with
  | zero => rfl
  | succ m =>
    simp only [valMinAbsResidue, Nat.succ_ne_zero, ↓reduceIte, Int.cast_natCast,
      ZMod.valMinAbs_def_pos, ZMod.val_natCast]

/-- `valMinAbsResidue` computes `z.valMinAbs` from the canonical residue `z.val` when `q ≠ 0`. -/
theorem valMinAbsResidue_val {q : ℕ} [NeZero q] (z : ZMod q) :
    valMinAbsResidue q z.val = z.valMinAbs := by
  rw [valMinAbsResidue_eq, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- The inner product `∑ⱼ aⱼ · rⱼ` in `ℤ_q[X] / (X^n + 1)` of two vectors of residue lists, with
`n` output coefficients. Products are taken over the shorter vector. -/
@[expose] def negacyclicInnerResidues (n q : ℕ) (a r : List (List ℕ)) : List ℕ :=
  let products := (a.zip r).map fun x => negacyclicMulResidues n q x.1 x.2
  (List.range n).map fun i => (products.map fun p => p.getD i 0).sum % q

/-- Native addition computes polynomial addition. -/
theorem addResidues_polyResidues {n q : ℕ} [NeZero q] (f g : Fin n → ZMod q) :
    addResidues q (polyResidues f) (polyResidues g) = polyResidues (f + g) := by
  apply List.ext_getElem (by simp [addResidues, polyResidues])
  intro i h₁ h₂
  simp [addResidues, polyResidues, ZMod.val_add]

/-- Native subtraction computes polynomial subtraction. -/
theorem subResidues_polyResidues {n q : ℕ} [NeZero q] (f g : Fin n → ZMod q) :
    subResidues q (polyResidues f) (polyResidues g) = polyResidues (f - g) := by
  apply List.ext_getElem (by simp [subResidues, polyResidues])
  intro i h₁ h₂
  simp only [subResidues, polyResidues, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
    Pi.sub_apply]
  rw [← ZMod.val_intCast, Int.toNat_natCast]
  congr 1
  push_cast
  simp

/-- Native scaling by `c` computes multiplication by `(c : ZMod q)`. -/
theorem scaleResidues_polyResidues {n q : ℕ} (c : ℕ) (f : Fin n → ZMod q) :
    scaleResidues q c (polyResidues f) = polyResidues ((c : ZMod q) • f) :=
  List.ext_getElem (by simp [scaleResidues, polyResidues]) fun i _ _ => by
    simp [scaleResidues, polyResidues, ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod]

/-- Padding a residue list gives the canonical residues of its total decoding. -/
theorem padResidues_eq_polyResidues {d q : ℕ} (l : List ℕ) :
    padResidues d q l = polyResidues (decodePolyResidues d q l).coeffs :=
  List.ext_getElem (by simp [padResidues, polyResidues]) fun i _ _ => by
    simp [padResidues, polyResidues, decodePolyResidues, ZMod.val_natCast]

/-- The native inner product computes `innerPoly`. -/
theorem negacyclicInnerResidues_polyVecResidues {k n q : ℕ} [NeZero q]
    (a r : Fin k → Fin n → ZMod q) :
    negacyclicInnerResidues n q (polyVecResidues a) (polyVecResidues r) =
      polyResidues (innerPoly a r) := by
  have hproducts : ((polyVecResidues a).zip (polyVecResidues r)).map
      (fun x => negacyclicMulResidues n q x.1 x.2) =
      List.ofFn fun j => polyResidues (negacyclicMul (a j) (r j)) := by
    apply List.ext_getElem (by simp [polyVecResidues]) fun j _ _ => ?_
    simpa only [polyVecResidues, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
      polyResidues] using negacyclicMulResidues_ofFn (NeZero.pos q) _ _
  rw [negacyclicInnerResidues, hproducts]
  apply List.ext_getElem (by simp [polyResidues]) fun i h₁ _ => ?_
  have hi : i < n := by simpa using h₁
  simp only [List.getElem_map, List.getElem_range, polyResidues, List.getElem_ofFn, innerPoly,
    Finset.sum_apply, List.map_ofFn, Function.comp_def, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, List.sum_ofFn, ← ZMod.val_natCast, Nat.cast_sum]
  exact congrArg ZMod.val (Finset.sum_congr rfl fun _ _ => by simp [hi])

end Cslib.Crypto

namespace Turing.MultiTapeTM.ComputableInPolyTime

variable {α : Type} {input : α ↪ List Bool}

/-- Coefficientwise addition of computed residue lists modulo a computed binary modulus. -/
@[fun_prop]
theorem addResidues {q : α → ℕ} {a b : α → List ℕ} (hq : ComputableInPolyTime q input encNat)
    (ha : ComputableInPolyTime a input (encList encNat))
    (hb : ComputableInPolyTime b input (encList encNat)) :
    ComputableInPolyTime (fun x => Cslib.Crypto.addResidues (q x) (a x) (b x)) input
      (encList encNat) := by
  realize_ppt [Cslib.Crypto.addResidues]

/-- Coefficientwise subtraction of computed residue lists modulo a computed binary modulus. -/
@[fun_prop]
theorem subResidues {q : α → ℕ} {a b : α → List ℕ} (hq : ComputableInPolyTime q input encNat)
    (ha : ComputableInPolyTime a input (encList encNat))
    (hb : ComputableInPolyTime b input (encList encNat)) :
    ComputableInPolyTime (fun x => Cslib.Crypto.subResidues (q x) (a x) (b x)) input
      (encList encNat) := by
  fun_prop [Cslib.Crypto.subResidues]

/-- Coefficientwise scaling of a computed residue list by a computed factor modulo a computed binary
modulus. -/
@[fun_prop]
theorem scaleResidues {q c : α → ℕ} {a : α → List ℕ} (hq : ComputableInPolyTime q input encNat)
    (hc : ComputableInPolyTime c input encNat)
    (ha : ComputableInPolyTime a input (encList encNat)) :
    ComputableInPolyTime (fun x => Cslib.Crypto.scaleResidues (q x) (c x) (a x)) input
      (encList encNat) := by
  realize_ppt [Cslib.Crypto.scaleResidues]

/-- Padding a computed residue list to a computed unary length modulo a computed binary modulus. -/
@[fun_prop]
theorem padResidues {d q : α → ℕ} {l : α → List ℕ} (hd : ComputableInPolyTime d input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hl : ComputableInPolyTime l input (encList encNat)) :
    ComputableInPolyTime (fun x => Cslib.Crypto.padResidues (d x) (q x) (l x)) input
      (encList encNat) := by
  realize_ppt [Cslib.Crypto.padResidues]

/-- The native inner product with a computed unary degree and binary modulus. -/
@[fun_prop]
theorem negacyclicInnerResidues {n q : α → ℕ} {a r : α → List (List ℕ)}
    (hn : ComputableInPolyTime n input encUnary) (hq : ComputableInPolyTime q input encNat)
    (ha : ComputableInPolyTime a input Cslib.Crypto.encPolyVecResidues)
    (hr : ComputableInPolyTime r input Cslib.Crypto.encPolyVecResidues) :
    ComputableInPolyTime (fun x => Cslib.Crypto.negacyclicInnerResidues (n x) (q x) (a x) (r x))
      input (encList encNat) := by
  realize_ppt [Cslib.Crypto.negacyclicInnerResidues]

/-- Centered reduction modulo a computed binary modulus is polynomial-time. -/
@[fun_prop]
theorem valMinAbsResidue {m r : α → ℕ} (hm : ComputableInPolyTime m input encNat)
    (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun x => Cslib.Crypto.valMinAbsResidue (m x) (r x)) input encIntBin := by
  realize_ppt [Cslib.Crypto.valMinAbsResidue]

end Turing.MultiTapeTM.ComputableInPolyTime
