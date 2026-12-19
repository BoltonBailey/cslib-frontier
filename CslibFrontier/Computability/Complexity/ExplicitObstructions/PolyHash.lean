/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.FieldTheory.Finite.BinaryFieldArithmetic

import CslibFrontier.Tactic.NatDegree
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Ring

/-!
# Algebraic `𝔽₂`-Linear Polynomial Hashing over `BinaryField`

Executable `𝔽₂`-linear polynomial evaluation `polyHashMod g α x` computing `∑ j, x_j α ^ j` in
`𝔽₂[X] / (g)`, its algebraic specification (`fieldOfBits_polyHashMod`), existence of an injective
seed for any small subset of `{0, 1} ^ n` (`exists_injective_polyHashMod`), and coordinatewise
representation as `𝔽₂`-linear parity masks (`polyHashMod_eq_xorMask`).

## Main definitions

* `Cslib.Complexity.polyHashMod`: executable `𝔽₂`-linear polynomial hash over `𝔽₂[X] / (g)`.
* `Cslib.Complexity.xorMask`: `𝔽₂`-linear mask evaluation via `Cslib.parityOn`.

## Main results

* `Cslib.Complexity.length_polyHashMod`: output width equals `g.length - 1`.
* `Cslib.Complexity.fieldOfBits_polyHashMod`: algebraic specification over `BinaryField w`.
* `Cslib.Complexity.exists_injective_polyHashMod`: existence of an injective hash seed.
* `Cslib.Complexity.polyHashMod_eq_xorMask`: every output bit is an `𝔽₂`-linear parity mask.
-/

public section

namespace Cslib.Complexity

open BitString Polynomial

/-- One step of `polyHashMod`: accumulate `pow` when bit `b` is `true`, then advance `pow` by
multiplying by `α` modulo `g`. -/
private def polyHashStep (g α : List Bool) (state : List Bool × List Bool) (b : Bool) :
    List Bool × List Bool :=
  let acc' := if b then state.2.zipWith xor state.1 else state.2
  (BinaryField.fieldMulMod g state.1 α, acc')

/-- Executable `𝔽₂`-linear polynomial hash: evaluates `∑ j, x_j α ^ j` in `𝔽₂[X] / (g)` where `g`
has width `w + 1` (representing a degree-`w` monic polynomial) and `α` holds `w` coordinates. -/
@[expose] def polyHashMod (g α x : List Bool) : List Bool :=
  let w := g.length - 1
  let init := (if w = 0 then [] else true :: List.replicate (w - 1) false, List.replicate w false)
  (x.foldl (fun state b =>
    let acc' := if b then state.2.zipWith xor state.1 else state.2
    (BinaryField.fieldMulMod g state.1 α, acc')) init).2

private theorem length_polyHashStep (g α : List Bool) (state : List Bool × List Bool) (b : Bool)
    (h1 : state.1.length = g.length - 1) (h2 : state.2.length = g.length - 1) :
    (polyHashStep g α state b).1.length = g.length - 1 ∧
      (polyHashStep g α state b).2.length = g.length - 1 := by
  refine ⟨BinaryField.length_fieldMulMod g state.1 α, ?_⟩
  cases b <;> simp [polyHashStep, h1, h2]

/-- Output length of `polyHashMod g α x`. -/
theorem length_polyHashMod (g α x : List Bool) :
    (polyHashMod g α x).length = g.length - 1 := by
  have h (l : List Bool) (st : List Bool × List Bool)
      (h1 : st.1.length = g.length - 1) (h2 : st.2.length = g.length - 1) :
      (l.foldl (polyHashStep g α) st).2.length = g.length - 1 := by
    induction l generalizing st with
    | nil => exact h2
    | cons b l ih =>
      have hs := length_polyHashStep g α st b h1 h2
      exact ih _ hs.1 hs.2
  refine h x _ ?_ List.length_replicate
  split_ifs with hw
  · simp [hw]
  · simp; omega

private theorem fieldOfBits_one_word {w : ℕ} (hw : w ≠ 0) :
    BinaryField.fieldOfBits (BinaryField.basis hw) (true :: List.replicate (w - 1) false) = 1 := by
  rw [← BinaryField.fieldOfBits_one hw]
  apply (BinaryField.basis hw).repr.injective
  ext u
  rw [BinaryField.repr_fieldOfBits, BinaryField.repr_fieldOfBits]
  rcases Fin.eq_zero_or_eq_succ (Fin.cast (Nat.succ_pred_eq_of_ne_zero hw).symm u) with h0 | ⟨j, hj⟩
  · have hu : u.val = 0 := by simpa using congrArg Fin.val h0
    simp [hu]
  · have hu : u.val = j.val + 1 := by simpa using congrArg Fin.val hj
    rw [hu, List.getD_cons_succ, List.getD_cons_succ, List.getD_nil,
      List.getD_eq_getElem _ _ (by simp), List.getElem_replicate]

private theorem fieldOfBits_zipWith_xor {w : ℕ} (hw : w ≠ 0) {a b : List Bool}
    (ha : a.length = w) (hb : b.length = w) :
    BinaryField.fieldOfBits (BinaryField.basis hw) (a.zipWith xor b) =
      BinaryField.fieldOfBits (BinaryField.basis hw) a +
        BinaryField.fieldOfBits (BinaryField.basis hw) b := by
  apply (BinaryField.basis hw).repr.injective
  ext u
  rw [map_add, add_apply, BinaryField.repr_fieldOfBits, BinaryField.repr_fieldOfBits,
    BinaryField.repr_fieldOfBits,
    List.getD_eq_getElem _ _ (by simp [ha, hb, u.isLt]),
    List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega), List.getElem_zipWith]
  cases a[u.val] <;> cases b[u.val] <;> decide

private theorem fieldOfBits_replicate_false {w : ℕ} (hw : w ≠ 0) :
    BinaryField.fieldOfBits (BinaryField.basis hw) (List.replicate w false) = 0 := by
  apply (BinaryField.basis hw).repr.injective
  ext u
  rw [map_zero, zero_apply, BinaryField.repr_fieldOfBits,
    List.getD_eq_getElem _ _ (by simp [u.isLt]), List.getElem_replicate]
  rfl

private theorem fieldOfBits_polyHashStep_foldl {w : ℕ} (hw : w ≠ 0) (α : List Bool) :
    ∀ (x pow acc : List Bool),
      pow.length = w → acc.length = w →
      BinaryField.fieldOfBits (BinaryField.basis hw)
          (x.foldl (polyHashStep (BinaryField.modulusBits w) α) (pow, acc)).2 =
        BinaryField.fieldOfBits (BinaryField.basis hw) acc +
          BinaryField.fieldOfBits (BinaryField.basis hw) pow *
            aeval (BinaryField.fieldOfBits (BinaryField.basis hw) α) (polyOfBits x)
  | [], _, _, _, _ => by
      simp only [List.foldl_nil, polyOfBits_nil, map_zero, mul_zero, add_zero]
  | b :: x, pow, acc, hpow, hacc => by
      have hmlen : (BinaryField.modulusBits w).length - 1 = w := by
        rw [BinaryField.length_modulusBits hw]; omega
      have hs := length_polyHashStep (BinaryField.modulusBits w) α (pow, acc) b
        (hpow.trans hmlen.symm) (hacc.trans hmlen.symm)
      rw [List.foldl_cons,
        fieldOfBits_polyHashStep_foldl hw α x _ _ (hs.1.trans hmlen) (hs.2.trans hmlen)]
      dsimp only [polyHashStep]
      rw [BinaryField.fieldOfBits_fieldMulMod hw, polyOfBits_cons, map_add, map_mul, aeval_C,
        aeval_X]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, bitEquiv_symm_false, map_zero, zero_add]
        ring
      · simp only [↓reduceIte, bitEquiv_symm_true, map_one, fieldOfBits_zipWith_xor hw hacc hpow]
        ring

/-- Algebraic specification of `polyHashMod`: with `g = modulusBits w`, `polyHashMod g α x`
represents `aeval (fieldOfBits α) (polyOfBits x)` in `BinaryField w`. -/
theorem fieldOfBits_polyHashMod {w : ℕ} (hw : w ≠ 0) (α x : List Bool) :
    BinaryField.fieldOfBits (BinaryField.basis hw)
        (polyHashMod (BinaryField.modulusBits w) α x) =
      aeval (BinaryField.fieldOfBits (BinaryField.basis hw) α) (polyOfBits x) := by
  have hmlen : (BinaryField.modulusBits w).length - 1 = w := by
    rw [BinaryField.length_modulusBits hw]; omega
  change BinaryField.fieldOfBits (BinaryField.basis hw)
    (x.foldl (polyHashStep (BinaryField.modulusBits w) α) _).2 = _
  simp only [hmlen, hw, ↓reduceIte]
  rw [fieldOfBits_polyHashStep_foldl hw α x _ _ (by simp; omega) List.length_replicate,
    fieldOfBits_replicate_false hw, fieldOfBits_one_word hw, zero_add, one_mul]

private theorem polyOfBits_ofFn_inj {n : ℕ} {x y : BitString n}
    (h : polyOfBits (List.ofFn x) = polyOfBits (List.ofFn y)) : x = y := by
  funext i
  have h' := congrArg (fun p => p.coeff i.val) h
  rw [coeff_polyOfBits, coeff_polyOfBits,
    List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getD_eq_getElem _ _ (by simp [i.isLt]),
    List.getElem_ofFn, List.getElem_ofFn] at h'
  exact bitEquiv.symm.injective h'

/-- **Existence of an injective `𝔽₂`-linear polynomial hash.** For any finite set `S` of `n`-bit
strings and any width `w : ℕ` with `n * S.card * S.card < 2 ^ w`, there exists a seed
`α : BitString w` such that `polyHashMod (modulusBits w) (List.ofFn α)` is injective on `S`. -/
theorem exists_injective_polyHashMod {n w : ℕ} (S : Finset (BitString n))
    (hcard : n * S.card * S.card < 2 ^ w) :
    ∃ α : BitString w,
      ∀ x ∈ S, ∀ y ∈ S,
        polyHashMod (BinaryField.modulusBits w) (List.ofFn α) (List.ofFn x) =
          polyHashMod (BinaryField.modulusBits w) (List.ofFn α) (List.ofFn y) →
        x = y := by
  classical
  rcases eq_or_ne w 0 with rfl | hw
  · refine ⟨Fin.elim0, fun x hx y _ _ => ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · exact Subsingleton.elim x y
    · have h0 : S.card = 0 := by
        have : n * S.card * S.card = 0 := Nat.lt_one_iff.mp (by simpa using hcard)
        rcases Nat.mul_eq_zero.mp this with hns | hS
        · exact (Nat.mul_eq_zero.mp hns).resolve_left hn
        · exact hS
      exact (Finset.notMem_empty x (Finset.card_eq_zero.mp h0 ▸ hx)).elim
  let badPair : BitString n × BitString n → Finset (BinaryField w) := fun p =>
    if p.1 = p.2 then ∅
    else Finset.univ.filter fun a : BinaryField w =>
      aeval a (polyOfBits (List.ofFn p.1)) = aeval a (polyOfBits (List.ofFn p.2))
  let bad : Finset (BinaryField w) := (S ×ˢ S).biUnion badPair
  have hbad_pair : ∀ p ∈ S ×ˢ S, (badPair p).card ≤ n := by
    intro p _
    dsimp only [badPair]
    split_ifs with heq
    · simp
    · let P : (ZMod 2)[X] := polyOfBits (List.ofFn p.1) - polyOfBits (List.ofFn p.2)
      let Q : (BinaryField w)[X] := P.map (algebraMap (ZMod 2) (BinaryField w))
      have hQne : Q ≠ 0 := fun hQ => sub_ne_zero.mpr (fun h => heq (polyOfBits_ofFn_inj h))
        (Polynomial.map_injective _ (RingHom.injective _) (hQ.trans (Polynomial.map_zero _).symm))
      have hsub : (Finset.univ.filter fun a : BinaryField w =>
          aeval a (polyOfBits (List.ofFn p.1)) = aeval a (polyOfBits (List.ofFn p.2))) ⊆
          Q.roots.toFinset := fun a ha => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot.def,
          Polynomial.eval_map, ← Polynomial.aeval_def, map_sub, ha, sub_self]
      have _ : (polyOfBits (List.ofFn p.1)).degree < n := by
        simpa using degree_polyOfBits_lt (List.ofFn p.1)
      have _ : (polyOfBits (List.ofFn p.2)).degree < n := by
        simpa using degree_polyOfBits_lt (List.ofFn p.2)
      exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' Q).trans (by nat_degree)))
  have hbad_lt : bad.card < (Finset.univ : Finset (BinaryField w)).card := by
    rw [Finset.card_univ, BinaryField.card hw]
    calc
      bad.card ≤ ∑ p ∈ S ×ˢ S, (badPair p).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S ×ˢ S, n := Finset.sum_le_sum hbad_pair
      _ = n * S.card * S.card := by simp [Finset.card_product]; ring
      _ < 2 ^ w := hcard
  obtain ⟨a, -, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨BinaryField.equivBits hw a, fun x hx y hy hhash => ?_⟩
  by_contra hxy
  refine ha_not (Finset.mem_biUnion.mpr ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, ?_⟩)
  simp only [badPair, hxy, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 := congrArg (BinaryField.fieldOfBits (BinaryField.basis hw)) hhash
  rwa [fieldOfBits_polyHashMod hw, fieldOfBits_polyHashMod hw, BinaryField.fieldOfBits_ofFn hw,
    AddEquiv.symm_apply_apply] at h1

/-- `𝔽₂`-linear mask evaluation: XOR of the bits of `x` selected by `mask`, defined via
`Cslib.parityOn`. -/
@[expose] def xorMask {n : ℕ} (mask : Fin n → Bool) (x : BitString n) : Bool :=
  parityOn (Finset.univ.filter fun j => mask j = true) x

/-- Every output bit of `polyHashMod (modulusBits w) α` is an `𝔽₂`-linear function `xorMask` of the
input string. -/
theorem polyHashMod_eq_xorMask {n w : ℕ} (α : List Bool) (i : Fin w) :
    ∃ mask : Fin n → Bool, ∀ x : BitString n,
      (polyHashMod (BinaryField.modulusBits w) α (List.ofFn x)).getD i.val false =
        xorMask mask x := by
  have hw : w ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
  let a : BinaryField w := BinaryField.fieldOfBits (BinaryField.basis hw) α
  refine ⟨fun j => BinaryField.equivBits hw (a ^ j.val) i, fun x => ?_⟩
  rw [xorMask, parityOn_eq_sum, Finset.sum_filter, ← BinaryField.equivBits_fieldOfBits hw,
    fieldOfBits_polyHashMod hw, aeval_polyOfBits, List.length_ofFn, Finset.sum_range, map_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem _ _ (by simp [j.isLt]), List.getElem_ofFn]
  cases x j <;> simp only [bitEquiv_symm_false, bitEquiv_symm_true, zero_smul, one_smul,
    map_zero, Pi.zero_apply] <;> cases BinaryField.equivBits hw (a ^ j.val) i <;> rfl

end Cslib.Complexity
