/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ActiveCall
public import CslibFrontier.Computability.PolyTime.GaloisRingSeries
import CslibFrontier.Computability.PolyTime.GaloisRingUnits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Native tapered recovery (Lemma D.5) on coefficient lists

This file gives the native procedure behind the recovery step of the contraction algorithm of
[OpenAI2026ETH] (§D.4.4, Lemma D.5, pp. 60–61), and proves that it computes the mathematical
recovery `Cslib.Circuits.Frontier.recoverFromValues` of
`CslibFrontier/Computability/Circuit/Frontier/TensorNetwork/ActiveCall.lean` modulo `2 ^ p`.

**Input.** A precision `p`, a shift `Δ`, the monic polynomial `fl` of
`CslibFrontier/Computability/PolyTime/GaloisRingArithmetic.lean`, the parameters `a, u, h`, the
interpolation points `ζ` and, for each node index `k < 2 ^ (a + 1)`, `k ≠ 2 ^ a` (the node
`t = k - 2 ^ a`, `NativeRecovery.node`), the values at the points. All arithmetic is in
`A_N = (ℤ / 2 ^ N)[U] / (f)` with `N = p + Δ`.

**Procedure** (`NativeRecovery.recover`). For each node `t` of multiplicity `J = q_t`:

1. interpolate the values (`GaloisRingArith.interp`);
2. multiply by the reciprocal of `E_t(t + α z)` below `z ^ J` (`NativeRecovery.recip`). Each factor
   of `E_t(t + α z)` is a power of `1 + c_q z` with `c_q = α / (t - q)`, a `2`-adic integer
   (`NativeRecovery.slopeConst`), whose reciprocal is the geometric series of `-c_q`;
3. combine the `J` coefficients with the multipliers `2 ^ Δ E_t(0) (-t / α) ^ j`
   (`NativeRecovery.coeffMult`). Since `E_t(0) = ∏_q (-q c_q / α) ^ (q_q)`, the multiplier is
   `2 ^ (Δ - (a + 1)(M_t + j)) ∏_q (-q c_q) ^ (q_q) (-t) ^ j` with `M_t = ∑_q q_q`, a `2`-adic
   integer once `Δ ≥ (a + 1)(M_t + j)`.

The sum over the nodes is `2 ^ Δ` times the recovered value. Dividing its coordinates by
`2 ^ Δ` (`GaloisRingArith.shiftDown`) gives the recovered value modulo `2 ^ p`.

**Precision.** The values at node `t` need only be known modulo `2 ^ p_t`: the multipliers have
`2`-adic valuation at least `Δ + p - p_t` when `p + 6 h D_t + q_t (a + 1) ≤ p_t`
((D.10) and the evaluation loss), so the error is killed in `A_N`. This is the precision estimate
of Lemma D.5 (`Cslib.Circuits.Frontier.exists_taperedRecovery_eq_add`), carried out natively.

**Correctness.** Let `π : B → A_N` be a ring homomorphism from a subring `B ⊇ ℤ_(2)` of a
`ℚ`-algebra `K` (in the manuscript, `B = O`). The native interpolant is the image of the
interpolant over `B` modulo `2 ^ p_t` (`NativeRecovery.exists_pval_interp_eq_add`), the Hermite
quotient over `K` of a polynomial over `B` is the image of its product with the reciprocal series
(`NativeRecovery.hermiteQuotient_map_subtype`), and `2 ^ Δ` times the recovered value is the sum
of the node contributions over `B` (`NativeRecovery.two_pow_mul_recoverFromValues`). So when the
recovered value `recoverFromValues B a u h ζ v` lies in `B`, native recovery computes its image
modulo `2 ^ p` (`NativeRecovery.val_recover`).

**Polynomial time.** Every loop is a fold over a range or over the other node indices, so native
recovery is polynomial-time with the precision, the shift, the parameters and `2 ^ a` in unary
(`NativeRecovery.computableInPolyTime_recover`).

## Main definitions

* `Cslib.Circuits.Frontier.NativeRecovery.slopeConst`: the constant `α / (t - q)`.
* `Cslib.Circuits.Frontier.NativeRecovery.recip`: the truncated reciprocal of `E_t(t + α z)`.
* `Cslib.Circuits.Frontier.NativeRecovery.coeffMult`: the multipliers.
* `Cslib.Circuits.Frontier.NativeRecovery.recover`: native tapered recovery.
* `Cslib.Circuits.Frontier.NativeRecovery.storeValue`: storing a value in the table that `recover`
  reads, the accumulator update of a recursive call.
* `Cslib.Circuits.Frontier.NativeRecovery.recipSeries`,
  `Cslib.Circuits.Frontier.NativeRecovery.gamma`: the reciprocal and the multipliers over
  `ℤ_(2)`.
* `Cslib.Circuits.Frontier.NativeRecovery.nodeSum`: the contribution of a node over `B`.

## Main results

* `Cslib.Circuits.Frontier.NativeRecovery.val_slopeConst`: the constant `α / (t - q)` is correct.
* `Cslib.Circuits.Frontier.NativeRecovery.val_recip`: the native reciprocal is correct below
  `z ^ J`.
* `Cslib.Circuits.Frontier.NativeRecovery.val_coeffMult`,
  `Cslib.Circuits.Frontier.NativeRecovery.coe_gamma`: the native multiplier is the image of
  `2 ^ Δ E_t(0) (-t / α) ^ j`.
* `Cslib.Circuits.Frontier.NativeRecovery.gamma_mul_two_pow_eq_zero`: under the precision
  hypothesis of Lemma D.5, the multipliers annihilate `2 ^ p_t` in `A_(p + Δ)`.
* `Cslib.Circuits.Frontier.NativeRecovery.sum_recoveryNodes`,
  `Cslib.Circuits.Frontier.NativeRecovery.prod_others`: sums and products over the nodes as
  iterations over node indices.
* `Cslib.Circuits.Frontier.NativeRecovery.exists_pval_interp_eq_add`: the interpolation bridge.
* `Cslib.Circuits.Frontier.NativeRecovery.invOfUnit_hermiteBasis_comp`,
  `Cslib.Circuits.Frontier.NativeRecovery.hermiteQuotient_map_subtype`: the reciprocal series
  inverts `E_t(t + α z)`, so the Hermite quotient of a polynomial over `B` is integral.
* `Cslib.Circuits.Frontier.NativeRecovery.two_pow_mul_recoverFromValues`: `2 ^ Δ` times the
  recovered value as a sum over `B`.
* `Cslib.Circuits.Frontier.NativeRecovery.val_recover`,
  `Cslib.Circuits.Frontier.NativeRecovery.val_recover_of_eq_add`: native recovery computes the
  mathematical recovery modulo `2 ^ p`.
* `Cslib.Circuits.Frontier.NativeRecovery.computableInPolyTime_recover`: native recovery is
  polynomial-time.
* `Cslib.Circuits.Frontier.NativeRecovery.getD_foldl_storeValue`,
  `Cslib.Circuits.Frontier.NativeRecovery.computableInPolyTime_storeValue`: storing a sequence of
  values gives each node index its values in order, in polynomial time.

## References

* [OpenAI, *The Exponential Time Hypothesis is False*][OpenAI2026ETH], §D.4.4, Lemma D.5,
  (D.9)–(D.10), pp. 60–61.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.NativeRecovery

open Cslib.GaloisRingArith Polynomial Finset
open Cslib.ForMathlib.Polynomial (hermiteBasis neg_le_padicValRat_eval_zero_hermiteBasis_taper)
open scoped TensorNetwork

/-! ### Nodes -/

/-- The node `t = k - 2 ^ a` of index `k`. -/
def node (a k : ℕ) : ℤ := (k : ℤ) - 2 ^ a

/-- The `2`-adic valuation of `d`, capped at `b`: the number of `i < b` with `2 ^ (i + 1) ∣ d`,
and `0` for `d = 0`. It is `v₂ d` when `d < 2 ^ b` (`NativeRecovery.twoVal_eq`). -/
def twoVal (b d : ℕ) : ℕ :=
  if d = 0 then 0 else ((List.range b).filter fun i => d % 2 ^ (i + 1) = 0).length

theorem twoVal_eq {b d : ℕ} (hd : d < 2 ^ b) : twoVal b d = multiplicity 2 d := by
  rcases eq_or_ne d 0 with rfl | h0
  · simp [twoVal]
  have hvb : multiplicity 2 d < b := (Nat.pow_lt_pow_iff_right one_lt_two).mp
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (pow_multiplicity_dvd _ _)).trans_lt hd)
  simp only [twoVal, h0, ↓reduceIte, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  rw [show ((List.range b).filter _).toFinset = range (multiplicity 2 d) by
      ext i
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq,
        ← Nat.dvd_iff_mod_eq_zero, multiplicity_dvd_iff_le h0, mem_range]
      omega, card_range]

/-- The multiplicity `q_t = h (u - v₂ t)` of the node of index `k`. -/
def mult (a u h k : ℕ) : ℕ := h * (u - twoVal (a + 1) (k - 2 ^ a + (2 ^ a - k)))

theorem mult_eq {a k : ℕ} (u h : ℕ) (hk : k < 2 ^ (a + 1)) :
    mult a u h k = taperMult u h (node a k) := by
  have : ((k : ℤ) - 2 ^ a).natAbs = k - 2 ^ a + (2 ^ a - k) := by
    have hpow : (2 : ℤ) ^ a = ((2 ^ a : ℕ) : ℤ) := by norm_cast
    omega
  rw [mult, taperMult, node, padicValInt, this, twoVal_eq (by grind [pow_succ])]

/-- The indices of the nodes other than the node of index `k`. -/
def others (a k : ℕ) : List ℕ :=
  (List.range (2 ^ (a + 1))).filter fun k' => k' ≠ 2 ^ a ∧ k' ≠ k

/-- The total multiplicity `M_t = ∑_{q ≠ t} q_q` of the other nodes. -/
def multSum (a u h k : ℕ) : ℕ := ((others a k).map (mult a u h)).sum

/-! ### Constants -/

/-- The integer `x - y` as a constant of `A_N`. -/
def diffConst (N : ℕ) (fl : List ℕ) (x y : ℕ) : List ℕ :=
  if x < y then neg N fl [y - x] else [x - y]

/-- The `2`-adic integer `2 ^ (a + 1) / (x - y)` as a constant of `A_N`, for
`0 < |x - y| ≤ 2 ^ (a + 1)`: with `|x - y| = 2 ^ v o`, `o` odd, it is
`± 2 ^ (a + 1 - v) o⁻¹`. -/
def slopeConst (N : ℕ) (fl : List ℕ) (a x y : ℕ) : List ℕ :=
  let d := x - y + (y - x)
  let v := twoVal (a + 1) d
  let w := mul N fl [2 ^ (a + 1 - v)] (inv N fl [d / 2 ^ v])
  if x < y then neg N fl w else w

/-! ### The reciprocal of `E_t(t + α z)` -/

/-- The geometric series `∑_{i < J} (-c) ^ i z ^ i`, the reciprocal of `1 + c z` below
`z ^ J`. -/
def geom (N : ℕ) (fl : List ℕ) (J : ℕ) (c : List ℕ) : List (List ℕ) :=
  (List.range J).map fun i => pow N fl (neg N fl c) i

/-- Multiply by the reciprocal of `(1 + c z) ^ m` below `z ^ J`. -/
def mulGeomPow (N : ℕ) (fl : List ℕ) (J : ℕ) (c : List ℕ) (m : ℕ) (R : List (List ℕ)) :
    List (List ℕ) :=
  (List.range m).foldl (fun R _ => tmul N fl J R (geom N fl J c)) R

/-- **The reciprocal of `E_t(t + α z)` below `z ^ J`**, for the node of index `k`: the product of
the reciprocals of `(1 + c_q z) ^ (q_q)` over the other nodes `q`, `c_q = α / (t - q)`. -/
def recip (N : ℕ) (fl : List ℕ) (a u h k J : ℕ) : List (List ℕ) :=
  (others a k).foldl (fun R k' => mulGeomPow N fl J (slopeConst N fl a k k') (mult a u h k') R)
    [one fl]

/-! ### The multipliers -/

/-- `∏_{q ≠ t} (-q c_q) ^ (q_q)` for the node of index `k`. -/
def basisNum (N : ℕ) (fl : List ℕ) (a u h k : ℕ) : List ℕ :=
  (others a k).foldl (fun acc k' => mul N fl acc
    (pow N fl (mul N fl (diffConst N fl (2 ^ a) k') (slopeConst N fl a k k')) (mult a u h k')))
    (one fl)

/-- The multiplier `2 ^ Δ E_t(0) (-t / α) ^ j` of the coefficient of `z ^ j` at the node of
index `k`, as `2 ^ (Δ - (a + 1)(M_t + j)) ∏_{q ≠ t} (-q c_q) ^ (q_q) (-t) ^ j`. -/
def coeffMult (N : ℕ) (fl : List ℕ) (a u h Δ k j : ℕ) : List ℕ :=
  mul N fl (mul N fl [2 ^ (Δ - (a + 1) * (multSum a u h k + j))] (basisNum N fl a u h k))
    (pow N fl (diffConst N fl (2 ^ a) k) j)

/-! ### Recovery -/

/-- The contribution of the node of index `k`, from its values `w` at the points `ζ`:
interpolate, divide by `E_t(t + α z)` below `z ^ q_t`, and combine the coefficients with the
multipliers. -/
def nodeTerm (N : ℕ) (fl : List ℕ) (a u h Δ : ℕ) (ζ : List (List ℕ)) (k : ℕ)
    (w : List (List ℕ)) : List ℕ :=
  let J := mult a u h k
  let Q := tmul N fl J (interp N fl ζ w) (recip N fl a u h k J)
  (List.range J).foldl (fun S j => add N fl S (mul N fl (coeffMult N fl a u h Δ k j) (Q.getD j [])))
    (zero fl)

/-- **Native tapered recovery.** From the values `W.getD k []` at the points `ζ` for each node
index `k`, the value recovered modulo `2 ^ p`, computing in `A_(p + Δ)` and dividing by
`2 ^ Δ` at the end. -/
def recover (p Δ : ℕ) (fl : List ℕ) (a u h : ℕ) (ζ : List (List ℕ)) (W : List (List (List ℕ))) :
    List ℕ :=
  shiftDown Δ ((List.range (2 ^ (a + 1))).foldl (fun S k =>
    if k = 2 ^ a then S else add (p + Δ) fl S (nodeTerm (p + Δ) fl a u h Δ ζ k (W.getD k [])))
    (zero fl))

/-! ### Storing the values -/

/-- Store the value `y` at node index `k`, after the values already stored there. This is the
accumulator update of a recursive call once the value at an interpolation point is complete;
`NativeRecovery.recover` reads the table. -/
def storeValue (W : List (List (List ℕ))) (k : ℕ) (y : List ℕ) : List (List (List ℕ)) :=
  (List.range (max W.length (k + 1))).map fun k' =>
    if k' = k then W.getD k' [] ++ [y] else W.getD k' []

theorem getD_storeValue (W : List (List (List ℕ))) (k : ℕ) (y : List ℕ) (k' : ℕ) :
    (storeValue W k y).getD k' [] = if k' = k then W.getD k [] ++ [y] else W.getD k' [] := by
  simp only [storeValue]
  split_ifs <;> grind [List.getElem?_eq_none]

/-- **Storing a sequence of values**: each node index receives its values in order. -/
theorem getD_foldl_storeValue (W : List (List (List ℕ))) (l : List (ℕ × List ℕ)) (k : ℕ) :
    (l.foldl (fun W e => storeValue W e.1 e.2) W).getD k [] =
      W.getD k [] ++ (l.filter fun e => e.1 = k).map Prod.snd := by
  induction l generalizing W with
  | nil => simp
  | cons e l ih =>
    simp only [List.foldl_cons, ih, getD_storeValue, List.filter_cons, decide_eq_true_eq]
    split_ifs <;> grind

/-! ### Correctness of the constants -/

variable {N : ℕ} {fl : List ℕ}

theorem val_diffConst (x y : ℕ) :
    val N fl (diffConst N fl x y) = (((x : ℤ) - y : ℤ) : Ring N fl) := by
  unfold diffConst
  split_ifs with h
  · simp [val_neg, val_singleton, Nat.cast_sub h.le]
  · simp [val_singleton, Nat.cast_sub (not_lt.mp h)]

/-- The `2`-adic integer `2 ^ (a + 1) / (t - q)` for distinct grid points. -/
noncomputable def slope (a : ℕ) {t q : ℤ} (ht : t ∈ cauchyGrid (2 ^ a))
    (hq : q ∈ cauchyGrid (2 ^ a)) (hne : q ≠ t) : ℤ₍₂₎ :=
  ⟨2 ^ (a + 1) / ((t : ℚ) - q), padicValuation_two_pow_div_le_one ht hq hne⟩

theorem node_mem_cauchyGrid {a k : ℕ} (hk : k < 2 ^ (a + 1)) : node a k ∈ cauchyGrid (2 ^ a) := by
  rw [cauchyGrid_two_pow, mem_Ico, node]
  have : (k : ℤ) < 2 ^ a + 2 ^ a := by
    rw [← two_mul, ← pow_succ']
    exact_mod_cast hk
  omega

theorem node_injective (a : ℕ) : Function.Injective (node a) := fun _ _ h => by
  dsimp only [node] at h; omega

/-- **The slope constant is correct**: for every ring homomorphism `ρ` from `ℤ_(2)`, it is the
image of `2 ^ (a + 1) / (t - q)`. -/
theorem val_slopeConst (hirr : Irreducible ((monicOf fl).map (Int.castRingHom (ZMod 2))))
    (ρ : ℤ₍₂₎ →+* Ring N fl) {a k k' : ℕ} (hk : k < 2 ^ (a + 1)) (hk' : k' < 2 ^ (a + 1))
    (hne : k' ≠ k) :
    val N fl (slopeConst N fl a k k') =
      ρ (slope a (node_mem_cauchyGrid hk) (node_mem_cauchyGrid hk')
        (fun h => hne (node_injective a h))) := by
  set d := k - k' + (k' - k)
  set v := multiplicity 2 d
  set o := d / 2 ^ v
  have hd0 : d ≠ 0 := by omega
  have hdv : d = 2 ^ v * o := (Nat.mul_div_cancel' (pow_multiplicity_dvd _ _)).symm
  have hodd : Odd o := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp fun h2 =>
    pow_succ_multiplicity_not_dvd hd0 (hdv.symm ▸ pow_succ 2 v ▸ Nat.mul_dvd_mul_left _ h2))
  have hva : v ≤ a + 1 := ((Nat.pow_lt_pow_iff_right one_lt_two).mp
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) (pow_multiplicity_dvd _ _)).trans_lt (by omega))).le
  have hc : slope a (node_mem_cauchyGrid hk) (node_mem_cauchyGrid hk')
      (fun h => hne (node_injective a h)) * (o : ℤ₍₂₎) =
      if k < k' then -((2 ^ (a + 1 - v) : ℕ) : ℤ₍₂₎) else ((2 ^ (a + 1 - v) : ℕ) : ℤ₍₂₎) := by
    apply Subtype.val_injective
    have hdiff : ((node a k : ℤ) : ℚ) - (node a k' : ℤ) =
        if k < k' then -((2 : ℚ) ^ v * o) else (2 : ℚ) ^ v * o := by
      rw [← Int.cast_sub, show (node a k : ℤ) - node a k' = if k < k' then -(d : ℤ) else d by
        dsimp only [node, d]; split_ifs <;> omega]
      split_ifs <;> simp [show ((d : ℕ) : ℚ) = (2 : ℚ) ^ v * o by exact_mod_cast hdv]
    simp only [slope, Subring.coe_mul, Subring.coe_natCast, apply_ite Subtype.val, Subring.coe_neg,
      hdiff]
    split_ifs <;> push_cast <;> field_simp [Nat.cast_ne_zero.mpr hodd.pos.ne'] <;>
      rw [← pow_add, Nat.add_sub_of_le hva]
  refine (isUnit_natCast_of_odd (p := N) (fl := fl) hodd).mul_left_inj.mp ?_
  have hinv : val N fl (inv N fl [o]) * (o : Ring N fl) = 1 := by
    rw [mul_comm, ← val_singleton (p := N) (fl := fl) o]
    exact val_mul_inv_of_isUnit hirr (by rw [val_singleton]; exact isUnit_natCast_of_odd hodd)
  rw [← map_natCast ρ, ← map_mul, hc]
  simp only [apply_ite ρ, map_neg, map_natCast, slopeConst]
  rw [show k - k' + (k' - k) = d from rfl, twoVal_eq (by omega), show d / 2 ^ v = o from rfl]
  split_ifs <;> simp [val_neg, val_mul, val_singleton, mul_assoc, hinv, v]

/-- The slope `2 ^ (a + 1) / (t - q)` for node indices `k, k'`, and `0` off the grid. -/
noncomputable def slope' (a k k' : ℕ) : ℤ₍₂₎ :=
  if h : k < 2 ^ (a + 1) ∧ k' < 2 ^ (a + 1) ∧ k' ≠ k then
    let ⟨hk, hk', hne⟩ := h
    slope a (node_mem_cauchyGrid hk) (node_mem_cauchyGrid hk')
      (fun e => hne (node_injective a e))
  else 0

theorem val_slopeConst' (hirr : Irreducible ((monicOf fl).map (Int.castRingHom (ZMod 2))))
    (ρ : ℤ₍₂₎ →+* Ring N fl) {a k k' : ℕ} (hk : k < 2 ^ (a + 1)) (hk' : k' < 2 ^ (a + 1))
    (hne : k' ≠ k) : val N fl (slopeConst N fl a k k') = ρ (slope' a k k') := by
  rw [val_slopeConst hirr ρ hk hk' hne, slope', dite_eq_left_of_eq_true (eq_true ⟨hk, hk', hne⟩)]

theorem coe_slope' {a k k' : ℕ} (hk : k < 2 ^ (a + 1)) (hk' : k' < 2 ^ (a + 1)) (hne : k' ≠ k) :
    ((slope' a k k' : ℤ₍₂₎) : ℚ) = 2 ^ (a + 1) / ((node a k : ℚ) - node a k') := by
  rw [slope', dite_eq_left_of_eq_true (eq_true ⟨hk, hk', hne⟩)]
  rfl

/-! ### Correctness of the reciprocal -/

/-- The geometric series `∑ (-c) ^ i z ^ i`, the inverse of `1 + c z`. -/
noncomputable def geomSeries {R : Type*} [CommRing R] (c : R) : PowerSeries R :=
  PowerSeries.mk fun i => (-c) ^ i

theorem one_add_mul_geomSeries {R : Type*} [CommRing R] (c : R) :
    (1 + PowerSeries.C c * PowerSeries.X) * geomSeries c = 1 := by
  ext (_ | n)
  · simp [geomSeries]
  · simp only [add_mul, one_mul, map_add, PowerSeries.coeff_one, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, geomSeries, PowerSeries.coeff_mk, pow_succ, Nat.succ_ne_zero,
      ↓reduceIte, mul_neg]
    ring

/-- The reciprocal of `E_t(t + α z)` over `ℤ_(2)` for the node of index `k`, in the order of
`NativeRecovery.recip`. -/
noncomputable def recipSeries (a u h k : ℕ) : PowerSeries ℤ₍₂₎ :=
  (others a k).foldl (fun ψ k' => ψ * geomSeries (slope' a k k') ^ mult a u h k') 1

theorem mem_others {a k k' : ℕ} : k' ∈ others a k ↔ k' < 2 ^ (a + 1) ∧ k' ≠ 2 ^ a ∧ k' ≠ k := by
  simp [others]

/-- A truncated product computes the coefficients of the product of power series. -/
theorem val_tmul_eq {ρ : ℤ₍₂₎ →+* Ring N fl} {J : ℕ} {P G : List (List ℕ)}
    {φ χ : PowerSeries ℤ₍₂₎} (hP : ∀ i < J, val N fl (P.getD i []) = ρ (PowerSeries.coeff i φ))
    (hG : ∀ i < J, val N fl (G.getD i []) = ρ (PowerSeries.coeff i χ)) {i : ℕ} (hi : i < J) :
    val N fl ((tmul N fl J P G).getD i []) = ρ (PowerSeries.coeff i (φ * χ)) := by
  rw [val_tmul _ _ hi, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun l m => PowerSeries.coeff l φ * PowerSeries.coeff m χ), map_sum]
  exact sum_congr rfl fun l hl => by
    have hl' := mem_range.mp hl
    rw [hP l (by omega), hG (i - l) (by omega), map_mul]

theorem val_geom {ρ : ℤ₍₂₎ →+* Ring N fl} {J : ℕ} {c : List ℕ} {γ : ℤ₍₂₎}
    (hc : val N fl c = ρ γ) {i : ℕ} (hi : i < J) :
    val N fl ((geom N fl J c).getD i []) = ρ (PowerSeries.coeff i (geomSeries γ)) := by
  rw [geom, List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range,
    val_pow, val_neg, hc, geomSeries, PowerSeries.coeff_mk, map_pow, map_neg]

theorem mulGeomPow_succ (N : ℕ) (fl : List ℕ) (J : ℕ) (c : List ℕ) (m : ℕ)
    (R : List (List ℕ)) :
    mulGeomPow N fl J c (m + 1) R = tmul N fl J (mulGeomPow N fl J c m R) (geom N fl J c) := by
  rw [mulGeomPow, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    ← mulGeomPow]

/-- **The native reciprocal is correct**: its coefficients below `z ^ J` are the images of those
of `NativeRecovery.recipSeries`. -/
theorem val_recip (hirr : Irreducible ((monicOf fl).map (Int.castRingHom (ZMod 2))))
    (ρ : ℤ₍₂₎ →+* Ring N fl) {a u h k J : ℕ} (hk : k < 2 ^ (a + 1)) {i : ℕ} (hi : i < J) :
    val N fl ((recip N fl a u h k J).getD i []) =
      ρ (PowerSeries.coeff i (recipSeries a u h k)) := by
  suffices ∀ (l : List ℕ), (∀ k' ∈ l, k' < 2 ^ (a + 1) ∧ k' ≠ k) → ∀ R ψ,
      (∀ i < J, val N fl (R.getD i []) = ρ (PowerSeries.coeff i ψ)) →
      ∀ i < J, val N fl ((l.foldl (fun R k' =>
        mulGeomPow N fl J (slopeConst N fl a k k') (mult a u h k') R) R).getD i []) =
        ρ (PowerSeries.coeff i (l.foldl (fun ψ k' =>
          ψ * geomSeries (slope' a k k') ^ mult a u h k') ψ)) from
    this _ (fun _ hk' => let ⟨h1, _, h3⟩ := mem_others.mp hk'; ⟨h1, h3⟩) _ _
      (fun i _ => by cases i <;> simp [PowerSeries.coeff_one]) i hi
  intro l
  induction l with
  | nil => exact fun _ _ _ hR => hR
  | cons k' l ih =>
    intro hl R ψ hR
    rw [List.foldl_cons, List.foldl_cons]
    obtain ⟨hk', hne⟩ := hl k' List.mem_cons_self
    refine ih (fun _ h => hl _ (List.mem_cons_of_mem _ h)) _ _ ?_
    generalize mult a u h k' = m
    induction m with
    | zero => simpa [mulGeomPow] using hR
    | succ m ihm =>
      exact fun _ hi => by
        rw [mulGeomPow_succ, pow_succ, ← mul_assoc]
        exact val_tmul_eq ihm (fun _ => val_geom (val_slopeConst' hirr ρ hk hk' hne)) hi

/-! ### Products over the nodes -/

/-- The nodes are the images of the indices `k < 2 ^ (a + 1)`, `k ≠ 2 ^ a`. -/
theorem recoveryNodes_eq_image (a : ℕ) :
    recoveryNodes a = ((range (2 ^ (a + 1))).filter (· ≠ 2 ^ a)).image (node a) := by
  ext q
  simp only [recoveryNodes_eq, mem_erase, mem_Ico, mem_image, mem_filter, mem_range, node]
  have hL : (2 : ℤ) ^ a = ((2 ^ a : ℕ) : ℤ) := by push_cast; rfl
  rw [hL, pow_succ']
  exact ⟨fun ⟨_, _, _⟩ => ⟨(q + (2 ^ a : ℕ)).toNat, by omega⟩, by rintro ⟨_, ⟨_, _⟩, rfl⟩; omega⟩

/-- The other nodes, as integers, are the nonzero grid points other than `t`. -/
@[to_additive /-- The other nodes, as integers, are the nonzero grid points other than `t`. -/]
theorem prod_others {M : Type*} [CommMonoid M] (f : ℤ → M) {a k : ℕ} :
    ((others a k).map fun k' => f (node a k')).prod =
      ∏ q ∈ (recoveryNodes a).erase (node a k), f q := by
  have hset : ((others a k).map (node a)).toFinset = (recoveryNodes a).erase (node a k) := by
    ext q
    simp only [List.mem_toFinset, List.mem_map, mem_others, recoveryNodes_eq_image, mem_erase,
      mem_image, mem_filter, mem_range]
    grind [node_injective a]
  rw [← hset, List.prod_toFinset _ ((List.nodup_range.filter _).map (node_injective a) :
    ((others a k).map (node a)).Nodup), List.map_map]
  rfl

/-- A sum over the nodes is a sum over the node indices. -/
theorem sum_recoveryNodes {M : Type*} [AddCommMonoid M] (f : ℤ → M) (a : ℕ) :
    ∑ t ∈ recoveryNodes a, f t =
      ∑ k ∈ range (2 ^ (a + 1)), if k = 2 ^ a then 0 else f (node a k) := by
  rw [recoveryNodes_eq_image, sum_image fun _ _ _ _ e => node_injective a e, sum_ite,
    sum_const_zero, zero_add]

/-! ### Correctness of the multipliers -/

/-- A fold of multiplications is a product. -/
theorem val_foldl_mul {ι : Type*} (g : ι → List ℕ) (l : List ι) (c : List ℕ) :
    val N fl (l.foldl (fun acc x => mul N fl acc (g x)) c) =
      val N fl c * (l.map fun x => val N fl (g x)).prod := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, val_mul, List.map_cons, List.prod_cons, mul_assoc]

/-- The multiplier `2 ^ Δ E_t(0) (-t / α) ^ j` as a `2`-adic integer:
`2 ^ (Δ - (a + 1)(M_t + j)) ∏_{q ≠ t} (-q c_q) ^ (q_q) (-t) ^ j`. -/
noncomputable def gamma (a u h Δ k j : ℕ) : ℤ₍₂₎ :=
  ((2 ^ (Δ - (a + 1) * (multSum a u h k + j)) : ℕ) : ℤ₍₂₎) *
    ((others a k).map fun k' : ℕ =>
      (((((2 ^ a : ℕ) : ℤ) - (k' : ℤ) : ℤ) : ℤ₍₂₎) * slope' a k k') ^ mult a u h k').prod *
    ((((2 ^ a : ℕ) : ℤ) - k : ℤ) : ℤ₍₂₎) ^ j

/-- **The native multiplier is correct.** -/
theorem val_coeffMult (hirr : Irreducible ((monicOf fl).map (Int.castRingHom (ZMod 2))))
    (ρ : ℤ₍₂₎ →+* Ring N fl) {a u h Δ k : ℕ} (hk : k < 2 ^ (a + 1)) (j : ℕ) :
    val N fl (coeffMult N fl a u h Δ k j) = ρ (gamma a u h Δ k j) := by
  simp only [coeffMult, basisNum, gamma, val_mul, val_singleton, val_pow, val_diffConst,
    val_foldl_mul, val_one, one_mul, map_mul, map_natCast, map_pow, map_intCast, map_list_prod,
    List.map_map]
  congr 2
  exact congrArg List.prod (List.map_congr_left fun k' hk' => by
    obtain ⟨hk'1, -, hk'3⟩ := mem_others.mp hk'
    simp only [Function.comp_apply, val_slopeConst' hirr ρ hk hk'1 hk'3, map_pow, map_mul,
      map_intCast])

/-- The value `E_t(0)` over `ℚ` as a product over the other node indices. -/
theorem eval_zero_hermiteBasis_eq_prod (a u h k : ℕ) :
    (hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : ℚ)) (taperMult u h) (node a k)).eval 0 =
      ((others a k).map fun k' =>
        (_root_.Ring.inverse ((node a k : ℚ) - node a k') * (0 - node a k')) ^
          mult a u h k').prod := by
  rw [eval_hermiteBasis, ← prod_others]
  exact congrArg List.prod (List.map_congr_left fun k' hk' => by
    rw [mult_eq u h (mem_others.mp hk').1])

/-- **The multiplier is `2 ^ Δ E_t(0) (-t / α) ^ j`.** -/
theorem coe_gamma {a u h Δ k j : ℕ} (hk : k < 2 ^ (a + 1))
    (hΔ : (a + 1) * (multSum a u h k + j) ≤ Δ) :
    ((gamma a u h Δ k j : ℤ₍₂₎) : ℚ) = 2 ^ Δ *
      (hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : ℚ)) (taperMult u h) (node a k)).eval 0 *
        (-(node a k : ℚ) / 2 ^ (a + 1)) ^ j := by
  have hpow (c : ℚ) (l : List ℕ) : (l.map (c ^ ·)).prod = c ^ l.sum := by
    induction l <;> simp [pow_add, *]
  rw [gamma, Subring.coe_mul, Subring.coe_mul, Subring.coe_natCast, Subring.coe_pow,
    Subring.coe_intCast, ← Subring.coe_subtype, map_list_prod, List.map_map,
    show ((others a k).map _).prod = (2 ^ (a + 1) : ℚ) ^ multSum a u h k *
        (hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : ℚ)) (taperMult u h) (node a k)).eval 0 by
      rw [eval_zero_hermiteBasis_eq_prod, multSum, ← hpow, List.map_map, ← List.prod_map_mul]
      refine congrArg List.prod (List.map_congr_left fun k' hk' => ?_)
      obtain ⟨hk'1, -, hk'3⟩ := mem_others.mp hk'
      simp only [Function.comp_apply, Subring.coe_subtype, Subring.coe_pow, Subring.coe_mul,
        coe_slope' hk hk'1 hk'3, Subring.coe_intCast, _root_.Ring.inverse_eq_inv',
        div_eq_mul_inv, node, ← mul_pow]
      exact congrArg (· ^ _) (by push_cast; ring),
    show (2 : ℚ) ^ Δ = ((2 ^ (Δ - (a + 1) * (multSum a u h k + j)) : ℕ) : ℚ) *
        (((2 : ℚ) ^ (a + 1)) ^ multSum a u h k * ((2 : ℚ) ^ (a + 1)) ^ j) by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add, ← pow_mul, ← pow_add, Nat.sub_add_cancel hΔ],
    show -(node a k : ℚ) = ((((2 ^ a : ℕ) : ℤ) - (k : ℤ) : ℤ) : ℚ) by
      simp only [node]; push_cast; ring, div_pow]
  field_simp

/-! ### Precision -/

theorem node_mem_recoveryNodes {a k : ℕ} (hk : k < 2 ^ (a + 1)) (hkL : k ≠ 2 ^ a) :
    node a k ∈ recoveryNodes a := by
  rw [recoveryNodes_eq_image]
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hk, hkL⟩)

/-- **The multipliers kill the input error.** If `p + 6 h D_t + q_t (a + 1) ≤ p_t`, the
multiplier of every coefficient below `z ^ q_t` is divisible by `2 ^ (N - p_t)` in `ℤ_(2)`,
`N = p + Δ`, so it annihilates `2 ^ p_t` in `A_N`. -/
theorem gamma_mul_two_pow_eq_zero (ρ : ℤ₍₂₎ →+* Ring N fl) {a u h Δ p pt k j : ℕ}
    (hk : k < 2 ^ (a + 1)) (hkL : k ≠ 2 ^ a) (hj : j < mult a u h k)
    (hΔ : (a + 1) * (multSum a u h k + j) ≤ Δ)
    (hpt : p + 6 * h * 2 ^ (a - padicValInt 2 (node a k)) + mult a u h k * (a + 1) ≤ pt)
    (hN : N = p + Δ) : ρ (gamma a u h Δ k j) * 2 ^ pt = 0 := by
  have h2N : (2 : Ring N fl) ^ N = 0 := by exact_mod_cast natCast_two_pow (p := N) (fl := fl)
  rcases le_or_gt N pt with hle | hlt
  · rw [← Nat.sub_add_cancel hle, pow_add, h2N, mul_zero, mul_zero]
  set e := N - pt
  have ht := node_mem_recoveryNodes hk hkL
  have hE0 : (hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : ℚ)) (taperMult u h)
      (node a k)).eval 0 ≠ 0 := eval_zero_hermiteBasis_ne_zero a u h
  have ht0 : (node a k : ℚ) ≠ 0 := by exact_mod_cast ne_of_mem_erase ht
  have hx0 : -(node a k : ℚ) / 2 ^ (a + 1) ≠ 0 := div_ne_zero (neg_ne_zero.mpr ht0) (by positivity)
  have hγ := coe_gamma (u := u) (h := h) hk hΔ
  have hγ0 : ((gamma a u h Δ k j : ℤ₍₂₎) : ℚ) ≠ 0 :=
    hγ ▸ mul_ne_zero (mul_ne_zero (by positivity) hE0) (pow_ne_zero _ hx0)
  have h2 : padicValRat 2 (2 : ℚ) = 1 := by exact_mod_cast padicValRat.self (p := 2) one_lt_two
  have hvE : -(6 * (h : ℤ) * 2 ^ (a - padicValInt 2 (node a k))) ≤ padicValRat 2
      ((hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : ℚ)) (taperMult u h) (node a k)).eval 0) :=
    recoveryNodes_eq a ▸ neg_le_padicValRat_eval_zero_hermiteBasis_taper (a := a) u h
      (mem_of_mem_erase (recoveryNodes_eq a ▸ ht)) (ne_of_mem_erase ht)
  have hmem : ((gamma a u h Δ k j : ℤ₍₂₎) : ℚ) / 2 ^ e ∈ ℤ₍₂₎ := by
    change Rat.padicValuation 2 _ ≤ 1
    simp only [Rat.padicValuation, Valuation.coe_mk, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk,
      div_ne_zero hγ0 (by positivity : (2 : ℚ) ^ e ≠ 0), ↓reduceIte, ← WithZero.exp_zero,
      WithZero.exp_le_exp]
    rw [padicValRat.div hγ0 (by positivity), padicValRat.pow, hγ,
      padicValRat.mul (mul_ne_zero (by positivity) hE0) (pow_ne_zero _ hx0),
      padicValRat.mul (by positivity) hE0, padicValRat.pow, padicValRat.pow,
      padicValRat.div (neg_ne_zero.mpr ht0) (by positivity), padicValRat.neg,
      padicValRat.of_int, padicValRat.pow, h2]
    push_cast
    nlinarith [show (p : ℤ) + 6 * h * 2 ^ (a - padicValInt 2 (node a k)) +
        (mult a u h k : ℤ) * (a + 1) ≤ pt by exact_mod_cast hpt,
      show (e : ℤ) = p + Δ - pt by omega, Nat.cast_le (α := ℤ).mpr hj.le,
      Nat.cast_nonneg (α := ℤ) (padicValInt 2 (node a k))]
  rw [show gamma a u h Δ k j = ((2 ^ e : ℕ) : ℤ₍₂₎) * ⟨_, hmem⟩ from
      Subtype.val_injective (by
        push_cast; exact (mul_div_cancel₀ _ (by positivity : (2 : ℚ) ^ e ≠ 0)).symm),
    map_mul, map_natCast, Nat.cast_pow, Nat.cast_ofNat, mul_right_comm, ← pow_add,
    Nat.sub_add_cancel hlt.le, h2N, zero_mul]

/-! ### The interpolation bridge -/

/-- **The interpolation bridge.** Let `π : B → A_N` be a ring homomorphism, and let the native
nodes `ζl` represent the images of nodes `ζ i ∈ B` with unit differences. If the native values
`w` agree with the images of `r i ∈ B` modulo `2 ^ e`, then the native interpolant agrees with the
image of the interpolant of `r` over `B` modulo `2 ^ e`. -/
theorem exists_pval_interp_eq_add (hirr : Irreducible ((monicOf fl).map (Int.castRingHom (ZMod 2))))
    {B : Type*} [CommRing B] (π : B →+* Ring N fl) {n : ℕ} (ζ : Fin n → B)
    (hζ : Pairwise fun k l => IsUnit (ζ k - ζ l)) (ζl : List (List ℕ)) (hlen : ζl.length = n)
    (hζl : ∀ i : Fin n, val N fl (ζl.getD i []) = π (ζ i)) (r : Fin n → B)
    (w : List (List ℕ)) (e : ℕ)
    (hw : ∀ i : Fin n, ∃ c, val N fl (w.getD i []) = π (r i) + 2 ^ e * c) :
    ∃ g : (Ring N fl)[X],
      pval N fl (interp N fl ζl w) = (Lagrange.ringInterpolate univ ζ r).map π + C (2 ^ e) * g := by
  subst hlen
  have hvs : ((univ : Finset (Fin ζl.length)) : Set (Fin ζl.length)).Pairwise
      fun i j => IsUnit (π (ζ i) - π (ζ j)) := fun _ _ _ _ hij => by
    simpa [map_sub] using (hζ hij).map π
  have hnat : pval N fl (interp N fl ζl w) =
      Lagrange.ringInterpolate univ (fun i => π (ζ i)) fun i => val N fl (w.getD i []) := by
    conv_lhs => rw [Lagrange.eq_ringInterpolate (f := pval N fl (interp N fl ζl w)) hvs
      (by simpa using degree_pval_interp_lt ζl w)]
    exact congrArg _ (funext fun i => by
      rw [← hζl, eval_pval_interp ζl w (fun j hj => val_mul_inv_of_isUnit hirr
        (isUnit_val_basisDen (fun k l hkl => by
          dsimp only; rw [hζl, hζl]; exact hvs (mem_univ _) (mem_univ _) hkl) ⟨j, hj⟩)) i.isLt])
  exact (Lagrange.exists_ringInterpolate_eq_add hvs
    (degree_map_le.trans_lt (Lagrange.degree_ringInterpolate_lt r)) (π := 2 ^ e)
    (r := fun i => val N fl (w.getD i [])) fun i _ =>
      let ⟨c, hc⟩ := hw i
      ⟨c, by rw [hc, eval_map, eval₂_at_apply,
        Lagrange.eval_ringInterpolate_at_node (fun _ _ _ _ hij => hζ hij) r (mem_univ i)]⟩).imp
    fun _ => hnat.trans

/-! ### The Hermite quotient over `B` -/

/-- A fold of multiplications is a list product. -/
@[to_additive /-- A fold of additions is a list sum. -/]
theorem foldl_mul_eq {M ι : Type*} [CommMonoid M] (g : ι → M) (l : List ι) (c : M) :
    l.foldl (fun x y => x * g y) c = c * (l.map g).prod := by
  induction l generalizing c with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.map_cons, List.prod_cons, mul_assoc]

theorem map_geomSeries {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (c : R) :
    PowerSeries.map f (geomSeries c) = geomSeries (f c) := by
  ext n
  simp [geomSeries, PowerSeries.coeff_map]

/-- Over `ℚ`, `E_t(t + α z)` times the reciprocal series is one. -/
theorem coe_hermiteBasis_comp_mul_recipSeries {a k : ℕ} (u h : ℕ) (hk : k < 2 ^ (a + 1)) :
    ((hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : ℚ)) (taperMult u h) (node a k)).comp
        (C (node a k : ℚ) + C (2 ^ (a + 1)) * X) : PowerSeries ℚ) *
      PowerSeries.map (ℤ₍₂₎).subtype (recipSeries a u h k) = 1 := by
  rw [hermiteBasis_comp_rat, ← prod_others (fun q : ℤ =>
      (1 + C ((2 : ℚ) ^ (a + 1) / ((node a k : ℚ) - q)) * X) ^ taperMult u h q),
    recipSeries, foldl_mul_eq, one_mul, ← Polynomial.coeToPowerSeries.ringHom_apply, map_list_prod,
    map_list_prod, List.map_map, List.map_map, ← List.prod_map_mul]
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨k', hk', rfl⟩ := List.mem_map.mp hx
  obtain ⟨hk'1, -, hk'3⟩ := mem_others.mp hk'
  simp only [Function.comp_apply, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_mul,
    Polynomial.coe_C, Polynomial.coe_X, map_geomSeries, Subring.coe_subtype,
    coe_slope' hk hk'1 hk'3, ← mult_eq u h hk'1]
  rw [← mul_pow, one_add_mul_geomSeries, one_pow]

section Hermite

variable {K : Type*} [CommRing K] [Algebra ℚ K]

/-- **The reciprocal series is the inverse of `E_t(t + α z)`** over every `ℚ`-algebra. -/
theorem invOfUnit_hermiteBasis_comp {a k : ℕ} (u h : ℕ) (hk : k < 2 ^ (a + 1))
    (hkL : k ≠ 2 ^ a) :
    PowerSeries.invOfUnit (((hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : K))
        (taperMult u h) (node a k)).comp (C (node a k : K) + C (2 ^ (a + 1)) * X) : K[X]) :
          PowerSeries K) 1 =
      PowerSeries.map ((algebraMap ℚ K).comp (ℤ₍₂₎).subtype) (recipSeries a u h k) := by
  have ht := node_mem_recoveryNodes hk hkL
  refine left_inv_eq_right_inv ((mul_comm _ _).trans (PowerSeries.mul_invOfUnit _ 1 (by
    simp [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero,
      eval_hermiteBasis_self (pairwise_isUnit_sub _) ht]))) ?_
  rw [show (((hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : K)) (taperMult u h)
      (node a k)).comp (C (node a k : K) + C (2 ^ (a + 1)) * X) : K[X]) : PowerSeries K) =
      PowerSeries.map (algebraMap ℚ K) (((hermiteBasis (recoveryNodes a) (fun q : ℤ => (q : ℚ))
        (taperMult u h) (node a k)).comp (C (node a k : ℚ) + C (2 ^ (a + 1)) * X) : ℚ[X]) :
          PowerSeries ℚ) by
    rw [← Polynomial.polynomial_map_coe, Polynomial.map_comp,
      map_hermiteBasis _ (pairwise_isUnit_sub _) ht, Polynomial.map_add, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
    simp only [map_intCast, map_pow, map_ofNat],
    PowerSeries.map_comp, RingHom.comp_apply, ← map_mul,
    coe_hermiteBasis_comp_mul_recipSeries u h hk, map_one]

/-- **The Hermite quotient over `B`.** For a polynomial `P` over `B`, the Hermite quotient over
`K` at the node of index `k` is the image of the truncation below `z ^ q_t` of the product of `P`
with the reciprocal series. -/
theorem hermiteQuotient_map_subtype (B : Subring K) (hB : ∀ c ∈ ℤ₍₂₎, algebraMap ℚ K c ∈ B)
    {a k : ℕ} (u h : ℕ) (hk : k < 2 ^ (a + 1)) (hkL : k ≠ 2 ^ a) (P : B[X]) :
    hermiteQuotient (recoveryNodes a) (fun q : ℤ => (q : K)) (taperMult u h) (2 ^ (a + 1))
        (node a k) ((P.map B.subtype : K[X]) : PowerSeries K) =
      (PowerSeries.trunc (mult a u h k) ((P : PowerSeries B) *
        PowerSeries.map (integerHom B hB) (recipSeries a u h k))).map B.subtype := by
  rw [hermiteQuotient, invOfUnit_hermiteBasis_comp u h hk hkL, ← subtype_comp_integerHom B hB,
    PowerSeries.map_comp, RingHom.comp_apply, Polynomial.polynomial_map_coe, ← map_mul,
    PowerSeries.trunc_map, mult_eq u h hk]

/-! ### Assembly -/

/-- The contribution of the node of index `k` to `2 ^ Δ` times the recovered value, over `B`:
`∑_{j < q_t} γ_{t,j} c_j`, where `c_j` is the coefficient of `z ^ j` in the product of `P` with
the reciprocal series and `γ_{t,j} = 2 ^ Δ E_t(0) (-t / α) ^ j` (`NativeRecovery.gamma`). -/
noncomputable def nodeSum (B : Subring K) (hB : ∀ c ∈ ℤ₍₂₎, algebraMap ℚ K c ∈ B)
    (a u h Δ k : ℕ) (P : B[X]) : B :=
  ∑ j ∈ range (mult a u h k), integerHom B hB (gamma a u h Δ k j) *
    PowerSeries.coeff j ((P : PowerSeries B) *
      PowerSeries.map (integerHom B hB) (recipSeries a u h k))

theorem multSum_add_mult {a k : ℕ} (u h : ℕ) (hk : k < 2 ^ (a + 1)) (hkL : k ≠ 2 ^ a) :
    multSum a u h k + mult a u h k = ∑ t ∈ recoveryNodes a, taperMult u h t := by
  rw [multSum, List.map_congr_left (g := fun k' => taperMult u h (node a k'))
      fun k' hk' => mult_eq u h (mem_others.mp hk').1,
    sum_others (fun q => taperMult u h q), mult_eq u h hk,
    sum_erase_add _ _ (node_mem_recoveryNodes hk hkL)]

theorem le_of_lt_mult {a u h Δ k j : ℕ} (hk : k < 2 ^ (a + 1)) (hkL : k ≠ 2 ^ a)
    (hj : j < mult a u h k) (hΔ : (a + 1) * ∑ t ∈ recoveryNodes a, taperMult u h t ≤ Δ) :
    (a + 1) * (multSum a u h k + j) ≤ Δ :=
  (Nat.mul_le_mul_left _ (by rw [← multSum_add_mult u h hk hkL]; omega)).trans hΔ

/-- **`2 ^ Δ` times the recovered value lies in `B`**, as the sum of the node contributions
`NativeRecovery.nodeSum`, once `Δ ≥ (a + 1) ∑_t q_t`. -/
theorem two_pow_mul_recoverFromValues (B : Subring K) (hB : ∀ c ∈ ℤ₍₂₎, algebraMap ℚ K c ∈ B)
    {a u h Δ : ℕ} (hΔ : (a + 1) * ∑ t ∈ recoveryNodes a, taperMult u h t ≤ Δ) {n : ℕ}
    (ζ : Fin n → B) (v : ℤ → Fin n → B) :
    2 ^ Δ * recoverFromValues B a u h ζ v =
      ((∑ k ∈ range (2 ^ (a + 1)), if k = 2 ^ a then 0 else
        nodeSum B hB a u h Δ k (Lagrange.ringInterpolate univ ζ (v (node a k))) : B) : K) := by
  rw [recoverFromValues_def, taperedRecovery_def, sum_recoveryNodes, mul_sum,
    AddSubmonoidClass.coe_finsetSum]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.mp hk
  split_ifs with hkL
  · simp
  rw [hermiteQuotient_map_subtype B hB u h hk' hkL, eval_map,
    PowerSeries.eval₂_trunc_eq_sum_range, eval_zero_hermiteBasis_eq a u h
      (node_mem_recoveryNodes hk' hkL), nodeSum, AddSubmonoidClass.coe_finsetSum, mul_sum,
    mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [Subring.coe_mul, show ((integerHom B hB (gamma a u h Δ k j) : B) : K) =
      algebraMap ℚ K ((gamma a u h Δ k j : ℤ₍₂₎) : ℚ) from rfl,
    coe_gamma (u := u) (h := h) hk' (le_of_lt_mult hk' hkL (mem_range.mp hj) hΔ),
    Subring.coe_subtype]
  simp only [map_mul, map_pow, map_ofNat]
  ring

/-- A fold that adds a term at each index of a range sums the terms. -/
theorem val_foldl_range (F : List ℕ → ℕ → List ℕ) (g : ℕ → Ring N fl)
    (hF : ∀ S k, val N fl (F S k) = val N fl S + g k) (c : List ℕ) (m : ℕ) :
    val N fl ((List.range m).foldl F c) = val N fl c + ∑ k ∈ range m, g k := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, hF, ih, sum_range_succ, add_assoc]

/-- **The native contribution of a node is correct**: if the native values agree with the
images of `r i` modulo `2 ^ p_t`, where `p + 6 h D_t + q_t (a + 1) ≤ p_t`, then the native
contribution of the node of index `k` is the image of `NativeRecovery.nodeSum`. -/
theorem val_nodeTerm (hirr : Irreducible ((monicOf fl).map (Int.castRingHom (ZMod 2))))
    (B : Subring K) (hB : ∀ c ∈ ℤ₍₂₎, algebraMap ℚ K c ∈ B) (π : B →+* Ring N fl)
    {p a u h Δ pt k : ℕ} (hk : k < 2 ^ (a + 1)) (hkL : k ≠ 2 ^ a)
    (hΔ : (a + 1) * ∑ t ∈ recoveryNodes a, taperMult u h t ≤ Δ) (hN : N = p + Δ)
    (hpt : 0 < mult a u h k →
      p + 6 * h * 2 ^ (a - padicValInt 2 (node a k)) + mult a u h k * (a + 1) ≤ pt)
    {n : ℕ} (ζ : Fin n → B) (hζ : Pairwise fun k l => IsUnit (ζ k - ζ l))
    (ζl : List (List ℕ)) (hlen : ζl.length = n)
    (hζl : ∀ i : Fin n, val N fl (ζl.getD i []) = π (ζ i)) (r : Fin n → B) (w : List (List ℕ))
    (hw : 0 < mult a u h k → ∀ i : Fin n, ∃ c, val N fl (w.getD i []) = π (r i) + 2 ^ pt * c) :
    val N fl (nodeTerm N fl a u h Δ ζl k w) =
      π (nodeSum B hB a u h Δ k (Lagrange.ringInterpolate univ ζ r)) := by
  rcases Nat.eq_zero_or_pos (mult a u h k) with h0 | hpos
  · simp [nodeTerm, nodeSum, h0]
  obtain ⟨g, hg⟩ := exists_pval_interp_eq_add hirr π ζ hζ ζl hlen hζl r w pt (hw hpos)
  set ρ := π.comp (integerHom B hB)
  rw [nodeTerm, val_foldl_range _ _ (fun _ _ => by rw [val_add, val_mul]), val_zero, zero_add,
    nodeSum, map_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [val_coeffMult hirr ρ hk j, val_tmul _ _ hj', map_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l m =>
      PowerSeries.coeff l ((Lagrange.ringInterpolate univ ζ r : B[X]) : PowerSeries B) *
        PowerSeries.coeff m (PowerSeries.map (integerHom B hB) (recipSeries a u h k))),
    map_sum, sum_congr rfl fun l hl => by
      rw [← coeff_pval, hg, coeff_add, coeff_map, coeff_C_mul,
        val_recip hirr ρ hk (by have := mem_range.mp hl; omega)]]
  simp only [add_mul, sum_add_distrib, mul_add, mul_assoc, Polynomial.coeff_coe,
    PowerSeries.coeff_map, map_mul]
  rw [← mul_sum, ← mul_assoc,
    gamma_mul_two_pow_eq_zero ρ hk hkL hj' (le_of_lt_mult hk hkL hj' hΔ) (hpt hpos) hN,
    zero_mul, add_zero]
  rfl

/-- **Native recovery computes the mathematical recovery modulo `2 ^ p`.** Let `π : B → A_N`,
`N = p + Δ`, be a ring homomorphism, with `Δ ≥ (a + 1) ∑_t q_t`. Let the native points `ζl`
represent the images of points `ζ i ∈ B` with unit differences, and at every node index `k` of
positive multiplicity let the native values `W.getD k []` agree with the images of the values
`v t i` at `t = node a k` modulo `2 ^ p_t`, where `p + 6 h D_t + q_t (a + 1) ≤ p_t`. If the
recovered value `recoverFromValues B a u h ζ v` is an element `R` of `B`, then native recovery
computes the reduction of `π R` modulo `2 ^ p`. -/
theorem val_recover (hirr : Irreducible ((monicOf fl).map (Int.castRingHom (ZMod 2))))
    (B : Subring K) (hB : ∀ c ∈ ℤ₍₂₎, algebraMap ℚ K c ∈ B) {p Δ : ℕ}
    (π : B →+* Ring (p + Δ) fl) {a u h : ℕ}
    (hΔ : (a + 1) * ∑ t ∈ recoveryNodes a, taperMult u h t ≤ Δ) (pt : ℤ → ℕ)
    (hpt : ∀ t ∈ recoveryNodes a, 0 < taperMult u h t →
      p + 6 * h * 2 ^ (a - padicValInt 2 t) + taperMult u h t * (a + 1) ≤ pt t)
    {n : ℕ} (ζ : Fin n → B) (hζ : Pairwise fun k l => IsUnit (ζ k - ζ l))
    (ζl : List (List ℕ)) (hlen : ζl.length = n)
    (hζl : ∀ i : Fin n, val (p + Δ) fl (ζl.getD i []) = π (ζ i)) (v : ℤ → Fin n → B)
    (W : List (List (List ℕ)))
    (hW : ∀ k < 2 ^ (a + 1), k ≠ 2 ^ a → 0 < mult a u h k → ∀ i : Fin n, ∃ c,
      val (p + Δ) fl ((W.getD k []).getD i []) = π (v (node a k) i) + 2 ^ pt (node a k) * c)
    {R : B} (hR : recoverFromValues B a u h ζ v = R) :
    val p fl (recover p Δ fl a u h ζl W) = reduce (Nat.le_add_right p Δ) fl (π R) := by
  refine val_shiftDown ?_
  have hsum' : (2 : B) ^ Δ * R = _ :=
    Subtype.val_injective (by push_cast; exact hR ▸ two_pow_mul_recoverFromValues B hB hΔ ζ v)
  rw [← map_ofNat π, ← map_pow, ← map_mul, hsum',
    val_foldl_range _ (fun k => if k = 2 ^ a then 0 else
      val (p + Δ) fl (nodeTerm (p + Δ) fl a u h Δ ζl k (W.getD k [])))
      (fun _ _ => by split_ifs <;> simp [val_add]), val_zero, zero_add, map_sum]
  refine sum_congr rfl fun k hk => ?_
  split_ifs with hkL
  · exact map_zero π |>.symm
  exact val_nodeTerm hirr B hB π (mem_range.mp hk) hkL hΔ rfl
    (fun hq => by
      rw [mult_eq u h (mem_range.mp hk)] at hq ⊢
      exact hpt _ (node_mem_recoveryNodes (mem_range.mp hk) hkL) hq)
    ζ hζ ζl hlen hζl _ _ (hW k (mem_range.mp hk) hkL)

/-- **Native recovery is correct modulo `2 ^ p`.** Under the hypotheses of
`NativeRecovery.val_recover`, if the recovered value agrees with an element `x` of `B` modulo
`2 ^ p` (as `TensorNetwork.exists_recoverFromValues_eq_add_of_children` gives for the
contraction), then native recovery computes the reduction of `π x` modulo `2 ^ p`. -/
theorem val_recover_of_eq_add
    (hirr : Irreducible ((monicOf fl).map (Int.castRingHom (ZMod 2))))
    (B : Subring K) (hB : ∀ c ∈ ℤ₍₂₎, algebraMap ℚ K c ∈ B) {p Δ : ℕ}
    (π : B →+* Ring (p + Δ) fl) {a u h : ℕ}
    (hΔ : (a + 1) * ∑ t ∈ recoveryNodes a, taperMult u h t ≤ Δ) (pt : ℤ → ℕ)
    (hpt : ∀ t ∈ recoveryNodes a, 0 < taperMult u h t →
      p + 6 * h * 2 ^ (a - padicValInt 2 t) + taperMult u h t * (a + 1) ≤ pt t)
    {n : ℕ} (ζ : Fin n → B) (hζ : Pairwise fun k l => IsUnit (ζ k - ζ l))
    (ζl : List (List ℕ)) (hlen : ζl.length = n)
    (hζl : ∀ i : Fin n, val (p + Δ) fl (ζl.getD i []) = π (ζ i)) (v : ℤ → Fin n → B)
    (W : List (List (List ℕ)))
    (hW : ∀ k < 2 ^ (a + 1), k ≠ 2 ^ a → 0 < mult a u h k → ∀ i : Fin n, ∃ c,
      val (p + Δ) fl ((W.getD k []).getD i []) = π (v (node a k) i) + 2 ^ pt (node a k) * c)
    (x : B) {b : K} (hb : b ∈ B) (hx : recoverFromValues B a u h ζ v = (x : K) + 2 ^ p * b) :
    val p fl (recover p Δ fl a u h ζl W) = reduce (Nat.le_add_right p Δ) fl (π x) := by
  rw [val_recover hirr B hB π hΔ pt hpt ζ hζ ζl hlen hζl v W hW
    (R := x + 2 ^ p * ⟨b, hb⟩) (by rw [hx]; push_cast; rfl)]
  have h2p : (2 : Ring p fl) ^ p = 0 := by exact_mod_cast natCast_two_pow (p := p) (fl := fl)
  simp [map_ofNat, h2p]

end Hermite

/-! ### Polynomial time -/

section PolyTime

open Turing.MultiTapeTM

variable {α : Type} {encIn : α ↪ List Bool}

private theorem length_encList_add_le (N : ℕ) (fl c d : List ℕ) :
    (encList encNat (add N fl c d)).length ≤ fl.length * (2 * N + 1) :=
  length_encList_le (length_add N fl c d) fun _ h => lt_of_mem_add h

attribute [local fun_prop] computableInPolyTime_zero

/-- **The capped `2`-adic valuation is polynomial-time**, in unary. -/
@[fun_prop]
theorem computableInPolyTime_twoVal {b d : α → ℕ} (hb : ComputableInPolyTime b encIn encUnary)
    (hd : ComputableInPolyTime d encIn encUnary) :
    ComputableInPolyTime (fun x => twoVal (b x) (d x)) encIn encUnary := by
  have := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_mod' (ComputableInPolyTime.unary_to_binary.comp
      (g := fun q : α × ℕ => d q.1) (by polytime)) (by polytime : ComputableInPolyTime
        (fun q : α × ℕ => 2 ^ (q.2 + 1)) (encProd encIn encUnary) encNat))
    (by polytime : ComputableInPolyTime (fun _ : α × ℕ => 0) (encProd encIn encUnary) encNat)
  polytime [twoVal]

/-- `2 ^ (a + 1)` in unary, from `2 ^ a` in unary. -/
private theorem twoPowSuccPolyTime {a : α → ℕ}
    (hL : ComputableInPolyTime (fun x => 2 ^ a x) encIn encUnary) :
    ComputableInPolyTime (fun x => 2 ^ (a x + 1)) encIn encUnary :=
  (show ComputableInPolyTime (fun x => 2 ^ a x + 2 ^ a x) encIn encUnary by polytime).of_enc_eq
    fun x => by rw [pow_succ, mul_two]

/-- Lift `2 ^ a x` into a fold-step context `(α × β) × γ`. -/
private theorem liftTwoPow {β γ : Type} {encB : β ↪ List Bool} {encC : γ ↪ List Bool}
    {a : α → ℕ} (hL : ComputableInPolyTime (fun x => 2 ^ a x) encIn encUnary) :
    ComputableInPolyTime (fun p : (α × β) × γ => 2 ^ a p.1.1)
      (encProd (encProd encIn encB) encC) encUnary :=
  hL.comp (by polytime)

/-- **The multiplicities are polynomial-time**, in unary, given `2 ^ a` in unary. -/
@[fun_prop]
theorem computableInPolyTime_mult {a u h k : α → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hL : ComputableInPolyTime (fun x => 2 ^ a x) encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) (hh : ComputableInPolyTime h encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => mult (a x) (u x) (h x) (k x)) encIn encUnary := by
  polytime [mult]

/-- **The other node indices are polynomial-time**, given `2 ^ a` in unary. -/
@[fun_prop]
theorem computableInPolyTime_others {a k : α → ℕ}
    (hL : ComputableInPolyTime (fun x => 2 ^ a x) encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => others (a x) (k x)) encIn (encList encUnary) := by
  have := twoPowSuccPolyTime hL
  have : ComputableInPolyTime (fun p : α × ℕ => 2 ^ a p.1) (encProd encIn encUnary) encUnary :=
    hL.comp (by polytime)
  polytime [others]

/-- **The total multiplicity of the other nodes is polynomial-time**, in unary. -/
@[fun_prop]
theorem computableInPolyTime_multSum {a u h k : α → ℕ}
    (ha : ComputableInPolyTime a encIn encUnary)
    (hL : ComputableInPolyTime (fun x => 2 ^ a x) encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) (hh : ComputableInPolyTime h encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => multSum (a x) (u x) (h x) (k x)) encIn encUnary := by
  have : ComputableInPolyTime (fun p : α × ℕ => 2 ^ a p.1) (encProd encIn encUnary) encUnary :=
    hL.comp (by polytime)
  polytime [multSum]

/-- **Integer differences as constants are polynomial-time**, with `x, y` in unary. -/
@[fun_prop]
theorem computableInPolyTime_diffConst {N x y : α → ℕ} {fl : α → List ℕ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hx : ComputableInPolyTime x encIn encUnary) (hy : ComputableInPolyTime y encIn encUnary) :
    ComputableInPolyTime (fun z => diffConst (N z) (fl z) (x z) (y z)) encIn (encList encNat) := by
  polytime [diffConst]

/-- **The slope constants are polynomial-time**, with `a, x, y` in unary. -/
@[fun_prop]
theorem computableInPolyTime_slopeConst {N a x y : α → ℕ} {fl : α → List ℕ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encUnary)
    (hx : ComputableInPolyTime x encIn encUnary) (hy : ComputableInPolyTime y encIn encUnary) :
    ComputableInPolyTime (fun z => slopeConst (N z) (fl z) (a z) (x z) (y z)) encIn
      (encList encNat) := by
  polytime [slopeConst]

/-- **Truncated geometric series are polynomial-time**, with `J` in unary. -/
@[fun_prop]
theorem computableInPolyTime_geom {N J : α → ℕ} {fl c : α → List ℕ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hJ : ComputableInPolyTime J encIn encUnary)
    (hc : ComputableInPolyTime c encIn (encList encNat)) :
    ComputableInPolyTime (fun x => geom (N x) (fl x) (J x) (c x)) encIn encPoly := by
  polytime [geom]

/-- A multiplication by a power of a geometric series is the input or a truncated product. -/
theorem mulGeomPow_eq_or (N : ℕ) (fl : List ℕ) (J : ℕ) (c : List ℕ) (m : ℕ)
    (R : List (List ℕ)) : mulGeomPow N fl J c m R = R ∨
      ∃ R', mulGeomPow N fl J c m R = tmul N fl J R' (geom N fl J c) := by
  cases m with
  | zero => exact Or.inl rfl
  | succ m => exact Or.inr ⟨_, mulGeomPow_succ N fl J c m R⟩

/-- The encoded length of a truncated product is bounded. -/
private theorem length_encPoly_tmul_le (N : ℕ) (fl : List ℕ) (J : ℕ) (P R : List (List ℕ)) :
    (encPoly (tmul N fl J P R)).length ≤
      J * (2 * (fl.length * (2 * (N + 1) + 1)) + 1) :=
  length_encPoly_le (length_tmul J P R).le fun _ hc => small_of_mem_tmul hc

/-- **Multiplication by a power of a geometric series is polynomial-time**, with `J, m` in
unary. -/
@[fun_prop]
theorem computableInPolyTime_mulGeomPow {N J m : α → ℕ} {fl c : α → List ℕ}
    {R : α → List (List ℕ)}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (hJ : ComputableInPolyTime J encIn encUnary)
    (hc : ComputableInPolyTime c encIn (encList encNat))
    (hm : ComputableInPolyTime m encIn encUnary)
    (hR : ComputableInPolyTime R encIn encPoly) :
    ComputableInPolyTime (fun x => mulGeomPow (N x) (fl x) (J x) (c x) (m x) (R x)) encIn
      encPoly :=
  ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary) hR
    ⟨by polytime, by polytime, inferInstance, inferInstance⟩
    ⟨polyBounded_polyLength hN hfl hJ.polyBounded, fun _ _ _ _ =>
      (length_encPoly_tmul_le ..).trans (Nat.le_add_left _ _)⟩

/-- **The truncated reciprocal of `E_t(t + α z)` is polynomial-time**, given `2 ^ a` in
unary. -/
@[fun_prop]
theorem computableInPolyTime_recip {N a u h k J : α → ℕ} {fl : α → List ℕ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encUnary)
    (hL : ComputableInPolyTime (fun x => 2 ^ a x) encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) (hh : ComputableInPolyTime h encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) (hJ : ComputableInPolyTime J encIn encUnary) :
    ComputableInPolyTime (fun x => recip (N x) (fl x) (a x) (u x) (h x) (k x) (J x)) encIn
      encPoly := by
  have := liftTwoPow (encB := encPoly) (encC := encUnary) hL
  exact ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary) (by polytime)
    ⟨by polytime, by polytime, inferInstance, inferInstance⟩
    ⟨polyBounded_polyLength hN hfl hJ.polyBounded, fun _ _ _ _ =>
      (mulGeomPow_eq_or ..).elim (fun h0 => by simp [h0]) fun ⟨_, h1⟩ =>
        h1 ▸ (length_encPoly_tmul_le ..).trans (Nat.le_add_left _ _)⟩

/-- **The products `∏_q (-q c_q) ^ (q_q)` are polynomial-time**, given `2 ^ a` in unary. -/
@[fun_prop]
theorem computableInPolyTime_basisNum {N a u h k : α → ℕ} {fl : α → List ℕ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encUnary)
    (hL : ComputableInPolyTime (fun x => 2 ^ a x) encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) (hh : ComputableInPolyTime h encIn encUnary)
    (hk : ComputableInPolyTime k encIn encUnary) :
    ComputableInPolyTime (fun x => basisNum (N x) (fl x) (a x) (u x) (h x) (k x)) encIn
      (encList encNat) := by
  have := liftTwoPow (encB := encList encNat) (encC := encUnary) hL
  exact ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary) (by polytime)
    ⟨by polytime, by polytime, inferInstance, inferInstance⟩
    ⟨polyBounded_reducedLength hN hfl, fun _ _ _ _ =>
      (length_encList_le (length_mul ..) fun _ h => lt_of_mem_mul h).trans (Nat.le_add_left _ _)⟩

/-- **The multipliers are polynomial-time**, given `2 ^ a` in unary. -/
@[fun_prop]
theorem computableInPolyTime_coeffMult {N a u h Δ k j : α → ℕ} {fl : α → List ℕ}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encUnary)
    (hL : ComputableInPolyTime (fun x => 2 ^ a x) encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) (hh : ComputableInPolyTime h encIn encUnary)
    (hΔ : ComputableInPolyTime Δ encIn encUnary) (hk : ComputableInPolyTime k encIn encUnary)
    (hj : ComputableInPolyTime j encIn encUnary) :
    ComputableInPolyTime (fun x => coeffMult (N x) (fl x) (a x) (u x) (h x) (Δ x) (k x) (j x))
      encIn (encList encNat) := by
  polytime [coeffMult]

/-- **The contribution of a node is polynomial-time**, given `2 ^ a` in unary. -/
@[fun_prop]
theorem computableInPolyTime_nodeTerm {N a u h Δ k : α → ℕ} {fl : α → List ℕ}
    {ζ w : α → List (List ℕ)}
    (hN : ComputableInPolyTime N encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encUnary)
    (hL : ComputableInPolyTime (fun x => 2 ^ a x) encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) (hh : ComputableInPolyTime h encIn encUnary)
    (hΔ : ComputableInPolyTime Δ encIn encUnary)
    (hζ : ComputableInPolyTime ζ encIn encElems)
    (hk : ComputableInPolyTime k encIn encUnary)
    (hw : ComputableInPolyTime w encIn encElems) :
    ComputableInPolyTime (fun x => nodeTerm (N x) (fl x) (a x) (u x) (h x) (Δ x) (ζ x) (k x) (w x))
      encIn (encList encNat) := by
  have := liftTwoPow (encB := encList encNat) (encC := encUnary) hL
  dsimp only [nodeTerm]
  exact ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary) (by polytime)
    ⟨by polytime, by polytime, inferInstance, inferInstance⟩
    ⟨polyBounded_reducedLength hN hfl, fun x S j _ =>
      (length_encList_add_le _ _ _ _).trans (Nat.le_add_left _ _)⟩

/-- **Native tapered recovery is polynomial-time**, with the precision `p`, the shift `Δ`, the
parameters `a, u, h` and `2 ^ a` in unary, and the points and values as coefficient lists. -/
@[fun_prop]
theorem computableInPolyTime_recover {p Δ a u h : α → ℕ} {fl : α → List ℕ}
    {ζ : α → List (List ℕ)} {W : α → List (List (List ℕ))}
    (hp : ComputableInPolyTime p encIn encUnary) (hΔ : ComputableInPolyTime Δ encIn encUnary)
    (hfl : ComputableInPolyTime fl encIn (encList encNat))
    (ha : ComputableInPolyTime a encIn encUnary)
    (hL : ComputableInPolyTime (fun x => 2 ^ a x) encIn encUnary)
    (hu : ComputableInPolyTime u encIn encUnary) (hh : ComputableInPolyTime h encIn encUnary)
    (hζ : ComputableInPolyTime ζ encIn encElems)
    (hW : ComputableInPolyTime W encIn (encList encElems)) :
    ComputableInPolyTime (fun x => recover (p x) (Δ x) (fl x) (a x) (u x) (h x) (ζ x) (W x))
      encIn (encList encNat) := by
  have := twoPowSuccPolyTime hL
  have := liftTwoPow (encB := encList encNat) (encC := encUnary) hL
  exact computableInPolyTime_shiftDown hΔ (ComputableInPolyTime.foldlWithInput_of_bounded_growth
    (encA := encUnary) (encL := encList encUnary) (by polytime)
    ⟨by polytime, by polytime, inferInstance, inferInstance⟩
    ⟨polyBounded_reducedLength (p := fun x => p x + Δ x) (by polytime) hfl, fun _ _ _ _ => by
      split_ifs
      · omega
      · exact (length_encList_add_le ..).trans (Nat.le_add_left _ _)⟩)

/-- **Storing a value is polynomial-time**, with the node index in unary. -/
@[fun_prop]
theorem computableInPolyTime_storeValue {W : α → List (List (List ℕ))} {k : α → ℕ}
    {y : α → List ℕ}
    (hW : ComputableInPolyTime W encIn (encList encElems))
    (hk : ComputableInPolyTime k encIn encUnary)
    (hy : ComputableInPolyTime y encIn (encList encNat)) :
    ComputableInPolyTime (fun x => storeValue (W x) (k x) (y x)) encIn (encList encElems) := by
  polytime [storeValue]

end PolyTime

end Cslib.Circuits.Frontier.NativeRecovery
