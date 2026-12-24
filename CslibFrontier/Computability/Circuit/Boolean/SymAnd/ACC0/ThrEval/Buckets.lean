/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.Spec
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RadixSort
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import Mathlib.Data.Nat.Digits.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Subtraction
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.Log2
import Mathlib.Data.List.GetD

/-!
# Split-half LTFs, radix keys, metadata scan, and grouped collection for `ThrEval`

Pure mathematical core and preprocessing stages for Williams's `SYM ∘ AND_K ∘ THR` evaluator:
split-half threshold sums (`evalHalfHi`, `evalHalfLo`), biased signed radix keys (`keyBits`), the
abstract disjoint bulk/boundary partition identity (`and_indicator_eq_bulk_add_boundary`),
metadata scanning (`scanMeta`, `inFastRegime`, `evalParamsOf`), flattened LTF metadata
(`ltfMetaFrom`), gate column offsets (`buildColMeta`), and `K`-capped grouping (`collectGrouped`).

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.evalHalfHi`, `.evalHalfLo`: split-half linear threshold
  sums for `a < 2 ^ n₁` and `b < 2 ^ n₂`.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.EvalParams`, `.evalParamsOf`, `.inFastRegime`: scalar
  parameters and rectangular matrix-multiplication regime test.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.ltfMetaFrom`, `.buildColMeta`, `.collectGrouped`:
  flattened LTF metadata, inner column metadata, and `K`-capped group collector.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.and_indicator_eq_bulk_add_boundary`: disjoint bulk plus
  boundary decomposition of an `AND_K` of threshold gates.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.inFastRegime_eq_true_iff`: exact characterization of
  `inFastRegime`.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.collectGrouped_spec`: exact specification of
  `collectGrouped`.
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd.ThrEval

open Finset Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! ### 2. Pure mathematical core: split-half LTFs, signed radix keys, and bucket partition -/

/-- Upper-half linear sum `∑_{i < n₁} (if a.testBit i then w_{n₂ + i} else 0)` for `a < 2 ^ n₁`. -/
@[expose] def evalHalfHi (n₂ : ℕ) (L : IntLTFCode) (a : ℕ) : ℤ :=
  (((L.weights.drop n₂).zip (Nat.bits a)).map fun p => if p.2 then p.1 else 0).sum

/-- Lower-half shifted threshold `t - ∑_{i < n₂} (if b.testBit i then w_i else 0)` for `b < 2 ^ n₂`.
-/
@[expose] def evalHalfLo (n₂ : ℕ) (L : IntLTFCode) (b : ℕ) : ℤ :=
  L.threshold - (((L.weights.take n₂).zip (Nat.bits b)).map fun p => if p.2 then p.1 else 0).sum

private theorem sum_zip_bits_eq_fin {ws : List ℤ} {m k : ℕ} (hk : k < 2 ^ m)
    (hws : ws.length ≤ m) :
    ((ws.zip (Nat.bits k)).map fun p => if p.2 then p.1 else 0).sum =
      ∑ i : Fin m, if k.testBit i.val then ws.getD i.val 0 else 0 := by
  have hbits_len : (Nat.bits k).length ≤ m := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr hk
  rw [← List.sum_range_getD_eq_sum_map (ws.zip (Nat.bits k)) (0, false), List.length_zip,
    Fin.sum_univ_eq_sum_range (fun i => if k.testBit i then ws.getD i 0 else 0) m]
  have hmin : min ws.length (Nat.bits k).length ≤ m := (Nat.min_le_left _ _).trans hws
  rw [← Finset.sum_subset (Finset.range_mono hmin)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have h1 : i < ws.length := lt_of_lt_of_le hi' (Nat.min_le_left _ _)
    have h2 : i < (Nat.bits k).length := lt_of_lt_of_le hi' (Nat.min_le_right _ _)
    have hget : (ws.zip (Nat.bits k)).getD i (0, false) = (ws[i], (Nat.bits k)[i]) := by
      rw [List.getD_eq_getElem _ _ (by simp [h1, h2]), List.getElem_zip]
    have hbit : (Nat.bits k)[i] = k.testBit i := by
      rw [← BinarySub.bits_getD, List.getD_eq_getElem _ _ h2]
    rw [hget, hbit, List.getD_eq_getElem _ _ h1]
  · intro i _ hnot
    have hge : min ws.length (Nat.bits k).length ≤ i := Nat.not_lt.mp (by simpa using hnot)
    rcases le_or_gt ws.length i with hge1 | hlt1
    · rw [List.getD_eq_default _ _ hge1]
      simp
    · have hbit : k.testBit i = false := by
        rw [← BinarySub.bits_getD, List.getD_eq_default _ _ (by omega)]
      simp [hbit]

theorem evalIntLTFCode_split_iff {n : ℕ} {L : IntLTFCode}
    (hlen : L.weights.length ≤ n) {a b : ℕ}
    (ha : a < 2 ^ ((n + 1) / 2)) (hb : b < 2 ^ (n / 2)) :
    let n₂ := n / 2
    let hk : a * 2 ^ n₂ + b < 2 ^ n := by
      have : 2 ^ ((n + 1) / 2) * 2 ^ n₂ = 2 ^ n := by rw [← pow_add]; congr 1; omega
      nlinarith [Nat.two_pow_pos n₂]
    evalIntLTFCode n L ((BitString.equivFin n).symm ⟨a * 2 ^ n₂ + b, hk⟩) = true ↔
      evalHalfLo n₂ L b ≤ evalHalfHi n₂ L a := by
  intro n₂ hk
  set n₁ := (n + 1) / 2
  have hn : n₂ + n₁ = n := by omega
  have hsum : (∑ i : Fin n, if (a * 2 ^ n₂ + b).testBit i.val then L.weights.getD i.val 0 else 0) =
      (∑ i : Fin n₂, if b.testBit i.val then (L.weights.take n₂).getD i.val 0 else 0) +
      (∑ i : Fin n₁, if a.testBit i.val then (L.weights.drop n₂).getD i.val 0 else 0) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => if (a * 2 ^ n₂ + b).testBit i then L.weights.getD i 0
        else 0) n,
      Fin.sum_univ_eq_sum_range (fun i => if b.testBit i then (L.weights.take n₂).getD i 0
        else 0) n₂,
      Fin.sum_univ_eq_sum_range (fun i => if a.testBit i then (L.weights.drop n₂).getD i 0
        else 0) n₁]
    conv_lhs => rw [← hn, Finset.sum_range_add]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [Nat.mul_comm a (2 ^ n₂), Nat.testBit_two_pow_mul_add a hb, ite_eq_left hi',
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi']
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.mul_comm a (2 ^ n₂), Nat.testBit_two_pow_mul_add a hb,
        ite_eq_right (by omega : ¬ n₂ + i < n₂), Nat.add_sub_cancel_left,
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
  have hlo : (((L.weights.take n₂).zip (Nat.bits b)).map fun p => if p.2 then p.1 else 0).sum =
      ∑ i : Fin n₂, if b.testBit i.val then (L.weights.take n₂).getD i.val 0 else 0 :=
    sum_zip_bits_eq_fin hb (by simp)
  have hhi : (((L.weights.drop n₂).zip (Nat.bits a)).map fun p => if p.2 then p.1 else 0).sum =
      ∑ i : Fin n₁, if a.testBit i.val then (L.weights.drop n₂).getD i.val 0 else 0 :=
    sum_zip_bits_eq_fin ha (by simp; omega)
  simp only [evalIntLTFCode, BitString.equivFin_symm_apply, decide_eq_true_eq, evalHalfLo,
    evalHalfHi, hsum, hlo, hhi]
  omega

theorem natAbs_evalHalf_lt {n n₂ W : ℕ} {L : IntLTFCode}
    (hlen : L.weights.length ≤ n)
    (ht : L.threshold.natAbs.size + 1 ≤ W)
    (hw : ∀ w ∈ L.weights, w.natAbs.size + 1 ≤ W) (a b : ℕ) :
    (evalHalfHi n₂ L a).natAbs < 2 ^ (W + (n + 1).size) ∧
    (evalHalfLo n₂ L b).natAbs < 2 ^ (W + (n + 1).size) := by
  have hzip_abs (ws : List ℤ) (bs : List Bool) (hsub : ∀ w ∈ ws, w ∈ L.weights) :
      ((ws.zip bs).map fun (p : ℤ × Bool) => if p.2 then p.1 else 0).sum.natAbs ≤
        ws.length * 2 ^ W := by
    induction ws generalizing bs with
    | nil => simp
    | cons w rest ih =>
      cases bs with
      | nil => simp
      | cons bit bt =>
        simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, List.length_cons]
        have hw_abs : w.natAbs ≤ 2 ^ W :=
          (Nat.lt_size_self w.natAbs).le.trans
            (Nat.pow_le_pow_right (by decide)
              ((Nat.le_succ _).trans (hw w (hsub w List.mem_cons_self))))
        have hrest := ih bt fun u hu => hsub u (List.mem_cons_of_mem _ hu)
        have htri := Int.natAbs_add_le (if bit then w else 0)
          ((rest.zip bt).map fun (p : ℤ × Bool) => if p.2 then p.1 else 0).sum
        cases bit
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_zero, zero_add] at htri ⊢
          nlinarith [Nat.one_le_two_pow (n := W)]
        · simp only [↓reduceIte] at htri ⊢
          nlinarith [Nat.one_le_two_pow (n := W)]
  have hpow : (n + 1) * 2 ^ W < 2 ^ (W + (n + 1).size) := by
    rw [pow_add, Nat.mul_comm (2 ^ W)]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self (n + 1)) (Nat.two_pow_pos W)
  have hhi := (hzip_abs (L.weights.drop n₂) (Nat.bits a) fun w h => List.mem_of_mem_drop h).trans
    (Nat.mul_le_mul_right _ (by simp; omega : (L.weights.drop n₂).length ≤ n))
  have hlo_sum :=
    (hzip_abs (L.weights.take n₂) (Nat.bits b) fun w h => List.mem_of_mem_take h).trans
    (Nat.mul_le_mul_right _ (by simp; omega : (L.weights.take n₂).length ≤ n))
  have ht_abs : L.threshold.natAbs ≤ 2 ^ W :=
    (Nat.lt_size_self L.threshold.natAbs).le.trans
      (Nat.pow_le_pow_right (by decide) ((Nat.le_succ _).trans ht))
  have hlo := (Int.natAbs_sub_le L.threshold _).trans (Nat.add_le_add ht_abs hlo_sum)
  exact ⟨lt_of_le_of_lt (by dsimp only [evalHalfHi]; nlinarith [Nat.one_le_two_pow (n := W)]) hpow,
    lt_of_le_of_lt (by dsimp only [evalHalfLo]; nlinarith :
      (evalHalfLo n₂ L b).natAbs ≤ (n + 1) * 2 ^ W) hpow⟩

/-- Order-preserving `(S + 1)`-bit LSB radix key for signed integers `z` with `-2 ^ S ≤ z < 2 ^ S`:
maps `z` to `(z + 2 ^ S).toNat` via flipped sign bit and one's-complement negation. -/
@[expose] def keyBits (S : ℕ) (z : ℤ) : List Bool :=
  if 0 ≤ z then lowBits S z.natAbs ++ [true]
  else (lowBits S (z.natAbs - 1)).map (!·) ++ [false]

theorem length_keyBits (S : ℕ) (z : ℤ) : (keyBits S z).length = S + 1 := by
  unfold keyBits; split_ifs <;> simp [length_lowBits]

private theorem evalBits_map_not_lowBits {S m : ℕ} (hm : m < 2 ^ S) :
    evalBits S ((lowBits S m).map (!·)) = 2 ^ S - 1 - m := by
  induction S generalizing m with
  | zero => simp [evalBits]
  | succ S ih =>
    by_cases hlt : m < 2 ^ S
    · rw [lowBits_add_two_pow_false hlt, List.map_append, List.map_singleton, Bool.not_false,
        evalBits_append 1 (by simp [length_lowBits]), ih hlt]
      simp only [evalBits, List.getD_cons_zero, ↓reduceIte, pow_zero, Nat.zero_add, Nat.mul_one]
      rw [pow_succ]; omega
    · have hge : 2 ^ S ≤ m := Nat.not_lt.mp hlt
      have hm' : m - 2 ^ S < 2 ^ S := by rw [pow_succ] at hm; omega
      have hsplit : m = (m - 2 ^ S) + 2 ^ S := (Nat.sub_add_cancel hge).symm
      conv_lhs => rw [hsplit, lowBits_add_two_pow_true hm']
      rw [List.map_append, List.map_singleton, Bool.not_true,
        evalBits_append 1 (by simp [length_lowBits]), ih hm']
      simp only [evalBits, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
        Nat.mul_zero]
      rw [pow_succ]; omega

private theorem evalBits_keyBits {S : ℕ} {z : ℤ} (hz : z.natAbs < 2 ^ S) :
    evalBits (S + 1) (keyBits S z) = (z + (2 ^ S : ℕ)).toNat := by
  unfold keyBits
  split_ifs with hnn
  · rw [evalBits_append 1 (length_lowBits S z.natAbs), evalBits_lowBits S z.natAbs hz]
    simp only [evalBits, List.getD_cons_zero, ↓reduceIte, pow_zero, Nat.zero_add, Nat.mul_one]
    omega
  · have hpos : 1 ≤ z.natAbs := by omega
    rw [evalBits_append 1 (by simp [length_lowBits]), evalBits_map_not_lowBits (by omega)]
    simp only [evalBits, List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
      Nat.mul_zero]
    omega

theorem evalBits_keyBits_lt_iff {S : ℕ} {z₁ z₂ : ℤ}
    (h1 : z₁.natAbs < 2 ^ S) (h2 : z₂.natAbs < 2 ^ S) :
    evalBits (S + 1) (keyBits S z₁) < evalBits (S + 1) (keyBits S z₂) ↔ z₁ < z₂ := by
  rw [evalBits_keyBits h1, evalBits_keyBits h2]
  omega

theorem evalBits_keyBits_le_iff {S : ℕ} {z₁ z₂ : ℤ}
    (h1 : z₁.natAbs < 2 ^ S) (h2 : z₂.natAbs < 2 ^ S) :
    evalBits (S + 1) (keyBits S z₁) ≤ evalBits (S + 1) (keyBits S z₂) ↔ z₁ ≤ z₂ := by
  rw [evalBits_keyBits h1, evalBits_keyBits h2]
  omega

/-- Check pointwise `β_r ≤ digit_B(σ, r)` across `βs` by repeated division by `B`. -/
@[expose] def checkTupleGe (B : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | σ, β :: rest => decide (β ≤ σ % B) && checkTupleGe B (σ / B) rest

theorem checkTupleGe_ofDigits_iff {B : ℕ} (hB : 0 < B) :
    ∀ {ds βs : List ℕ} (hlen : ds.length = βs.length), (∀ d ∈ ds, d < B) →
      (checkTupleGe B (Nat.ofDigits B ds) βs = true ↔
        ∀ (r : ℕ) (hr : r < ds.length), βs[r]'(hlen ▸ hr) ≤ ds[r])
  | [], [], _, _ => by simp [checkTupleGe]
  | d :: ds, β :: βs, hlen, hd => by
    have hd0 : d < B := hd d List.mem_cons_self
    have hmod : (d + B * Nat.ofDigits B ds) % B = d := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
    have hdiv : (d + B * Nat.ofDigits B ds) / B = Nat.ofDigits B ds := by
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hd0, Nat.zero_add]
    have hlen' : ds.length = βs.length := by simpa using hlen
    have ih := checkTupleGe_ofDigits_iff hB hlen'
      fun x hx => hd x (List.mem_cons_of_mem _ hx)
    simp only [Nat.ofDigits_cons, checkTupleGe, hmod, hdiv, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨h0, hrest⟩ r hr
      cases r with
      | zero => exact h0
      | succ r => exact hrest r (Nat.lt_of_succ_lt_succ hr)
    · intro hall
      exact ⟨hall 0 (Nat.zero_lt_succ _), fun r hr => hall (r + 1) (Nat.succ_lt_succ hr)⟩

/-- **Exact disjoint partition identity for an AND of `k` threshold gates**: given predicates
`T` (gate satisfied), `A` (safe bulk bucket), and `C` (single boundary bucket) satisfying
`A r → T r`, `T r → A r ∨ C r`, and `¬ (A r ∧ C r)`, the indicator of `∀ r, T r` splits as the
indicator of `∀ r, A r` plus the sum over `r₀ : Fin k` of indicators of the unique first boundary
witness `(∀ r < r₀, A r) ∧ C r₀ ∧ (∀ r, T r)`. -/
theorem and_indicator_eq_bulk_add_boundary {k : ℕ} (T A C : Fin k → Prop)
    [DecidablePred T] [DecidablePred A] [DecidablePred C]
    (hAT : ∀ r, A r → T r) (hTAC : ∀ r, T r → A r ∨ C r) (hdisj : ∀ r, ¬ (A r ∧ C r)) :
    (decide (∀ r, T r)).toNat =
      (decide (∀ r, A r)).toNat +
        ∑ r₀ : Fin k, (decide ((∀ r < r₀, A r) ∧ C r₀ ∧ (∀ r, T r))).toNat := by
  by_cases hA : ∀ r, A r
  · have hT : ∀ r, T r := fun r => hAT r (hA r)
    have hzero : ∀ r₀ : Fin k,
        (decide ((∀ r < r₀, A r) ∧ C r₀ ∧ (∀ r, T r))).toNat = 0 := fun r₀ => by
      have hnot : ¬ ((∀ r < r₀, A r) ∧ C r₀ ∧ (∀ r, T r)) := fun h => hdisj r₀ ⟨hA r₀, h.2.1⟩
      rw [decide_eq_false hnot, Bool.toNat_false]
    rw [decide_eq_true hT, decide_eq_true hA, Finset.sum_eq_zero (fun r₀ _ => hzero r₀), add_zero]
  · by_cases hT : ∀ r, T r
    · have hex : ∃ r : Fin k, ¬ A r := by simpa [not_forall] using hA
      let S : Finset (Fin k) := Finset.univ.filter fun r => ¬ A r
      have hSne : S.Nonempty := by
        obtain ⟨r, hr⟩ := hex; exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
      let r₀ : Fin k := S.min' hSne
      have hr₀_notA : ¬ A r₀ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      have hr₀_lt : ∀ r < r₀, A r := fun r hr => by
        by_contra hnot
        have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hnot⟩
        exact absurd (S.min'_le r hmem) (not_le_of_gt hr)
      have hr₀_C : C r₀ := (hTAC r₀ (hT r₀)).resolve_left hr₀_notA
      have huniq : ∀ r₁ : Fin k, r₁ ≠ r₀ →
          (decide ((∀ r < r₁, A r) ∧ C r₁ ∧ (∀ r, T r))).toNat = 0 := fun r₁ hne => by
        have hnot : ¬ ((∀ r < r₁, A r) ∧ C r₁ ∧ (∀ r, T r)) := by
          rintro ⟨hprev, hCr₁, _⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hdisj r₁ ⟨hr₀_lt r₁ hlt, hCr₁⟩
          · exact hr₀_notA (hprev r₀ hgt)
        rw [decide_eq_false hnot, Bool.toNat_false]
      rw [Finset.sum_eq_single r₀ (fun r₁ _ hne => huniq r₁ hne)
        (fun h => absurd (Finset.mem_univ _) h)]
      have hall : (∀ r < r₀, A r) ∧ C r₀ ∧ (∀ r, T r) := ⟨hr₀_lt, hr₀_C, hT⟩
      rw [decide_eq_true hT, decide_eq_false hA, decide_eq_true hall]
      rfl
    · have hzero : ∀ r₀ : Fin k,
          (decide ((∀ r < r₀, A r) ∧ C r₀ ∧ (∀ r, T r))).toNat = 0 := fun r₀ => by
        have hnot : ¬ ((∀ r < r₀, A r) ∧ C r₀ ∧ (∀ r, T r)) := fun h => hT h.2.2
        rw [decide_eq_false hnot, Bool.toNat_false]
      rw [decide_eq_false hT, decide_eq_false hA, Finset.sum_eq_zero (fun r₀ _ => hzero r₀),
        add_zero]

/-! ### 3. Pure executable stages and exact correctness (`fastEval`, `bruteEval`) -/

/-! #### Reusable list, indexing, and radix-bucket lemmas -/

private theorem evalBits_lowBits_append {b₁ b₂ x y : ℕ} (hx : x < 2 ^ b₁) (hy : y < 2 ^ b₂) :
    evalBits (b₁ + b₂) (lowBits b₁ x ++ lowBits b₂ y) = y * 2 ^ b₁ + x := by
  rw [evalBits_append b₂ (length_lowBits b₁ x), evalBits_lowBits b₁ x hx,
    evalBits_lowBits b₂ y hy, Nat.add_comm, Nat.mul_comm]

theorem evalBits_keyBits_append {S bT t : ℕ} (ht : t < 2 ^ bT) (u : ℤ) :
    evalBits (S + 1 + bT) (keyBits S u ++ lowBits bT t) =
      t * 2 ^ (S + 1) + evalBits (S + 1) (keyBits S u) := by
  rw [evalBits_append bT (length_keyBits S u), evalBits_lowBits bT t ht,
    Nat.add_comm, Nat.mul_comm]

/-! #### Scalar metadata scan (`scanMeta`), regime test (`inFastRegime`), and `EvalParams` -/

/-- Scalar metadata scanned from `x.gates` in one streaming pass. -/
structure ScanMeta where
  /-- Number of Boolean inputs copied from the instance. -/
  n : ℕ
  /-- Number of AND gates in the instance. -/
  M : ℕ
  /-- Maximum fan-in across all AND gates. -/
  K : ℕ
  /-- Maximum sign-magnitude bit-width across all LTF thresholds and weights. -/
  W : ℕ
  /-- Total number of constituent LTFs across all AND gates. -/
  lTot : ℕ
  /-- Whether every constituent LTF has at most `n` weights. -/
  valid : Bool
  deriving DecidableEq

/-- Binary/unary structure encoding of `ScanMeta`. -/
enc_structure encScanMeta : ScanMeta where
  n : encNat, M : encNat, K : encUnary, W : encUnary, lTot : encNat, valid : encBool

/-- Single-gate accumulator step for `scanMeta`. -/
@[expose] def scanMetaStep (st : ScanMeta) (g : List IntLTFCode) : ScanMeta :=
  ⟨st.n, st.M + 1, max st.K g.length, max st.W (listMax ltfBits g), st.lTot + g.length,
    st.valid && g.all fun L => decide (L.weights.length ≤ st.n)⟩

/-- Single-pass streaming scan extracting `ScanMeta` from `x`. -/
@[expose] def scanMeta (x : SymAndThrInstance) : ScanMeta :=
  x.gates.foldl scanMetaStep ⟨x.n, 0, 0, 0, 0, true⟩

theorem foldl_scanMetaStep (gs : List (List IntLTFCode)) (st : ScanMeta) :
    let r := gs.foldl scanMetaStep st
    r.n = st.n ∧ r.M = st.M + gs.length ∧
    r.K = max st.K (listMax List.length gs) ∧
    r.W = max st.W (listMax (fun g => listMax ltfBits g) gs) ∧
    r.lTot = st.lTot + (gs.map List.length).sum ∧
    (r.valid = true ↔ st.valid = true ∧ ∀ g ∈ gs, ∀ L ∈ g, L.weights.length ≤ st.n) := by
  induction gs generalizing st with
  | nil => simp [listMax]
  | cons g rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨hn, hM, hK, hW, hL, hv⟩ := ih (scanMetaStep st g)
    have hK_eq : listMax List.length (g :: rest) = max g.length (listMax List.length rest) := rfl
    have hW_eq : listMax (fun g => listMax ltfBits g) (g :: rest) =
        max (listMax ltfBits g) (listMax (fun g => listMax ltfBits g) rest) := rfl
    refine ⟨hn, by simp only [scanMetaStep, List.length_cons] at hM ⊢; omega,
      by rw [hK, hK_eq, scanMetaStep, Nat.max_assoc],
      by rw [hW, hW_eq, scanMetaStep, Nat.max_assoc],
      by simp only [scanMetaStep, List.map_cons, List.sum_cons] at hL ⊢; omega, ?_⟩
    rw [hv]
    simp only [scanMetaStep, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro ⟨⟨hsv, hg⟩, hrest⟩
      exact ⟨hsv, fun g' hg' => hg'.elim (fun h => h ▸ hg) (hrest g')⟩
    · rintro ⟨hsv, hall⟩
      exact ⟨⟨hsv, hall g (Or.inl rfl)⟩, fun g' hg' => hall g' (Or.inr hg')⟩

theorem scanMeta_spec (x : SymAndThrInstance) :
    (scanMeta x).n = x.n ∧ (scanMeta x).M = x.gates.length ∧
    (scanMeta x).K = x.maxFanIn ∧ (scanMeta x).W = x.maxWeightBits ∧
    (scanMeta x).lTot = (x.gates.map List.length).sum ∧
    ((scanMeta x).valid = true ↔ ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := foldl_scanMetaStep x.gates ⟨x.n, 0, 0, 0, 0, true⟩
  simp only [Nat.zero_add, Nat.zero_max, true_and] at h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Boolean regime check from scanned metadata `m`. -/
@[expose] def inFastRegimeOfMeta (m : ScanMeta) : Bool :=
  m.valid &&
    decide (((4 * m.M * (max 1 (m.M * m.K)) ^ m.K) ^ 9 - 1).size ≤ (m.n + 1) / 2)

/-- Whether `x` lies in Williams's rectangular matrix-multiplication regime with valid weight
lengths. -/
@[expose] def inFastRegime (x : SymAndThrInstance) : Bool :=
  inFastRegimeOfMeta (scanMeta x)

theorem inFastRegime_eq_true_iff (x : SymAndThrInstance) :
    inFastRegime x = true ↔
      (4 * x.gates.length * (max 1 (x.gates.length * x.maxFanIn)) ^ x.maxFanIn) ^ 9 ≤
        2 ^ ((x.n + 1) / 2) ∧
      (∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) := by
  obtain ⟨hn, hM, hK, _, _, hv⟩ := scanMeta_spec x
  simp only [inFastRegime, inFastRegimeOfMeta, Bool.and_eq_true, decide_eq_true_eq, hn, hM, hK,
    Nat.size_sub_one_le_iff, hv, and_comm]

/-- Inner matrix dimension `∑_{g ∈ gs} B ^ g.length`. -/
@[expose] def innerDim (B : ℕ) (gates : List (List IntLTFCode)) : ℕ :=
  (gates.map fun g => B ^ g.length).sum

/-- Precomputed scalar parameters for `fastEval`. -/
structure EvalParams where
  /-- Number of Boolean inputs. -/
  n : ℕ
  /-- Upper half bit-count `(n + 1) / 2`. -/
  n₁ : ℕ
  /-- Lower half bit-count `n / 2`. -/
  n₂ : ℕ
  /-- Upper half table size `2 ^ n₁`. -/
  N₁ : ℕ
  /-- Lower half table size `2 ^ n₂`. -/
  N₂ : ℕ
  /-- Number of AND gates. -/
  M : ℕ
  /-- Maximum AND-gate fan-in. -/
  K : ℕ
  /-- Maximum sign-magnitude weight/threshold bit-width. -/
  W : ℕ
  /-- Bucket count `max 1 (M * K)`. -/
  B : ℕ
  /-- Total number of constituent LTFs across all AND gates. -/
  lTot : ℕ
  /-- Inner rectangular matrix dimension `∑_{j < M} B ^ k_j`. -/
  dIn : ℕ
  /-- Maximum bucket size `⌈N₁ / B⌉`. -/
  bucketSz : ℕ
  deriving DecidableEq

/-- Mixed unary/binary structure encoding of `EvalParams`. -/
enc_structure encEvalParams : EvalParams where
  n : encUnary, n₁ : encUnary, n₂ : encUnary, N₁ : encNat, N₂ : encNat, M : encNat,
  K : encUnary, W : encUnary, B : encNat, lTot : encNat, dIn : encNat, bucketSz : encNat

/-- Precomputed `EvalParams` bundle for instance `x`. -/
@[expose] def evalParamsOf (x : SymAndThrInstance) : EvalParams :=
  let m := scanMeta x
  let n₁ := (x.n + 1) / 2
  let n₂ := x.n / 2
  let N₁ := 2 ^ n₁
  let N₂ := 2 ^ n₂
  let B := max 1 (m.M * m.K)
  ⟨x.n, n₁, n₂, N₁, N₂, m.M, m.K, m.W, B, m.lTot, innerDim B x.gates, (N₁ + B - 1) / B⟩

theorem evalParams_M (x : SymAndThrInstance) :
    (evalParamsOf x).M = x.gates.length := (scanMeta_spec x).2.1
theorem evalParams_K (x : SymAndThrInstance) :
    (evalParamsOf x).K = x.maxFanIn := (scanMeta_spec x).2.2.1
theorem evalParams_W (x : SymAndThrInstance) :
    (evalParamsOf x).W = x.maxWeightBits := (scanMeta_spec x).2.2.2.1
theorem evalParams_lTot (x : SymAndThrInstance) :
    (evalParamsOf x).lTot = (x.gates.map List.length).sum := (scanMeta_spec x).2.2.2.2.1
theorem evalParams_N1_pos (x : SymAndThrInstance) : 0 < (evalParamsOf x).N₁ :=
  Nat.two_pow_pos _
theorem evalParams_N2_pos (x : SymAndThrInstance) : 0 < (evalParamsOf x).N₂ :=
  Nat.two_pow_pos _
theorem evalParams_B_pos (x : SymAndThrInstance) : 0 < (evalParamsOf x).B :=
  lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
theorem evalParams_bucketSz_pos (x : SymAndThrInstance) :
    0 < (evalParamsOf x).bucketSz := by
  have hN := evalParams_N1_pos x; have hB := evalParams_B_pos x
  dsimp only [evalParamsOf] at hN hB ⊢
  exact Nat.div_pos (by omega) hB
theorem evalParams_N2_le_N1 (x : SymAndThrInstance) :
    (evalParamsOf x).N₂ ≤ (evalParamsOf x).N₁ :=
  Nat.pow_le_pow_right (by decide) (by omega)
theorem evalParams_N1_mul_N2 (x : SymAndThrInstance) :
    (evalParamsOf x).N₁ * (evalParamsOf x).N₂ = 2 ^ x.n := by
  dsimp only [evalParamsOf]; rw [← pow_add]; congr 1; omega
theorem evalParams_N1_le_B_mul_bucketSz (x : SymAndThrInstance) :
    (evalParamsOf x).N₁ ≤ (evalParamsOf x).B * (evalParamsOf x).bucketSz := by
  dsimp only [evalParamsOf]
  set B := max 1 ((scanMeta x).M * (scanMeta x).K)
  have hB : 0 < B := lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  have hdm := Nat.div_add_mod (2 ^ ((x.n + 1) / 2) + B - 1) B
  have hmod := Nat.mod_lt (2 ^ ((x.n + 1) / 2) + B - 1) hB
  omega

/-! #### Flattened LTF metadata (`ltfMetaFrom`) and gate column offsets (`buildColMeta`) -/

/-- Flattened constituent LTF entry carrying its gate index `j`, within-gate index `r`, and code. -/
structure LtfEntry where
  /-- Enclosing AND-gate index. -/
  j : ℕ
  /-- Position of this LTF within gate `j`. -/
  r : ℕ
  /-- Serialized integer linear threshold gate code. -/
  ltf : IntLTFCode
  deriving DecidableEq

/-- Binary/unary structure encoding of `LtfEntry`. -/
enc_structure encLtfEntry : LtfEntry where
  j : encNat, r : encUnary, ltf : encIntLTFCode

/-- Fallback `LtfEntry` used for out-of-range lookups. -/
@[expose] def defaultLtfEntry : LtfEntry := ⟨0, 0, ⟨[], 0⟩⟩

/-- Flatten `gs` starting at gate index `j` into a list of `LtfEntry` records. -/
@[expose] def ltfMetaFrom : ℕ → List (List IntLTFCode) → List LtfEntry
  | _, [] => []
  | j, g :: rest => (g.zipIdx.map fun p => ⟨j, p.2, p.1⟩) ++ ltfMetaFrom (j + 1) rest

/-- Starting global LTF index of gate `j` inside `ltfMetaFrom 0 gs`. -/
@[expose] def gateLtfOff (gates : List (List IntLTFCode)) (j : ℕ) : ℕ :=
  ((gates.take j).map List.length).sum

theorem length_ltfMetaFrom (j₀ : ℕ) (gates : List (List IntLTFCode)) :
    (ltfMetaFrom j₀ gates).length = (gates.map List.length).sum := by
  induction gates generalizing j₀ with
  | nil => rfl
  | cons g rest ih => simp [ltfMetaFrom, ih]

theorem ltfMetaFrom_fwd (gates : List (List IntLTFCode)) (j₀ : ℕ) :
    ∀ j (hj : j < gates.length) r (hr : r < gates[j].length),
      ∃ ht : gateLtfOff gates j + r < (ltfMetaFrom j₀ gates).length,
        (ltfMetaFrom j₀ gates)[gateLtfOff gates j + r]'ht = ⟨j₀ + j, r, gates[j][r]⟩ := by
  induction gates generalizing j₀ with
  | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | cons g rest ih =>
    intro j hj r hr
    cases j with
    | zero =>
      have hr' : r < g.length := hr
      have ht : gateLtfOff (g :: rest) 0 + r < (ltfMetaFrom j₀ (g :: rest)).length := by
        rw [length_ltfMetaFrom]; simp only [gateLtfOff, List.take_zero, List.map_nil, List.sum_nil,
          Nat.zero_add, List.map_cons, List.sum_cons]; omega
      refine ⟨ht, ?_⟩
      simp only [gateLtfOff, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, ltfMetaFrom]
      rw [List.getElem_append_left (by simp [hr']), List.getElem_map, List.getElem_zipIdx]
      simp
    | succ j =>
      obtain ⟨ht', hget⟩ := ih (j₀ + 1) j (Nat.lt_of_succ_lt_succ hj) r hr
      have hpre : (g.zipIdx.map fun p => (⟨j₀, p.2, p.1⟩ : LtfEntry)).length = g.length := by simp
      have hoff : gateLtfOff (g :: rest) (j + 1) = g.length + gateLtfOff rest j := by
        simp [gateLtfOff]
      have ht : gateLtfOff (g :: rest) (j + 1) + r < (ltfMetaFrom j₀ (g :: rest)).length := by
        rw [length_ltfMetaFrom, hoff]; rw [length_ltfMetaFrom] at ht'
        simp only [List.map_cons, List.sum_cons]; omega
      refine ⟨ht, ?_⟩
      simp only [ltfMetaFrom, hoff]
      rw [List.getElem_append_right (by rw [hpre]; omega)]
      have hidx : g.length + gateLtfOff rest j + r -
          (g.zipIdx.map fun p => (⟨j₀, p.2, p.1⟩ : LtfEntry)).length = gateLtfOff rest j + r := by
        rw [hpre]; omega
      simp only [hidx, hget, List.getElem_cons_succ]
      congr 1; omega

theorem ltfMetaFrom_rev (gates : List (List IntLTFCode)) (j₀ : ℕ) :
    ∀ t (ht : t < (ltfMetaFrom j₀ gates).length),
      let e := (ltfMetaFrom j₀ gates)[t]'ht
      j₀ ≤ e.j ∧
      ∃ (hj : e.j - j₀ < gates.length) (hr : e.r < gates[e.j - j₀].length),
        e.ltf = gates[e.j - j₀][e.r] ∧ t = gateLtfOff gates (e.j - j₀) + e.r := by
  induction gates generalizing j₀ with
  | nil =>
    intro t ht
    simp [ltfMetaFrom] at ht
  | cons g rest ih =>
    intro t ht
    by_cases htg : t < g.length
    · have he : (ltfMetaFrom j₀ (g :: rest))[t]'ht = ⟨j₀, t, g[t]⟩ := by
        simp only [ltfMetaFrom]
        rw [List.getElem_append_left (by simp [htg]), List.getElem_map, List.getElem_zipIdx]
        simp
      have hj0 : ((ltfMetaFrom j₀ (g :: rest))[t]'ht).j - j₀ = 0 := by
        rw [he]
        simp
      have hr0 : ((ltfMetaFrom j₀ (g :: rest))[t]'ht).r = t := by rw [he]
      have hltf0 : ((ltfMetaFrom j₀ (g :: rest))[t]'ht).ltf = g[t] := by rw [he]
      refine ⟨by rw [he], by rw [hj0]; simp, ?_, ?_, ?_⟩
      · simp only [hj0, hr0, List.getElem_cons_zero]
        exact htg
      · simp only [hj0, hr0, hltf0, List.getElem_cons_zero]
      · simp only [hj0, hr0, gateLtfOff, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add]
    · have ht' : t - g.length < (ltfMetaFrom (j₀ + 1) rest).length := by
        rw [length_ltfMetaFrom] at ht ⊢
        simp only [List.map_cons, List.sum_cons] at ht
        omega
      have he : (ltfMetaFrom j₀ (g :: rest))[t]'ht =
          (ltfMetaFrom (j₀ + 1) rest)[t - g.length]'ht' := by
        simp only [ltfMetaFrom]
        rw [List.getElem_append_right (by simp; omega)]
        simp
      obtain ⟨hjge, hj, hr, hltf, ht_eq⟩ := ih (j₀ + 1) (t - g.length) ht'
      set e := (ltfMetaFrom (j₀ + 1) rest)[t - g.length]'ht'
      have hsub : ((ltfMetaFrom j₀ (g :: rest))[t]'ht).j - j₀ = (e.j - (j₀ + 1)) + 1 := by
        rw [he]
        omega
      have hreq : ((ltfMetaFrom j₀ (g :: rest))[t]'ht).r = e.r := by rw [he]
      have hltfeq : ((ltfMetaFrom j₀ (g :: rest))[t]'ht).ltf = e.ltf := by rw [he]
      refine ⟨by rw [he]; omega, by rw [hsub, List.length_cons]; omega, ?_, ?_, ?_⟩
      · simp only [hsub, hreq, List.getElem_cons_succ]
        exact hr
      · simp only [hsub, hreq, hltfeq, List.getElem_cons_succ]
        exact hltf
      · simp only [hsub, hreq, gateLtfOff, List.take_succ_cons, List.map_cons, List.sum_cons]
        dsimp only [gateLtfOff] at ht_eq; omega

/-- Starting inner column offset of gate `j` inside `0, …, innerDim B gs - 1`. -/
@[expose] def colOff (B : ℕ) (gates : List (List IntLTFCode)) (j : ℕ) : ℕ :=
  ((gates.take j).map fun g => B ^ g.length).sum

theorem colOff_length (B : ℕ) (gates : List (List IntLTFCode)) :
    colOff B gates gates.length = innerDim B gates := by
  simp [colOff, innerDim]

theorem colOff_succ (B : ℕ) (gates : List (List IntLTFCode)) {j : ℕ}
    (hj : j < gates.length) :
    colOff B gates (j + 1) = colOff B gates j + B ^ gates[j].length := by
  simp only [colOff, List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
    Nat.add_zero]

private theorem colOff_strictMono {B : ℕ} (hB : 0 < B) (gates : List (List IntLTFCode))
    {j₁ j₂ : ℕ} (h12 : j₁ < j₂) (h2 : j₂ ≤ gates.length) :
    colOff B gates j₁ < colOff B gates j₂ := by
  induction j₂ with
  | zero => exact absurd h12 (Nat.not_lt_zero _)
  | succ j₂ ih =>
    rw [colOff_succ B gates (by omega)]
    have hpow : 0 < B ^ gates[j₂].length := Nat.pow_pos hB
    by_cases h : j₁ = j₂
    · subst h; omega
    · exact lt_trans (ih (by omega) (by omega)) (by omega)

theorem colOff_mono (B : ℕ) (gates : List (List IntLTFCode))
    {j₁ j₂ : ℕ} (h12 : j₁ ≤ j₂) : colOff B gates j₁ ≤ colOff B gates j₂ := by
  induction j₂ with
  | zero => simp [Nat.le_zero.mp h12]
  | succ j₂ ih =>
    rcases Nat.eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · refine (ih (Nat.lt_succ_iff.mp hlt)).trans ?_
      simp only [colOff, List.take_add_one, List.map_append, List.sum_append]
      exact Nat.le_add_right _ _

theorem colOff_add_lt_innerDim {B : ℕ} (hB : 0 < B) (gates : List (List IntLTFCode))
    {j σ : ℕ} (hj : j < gates.length) (hσ : σ < B ^ gates[j].length) :
    colOff B gates j + σ < innerDim B gates := by
  rw [← colOff_length B gates]
  have h1 : colOff B gates (j + 1) ≤ colOff B gates gates.length := by
    by_cases heq : j + 1 = gates.length
    · rw [heq]
    · exact (colOff_strictMono hB gates (by omega) le_rfl).le
  rw [colOff_succ B gates hj] at h1; omega

theorem range_innerDim_eq_flatMap (B : ℕ) (gates : List (List IntLTFCode)) :
    List.range (innerDim B gates) =
      (List.range gates.length).flatMap fun j =>
        (List.range (B ^ (gates.getD j []).length)).map (colOff B gates j + ·) := by
  induction gates with
  | nil => simp [innerDim]
  | cons g rest ih =>
    rw [innerDim, List.map_cons, List.sum_cons, List.range_add]
    change List.range (B ^ g.length) ++ (List.range (innerDim B rest)).map (B ^ g.length + ·) = _
    rw [ih]
    simp only [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.getD_cons_zero,
      colOff, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, List.map_id',
      List.flatMap_map, List.map_flatMap]
    congr 1
    refine List.flatMap_congr fun j _ => ?_
    rw [List.map_map]
    refine List.map_congr_left fun σ _ => ?_
    simp only [Function.comp_apply, List.take_succ_cons, List.map_cons,
      List.sum_cons, Nat.add_assoc]

/-- List of `(j, colOff B gs j)` pairs computed in a single streaming pass. -/
@[expose] def gateOffsetsFrom (B : ℕ) : ℕ → ℕ → List (List IntLTFCode) → List (ℕ × ℕ)
  | _, _, [] => []
  | j, off, g :: rest => (j, off) :: gateOffsetsFrom B (j + 1) (off + B ^ g.length) rest

theorem gateOffsetsFrom_spec (B : ℕ) (gates : List (List IntLTFCode)) (j₀ off₀ : ℕ) :
    gateOffsetsFrom B j₀ off₀ gates =
      (List.range gates.length).map fun j => (j₀ + j, off₀ + colOff B gates j) := by
  induction gates generalizing j₀ off₀ with
  | nil => rfl
  | cons g rest ih =>
    simp only [gateOffsetsFrom, List.length_cons, List.range_succ_eq_map, List.map_cons,
      List.map_map, colOff, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, ih]
    congr 1
    refine List.map_congr_left fun j _ => ?_
    simp only [Function.comp_apply, List.take_succ_cons, List.map_cons, List.sum_cons,
      Nat.add_assoc, Nat.add_comm 1 j]

/-- Single-pass scan propagating the most recent gate `(j, off)` to each column `d`. -/
@[expose] def colMetaScan : (ℕ × ℕ) → List (List Bool × ((ℕ × ℕ) ⊕ ℕ)) → List (ℕ × ℕ)
  | _, [] => []
  | _, (_, .inl c) :: rest => colMetaScan c rest
  | cur, (_, .inr d) :: rest => (cur.1, d - cur.2) :: colMetaScan cur rest

/-- Compute `(j, σ)` metadata for every column `d < p.dIn` via radix sort and scan. -/
@[expose] def buildColMeta (dIn : ℕ) (offs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let data : List (List Bool × ((ℕ × ℕ) ⊕ ℕ)) :=
    offs.map fun c => (false :: Nat.bits c.2, Sum.inl c)
  let queries : List (List Bool × ((ℕ × ℕ) ⊕ ℕ)) :=
    (List.range dIn).map fun d => (true :: Nat.bits d, Sum.inr d)
  colMetaScan (0, 0) (radixSortLSB (dIn.size + 1) (data ++ queries))

private theorem colMetaScan_inr_append (cur : ℕ × ℕ) (f : ℕ → ℕ) (xs : List ℕ)
    (rest : List (List Bool × ((ℕ × ℕ) ⊕ ℕ))) :
    colMetaScan cur ((xs.map fun a => (true :: Nat.bits (f a), (Sum.inr (f a) : (ℕ × ℕ) ⊕ ℕ))) ++
        rest) =
      xs.map (fun a => (cur.1, f a - cur.2)) ++ colMetaScan cur rest := by
  induction xs with
  | nil => rfl
  | cons a t ih => simp [colMetaScan, ih]

private theorem buildColMeta_bucket_eq {B : ℕ} (hB : 0 < B) (gates : List (List IntLTFCode))
    {k σ : ℕ} (hk : k < gates.length) (hσ : σ < B ^ (gates.getD k []).length) :
    let D := innerDim B gates
    let offs := gateOffsetsFrom B 0 0 gates
    let d := colOff B gates k + σ
    (offs.map fun c => (false :: Nat.bits c.2, (Sum.inl c : (ℕ × ℕ) ⊕ ℕ))).filter
      (fun p => evalBits D.size p.1.tail == d) ++
    ((List.range D).map fun i => (true :: Nat.bits i, (Sum.inr i : (ℕ × ℕ) ⊕ ℕ))).filter
      (fun p => evalBits D.size p.1.tail == d) =
    (if σ = 0 then [(false :: Nat.bits (colOff B gates k), Sum.inl (k, colOff B gates k))]
      else []) ++
      [(true :: Nat.bits d, Sum.inr d)] := by
  intro D offs d
  have hD_lt : D < 2 ^ D.size := Nat.lt_size_self D
  have hoffs_eq : offs = (List.range gates.length).map fun j => (j, colOff B gates j) := by
    simpa only [Nat.zero_add] using gateOffsetsFrom_spec B gates 0 0
  have hσ' : σ < B ^ gates[k].length := by rwa [List.getD_eq_getElem _ _ hk] at hσ
  have hd_lt : d < D := colOff_add_lt_innerDim hB gates hk hσ'
  have hco_lt {j : ℕ} (hj : j < gates.length) : colOff B gates j < D :=
    show colOff B gates j < innerDim B gates from
      colOff_length B gates ▸ colOff_strictMono hB gates hj le_rfl
  congr 1
  · rw [hoffs_eq, List.map_map, List.filter_map]
    have hfilt : (List.range gates.length).filter (fun j =>
        evalBits D.size (false :: Nat.bits (colOff B gates j)).tail == d) =
        (List.range gates.length).filter (fun j => colOff B gates j == d) :=
      List.filter_congr fun j hj => by
        simp [evalBits_bits D.size _ ((hco_lt (List.mem_range.mp hj)).trans hD_lt)]
    simp only [Function.comp_def, hfilt]
    split_ifs with hσ0
    · subst hσ0
      rw [list_range_filter_unique hk _ (by simp [d]) fun j hj hne => by
        rw [beq_eq_false_iff_ne]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (colOff_strictMono hB gates hlt hk.le).ne
        · exact (colOff_strictMono hB gates hgt hj.le).ne']
      rfl
    · refine List.map_eq_nil_iff.mpr (List.filter_eq_nil_iff.mpr fun j hj => ?_)
      simp only [beq_iff_eq]
      rcases lt_trichotomy j k with hlt | rfl | hgt
      · have := colOff_strictMono hB gates hlt hk.le
        dsimp only [d]; omega
      · dsimp only [d]; omega
      · have h1 := colOff_succ B gates hk
        have h2 := colOff_mono B gates (show k + 1 ≤ j by omega)
        dsimp only [d]; omega
  · rw [List.filter_map]
    change ((List.range D).filter fun i => evalBits D.size (true :: Nat.bits i).tail == d).map _ = _
    rw [list_range_filter_unique hd_lt _
      (by simp [evalBits_bits D.size d (hd_lt.trans hD_lt)])
      (fun i hi hne => by simp [evalBits_bits D.size i (hi.trans hD_lt), hne])]
    rfl

theorem buildColMeta_spec {B : ℕ} (hB : 0 < B) (gates : List (List IntLTFCode)) :
    buildColMeta (innerDim B gates) (gateOffsetsFrom B 0 0 gates) =
      (List.range gates.length).flatMap fun j =>
        (List.range (B ^ (gates.getD j []).length)).map (j, ·) := by
  let D := innerDim B gates
  have hoffs_eq : gateOffsetsFrom B 0 0 gates =
      (List.range gates.length).map fun j => (j, colOff B gates j) := by
    simpa only [Nat.zero_add] using gateOffsetsFrom_spec B gates 0 0
  dsimp only [buildColMeta]
  rw [radixSortLSB_interleaved_even_odd (D.size + 1) _ _
    (fun p => evalBits D.size p.1.tail) (fun p => evalBits D.size p.1.tail)]
  · rw [Nat.add_sub_cancel, flatMap_range_drop_tail (Nat.lt_size_self D).le _ fun d hd _ => by
      rw [List.filter_eq_nil_iff.mpr fun p hp => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
          rw [hoffs_eq, List.mem_map] at hc
          obtain ⟨j, hj, rfl⟩ := hc
          have hlt :=
            colOff_length B gates ▸ colOff_strictMono hB gates (List.mem_range.mp hj) le_rfl
          simp [evalBits_bits D.size _ (hlt.trans (Nat.lt_size_self D)),
            Nat.ne_of_lt (hlt.trans_le hd)],
        List.filter_eq_nil_iff.mpr fun p hp => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
          have hilt := List.mem_range.mp hi
          simp [evalBits_bits D.size i (hilt.trans (Nat.lt_size_self D)),
            Nat.ne_of_lt (hilt.trans_le hd)],
        List.append_nil]]
    conv_lhs =>
      arg 2
      arg 2
      rw [range_innerDim_eq_flatMap B gates]
    rw [List.flatMap_assoc, List.flatMap_congr (show ∀ j ∈ List.range gates.length,
        ((List.range (B ^ (gates.getD j []).length)).map (colOff B gates j + ·)).flatMap (fun d =>
          ((gateOffsetsFrom B 0 0 gates).map fun c =>
              (false :: Nat.bits c.2, (Sum.inl c : (ℕ × ℕ) ⊕ ℕ))).filter
            (fun p => evalBits D.size p.1.tail == d) ++
          ((List.range D).map fun i => (true :: Nat.bits i, (Sum.inr i : (ℕ × ℕ) ⊕ ℕ))).filter
            (fun p => evalBits D.size p.1.tail == d)) =
        (false :: Nat.bits (colOff B gates j), Sum.inl (j, colOff B gates j)) ::
          ((List.range (B ^ (gates.getD j []).length)).map fun σ =>
            (true :: Nat.bits (colOff B gates j + σ), Sum.inr (colOff B gates j + σ))) from
      fun j hj => by
        rw [List.flatMap_map, List.flatMap_congr fun σ hσ =>
          buildColMeta_bucket_eq hB gates (List.mem_range.mp hj) (List.mem_range.mp hσ)]
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pow_pos hB).ne'
        rw [hm, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.map_cons,
          List.map_map]
        simp [Function.comp_def, List.map_eq_flatMap])]
    suffices ∀ (l : List ℕ) (cur : ℕ × ℕ),
        colMetaScan cur (l.flatMap fun j =>
          (false :: Nat.bits (colOff B gates j), Sum.inl (j, colOff B gates j)) ::
            ((List.range (B ^ (gates.getD j []).length)).map fun σ =>
              (true :: Nat.bits (colOff B gates j + σ), Sum.inr (colOff B gates j + σ)))) =
        l.flatMap fun j => (List.range (B ^ (gates.getD j []).length)).map (j, ·) from
      this (List.range gates.length) (0, 0)
    refine fun l => l.rec (fun _ => rfl) fun j t ih cur => by
      rw [List.flatMap_cons, List.cons_append, colMetaScan,
        colMetaScan_inr_append (j, colOff B gates j) (colOff B gates j + ·), List.flatMap_cons, ih]
      simp
  all_goals
    intro p hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    simp [evalBits_cons]

/-! #### Reusable `K`-capped grouped collector (`collectGrouped`) -/

/-- Single-pass scan assembling up to `K` values per group key into lists. -/
@[expose] def collectScan (K : ℕ) : List ℕ → List (List Bool × (ℕ ⊕ Unit)) → List (List ℕ)
  | _, [] => []
  | acc, (_, .inl v) :: rest =>
      collectScan K (if acc.length < K then v :: acc else acc) rest
  | acc, (_, .inr ()) :: rest => acc.reverse :: collectScan K [] rest

private theorem collectScan_group (K : ℕ) (acc : List ℕ) (vals : List (List Bool × ℕ))
    (kSent : List Bool) (rest : List (List Bool × (ℕ ⊕ Unit)))
    (hcap : acc.length + vals.length ≤ K) :
    collectScan K acc ((vals.map (fun p => (p.1, Sum.inl p.2)) ++ [(kSent, Sum.inr ())]) ++ rest) =
      (acc.reverse ++ vals.map Prod.snd) :: collectScan K [] rest := by
  induction vals generalizing acc with
  | nil => simp [collectScan]
  | cons p tl ih =>
    simp only [List.map_cons, List.cons_append, collectScan]
    have hlt : acc.length < K := by simp only [List.length_cons] at hcap; omega
    simp only [hlt, ↓reduceIte]
    rw [ih (p.2 :: acc) (by simp only [List.length_cons] at hcap ⊢; omega)]
    simp

private theorem collectGrouped_bucket_eq (N_grp K : ℕ) (items : List (ℕ × ℕ × ℕ))
    (len : ℕ → ℕ) (val : ℕ → ℕ → ℕ)
    (hlen : ∀ g < N_grp, len g ≤ K) (hmem : ∀ p ∈ items, p.1 < N_grp ∧ p.2.1 < len p.1)
    (hfilt : ∀ g < N_grp, ∀ r < K,
      items.filter (fun p => p.1 == g && p.2.1 == r) =
        if r < len g then [(g, r, val g r)] else [])
    {g r : ℕ} (hg : g < N_grp) (hr : r < 2 ^ (K + 1).size) :
    let bR := (K + 1).size
    let bG := N_grp.size
    let data := items.map fun p => (lowBits bR p.2.1 ++ lowBits bG p.1, (Sum.inl p.2.2 : ℕ ⊕ Unit))
    let sents := (List.range N_grp).map fun i =>
      (lowBits bR K ++ lowBits bG i, (Sum.inr () : ℕ ⊕ Unit))
    (data ++ sents).filter (fun p => evalBits (bR + bG) p.1 == g * 2 ^ bR + r) =
      (if r < len g then [(lowBits bR r ++ lowBits bG g, Sum.inl (val g r))] else []) ++
      (if r = K then [(lowBits bR K ++ lowBits bG g, Sum.inr ())] else []) := by
  intro bR bG data sents
  have hKlt : K < 2 ^ bR := Nat.lt_of_succ_lt (Nat.lt_size_self (K + 1))
  have hNlt : N_grp ≤ 2 ^ bG := (Nat.lt_size_self N_grp).le
  rw [List.filter_append]
  congr 1
  · rw [List.filter_map]
    have hpred : (items.filter fun p =>
        evalBits (bR + bG) (lowBits bR p.2.1 ++ lowBits bG p.1) == g * 2 ^ bR + r) =
        if r < K then items.filter fun p => p.1 == g && p.2.1 == r else [] := by
      split_ifs with hrK
      · refine List.filter_congr fun p hp => ?_
        obtain ⟨hp1, hp2⟩ := hmem p hp
        have hp2K : p.2.1 < 2 ^ bR := lt_trans (lt_of_lt_of_le hp2 (hlen p.1 hp1)) hKlt
        rw [evalBits_lowBits_append hp2K (hp1.trans_le hNlt), Bool.eq_iff_iff]
        simp only [beq_iff_eq, Bool.and_eq_true]
        exact ⟨Nat.mul_add_inj_right hp2K hr, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
      · refine List.filter_eq_nil_iff.mpr fun p hp => ?_
        obtain ⟨hp1, hp2⟩ := hmem p hp
        have hp2K : p.2.1 < 2 ^ bR := lt_trans (lt_of_lt_of_le hp2 (hlen p.1 hp1)) hKlt
        rw [evalBits_lowBits_append hp2K (hp1.trans_le hNlt)]
        simp only [beq_iff_eq]
        intro h
        have := (Nat.mul_add_inj_right hp2K hr h).2
        have := hlen p.1 hp1
        omega
    simp only [Function.comp_def, hpred]
    by_cases hrK : r < K
    · simp only [hrK, ↓reduceIte, hfilt g hg r hrK]
      split_ifs <;> rfl
    · simp [hrK, show ¬ r < len g by have := hlen g hg; omega]
  · rw [List.filter_map]
    simp only [Function.comp_def]
    split_ifs with hrK
    · subst hrK
      rw [list_range_filter_unique hg _
        (by rw [evalBits_lowBits_append hKlt (hg.trans_le hNlt)]; simp)
        (fun i hi hne => by
          rw [evalBits_lowBits_append hKlt (hi.trans_le hNlt), beq_eq_false_iff_ne]
          exact fun h => hne (Nat.mul_add_inj_right hKlt hKlt h).1)]
      rfl
    · rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro i hi
      rw [evalBits_lowBits_append hKlt ((List.mem_range.mp hi).trans_le hNlt)]
      simp only [beq_iff_eq]
      exact fun h => hrK (Nat.mul_add_inj_right hKlt hr h).2.symm

/-- Group `(groupIdx, posIdx, val)` entries into a length-`N_grp` table of lists. -/
@[expose] def collectGrouped (N_grp K : ℕ) (items : List (ℕ × ℕ × ℕ)) : List (List ℕ) :=
  let bR := (K + 1).size
  let bG := N_grp.size
  let data : List (List Bool × (ℕ ⊕ Unit)) :=
    items.map fun (g, r, v) => (lowBits bR r ++ lowBits bG g, Sum.inl v)
  let sents : List (List Bool × (ℕ ⊕ Unit)) :=
    (List.range N_grp).map fun g => (lowBits bR K ++ lowBits bG g, Sum.inr ())
  collectScan K [] (radixSortLSB (bR + bG) (data ++ sents))

private theorem collectGrouped_group_flatMap (N_grp K : ℕ) (len : ℕ → ℕ) (val : ℕ → ℕ → ℕ)
    {g : ℕ} (hlg : len g ≤ K) :
    let bR := (K + 1).size
    let bG := N_grp.size
    ((List.range (2 ^ bR)).flatMap fun r =>
      (if r < len g then [(lowBits bR r ++ lowBits bG g, (Sum.inl (val g r) : ℕ ⊕ Unit))]
        else []) ++
      (if r = K then [(lowBits bR K ++ lowBits bG g, Sum.inr ())] else [])) =
    (((List.range (len g)).map fun r => (lowBits bR r ++ lowBits bG g, val g r)).map
      fun p => (p.1, Sum.inl p.2)) ++ [(lowBits bR K ++ lowBits bG g, Sum.inr ())] := by
  intro bR bG
  have hKlt : K + 1 ≤ 2 ^ bR := (Nat.lt_size_self (K + 1)).le
  rw [flatMap_range_drop_tail hKlt _ (fun r hr _ => by
        simp [show ¬ r < len g by omega, show r ≠ K by omega]),
    List.range_succ, List.flatMap_append, List.flatMap_singleton,
    flatMap_range_drop_tail hlg _ fun r hr1 hr2 => by
      simp [show ¬ r < len g by omega, show r ≠ K by omega]]
  simp only [show ¬ K < len g by omega, ↓reduceIte, List.nil_append, List.map_map,
    Function.comp_def]
  congr 1
  rw [List.flatMap_congr (show ∀ r ∈ List.range (len g),
      ((if r < len g then [(lowBits bR r ++ lowBits bG g, (Sum.inl (val g r) : ℕ ⊕ Unit))]
        else []) ++
       (if r = K then [(lowBits bR K ++ lowBits bG g, Sum.inr ())] else [])) =
      [(lowBits bR r ++ lowBits bG g, (Sum.inl (val g r) : ℕ ⊕ Unit))] from fun r hr => by
    have hr' := List.mem_range.mp hr
    simp [hr', show r ≠ K by omega])]
  simp [List.map_eq_flatMap]

theorem collectGrouped_spec (N_grp K : ℕ) (items : List (ℕ × ℕ × ℕ))
    (len : ℕ → ℕ) (val : ℕ → ℕ → ℕ)
    (hlen : ∀ g < N_grp, len g ≤ K)
    (hmem : ∀ g r v, (g, r, v) ∈ items → g < N_grp ∧ r < len g)
    (hfilt : ∀ g < N_grp, ∀ r < K,
      items.filter (fun (g', r', _) => g' == g && r' == r) =
        if r < len g then [(g, r, val g r)] else []) :
    collectGrouped N_grp K items =
      (List.range N_grp).map fun g => (List.range (len g)).map (val g) := by
  have hmem' : ∀ p ∈ items, p.1 < N_grp ∧ p.2.1 < len p.1 := fun ⟨g, r, v⟩ hp => hmem g r v hp
  have hfilt' : ∀ g < N_grp, ∀ r < K, items.filter (fun p => p.1 == g && p.2.1 == r) =
      if r < len g then [(g, r, val g r)] else [] :=
    fun g hg r hr => (List.filter_congr fun ⟨_, _, _⟩ _ => rfl).trans (hfilt g hg r hr)
  set bR := (K + 1).size
  set bG := N_grp.size
  have hKlt : K < 2 ^ bR := Nat.lt_of_succ_lt (Nat.lt_size_self (K + 1))
  have hNlt : N_grp ≤ 2 ^ bG := (Nat.lt_size_self N_grp).le
  let data : List (List Bool × (ℕ ⊕ Unit)) :=
    items.map fun p => (lowBits bR p.2.1 ++ lowBits bG p.1, Sum.inl p.2.2)
  let sents : List (List Bool × (ℕ ⊕ Unit)) :=
    (List.range N_grp).map fun g => (lowBits bR K ++ lowBits bG g, Sum.inr ())
  have hdata : (items.map fun (g, r, v) => (lowBits bR r ++ lowBits bG g, (Sum.inl v : ℕ ⊕ Unit))) =
      data := List.map_congr_left fun ⟨_, _, _⟩ _ => rfl
  dsimp only [collectGrouped]
  rw [hdata]
  change collectScan K [] (radixSortLSB (bR + bG) (data ++ sents)) = _
  rw [radixSortLSB_range_split bR bG N_grp hNlt (data ++ sents) fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hq1, hq2⟩ := hmem' q hq
      have hq2' : q.2.1 < 2 ^ bR := lt_trans (lt_of_lt_of_le hq2 (hlen q.1 hq1)) hKlt
      rw [evalBits_lowBits_append hq2' (hq1.trans_le hNlt), Nat.mul_add_div_of_lt q.1 hq2']
      exact hq1
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
      have hg' := List.mem_range.mp hg
      rw [evalBits_lowBits_append hKlt (hg'.trans_le hNlt), Nat.mul_add_div_of_lt g hKlt]
      exact hg']
  rw [List.flatMap_congr fun g hg =>
    (List.flatMap_congr fun r hr =>
      collectGrouped_bucket_eq N_grp K items len val hlen hmem' hfilt' (List.mem_range.mp hg)
        (List.mem_range.mp hr)).trans
      (collectGrouped_group_flatMap N_grp K len val (hlen g (List.mem_range.mp hg)))]
  have hwalk : ∀ (l : List ℕ), (∀ g ∈ l, g < N_grp) →
      collectScan K [] (l.flatMap fun g =>
        (((List.range (len g)).map fun r => (lowBits bR r ++ lowBits bG g, val g r)).map
          fun p => (p.1, Sum.inl p.2)) ++ [(lowBits bR K ++ lowBits bG g, Sum.inr ())]) =
      l.map fun g => (List.range (len g)).map (val g) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons g rest ih =>
      rw [List.flatMap_cons, collectScan_group K [] _ _ _ (by
        simp [hlen g (hl g (List.mem_cons_self ..))]),
        ih fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')]
      simp [List.map_map, Function.comp_def]
  exact hwalk (List.range N_grp) fun g hg => List.mem_range.mp hg

end Cslib.Circuits.Boolean.SymAnd.ThrEval
