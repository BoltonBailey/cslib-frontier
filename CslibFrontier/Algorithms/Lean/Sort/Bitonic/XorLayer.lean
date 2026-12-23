/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate
-- AI-agent assisted formalization; NOT human peer review.

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Sort.Bitonic.Layered
public import CslibFrontier.Foundations.Data.BitString.FinFlip
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Tactic.Linarith

/-!
# Parallel XOR-mask Batcher bitonic sorting layers

This module presents Batcher's bitonic sorting network on `Fin (2 ^ d) → α` in its flat bitwise
XOR-mask form: at merge stage `stage < d` and step `step ≤ stage`, wire `r` is paired with
`r ^^^ (1 <<< (stage - step))` and ordered according to `bitonicDir d asc stage`. Bridging each
XOR-mask layer directly to `Cslib.BitonicSort.swapLayer` and `Cslib.BitonicSort.cmpRun_schedule`
yields exact pointwise agreement with `Cslib.BitonicSort.sort`, together with multiset
preservation and sortedness.

## Main definitions

* `Cslib.BitonicSort.numBitonicLayers`, `Cslib.BitonicSort.bitonicLayerParams`,
  `Cslib.BitonicSort.bitonicDir`: layer count `d * (d + 1) / 2`, `(stage, step)` parameter list,
  and comparator direction predicate.
* `Cslib.BitonicSort.xorBitonicLayer`, `Cslib.BitonicSort.applyBitonicLayers`,
  `Cslib.BitonicSort.xorBitonicSort`: single parallel XOR-mask comparator layer, sequential layer
  runner, and full `2 ^ d`-wire bitonic sort.

## Main results

* `Cslib.BitonicSort.xor_pow_two_lt`: flipping bit `b < d` preserves `< 2 ^ d`.
* `Cslib.BitonicSort.xorBitonicSort_eq_sort`: `xorBitonicSort` equals `Cslib.BitonicSort.sort`.
* `Cslib.BitonicSort.xorBitonicSort_perm`, `Cslib.BitonicSort.monotone_xorBitonicSort`: multiset
  preservation and ascending key monotonicity of `xorBitonicSort`.

## References

* [K. E. Batcher, *Sorting Networks and Their Applications*][Batcher1968]
-/

public section

namespace Cslib.BitonicSort

variable {α κ : Type*}

/-- Exact number of parallel XOR-mask comparator layers in Batcher's bitonic sort of `2 ^ d`. -/
@[expose] def numBitonicLayers (d : ℕ) : ℕ := d * (d + 1) / 2

/-- Ordered list of `(stage, step)` parameters for Batcher's bitonic sort on `2 ^ d` wires:
for `stage = 0 .. d - 1` and `step = 0 .. stage`, layer `(stage, step)` pairs each index `r` with
`r ^^^ (1 <<< (stage - step))`. -/
@[expose] def bitonicLayerParams : ℕ → List (ℕ × ℕ)
  | 0 => []
  | d + 1 => bitonicLayerParams d ++ (List.range (d + 1)).map fun step => (d, step)

/-- Length of `bitonicLayerParams d` equals `numBitonicLayers d`. -/
theorem length_bitonicLayerParams (d : ℕ) :
    (bitonicLayerParams d).length = numBitonicLayers d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [bitonicLayerParams, List.length_append, List.length_map, List.length_range, ih,
      numBitonicLayers]
    obtain ⟨m, hm⟩ := (Nat.even_mul_succ_self d).two_dvd
    have hm' : (d + 1) * (d + 2) = 2 * (m + d + 1) := by linarith
    rw [hm, hm']
    omega

/-- Every `(stage, step)` entry of `bitonicLayerParams d` satisfies `stage < d` and
`step ≤ stage`. -/
theorem mem_bitonicLayerParams_lt {d stage step : ℕ}
    (h : (stage, step) ∈ bitonicLayerParams d) : stage < d ∧ step ≤ stage := by
  induction d with
  | zero => simp [bitonicLayerParams] at h
  | succ d ih =>
    simp only [bitonicLayerParams, List.mem_append, List.mem_map, List.mem_range] at h
    rcases h with h | ⟨s, hs, heq⟩
    · have := ih h; omega
    · cases heq; omega

/-- Direction (`true` = ascending, `false` = descending) of comparator `(stage, r)` inside
Batcher's bitonic sort of depth `d` with top-level direction `asc`. -/
@[expose] def bitonicDir (d : ℕ) (asc : Bool) (stage r : ℕ) : Bool :=
  if stage + 1 = d then asc else !(r.testBit (stage + 1))

private theorem xor_one_shiftLeft_of_testBit_true {b m : ℕ} (hm : m.testBit b = true) :
    m ^^^ (1 <<< b) = m - 2 ^ b := by
  apply Nat.eq_of_testBit_eq
  intro c
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_sub_two_pow hm]
  by_cases hcb : c = b
  · subst hcb; simp [hm]
  · have hbc : b ≠ c := Ne.symm hcb
    simp [hcb, hbc]

/-- Flipping bit `b` with `1 <<< b` agrees with `Cslib.BitonicSort.partner b`. -/
theorem xor_one_shiftLeft_eq_partner (b r : ℕ) : r ^^^ (1 <<< b) = partner b r := by
  unfold partner
  by_cases hb : r.testBit b
  · rw [ite_eq_left hb]
    exact xor_one_shiftLeft_of_testBit_true hb
  · have hb' : r.testBit b = false := Bool.eq_false_iff.mpr hb
    rw [ite_eq_right hb]
    have hadd : (r + 2 ^ b).testBit b = true := by
      rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, hb']
      rfl
    have hsub := xor_one_shiftLeft_of_testBit_true hadd
    rw [Nat.add_sub_cancel] at hsub
    calc r ^^^ (1 <<< b)
        = ((r + 2 ^ b) ^^^ (1 <<< b)) ^^^ (1 <<< b) := congrArg (· ^^^ _) hsub.symm
      _ = (r + 2 ^ b) ^^^ ((1 <<< b) ^^^ (1 <<< b)) := Nat.xor_assoc _ _ _
      _ = r + 2 ^ b := by rw [Nat.xor_self, Nat.xor_zero]

/-- Flipping bit `b < d` preserves `< 2 ^ d`. -/
theorem xor_pow_two_lt {d b r : ℕ} (hr : r < 2 ^ d) (hb : b < d) :
    r ^^^ (1 <<< b) < 2 ^ d :=
  xor_one_shiftLeft_eq_partner b r ▸ partner_lt hb hr

/-- One parallel XOR-mask comparator layer on `Fin (2 ^ d)` pairing `r` with `r ^^^ (1 <<< b)`.
Matches `Cslib.BitonicSort.compareLayer` verbatim, including descending tie reversal. -/
@[expose] def xorBitonicLayer [LinearOrder κ] (key : α → κ)
    (d : ℕ) (dir : ℕ → Bool) (b : ℕ) (hb : b < d) (input : Fin (2 ^ d) → α) :
    Fin (2 ^ d) → α :=
  fun r =>
    let p : Fin (2 ^ d) := BitString.finFlip r ⟨b, hb⟩
    let isHi := r.val.testBit b
    let lo := if isHi then p else r
    let hi := if isHi then r else p
    let outOfOrder := decide (key (input hi) < key (input lo))
    let exchange := if dir lo.val then outOfOrder else !outOfOrder
    if isHi then (if exchange then input lo else input hi)
    else (if exchange then input hi else input lo)

/-- Apply a list of `(stage, step)` XOR-mask bitonic layers sequentially. -/
@[expose] def applyBitonicLayers [LinearOrder κ] (key : α → κ)
    (d : ℕ) (asc : Bool) : List (ℕ × ℕ) → (Fin (2 ^ d) → α) → Fin (2 ^ d) → α
  | [], x => x
  | (stage, step) :: rest, x =>
      let x' :=
        if h : stage - step < d then
          xorBitonicLayer key d (bitonicDir d asc stage) (stage - step) h x
        else x
      applyBitonicLayers key d asc rest x'

@[simp] theorem applyBitonicLayers_nil [LinearOrder κ] (key : α → κ)
    (d : ℕ) (asc : Bool) (x : Fin (2 ^ d) → α) :
    applyBitonicLayers key d asc [] x = x := rfl

/-- Full Batcher bitonic sort on `Fin (2 ^ d)` expressed as `d * (d + 1) / 2` parallel
XOR-mask comparator layers. -/
@[expose] def xorBitonicSort [LinearOrder κ] (key : α → κ)
    (d : ℕ) (asc : Bool) (input : Fin (2 ^ d) → α) : Fin (2 ^ d) → α :=
  applyBitonicLayers key d asc (bitonicLayerParams d) input

/-- Sequential composition of `applyBitonicLayers` over list concatenation. -/
theorem applyBitonicLayers_append [LinearOrder κ] (key : α → κ)
    (d : ℕ) (asc : Bool) (l₁ l₂ : List (ℕ × ℕ)) (x : Fin (2 ^ d) → α) :
    applyBitonicLayers key d asc (l₁ ++ l₂) x =
      applyBitonicLayers key d asc l₂ (applyBitonicLayers key d asc l₁ x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨stage, step⟩
    simp only [List.cons_append, applyBitonicLayers]
    exact ih _

/-- Stepping from prefix `take ℓ` to `take (ℓ + 1)` applies the `ℓ`-th `xorBitonicLayer`. -/
theorem applyBitonicLayers_take_succ [LinearOrder κ] (key : α → κ)
    (d : ℕ) (asc : Bool) (raw : Fin (2 ^ d) → α) (ℓ : Fin (numBitonicLayers d)) :
    let p := (bitonicLayerParams d)[ℓ.val]'(by rw [length_bitonicLayerParams]; exact ℓ.isLt)
    ∀ hb : p.1 - p.2 < d,
      applyBitonicLayers key d asc ((bitonicLayerParams d).take (ℓ.val + 1)) raw =
        xorBitonicLayer key d (bitonicDir d asc p.1) (p.1 - p.2) hb
          (applyBitonicLayers key d asc ((bitonicLayerParams d).take ℓ.val) raw) := by
  intro p hb
  have hlt : ℓ.val < (bitonicLayerParams d).length := by
    rw [length_bitonicLayerParams]; exact ℓ.isLt
  rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
    applyBitonicLayers_append]
  dsimp only [p] at hb ⊢
  simp only [applyBitonicLayers, hb, ↓reduceDIte]

private theorem xorBitonicLayer_eq_swapLayer [LinearOrder κ] (key : α → κ)
    {d stage b : ℕ} (hb : b < d) (hstage : stage < d) (asc : Bool)
    (x : Fin (2 ^ d) → α) (A : ℕ → α) (hA : ∀ r : Fin (2 ^ d), A r.val = x r)
    (r : Fin (2 ^ d)) :
    swapLayer b (cmpFlag key (dirFn d asc) (stage + 1) b A) A r.val =
      xorBitonicLayer key d (bitonicDir d asc stage) b hb x r := by
  let p : Fin (2 ^ d) := BitString.finFlip r ⟨b, hb⟩
  have hp_val : p.val = partner b r.val := by
    simpa only [p, BitString.val_finFlip, Nat.shiftLeft_eq, one_mul] using
      xor_one_shiftLeft_eq_partner b r.val
  have hlo_val : (if r.val.testBit b then p else r).val = low b r.val := by
    unfold low
    by_cases htb : r.val.testBit b
    · simp only [htb, ↓reduceIte, hp_val, partner]
    · simp only [htb, Bool.false_eq_true, ↓reduceIte]
  have hhi_val : (if r.val.testBit b then r else p).val = low b r.val + 2 ^ b := by
    unfold low
    by_cases htb : r.val.testBit b
    · simp only [htb, ↓reduceIte]
      exact (Nat.sub_add_cancel (Nat.ge_two_pow_of_testBit htb)).symm
    · simp only [htb, Bool.false_eq_true, ↓reduceIte, hp_val, partner]
  have hdir : dirFn d asc (stage + 1) (low b r.val) = bitonicDir d asc stage (low b r.val) := by
    simp only [dirFn, bitonicDir]
    by_cases hsd : stage + 1 = d
    · rw [ite_eq_left (by omega), ite_eq_left hsd]
    · rw [ite_eq_right (by omega), ite_eq_right hsd]
  have hflag : cmpFlag key (dirFn d asc) (stage + 1) b A (low b r.val) =
      (let lo := if r.val.testBit b then p else r
       let hi := if r.val.testBit b then r else p
       let outOfOrder := decide (key (x hi) < key (x lo))
       if bitonicDir d asc stage lo.val then outOfOrder else !outOfOrder) := by
    dsimp only
    rw [cmpFlag, hdir, ← hhi_val, ← hlo_val, hA _, hA _]
  unfold swapLayer swapSource xorBitonicLayer
  rw [hflag]
  dsimp only
  set ex := (if bitonicDir d asc stage (if r.val.testBit b = true then p else r).val = true then
      decide (key (x (if r.val.testBit b = true then r else p)) <
        key (x (if r.val.testBit b = true then p else r)))
    else !decide (key (x (if r.val.testBit b = true then r else p)) <
        key (x (if r.val.testBit b = true then p else r))))
  cases htb : r.val.testBit b <;> cases ex <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ← hp_val, hA p, hA r] <;> rfl

private theorem map_bitonicLayerParams_eq_schedule (d : ℕ) :
    (bitonicLayerParams d).map (fun p => (p.1 + 1, p.1 - p.2)) = schedule d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [bitonicLayerParams, List.map_append, ih, schedule_succ, mergeLayers]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_reverse]
    · intro i h₁ h₂
      simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_range]
      exact Prod.ext rfl (by omega)

/-- **Exact Batcher equivalence:** the flat XOR-mask layer network `xorBitonicSort` computes the
exact same output tuple as `Cslib.BitonicSort.sort`. -/
theorem xorBitonicSort_eq_sort [LinearOrder κ] (key : α → κ)
    (d : ℕ) (asc : Bool) (input : Fin (2 ^ d) → α) :
    xorBitonicSort key d asc input =
      fun r => sort key d asc
        (fun i => input (i.cast (arity_eq_two_pow d)))
        (r.cast (arity_eq_two_pow d).symm) := by
  let A : ℕ → α := fun w =>
    if hw : w < 2 ^ d then input ⟨w, hw⟩ else input ⟨0, Nat.two_pow_pos d⟩
  have hrun : ∀ (ps : List (ℕ × ℕ)) (x : Fin (2 ^ d) → α) (B : ℕ → α),
      (∀ p ∈ ps, p.1 < d) → (∀ r : Fin (2 ^ d), B r.val = x r) →
      ∀ r : Fin (2 ^ d),
        cmpRun key (dirFn d asc) (ps.map fun p => (p.1 + 1, p.1 - p.2)) B r.val =
          applyBitonicLayers key d asc ps x r := by
    intro ps
    induction ps with
    | nil => intro x B _ hB r; exact hB r
    | cons p rest ih =>
      intro x B hps hB r
      rcases p with ⟨stage, step⟩
      have hst : stage < d := hps (stage, step) List.mem_cons_self
      have hb : stage - step < d := by omega
      simp only [List.map_cons, cmpRun, applyBitonicLayers, hb, ↓reduceDIte]
      exact ih _ _ (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        (xorBitonicLayer_eq_swapLayer key hb hst asc x B hB) r
  have hA_in : ∀ r : Fin (2 ^ d), A r.val = input r := fun r => dite_eq_left r.isLt
  have hA_comp : (A ∘ (Fin.val : Fin (arity d) → ℕ)) =
      fun i => input (i.cast (arity_eq_two_pow d)) := by
    funext i
    have hi : i.val < 2 ^ d := arity_eq_two_pow d ▸ i.isLt
    exact dite_eq_left hi
  funext r
  have h1 := (hrun (bitonicLayerParams d) input A
    (fun p hp => (mem_bitonicLayerParams_lt hp).1) hA_in r).symm
  rw [xorBitonicSort, h1, map_bitonicLayerParams_eq_schedule]
  have h2 := congrFun (cmpRun_schedule key d asc A) (r.cast (arity_eq_two_pow d).symm)
  simpa only [Function.comp_apply, Fin.val_cast, hA_comp] using h2

/-- `xorBitonicSort` preserves the multiset of complete records. -/
theorem xorBitonicSort_perm [LinearOrder κ] (key : α → κ)
    (d : ℕ) (asc : Bool) (input : Fin (2 ^ d) → α) :
    (List.ofFn (xorBitonicSort key d asc input)).Perm (List.ofFn input) := by
  rw [xorBitonicSort_eq_sort]
  have hp := sort_perm key d asc (fun i => input (i.cast (arity_eq_two_pow d)))
  have hcast : ∀ (m n : ℕ) (h : m = n) (f : Fin n → α),
      List.ofFn (fun i : Fin m => f (i.cast h)) = List.ofFn f := by
    rintro m _ rfl f; rfl
  rw [hcast _ _ (arity_eq_two_pow d).symm]
  rw [hcast _ _ (arity_eq_two_pow d)] at hp
  exact hp

/-- Ascending `xorBitonicSort` yields nondecreasing projected keys. -/
theorem monotone_xorBitonicSort [LinearOrder κ] (key : α → κ)
    (d : ℕ) (input : Fin (2 ^ d) → α) :
    Monotone (key ∘ xorBitonicSort key d true input) := by
  intro i j hij
  rw [xorBitonicSort_eq_sort]
  exact monotone_sort key d _
    (show i.cast (arity_eq_two_pow d).symm ≤ j.cast (arity_eq_two_pow d).symm from hij)

end Cslib.BitonicSort
