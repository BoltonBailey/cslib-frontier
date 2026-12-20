/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.BorodinCookSorting.MultiOutput
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sorting specification, binary word encoding, and Borodin–Cook decision-tree counting

Defines the canonical sorting target (`sortedList`), flat `b`-bit little-endian binary encodings
(`encodeWordVec`, `encodeSortedList`), the block-offset hard input family (`blockOffsetInput`),
and proves the phase-slicing `k`-output decision-tree counting lemma (`card_blockOffset_solved_le`)
adapted from [BorodinCook1982].

## Main definitions

* `Cslib.BranchingPrograms.sortedList`: canonical sorted list `(List.ofFn x).mergeSort (· ≤ ·)`.
* `Cslib.BranchingPrograms.encodeWordVec`, `Cslib.BranchingPrograms.encodeSortedList`: flat
  `n * b`-bit little-endian binary encodings of `x` and `sortedList x`.
* `Cslib.BranchingPrograms.blockOffsetInput`: block-offset input `i ↦ (π i) * 4 + c (π i) ∈ Fin R`
  for `4 * n ≤ R`.

## Main results

* `Cslib.BranchingPrograms.length_encodeWordVec`, `Cslib.BranchingPrograms.getElem_encodeWordVec`:
  length and flat bit lookup of `encodeWordVec`.
* `Cslib.BranchingPrograms.sortedList_blockOffsetInput`: exact sorted output of `blockOffsetInput`.
* `Cslib.BranchingPrograms.card_blockOffset_solved_le`: any `(n / 8)`-step phase starting from a
  fixed state reconstructs all offsets in a target subset `J` on at most a `(1 / 2) ^ #J` fraction
  of all `n! * 4 ^ n` block-offset inputs.

## References

* [A. Borodin, S. A. Cook, *A Time-Space Tradeoff for Sorting on a General Sequential Model of
  Computation*, *SIAM J. Comput.* 11(2):287–297][BorodinCook1982]
-/

public section

namespace Cslib.BranchingPrograms

open Finset Function
open scoped BigOperators

/-! ### Sorting specification and binary word encoding -/

/-- The canonical sorted list of the `n` values of `x : Fin n → Fin R`. -/
@[expose]
def sortedList {n R : ℕ} (x : Fin n → Fin R) : List (Fin R) :=
  (List.ofFn x).mergeSort (· ≤ ·)

/-- Encode `n` values in `Fin R` as a flat `n * b`-bit word (`b` little-endian bits per value). -/
@[expose]
def encodeWordVec {n R : ℕ} (b : ℕ) (x : Fin n → Fin R) : List Bool :=
  (List.ofFn x).flatMap fun a => List.ofFn fun r : Fin b => a.val.testBit r.val

/-- Encode the sorted output of `x : Fin n → Fin R` as a flat `n * b`-bit word. -/
@[expose]
def encodeSortedList {n R : ℕ} (b : ℕ) (x : Fin n → Fin R) : List Bool :=
  (sortedList x).flatMap fun a => List.ofFn fun r : Fin b => a.val.testBit r.val

/-- The length of `encodeWordVec b x` is `n * b`. -/
theorem length_encodeWordVec {n R : ℕ} (b : ℕ) (x : Fin n → Fin R) :
    (encodeWordVec b x).length = n * b := by
  simp only [encodeWordVec, List.length_flatMap, List.length_ofFn, List.map_const',
    List.sum_replicate, smul_eq_mul]

/-- Bit lookup of `encodeWordVec b x` at flat index `idx < n * b`. -/
theorem getElem_encodeWordVec {n R : ℕ} {b : ℕ} (hb : 1 ≤ b) (x : Fin n → Fin R)
    (idx : ℕ) (hidx : idx < n * b) :
    (encodeWordVec b x)[idx]'(by rw [length_encodeWordVec]; exact hidx) =
      (x ⟨idx / b, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)⟩).val.testBit (idx % b) := by
  induction n generalizing idx with
  | zero =>
    simp only [zero_mul] at hidx
    exact absurd hidx (Nat.not_lt_zero _)
  | succ n ih =>
    have henc : encodeWordVec b x =
        (List.ofFn fun r : Fin b => (x 0).val.testBit r.val) ++
          encodeWordVec b (fun i => x i.succ) := by
      simp only [encodeWordVec, List.ofFn_succ, List.flatMap_cons]
    simp only [henc]
    by_cases hlt : idx < b
    · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hlt), List.getElem_ofFn]
      simp only [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      rfl
    · have hge : b ≤ idx := Nat.le_of_not_lt hlt
      rw [List.getElem_append_right (by rw [List.length_ofFn]; exact hge)]
      have hq : idx / b = (idx - b) / b + 1 := by
        have := Nat.div_eq_sub_div (by omega) hge
        omega
      simp only [List.length_ofFn,
        ih (fun i => x i.succ) (idx - b) (by rw [Nat.succ_mul] at hidx; omega),
        hq, Nat.mod_eq_sub_mod hge]
      rfl

/-! ### Block-offset hard input family -/

/-- Block-offset sorting input `x(π, c) i = (π i) * 4 + c (π i) ∈ Fin R` for `4 * n ≤ R`. -/
@[expose]
def blockOffsetInput {n R : ℕ} (hnR : 4 * n ≤ R)
    (e : Equiv.Perm (Fin n) × (Fin n → Fin 4)) (i : Fin n) : Fin R :=
  ⟨(e.1 i).val * 4 + (e.2 (e.1 i)).val, by
    have h1 := (e.1 i).isLt
    have h2 := (e.2 (e.1 i)).isLt
    omega⟩

/-- The exact sorted output of `blockOffsetInput hnR (π, c)` is `j ↦ j * 4 + c j`. -/
theorem sortedList_blockOffsetInput {n R : ℕ} (hnR : 4 * n ≤ R)
    (e : Equiv.Perm (Fin n) × (Fin n → Fin 4)) :
    sortedList (blockOffsetInput hnR e) =
      List.ofFn fun j : Fin n =>
        (⟨j.val * 4 + (e.2 j).val, by
          have h1 := j.isLt; have h2 := (e.2 j).isLt; omega⟩ : Fin R) := by
  let g : Fin n → Fin R := fun j =>
    ⟨j.val * 4 + (e.2 j).val, by have := j.isLt; have := (e.2 j).isLt; omega⟩
  have hfin : ((List.finRange n).map e.1).Perm (List.finRange n) :=
    (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).map e.1.injective)
      (List.nodup_finRange n)).2 fun j => by
        simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
        exact ⟨e.1.symm j, e.1.apply_symm_apply j⟩
  have hperm : (sortedList (blockOffsetInput hnR e)).Perm (List.ofFn g) := by
    refine (List.mergeSort_perm _ _).trans ?_
    rw [List.ofFn_eq_map, List.ofFn_eq_map]
    have hcomp : blockOffsetInput hnR e = g ∘ e.1 := rfl
    rw [hcomp, ← List.map_map]
    exact hfin.map g
  have hsorted : (List.ofFn g).Pairwise (· ≤ ·) :=
    List.pairwise_iff_getElem.2 fun i j hi hj hij => by
      simp only [g, List.getElem_ofFn, Fin.le_iff_val_le_val]
      have := (e.2 ⟨i, by rwa [List.length_ofFn] at hi⟩).isLt
      have := (e.2 ⟨j, by rwa [List.length_ofFn] at hj⟩).isLt
      omega
  have hms : (sortedList (blockOffsetInput hnR e)).Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := fun a b : Fin R => decide (a ≤ b))
      (fun _ _ _ h1 h2 => decide_eq_true ((of_decide_eq_true h1).trans (of_decide_eq_true h2)))
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a b)
      _).imp fun h => of_decide_eq_true h
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hms hsorted

/-! ### Borodin–Cook `k`-output decision-tree counting lemma -/

/-- Extension space `(U ≃ V) × (V → Fin 4)` assigning unqueried positions `U` to blocks `V` with
4-way offsets. -/
private abbrev ExtSpace {n : ℕ} (U V : Finset (Fin n)) := (U ≃ V) × (V → Fin 4)

/-- Uniform fraction of extensions in `ExtSpace U V` satisfying `p`. -/
private noncomputable def extProb {n : ℕ} (U V : Finset (Fin n))
    (p : ExtSpace U V → Prop) [DecidablePred p] : ℝ :=
  (#{e : ExtSpace U V | p e} : ℝ) / (Fintype.card (ExtSpace U V) : ℝ)

/-- Extension of a fixed assignment `base` outside `U` by a bijection `π : U ≃ V` and offset table
`c : V → Fin 4` on `U`. -/
private def extendBlock {n R : ℕ} (hnR : 4 * n ≤ R) (base : Fin n → Fin R)
    (U V : Finset (Fin n)) (e : ExtSpace U V) (i : Fin n) : Fin R :=
  if hi : i ∈ U then
    ⟨(e.1 ⟨i, hi⟩).val.val * 4 + (e.2 (e.1 ⟨i, hi⟩)).val, by
      have h1 := (e.1 ⟨i, hi⟩).val.isLt
      have h2 := (e.2 (e.1 ⟨i, hi⟩)).isLt
      omega⟩
  else base i

/-- Success predicate: `extract` recovers every offset in `J` from `prefixOut` followed by `q`
steps of `P` on `extendBlock hnR base U V e`. -/
private abbrev SolvedOn {n R : ℕ} {Out : Type*} (hnR : 4 * n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out) (q : ℕ)
    (st : Fin P.size × Bool) (prefixOut : List Out) (extract : List Out → Fin n → Fin 4)
    (base : Fin n → Fin R) (U V J : Finset (Fin n)) (e : ExtSpace U V) : Prop :=
  ∀ b : V, b.val ∈ J →
    e.2 b = extract (prefixOut ++ P.emitFromState (extendBlock hnR base U V e) st q) b.val

/-- Restrict a bijection `π : U ≃ V` sending `i ↦ b` to `U.erase i ≃ V.erase b`. -/
private def restrictEquiv {α : Type*} [DecidableEq α] {U V : Finset α} {i : α} (hi : i ∈ U)
    (b : V) (π : U ≃ V) (hπ : π ⟨i, hi⟩ = b) :
    ↥(U.erase i) ≃ ↥(V.erase b.val) where
  toFun u :=
    ⟨(π ⟨u.val, mem_of_mem_erase u.property⟩).val,
      mem_erase.2 ⟨fun heq => (mem_erase.1 u.property).1 <|
        congrArg Subtype.val (π.injective (Subtype.ext (heq.trans (congrArg Subtype.val hπ).symm))),
      (π ⟨u.val, mem_of_mem_erase u.property⟩).property⟩⟩
  invFun v :=
    ⟨(π.symm ⟨v.val, mem_of_mem_erase v.property⟩).val,
      mem_erase.2 ⟨fun heq => (mem_erase.1 v.property).1 <| by
        have h2 := congrArg π
          (Subtype.ext heq : π.symm ⟨v.val, mem_of_mem_erase v.property⟩ = ⟨i, hi⟩)
        rw [Equiv.apply_symm_apply, hπ] at h2
        exact congrArg Subtype.val h2,
      (π.symm ⟨v.val, mem_of_mem_erase v.property⟩).property⟩⟩
  left_inv u := by
    ext
    simp only [Subtype.coe_eta, Equiv.symm_apply_apply]
  right_inv v := by
    ext
    simp only [Subtype.coe_eta, Equiv.apply_symm_apply]

/-- Restrict an extension `e ∈ ExtSpace U V` with `e.1 ⟨i, hi⟩ = b` to
`ExtSpace (U.erase i) (V.erase b)`. -/
private def restrictExt {n : ℕ} {U V : Finset (Fin n)} {i : Fin n} (hi : i ∈ U) (b : V)
    (e : ExtSpace U V) (hπ : e.1 ⟨i, hi⟩ = b) :
    ExtSpace (U.erase i) (V.erase b.val) :=
  (restrictEquiv hi b e.1 hπ, fun v => e.2 ⟨v.val, mem_of_mem_erase v.property⟩)

private theorem restrictExt_inj {n : ℕ} {U V : Finset (Fin n)} {i : Fin n} (hi : i ∈ U)
    (b : V) (val : Fin 4) {e₁ e₂ : ExtSpace U V}
    (h₁ : e₁.1 ⟨i, hi⟩ = b ∧ e₁.2 b = val) (h₂ : e₂.1 ⟨i, hi⟩ = b ∧ e₂.2 b = val)
    (heq : restrictExt hi b e₁ h₁.1 = restrictExt hi b e₂ h₂.1) : e₁ = e₂ := by
  refine Prod.ext (Equiv.ext fun u => ?_) (funext fun v => ?_)
  · by_cases hu : u.val = i
    · rw [show u = ⟨i, hi⟩ from Subtype.ext hu, h₁.1, h₂.1]
    · exact Subtype.ext <|
        congrArg (fun p => (p.1 ⟨u.val, mem_erase.2 ⟨hu, u.property⟩⟩).val) heq
  · by_cases hv : v.val = b.val
    · rw [show v = b from Subtype.ext hv, h₁.2, h₂.2]
    · exact congrFun (congrArg Prod.snd heq) ⟨v.val, mem_erase.2 ⟨hv, v.property⟩⟩

private theorem extendBlock_restrictExt {n R : ℕ} (hnR : 4 * n ≤ R) (base : Fin n → Fin R)
    {U V : Finset (Fin n)} {i : Fin n} (hi : i ∈ U) (b : V) (val : Fin 4)
    (e : ExtSpace U V) (hfix : e.1 ⟨i, hi⟩ = b ∧ e.2 b = val) :
    extendBlock hnR base U V e =
      extendBlock hnR
        (Function.update base i
          ⟨b.val.val * 4 + val.val, by have := b.val.isLt; have := val.isLt; omega⟩)
        (U.erase i) (V.erase b.val) (restrictExt hi b e hfix.1) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [extendBlock, hi, notMem_erase, ↓reduceDIte, update_self, hfix.1, hfix.2]
  · by_cases hjU : j ∈ U
    · simp only [extendBlock, hjU, mem_erase.2 ⟨hj, hjU⟩, ↓reduceDIte, restrictExt, restrictEquiv]
      rfl
    · simp only [extendBlock, hjU, show j ∉ U.erase i from fun h => hjU (mem_of_mem_erase h),
        ↓reduceDIte, update_of_ne hj]

private theorem card_equiv_finset {n : ℕ} {U V : Finset (Fin n)} (hUV : #U = #V) :
    Fintype.card (↥U ≃ ↥V) = (#V).factorial := by
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hUV])),
    Fintype.card_coe, hUV]

private theorem card_extSpace_eq {n : ℕ} {U V : Finset (Fin n)} (hUV : #U = #V) :
    Fintype.card (ExtSpace U V) = (#V).factorial * 4 ^ #V := by
  rw [Fintype.card_prod, card_equiv_finset hUV, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe]

private theorem card_extSpace_ratio {n : ℕ} {U V : Finset (Fin n)} {i : Fin n} (hUV : #U = #V)
    (hi : i ∈ U) (b : V) :
    (Fintype.card (ExtSpace U V) : ℝ) =
      ((#V : ℝ) * 4) * (Fintype.card (ExtSpace (U.erase i) (V.erase b.val)) : ℝ) := by
  have hVpos : 1 ≤ #V := card_pos.2 ⟨b.val, b.property⟩
  have hU'V' : #(U.erase i) = #(V.erase b.val) := by
    rw [card_erase_of_mem hi, card_erase_of_mem b.property, hUV]
  have hnat : Fintype.card (ExtSpace U V) =
      (#V * 4) * Fintype.card (ExtSpace (U.erase i) (V.erase b.val)) := by
    rw [card_extSpace_eq hUV, card_extSpace_eq hU'V', card_erase_of_mem b.property,
      ← Nat.mul_factorial_pred (by omega : #V ≠ 0),
      show 4 ^ #V = 4 * 4 ^ (#V - 1) by rw [← pow_succ', Nat.sub_add_cancel hVpos]]
    ring
  exact_mod_cast hnat

/-- Fixing `c` on `J ⊆ V` cuts `ExtSpace U V` by exactly `(1 / 4) ^ #J`. -/
private theorem extProb_eq_const_on_subset {n : ℕ} {U V J : Finset (Fin n)} (hUV : #U = #V)
    (hJV : J ⊆ V) (ans : Fin n → Fin 4) :
    extProb U V (fun e => ∀ b : V, b.val ∈ J → e.2 b = ans b.val) = (1 / 4 : ℝ) ^ #J := by
  have hcard_c : #{c : V → Fin 4 | ∀ b : V, b.val ∈ J → c b = ans b.val} = 4 ^ (#V - #J) := by
    let eFun : {c : V → Fin 4 // ∀ b : V, b.val ∈ J → c b = ans b.val} ≃ (↥(V \ J) → Fin 4) :=
      { toFun := fun p v => p.val ⟨v.val, (mem_sdiff.1 v.property).1⟩
        invFun := fun g =>
          ⟨fun v => if hv : v.val ∈ J then ans v.val else g ⟨v.val, mem_sdiff.2 ⟨v.property, hv⟩⟩,
           fun _ hb => dite_eq_left hb⟩
        left_inv := fun p => Subtype.ext (funext fun v => by
          by_cases hv : v.val ∈ J
          · simp only [dite_eq_left hv, p.property v hv]
          · exact dite_eq_right hv)
        right_inv := fun _ => funext fun v => dite_eq_right (mem_sdiff.1 v.property).2 }
    rw [← Fintype.card_subtype, Fintype.card_congr eFun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, card_sdiff_of_subset hJV]
  have hprod :
      #{e : ExtSpace U V | ∀ b : V, b.val ∈ J → e.2 b = ans b.val} =
        Fintype.card (U ≃ V) * #{c : V → Fin 4 | ∀ b : V, b.val ∈ J → c b = ans b.val} := by
    rw [← card_univ, ← card_product]
    congr 1
    ext ⟨_, _⟩
    simp only [mem_filter, mem_univ, true_and, mem_product]
  have hneR : ((#V).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero #V
  unfold extProb
  rw [hprod, hcard_c, card_equiv_finset hUV, card_extSpace_eq hUV]
  push_cast
  rw [mul_div_mul_left _ _ hneR,
    show (4 : ℝ) ^ #V = (4 : ℝ) ^ (#V - #J) * (4 : ℝ) ^ #J by
      rw [← pow_add, Nat.sub_add_cancel (card_le_card hJV)],
    one_div, inv_pow, div_mul_eq_div_div, div_self (pow_ne_zero _ (by norm_num)), one_div]

private theorem extProb_solvedOn_of_const_emit {n R : ℕ} {Out : Type*} (hnR : 4 * n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out) (q : ℕ) (st : Fin P.size × Bool)
    (prefixOut : List Out) (extract : List Out → Fin n → Fin 4) (base : Fin n → Fin R)
    {U V J : Finset (Fin n)} (hUV : #U = #V) (hJV : J ⊆ V) {c : List Out}
    (hc : ∀ e : ExtSpace U V, P.emitFromState (extendBlock hnR base U V e) st q = c) :
    extProb U V (SolvedOn hnR P q st prefixOut extract base U V J) ≤
      ((1 + 8 * (q : ℝ) / n) / 4) ^ #J := by
  have hconst :
      extProb U V (SolvedOn hnR P q st prefixOut extract base U V J) = (1 / 4 : ℝ) ^ #J := by
    rw [← extProb_eq_const_on_subset hUV hJV (extract (prefixOut ++ c))]
    unfold extProb
    simp_rw [SolvedOn, hc]
  rw [hconst]
  exact pow_le_pow_left₀ (by positivity) (by
    have : 0 ≤ 8 * (q : ℝ) / n := by positivity
    linarith) #J

private theorem extProb_partition_at {n : ℕ} {U V : Finset (Fin n)} {i : Fin n} (hi : i ∈ U)
    (good : ExtSpace U V → Prop) [DecidablePred good] :
    extProb U V good =
      ∑ p : V × Fin 4, extProb U V (fun e => (e.1 ⟨i, hi⟩ = p.1 ∧ e.2 p.1 = p.2) ∧ good e) := by
  unfold extProb
  rw [← sum_div]
  congr 1
  norm_cast
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun e : ExtSpace U V => (e.1 ⟨i, hi⟩, e.2 (e.1 ⟨i, hi⟩)))
    (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun ⟨b, val⟩ _ => congrArg Finset.card ?_
  ext e
  simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
  exact ⟨fun ⟨hg, hb, hval⟩ => ⟨⟨hb, hb ▸ hval⟩, hg⟩,
    fun ⟨⟨hb, hval⟩, hg⟩ => ⟨hg, hb, hb.symm ▸ hval⟩⟩

private theorem sum_fiber_bound_eq {n : ℕ} {V J : Finset (Fin n)} (hJV : J ⊆ V) (a : ℝ) :
    ∑ p : V × Fin 4,
        (1 / ((#V : ℝ) * 4)) * a ^ (if p.1.val ∈ J then #J - 1 else #J) =
      ((#J : ℝ) / (#V : ℝ)) * a ^ (#J - 1) + ((#V - #J : ℕ) : ℝ) / (#V : ℝ) * a ^ #J := by
  have hc1 : #{b : V | b.val ∈ J} = #J :=
    Finset.card_bij (fun b _ => b.val) (fun _ hb => (mem_filter.1 hb).2)
      (fun _ _ _ _ h => Subtype.ext h) fun x hx => ⟨⟨x, hJV hx⟩, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩
  have hc2 : #{b : V | b.val ∉ J} = #V - #J := Nat.eq_sub_of_add_eq' <| by
    simpa only [hc1, card_univ, Fintype.card_coe] using
      card_filter_add_card_filter_not (s := (univ : Finset V)) (fun b : V => b.val ∈ J)
  have hite (b : V) : (∑ _ : Fin 4, (1 / ((#V : ℝ) * 4)) *
      a ^ (if b.val ∈ J then #J - 1 else #J)) =
      if b.val ∈ J then (1 / (#V : ℝ)) * a ^ (#J - 1) else (1 / (#V : ℝ)) * a ^ #J := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    split_ifs <;> ring
  rw [Fintype.sum_prod_type]
  simp_rw [hite, sum_ite, sum_const, hc1, hc2, nsmul_eq_mul]
  ring

private theorem weighted_bernoulli_step {n q k v : ℕ} (hn : 1 ≤ n) (hv : 1 ≤ v)
    (hn2v : n ≤ 2 * v) :
    ((k : ℝ) / (v : ℝ)) * ((1 + 8 * (q : ℝ) / n) / 4) ^ (k - 1) +
        ((v - k : ℕ) : ℝ) / (v : ℝ) * ((1 + 8 * (q : ℝ) / n) / 4) ^ k ≤
      ((1 + 8 * ((q + 1 : ℕ) : ℝ) / n) / 4) ^ k := by
  set a : ℝ := (1 + 8 * (q : ℝ) / n) / 4
  set δ : ℝ := 2 / (n : ℝ)
  have hfrac : (1 : ℝ) / (v : ℝ) ≤ δ :=
    (div_le_div_iff₀ (by exact_mod_cast hv) (by exact_mod_cast hn)).2 (by
      rw [one_mul]
      exact_mod_cast hn2v)
  have h1 : (k : ℝ) / (v : ℝ) ≤ (k : ℝ) * δ :=
    (div_eq_mul_one_div (k : ℝ) v).symm ▸ mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg _)
  have h2 : ((v - k : ℕ) : ℝ) / (v : ℝ) ≤ 1 :=
    (div_le_one (by exact_mod_cast hv)).2 (by exact_mod_cast Nat.sub_le v k)
  rw [show (1 + 8 * ((q + 1 : ℕ) : ℝ) / n) / 4 = a + δ by
    dsimp only [a, δ]
    push_cast
    ring]
  calc ((k : ℝ) / (v : ℝ)) * a ^ (k - 1) + ((v - k : ℕ) : ℝ) / (v : ℝ) * a ^ k
      ≤ a ^ k + (k : ℝ) * a ^ (k - 1) * δ := by
        rw [add_comm, mul_right_comm (k : ℝ)]
        exact add_le_add (mul_le_of_le_one_left (by positivity) h2)
          (mul_le_mul_of_nonneg_right h1 (by positivity))
    _ ≤ (a + δ) ^ k := pow_add_mul_le_add_pow (by positivity) (by positivity) k

private theorem extProb_fiber_solved_le {n R : ℕ} {Out : Type*} (hnR : 4 * n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out) (q : ℕ) (v : Fin P.size)
    {i : Fin n} {em : Fin R → List Out} {next : Fin R → Fin P.size}
    (hst : P.nodes.stepOf v = .branch i em next) (prefixOut : List Out)
    (extract : List Out → Fin n → Fin 4) (base : Fin n → Fin R)
    {U V J : Finset (Fin n)} (hUV : #U = #V) (hi : i ∈ U) (b : V) (val : Fin 4) :
    let a_val : Fin R :=
      ⟨b.val.val * 4 + val.val, by have := b.val.isLt; have := val.isLt; omega⟩
    extProb U V (fun e => (e.1 ⟨i, hi⟩ = b ∧ e.2 b = val) ∧
        SolvedOn hnR P (q + 1) (v, false) prefixOut extract base U V J e) ≤
      (1 / ((#V : ℝ) * 4)) *
        extProb (U.erase i) (V.erase b.val)
          (SolvedOn hnR P q (next a_val, false) (prefixOut ++ em a_val) extract
            (Function.update base i a_val) (U.erase i) (V.erase b.val) (J.erase b.val)) := by
  intro a_val
  have hU'V' : #(U.erase i) = #(V.erase b.val) := by
    rw [card_erase_of_mem hi, card_erase_of_mem b.property, hUV]
  unfold extProb
  rw [card_extSpace_ratio hUV hi b, one_div_mul_eq_div, div_div, mul_comm (Fintype.card _ : ℝ)]
  refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
  refine Finset.card_le_card_of_injOn
    (fun e => if h : e.1 ⟨i, hi⟩ = b ∧ e.2 b = val then restrictExt hi b e h.1
      else (Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hU'V']), fun _ => 0)) ?_ ?_
  · intro e he
    obtain ⟨hfix, hgood⟩ := (mem_filter.1 he).2
    simp only [mem_coe, mem_filter, mem_univ, true_and, hfix, ↓reduceDIte]
    intro b' hb'
    have hres := hgood ⟨b'.val, mem_of_mem_erase b'.property⟩ (mem_of_mem_erase hb')
    rw [P.emitFromState_branch _ q hst,
      show extendBlock hnR base U V e i = a_val by
        simp only [extendBlock, hi, ↓reduceDIte, hfix.1, hfix.2, a_val],
      extendBlock_restrictExt hnR base hi b val e hfix, ← List.append_assoc] at hres
    exact hres
  · intro e₁ he₁ e₂ he₂ heq
    have h₁ := (mem_filter.1 (mem_coe.1 he₁)).2.1
    have h₂ := (mem_filter.1 (mem_coe.1 he₂)).2.1
    simp only [h₁, h₂] at heq
    exact restrictExt_inj hi b val h₁ h₂ heq

private theorem card_solved_step_unqueried {n R : ℕ} {Out : Type*} (hnR : 4 * n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out) (q : ℕ) (v : Fin P.size)
    {i : Fin n} {em : Fin R → List Out} {next : Fin R → Fin P.size}
    (hst : P.nodes.stepOf v = .branch i em next) (prefixOut : List Out)
    (extract : List Out → Fin n → Fin 4) (base : Fin n → Fin R)
    {U V J : Finset (Fin n)} (hUV : #U = #V) (hJV : J ⊆ V) (hi : i ∈ U)
    (hn_pos : 1 ≤ n) (hVpos : 1 ≤ #V) (hsize : n ≤ 2 * (#U - (q + 1)))
    (ih : ∀ (st : Fin P.size × Bool) (prefixOut : List Out) (extract : List Out → Fin n → Fin 4)
      (base : Fin n → Fin R) (U V : Finset (Fin n)), #U = #V →
      ∀ (J : Finset (Fin n)), J ⊆ V → n ≤ 2 * (#U - q) →
      extProb U V (SolvedOn hnR P q st prefixOut extract base U V J) ≤
        ((1 + 8 * (q : ℝ) / n) / 4) ^ #J) :
    extProb U V (SolvedOn hnR P (q + 1) (v, false) prefixOut extract base U V J) ≤
      ((1 + 8 * ((q + 1 : ℕ) : ℝ) / n) / 4) ^ #J := by
  calc extProb U V (SolvedOn hnR P (q + 1) (v, false) prefixOut extract base U V J)
      = ∑ p : V × Fin 4, extProb U V (fun e => (e.1 ⟨i, hi⟩ = p.1 ∧ e.2 p.1 = p.2) ∧
          SolvedOn hnR P (q + 1) (v, false) prefixOut extract base U V J e) :=
        extProb_partition_at hi _
    _ ≤ ∑ p : V × Fin 4, (1 / ((#V : ℝ) * 4)) *
          ((1 + 8 * (q : ℝ) / n) / 4) ^ (if p.1.val ∈ J then #J - 1 else #J) :=
        sum_le_sum fun ⟨b, val⟩ _ => by
          let a_val : Fin R :=
            ⟨b.val.val * 4 + val.val, by have := b.val.isLt; have := val.isLt; omega⟩
          have hUerase : #(U.erase i) = #U - 1 := card_erase_of_mem hi
          have hih := ih (next a_val, false) (prefixOut ++ em a_val) extract
            (Function.update base i a_val) (U.erase i) (V.erase b.val)
            (by rw [hUerase, card_erase_of_mem b.property, hUV]) (J.erase b.val)
            (erase_subset_erase _ hJV) (by omega)
          rw [show #(J.erase b.val) = if b.val ∈ J then #J - 1 else #J by
            split_ifs with h
            · exact card_erase_of_mem h
            · rw [erase_eq_of_notMem h]] at hih
          exact (extProb_fiber_solved_le hnR P q v hst prefixOut extract base hUV hi b val).trans
            (mul_le_mul_of_nonneg_left hih (by positivity))
    _ = ((#J : ℝ) / (#V : ℝ)) * ((1 + 8 * (q : ℝ) / n) / 4) ^ (#J - 1) +
          ((#V - #J : ℕ) : ℝ) / (#V : ℝ) * ((1 + 8 * (q : ℝ) / n) / 4) ^ #J :=
        sum_fiber_bound_eq hJV _
    _ ≤ ((1 + 8 * ((q + 1 : ℕ) : ℝ) / n) / 4) ^ #J :=
        weighted_bernoulli_step hn_pos hVpos (by rw [← hUV]; omega)

/-- **Phase-slicing `k`-output decision-tree counting lemma** (after [BorodinCook1982]): for any
`q`-step execution of a `MultiOutputBranchingProgram` starting at state `st`, any prefix
`prefixOut`, any fixed target subset `J ⊆ V`, and any extractor `extract`, whenever
`n ≤ 2 * (#U - q)`, at most a `((1 + 8 * q / n) / 4) ^ #J` fraction of all `ExtSpace U V`
extensions match `extract` on all `b ∈ J`. -/
private theorem card_solved_le_of_emitFromState {n R : ℕ} {Out : Type*} (hnR : 4 * n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out) (q : ℕ) :
    ∀ (st : Fin P.size × Bool) (prefixOut : List Out) (extract : List Out → Fin n → Fin 4)
      (base : Fin n → Fin R) (U V : Finset (Fin n)), #U = #V →
      ∀ (J : Finset (Fin n)), J ⊆ V → n ≤ 2 * (#U - q) →
      extProb U V (SolvedOn hnR P q st prefixOut extract base U V J) ≤
        ((1 + 8 * (q : ℝ) / n) / 4) ^ #J := by
  induction q with
  | zero =>
    intro st prefixOut extract base U V hUV J hJV _
    exact extProb_solvedOn_of_const_emit hnR P 0 st prefixOut extract base hUV hJV (c := [])
      fun _ => P.emitFromState_zero _ st
  | succ q ih =>
    intro ⟨v, done⟩ prefixOut extract base U V hUV J hJV hsize
    by_cases hJ0 : #J = 0
    · rw [hJ0, pow_zero, extProb, div_le_one (by
        rw [card_extSpace_eq hUV]
        exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (by positivity))]
      exact_mod_cast (card_filter_le _ _).trans_eq card_univ
    have hJpos : 1 ≤ #J := Nat.pos_of_ne_zero hJ0
    have hVpos : 1 ≤ #V := hJpos.trans (card_le_card hJV)
    have hn_pos : 1 ≤ n := by
      have := (card_le_univ U).trans_eq (Fintype.card_fin n)
      omega
    cases done with
    | true =>
      exact extProb_solvedOn_of_const_emit hnR P (q + 1) (v, true) prefixOut extract base hUV hJV
        (c := []) fun _ => P.emitFromState_true _ v (q + 1)
    | false =>
      cases hst : P.nodes.stepOf v with
      | sink out =>
        exact extProb_solvedOn_of_const_emit hnR P (q + 1) (v, false) prefixOut extract base
          hUV hJV (c := out) fun _ => P.emitFromState_sink _ q hst
      | branch i em next =>
        by_cases hi : i ∈ U
        · exact card_solved_step_unqueried hnR P q v hst prefixOut extract base hUV hJV hi
            hn_pos hVpos hsize ih
        · have hemit (e : ExtSpace U V) :
              P.emitFromState (extendBlock hnR base U V e) (v, false) (q + 1) =
                em (base i) ++
                  P.emitFromState (extendBlock hnR base U V e) (next (base i), false) q := by
            rw [P.emitFromState_branch _ q hst, extendBlock, dite_eq_right hi]
          have hprob :
              extProb U V (SolvedOn hnR P (q + 1) (v, false) prefixOut extract base U V J) =
                extProb U V (SolvedOn hnR P q (next (base i), false) (prefixOut ++ em (base i))
                  extract base U V J) := by simp only [extProb, SolvedOn, hemit, List.append_assoc]
          rw [hprob]
          exact (ih (next (base i), false) (prefixOut ++ em (base i)) extract base U V hUV J hJV
            (by omega)).trans (pow_le_pow_left₀ (by positivity)
              (by
                gcongr
                exact Nat.le_succ q) #J)

/-- **Borodin–Cook phase-slicing `k`-output counting lemma on block-offset inputs**: for
`4 * n ≤ R`, any `(n / 8)`-step execution of `P` starting at state `st` matches `extract` on every
offset `j ∈ J` on at most a `(1 / 2) ^ #J` fraction of all `n! * 4 ^ n` inputs in
`Equiv.Perm (Fin n) × (Fin n → Fin 4)`. -/
theorem card_blockOffset_solved_le {n R : ℕ} {Out : Type*} (hnR : 4 * n ≤ R)
    (P : MultiOutputBranchingProgram (Fin n) (Fin R) Out) (st : Fin P.size × Bool)
    (extract : List Out → Fin n → Fin 4) (J : Finset (Fin n)) :
    (#{e : Equiv.Perm (Fin n) × (Fin n → Fin 4) |
      ∀ j ∈ J, e.2 j = extract (P.emitFromState (blockOffsetInput hnR e) st (n / 8)) j} : ℝ) /
      (Fintype.card (Equiv.Perm (Fin n) × (Fin n → Fin 4)) : ℝ) ≤ (1 / 2 : ℝ) ^ #J := by
  let U : Finset (Fin n) := univ
  let base : Fin n → Fin R := fun i => ⟨0, by have := i.isLt; omega⟩
  let eU : ↥U ≃ Fin n := Equiv.subtypeUnivEquiv mem_univ
  let eFull : (Equiv.Perm (Fin n) × (Fin n → Fin 4)) ≃ ExtSpace U U :=
    (Equiv.equivCongr eU.symm eU.symm).prodCongr (Equiv.arrowCongr eU.symm (Equiv.refl _))
  have hbase_eq (e : Equiv.Perm (Fin n) × (Fin n → Fin 4)) :
      blockOffsetInput hnR e = extendBlock hnR base U U (eFull e) := by
    funext i
    simp only [blockOffsetInput, extendBlock, U, mem_univ, ↓reduceDIte, eFull, eU]
    rfl
  have hcard_eq :
      #{e : Equiv.Perm (Fin n) × (Fin n → Fin 4) |
        ∀ j ∈ J, e.2 j = extract (P.emitFromState (blockOffsetInput hnR e) st (n / 8)) j} =
      #{e' : ExtSpace U U |
        SolvedOn hnR P (n / 8) st [] extract base U U J e'} := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    exact Fintype.card_congr <| Equiv.subtypeEquiv eFull fun e => by
      simp only [SolvedOn, List.nil_append, ← hbase_eq e]
      exact ⟨fun h b hb => h b.val hb, fun h j hj => h ⟨j, mem_univ j⟩ hj⟩
  rw [hcard_eq, Fintype.card_congr eFull]
  refine (card_solved_le_of_emitFromState hnR P (n / 8) st [] extract base U U
    rfl J (subset_univ J) (by simp only [U, card_univ, Fintype.card_fin]; omega)).trans
    (pow_le_pow_left₀ (by positivity) ?_ #J)
  have hdiv : 8 * ((n / 8 : ℕ) : ℝ) / n ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.mul_div_le n 8) (Nat.cast_nonneg n)
  linarith

end Cslib.BranchingPrograms
