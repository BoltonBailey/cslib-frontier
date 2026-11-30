/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Interval Coding for Binary Prefix Semimeasures

Develops the dyadic interval and midpoint-chain theory for binary prefix semimeasures supporting
the functional arithmetic-coding round-trip model in `InPlaceArithmeticCoding.lean`:

* Prefix semimeasures (`IsSemimeasure`) and their subintervals `I_x = [a_x, a_x + f(x))`.
* Dyadic intervals `D_y`, midpoints `μ_p`, centered shrunken intervals `D_p^(S)`, and midpoint
  chains (`dyadicInterval_midpoint_chain_right`, `dyadicInterval_midpoint_chain_left`).
* Maximal containing dyadic prefix `prefixCode` and centering depth `prefixDepth`, two-bit length
  sandwich (`pendingLength_mem_Ioc`), prefix extension dichotomy (`prefix_extend_dichotomy`),
  resolving bits (`resolvingBit`, `resolvedPrefix`), and termination (`finalBlock_spec`).
* Final compression records (`HasFCR`) and the constant-overhead suffix length bound
  (`suffix_length_le_of_hasFCR`).

## References

* Marcussen, Pyne, and Rubinfeld [MarcussenPyneRubinfeld2026], *Graph Spectral Sparsification is in
  Catalytic Logspace*, arXiv:2608.21594v1, §5 (Lemma 5.3 for `pendingLength_mem_Ioc`, Claim 5.5
  for `prefix_extend_dichotomy`, Lemma 5.8 for `finalBlock_spec`, Definition 5.9 for `HasFCR`,
  and Proposition 5.10 for `suffix_length_le_of_hasFCR`).
-/

public section

namespace Cslib.Catalytic

/-- A function `f : List Bool → ℝ` is a binary prefix semimeasure if it takes values in `[0, 1]`,
satisfies `f [] = 1`, and obeys `f (u ++ [false]) + f (u ++ [true]) ≤ f u` for all `u`. -/
@[expose] def IsSemimeasure (f : List Bool → ℝ) : Prop :=
  (∀ u, 0 ≤ f u ∧ f u ≤ 1) ∧ f [] = 1 ∧ ∀ u, f (u ++ [false]) + f (u ++ [true]) ≤ f u

open Finset

/-! ### 1. Dyadic Intervals and Midpoint Chains -/

/-- Left endpoint `0.y` of the dyadic interval `D_y = [0.y, 0.y + 2^{-|y|})`. -/
@[expose] noncomputable def dyadicLeft : List Bool → ℝ
  | [] => 0
  | b :: bs => (if b then (1 : ℝ) / 2 else 0) + ((1 : ℝ) / 2) * dyadicLeft bs

/-- Length `2^{-|y|}` of the dyadic interval `D_y`. -/
@[expose] noncomputable def dyadicLen (y : List Bool) : ℝ := ((2 : ℝ)⁻¹) ^ y.length

/-- Dyadic interval `D_y = [0.y, 0.y + 2^{-|y|})`. -/
@[expose] noncomputable def dyadicInterval (y : List Bool) : Set ℝ :=
  Set.Ico (dyadicLeft y) (dyadicLeft y + dyadicLen y)

/-- Midpoint `μ_p = 0.p + 2^{-|p| - 1}` of `D_p`. -/
@[expose] noncomputable def dyadicMid (p : List Bool) : ℝ :=
  dyadicLeft p + ((2 : ℝ)⁻¹) ^ (p.length + 1)

/-- Shrunken centered interval `D_p^(S) = [μ_p - 2^{-|p|-S-1}, μ_p + 2^{-|p|-S-1})`. -/
@[expose] noncomputable def dyadicShrunk (p : List Bool) (S : ℕ) : Set ℝ :=
  Set.Ico (dyadicMid p - ((2 : ℝ)⁻¹) ^ (p.length + S + 1))
    (dyadicMid p + ((2 : ℝ)⁻¹) ^ (p.length + S + 1))

theorem dyadicLen_pos (y : List Bool) : 0 < dyadicLen y := by
  unfold dyadicLen
  positivity

theorem dyadicLeft_append_singleton (y : List Bool) (b : Bool) :
    dyadicLeft (y ++ [b]) = dyadicLeft y + if b then ((2 : ℝ)⁻¹) ^ (y.length + 1) else 0 := by
  induction y with
  | nil =>
    cases b <;> norm_num [dyadicLeft]
  | cons hd tl ih =>
    simp only [List.cons_append, dyadicLeft, ih, List.length_cons, pow_succ']
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring

theorem dyadicLeft_nonneg (y : List Bool) : 0 ≤ dyadicLeft y := by
  induction y with
  | nil => simp [dyadicLeft]
  | cons b bs ih =>
    simp only [dyadicLeft]
    split_ifs <;> linarith

theorem dyadicLeft_add_len_le_one (y : List Bool) : dyadicLeft y + dyadicLen y ≤ 1 := by
  induction y with
  | nil => norm_num [dyadicLeft, dyadicLen]
  | cons b bs ih =>
    simp only [dyadicLeft, dyadicLen, List.length_cons, pow_succ'] at ih ⊢
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

theorem dyadicShrunk_zero (p : List Bool) : dyadicShrunk p 0 = dyadicInterval p := by
  simp only [dyadicShrunk, dyadicInterval, dyadicMid, dyadicLen, Nat.add_zero]
  congr 1
  · ring
  · rw [pow_succ]; ring

theorem dyadicInterval_append_false (p : List Bool) :
    dyadicInterval (p ++ [false]) = Set.Ico (dyadicLeft p) (dyadicMid p) := by
  simp only [dyadicInterval, dyadicLeft_append_singleton, Bool.false_eq_true, ↓reduceIte,
    add_zero, dyadicLen, List.length_append, List.length_singleton, dyadicMid]

theorem dyadicInterval_append_true (p : List Bool) :
    dyadicInterval (p ++ [true]) = Set.Ico (dyadicMid p) (dyadicLeft p + dyadicLen p) := by
  simp only [dyadicInterval, dyadicLeft_append_singleton, ↓reduceIte, dyadicLen,
    List.length_append, List.length_singleton, dyadicMid]
  congr 1
  rw [pow_succ]
  ring

theorem dyadicInterval_append_subset (p q : List Bool) :
    dyadicInterval (p ++ q) ⊆ dyadicInterval p := by
  induction q using List.reverseRecOn with
  | nil => simp
  | append_singleton qs b ih =>
    rw [← List.append_assoc]
    refine Set.Subset.trans ?_ ih
    cases b
    · rw [dyadicInterval_append_false]
      intro x hx
      refine ⟨hx.1, lt_of_lt_of_le hx.2 ?_⟩
      simp only [dyadicMid, dyadicLen, pow_succ]
      have : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ (p ++ qs).length := by positivity
      linarith
    · rw [dyadicInterval_append_true]
      intro x hx
      refine ⟨le_trans ?_ hx.1, hx.2⟩
      simp only [dyadicMid]
      have : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ ((p ++ qs).length + 1) := by positivity
      linarith

theorem dyadicInterval_disjoint_of_ne_bit (p q₁ q₂ : List Bool) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) :
    Disjoint (dyadicInterval (p ++ b₁ :: q₁)) (dyadicInterval (p ++ b₂ :: q₂)) := by
  have h1 : dyadicInterval (p ++ b₁ :: q₁) ⊆ dyadicInterval (p ++ [b₁]) := by
    have : p ++ b₁ :: q₁ = (p ++ [b₁]) ++ q₁ := by simp
    rw [this]; exact dyadicInterval_append_subset _ _
  have h2 : dyadicInterval (p ++ b₂ :: q₂) ⊆ dyadicInterval (p ++ [b₂]) := by
    have : p ++ b₂ :: q₂ = (p ++ [b₂]) ++ q₂ := by simp
    rw [this]; exact dyadicInterval_append_subset _ _
  refine Disjoint.mono h1 h2 ?_
  cases b₁ <;> cases b₂
  · exact absurd rfl hb
  · rw [dyadicInterval_append_false, dyadicInterval_append_true, Set.disjoint_left]
    intro x hx1 hx2; linarith [hx1.2, hx2.1]
  · rw [dyadicInterval_append_true, dyadicInterval_append_false, Set.disjoint_left]
    intro x hx1 hx2; linarith [hx1.1, hx2.2]
  · exact absurd rfl hb

/-- Any two dyadic intervals are either nested (one string is a prefix of the other) or disjoint. -/
theorem dyadicInterval_prefix_or_disjoint (p q : List Bool) :
    p <+: q ∨ q <+: p ∨ Disjoint (dyadicInterval p) (dyadicInterval q) := by
  induction p generalizing q with
  | nil => exact Or.inl (List.nil_prefix)
  | cons a as ih =>
    cases q with
    | nil => exact Or.inr (Or.inl List.nil_prefix)
    | cons b bs =>
      by_cases hab : a = b
      · subst hab
        rcases ih bs with h | h | h
        · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        · exact Or.inr (Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩))
        · refine Or.inr (Or.inr ?_)
          rw [Set.disjoint_left] at h ⊢
          intro x hx1 hx2
          have hmap : ∀ l : List Bool, x ∈ dyadicInterval (a :: l) →
              2 * x - (if a then 1 else 0) ∈ dyadicInterval l := by
            intro l hl
            simp only [dyadicInterval, Set.mem_Ico, dyadicLeft, dyadicLen, List.length_cons,
              pow_succ'] at hl ⊢
            cases a <;> simp only [↓reduceIte, Bool.false_eq_true] at hl ⊢ <;> constructor <;>
              linarith
          exact h (hmap as hx1) (hmap bs hx2)
      · exact Or.inr (Or.inr (by
          simpa using dyadicInterval_disjoint_of_ne_bit [] as bs hab))

theorem dyadicInterval_subset_iff_prefix (p q : List Bool) :
    dyadicInterval p ⊆ dyadicInterval q ↔ q <+: p := by
  constructor
  · intro hsub
    rcases dyadicInterval_prefix_or_disjoint q p with h | h | hdisj
    · exact h
    · obtain ⟨r, rfl⟩ := h
      cases r with
      | nil => simp
      | cons b bs =>
        exfalso
        have hlen : dyadicLen p ≤ dyadicLen (p ++ b :: bs) := by
          have h1 : dyadicLeft (p ++ b :: bs) ≤ dyadicLeft p := by
            exact (hsub ⟨le_rfl, by linarith [dyadicLen_pos p]⟩).1
          have h2 : dyadicLeft p + dyadicLen p ≤ dyadicLeft (p ++ b :: bs) +
              dyadicLen (p ++ b :: bs) := by
            by_contra hlt
            push Not at hlt
            have hmid : (dyadicLeft (p ++ b :: bs) + dyadicLen (p ++ b :: bs) +
                (dyadicLeft p + dyadicLen p)) / 2 ∈ dyadicInterval p := by
              refine ⟨?_, ?_⟩
              · have := dyadicLen_pos (p ++ b :: bs)
                have hlp : dyadicLeft p ≤ dyadicLeft (p ++ b :: bs) := by
                  have hsub2 := dyadicInterval_append_subset p (b :: bs)
                  exact (hsub2 ⟨le_rfl, by linarith [dyadicLen_pos (p ++ b :: bs)]⟩).1
                linarith
              · linarith
            have hm2 := hsub hmid
            linarith [hm2.2]
          have hlp : dyadicLeft p ≤ dyadicLeft (p ++ b :: bs) :=
            (dyadicInterval_append_subset p (b :: bs)
              ⟨le_rfl, by linarith [dyadicLen_pos (p ++ b :: bs)]⟩).1
          linarith
        simp only [dyadicLen, List.length_append, List.length_cons] at hlen
        have hlt : ((2 : ℝ)⁻¹) ^ (p.length + (bs.length + 1)) < ((2 : ℝ)⁻¹) ^ p.length := by
          exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
        linarith
    · exfalso
      have hne : dyadicLeft p ∈ dyadicInterval p := ⟨le_rfl, by linarith [dyadicLen_pos p]⟩
      exact Set.disjoint_left.mp hdisj (hsub hne) hne
  · rintro ⟨r, rfl⟩
    exact dyadicInterval_append_subset q r

/-- Right midpoint chain: for every binary prefix `p` and `k ≥ 1`,
`D_{p || 1 || 0^{k-1}} = [μ_p, μ_p + 2^{-|p| - k})`. -/
theorem dyadicInterval_midpoint_chain_right (p : List Bool) {k : ℕ} (hk : 1 ≤ k) :
    dyadicInterval (p ++ [true] ++ List.replicate (k - 1) false) =
      Set.Ico (dyadicMid p) (dyadicMid p + ((2 : ℝ)⁻¹) ^ (p.length + k)) := by
  have hleft : ∀ m : ℕ, dyadicLeft (p ++ [true] ++ List.replicate m false) = dyadicMid p := by
    intro m
    induction m with
    | zero =>
      simp [dyadicLeft_append_singleton, dyadicMid]
    | succ m ih =>
      rw [List.replicate_succ', ← List.append_assoc, dyadicLeft_append_singleton]
      simpa using ih
  simp only [dyadicInterval, hleft (k - 1), dyadicLen, List.length_append, List.length_singleton,
    List.length_replicate]
  have h1 : p.length + 1 + (k - 1) = p.length + k := by omega
  rw [h1]

/-- Left midpoint chain: for every binary prefix `p` and `k ≥ 1`,
`D_{p || 0 || 1^{k-1}} = [μ_p - 2^{-|p| - k}, μ_p)`. -/
theorem dyadicInterval_midpoint_chain_left (p : List Bool) {k : ℕ} (hk : 1 ≤ k) :
    dyadicInterval (p ++ [false] ++ List.replicate (k - 1) true) =
      Set.Ico (dyadicMid p - ((2 : ℝ)⁻¹) ^ (p.length + k)) (dyadicMid p) := by
  have hleft : ∀ m : ℕ,
      dyadicLeft (p ++ [false] ++ List.replicate m true) =
        dyadicMid p - ((2 : ℝ)⁻¹) ^ (p.length + m + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [List.replicate_zero, List.append_nil, dyadicLeft_append_singleton,
        Bool.false_eq_true, ↓reduceIte, add_zero, dyadicMid]
      ring
    | succ m ih =>
      rw [List.replicate_succ', ← List.append_assoc, dyadicLeft_append_singleton, ih]
      simp only [↓reduceIte, List.length_append, List.length_singleton, List.length_replicate]
      have hlen : p.length + 1 + m + 1 = p.length + (m + 1) + 1 := by omega
      rw [hlen]
      have hpow : ((2 : ℝ)⁻¹) ^ (p.length + m + 1) =
          2 * ((2 : ℝ)⁻¹) ^ (p.length + (m + 1) + 1) := by
        have : p.length + (m + 1) + 1 = (p.length + m + 1) + 1 := by omega
        rw [this, pow_succ]
        ring
      linarith
  simp only [dyadicInterval, hleft (k - 1), dyadicLen, List.length_append, List.length_singleton,
    List.length_replicate]
  have h1 : p.length + (k - 1) + 1 = p.length + k := by omega
  have h2 : p.length + 1 + (k - 1) = p.length + k := by omega
  rw [h1, h2]
  congr 1
  ring

/-! ### 2. Semimeasure Intervals `I_x` -/

/-- Left endpoint `a_x = ∑_{i : x_i = 1} f(x_{<i} || 0)` of the semimeasure interval `I_x`. -/
@[expose] noncomputable def intervalLeft (f : List Bool → ℝ) (x : List Bool) : ℝ :=
  ∑ i : Fin x.length, if x[i] then f (x.take i ++ [false]) else 0

/-- Semimeasure interval `I_x = [a_x, a_x + f(x))`. -/
@[expose] noncomputable def semiInterval (f : List Bool → ℝ) (x : List Bool) : Set ℝ :=
  Set.Ico (intervalLeft f x) (intervalLeft f x + f x)

theorem intervalLeft_nil (f : List Bool → ℝ) : intervalLeft f [] = 0 := by
  simp [intervalLeft]

theorem intervalLeft_append_singleton (f : List Bool → ℝ) (x : List Bool) (b : Bool) :
    intervalLeft f (x ++ [b]) = intervalLeft f x + if b then f (x ++ [false]) else 0 := by
  unfold intervalLeft
  have heq : (x ++ [b]).length = x.length + 1 := by simp
  rw [Fintype.sum_equiv (finCongr heq)
    (fun i => if (x ++ [b])[i] then f ((x ++ [b]).take i ++ [false]) else 0)
    (fun j => if (x ++ [b])[j.val]'(by omega) then f ((x ++ [b]).take j.val ++ [false]) else 0)
    (fun _ => rfl)]
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hi : i.val < x.length := i.isLt
    simp [List.getElem_append_left hi, List.take_append_of_le_length hi.le]
  · simp [List.getElem_append_right (le_refl x.length)]

theorem semiInterval_nil {f : List Bool → ℝ} (hf : IsSemimeasure f) :
    semiInterval f [] = Set.Ico 0 1 := by
  simp [semiInterval, intervalLeft_nil, hf.2.1]

theorem semiInterval_append_subset {f : List Bool → ℝ} (hf : IsSemimeasure f)
    (x : List Bool) (b : Bool) :
    semiInterval f (x ++ [b]) ⊆ semiInterval f x := by
  intro y hy
  simp only [semiInterval, Set.mem_Ico, intervalLeft_append_singleton] at hy ⊢
  have hsub := hf.2.2 x
  have h0 := (hf.1 (x ++ [false])).1
  have h1 := (hf.1 (x ++ [true])).1
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hy ⊢
  · exact ⟨hy.1, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

theorem semiInterval_subset_unit {f : List Bool → ℝ} (hf : IsSemimeasure f) (x : List Bool) :
    semiInterval f x ⊆ Set.Ico 0 1 := by
  induction x using List.reverseRecOn with
  | nil => rw [semiInterval_nil hf]
  | append_singleton xs b ih => exact (semiInterval_append_subset hf xs b).trans ih

theorem semiInterval_disjoint {f : List Bool → ℝ} (_hf : IsSemimeasure f) (x : List Bool) :
    Disjoint (semiInterval f (x ++ [false])) (semiInterval f (x ++ [true])) := by
  rw [Set.disjoint_left]
  intro y h0 h1
  simp only [semiInterval, Set.mem_Ico, intervalLeft_append_singleton,
    Bool.false_eq_true, ↓reduceIte, add_zero] at h0 h1
  linarith [h0.2, h1.1]

theorem intervalLeft_nonneg {f : List Bool → ℝ} (hf : IsSemimeasure f) (x : List Bool) :
    0 ≤ intervalLeft f x := by
  unfold intervalLeft
  refine Finset.sum_nonneg fun i _ => ?_
  split_ifs
  · exact (hf.1 _).1
  · exact le_rfl

theorem intervalLeft_add_le_one {f : List Bool → ℝ} (hf : IsSemimeasure f) (x : List Bool) :
    intervalLeft f x + f x ≤ 1 := by
  induction x using List.reverseRecOn with
  | nil => simp [intervalLeft_nil, hf.2.1]
  | append_singleton xs b ih =>
    rw [intervalLeft_append_singleton]
    have hsub := hf.2.2 xs
    have h0 := (hf.1 (xs ++ [false])).1
    have h1 := (hf.1 (xs ++ [true])).1
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, add_zero] <;> linarith

theorem semiInterval_prefix_subset {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x y : List Bool} (h : x <+: y) :
    semiInterval f y ⊆ semiInterval f x := by
  obtain ⟨r, rfl⟩ := h
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton rs b ih =>
    rw [← List.append_assoc]
    exact (semiInterval_append_subset hf _ b).trans ih

theorem semimeasure_anti_prefix {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x y : List Bool} (h : x <+: y) :
    f y ≤ f x := by
  obtain ⟨r, rfl⟩ := h
  induction r using List.reverseRecOn with
  | nil => simp
  | append_singleton rs b ih =>
    rw [← List.append_assoc]
    have hsub := hf.2.2 (x ++ rs)
    have h0 := (hf.1 (x ++ rs ++ [false])).1
    have h1 := (hf.1 (x ++ rs ++ [true])).1
    cases b <;> linarith

/-! ### 3. Maximal Dyadic Prefix `p_i`, Centering Depth `S(i)`, and Length Sandwich -/

private noncomputable def maxDyadicPrefixAux : ℕ → List Bool → ℝ → ℝ → List Bool
  | 0, p, _, _ => p
  | k + 1, p, a, b =>
    if b ≤ dyadicMid p then maxDyadicPrefixAux k (p ++ [false]) a b
    else if dyadicMid p ≤ a then maxDyadicPrefixAux k (p ++ [true]) a b
    else p

private theorem maxDyadicPrefixAux_spec (k : ℕ) (p : List Bool) {a b : ℝ} (hab : a < b)
    (hsub : Set.Ico a b ⊆ dyadicInterval p) (hfuel : ((2 : ℝ)⁻¹) ^ (p.length + k) < b - a) :
    let q := maxDyadicPrefixAux k p a b
    p <+: q ∧ Set.Ico a b ⊆ dyadicInterval q ∧ a < dyadicMid q ∧ dyadicMid q < b := by
  induction k generalizing p with
  | zero =>
    exfalso
    have ha : dyadicLeft p ≤ a := (hsub ⟨le_rfl, hab⟩).1
    have hb : b ≤ dyadicLeft p + dyadicLen p := by
      by_contra hlt
      push Not at hlt
      have hm : (dyadicLeft p + dyadicLen p + b) / 2 ∈ Set.Ico a b := by
        have h1 : a < dyadicLeft p + dyadicLen p := (hsub ⟨le_rfl, hab⟩).2
        constructor <;> linarith
      linarith [(hsub hm).2]
    simp only [Nat.add_zero] at hfuel
    simp only [dyadicLen] at hb
    linarith
  | succ k ih =>
    dsimp only [maxDyadicPrefixAux]
    by_cases h1 : b ≤ dyadicMid p
    · simp only [h1, ↓reduceIte]
      have hsub' : Set.Ico a b ⊆ dyadicInterval (p ++ [false]) := by
        rw [dyadicInterval_append_false]
        intro x hx
        exact ⟨(hsub hx).1, lt_of_lt_of_le hx.2 h1⟩
      have hfuel' : ((2 : ℝ)⁻¹) ^ ((p ++ [false]).length + k) < b - a := by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using hfuel
      obtain ⟨hpref, hqs, hqa, hqb⟩ := ih (p ++ [false]) hsub' hfuel'
      exact ⟨(List.prefix_append p [false]).trans hpref, hqs, hqa, hqb⟩
    · simp only [h1, ↓reduceIte]
      by_cases h2 : dyadicMid p ≤ a
      · simp only [h2, ↓reduceIte]
        have hsub' : Set.Ico a b ⊆ dyadicInterval (p ++ [true]) := by
          rw [dyadicInterval_append_true]
          intro x hx
          exact ⟨le_trans h2 hx.1, (hsub hx).2⟩
        have hfuel' : ((2 : ℝ)⁻¹) ^ ((p ++ [true]).length + k) < b - a := by
          simpa [Nat.add_assoc, Nat.add_comm 1 k] using hfuel
        obtain ⟨hpref, hqs, hqa, hqb⟩ := ih (p ++ [true]) hsub' hfuel'
        exact ⟨(List.prefix_append p [true]).trans hpref, hqs, hqa, hqb⟩
      · simp only [h2, ↓reduceIte]
        push Not at h1 h2
        exact ⟨List.prefix_refl p, hsub, h2, h1⟩

/-- Logarithmic fuel bound: `2^{-m} < r` whenever `m ≥ ⌈-log₂ r⌉ + 1` and `r > 0`. -/
private theorem inv_two_pow_lt_of_ceil_logb {r : ℝ} (hr : 0 < r) {m : ℕ}
    (hm : Nat.ceil (-Real.logb 2 r) + 1 ≤ m) :
    ((2 : ℝ)⁻¹) ^ m < r := by
  have hm' : -Real.logb 2 r < (m : ℝ) := by
    have hc : -Real.logb 2 r ≤ (Nat.ceil (-Real.logb 2 r) : ℝ) := Nat.le_ceil _
    have hm_ge : (Nat.ceil (-Real.logb 2 r) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hpow : (2 : ℝ) ^ (-(m : ℝ)) < (2 : ℝ) ^ (Real.logb 2 r) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  rw [Real.rpow_logb (by norm_num) (by norm_num) hr] at hpow
  have heq : ((2 : ℝ)⁻¹) ^ m = (2 : ℝ) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  rwa [heq]

/-- An interval `[a, b)` straddling `dyadicMid p` cannot be contained in either child dyadic
interval `D_{p ++ bit :: rest}`. -/
private theorem not_subset_dyadicInterval_child_of_mid_mem {a b : ℝ} {p : List Bool}
    (hma : a < dyadicMid p) (hmb : dyadicMid p < b) (bit : Bool) (rest : List Bool)
    (hsub : Set.Ico a b ⊆ dyadicInterval (p ++ bit :: rest)) : False := by
  have hI : Set.Ico a b ⊆ dyadicInterval (p ++ [bit]) := by
    refine hsub.trans ?_
    have : p ++ bit :: rest = (p ++ [bit]) ++ rest := by simp
    rw [this]
    exact dyadicInterval_append_subset _ _
  cases bit
  · rw [dyadicInterval_append_false] at hI
    have hm : (dyadicMid p + b) / 2 ∈ Set.Ico a b := ⟨by linarith, by linarith⟩
    linarith [(hI hm).2]
  · rw [dyadicInterval_append_true] at hI
    have hm : (a + dyadicMid p) / 2 ∈ Set.Ico a b := ⟨by linarith, by linarith⟩
    linarith [(hI hm).1]

/-- The unique longest dyadic prefix `p` whose dyadic interval `D_p` contains `[a, b)`. -/
noncomputable def maxDyadicPrefix (a b : ℝ) : List Bool :=
  maxDyadicPrefixAux (Nat.ceil (-Real.logb 2 (b - a)) + 1) [] a b

theorem maxDyadicPrefix_spec {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    let p := maxDyadicPrefix a b
    Set.Ico a b ⊆ dyadicInterval p ∧ a < dyadicMid p ∧ dyadicMid p < b := by
  have hsub0 : Set.Ico a b ⊆ dyadicInterval [] := by
    intro x hx
    simp only [dyadicInterval, dyadicLeft, dyadicLen, List.length_nil, pow_zero, zero_add,
      Set.mem_Ico]
    exact ⟨le_trans ha0 hx.1, lt_of_lt_of_le hx.2 hb1⟩
  have hfuel : ((2 : ℝ)⁻¹) ^ (([] : List Bool).length + (Nat.ceil (-Real.logb 2 (b - a)) + 1)) <
      b - a := by
    simp only [List.length_nil, zero_add]
    exact inv_two_pow_lt_of_ceil_logb (sub_pos.mpr hab) le_rfl
  have h := maxDyadicPrefixAux_spec (Nat.ceil (-Real.logb 2 (b - a)) + 1) [] hab hsub0 hfuel
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- Maximality of `maxDyadicPrefix`: any dyadic string `q` with `[a, b) ⊆ D_q` is a prefix of
`maxDyadicPrefix a b`. -/
theorem prefix_maxDyadicPrefix {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    {q : List Bool} (hq : Set.Ico a b ⊆ dyadicInterval q) :
    q <+: maxDyadicPrefix a b := by
  obtain ⟨hp, hma, hmb⟩ := maxDyadicPrefix_spec ha0 hab hb1
  set p := maxDyadicPrefix a b
  rcases dyadicInterval_prefix_or_disjoint q p with h | h | hdisj
  · exact h
  · obtain ⟨r, rfl⟩ := h
    cases r with
    | nil => simp
    | cons bit rest =>
      exact absurd hq (not_subset_dyadicInterval_child_of_mid_mem hma hmb bit rest)
  · exfalso
    have hmem : a ∈ Set.Ico a b := ⟨le_rfl, hab⟩
    exact Set.disjoint_left.mp hdisj (hq hmem) (hp hmem)

/-- Uniqueness of `maxDyadicPrefix`. -/
theorem maxDyadicPrefix_eq_of_spec {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1)
    {p : List Bool} (hsub : Set.Ico a b ⊆ dyadicInterval p)
    (hma : a < dyadicMid p) (hmb : dyadicMid p < b) :
    maxDyadicPrefix a b = p := by
  have h1 : p <+: maxDyadicPrefix a b := prefix_maxDyadicPrefix ha0 hab hb1 hsub
  obtain ⟨r, hr⟩ := h1
  cases r with
  | nil => simpa using hr.symm
  | cons bit rest =>
    obtain ⟨hp', _, _⟩ := maxDyadicPrefix_spec ha0 hab hb1
    rw [← hr] at hp'
    exact absurd hp' (not_subset_dyadicInterval_child_of_mid_mem hma hmb bit rest)

private noncomputable def centerDepthAux : ℕ → ℕ → ℕ → ℝ → ℕ
  | 0, S, _, _ => S
  | fuel + 1, S, plen, M =>
    if M ≤ ((2 : ℝ)⁻¹) ^ (plen + S + 2) then centerDepthAux fuel (S + 1) plen M
    else S

private theorem centerDepthAux_spec (fuel S plen : ℕ) {M : ℝ}
    (hle : M ≤ ((2 : ℝ)⁻¹) ^ (plen + S + 1))
    (hfuel : ((2 : ℝ)⁻¹) ^ (plen + S + fuel + 1) < M) :
    let S' := centerDepthAux fuel S plen M
    ((2 : ℝ)⁻¹) ^ (plen + S' + 2) < M ∧ M ≤ ((2 : ℝ)⁻¹) ^ (plen + S' + 1) := by
  induction fuel generalizing S with
  | zero =>
    exfalso
    simp only [Nat.add_zero] at hfuel
    linarith
  | succ fuel ih =>
    dsimp only [centerDepthAux]
    split_ifs with h
    · refine ih (S + 1) ?_ ?_
      · simpa [Nat.add_assoc] using h
      · convert hfuel using 2; omega
    · push Not at h
      exact ⟨h, hle⟩

/-- Centering depth `S(a, b)`: largest `S : ℕ` such that `[a, b) ⊆ D_p^(S)`. -/
noncomputable def centerDepth (a b : ℝ) : ℕ :=
  let p := maxDyadicPrefix a b
  let M := max (dyadicMid p - a) (b - dyadicMid p)
  centerDepthAux (Nat.ceil (-Real.logb 2 M) + 1) 0 p.length M

theorem centerDepth_spec {a b : ℝ} (ha0 : 0 ≤ a) (hab : a < b) (hb1 : b ≤ 1) :
    let p := maxDyadicPrefix a b
    let S := centerDepth a b
    let M := max (dyadicMid p - a) (b - dyadicMid p)
    ((2 : ℝ)⁻¹) ^ (p.length + S + 2) < M ∧ M ≤ ((2 : ℝ)⁻¹) ^ (p.length + S + 1) := by
  obtain ⟨hp, hma, hmb⟩ := maxDyadicPrefix_spec ha0 hab hb1
  set p := maxDyadicPrefix a b
  set M := max (dyadicMid p - a) (b - dyadicMid p)
  have hMpos : 0 < M := lt_max_of_lt_left (sub_pos.mpr hma)
  have ha_ge : dyadicLeft p ≤ a := (hp ⟨le_rfl, hab⟩).1
  have hb_le : b ≤ dyadicLeft p + dyadicLen p := by
    by_contra hlt
    push Not at hlt
    have h1 : a < dyadicLeft p + dyadicLen p := (hp ⟨le_rfl, hab⟩).2
    have hm : (dyadicLeft p + dyadicLen p + b) / 2 ∈ Set.Ico a b := ⟨by linarith, by linarith⟩
    linarith [(hp hm).2]
  have hle0 : M ≤ ((2 : ℝ)⁻¹) ^ (p.length + 0 + 1) := by
    simp only [Nat.add_zero, M, max_le_iff, dyadicMid]
    have hlen : dyadicLen p = 2 * ((2 : ℝ)⁻¹) ^ (p.length + 1) := by
      simp only [dyadicLen, pow_succ]; ring
    constructor <;> linarith
  have hfuel : ((2 : ℝ)⁻¹) ^ (p.length + 0 + (Nat.ceil (-Real.logb 2 M) + 1) + 1) < M :=
    inv_two_pow_lt_of_ceil_logb hMpos (by omega)
  exact centerDepthAux_spec (Nat.ceil (-Real.logb 2 M) + 1) 0 p.length hle0 hfuel

theorem subset_dyadicShrunk_iff {a b : ℝ} (_ha0 : 0 ≤ a) (hab : a < b) (_hb1 : b ≤ 1) (S' : ℕ) :
    let p := maxDyadicPrefix a b
    let M := max (dyadicMid p - a) (b - dyadicMid p)
    Set.Ico a b ⊆ dyadicShrunk p S' ↔ M ≤ ((2 : ℝ)⁻¹) ^ (p.length + S' + 1) := by
  dsimp only
  set p := maxDyadicPrefix a b
  set M := max (dyadicMid p - a) (b - dyadicMid p)
  constructor
  · intro hsub
    have ha : dyadicMid p - ((2 : ℝ)⁻¹) ^ (p.length + S' + 1) ≤ a := (hsub ⟨le_rfl, hab⟩).1
    have hb : b ≤ dyadicMid p + ((2 : ℝ)⁻¹) ^ (p.length + S' + 1) := by
      by_contra hlt
      push Not at hlt
      have h1 : a < dyadicMid p + ((2 : ℝ)⁻¹) ^ (p.length + S' + 1) := (hsub ⟨le_rfl, hab⟩).2
      have hm : (dyadicMid p + ((2 : ℝ)⁻¹) ^ (p.length + S' + 1) + b) / 2 ∈ Set.Ico a b :=
        ⟨by linarith, by linarith⟩
      linarith [(hsub hm).2]
    rw [max_le_iff]
    constructor <;> linarith
  · intro hM x hx
    rw [max_le_iff] at hM
    exact ⟨by linarith [hx.1, hM.1], by linarith [hx.2, hM.2]⟩

/-- Shorthand `p_i` for the maximal dyadic prefix of `I_{x_{\le i}}`. -/
@[expose] noncomputable def prefixCode (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : List Bool :=
  maxDyadicPrefix (intervalLeft f (x.take i)) (intervalLeft f (x.take i) + f (x.take i))

/-- Shorthand `S(i)` for the centering depth of `I_{x_{\le i}}`. -/
@[expose] noncomputable def prefixDepth (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : ℕ :=
  centerDepth (intervalLeft f (x.take i)) (intervalLeft f (x.take i) + f (x.take i))

/-- Information content `λ(i) = -log₂ f(x_{\le i})`. -/
@[expose] noncomputable def infoLen (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : ℝ :=
  -Real.logb 2 (f (x.take i))

/-- Compression savings `s(i) = i - λ(i) = i + log₂ f(x_{\le i})`. -/
@[expose] noncomputable def savings (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : ℝ :=
  (i : ℝ) - infoLen f x i

/-- Pending code length sandwich: for every `i`, the pending code length
`|U_{\le i}| = |p_i| + S(i)` satisfies `λ(i) - 2 < |p_i| + S(i) ≤ λ(i)`. -/
theorem pendingLength_mem_Ioc {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (i : ℕ) (hpos : 0 < f (x.take i)) :
    infoLen f x i - 2 < ((prefixCode f x i).length + prefixDepth f x i : ℝ) ∧
      ((prefixCode f x i).length + prefixDepth f x i : ℝ) ≤ infoLen f x i := by
  set a := intervalLeft f (x.take i)
  set b := a + f (x.take i)
  have ha0 : 0 ≤ a := intervalLeft_nonneg hf (x.take i)
  have hab : a < b := by linarith
  have hb1 : b ≤ 1 := intervalLeft_add_le_one hf (x.take i)
  obtain ⟨_, hma, hmb⟩ := maxDyadicPrefix_spec ha0 hab hb1
  obtain ⟨hS_lt, hS_le⟩ := centerDepth_spec ha0 hab hb1
  set p := prefixCode f x i
  set S := prefixDepth f x i
  set M := max (dyadicMid p - a) (b - dyadicMid p)
  have hsum_ab : (dyadicMid p - a) + (b - dyadicMid p) = f (x.take i) := by
    simp only [b]; ring
  have hM_ge : f (x.take i) / 2 ≤ M := by
    have h1 : dyadicMid p - a ≤ M := le_max_left _ _
    have h2 : b - dyadicMid p ≤ M := le_max_right _ _
    linarith
  have hM_lt : M < f (x.take i) := by
    rw [max_lt_iff]
    change a < dyadicMid p at hma
    change dyadicMid p < b at hmb
    dsimp only [b] at hmb
    constructor <;> linarith
  have hpow_le : (2 : ℝ) ^ (-(infoLen f x i + 1)) ≤ (2 : ℝ) ^ (-((p.length + S + 1 : ℕ) : ℝ)) := by
    have h1 : (2 : ℝ) ^ (-(infoLen f x i + 1)) = f (x.take i) / 2 := by
      have : -(infoLen f x i + 1) = Real.logb 2 (f (x.take i)) - 1 := by simp [infoLen]; ring
      rw [this, Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hpos,
        Real.rpow_one]
    have h2 : (2 : ℝ) ^ (-((p.length + S + 1 : ℕ) : ℝ)) = ((2 : ℝ)⁻¹) ^ (p.length + S + 1) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
    rw [h1, h2]
    exact hM_ge.trans hS_le
  have hpow_lt : (2 : ℝ) ^ (-((p.length + S + 2 : ℕ) : ℝ)) < (2 : ℝ) ^ (-(infoLen f x i)) := by
    have h1 : (2 : ℝ) ^ (-(infoLen f x i)) = f (x.take i) := by
      simp only [infoLen, neg_neg]
      exact Real.rpow_logb (by norm_num) (by norm_num) hpos
    have h2 : (2 : ℝ) ^ (-((p.length + S + 2 : ℕ) : ℝ)) = ((2 : ℝ)⁻¹) ^ (p.length + S + 2) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
    rw [h1, h2]
    exact hS_lt.trans hM_lt
  have hle_exp := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow_le
  have hlt_exp := (Real.rpow_lt_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp hpow_lt
  push_cast at hle_exp hlt_exp
  constructor <;> linarith

/-! ### 4. Extension Dichotomy, Resolution, and Termination -/

/-- Shared interval-bounds and inclusion setup for adjacent prefixes `x.take i` and
`x.take (i + 1)`. -/
private theorem adjacent_prefix_interval_setup {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} {i : ℕ} (hpos : 0 < f (x.take (i + 1))) :
    let a := intervalLeft f (x.take i)
    let b := a + f (x.take i)
    let a' := intervalLeft f (x.take (i + 1))
    let b' := a' + f (x.take (i + 1))
    0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ 0 ≤ a' ∧ a' < b' ∧ b' ≤ 1 ∧
      semiInterval f (x.take (i + 1)) ⊆ semiInterval f (x.take i) := by
  have htake_pref : x.take i <+: x.take (i + 1) :=
    List.take_prefix_take_left (l := x) (Nat.le_succ i)
  have hpos_i : 0 < f (x.take i) := lt_of_lt_of_le hpos (semimeasure_anti_prefix hf htake_pref)
  exact ⟨intervalLeft_nonneg hf _, by linarith, intervalLeft_add_le_one hf _,
    intervalLeft_nonneg hf _, by linarith, intervalLeft_add_le_one hf _,
    semiInterval_prefix_subset hf htake_pref⟩

/-- **Prefix Extension Dichotomy**: when appending bit `x[i]` to `x.take i`, either the maximal
containing dyadic prefix stays equal (`p_{i+1} = p_i`), or there is a unique next
bit `σ : Bool` with `I_{x_{\le i+1}} ⊆ D_{p_i || σ}` and
`p_i || σ || (!σ)^{S(i)}` is a prefix of `p_{i+1}` (hence `p_{i+1}` properly extends
`p_i || σ || (!σ)^{S(i)-1}` when `S(i) ≥ 1`, and properly extends `p_i` when `S(i) = 0`). -/
theorem prefix_extend_dichotomy {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} {i : ℕ} (hpos : 0 < f (x.take (i + 1))) :
    prefixCode f x (i + 1) = prefixCode f x i ∨
      ∃! σ : Bool,
        semiInterval f (x.take (i + 1)) ⊆ dyadicInterval (prefixCode f x i ++ [σ]) ∧
        (prefixCode f x i ++ [σ] ++ List.replicate (prefixDepth f x i) (!σ)) <+:
          prefixCode f x (i + 1) := by
  obtain ⟨ha0, hab, hb1, ha0', hab', hb1', hI_sub⟩ := adjacent_prefix_interval_setup hf hpos
  set a' := intervalLeft f (x.take (i + 1))
  set b' := a' + f (x.take (i + 1))
  set p := prefixCode f x i
  set p' := prefixCode f x (i + 1)
  set S := prefixDepth f x i
  obtain ⟨hp_sub, _, _⟩ := maxDyadicPrefix_spec ha0 hab hb1
  have hp_pref_p' : p <+: p' := prefix_maxDyadicPrefix ha0' hab' hb1' (hI_sub.trans hp_sub)
  by_cases heq : p' = p
  · exact Or.inl heq
  · right
    obtain ⟨r, hr⟩ := hp_pref_p'
    cases r with
    | nil => exact absurd (by simpa using hr.symm) heq
    | cons σ rest =>
      have hI'_sub_σ : semiInterval f (x.take (i + 1)) ⊆ dyadicInterval (p ++ [σ]) := by
        obtain ⟨hp'_sub, _, _⟩ := maxDyadicPrefix_spec ha0' hab' hb1'
        refine hp'_sub.trans ?_
        change dyadicInterval p' ⊆ _
        rw [← hr]
        have : p ++ σ :: rest = (p ++ [σ]) ++ rest := by simp
        rw [this]
        exact dyadicInterval_append_subset _ _
      have hI_shrunk : semiInterval f (x.take i) ⊆ dyadicShrunk p S :=
        (subset_dyadicShrunk_iff ha0 hab hb1 S).mpr (centerDepth_spec ha0 hab hb1).2
      have hI'_shrunk : semiInterval f (x.take (i + 1)) ⊆ dyadicShrunk p S :=
        hI_sub.trans hI_shrunk
      have hchain : semiInterval f (x.take (i + 1)) ⊆
          dyadicInterval (p ++ [σ] ++ List.replicate S (!σ)) := by
        cases σ
        · have hc := dyadicInterval_midpoint_chain_left p (k := S + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hc
          rw [Bool.not_false, hc]
          rw [dyadicInterval_append_false] at hI'_sub_σ
          intro y hy
          exact ⟨(hI'_shrunk hy).1, (hI'_sub_σ hy).2⟩
        · have hc := dyadicInterval_midpoint_chain_right p (k := S + 1) (by omega)
          simp only [Nat.add_sub_cancel] at hc
          rw [Bool.not_true, hc]
          rw [dyadicInterval_append_true] at hI'_sub_σ
          intro y hy
          exact ⟨(hI'_sub_σ hy).1, (hI'_shrunk hy).2⟩
      have hpref_chain : (p ++ [σ] ++ List.replicate S (!σ)) <+: p' :=
        prefix_maxDyadicPrefix ha0' hab' hb1' hchain
      refine ⟨σ, ⟨hI'_sub_σ, hpref_chain⟩, ?_⟩
      rintro τ ⟨hI'_sub_τ, _⟩
      by_contra hne
      have hdisj := dyadicInterval_disjoint_of_ne_bit p [] [] hne
      have hmem : a' ∈ semiInterval f (x.take (i + 1)) := ⟨le_rfl, hab'⟩
      exact Set.disjoint_left.mp hdisj (hI'_sub_τ hmem) (hI'_sub_σ hmem)

/-- Heavier-side termination bit `σ_final`: `true` iff `β ≥ α`, else `false`. -/
@[expose] noncomputable def finalBit (f : List Bool → ℝ) (x : List Bool) : Bool :=
  let a := intervalLeft f x
  let b := a + f x
  let μ := dyadicMid (maxDyadicPrefix a b)
  decide (b - μ ≥ μ - a)

/-- Final arithmetic code `A(x) = p_t || σ || (!σ)^{S(t)+1}`. -/
@[expose] noncomputable def arithCode (f : List Bool → ℝ) (x : List Bool) : List Bool :=
  let t := x.length
  let p := prefixCode f x t
  let S := prefixDepth f x t
  let σ := finalBit f x
  p ++ [σ] ++ List.replicate (S + 1) (!σ)

/-- Termination block containment: `D_{A(x)} ⊆ I_x` and
`|A(x)| = |p_t| + S(t) + 2`. -/
theorem finalBlock_spec {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) :
    dyadicInterval (arithCode f x) ⊆ semiInterval f x ∧
      (arithCode f x).length = (prefixCode f x x.length).length + prefixDepth f x x.length + 2 := by
  set a := intervalLeft f x
  set b := a + f x
  have ha0 : 0 ≤ a := intervalLeft_nonneg hf x
  have hab : a < b := by linarith
  have hb1 : b ≤ 1 := intervalLeft_add_le_one hf x
  have htake : x.take x.length = x := List.take_length
  set p := maxDyadicPrefix a b
  set S := centerDepth a b
  have hp_eq : prefixCode f x x.length = p := by simp [prefixCode, htake, p, a, b]
  have hS_eq : prefixDepth f x x.length = S := by simp [prefixDepth, htake, S, a, b]
  obtain ⟨_, hma, hmb⟩ := maxDyadicPrefix_spec ha0 hab hb1
  obtain ⟨hS_lt, _⟩ := centerDepth_spec ha0 hab hb1
  set α := dyadicMid p - a
  set β := b - dyadicMid p
  have hlen : (arithCode f x).length = (prefixCode f x x.length).length +
      prefixDepth f x x.length + 2 := by
    simp only [arithCode, List.length_append, List.length_singleton, List.length_replicate]
    omega
  refine ⟨?_, hlen⟩
  simp only [arithCode, hp_eq, hS_eq, finalBit]
  by_cases hba : β ≥ α
  · have hdec : decide (b - dyadicMid p ≥ dyadicMid p - a) = true := decide_eq_true hba
    rw [hdec, Bool.not_true]
    have hc := dyadicInterval_midpoint_chain_right p (k := S + 2) (by omega)
    have h21 : S + 2 - 1 = S + 1 := by omega
    rw [h21] at hc
    rw [hc]
    have hM : max α β = β := max_eq_right hba
    rw [hM] at hS_lt
    have hlen_add : p.length + (S + 2) = p.length + S + 2 := by omega
    intro y hy
    rw [hlen_add] at hy
    change a < dyadicMid p at hma
    change ((2 : ℝ)⁻¹) ^ (p.length + S + 2) < b - dyadicMid p at hS_lt
    exact ⟨by linarith [hy.1, hma], by linarith [hy.2, hS_lt]⟩
  · have hdec : decide (b - dyadicMid p ≥ dyadicMid p - a) = false := decide_eq_false hba
    rw [hdec, Bool.not_false]
    have hc := dyadicInterval_midpoint_chain_left p (k := S + 2) (by omega)
    have h21 : S + 2 - 1 = S + 1 := by omega
    rw [h21] at hc
    rw [hc]
    push Not at hba
    have hM : max α β = α := max_eq_left hba.le
    rw [hM] at hS_lt
    have hlen_add : p.length + (S + 2) = p.length + S + 2 := by omega
    intro y hy
    rw [hlen_add] at hy
    change dyadicMid p < b at hmb
    change ((2 : ℝ)⁻¹) ^ (p.length + S + 2) < dyadicMid p - a at hS_lt
    exact ⟨by linarith [hy.1, hS_lt], by linarith [hy.2, hmb]⟩

/-- First index `j` with `i < j ≤ x.length` where `p_j ≠ p_i`, if one exists. -/
private noncomputable def nextJumpIndex (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : Option ℕ :=
  ((List.range (x.length + 1)).filter fun j =>
    decide (i < j) && decide (prefixCode f x j ≠ prefixCode f x i)).head?

/-- The resolving bit `σ_i` of the pending block is the first
extension bit of `p_j` past `p_i` at the least `j > i` with `p_j ≠ p_i`, or `finalBit f x`
if `p_j = p_i` for all `i ≤ j ≤ |x|`. -/
noncomputable def resolvingBit (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : Bool :=
  match nextJumpIndex f x i with
  | some j => (prefixCode f x j).getD (prefixCode f x i).length false
  | none => finalBit f x

/-- Resolved prefix `A_{\le i}`: `p_i` if `S(i) = 0`, else `p_i || σ_i || (!σ_i)^{S(i) - 1}`. -/
@[expose] noncomputable def resolvedPrefix (f : List Bool → ℝ) (x : List Bool) (i : ℕ) :
    List Bool :=
  let p := prefixCode f x i
  let S := prefixDepth f x i
  if S = 0 then p
  else
    let σ := resolvingBit f x i
    p ++ [σ] ++ List.replicate (S - 1) (!σ)

theorem resolvingBit_length (f : List Bool → ℝ) (x : List Bool) :
    resolvingBit f x x.length = finalBit f x := by
  have hnj : nextJumpIndex f x x.length = none := by
    unfold nextJumpIndex
    have hempty : ((List.range (x.length + 1)).filter fun j =>
        decide (x.length < j) && decide (prefixCode f x j ≠ prefixCode f x x.length)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro j hj
      rw [List.mem_range] at hj
      simp [show ¬ x.length < j by omega]
    rw [hempty]; rfl
  unfold resolvingBit; rw [hnj]

theorem resolvedPrefix_length (f : List Bool → ℝ) (x : List Bool) (i : ℕ) :
    (resolvedPrefix f x i).length = (prefixCode f x i).length + prefixDepth f x i := by
  unfold resolvedPrefix
  dsimp only
  split_ifs with h
  · simp [h]
  · simp only [List.length_append, List.length_singleton, List.length_replicate]
    omega

theorem prefixDepth_mono_of_prefixCode_eq {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} {i : ℕ} (hpos : 0 < f (x.take (i + 1)))
    (heq : prefixCode f x (i + 1) = prefixCode f x i) :
    prefixDepth f x i ≤ prefixDepth f x (i + 1) := by
  obtain ⟨ha0, hab, hb1, ha0', hab', hb1', hI_sub⟩ := adjacent_prefix_interval_setup hf hpos
  set a' := intervalLeft f (x.take (i + 1))
  set b' := a' + f (x.take (i + 1))
  have hshr : semiInterval f (x.take i) ⊆ dyadicShrunk (prefixCode f x i) (prefixDepth f x i) :=
    (subset_dyadicShrunk_iff ha0 hab hb1 _).mpr (centerDepth_spec ha0 hab hb1).2
  have hshr' : semiInterval f (x.take (i + 1)) ⊆
      dyadicShrunk (prefixCode f x (i + 1)) (prefixDepth f x i) := by
    rw [heq]
    exact hI_sub.trans hshr
  have hM' := (subset_dyadicShrunk_iff ha0' hab' hb1' (prefixDepth f x i)).mp hshr'
  have hS'_lt := (centerDepth_spec ha0' hab' hb1').1
  change max (dyadicMid (prefixCode f x (i + 1)) - a') (b' - dyadicMid (prefixCode f x (i + 1))) ≤
      ((2 : ℝ)⁻¹) ^ ((prefixCode f x (i + 1)).length + prefixDepth f x i + 1) at hM'
  change ((2 : ℝ)⁻¹) ^ ((prefixCode f x (i + 1)).length + prefixDepth f x (i + 1) + 2) <
      max (dyadicMid (prefixCode f x (i + 1)) - a')
        (b' - dyadicMid (prefixCode f x (i + 1))) at hS'_lt
  by_contra hlt
  push Not at hlt
  have hpow : ((2 : ℝ)⁻¹) ^ ((prefixCode f x (i + 1)).length + prefixDepth f x i + 1) ≤
      ((2 : ℝ)⁻¹) ^ ((prefixCode f x (i + 1)).length + prefixDepth f x (i + 1) + 2) := by
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith

private theorem nextJumpIndex_eq_of_prefixCode_eq {f : List Bool → ℝ} {x : List Bool} {i : ℕ}
    (heq : prefixCode f x (i + 1) = prefixCode f x i) :
    nextJumpIndex f x (i + 1) = nextJumpIndex f x i := by
  unfold nextJumpIndex
  congr 1
  refine List.filter_congr fun j _ => ?_
  rw [heq]
  by_cases hj : j = i + 1
  · subst hj; simp [heq]
  · have hiff : i + 1 < j ↔ i < j := by omega
    simp [hiff]

/-- Monotonicity of centering depth: when `p_{i+1} = p_i`, the centering depth
increases and the resolving bit is unchanged. -/
theorem resolvingBit_eq_of_prefixCode_eq {f : List Bool → ℝ} {x : List Bool} {i : ℕ}
    (heq : prefixCode f x (i + 1) = prefixCode f x i) :
    resolvingBit f x (i + 1) = resolvingBit f x i := by
  unfold resolvingBit
  rw [nextJumpIndex_eq_of_prefixCode_eq heq, heq]

/-- When `p_{i+1} ≠ p_i` (with `i < |x|`), the resolving bit at `i` is the first bit of `p_{i+1}`
past `p_i`. -/
theorem resolvingBit_eq_getD_of_prefixCode_ne {f : List Bool → ℝ} {x : List Bool} {i : ℕ}
    (hi : i < x.length) (hne : prefixCode f x (i + 1) ≠ prefixCode f x i) :
    resolvingBit f x i = (prefixCode f x (i + 1)).getD (prefixCode f x i).length false := by
  have hmem : i + 1 ∈ (List.range (x.length + 1)).filter fun j =>
      decide (i < j) && decide (prefixCode f x j ≠ prefixCode f x i) := by
    simp [List.mem_filter, List.mem_range, hne]; omega
  have hhead : nextJumpIndex f x i = some (i + 1) := by
    unfold nextJumpIndex
    set L := (List.range (x.length + 1)).filter fun j =>
      decide (i < j) && decide (prefixCode f x j ≠ prefixCode f x i)
    cases hL : L with
    | nil =>
      rw [hL] at hmem
      simp at hmem
    | cons a as =>
      simp only [List.head?_cons, Option.some.injEq]
      have ha_mem : a ∈ L := by rw [hL]; simp
      have ha_gt : i < a := by
        simp only [L, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at ha_mem
        exact ha_mem.2.1
      have hsorted : L.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
      rw [hL, List.pairwise_cons] at hsorted
      have ha_le : a ≤ i + 1 := by
        rw [hL, List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · exact le_rfl
        · exact (hsorted.1 (i + 1) hmem').le
      omega
  unfold resolvingBit
  rw [hhead]

/-- Prefix monotonicity: `A_{\le i}` is a prefix of `A_{\le i+1}` for
every `i < |x|`. -/
theorem resolvedPrefix_prefix_succ {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} {i : ℕ} (hi : i < x.length) (hpos : 0 < f x) :
    resolvedPrefix f x i <+: resolvedPrefix f x (i + 1) := by
  have hpos_succ : 0 < f (x.take (i + 1)) :=
    lt_of_lt_of_le hpos (semimeasure_anti_prefix hf (List.take_prefix _ _))
  rcases prefix_extend_dichotomy hf hpos_succ with heq | ⟨σ, ⟨_, hchain⟩, huniq⟩
  · have hS := prefixDepth_mono_of_prefixCode_eq hf hpos_succ heq
    have hσ := resolvingBit_eq_of_prefixCode_eq heq
    unfold resolvedPrefix
    dsimp only
    rw [heq, hσ]
    split_ifs with h1 h2
    · exact List.prefix_refl _
    · simp only [List.append_assoc]; exact List.prefix_append _ _
    · omega
    · refine ⟨List.replicate ((prefixDepth f x (i + 1) - 1) - (prefixDepth f x i - 1))
        (!resolvingBit f x i), ?_⟩
      rw [List.append_assoc (prefixCode f x i ++ [resolvingBit f x i]), ← List.replicate_add]
      congr 2; omega
  · have hne : prefixCode f x (i + 1) ≠ prefixCode f x i := by
      intro h
      have hlen := List.IsPrefix.length_le hchain
      rw [h] at hlen
      simp only [List.length_append, List.length_singleton, List.length_replicate] at hlen
      omega
    have hres : resolvingBit f x i = σ := by
      rw [resolvingBit_eq_getD_of_prefixCode_ne hi hne]
      obtain ⟨r, hr⟩ := hchain
      rw [← hr, List.append_assoc]
      have hget : (prefixCode f x i ++ ([σ] ++ (List.replicate (prefixDepth f x i) (!σ) ++ r))).getD
          (prefixCode f x i).length false = σ := by
        simp [List.getD_eq_getElem?_getD]
      rwa [← List.append_assoc] at hget
    have hA_pref_p' : resolvedPrefix f x i <+: prefixCode f x (i + 1) := by
      unfold resolvedPrefix
      dsimp only
      split_ifs with h0
      · exact (List.prefix_append _ _).trans ((List.prefix_append _ _).trans hchain)
      · rw [hres]
        have hrep : (prefixCode f x i ++ [σ] ++ List.replicate (prefixDepth f x i - 1) (!σ)) <+:
            (prefixCode f x i ++ [σ] ++ List.replicate (prefixDepth f x i) (!σ)) := by
          refine ⟨[!σ], ?_⟩
          rw [List.append_assoc (prefixCode f x i ++ [σ]),
            show [!σ] = List.replicate 1 (!σ) from rfl, ← List.replicate_add]
          congr 2; omega
        exact hrep.trans hchain
    have hp'_pref_A' : prefixCode f x (i + 1) <+: resolvedPrefix f x (i + 1) := by
      unfold resolvedPrefix
      dsimp only
      split_ifs
      · exact List.prefix_refl _
      · simp only [List.append_assoc]; exact List.prefix_append _ _
    exact hA_pref_p'.trans hp'_pref_A'

/-- `A_{\le |x|}` is a prefix of the final code `A(x)`, differing by exactly 2 bits `A_f`. -/
theorem resolvedPrefix_length_prefix_arithCode (f : List Bool → ℝ) (x : List Bool) :
    resolvedPrefix f x x.length <+: arithCode f x := by
  have hres : resolvingBit f x x.length = finalBit f x := resolvingBit_length f x
  unfold resolvedPrefix arithCode
  dsimp only
  rw [hres]
  split_ifs with h0
  · simp only [List.append_assoc]; exact List.prefix_append _ _
  · refine ⟨List.replicate 2 (!finalBit f x), ?_⟩
    rw [List.append_assoc (prefixCode f x x.length ++ [finalBit f x]), ← List.replicate_add]
    congr 2; omega

/-- Transitive prefix property: `A_{\le i}` is a prefix of `A(x)` for every `i ≤ |x|`. -/
theorem resolvedPrefix_prefix_arithCode {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) {i : ℕ} (hi : i ≤ x.length) :
    resolvedPrefix f x i <+: arithCode f x := by
  have hchain : ∀ k, i + k ≤ x.length → resolvedPrefix f x i <+: resolvedPrefix f x (i + k) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      exact (ih (by omega)).trans (resolvedPrefix_prefix_succ hf (by omega) hpos)
  have h1 := hchain (x.length - i) (by omega)
  rw [show i + (x.length - i) = x.length by omega] at h1
  exact h1.trans (resolvedPrefix_length_prefix_arithCode f x)

/-- Emitted suffix `A_{i+1..t} || A_f` of `A(x)` after the resolved prefix `A_{\le i}`. -/
@[expose] noncomputable def codeSuffix (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : List Bool :=
  (arithCode f x).drop (resolvedPrefix f x i).length

/-- Block emitted at step `i` (`1 ≤ i ≤ t`): `A_i = A_{\le i} - A_{\le i-1}`. -/
@[expose] noncomputable def blockEmit (f : List Bool → ℝ) (x : List Bool) (i : ℕ) : List Bool :=
  (resolvedPrefix f x i).drop (resolvedPrefix f x (i - 1)).length

/-- Final 2-bit termination block `A_f = A(x) - A_{\le t}`. -/
@[expose] noncomputable def finalEmit (f : List Bool → ℝ) (x : List Bool) : List Bool :=
  codeSuffix f x x.length

theorem finalEmit_length (f : List Bool → ℝ) (x : List Bool) :
    (finalEmit f x).length = 2 := by
  simp only [finalEmit, codeSuffix, List.length_drop, resolvedPrefix_length, arithCode,
    List.length_append, List.length_singleton, List.length_replicate]
  omega

theorem resolvedPrefix_append_codeSuffix {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) {i : ℕ} (hi : i ≤ x.length) :
    resolvedPrefix f x i ++ codeSuffix f x i = arithCode f x := by
  obtain ⟨r, hr⟩ := resolvedPrefix_prefix_arithCode hf hpos hi
  unfold codeSuffix
  rw [← hr, List.drop_left]

theorem blockEmit_append_codeSuffix {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) {i : ℕ} (hi1 : 1 ≤ i) (hit : i ≤ x.length) :
    blockEmit f x i ++ codeSuffix f x i = codeSuffix f x (i - 1) := by
  have h1 := resolvedPrefix_prefix_succ hf (i := i - 1) (by omega) hpos
  rw [show i - 1 + 1 = i by omega] at h1
  obtain ⟨r1, hr1⟩ := h1
  obtain ⟨r2, hr2⟩ := resolvedPrefix_prefix_arithCode hf hpos hit
  have hblock : blockEmit f x i = r1 := by
    unfold blockEmit
    rw [← hr1, List.drop_left]
  have hsuf_i : codeSuffix f x i = r2 := by
    unfold codeSuffix
    rw [← hr2, List.drop_left]
  have hsuf_prev : codeSuffix f x (i - 1) = r1 ++ r2 := by
    unfold codeSuffix
    rw [← hr2, ← hr1, List.append_assoc, List.drop_left]
  rw [hblock, hsuf_i, hsuf_prev]

/-! ### 5. Final Compression Records -/

/-- A string `x` has a **final compression record (FCR)** with respect to `f` if
`s(|x|) ≥ s(i)` for every `0 ≤ i ≤ |x|`. -/
@[expose] def HasFCR (f : List Bool → ℝ) (x : List Bool) : Prop :=
  ∀ i ≤ x.length, savings f x i ≤ savings f x x.length

/-- Suffix length bound under a final compression record: if `x` has an FCR and `f(x) > 0`, then
for every `0 ≤ i ≤ |x|`, the suffix `A_{i+1..t} || A_f` has length at most `|x| - i + 4`
(in fact strictly less than `|x| - i + 4`). -/
theorem suffix_length_le_of_hasFCR {f : List Bool → ℝ} (hf : IsSemimeasure f)
    {x : List Bool} (hpos : 0 < f x) (hfcr : HasFCR f x) {i : ℕ} (hi : i ≤ x.length) :
    (codeSuffix f x i).length ≤ x.length - i + 4 := by
  have hpos_i : 0 < f (x.take i) :=
    lt_of_lt_of_le hpos (semimeasure_anti_prefix hf (List.take_prefix i x))
  have hlen_t := (pendingLength_mem_Ioc hf x.length (by rwa [List.take_length])).2
  have hlen_i := (pendingLength_mem_Ioc hf i hpos_i).1
  have hpref := resolvedPrefix_prefix_arithCode hf hpos hi
  have hsub_len : (codeSuffix f x i).length =
      (arithCode f x).length - (resolvedPrefix f x i).length := List.length_drop
  have hA_len : (arithCode f x).length =
      (prefixCode f x x.length).length + prefixDepth f x x.length + 2 :=
    (finalBlock_spec hf hpos).2
  have hAi_len : (resolvedPrefix f x i).length =
      (prefixCode f x i).length + prefixDepth f x i := resolvedPrefix_length f x i
  have hle_le : (resolvedPrefix f x i).length ≤ (arithCode f x).length := hpref.length_le
  have hsav : savings f x i ≤ savings f x x.length := hfcr i hi
  simp only [savings] at hsav
  have hreal : ((codeSuffix f x i).length : ℝ) < ((x.length - i + 4 : ℕ) : ℝ) := by
    rw [hsub_len, Nat.cast_sub hle_le, hA_len, hAi_len]
    push_cast
    rw [Nat.cast_sub hi]
    linarith
  exact_mod_cast hreal.le


end Cslib.Catalytic
