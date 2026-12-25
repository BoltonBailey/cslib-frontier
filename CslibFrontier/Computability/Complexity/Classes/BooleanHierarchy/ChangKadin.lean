/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.BooleanHierarchy.Kadin
public import CslibFrontier.Computability.Complexity.Classes.PH.Delta
public import CslibFrontier.Computability.Complexity.Problems.QuantifiedSAT.Oracle
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Reduction.Word
import CslibFrontier.Tactic.PolyTime

/-!
# Deeper polynomial-hierarchy collapses from a Boolean-hierarchy collapse

If the Boolean hierarchy over `NP` collapses at any finite level `k`
(`coBH encBits k ⊆ BH encBits k`, equivalently `BH encBits (k + 1) = BH encBits k`), then the
polynomial hierarchy collapses deeper than `Σ₃ᴾ`: it collapses into the finite difference hierarchy
over `Σ₂ᴾ` (`Cslib.Complexity.PH_eq_differenceHierarchy_SigmaP_two_of_coBH_subset_BH`), hence into
the Boolean closure of `Σ₂ᴾ`
(`Cslib.Complexity.PH_eq_iUnion_differenceHierarchy_SigmaP_two_of_coBH_subset_BH`), into
`Θ₃ᴾ = P^{Σ₂ᴾ[O(log n)]} = P^{NP^{NP}[O(log n)]}` (in fact with at most `2 * k - 1` queries to a
`Σ₂ᴾ`-complete oracle), and into `Δ₃ᴾ = P^{Σ₂ᴾ} = P^{NP^{NP}}`
(`Cslib.Complexity.PH_eq_ThetaP_three_of_coBH_subset_BH`,
`Cslib.Complexity.PH_eq_DeltaP_three_of_coBH_subset_BH`).

Kadin's 1988 erratum [Kadin][Kadin1991] withdrew his original `P^{NP^{NP}[O(log n)]}` derivation
because the sparse oracle constructed by his advice argument need not lie in `Σ₂ᴾ`. The deeper
collapse into `P^{NP^{NP}[O(log n)]} ⊆ Δ₃ᴾ` holds instead via the hard-sequence technique of
[Chang and Kadin][ChangKadin1996] and the Boolean-closure collapse over `Σ₂ᴾ` of Wagner (surveyed
in [Hemaspaandra, Hemaspaandra and Hempel][HemaspaandraHemaspaandraHempel1999]).

## Proof overview

1. **Deterministic and logarithmic-query levels (`DeltaP`, `ThetaP`):**
   `CslibFrontier.Computability.Complexity.Classes.PH.Delta` defines `DeltaP` and `ThetaP` and
   shows that every `m`-level nested difference over `Σ₂ᴾ` is decided with `m` queries to the
   `Σ₂ᴾ`-complete bit-string oracle `encQBF '' SigmaSAT 2`
   (`Cslib.Complexity.SigmaPComplete.differenceHierarchy_SigmaP_subset_PWithOracleQueries`),
   giving `⋃ m, differenceHierarchy (SigmaP 2 enc) m ⊆ ThetaP 3 enc ⊆ DeltaP 3 enc ⊆ PH enc`.

2. **Alternating `BH` form and `Π₁`-checkable hard sequences:**
   Unpacking a `BH k` language into a decreasing chain of `k` `NP` sets and reversing the chain
   expresses it as an alternating union/difference of `k` `NP` sets `F 0, …, F (k - 1)`. For a
   target `A ∈ Σ₃ᴾ` of the form `a ∈ A ↔ ∃ u₁, ∀ u₂, (a, u₁ ++ u₂) ∈ E` with `E ∈ NP` and word
   length `m = p₁ + p₂`, the alternating `k`-tuple chain over `E` lies in `BH k`, so under
   `coBH k ⊆ BH k` its complement has such an alternating `NP` representation `F 0, …, F (k - 1)`.

   A `j`-hard prefix `s` of `j` words of length `m |enc a|` requires, for every `i < j`, that its
   `i`-th block `x` satisfy `(a, x) ∉ E` and that every extension `ys` of `k - 1 - i` words after
   the first `i + 1` blocks of `s` avoid `F i`. Because `E` and every `F i` lie in `NP`,
   `j`-hardness is in `Π₁ᴾ` (`coNP`), not `Π₂ᴾ`. Consequently, for every `j < k`, both "a `j`-hard
   prefix exists" (`H j`) and "there exist a `j`-hard prefix `s` and `u₁` such that no `(u₂, ys)`
   of length `p₂ + (k - 1 - j) * m` hits `F j`" (`S j`) lie in `Σ₂ᴾ`. No `k`-hard prefix can
   exist, and at the largest `j < k` with `a ∈ H j`, `a ∈ A ↔ a ∈ S j`, while `A ∩ H j ⊆ S j`
   unconditionally. Telescoping the chain places `A` in
   `differenceHierarchy (SigmaP 2 enc) (2 * k - 1)`.

## Main results

* `Cslib.Complexity.SigmaP_three_subset_differenceHierarchy_SigmaP_two_of_coBH_subset_BH`:
  `coBH k ⊆ BH k → Σ₃ᴾ ⊆ differenceHierarchy (SigmaP 2) (2 * k - 1)`.
* `Cslib.Complexity.PH_eq_differenceHierarchy_SigmaP_two_of_coBH_subset_BH`,
  `Cslib.Complexity.PH_eq_iUnion_differenceHierarchy_SigmaP_two_of_coBH_subset_BH`,
  `Cslib.Complexity.PH_subset_PWithOracleQueries_SigmaSAT_two_of_coBH_subset_BH`,
  `Cslib.Complexity.PH_eq_ThetaP_three_of_coBH_subset_BH`,
  `Cslib.Complexity.PH_eq_DeltaP_three_of_coBH_subset_BH`,
  `Cslib.Complexity.PH_eq_ThetaP_three_of_BH_succ_eq`,
  `Cslib.Complexity.PH_eq_ThetaP_three_of_DP_eq_coDP`,
  `Cslib.Complexity.DPComplete.PH_eq_ThetaP_three_of_mem_coDP`,
  `Cslib.Complexity.PH_eq_ThetaP_three_of_SATUNSAT_mem_coDP`: deeper collapses of `PH` from
  `coBH encBits k ⊆ BH encBits k`, together with corollaries from `BH (k + 1) = BH k`,
  `DP = coDP`, and `SATUNSAT ∈ coDP`.

## References

* [R. Chang and J. Kadin, *The Boolean Hierarchy and the Polynomial Hierarchy: A Closer
  Connection*][ChangKadin1996]
* [E. Hemaspaandra, L. A. Hemaspaandra and H. Hempel, *What's Up with Downward Collapse: Using
  the Easy-Hard Technique to Link Boolean and Polynomial Hierarchy
  Collapses*][HemaspaandraHemaspaandraHempel1999]
* [J. Kadin, *Erratum: The Polynomial Time Hierarchy Collapses if the Boolean Hierarchy
  Collapses*][Kadin1991]
* [K. W. Wagner, *Bounded Query Classes*][Wagner1990]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime Polynomial

variable {α β : Type} {enc : α ↪ List Bool}

/-! ### Alternating union/difference normal form for `BH` -/

/-- Nested difference `G 0 \ (G 1 \ (… \ (G (r - 1) \ X)…))`. -/
private def nestedDiffWith {γ : Type*} : ℕ → (ℕ → Set γ) → Set γ → Set γ
  | 0, _, X => X
  | r + 1, G, X => G 0 \ nestedDiffWith r (fun i => G (i + 1)) X

/-- Alternating union/difference evaluation of `r` sets `F 0, …, F (r - 1)`, peeling `F 0` at the
outermost layer. -/
private def altEval {γ : Type*} : ℕ → (ℕ → Set γ) → Set γ
  | 0, _ => ∅
  | r + 1, F =>
    if Even r then altEval r (fun i => F (i + 1)) ∪ F 0
    else altEval r (fun i => F (i + 1)) \ F 0

private theorem nestedDiffWith_eq_alt {γ : Type*} :
    ∀ (r : ℕ) (G : ℕ → Set γ) (X : Set γ), (∀ i < r, X ⊆ G i) →
      nestedDiffWith r G X =
        if Even r then nestedDiffWith r G ∅ ∪ X else nestedDiffWith r G ∅ \ X
  | 0, _, X, _ => by simp [nestedDiffWith]
  | r + 1, G, X, hX => by
    have ih := nestedDiffWith_eq_alt r (fun i => G (i + 1)) X
      fun i hi => hX (i + 1) (Nat.succ_lt_succ hi)
    simp only [nestedDiffWith, ih, Nat.even_add_one]
    by_cases hr : Even r
    · simp only [hr, ↓reduceIte, not_true_eq_false]
      ext x; simp; tauto
    · simp only [hr, ↓reduceIte, not_false_eq_true]
      ext x
      have hx0 : x ∈ X → x ∈ G 0 := fun hx => hX 0 (Nat.zero_lt_succ r) hx
      simp only [Set.mem_sdiff, Set.mem_union]
      tauto

private theorem nestedDiffWith_succ_empty {γ : Type*} :
    ∀ (r : ℕ) (G : ℕ → Set γ), nestedDiffWith (r + 1) G ∅ = nestedDiffWith r G (G r)
  | 0, _ => by simp [nestedDiffWith]
  | r + 1, G => by
    change G 0 \ nestedDiffWith (r + 1) (fun i => G (i + 1)) ∅ =
      G 0 \ nestedDiffWith r (fun i => G (i + 1)) (G (r + 1))
    rw [nestedDiffWith_succ_empty r (fun i => G (i + 1))]

private theorem nestedDiff_eq_altEval {γ : Type*} :
    ∀ (r : ℕ) (G : ℕ → Set γ), (∀ i j, i ≤ j → j < r → G j ⊆ G i) →
      nestedDiffWith r G ∅ = altEval r (fun i => G (r - 1 - i))
  | 0, _, _ => rfl
  | r + 1, G, hmono => by
    rw [nestedDiffWith_succ_empty, nestedDiffWith_eq_alt r G (G r)
      (fun i hi => hmono i r hi.le (Nat.lt_succ_self r))]
    have ih := nestedDiff_eq_altEval r G fun i j hij hj =>
      hmono i j hij (hj.trans (Nat.lt_succ_self r))
    have hshift : (fun i => G (r - 1 - i)) = (fun i => G (r - (i + 1))) := by
      funext i; congr 1; omega
    simp only [altEval, Nat.add_sub_cancel, Nat.sub_zero, ← hshift, ih]

private theorem exists_nestedDiff_of_mem_BH {γ : Type} {encγ : γ ↪ List Bool} :
    ∀ {r : ℕ} {U D : Set γ}, U ∈ NP encγ → D ∈ BH encγ r → D ⊆ U →
      ∃ G : ℕ → Set γ, (∀ i < r, G i ∈ NP encγ) ∧ (∀ i < r, G i ⊆ U) ∧
        (∀ i j, i ≤ j → j < r → G j ⊆ G i) ∧ D = nestedDiffWith r G ∅
  | 0, _, D, _, hD, _ => by
    obtain rfl : D = ∅ := hD
    exact ⟨fun _ => ∅, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ _ h => (Nat.not_lt_zero _ h).elim, rfl⟩
  | r + 1, U, D, hU, ⟨B', hB', D', hD', hEq⟩, hDU => by
    let B := B' ∩ U
    have hB : B ∈ NP encγ := inter_mem_NP hB' hU
    have hD₁ : D' ∩ B ∈ BH encγ r := inter_mem_BH_of_mem_NP hD' hB
    obtain ⟨G', hG'NP, hG'B, hG'mono, hD₁eq⟩ :=
      exists_nestedDiff_of_mem_BH hB hD₁ Set.inter_subset_right
    refine ⟨fun i => match i with | 0 => B | j + 1 => G' j, ?_, ?_, ?_, ?_⟩
    · rintro (_ | j) hj
      · exact hB
      · exact hG'NP j (Nat.lt_of_succ_lt_succ hj)
    · rintro (_ | j) hj
      · exact Set.inter_subset_right
      · exact (hG'B j (Nat.lt_of_succ_lt_succ hj)).trans Set.inter_subset_right
    · rintro (_ | i) (_ | j) hij hj
      · exact subset_rfl
      · exact hG'B j (Nat.lt_of_succ_lt_succ hj)
      · omega
      · exact hG'mono i j (Nat.le_of_succ_le_succ hij) (Nat.lt_of_succ_lt_succ hj)
    · rw [nestedDiffWith, ← hD₁eq, hEq]
      ext x
      have hxU : x ∈ B' \ D' → x ∈ U := fun h => hDU (hEq ▸ h)
      simp only [B, Set.mem_sdiff, Set.mem_inter_iff] at hxU ⊢
      tauto

private theorem exists_altEval_of_mem_BH {γ : Type} {encγ : γ ↪ List Bool} {k : ℕ}
    {D : Set γ} (hD : D ∈ BH encγ k) :
    ∃ F : ℕ → Set γ, (∀ i < k, F i ∈ NP encγ) ∧ D = altEval k F := by
  obtain ⟨G, hGNP, _, hGmono, rfl⟩ := exists_nestedDiff_of_mem_BH univ_mem_NP hD (Set.subset_univ _)
  exact ⟨fun i => G (k - 1 - i), fun i hi => hGNP _ (by omega), nestedDiff_eq_altEval k G hGmono⟩

/-! ### Chang–Kadin alternating tuple chain and `Π₁`-checkable hard sequences -/

section ChangKadinProof

variable (enc) (m : Polynomial ℕ) (E : Set (α × List Bool))

/-- Alternating tuple chain on concatenated `r`-tuples of fixed polynomial word length `m |enc a|`,
peeling the first word at the outermost layer. -/
private def blChain : ℕ → Set (α × List Bool)
  | 0 => ∅
  | r + 1 =>
    let pos := {x : α × List Bool | (x.1, x.2.take (m.eval (enc x.1).length)) ∈ E}
    let tail := {x : α × List Bool | (x.1, x.2.drop (m.eval (enc x.1).length)) ∈ blChain r}
    if Even r then tail ∪ pos else tail \ pos

private theorem mem_blChain_succ_append {r : ℕ} {a : α} {x ys : List Bool}
    (hx : x.length = m.eval (enc a).length) :
    (a, x ++ ys) ∈ blChain enc m E (r + 1) ↔
      if Even r then (a, ys) ∈ blChain enc m E r ∨ (a, x) ∈ E
      else (a, ys) ∈ blChain enc m E r ∧ (a, x) ∉ E := by
  by_cases hr : Even r <;> simp [blChain, hr, List.take_left' hx, List.drop_left' hx]

private theorem blChain_mem_BH {enc : α ↪ List Bool} {m : Polynomial ℕ}
    {E : Set (α × List Bool)} (hE : E ∈ NP (encProd enc encBits)) :
    ∀ r : ℕ, blChain enc m E r ∈ BH (encProd enc encBits) r
  | 0 => rfl
  | r + 1 => by
    have hpos : {x : α × List Bool | (x.1, x.2.take (m.eval (enc x.1).length)) ∈ E} ∈
        NP (encProd enc encBits) :=
      (polyTimeReducible_take (N := fun a => m.eval (enc a).length) (by polytime) E).mem_NP hE
    have htail : {x : α × List Bool |
        (x.1, x.2.drop (m.eval (enc x.1).length)) ∈ blChain enc m E r} ∈
        BH (encProd enc encBits) r :=
      (polyTimeReducible_drop (N := fun a => m.eval (enc a).length) (by polytime) _).mem_BH
        (blChain_mem_BH hE r)
    by_cases hr : Even r
    · simpa only [blChain, hr, ↓reduceIte] using union_mem_BH_of_mem_NP htail hpos
    · simpa only [blChain, hr, ↓reduceIte] using diff_mem_BH_of_mem_NP htail hpos

/-- The remaining `k - j` layers of `altEval k F`. -/
private def tailEval (k : ℕ) (F : ℕ → Set (α × List Bool)) (j : ℕ) : Set (α × List Bool) :=
  altEval (k - j) (fun i => F (j + i))

private theorem tailEval_step {k : ℕ} {F : ℕ → Set (α × List Bool)} {j : ℕ} (hj : j < k) :
    tailEval k F j =
      if Even (k - (j + 1)) then tailEval k F (j + 1) ∪ F j
      else tailEval k F (j + 1) \ F j := by
  have hk : k - j = (k - (j + 1)) + 1 := by omega
  have hshift : (fun i => F (j + (i + 1))) = (fun i => F (j + 1 + i)) := by
    funext i; congr 1; omega
  rw [tailEval, hk, altEval, tailEval]
  simp only [Nat.add_zero, hshift]

/-- `ckHardSet enc m E k F j` consists of pairs `(a, s)` whose `j`-block prefix `s` is `j`-hard:
each word in `s` lies outside `E`, and no valid `(k - 1 - i)`-word extension after the first `i + 1`
blocks lands in `F i`. -/
private def ckHardSet (k : ℕ) (F : ℕ → Set (α × List Bool)) : ℕ → Set (α × List Bool)
  | 0 => Set.univ
  | j + 1 =>
    {x : α × List Bool | (x.1, x.2.take ((j • m).eval (enc x.1).length)) ∈ ckHardSet k F j} ∩
      {x : α × List Bool | (x.1, x.2.drop ((j • m).eval (enc x.1).length)) ∉ E} ∩
      {x : α × List Bool | ∀ ys : List Bool,
        ys.length = ((k - 1 - j) • m).eval (enc x.1).length → (x.1, x.2 ++ ys) ∉ F j}

private theorem mem_ckHardSet_succ_append {k : ℕ} {F : ℕ → Set (α × List Bool)} {j : ℕ}
    {a : α} {s x : List Bool} (hs : s.length = (j • m).eval (enc a).length) :
    (a, s ++ x) ∈ ckHardSet enc m E k F (j + 1) ↔
      (a, s) ∈ ckHardSet enc m E k F j ∧ (a, x) ∉ E ∧
        ∀ ys : List Bool, ys.length = ((k - 1 - j) • m).eval (enc a).length →
          (a, s ++ x ++ ys) ∉ F j := by
  simp only [ckHardSet, Set.mem_inter_iff, Set.mem_ofPred_eq, List.take_left' hs,
    List.drop_left' hs, and_assoc]

private theorem ckHardSet_mem_PiP_one {enc : α ↪ List Bool} {m : Polynomial ℕ}
    {E : Set (α × List Bool)} {k : ℕ} {F : ℕ → Set (α × List Bool)}
    (hE : E ∈ NP (encProd enc encBits)) (hF : ∀ i < k, F i ∈ NP (encProd enc encBits)) :
    ∀ {j : ℕ}, j ≤ k → ckHardSet enc m E k F j ∈ PiP 1 (encProd enc encBits)
  | 0, _ => by
    rw [PiP_one_eq_coNP, mem_coNP, ckHardSet, Set.compl_univ]
    exact empty_mem_NP
  | j + 1, hj => by
    have h1 : {x : α × List Bool |
        (x.1, x.2.take ((j • m).eval (enc x.1).length)) ∈ ckHardSet enc m E k F j} ∈
        PiP 1 (encProd enc encBits) :=
      (polyTimeReducible_take (N := fun a => (j • m).eval (enc a).length) (by polytime) _).mem_PiP
        (ckHardSet_mem_PiP_one hE hF (Nat.le_of_succ_le hj))
    have h2 : {x : α × List Bool |
        (x.1, x.2.drop ((j • m).eval (enc x.1).length)) ∉ E} ∈ PiP 1 (encProd enc encBits) :=
      compl_mem_PiP_of_mem_SigmaP (SigmaP_one ▸
        (polyTimeReducible_drop (N := fun a => (j • m).eval (enc a).length) (by polytime) E).mem_NP
          hE)
    have h3 : {x : α × List Bool | ∀ ys : List Bool,
        ys.length = ((k - 1 - j) • m).eval (enc x.1).length → (x.1, x.2 ++ ys) ∉ F j} ∈
        PiP 1 (encProd enc encBits) :=
      mem_PiP_of_forall_append le_rfl (by polytime)
        (compl_mem_PiP_of_mem_SigmaP (SigmaP_one ▸ hF j (Nat.lt_of_succ_le hj)))
    exact inter_mem_PiP (inter_mem_PiP h1 h2) h3

private theorem ckHardSet_invariant {k : ℕ} {F : ℕ → Set (α × List Bool)}
    (hEq : (blChain enc m E k)ᶜ = altEval k F) :
    ∀ {j : ℕ}, j ≤ k → ∀ {a : α} {s ys : List Bool},
      s.length = (j • m).eval (enc a).length →
      ys.length = ((k - j) • m).eval (enc a).length →
      (a, s) ∈ ckHardSet enc m E k F j →
      ((a, ys) ∉ blChain enc m E (k - j) ↔ (a, s ++ ys) ∈ tailEval k F j)
  | 0, _, a, s, ys, hs, _, _ => by
    obtain rfl := List.length_eq_zero_iff.mp (by simpa using hs)
    simp [tailEval, ← hEq]
  | j + 1, hj, a, w, ys, hw, hys, hhard => by
    have hsplit : w = w.take ((j • m).eval (enc a).length) ++
        w.drop ((j • m).eval (enc a).length) := (List.take_append_drop _ _).symm
    set s := w.take ((j • m).eval (enc a).length)
    set x := w.drop ((j • m).eval (enc a).length)
    have hs : s.length = (j • m).eval (enc a).length := by
      simp only [s, List.length_take, hw, add_smul, one_smul, Polynomial.eval_add]
      exact Nat.min_eq_left (Nat.le_add_right _ _)
    have hx : x.length = m.eval (enc a).length := by
      simp only [x, List.length_drop, hw, add_smul, one_smul, Polynomial.eval_add]
      omega
    rw [hsplit] at hhard ⊢
    obtain ⟨hhard_s, hx_notE, hx_notF⟩ := (mem_ckHardSet_succ_append enc m E hs).mp hhard
    have hxy : (x ++ ys).length = ((k - j) • m).eval (enc a).length := by
      have : k - j = 1 + (k - (j + 1)) := by omega
      simp [hx, hys, this, add_smul, one_smul]
    have ih := ckHardSet_invariant hEq (Nat.le_of_succ_le hj) hs hxy hhard_s
    have hnotFj : (a, s ++ (x ++ ys)) ∉ F j := by
      rw [← List.append_assoc]
      exact hx_notF ys (by simpa [show k - 1 - j = k - (j + 1) by omega] using hys)
    rw [show k - j = (k - (j + 1)) + 1 by omega, mem_blChain_succ_append enc m E hx,
      tailEval_step (Nat.lt_of_succ_le hj)] at ih
    by_cases hr : Even (k - (j + 1)) <;> simpa [hr, hx_notE, hnotFj] using ih

private theorem not_mem_ckHardSet_top {k : ℕ} {F : ℕ → Set (α × List Bool)}
    (hEq : (blChain enc m E k)ᶜ = altEval k F) {a : α} {s : List Bool}
    (hs : s.length = (k • m).eval (enc a).length) :
    (a, s) ∉ ckHardSet enc m E k F k := fun hhard => by
  have h := ckHardSet_invariant enc m E hEq le_rfl hs (ys := []) (by simp) hhard
  simp [blChain, tailEval, altEval] at h

private theorem ckHardSet_sound {k : ℕ} {F : ℕ → Set (α × List Bool)}
    (hEq : (blChain enc m E k)ᶜ = altEval k F) {j : ℕ} (hj : j < k)
    {a : α} {s x ys : List Bool}
    (hs : s.length = (j • m).eval (enc a).length) (hx : x.length = m.eval (enc a).length)
    (hys : ys.length = ((k - 1 - j) • m).eval (enc a).length)
    (hhard : (a, s) ∈ ckHardSet enc m E k F j) (hFj : (a, s ++ x ++ ys) ∈ F j) :
    (a, x) ∉ E := by
  have hxy : (x ++ ys).length = ((k - j) • m).eval (enc a).length := by
    have : k - j = 1 + (k - 1 - j) := by omega
    simp [hx, hys, this, add_smul, one_smul]
  have hinv := ckHardSet_invariant enc m E hEq hj.le hs hxy hhard
  rw [show k - j = (k - (j + 1)) + 1 by omega, mem_blChain_succ_append enc m E hx,
    tailEval_step hj, ← List.append_assoc] at hinv
  by_cases hr : Even (k - (j + 1))
  · simp only [hr, ↓reduceIte, not_or, Set.mem_union] at hinv
    exact (hinv.mpr (Or.inr hFj)).2
  · simp only [hr, ↓reduceIte, Set.mem_sdiff] at hinv
    have hnot : (a, s ++ x ++ ys) ∉ tailEval k F (j + 1) \ F j := fun h => h.2 hFj
    exact (not_not.mp (mt hinv.mp hnot)).2

private def ckHasHard (k : ℕ) (F : ℕ → Set (α × List Bool)) (j : ℕ) : Set α :=
  {a | ∃ s : List Bool, s.length = (j • m).eval (enc a).length ∧
    (a, s) ∈ ckHardSet enc m E k F j}

private def ckAccept (p₁ p₂ : Polynomial ℕ) (k : ℕ) (F : ℕ → Set (α × List Bool))
    (j : ℕ) : Set α :=
  {a | ∃ w : List Bool, w.length = (j • m + p₁).eval (enc a).length ∧
    (a, w.take ((j • m).eval (enc a).length)) ∈ ckHardSet enc m E k F j ∧
    ∀ z : List Bool, z.length = (p₂ + (k - 1 - j) • m).eval (enc a).length →
      (a, w ++ z) ∉ F j}

private theorem ckHasHard_mem_SigmaP_two {enc : α ↪ List Bool} {m : Polynomial ℕ}
    {E : Set (α × List Bool)} {k : ℕ} {F : ℕ → Set (α × List Bool)}
    (hE : E ∈ NP (encProd enc encBits)) (hF : ∀ i < k, F i ∈ NP (encProd enc encBits))
    {j : ℕ} (hj : j ≤ k) :
    ckHasHard enc m E k F j ∈ SigmaP 2 enc :=
  mem_SigmaP_of_exists (by decide) (PiP_subset_SigmaP_succ 1 (ckHardSet_mem_PiP_one hE hF hj))
    (j • m)

private theorem ckAccept_mem_SigmaP_two {enc : α ↪ List Bool} {p₁ p₂ m : Polynomial ℕ}
    {E : Set (α × List Bool)} {k : ℕ} {F : ℕ → Set (α × List Bool)}
    (hE : E ∈ NP (encProd enc encBits)) (hF : ∀ i < k, F i ∈ NP (encProd enc encBits))
    {j : ℕ} (hj : j < k) :
    ckAccept enc m E p₁ p₂ k F j ∈ SigmaP 2 enc := by
  have h1 : {x : α × List Bool |
      (x.1, x.2.take ((j • m).eval (enc x.1).length)) ∈ ckHardSet enc m E k F j} ∈
      PiP 1 (encProd enc encBits) :=
    (polyTimeReducible_take (N := fun a => (j • m).eval (enc a).length) (by polytime) _).mem_PiP
      (ckHardSet_mem_PiP_one hE hF hj.le)
  have h2 : {x : α × List Bool | ∀ z : List Bool,
      z.length = (p₂ + (k - 1 - j) • m).eval (enc x.1).length → (x.1, x.2 ++ z) ∉ F j} ∈
      PiP 1 (encProd enc encBits) :=
    mem_PiP_of_forall_append le_rfl (by polytime)
      (compl_mem_PiP_of_mem_SigmaP (SigmaP_one ▸ hF j hj))
  exact mem_SigmaP_of_exists (by decide) (PiP_subset_SigmaP_succ 1 (inter_mem_PiP h1 h2))
    (j • m + p₁)

private theorem ckHasHard_antitone {k : ℕ} {F : ℕ → Set (α × List Bool)} (j : ℕ) :
    ckHasHard enc m E k F (j + 1) ⊆ ckHasHard enc m E k F j := by
  rintro a ⟨s, hs, hhard⟩
  refine ⟨s.take ((j • m).eval (enc a).length), ?_, hhard.1.1⟩
  simp only [List.length_take, hs, add_smul, one_smul, Polynomial.eval_add]
  exact Nat.min_eq_left (Nat.le_add_right _ _)

private theorem ckAccept_subset_ckHasHard {p₁ p₂ : Polynomial ℕ} {k : ℕ}
    {F : ℕ → Set (α × List Bool)} (j : ℕ) :
    ckAccept enc m E p₁ p₂ k F j ⊆ ckHasHard enc m E k F j := by
  rintro a ⟨w, hw, hhard, _⟩
  refine ⟨w.take ((j • m).eval (enc a).length), ?_, hhard⟩
  simp only [List.length_take, hw, Polynomial.eval_add]
  exact Nat.min_eq_left (Nat.le_add_right _ _)

private theorem ckTarget_inter_ckHasHard_subset_ckAccept {p₁ p₂ : Polynomial ℕ}
    (hm : m = p₁ + p₂) {k : ℕ} {F : ℕ → Set (α × List Bool)}
    (hEq : (blChain enc m E k)ᶜ = altEval k F) {j : ℕ} (hj : j < k) :
    {a | ∃ u₁ : List Bool, u₁.length = p₁.eval (enc a).length ∧
      ∀ u₂ : List Bool, u₂.length = p₂.eval (enc a).length → (a, u₁ ++ u₂) ∈ E} ∩
      ckHasHard enc m E k F j ⊆ ckAccept enc m E p₁ p₂ k F j := by
  rintro a ⟨⟨u₁, hu₁, hu₁E⟩, ⟨s, hs, hhard⟩⟩
  refine ⟨s ++ u₁, by simp [hs, hu₁], ?_, fun z hz hFj => ?_⟩
  · rwa [List.take_left' hs]
  set u₂ := z.take (p₂.eval (enc a).length)
  set ys := z.drop (p₂.eval (enc a).length)
  have hu₂ : u₂.length = p₂.eval (enc a).length := by
    simp only [u₂, List.length_take, hz, Polynomial.eval_add]
    exact Nat.min_eq_left (Nat.le_add_right _ _)
  have hys : ys.length = ((k - 1 - j) • m).eval (enc a).length := by
    simp only [ys, List.length_drop, hz, Polynomial.eval_add]
    omega
  have hFz : (a, s ++ (u₁ ++ u₂) ++ ys) ∈ F j := by
    simpa [u₂, ys, List.append_assoc, List.take_append_drop] using hFj
  exact ckHardSet_sound enc m E hEq hj hs (by simp [hm, hu₁, hu₂]) hys hhard hFz (hu₁E u₂ hu₂)

private theorem ckAccept_sdiff_ckHasHard_subset_ckTarget {p₁ p₂ : Polynomial ℕ}
    (hm : m = p₁ + p₂) {k : ℕ} {F : ℕ → Set (α × List Bool)} (j : ℕ) :
    ckAccept enc m E p₁ p₂ k F j \ ckHasHard enc m E k F (j + 1) ⊆
      {a | ∃ u₁ : List Bool, u₁.length = p₁.eval (enc a).length ∧
        ∀ u₂ : List Bool, u₂.length = p₂.eval (enc a).length → (a, u₁ ++ u₂) ∈ E} := by
  rintro a ⟨⟨w, hw, hhard, hnoF⟩, hnoNext⟩
  set s := w.take ((j • m).eval (enc a).length)
  set u₁ := w.drop ((j • m).eval (enc a).length)
  have hs : s.length = (j • m).eval (enc a).length := by
    simp only [s, List.length_take, hw, Polynomial.eval_add]
    exact Nat.min_eq_left (Nat.le_add_right _ _)
  have hu₁ : u₁.length = p₁.eval (enc a).length := by
    simp only [u₁, List.length_drop, hw, Polynomial.eval_add]
    omega
  refine ⟨u₁, hu₁, fun u₂ hu₂ => ?_⟩
  by_contra hnotE
  refine hnoNext ⟨s ++ (u₁ ++ u₂),
    by simp [hs, hu₁, hu₂, hm, add_smul, one_smul]; omega,
    (mem_ckHardSet_succ_append enc m E hs).mpr ⟨hhard, hnotE, fun ys hys hFj => ?_⟩⟩
  have hEqW : s ++ (u₁ ++ u₂) ++ ys = w ++ (u₂ ++ ys) := by
    rw [← List.append_assoc s u₁ u₂, List.take_append_drop, List.append_assoc]
  exact hnoF (u₂ ++ ys) (by simp [hu₂, hys]) (hEqW ▸ hFj)

end ChangKadinProof

/-! ### Telescoping the `Σ₂ᴾ` chains into `differenceHierarchy (SigmaP 2 enc)` -/

/-- Telescoping nested difference of two indexed families `S` and `H`:
`S 0 \ (H 1 \ (S 1 \ (H 2 \ … \ S (n - 1))))`. -/
private def telescopeDiff {γ : Type*} : ℕ → (ℕ → Set γ) → (ℕ → Set γ) → Set γ
  | 0, _, _ => ∅
  | 1, S, _ => S 0
  | n + 2, S, H => S 0 \ (H 1 \ telescopeDiff (n + 1) (fun i => S (i + 1)) (fun i => H (i + 1)))

private theorem telescopeDiff_mem_differenceHierarchy {γ : Type*} {C : Set (Set γ)} :
    ∀ (n : ℕ) (S H : ℕ → Set γ), (∀ i < n, S i ∈ C) → (∀ i < n, H i ∈ C) →
      telescopeDiff n S H ∈ differenceHierarchy C (2 * n - 1)
  | 0, _, _, _, _ => rfl
  | 1, S, _, hS, _ => by
    simpa [telescopeDiff] using hS 0 (Nat.zero_lt_one)
  | n + 2, S, H, hS, hH => by
    have ih := telescopeDiff_mem_differenceHierarchy (n + 1)
      (fun i => S (i + 1)) (fun i => H (i + 1))
      (fun i hi => hS (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => hH (i + 1) (Nat.succ_lt_succ hi))
    have hidx : 2 * (n + 2) - 1 = (2 * (n + 1) - 1) + 2 := by omega
    rw [hidx, telescopeDiff]
    exact ⟨S 0, hS 0 (by omega), _, ⟨H 1, hH 1 (by omega), _, ih, rfl⟩, rfl⟩

private theorem telescopeDiff_eq_inter {γ : Type*} :
    ∀ (n : ℕ), 1 ≤ n → ∀ (A : Set γ) (S H : ℕ → Set γ),
      H n = ∅ →
      (∀ i < n, H (i + 1) ⊆ H i) →
      (∀ i < n, S i ⊆ H i) →
      (∀ i < n, A ∩ H i ⊆ S i) →
      (∀ i < n, S i \ H (i + 1) ⊆ A) →
      telescopeDiff n S H = A ∩ H 0
  | 0, hn, _, _, _, _, _, _, _, _ => (Nat.not_lt_zero _ hn).elim
  | 1, _, A, S, H, hHn, _, hSH, hAS, hSA => by
    ext a
    have h1 := hSH 0 (by omega)
    have h2 := hAS 0 (by omega)
    have h3 := hSA 0 (by omega)
    rw [hHn, Set.sdiff_empty] at h3
    exact ⟨fun ha => ⟨h3 ha, h1 ha⟩, fun ha => h2 ha⟩
  | n + 2, _, A, S, H, hHn, hHmono, hSH, hAS, hSA => by
    have ih := telescopeDiff_eq_inter (n + 1) (Nat.le_add_left 1 n) A
      (fun i => S (i + 1)) (fun i => H (i + 1)) hHn
      (fun i hi => hHmono (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => hSH (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => hAS (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi => hSA (i + 1) (Nat.succ_lt_succ hi))
    rw [telescopeDiff, ih]
    ext a
    have h10 : a ∈ H 1 → a ∈ H 0 := fun ha => hHmono 0 (by omega) ha
    have hS0 : a ∈ S 0 → a ∈ H 0 := fun ha => hSH 0 (by omega) ha
    have hAS0 : a ∈ A → a ∈ H 0 → a ∈ S 0 := fun ha hh => hAS 0 (by omega) ⟨ha, hh⟩
    have hSA0 : a ∈ S 0 → a ∉ H 1 → a ∈ A := fun hs hh => hSA 0 (by omega) ⟨hs, hh⟩
    simp only [Set.mem_sdiff, Set.mem_inter_iff]
    tauto

/-! ### Main Chang–Kadin / Wagner collapse theorems -/

/-- **Chang–Kadin hard-sequence collapse at level `3`** [ChangKadin1996]: if
`coBH (encProd enc encBits) k ⊆ BH (encProd enc encBits) k`, then every `Σ₃ᴾ` language lies in
level `2 * k - 1` of the difference hierarchy over `Σ₂ᴾ`. -/
theorem SigmaP_three_subset_differenceHierarchy_SigmaP_two_of_coBH_subset_BH {k : ℕ}
    (h : coBH (encProd enc encBits) k ⊆ BH (encProd enc encBits) k) :
    SigmaP 3 enc ⊆ differenceHierarchy (SigmaP 2 enc) (2 * k - 1) := by
  cases k with
  | zero =>
    intro A _
    by_cases hne : Nonempty α
    · obtain ⟨a₀⟩ := hne
      have huniv : (Set.univ : Set (α × List Bool)) = ∅ :=
        h (show (Set.univ : Set (α × List Bool)) ∈ coBH (encProd enc encBits) 0 by
          rw [mem_coBH, Set.compl_univ]; rfl)
      exact ((Set.ext_iff.mp huniv (a₀, [])).mp trivial).elim
    · have hA : A = ∅ := Set.eq_empty_of_forall_notMem fun a _ => hne ⟨a⟩
      exact hA ▸ rfl
  | succ k' =>
    set k := k' + 1
    rintro A ⟨ps, V, hps, hV, hAV⟩
    rcases ps with _ | ⟨p₁, _ | ⟨p₂, _ | ⟨p₃, _ | _⟩⟩⟩ <;> cases hps
    let E : Set (α × List Bool) :=
      {y | ∃ u₃ : List Bool, u₃.length = p₃.eval (enc y.1).length ∧ V (y.1, y.2 ++ u₃) = true}
    have hE : E ∈ NP (encProd enc encBits) := mem_NP_setOf_exists_append hV p₃
    let m := p₁ + p₂
    have hD : (blChain enc m E k)ᶜ ∈ BH (encProd enc encBits) k :=
      h (compl_mem_coBH_iff.mpr (blChain_mem_BH hE k))
    obtain ⟨F, hF, hEq⟩ := exists_altEval_of_mem_BH hD
    have hA_eq : A = {a | ∃ u₁ : List Bool, u₁.length = p₁.eval (enc a).length ∧
        ∀ u₂ : List Bool, u₂.length = p₂.eval (enc a).length → (a, u₁ ++ u₂) ∈ E} := by
      ext a
      simp only [hAV a, Set.mem_ofPred_eq, List.map_cons, List.map_nil,
        alternation_true_cons, alternation_false_cons, alternation_nil]
      refine exists_congr fun u₁ => and_congr_right fun _ =>
        forall_congr' fun u₂ => imp_congr_right fun _ => ?_
      simp [E, List.append_assoc]
    have hH0 : ckHasHard enc m E k F 0 = Set.univ := by
      ext a; exact ⟨fun _ => trivial, fun _ => ⟨[], by simp, trivial⟩⟩
    have hHk : ckHasHard enc m E k F k = ∅ :=
      Set.eq_empty_of_forall_notMem fun a ⟨s, hs, hhard⟩ =>
        not_mem_ckHardSet_top enc m E hEq hs hhard
    have htel := telescopeDiff_eq_inter k (Nat.succ_pos k') A
      (ckAccept enc m E p₁ p₂ k F) (ckHasHard enc m E k F) hHk
      (fun i _ => ckHasHard_antitone enc m E i)
      (fun i _ => ckAccept_subset_ckHasHard enc m E i)
      (fun i hi => hA_eq ▸ ckTarget_inter_ckHasHard_subset_ckAccept enc m E rfl hEq hi)
      (fun i _ => hA_eq ▸ ckAccept_sdiff_ckHasHard_subset_ckTarget enc m E rfl i)
    rw [hH0, Set.inter_univ] at htel
    exact htel ▸ telescopeDiff_mem_differenceHierarchy k _ _
      (fun i hi => ckAccept_mem_SigmaP_two hE hF hi)
      (fun i hi => ckHasHard_mem_SigmaP_two hE hF hi.le)

/-- **Collapse of `PH` into the finite difference hierarchy over `Σ₂ᴾ`** [ChangKadin1996]: if
`coBH encBits k ⊆ BH encBits k`, then `PH = differenceHierarchy (SigmaP 2) (2 * k - 1)` for every
instance encoding `enc`. -/
theorem PH_eq_differenceHierarchy_SigmaP_two_of_coBH_subset_BH {k : ℕ}
    (h : coBH encBits k ⊆ BH encBits k) (enc : α ↪ List Bool) :
    PH enc = differenceHierarchy (SigmaP 2 enc) (2 * k - 1) := by
  rw [PH_eq_SigmaP_three_of_coBH_subset_BH h]
  exact Set.Subset.antisymm
    (SigmaP_three_subset_differenceHierarchy_SigmaP_two_of_coBH_subset_BH
      (coBH_subset_BH_of_coBH_encBits_subset_BH_encBits h))
    ((differenceHierarchy_SigmaP_subset_ThetaP_succ 2 enc (2 * k - 1)).trans
      ((ThetaP_succ_subset_SigmaP_inter_PiP 2 enc).trans Set.inter_subset_left))

/-- **Collapse of `PH` into the Boolean closure of `Σ₂ᴾ`** [ChangKadin1996]: if
`coBH encBits k ⊆ BH encBits k`, then `PH = ⋃ m, differenceHierarchy (SigmaP 2) m`. -/
theorem PH_eq_iUnion_differenceHierarchy_SigmaP_two_of_coBH_subset_BH {k : ℕ}
    (h : coBH encBits k ⊆ BH encBits k) (enc : α ↪ List Bool) :
    PH enc = ⋃ m, differenceHierarchy (SigmaP 2 enc) m :=
  Set.Subset.antisymm
    ((PH_eq_differenceHierarchy_SigmaP_two_of_coBH_subset_BH h enc).subset.trans
      (Set.subset_iUnion _ (2 * k - 1)))
    ((iUnion_differenceHierarchy_SigmaP_subset_ThetaP_succ 2 enc).trans
      (ThetaP_subset_PH 3 enc))

/-- **Constant-query collapse into `P^{Σ₂SAT[2k - 1]}`**: if `coBH encBits k ⊆ BH encBits k`, then
every language in `PH` is decided in polynomial time with at most `2 * k - 1` queries to the
`Σ₂`-complete oracle `encQBF '' SigmaSAT 2`. -/
theorem PH_subset_PWithOracleQueries_SigmaSAT_two_of_coBH_subset_BH {k : ℕ}
    (h : coBH encBits k ⊆ BH encBits k) (enc : α ↪ List Bool) :
    PH enc ⊆ PWithOracleQueries (encQBF '' SigmaSAT 2) (fun _ => 2 * k - 1) enc := by
  have hO := image_SigmaSAT_sigmaPComplete (k := 2) (by decide)
  exact (PH_eq_differenceHierarchy_SigmaP_two_of_coBH_subset_BH h enc).subset.trans
    (hO.differenceHierarchy_SigmaP_subset_PWithOracleQueries enc (2 * k - 1))

/-- **Deeper Boolean-hierarchy collapse into `Θ₃ᴾ = P^{NP^{NP}[O(log n)]}`** [ChangKadin1996]: if
`coBH encBits k ⊆ BH encBits k`, then `PH = Θ₃ᴾ`. -/
theorem PH_eq_ThetaP_three_of_coBH_subset_BH {k : ℕ}
    (h : coBH encBits k ⊆ BH encBits k) (enc : α ↪ List Bool) :
    PH enc = ThetaP 3 enc :=
  Set.Subset.antisymm
    ((PH_eq_differenceHierarchy_SigmaP_two_of_coBH_subset_BH h enc).subset.trans
      (differenceHierarchy_SigmaP_subset_ThetaP_succ 2 enc (2 * k - 1)))
    (ThetaP_subset_PH 3 enc)

/-- **Deeper Boolean-hierarchy collapse into `Δ₃ᴾ = P^{NP^{NP}}`** [ChangKadin1996]: if
`coBH encBits k ⊆ BH encBits k`, then `PH = Δ₃ᴾ`. -/
theorem PH_eq_DeltaP_three_of_coBH_subset_BH {k : ℕ}
    (h : coBH encBits k ⊆ BH encBits k) (enc : α ↪ List Bool) :
    PH enc = DeltaP 3 enc :=
  Set.Subset.antisymm
    ((PH_eq_ThetaP_three_of_coBH_subset_BH h enc).subset.trans (ThetaP_subset_DeltaP 3 enc))
    (DeltaP_subset_PH 3 enc)

/-- If `BH encBits (k + 1) = BH encBits k`, then `PH = Θ₃ᴾ = P^{NP^{NP}[O(log n)]}`. -/
theorem PH_eq_ThetaP_three_of_BH_succ_eq {k : ℕ}
    (h : BH encBits (k + 1) = BH encBits k) (enc : α ↪ List Bool) :
    PH enc = ThetaP 3 enc :=
  PH_eq_ThetaP_three_of_coBH_subset_BH (BH_succ_eq_iff_coBH_subset.mp h) enc

/-- If `DP encBits = coDP encBits`, then `PH = Θ₃ᴾ = P^{NP^{NP}[O(log n)]}`. -/
theorem PH_eq_ThetaP_three_of_DP_eq_coDP (h : DP encBits = coDP encBits)
    (enc : α ↪ List Bool) :
    PH enc = ThetaP 3 enc :=
  PH_eq_ThetaP_three_of_coBH_subset_BH (k := 2) (by rw [coBH_two, BH_two, h]) enc

/-- If a `DP`-complete problem belongs to `coDP`, then `PH = Θ₃ᴾ = P^{NP^{NP}[O(log n)]}`. -/
theorem DPComplete.PH_eq_ThetaP_three_of_mem_coDP {encB : β ↪ List Bool} {B : Set β}
    (hB : DPComplete encB B) (h : B ∈ coDP encB) (enc : α ↪ List Bool) :
    PH enc = ThetaP 3 enc :=
  PH_eq_ThetaP_three_of_coBH_subset_BH (k := 2)
    (by simpa only [coBH_two, BH_two] using hB.coDP_subset_DP_of_mem_coDP h encBits) enc

/-- If `SATUNSAT ∈ coDP`, then `PH = Θ₃ᴾ = P^{NP^{NP}[O(log n)]}` (and hence `PH ⊆ Δ₃ᴾ`). -/
theorem PH_eq_ThetaP_three_of_SATUNSAT_mem_coDP
    (h : SATUNSAT ∈ coDP (encProd encCNF encCNF)) (enc : α ↪ List Bool) :
    PH enc = ThetaP 3 enc :=
  SATUNSAT_dpComplete.PH_eq_ThetaP_three_of_mem_coDP h enc

end Cslib.Complexity
