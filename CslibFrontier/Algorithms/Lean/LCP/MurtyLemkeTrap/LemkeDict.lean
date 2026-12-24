/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.LCP.MurtyLemkeTrap.Basic
import CslibFrontier.Foundations.Data.Nat.Bitwise.Carry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lemke's complementary pivot algorithm on `Simplex.Dictionary`

Defines Lemke's complementary pivot algorithm (Lemke, 1965) directly via
`Cslib.Algorithms.Lean.Simplex.Dictionary.pivot` and `lemkeLeaving` (breaking minimum-ratio ties
in favor of the artificial variable `lemkeZ0Var n`, and remaining ties by smallest index via
`Dictionary.blandLeaving`), proves general soundness (`lemkeRun_sound`), characterizes the exact
complementary cone intervals along the covering ray (`lemkeCone_nonneg_iff`), and establishes the
initial pivot (`lemkeInitPivot_murty`) and step-by-step reflected-Gray trace invariant
(`lemkeLoop_murty_spec`) on `(murtyLCP 2 n, 1)`.

## Main definitions

* `Cslib.Algorithms.Lean.LCP.lemkeZVar`, `Cslib.Algorithms.Lean.LCP.lemkeWVar`,
  `Cslib.Algorithms.Lean.LCP.lemkeZ0Var`, `Cslib.Algorithms.Lean.LCP.lemkeComp`,
  `Cslib.Algorithms.Lean.LCP.lemkeInitDict`, `Cslib.Algorithms.Lean.LCP.LemkeOutcome`,
  `Cslib.Algorithms.Lean.LCP.lemkeLeaving`, `Cslib.Algorithms.Lean.LCP.lemkeLoop`,
  `Cslib.Algorithms.Lean.LCP.lemkeRun`, `Cslib.Algorithms.Lean.LCP.lemkeBasis`.

## Main results

* `Cslib.Algorithms.Lean.LCP.lemkeRun_sound`, `Cslib.Algorithms.Lean.LCP.lemkeCone_nonneg_iff`,
  `Cslib.Algorithms.Lean.LCP.lemkeInitPivot_murty`,
  `Cslib.Algorithms.Lean.LCP.lemkeLoop_murty_spec`.

## References

* [C. E. Lemke, *Bimatrix equilibrium points and mathematical programming*][Lemke1965]
* [K. G. Murty, *Computational complexity of complementary pivot methods*][Murty1978]
* [V. Chvátal, *Linear Programming*][Chvatal1983]
-/

public section

namespace Cslib.Algorithms.Lean.LCP

open Finset Matrix Cslib.Algorithms.Lean.Simplex

/-! ### 1. Lemke Variables, Dictionary, and Algorithm Definitions -/

/-- Variable index for `z_i` in Lemke's `2n + 1`-variable dictionary (`0 ≤ idx < n`). -/
@[expose] def lemkeZVar {n : ℕ} (i : Fin n) : Fin (n + n + 1) :=
  ⟨i.val, by omega⟩

/-- Variable index for `w_i` in Lemke's `2n + 1`-variable dictionary (`n ≤ idx < 2n`). -/
@[expose] def lemkeWVar {n : ℕ} (i : Fin n) : Fin (n + n + 1) :=
  ⟨n + i.val, by omega⟩

/-- Variable index for the artificial covering variable `z_0` (`idx = 2n`). -/
@[expose] def lemkeZ0Var (n : ℕ) : Fin (n + n + 1) :=
  ⟨n + n, by omega⟩

private abbrev lemkePairVar {n : ℕ} (i : Fin n) (b : Bool) : Fin (n + n + 1) :=
  if b then lemkeZVar i else lemkeWVar i

/-- Complementary partner of a variable in Lemke's `2n + 1`-variable dictionary (`z_i ↔ w_i`,
fixing `z_0`). -/
@[expose] def lemkeComp {n : ℕ} (v : Fin (n + n + 1)) : Fin (n + n + 1) :=
  if h1 : v.val < n then lemkeWVar ⟨v.val, h1⟩
  else if h2 : v.val < n + n then lemkeZVar ⟨v.val - n, by omega⟩
  else lemkeZ0Var n

/-- Initial Lemke dictionary for `L : LCPInstance n K` and covering vector `d : Fin n → K`:
`w_i = q_i + ∑_j M_{i,j} z_j + d_i z_0` with basis `{w_0, …, w_{n-1}}`. -/
@[expose] def lemkeInitDict {n : ℕ} {K : Type*} [Zero K] (L : LCPInstance n K) (d : Fin n → K) :
    Simplex.Dictionary (Fin (n + n + 1)) K where
  basis := Finset.univ.image lemkeWVar
  rhs v := if h : n ≤ v.val ∧ v.val < n + n then L.rhs ⟨v.val - n, by omega⟩ else 0
  coeff v u :=
    if hv : n ≤ v.val ∧ v.val < n + n then
      if hu : u.val < n then L.mat ⟨v.val - n, by omega⟩ ⟨u.val, hu⟩
      else if u = lemkeZ0Var n then d ⟨v.val - n, by omega⟩
      else 0
    else 0
  objConst := 0
  objCoeff _ := 0

/-- Outcome of Lemke's complementary pivot algorithm with fuel `f`. -/
inductive LemkeOutcome (n : ℕ) (K : Type*) where
  /-- Terminated with `z_0` nonbasic, yielding a complementary solution. -/
  | solved (dict : Simplex.Dictionary (Fin (n + n + 1)) K)
  /-- Terminated on a secondary ray (no blocking basic variable), or rejected an invalid covering
  vector `d` in `lemkeRun`. -/
  | rayTermination (dict : Simplex.Dictionary (Fin (n + n + 1)) K) (entering : Fin (n + n + 1))
  /-- Fuel exhausted before termination. -/
  | outOfFuel (dict : Simplex.Dictionary (Fin (n + n + 1)) K) (entering : Fin (n + n + 1))

/-- Leaving-variable selection for Lemke's complementary pivot step: breaks minimum-ratio ties in
favor of the artificial covering variable `lemkeZ0Var n` (following standard Lemke termination
whenever `z_0` can leave the basis), and breaks ties among non-`z_0` basic variables by smallest
index via `Simplex.Dictionary.blandLeaving` (not lexicographic anti-cycling). -/
@[expose] def lemkeLeaving {n : ℕ} {K : Type*} [Field K] [LinearOrder K]
    (D : Simplex.Dictionary (Fin (n + n + 1)) K) (s : Fin (n + n + 1)) :
    Option (Fin (n + n + 1)) :=
  if lemkeZ0Var n ∈ D.minRatioCandidates s then some (lemkeZ0Var n) else D.blandLeaving s

/-- Complementary-pivot loop of Lemke's algorithm with fuel `f`: stops with `.solved D` once
`z_0` leaves the basis, selects the leaving variable via `lemkeLeaving` (preferring `z_0` on
minimum-ratio ties and falling back to smallest-index `Simplex.Dictionary.blandLeaving` among
other tied rows), and enters the complementary partner `lemkeComp r` of each leaving variable
`r`. -/
@[expose] def lemkeLoop {n : ℕ} {K : Type*} [Field K] [LinearOrder K]
    (D : Simplex.Dictionary (Fin (n + n + 1)) K) (entering : Fin (n + n + 1)) :
    ℕ → LemkeOutcome n K
  | 0 => if lemkeZ0Var n ∉ D.basis then .solved D else .outOfFuel D entering
  | f + 1 =>
    if lemkeZ0Var n ∉ D.basis then .solved D
    else match lemkeLeaving D entering with
      | none => .rayTermination D entering
      | some r =>
        let D' := D.pivot r entering
        if r = lemkeZ0Var n then .solved D'
        else lemkeLoop D' (lemkeComp r) f

/-- Lemke's complementary pivot algorithm (Lemke, 1965) started from `lemkeInitDict L d` with
fuel `f`: returns `.solved D0` immediately if `0 ≤ L.rhs`, rejects invalid covering vectors
`d` (unless `∀ i, 0 ≤ d i ∧ (L.rhs i < 0 → 0 < d i)`) via `.rayTermination`, first enters
`z_0` against the smallest-index row minimizing `q_i / d_i` among `d_i > 0`, and then follows
complementary pivots via `lemkeLoop` and `Dictionary.pivot`. -/
@[expose] def lemkeRun {n : ℕ} {K : Type*} [Field K] [LinearOrder K]
    (L : LCPInstance n K) (d : Fin n → K) (f : ℕ) : LemkeOutcome n K :=
  let D0 := lemkeInitDict L d
  if ∀ i : Fin n, 0 ≤ L.rhs i then .solved D0
  else if ¬ ∀ i : Fin n, 0 ≤ d i ∧ (L.rhs i < 0 → 0 < d i) then .rayTermination D0 (lemkeZ0Var n)
  else match f with
    | 0 => .outOfFuel D0 (lemkeZ0Var n)
    | f' + 1 =>
      let posD := Finset.univ.filter fun i : Fin n => 0 < d i
      match Simplex.minOpt
          (posD.filter fun i => ∀ k ∈ posD, L.rhs i / d i ≤ L.rhs k / d k) with
      | none => .rayTermination D0 (lemkeZ0Var n)
      | some r0 => lemkeLoop (D0.pivot (lemkeWVar r0) (lemkeZ0Var n)) (lemkeZVar r0) f'

/-- The Lemke almost-complementary basis at step `k` (`1 ≤ k < 2 ^ n`): consists of the artificial
variable `lemkeZ0Var n` together with the active complementary variable (`lemkeZVar i` when
`KleeMinty.flipped k i = true`, `lemkeWVar i` otherwise) for every coordinate `i` other than the
lowest set bit of `k`. -/
@[expose] def lemkeBasis (n k : ℕ) : Finset (Fin (n + n + 1)) :=
  insert (lemkeZ0Var n)
    ((Finset.univ.filter fun i : Fin n =>
        !(k.testBit i.val && decide (∀ l < i.val, k.testBit l = false))).image
      fun i : Fin n =>
        if Simplex.KleeMinty.flipped k i.val then lemkeZVar i else lemkeWVar i)

/-! ### 2. Index Algebra and Initial Dictionary Properties -/

@[local grind =]
private theorem lemkeZVar_val {n : ℕ} (i : Fin n) : (lemkeZVar i).val = i.val := rfl

@[local grind =]
private theorem lemkeWVar_val {n : ℕ} (i : Fin n) : (lemkeWVar i).val = n + i.val := rfl

@[local grind =]
private theorem lemkeZ0Var_val (n : ℕ) : (lemkeZ0Var n).val = n + n := rfl

@[local simp]
private theorem lemkeComp_lemkeZVar {n : ℕ} (i : Fin n) :
    lemkeComp (lemkeZVar i) = lemkeWVar i := by
  simp only [lemkeComp, lemkeZVar_val, i.isLt, ↓reduceDIte]

@[local simp]
private theorem lemkeComp_lemkeWVar {n : ℕ} (i : Fin n) :
    lemkeComp (lemkeWVar i) = lemkeZVar i := by
  dsimp only [lemkeComp]
  rw [dite_eq_right (by grind), dite_eq_left (by grind)]
  grind [Fin.ext_iff]

@[local simp]
private theorem lemkeComp_lemkeZ0Var {n : ℕ} : lemkeComp (lemkeZ0Var n) = lemkeZ0Var n := by
  dsimp only [lemkeComp]
  rw [dite_eq_right (by grind), dite_eq_right (by grind)]

@[local simp]
private theorem lemkeComp_pairVar {n : ℕ} (i : Fin n) (b : Bool) :
    lemkeComp (lemkePairVar i b) = lemkePairVar i (!b) := by
  cases b <;> simp [lemkePairVar]

@[local simp]
private theorem lemkeInitDict_rhs {n : ℕ} {K : Type*} [Zero K] (L : LCPInstance n K)
    (d : Fin n → K) (i : Fin n) : (lemkeInitDict L d).rhs (lemkeWVar i) = L.rhs i := by
  dsimp only [lemkeInitDict]
  rw [dite_eq_left (by grind)]
  congr 1
  grind [Fin.ext_iff]

@[local simp]
private theorem lemkeInitDict_coeff_z0 {n : ℕ} {K : Type*} [Zero K] (L : LCPInstance n K)
    (d : Fin n → K) (i : Fin n) :
    (lemkeInitDict L d).coeff (lemkeWVar i) (lemkeZ0Var n) = d i := by
  dsimp only [lemkeInitDict]
  rw [dite_eq_left (by grind), dite_eq_right (by grind), ite_eq_left rfl]
  congr 1
  grind [Fin.ext_iff]

private theorem lemkeInitDict_coeff_lemkeZVar {n : ℕ} {K : Type*} [Zero K] (L : LCPInstance n K)
    (d : Fin n → K) (i j : Fin n) :
    (lemkeInitDict L d).coeff (lemkeWVar i) (lemkeZVar j) = L.mat i j := by
  dsimp only [lemkeInitDict]
  rw [dite_eq_left (by grind), dite_eq_left (by grind)]
  congr 1
  grind [Fin.ext_iff]

private theorem lemkeWVar_mem_lemkeInitDict {n : ℕ} {K : Type*} [Zero K] (L : LCPInstance n K)
    (d : Fin n → K) (i : Fin n) : lemkeWVar i ∈ (lemkeInitDict L d).basis :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

section IndexAndInit

variable {n : ℕ}

private theorem lemkeVar_cases (v : Fin (n + n + 1)) :
    v = lemkeZ0Var n ∨ ∃ (i : Fin n) (b : Bool), v = lemkePairVar i b := by
  by_cases h1 : v.val < n
  · exact Or.inr ⟨⟨v.val, h1⟩, true, Fin.ext rfl⟩
  · by_cases h2 : v.val < n + n
    · exact Or.inr ⟨⟨v.val - n, by omega⟩, false, Fin.ext (by grind)⟩
    · exact Or.inl (Fin.ext (by grind))

private theorem lemkePairVar_ne_lemkeZ0Var (i : Fin n) (b : Bool) :
    lemkePairVar i b ≠ lemkeZ0Var n := by
  cases b <;> grind

private theorem lemkePairVar_inj {i j : Fin n} {b₁ b₂ : Bool}
    (h : lemkePairVar i b₁ = lemkePairVar j b₂) : i = j ∧ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp only [lemkePairVar, Bool.false_eq_true, ↓reduceIte] at h <;>
    grind [Fin.ext_iff]

private theorem lemkeComp_involutive (v : Fin (n + n + 1)) : lemkeComp (lemkeComp v) = v := by
  rcases lemkeVar_cases v with rfl | ⟨i, b, rfl⟩ <;> simp

private theorem lemkeComp_ne_self {v : Fin (n + n + 1)} (hv : v ≠ lemkeZ0Var n) :
    lemkeComp v ≠ v := by
  rcases lemkeVar_cases v with rfl | ⟨i, b, rfl⟩
  · exact absurd rfl hv
  · cases b <;> simp <;> grind

private theorem lemkeComp_ne_z0_iff {v : Fin (n + n + 1)} :
    lemkeComp v ≠ lemkeZ0Var n ↔ v ≠ lemkeZ0Var n :=
  not_congr ⟨fun h => by simpa [lemkeComp_involutive] using congrArg lemkeComp h,
    fun h => h ▸ lemkeComp_lemkeZ0Var⟩

private theorem mem_lemkeBasis_iff {k : ℕ} {r : Fin n}
    (hr1 : k.testBit r.val = true) (hlow : ∀ l < r.val, k.testBit l = false)
    (v : Fin (n + n + 1)) :
    v ∈ lemkeBasis n k ↔
      v = lemkeZ0Var n ∨
        ∃ i : Fin n, i ≠ r ∧ v = lemkePairVar i (Simplex.KleeMinty.flipped k i.val) := by
  have huniq (i : Fin n) :
      (k.testBit i.val && decide (∀ l < i.val, k.testBit l = false)) = true ↔ i = r := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨fun ⟨hi1, hilow⟩ => ?_, fun h => h ▸ ⟨hr1, hlow⟩⟩
    rcases lt_trichotomy i.val r.val with hlt | heq | hgt
    · exact absurd (hi1.symm.trans (hlow i.val hlt)) Bool.false_ne_true.symm
    · exact Fin.ext heq
    · exact absurd (hr1.symm.trans (hilow r.val hgt)) Bool.false_ne_true.symm
  simp only [lemkeBasis, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Bool.not_eq_true']
  refine or_congr_right (exists_congr fun i => ?_)
  rw [Bool.eq_false_iff, ne_eq, huniq i, eq_comm (a := v)]

section InitDict

variable {K : Type*} [Zero K] (L : LCPInstance n K) (d : Fin n → K)

private theorem mem_lemkeInitDict_basis {v : Fin (n + n + 1)} :
    v ∈ (lemkeInitDict L d).basis ↔ ∃ i : Fin n, v = lemkeWVar i := by
  simp only [lemkeInitDict, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

private theorem lemkeZ0Var_notMem_lemkeInitDict : lemkeZ0Var n ∉ (lemkeInitDict L d).basis := by
  rw [mem_lemkeInitDict_basis]
  rintro ⟨i, hi⟩
  grind

private theorem lemkeInitDict_basis_compl :
    (lemkeInitDict L d).basisᶜ = insert (lemkeZ0Var n) (Finset.univ.image lemkeZVar) := by
  ext v
  simp only [Finset.mem_compl, mem_lemkeInitDict_basis, Finset.mem_insert, Finset.mem_image,
    Finset.mem_univ, true_and]
  rcases lemkeVar_cases v with rfl | ⟨i, b, rfl⟩
  · exact ⟨fun _ => Or.inl rfl, fun _ ⟨j, hj⟩ => by grind⟩
  · cases b
    · exact ⟨fun h => absurd ⟨i, rfl⟩ h, fun h => by rcases h with h | ⟨j, hj⟩ <;> grind⟩
    · exact ⟨fun _ => Or.inr ⟨i, rfl⟩, fun _ ⟨j, hj⟩ => by grind⟩

end InitDict

private theorem isSolution_lemkeInitDict_iff {K : Type*} [Field K] (L : LCPInstance n K)
    (d : Fin n → K) (x : Fin (n + n + 1) → K) :
    (lemkeInitDict L d).IsSolution x ↔
      ∀ i : Fin n, x (lemkeWVar i) = L.rhs i + (∑ j : Fin n, L.mat i j * x (lemkeZVar j)) +
        d i * x (lemkeZ0Var n) := by
  have hrow (i : Fin n) :
      (lemkeInitDict L d).rhs (lemkeWVar i) +
        ∑ j ∈ (lemkeInitDict L d).basisᶜ, (lemkeInitDict L d).coeff (lemkeWVar i) j * x j =
        L.rhs i + (∑ j : Fin n, L.mat i j * x (lemkeZVar j)) + d i * x (lemkeZ0Var n) := by
    rw [lemkeInitDict_rhs, lemkeInitDict_basis_compl, Finset.sum_insert (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro j
      grind), lemkeInitDict_coeff_z0, Finset.sum_image (fun _ _ _ _ h => by grind [Fin.ext_iff])]
    simp only [lemkeInitDict_coeff_lemkeZVar]
    ring
  refine ⟨fun hx i => hrow i ▸ hx (lemkeWVar i) (lemkeWVar_mem_lemkeInitDict L d i),
    fun hx v hv => ?_⟩
  obtain ⟨i, rfl⟩ := (mem_lemkeInitDict_basis L d).mp hv
  exact (hrow i).symm ▸ hx i

end IndexAndInit

/-! ### 3. General Soundness of `lemkeRun` -/

section SoundnessPrivate

variable {n : ℕ} {K : Type*}

private def LemkeCompInv (D : Simplex.Dictionary (Fin (n + n + 1)) K) : Prop :=
  ∀ v ∈ D.basis, v ≠ lemkeZ0Var n → lemkeComp v ∉ D.basis

private theorem lemkePivot_comp_inv [Field K] {D : Simplex.Dictionary (Fin (n + n + 1)) K}
    (r : Fin (n + n + 1)) {s : Fin (n + n + 1)} (hcomp : LemkeCompInv D)
    (hcs_not : lemkeComp s ∉ D.basis) : LemkeCompInv (D.pivot r s) := by
  intro v hv hvz
  rw [D.mem_pivot_basis] at hv ⊢
  rintro (hcv_s | ⟨hcv_D, -⟩)
  · rcases hv with rfl | ⟨hv_D, -⟩
    · exact lemkeComp_ne_self hvz hcv_s
    · exact hcs_not ((lemkeComp_involutive v ▸ congrArg lemkeComp hcv_s) ▸ hv_D)
  · rcases hv with rfl | ⟨hv_D, -⟩
    · exact hcs_not hcv_D
    · exact hcomp v hv_D hvz hcv_D

private theorem lemkePivot_leaving_inv [Field K] {D : Simplex.Dictionary (Fin (n + n + 1)) K}
    {r s : Fin (n + n + 1)} (hcomp : LemkeCompInv D) (hr : r ∈ D.basis) (hrz : r ≠ lemkeZ0Var n)
    (hs_not : s ∉ D.basis) (hcs_not : lemkeComp s ∉ D.basis) :
    lemkeComp r ∉ (D.pivot r s).basis ∧ lemkeComp (lemkeComp r) ∉ (D.pivot r s).basis :=
  ⟨fun h => (D.mem_pivot_basis.mp h).elim
      (fun heqs => hcs_not ((lemkeComp_involutive r ▸ congrArg lemkeComp heqs) ▸ hr))
      (fun ⟨hmem, _⟩ => hcomp r hr hrz hmem),
   by
    rw [lemkeComp_involutive, D.mem_pivot_basis]
    exact not_or.mpr ⟨fun h => hs_not (h ▸ hr), fun ⟨_, hne⟩ => hne rfl⟩⟩

private theorem lemkeLeaving_eq_some_spec [Field K] [LinearOrder K]
    {D : Simplex.Dictionary (Fin (n + n + 1)) K} {s r : Fin (n + n + 1)}
    (h : lemkeLeaving D s = some r) :
    r ∈ D.basis ∧ D.coeff r s < 0 ∧
      ∀ i ∈ D.basis, D.coeff i s < 0 → D.ratio s r ≤ D.ratio s i := by
  unfold lemkeLeaving at h
  split_ifs at h with hz0
  · cases h
    simp only [Simplex.Dictionary.minRatioCandidates, Simplex.Dictionary.leavingCandidates,
      Finset.mem_filter] at hz0
    exact ⟨hz0.1.1, hz0.1.2, fun i hi hci => hz0.2 i ⟨hi, hci⟩⟩
  · obtain ⟨hr, hneg, hmin, -⟩ := D.blandLeaving_eq_some_iff.mp h
    exact ⟨hr, hneg, hmin⟩

private theorem lemkeLoop_sound [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : ℕ) {D : Simplex.Dictionary (Fin (n + n + 1)) K} (s : Fin (n + n + 1))
    {D' : Simplex.Dictionary (Fin (n + n + 1)) K}
    (hfeas : D.Feasible) (hcomp : LemkeCompInv D) (hs_not : s ∉ D.basis)
    (hs_ne : s ≠ lemkeZ0Var n) (hcs_not : lemkeComp s ∉ D.basis)
    (hloop : lemkeLoop D s f = .solved D') :
    D'.Equivalent D ∧ D'.Feasible ∧ lemkeZ0Var n ∉ D'.basis ∧ LemkeCompInv D' := by
  cases f with
  | zero =>
    simp only [lemkeLoop] at hloop
    split_ifs at hloop with hz0
    cases hloop
    exact ⟨Simplex.Dictionary.Equivalent.refl D, hfeas, hz0, hcomp⟩
  | succ f =>
    simp only [lemkeLoop] at hloop
    by_cases hz0 : lemkeZ0Var n ∉ D.basis
    · simp only [hz0] at hloop
      cases hloop
      exact ⟨Simplex.Dictionary.Equivalent.refl D, hfeas, hz0, hcomp⟩
    · simp only [hz0, ↓reduceIte] at hloop
      cases hbl : lemkeLeaving D s with
      | none => simp [hbl] at hloop
      | some r =>
        simp only [hbl] at hloop
        obtain ⟨hr, hneg, hmin⟩ := lemkeLeaving_eq_some_spec hbl
        have heq₁ := (D.equivalent_pivot hr hs_not hneg.ne).symm
        have hfeas₁ := D.feasible_pivot hfeas hr hs_not hneg hmin
        have hcomp₁ := lemkePivot_comp_inv r hcomp hcs_not
        split_ifs at hloop with hrz
        · cases hloop
          exact ⟨heq₁, hfeas₁, D.mem_pivot_basis.not.mpr <|
            not_or.mpr ⟨hs_ne.symm, fun ⟨_, hne⟩ => hne hrz.symm⟩, hcomp₁⟩
        · obtain ⟨hs₁_not, hcs₁_not⟩ := lemkePivot_leaving_inv hcomp hr hrz hs_not hcs_not
          obtain ⟨heq', hfeas', hz0', hcomp'⟩ := lemkeLoop_sound f (lemkeComp r) hfeas₁ hcomp₁
            hs₁_not (lemkeComp_ne_z0_iff.mpr hrz) hcs₁_not hloop
          exact ⟨heq'.trans heq₁, hfeas', hz0', hcomp'⟩

private theorem lemkeInitPivot_feas [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (L : LCPInstance n K) (d : Fin n → K)
    (hd_ok : ∀ i : Fin n, 0 ≤ d i ∧ (L.rhs i < 0 → 0 < d i))
    {r0 : Fin n} (hr0_min : ∀ k ∈ Finset.univ.filter (fun i : Fin n => 0 < d i),
      L.rhs r0 / d r0 ≤ L.rhs k / d k)
    (hr0_div_le : L.rhs r0 / d r0 ≤ 0) :
    ((lemkeInitDict L d).pivot (lemkeWVar r0) (lemkeZ0Var n)).Feasible := by
  intro v hv
  rcases (lemkeInitDict L d).mem_pivot_basis.mp hv with rfl | ⟨hv0, hvn⟩
  · simp [Simplex.Dictionary.pivot, neg_div, hr0_div_le]
  · obtain ⟨i, rfl⟩ := (mem_lemkeInitDict_basis L d).mp hv0
    simp only [Simplex.Dictionary.pivot, show lemkeWVar i ≠ lemkeZ0Var n by grind,
      eq_true (And.intro hv0 hvn), ↓reduceIte, lemkeInitDict_rhs, lemkeInitDict_coeff_z0]
    rcases eq_or_lt_of_le (hd_ok i).1 with hdi0 | hdi_pos
    · rw [← hdi0, zero_mul, zero_div, sub_zero]
      exact not_lt.mp fun hlt => ((hd_ok i).2 hlt).ne hdi0
    · have hmul := mul_le_mul_of_nonneg_left
        (hr0_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdi_pos⟩)) hdi_pos.le
      rwa [mul_div_cancel₀ _ hdi_pos.ne', ← mul_div_assoc, ← sub_nonneg] at hmul

private theorem lemkeDict_to_lcpSolution [Field K] [LinearOrder K] {L : LCPInstance n K}
    {d : Fin n → K} {D : Simplex.Dictionary (Fin (n + n + 1)) K}
    (heq : D.Equivalent (lemkeInitDict L d)) (hfeas : D.Feasible)
    (hz0 : lemkeZ0Var n ∉ D.basis) (hcomp : LemkeCompInv D) :
    ∃ s : LCPSolution L,
      (∀ i : Fin n, s.w i = D.basicSolution (lemkeWVar i)) ∧
      (∀ i : Fin n, s.z i = D.basicSolution (lemkeZVar i)) :=
  have hnonneg := D.feasible_iff_nonneg_basicSolution.mp hfeas
  ⟨{ w := fun i => D.basicSolution (lemkeWVar i)
     z := fun i => D.basicSolution (lemkeZVar i)
     eq_rhs := funext fun i => by
       have hi := (isSolution_lemkeInitDict_iff L d _).mp
         ((heq.isSolution_iff _).mp D.isSolution_basicSolution) i
       rw [D.basicSolution_of_notMem hz0, mul_zero, add_zero] at hi
       simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, hi, add_sub_cancel_right]
     nonneg_w := fun i => hnonneg (lemkeWVar i)
     nonneg_z := fun i => hnonneg (lemkeZVar i)
     comp := fun i => by
       by_cases hwi : lemkeWVar i ∈ D.basis
       · rw [D.basicSolution_of_notMem (i := lemkeZVar i)
           (lemkeComp_lemkeWVar i ▸ hcomp _ hwi (by grind)), mul_zero]
       · rw [D.basicSolution_of_notMem hwi, zero_mul] }, fun _ => rfl, fun _ => rfl⟩

end SoundnessPrivate

/-- **Soundness of `lemkeRun`:** whenever `lemkeRun L d f` returns `.solved D`, `D.basicSolution`
restricts to a valid complementary solution of `L`. -/
theorem lemkeRun_sound {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {L : LCPInstance n K} {d : Fin n → K} {f : ℕ} {D : Simplex.Dictionary (Fin (n + n + 1)) K}
    (hrun : lemkeRun L d f = .solved D) :
    ∃ s : LCPSolution L,
      (∀ i : Fin n, s.w i = D.basicSolution (lemkeWVar i)) ∧
      (∀ i : Fin n, s.z i = D.basicSolution (lemkeZVar i)) := by
  set D0 := lemkeInitDict L d
  have hz0_not := lemkeZ0Var_notMem_lemkeInitDict L d
  have hcz0_not : lemkeComp (lemkeZ0Var n) ∉ D0.basis := lemkeComp_lemkeZ0Var.substr hz0_not
  have hcomp0 : LemkeCompInv D0 := fun v hv _ => by
    obtain ⟨i, rfl⟩ := (mem_lemkeInitDict_basis L d).mp hv
    rw [lemkeComp_lemkeWVar, mem_lemkeInitDict_basis]
    rintro ⟨j, hj⟩
    grind
  simp only [lemkeRun] at hrun
  split_ifs at hrun with hposL hd_ok
  · cases hrun
    refine lemkeDict_to_lcpSolution (Simplex.Dictionary.Equivalent.refl D0) (fun v hv => ?_)
      hz0_not hcomp0
    obtain ⟨i, rfl⟩ := (mem_lemkeInitDict_basis L d).mp hv
    exact (lemkeInitDict_rhs L d i).symm ▸ hposL i
  · rcases f with _ | f'
    · cases hrun
    · set posD := Finset.univ.filter fun i : Fin n => 0 < d i
      cases hmin : Simplex.minOpt
          (posD.filter fun i => ∀ k ∈ posD, L.rhs i / d i ≤ L.rhs k / d k) with
      | none => simp [hmin] at hrun
      | some r0 =>
        simp only [hmin] at hrun
        obtain ⟨hr0_posD, hr0_min⟩ :=
          Finset.mem_filter.mp (Simplex.minOpt_eq_some_iff.mp hmin).1
        obtain ⟨i₀, hi₀_neg⟩ := by simpa only [not_forall, not_le] using hposL
        have hi₀_d := (hd_ok i₀).2 hi₀_neg
        have hr0_div_le : L.rhs r0 / d r0 ≤ 0 := (hr0_min i₀
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_d⟩)).trans
            (div_nonpos_of_nonpos_of_nonneg hi₀_neg.le hi₀_d.le)
        have heq1 := (D0.equivalent_pivot (lemkeWVar_mem_lemkeInitDict L d r0) hz0_not
          (lemkeInitDict_coeff_z0 L d r0 ▸ (Finset.mem_filter.mp hr0_posD).2.ne')).symm
        obtain ⟨hzr0_not, hw0_not⟩ := lemkePivot_leaving_inv hcomp0
          (lemkeWVar_mem_lemkeInitDict L d r0) (by grind) hz0_not hcz0_not
        obtain ⟨heq2, hfeas', hz0', hcomp'⟩ := lemkeLoop_sound f' (lemkeComp (lemkeWVar r0))
          (lemkeInitPivot_feas L d hd_ok hr0_min hr0_div_le)
          (lemkePivot_comp_inv (lemkeWVar r0) hcomp0 hcz0_not) hzr0_not
          (lemkeComp_ne_z0_iff.mpr (by grind)) hw0_not (by rwa [lemkeComp_lemkeWVar])
        exact lemkeDict_to_lcpSolution (heq2.trans heq1) hfeas' hz0' hcomp'

/-! ### 4. Step-by-Step Dictionary Invariant on `(murtyLCP 2 n, 1)` -/

section MurtyTracePrivate

variable {K : Type*} [Field K]

private abbrev lemkeConeX (n N : ℕ) (t : K) : Fin n → K :=
  upperBasicVal (murtyUpperMatrix (2 : K) n) (fun j => murtyScaledRhs (2 : K) n j + t)
    (grayBasis n N)

private def lemkeConeVec (n N : ℕ) (t : K) : Fin (n + n + 1) → K :=
  fun v =>
    if h1 : v.val < n then compZ (grayBasis n N) (lemkeConeX n N t) ⟨v.val, h1⟩
    else if h2 : v.val < n + n then
      compW (grayBasis n N) (lemkeConeX n N t) ⟨v.val - n, by omega⟩
    else t

@[local simp]
private theorem lemkeConeVec_lemkeZVar (n N : ℕ) (t : K) (i : Fin n) :
    lemkeConeVec n N t (lemkeZVar i) = compZ (grayBasis n N) (lemkeConeX n N t) i := by
  dsimp only [lemkeConeVec]
  rw [dite_eq_left (by grind)]
  rfl

@[local simp]
private theorem lemkeConeVec_lemkeWVar (n N : ℕ) (t : K) (i : Fin n) :
    lemkeConeVec n N t (lemkeWVar i) = compW (grayBasis n N) (lemkeConeX n N t) i := by
  dsimp only [lemkeConeVec]
  rw [dite_eq_right (by grind), dite_eq_left (by grind)]
  congr 1
  grind [Fin.ext_iff]

private theorem lemkeConeVec_lemkeZ0Var (n N : ℕ) (t : K) :
    lemkeConeVec n N t (lemkeZ0Var n) = t := by
  dsimp only [lemkeConeVec]
  rw [dite_eq_right (by grind), dite_eq_right (by grind)]

private theorem lemkeConeVec_pairVar_self (n N : ℕ) (t : K) (i : Fin n) :
    lemkeConeVec n N t (lemkePairVar i (Simplex.KleeMinty.flipped N i.val)) =
      lemkeConeX n N t i := by
  cases hf : Simplex.KleeMinty.flipped N i.val <;>
    simp [lemkePairVar, compW, compZ, grayBasis, hf]

private theorem lemkeConeVec_isSolution (n N : ℕ) (t : K) :
    (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)).IsSolution (lemkeConeVec n N t) := by
  rw [isSolution_lemkeInitDict_iff]
  intro i
  have hi := congrFun (compW_sub_mulVec_compZ_upperBasicVal (murtyUpperMatrix_diag (2 : K) n)
    (fun _ _ h => murtyUpperMatrix_of_gt (2 : K) n h)
    (fun j => murtyScaledRhs (2 : K) n j + t) (grayBasis n N)) i
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct] at hi
  simp only [murtyLCP, lemkeConeVec_lemkeWVar, lemkeConeVec_lemkeZVar, lemkeConeVec_lemkeZ0Var,
    one_mul]
  rw [add_right_comm, ← hi, sub_add_cancel]

private theorem lemkeConeVec_vanish_off_basis {n k : ℕ} {r : Fin n}
    (hr1 : k.testBit r.val = true) (hlow : ∀ l < r.val, k.testBit l = false)
    (t : K) {v : Fin (n + n + 1)} (hv : v ∉ lemkeBasis n k)
    (hvs : v ≠ lemkePairVar r (Simplex.KleeMinty.flipped k r.val)) :
    lemkeConeVec n k t v = 0 := by
  rcases lemkeVar_cases v with rfl | ⟨i, b, rfl⟩
  · exact absurd ((mem_lemkeBasis_iff hr1 hlow _).mpr (Or.inl rfl)) hv
  · by_cases hbf : b = Simplex.KleeMinty.flipped k i.val
    · subst hbf
      exfalso
      by_cases hir : i = r
      · exact hvs (hir ▸ rfl)
      · exact hv ((mem_lemkeBasis_iff hr1 hlow _).mpr (Or.inr ⟨i, hir, rfl⟩))
    · cases b <;> cases hf : Simplex.KleeMinty.flipped k i.val <;>
        simp_all [lemkePairVar, compZ, compW, grayBasis]

private theorem two_pow_mul_sub {n : ℕ} (i : Fin n) :
    (2 : K) ^ i.val * (2 : K) ^ (n - 1 - i.val) = (2 : K) ^ (n - 1) := by
  rw [← pow_add, show i.val + (n - 1 - i.val) = n - 1 by omega]

private theorem pos_of_testBit_true {k r : ℕ} (hr : k.testBit r = true) : 0 < k :=
  Nat.pos_of_ne_zero fun h0 => by simp [h0] at hr

private theorem odd_coeff_decomp (N i : ℕ) :
    2 ^ i * (2 * (N / 2 ^ (i + 1)) + 1) + N % 2 ^ i + 2 ^ i * (N.testBit i).toNat =
      N + 2 ^ i := by
  have hdiv := Nat.div_add_mod N (2 ^ (i + 1))
  rw [Nat.mod_pow_succ, ← Nat.toNat_testBit] at hdiv
  have hmul : 2 ^ i * (2 * (N / 2 ^ (i + 1)) + 1) = 2 ^ (i + 1) * (N / 2 ^ (i + 1)) + 2 ^ i := by
    rw [Nat.pow_succ]
    ring
  omega

private theorem odd_coeff_eq_add_one {N j : ℕ} (hj : N.testBit j = false)
    (hlow : ∀ l < j, N.testBit l = true) :
    2 ^ j * (2 * (N / 2 ^ (j + 1)) + 1) = N + 1 := by
  have hmod : N % 2 ^ j = 2 ^ j - 1 := Nat.eq_of_testBit_eq fun l => by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hl : l < j <;> simp [hl, hlow]
  have h := odd_coeff_decomp N j
  have hpos := Nat.one_le_two_pow (n := j)
  simp only [hj, Bool.toNat_false, mul_zero, add_zero, hmod] at h
  omega

private theorem odd_coeff_eq_self {N r : ℕ} (hr : N.testBit r = true)
    (hlow : ∀ l < r, N.testBit l = false) :
    2 ^ r * (2 * (N / 2 ^ (r + 1)) + 1) = N := by
  have hmod : N % 2 ^ r = 0 := Nat.eq_of_testBit_eq fun l => by
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hl : l < r <;> simp [hl, hlow]
  have h := odd_coeff_decomp N r
  simp only [hr, Bool.toNat_true, mul_one, hmod, add_zero] at h
  omega

private theorem odd_coeff_gt_add_one {N j i : ℕ} (hj : N.testBit j = false)
    (hi : N.testBit i = false) (hji : j < i) :
    N + 1 < 2 ^ i * (2 * (N / 2 ^ (i + 1)) + 1) := by
  have hne : N % 2 ^ i ≠ 2 ^ i - 1 := fun heq => by
    have hb := congrArg (fun m => m.testBit j) heq
    simp [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hji, hj] at hb
  have h := odd_coeff_decomp N i
  have hlt := Nat.mod_lt N (Nat.two_pow_pos i)
  simp only [hi, Bool.toNat_false, mul_zero, add_zero] at h
  omega

private theorem exists_lowest_one {N : ℕ} (hN : 0 < N) :
    ∃ r, N.testBit r = true ∧ ∀ l < r, N.testBit l = false := by
  have hex : ∃ r, N.testBit r = true := by
    by_contra h
    push Not at h
    exact hN.ne' (Nat.eq_of_testBit_eq fun k => by simp [Bool.eq_false_iff.mpr (h k)])
  classical
  exact ⟨Nat.find hex, Nat.find_spec hex, fun l hl => Bool.eq_false_iff.mpr (Nat.find_min hex hl)⟩

private theorem lemkeCone_coord_nonneg_iff [LinearOrder K] [IsStrictOrderedRing K]
    {n N : ℕ} (hN : N < 2 ^ n) (t : K) (i : Fin n) :
    0 ≤ upperBasicVal (murtyUpperMatrix (2 : K) n)
        (fun j => murtyScaledRhs (2 : K) n j + t) (grayBasis n N) i ↔
      if N.testBit i.val then
        ((2 ^ i.val * (2 * (N / 2 ^ (i.val + 1)) + 1) : ℕ) : K) * t ≤ (2 : K) ^ (n - 1)
      else
        (2 : K) ^ (n - 1) ≤ ((2 ^ i.val * (2 * (N / 2 ^ (i.val + 1)) + 1) : ℕ) : K) * t := by
  rw [lemkeConeVal_eq hN t i]
  have hpow_pos : (0 : K) < (2 : K) ^ i.val := pow_pos (by norm_num) _
  cases hbi : N.testBit i.val <;>
    simp only [Simplex.KleeMinty.bitSign, hbi, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
      neg_neg, one_mul, neg_nonneg, sub_nonpos, sub_nonneg] <;>
    rw [← mul_le_mul_iff_right₀ hpow_pos] <;>
    simp only [← mul_assoc, two_pow_mul_sub i, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

end MurtyTracePrivate

/-- **Exact Lemke cone interval:** for `N < 2 ^ n`, the ray `q_2 + t • 1` lies in the
nonnegative complementary cone of `grayBasis n N` iff `(N + 1) * t ≥ 2 ^ (n - 1)` (when
`N < 2 ^ n - 1`) and `N * t ≤ 2 ^ (n - 1)` (when `0 < N`). -/
theorem lemkeCone_nonneg_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n N : ℕ} (hN : N < 2 ^ n) (t : K) :
    (∀ i : Fin n, 0 ≤ upperBasicVal (murtyUpperMatrix (2 : K) n)
      (fun j => murtyScaledRhs (2 : K) n j + t) (grayBasis n N) i) ↔
      (N < 2 ^ n - 1 → (2 : K) ^ (n - 1) / ((N + 1 : ℕ) : K) ≤ t) ∧
      (0 < N → t ≤ (2 : K) ^ (n - 1) / (N : K)) := by
  constructor
  · intro hall
    refine ⟨fun hNlt => ?_, fun hNpos => ?_⟩
    · obtain ⟨j, hj_lt, hj0, hlow⟩ := Nat.exists_lowest_zero hNlt
      have hj := (lemkeCone_coord_nonneg_iff hN t ⟨j, hj_lt⟩).mp (hall ⟨j, hj_lt⟩)
      simp only [hj0, Bool.false_eq_true, ↓reduceIte, odd_coeff_eq_add_one hj0 hlow] at hj
      exact (div_le_iff₀' (Nat.cast_pos.mpr (Nat.succ_pos N))).mpr hj
    · obtain ⟨r, hr1, hlow⟩ := exists_lowest_one hNpos
      have hr_lt : r < n := not_le.mp fun hge => Bool.false_ne_true <|
        (Nat.testBit_lt_two_pow (lt_of_lt_of_le hN
          (Nat.pow_le_pow_right Nat.two_pos hge))).symm.trans hr1
      have hr := (lemkeCone_coord_nonneg_iff hN t ⟨r, hr_lt⟩).mp (hall ⟨r, hr_lt⟩)
      simp only [hr1, ↓reduceIte, odd_coeff_eq_self hr1 hlow] at hr
      exact (le_div_iff₀' (Nat.cast_pos.mpr hNpos)).mpr hr
  · rintro ⟨hlo, hhi⟩ i
    rw [lemkeCone_coord_nonneg_iff hN t i]
    have hdec := odd_coeff_decomp N i.val
    cases hbi : N.testBit i.val
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hNlt : N < 2 ^ n - 1 := lt_of_le_of_ne (Nat.le_sub_one_of_lt hN) fun h => by
        simp [h, Nat.testBit_two_pow_sub_one, i.isLt] at hbi
      have hpos : (0 : K) < ((N + 1 : ℕ) : K) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have ht_ge : (2 : K) ^ (n - 1) ≤ ((N + 1 : ℕ) : K) * t := (div_le_iff₀' hpos).mp (hlo hNlt)
      have hle_coeff : N + 1 ≤ 2 ^ i.val * (2 * (N / 2 ^ (i.val + 1)) + 1) := by
        have hlt := Nat.mod_lt N (Nat.two_pow_pos i.val)
        simp only [hbi, Bool.toNat_false, mul_zero, add_zero] at hdec
        omega
      exact le_trans ht_ge (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle_coeff)
        (le_trans (div_nonneg (pow_nonneg (by norm_num) _) hpos.le) (hlo hNlt)))
    · simp only [↓reduceIte]
      have hNpos : 0 < N := pos_of_testBit_true hbi
      have hle_coeff : 2 ^ i.val * (2 * (N / 2 ^ (i.val + 1)) + 1) ≤ N := by
        simp only [hbi, Bool.toNat_true, mul_one] at hdec
        omega
      by_cases ht0 : 0 ≤ t
      · exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle_coeff) ht0)
          ((le_div_iff₀' (Nat.cast_pos.mpr hNpos)).mp (hhi hNpos))
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
          (le_of_lt (not_le.mp ht0))) (pow_nonneg (by norm_num) _)

section MurtyTraceDictPrivate

variable {K : Type*} [Field K]

private structure LemkeDictRead {n k : ℕ} (r : Fin n)
    (D : Simplex.Dictionary (Fin (n + n + 1)) K) : Prop where
  s_notMem : lemkePairVar r (Simplex.KleeMinty.flipped k r.val) ∉ D.basis
  rhs_z0 : D.rhs (lemkeZ0Var n) = (2 : K) ^ (n - 1) / (k : K)
  coeff_z0 : D.coeff (lemkeZ0Var n) (lemkePairVar r (Simplex.KleeMinty.flipped k r.val)) =
    -((2 : K) ^ r.val / (k : K))
  other : ∀ i : Fin n, i ≠ r →
    D.rhs (lemkePairVar i (Simplex.KleeMinty.flipped k i.val)) =
      lemkeConeVec n k ((2 : K) ^ (n - 1) / (k : K))
        (lemkePairVar i (Simplex.KleeMinty.flipped k i.val)) ∧
    D.coeff (lemkePairVar i (Simplex.KleeMinty.flipped k i.val))
        (lemkePairVar r (Simplex.KleeMinty.flipped k r.val)) =
      (-Simplex.KleeMinty.bitSign k i.val) *
        ((2 * (k / 2 ^ (i.val + 1)) + 1 : ℕ) : K) * ((2 : K) ^ r.val / (k : K))

private theorem lemkeLeaving_of_strict_min {n : ℕ} [LinearOrder K]
    {D : Simplex.Dictionary (Fin (n + n + 1)) K} {s v₀ : Fin (n + n + 1)}
    (hv₀ : v₀ ∈ D.basis) (hneg : D.coeff v₀ s < 0)
    (hstrict : ∀ v ∈ D.basis, D.coeff v s < 0 → v ≠ v₀ → D.ratio s v₀ < D.ratio s v) :
    lemkeLeaving D s = some v₀ := by
  unfold lemkeLeaving
  by_cases hmem : lemkeZ0Var n ∈ D.minRatioCandidates s
  · simp only [hmem, ↓reduceIte, Option.some.injEq]
    by_contra hne
    simp only [Simplex.Dictionary.minRatioCandidates, Simplex.Dictionary.leavingCandidates,
      Finset.mem_filter] at hmem
    have hle := hmem.2 v₀ ⟨hv₀, hneg⟩
    exact (hstrict _ hmem.1.1 hmem.1.2 hne).not_ge hle
  · simp only [hmem, ↓reduceIte]
    exact D.blandLeaving_eq_some_iff.mpr ⟨hv₀, hneg,
      fun v hv hcv => if h : v = v₀ then h ▸ le_rfl else (hstrict v hv hcv h).le,
      fun v hv hcv heq => by
        by_contra hne
        exact lt_irrefl _ (heq ▸ hstrict v hv hcv (ne_of_lt (not_le.mp hne)))⟩

section OrderedTrace

variable [LinearOrder K] [IsStrictOrderedRing K]

private theorem lemkeDict_read_rhs_and_coeff {n k : ℕ} (hklt : k < 2 ^ n)
    {r : Fin n} (hr1 : k.testBit r.val = true) (hlow : ∀ l < r.val, k.testBit l = false)
    {D : Simplex.Dictionary (Fin (n + n + 1)) K}
    (heq : D.Equivalent (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)))
    (hbasis : D.basis = lemkeBasis n k) : LemkeDictRead (k := k) r D := by
  set s := lemkePairVar r (Simplex.KleeMinty.flipped k r.val)
  set tk : K := (2 : K) ^ (n - 1) / (k : K)
  set δ : K := (2 : K) ^ r.val / (k : K)
  have hs_not : s ∉ D.basis := by
    rw [hbasis, mem_lemkeBasis_iff hr1 hlow]
    rintro (h1 | ⟨i, hir, h2⟩)
    · exact lemkePairVar_ne_lemkeZ0Var r _ h1
    · exact hir (lemkePairVar_inj h2).1.symm
  have hline (t : K) {v : Fin (n + n + 1)} (hv : v ∈ D.basis) :
      lemkeConeVec n k t v = D.rhs v + D.coeff v s * lemkeConeVec n k t s := by
    have hrow := ((heq.isSolution_iff _).mpr (lemkeConeVec_isSolution n k t)) v hv
    rwa [Finset.sum_eq_single_of_mem s (Finset.mem_compl.mpr hs_not) fun u hu hus => by
      rw [lemkeConeVec_vanish_off_basis hr1 hlow t (hbasis ▸ Finset.mem_compl.mp hu) hus,
        mul_zero]] at hrow
  have hpowr_ne : (2 : K) ^ r.val ≠ 0 := pow_ne_zero r.val (by norm_num)
  have hk_ne : (k : K) ≠ 0 := Nat.cast_ne_zero.mpr (pos_of_testBit_true hr1).ne'
  have hs_eval (t : K) :
      lemkeConeVec n k t s = ((2 : K) ^ (n - 1) - (k : K) * t) / (2 : K) ^ r.val := by
    have hodd : (2 : K) ^ r.val * ((2 * (k / 2 ^ (r.val + 1)) + 1 : ℕ) : K) = (k : K) := by
      exact_mod_cast odd_coeff_eq_self hr1 hlow
    rw [lemkeConeVec_pairVar_self, lemkeConeX, lemkeConeVal_eq hklt]
    simp only [Simplex.KleeMinty.bitSign, hr1, ↓reduceIte, neg_neg, one_mul]
    rw [eq_div_iff hpowr_ne, sub_mul, mul_comm _ ((2 : K) ^ r.val), two_pow_mul_sub r, ← hodd]
    ring
  have hs_tk : lemkeConeVec n k tk s = 0 := by
    rw [hs_eval, mul_div_cancel₀ _ hk_ne, sub_self, zero_div]
  have hs_t1 : lemkeConeVec n k (tk - δ) s = 1 := by
    rw [hs_eval, mul_sub, mul_div_cancel₀ _ hk_ne, mul_div_cancel₀ _ hk_ne, sub_sub_cancel,
      div_self hpowr_ne]
  have hrhs_eq {v : Fin (n + n + 1)} (hv : v ∈ D.basis) : D.rhs v = lemkeConeVec n k tk v := by
    have h := hline tk hv
    rw [hs_tk, mul_zero, add_zero] at h
    exact h.symm
  have hcoeff_eq {v : Fin (n + n + 1)} (hv : v ∈ D.basis) :
      D.coeff v s = lemkeConeVec n k (tk - δ) v - lemkeConeVec n k tk v := by
    have h := hline (tk - δ) hv
    rw [hs_t1, mul_one, hrhs_eq hv] at h
    linarith
  have hz0_mem : lemkeZ0Var n ∈ D.basis :=
    hbasis ▸ (mem_lemkeBasis_iff hr1 hlow _).mpr (Or.inl rfl)
  refine ⟨hs_not, by rw [hrhs_eq hz0_mem, lemkeConeVec_lemkeZ0Var], ?_, fun i hir => ?_⟩
  · rw [hcoeff_eq hz0_mem, lemkeConeVec_lemkeZ0Var, lemkeConeVec_lemkeZ0Var]
    ring
  · have hvi_mem : lemkePairVar i (Simplex.KleeMinty.flipped k i.val) ∈ D.basis :=
      hbasis ▸ (mem_lemkeBasis_iff hr1 hlow _).mpr (Or.inr ⟨i, hir, rfl⟩)
    refine ⟨hrhs_eq hvi_mem, ?_⟩
    rw [hcoeff_eq hvi_mem, lemkeConeVec_pairVar_self, lemkeConeVec_pairVar_self,
      lemkeConeX, lemkeConeVal_eq hklt, lemkeConeX, lemkeConeVal_eq hklt]
    ring

private theorem lemkeDict_coeff_neg_and_ratio {n k : ℕ} (hkpos : 0 < k) (hklt : k < 2 ^ n)
    {r i : Fin n} {D : Simplex.Dictionary (Fin (n + n + 1)) K} (hread : LemkeDictRead (k := k) r D)
    (hir : i ≠ r) :
    let s := lemkePairVar r (Simplex.KleeMinty.flipped k r.val)
    let vi := lemkePairVar i (Simplex.KleeMinty.flipped k i.val)
    (D.coeff vi s < 0 ↔ k.testBit i.val = false) ∧
    (k.testBit i.val = false →
      D.ratio s vi =
        ((2 : K) ^ (n - 1) / (k : K) - (2 : K) ^ (n - 1) /
          ((2 ^ i.val * (2 * (k / 2 ^ (i.val + 1)) + 1) : ℕ) : K)) /
          ((2 : K) ^ r.val / (k : K))) := by
  intro s vi
  obtain ⟨hrhs, hcoeff⟩ := hread.other i hir
  have hδ_pos : (0 : K) < (2 : K) ^ r.val / (k : K) :=
    div_pos (pow_pos (by norm_num) _) (Nat.cast_pos.mpr hkpos)
  have hodd_pos : (0 : K) < ((2 * (k / 2 ^ (i.val + 1)) + 1 : ℕ) : K) :=
    Nat.cast_pos.mpr (Nat.succ_pos _)
  constructor
  · rw [hcoeff]
    have hprod := mul_pos hodd_pos hδ_pos
    cases hbi : k.testBit i.val <;>
      simp only [Simplex.KleeMinty.bitSign, hbi, Bool.false_eq_true, ↓reduceIte, neg_mul,
        one_mul, neg_neg, neg_lt_zero, Bool.true_eq_false, iff_true, iff_false, not_lt]
    · exact hprod
    · exact hprod.le
  · intro hi0
    unfold Simplex.Dictionary.ratio
    rw [hrhs, hcoeff, lemkeConeVec_pairVar_self, lemkeConeX, lemkeConeVal_eq hklt]
    simp only [Simplex.KleeMinty.bitSign, hi0, Bool.false_eq_true, ↓reduceIte, neg_mul, neg_neg]
    have hpowi_ne : (2 : K) ^ i.val ≠ 0 := pow_ne_zero i.val (by norm_num)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hden_ne : (2 : K) ^ i.val * ((2 * (k / 2 ^ (i.val + 1)) + 1 : ℕ) : K) ≠ 0 :=
      mul_ne_zero hpowi_ne hodd_pos.ne'
    field_simp [hδ_pos.ne', hodd_pos.ne', hpowi_ne, hden_ne]
    rw [← two_pow_mul_sub i]
    ring

private theorem lemkeDict_feasible {n k : ℕ} (hklt : k < 2 ^ n)
    {r : Fin n} (hr1 : k.testBit r.val = true) (hlow : ∀ l < r.val, k.testBit l = false)
    {D : Simplex.Dictionary (Fin (n + n + 1)) K} (hbasis : D.basis = lemkeBasis n k)
    (hread : LemkeDictRead (k := k) r D) : D.Feasible := by
  have hk_pos : (0 : K) < (k : K) := Nat.cast_pos.mpr (pos_of_testBit_true hr1)
  intro v hv
  rw [hbasis, mem_lemkeBasis_iff hr1 hlow] at hv
  rcases hv with rfl | ⟨i, hir, rfl⟩
  · rw [hread.rhs_z0]
    exact (div_pos (pow_pos (by norm_num) _) hk_pos).le
  · rw [(hread.other i hir).1, lemkeConeVec_pairVar_self]
    exact (lemkeCone_nonneg_iff hklt _).mpr
      ⟨fun _ => div_le_div_of_nonneg_left (pow_nonneg (by norm_num) _) hk_pos
        (Nat.cast_le.mpr (Nat.le_succ k)), fun _ => le_refl _⟩ i

private theorem lemkeDict_blandLeaving_lt {n k : ℕ} (hk_lt_top : k < 2 ^ n - 1)
    {r : Fin n} (hr1 : k.testBit r.val = true) (hlow : ∀ l < r.val, k.testBit l = false)
    {D : Simplex.Dictionary (Fin (n + n + 1)) K} (hbasis : D.basis = lemkeBasis n k)
    (hread : LemkeDictRead (k := k) r D) :
    let s := lemkePairVar r (Simplex.KleeMinty.flipped k r.val)
    ∃ j : Fin n, k.testBit j.val = false ∧ (∀ l < j.val, k.testBit l = true) ∧
      let vj := lemkePairVar j (Simplex.KleeMinty.flipped k j.val)
      vj ∈ D.basis ∧ D.coeff vj s < 0 ∧ lemkeLeaving D s = some vj := by
  intro s
  have hkpos : 0 < k := pos_of_testBit_true hr1
  have hklt : k < 2 ^ n := lt_of_lt_of_le hk_lt_top (Nat.sub_le _ _)
  have hδ_pos : (0 : K) < (2 : K) ^ r.val / (k : K) :=
    div_pos (pow_pos (by norm_num) _) (Nat.cast_pos.mpr hkpos)
  obtain ⟨j, hj_lt, hj0, hjlow⟩ := Nat.exists_lowest_zero hk_lt_top
  set jF : Fin n := ⟨j, hj_lt⟩
  set vj := lemkePairVar jF (Simplex.KleeMinty.flipped k j)
  have hjr : jF ≠ r := fun h =>
    Bool.false_ne_true (hj0.symm.trans ((congrArg (fun x : Fin n => k.testBit x.val) h).trans hr1))
  have hvj_mem : vj ∈ D.basis :=
    hbasis ▸ (mem_lemkeBasis_iff hr1 hlow _).mpr (Or.inr ⟨jF, hjr, rfl⟩)
  have hcr (i : Fin n) (hir : i ≠ r) := lemkeDict_coeff_neg_and_ratio hkpos hklt hread hir
  have hvj_neg : D.coeff vj s < 0 := (hcr jF hjr).1.mpr hj0
  refine ⟨jF, hj0, hjlow, hvj_mem, hvj_neg,
    lemkeLeaving_of_strict_min hvj_mem hvj_neg fun v hv hcv hne => ?_⟩
  rw [hbasis, mem_lemkeBasis_iff hr1 hlow] at hv
  have hrat_vj : D.ratio s vj =
      ((2 : K) ^ (n - 1) / (k : K) - (2 : K) ^ (n - 1) / ((k + 1 : ℕ) : K)) /
        ((2 : K) ^ r.val / (k : K)) := by
    rw [(hcr jF hjr).2 hj0, odd_coeff_eq_add_one hj0 hjlow]
  rcases hv with rfl | ⟨i, hir, rfl⟩
  · rw [hrat_vj, Simplex.Dictionary.ratio, hread.rhs_z0, hread.coeff_z0, neg_neg]
    apply div_lt_div_of_pos_right _ hδ_pos
    linarith [div_pos (pow_pos (by norm_num : (0 : K) < 2) (n - 1))
      (Nat.cast_pos (α := K).mpr (Nat.succ_pos k))]
  · have hi0 := (hcr i hir).1.mp hcv
    have hij : j < i.val := by
      have hneq : i.val ≠ j := fun h => hne (by rw [show i = jF from Fin.ext h])
      by_contra hle
      exact Bool.false_ne_true (hi0.symm.trans (hjlow i.val (by omega)))
    rw [hrat_vj, (hcr i hir).2 hi0]
    apply div_lt_div_of_pos_right _ hδ_pos
    linarith [div_lt_div_of_pos_left (pow_pos (by norm_num : (0 : K) < 2) (n - 1))
      (Nat.cast_pos.mpr (Nat.succ_pos k))
      (Nat.cast_lt (α := K).mpr (odd_coeff_gt_add_one hj0 hi0 hij))]

private theorem lemkeDict_blandLeaving_top {n k : ℕ} (hk_top : k = 2 ^ n - 1)
    {r : Fin n} (hr1 : k.testBit r.val = true) (hlow : ∀ l < r.val, k.testBit l = false)
    {D : Simplex.Dictionary (Fin (n + n + 1)) K} (hbasis : D.basis = lemkeBasis n k)
    (hread : LemkeDictRead (k := k) r D) :
    let s := lemkePairVar r (Simplex.KleeMinty.flipped k r.val)
    lemkeZ0Var n ∈ D.basis ∧ D.coeff (lemkeZ0Var n) s < 0 ∧
    (∀ v ∈ D.basis, D.coeff v s < 0 → v = lemkeZ0Var n) ∧
    lemkeLeaving D s = some (lemkeZ0Var n) := by
  intro s
  have hkpos : 0 < k := pos_of_testBit_true hr1
  have hklt : k < 2 ^ n := hk_top ▸ Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
  have hz0_mem : lemkeZ0Var n ∈ D.basis :=
    hbasis ▸ (mem_lemkeBasis_iff hr1 hlow _).mpr (Or.inl rfl)
  have hz0_neg : D.coeff (lemkeZ0Var n) s < 0 := by
    rw [hread.coeff_z0]
    linarith [div_pos (pow_pos (by norm_num : (0 : K) < 2) r.val) (Nat.cast_pos (α := K).mpr hkpos)]
  have hunique : ∀ v ∈ D.basis, D.coeff v s < 0 → v = lemkeZ0Var n := by
    intro v hv hcv
    rw [hbasis, mem_lemkeBasis_iff hr1 hlow] at hv
    rcases hv with rfl | ⟨i, hir, rfl⟩
    · rfl
    · have hi0 := (lemkeDict_coeff_neg_and_ratio hkpos hklt hread hir).1.mp hcv
      simp [hk_top, Nat.testBit_two_pow_sub_one, i.isLt] at hi0
  exact ⟨hz0_mem, hz0_neg, hunique,
    lemkeLeaving_of_strict_min hz0_mem hz0_neg fun v hv hcv hne => absurd (hunique v hv hcv) hne⟩

end OrderedTrace

private theorem testBit_add_one_lowest_one {k j : ℕ} (hj0 : k.testBit j = false)
    (hjlow : ∀ l < j, k.testBit l = true) :
    (k + 1).testBit j = true ∧ ∀ l < j, (k + 1).testBit l = false :=
  ⟨by simp [Nat.testBit_add_one_of_lowest hj0 hjlow, hj0],
    fun l hl => by simp [Nat.testBit_add_one_of_lowest hj0 hjlow, le_of_lt hl, hjlow l hl]⟩

private theorem lemkeBasis_pivot {n k : ℕ} {r j : Fin n}
    (hr1 : k.testBit r.val = true) (hrlow : ∀ l < r.val, k.testBit l = false)
    (hj0 : k.testBit j.val = false) (hjlow : ∀ l < j.val, k.testBit l = true) :
    insert (lemkePairVar r (Simplex.KleeMinty.flipped k r.val))
      ((lemkeBasis n k).erase (lemkePairVar j (Simplex.KleeMinty.flipped k j.val))) =
    lemkeBasis n (k + 1) := by
  obtain ⟨hj1', hjlow'⟩ := testBit_add_one_lowest_one hj0 hjlow
  have hflip_eq (i : Fin n) (hij : i ≠ j) :
      Simplex.KleeMinty.flipped (k + 1) i.val = Simplex.KleeMinty.flipped k i.val := by
    rw [← Simplex.AvisChvatal.toggle_of_lowest_zero hj0 hjlow, Simplex.AvisChvatal.flipped_toggle,
      ite_eq_right (fun h => hij (Fin.ext h))]
  have hrj : r ≠ j := fun h => Bool.false_ne_true
    (hj0.symm.trans ((congrArg (fun x : Fin n => k.testBit x.val) h.symm).trans hr1))
  ext v
  rw [Finset.mem_insert, Finset.mem_erase, mem_lemkeBasis_iff hr1 hrlow,
    mem_lemkeBasis_iff hj1' hjlow']
  constructor
  · rintro (rfl | ⟨hne, rfl | ⟨i, hir, rfl⟩⟩)
    · exact Or.inr ⟨r, hrj, by simp [lemkePairVar, hflip_eq r hrj]⟩
    · exact Or.inl rfl
    · have hij : i ≠ j := fun h => hne (h ▸ rfl)
      exact Or.inr ⟨i, hij, by simp [hflip_eq i hij]⟩
  · rintro (rfl | ⟨i, hij, rfl⟩)
    · exact Or.inr ⟨(lemkePairVar_ne_lemkeZ0Var j _).symm, Or.inl rfl⟩
    · rw [hflip_eq i hij]
      by_cases hir : i = r
      · exact hir ▸ Or.inl rfl
      · exact Or.inr ⟨fun h => hij (lemkePairVar_inj h).1, Or.inr ⟨i, hir, rfl⟩⟩

end MurtyTraceDictPrivate

/-- The initial Lemke pivot on `(murtyLCP 2 n, 1)` (`n ≥ 1`), swapping `w_0` for `z_0`, produces
a dictionary equivalent to `lemkeInitDict` with almost-complementary basis `lemkeBasis n 1`. -/
theorem lemkeInitPivot_murty {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    let D0 := lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)
    let D1 := D0.pivot (lemkeWVar ⟨0, hn⟩) (lemkeZ0Var n)
    D1.Equivalent D0 ∧ D1.basis = lemkeBasis n 1 := by
  set D0 := lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)
  refine ⟨(D0.equivalent_pivot (lemkeWVar_mem_lemkeInitDict _ _ ⟨0, hn⟩)
      (lemkeZ0Var_notMem_lemkeInitDict _ _)
      ((lemkeInitDict_coeff_z0 (murtyLCP (2 : K) n) (fun _ => 1) ⟨0, hn⟩).symm ▸
        one_ne_zero)).symm, ?_⟩
  have hfl_one (i : Fin n) (hi0 : i ≠ ⟨0, hn⟩) : Simplex.KleeMinty.flipped 1 i.val = false := by
    have hlt (m : ℕ) (hm : 1 ≤ m) : (1 : ℕ).testBit m = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right Nat.two_pos hm))
    have hival : 1 ≤ i.val := Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
    simp [Simplex.KleeMinty.flipped, hlt i.val hival, hlt (i.val + 1) (by omega)]
  ext v
  rw [Simplex.Dictionary.mem_pivot_basis,
    mem_lemkeBasis_iff (r := ⟨0, hn⟩) (by decide : (1 : ℕ).testBit 0 = true)
      (fun _ hl => absurd hl (Nat.not_lt_zero _)), mem_lemkeInitDict_basis]
  constructor
  · rintro (rfl | ⟨⟨i, rfl⟩, hne0⟩)
    · exact Or.inl rfl
    · have hi0 : i ≠ ⟨0, hn⟩ := fun h => hne0 (h ▸ rfl)
      exact Or.inr ⟨i, hi0, by simp [lemkePairVar, hfl_one i hi0]⟩
  · rintro (rfl | ⟨i, hi0, rfl⟩)
    · exact Or.inl rfl
    · simp only [lemkePairVar, hfl_one i hi0, Bool.false_eq_true, ↓reduceIte]
      exact Or.inr ⟨⟨i, rfl⟩, fun h => hi0 (by grind [Fin.ext_iff])⟩

/-- Step-by-step trace invariant of `lemkeLoop` on `(murtyLCP 2 n, 1)` starting from any step
`k < 2 ^ n` with lowest set bit `r` and equivalent dictionary `D` having basis
`lemkeBasis n k`. -/
theorem lemkeLoop_murty_spec {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} :
    ∀ (f k : ℕ), k < 2 ^ n → ∀ (r : Fin n),
      k.testBit r.val = true → (∀ l < r.val, k.testBit l = false) →
      ∀ (D : Simplex.Dictionary (Fin (n + n + 1)) K),
      D.Equivalent (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)) →
      D.basis = lemkeBasis n k →
      let s := if Simplex.KleeMinty.flipped k r.val then lemkeZVar r else lemkeWVar r
      (k + f < 2 ^ n →
        ∃ D' s', lemkeLoop D s f = .outOfFuel D' s' ∧
          D'.Equivalent (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)) ∧
          D'.Feasible ∧
          D'.basis = lemkeBasis n (k + f) ∧
          D'.rhs (lemkeZ0Var n) = (2 : K) ^ (n - 1) / ((k + f : ℕ) : K)) ∧
      (2 ^ n ≤ k + f →
        ∃ D', lemkeLoop D s f = .solved D' ∧
          D'.Equivalent (lemkeInitDict (murtyLCP (2 : K) n) (fun _ => 1)) ∧
          D'.Feasible ∧
          lemkeZ0Var n ∉ D'.basis) := by
  intro f k hklt r hr1 hlow D heq hbasis s
  have hz0 : lemkeZ0Var n ∈ D.basis :=
    hbasis ▸ (mem_lemkeBasis_iff hr1 hlow _).mpr (Or.inl rfl)
  have hread := lemkeDict_read_rhs_and_coeff hklt hr1 hlow heq hbasis
  have hfeas := lemkeDict_feasible hklt hr1 hlow hbasis hread
  cases f with
  | zero =>
    exact ⟨fun _ => ⟨D, s, by simp [lemkeLoop, hz0], heq, hfeas, by simp [hbasis],
      by simp [hread.rhs_z0]⟩, fun h => by omega⟩
  | succ f =>
    by_cases htop : k = 2 ^ n - 1
    · obtain ⟨hz0_mem, hz0_neg, hunique, hleave⟩ :=
        lemkeDict_blandLeaving_top htop hr1 hlow hbasis hread
      refine ⟨fun h => by omega, fun _ => ?_⟩
      set D' := D.pivot (lemkeZ0Var n) s
      have hloop : lemkeLoop D s (f + 1) = .solved D' := by
        rw [lemkeLoop, ite_eq_right (not_not.mpr hz0), hleave]
        simp [D']
      exact ⟨D', hloop, (D.equivalent_pivot hz0_mem hread.s_notMem hz0_neg.ne).symm.trans heq,
        D.feasible_pivot hfeas hz0_mem hread.s_notMem hz0_neg fun v hv hcv => by
          rw [hunique v hv hcv],
        D.mem_pivot_basis.not.mpr <|
          not_or.mpr ⟨(lemkePairVar_ne_lemkeZ0Var r _).symm, fun ⟨_, h⟩ => h rfl⟩⟩
    · obtain ⟨j, hj0, hjlow, hvj_mem, hvj_neg, hleave⟩ :=
        lemkeDict_blandLeaving_lt (by omega) hr1 hlow hbasis hread
      set vj := lemkePairVar j (Simplex.KleeMinty.flipped k j.val)
      set D' := D.pivot vj s
      have hcomp_vj : lemkeComp vj = lemkePairVar j (Simplex.KleeMinty.flipped (k + 1) j.val) := by
        rw [lemkeComp_pairVar]
        congr 1
        rw [← Simplex.AvisChvatal.toggle_of_lowest_zero hj0 hjlow,
          Simplex.AvisChvatal.flipped_toggle, ite_eq_left rfl]
      have hloop : lemkeLoop D s (f + 1) =
          lemkeLoop D' (lemkePairVar j (Simplex.KleeMinty.flipped (k + 1) j.val)) f := by
        rw [lemkeLoop, ite_eq_right (not_not.mpr hz0), hleave]
        dsimp only
        rw [ite_eq_right (lemkePairVar_ne_lemkeZ0Var j _), hcomp_vj]
      obtain ⟨hj1', hjlow'⟩ := testBit_add_one_lowest_one hj0 hjlow
      have hbasis' : D'.basis = lemkeBasis n (k + 1) := by
        rw [Simplex.Dictionary.pivot_basis, hbasis]
        exact lemkeBasis_pivot hr1 hlow hj0 hjlow
      have hrec := lemkeLoop_murty_spec f (k + 1) (by omega) j hj1' hjlow' D'
        ((D.equivalent_pivot hvj_mem hread.s_notMem hvj_neg.ne).symm.trans heq) hbasis'
      rw [hloop, show k + (f + 1) = k + 1 + f by omega]
      exact hrec

end Cslib.Algorithms.Lean.LCP
