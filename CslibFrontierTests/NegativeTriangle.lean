/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Algorithms.Lean.Query.FreeM.CostHom
import CslibFrontier.Algorithms.Lean.Query.ShortestPaths.NegTriangleSubcubic
import Mathlib.Data.Fin.VecNotation

/-!
# Negative triangles and the (min,+) product

Kernel-checked instances of the negative triangle predicates (a graph with a negative triangle and
one without); runs of the schoolbook detector, of finding by halving, of the blocking program, of
the binary search and of the composed `FreeM` call-count program over `MinTropical (WithTop ℤ)`
with the honest oracle, with query counts; general theorem instantiations with the schoolbook
detector; and checked boundary witnesses with strictly bounded-weight detectors/APNT subroutines
whose correctness or cost fails outside the queried weight range `[-M, M]` / `[-(W + 1), W + 1]`.
-/

namespace CslibFrontierTests.NegativeTriangle

open MinTropical Cslib Cslib.Query Cslib.Algorithms.ShortestPaths

/-- Weights in `ℤ ∪ {∞}`, with `0 = ∞` (no edge) and `1 = 0`. -/
abbrev T := MinTropical (WithTop ℤ)

/-- The honest oracle: an addition query is a minimum, a multiplication query adds weights. -/
def oracle : {ι : Type} → ArithQuery T ι → ι
  | _, .add a b => a + b
  | _, .sub a _ => a
  | _, .mul a b => a * b

theorem oracle_add (a b : T) : oracle (.add a b) = a + b := rfl
theorem oracle_mul (a b : T) : oracle (.mul a b) = a * b := rfl

/-- The finite weight `x`. -/
def w (x : ℤ) : T := trop (x : WithTop ℤ)

instance (n : ℕ) : DecidableEq (Matrix (Fin n) (Fin n) T) :=
  inferInstanceAs (DecidableEq (Fin n → Fin n → T))

/-- `I`–`K` weights: `0–0` is `1`, `1–1` is `-3`, no edge `0–1`, and `1–0` is `2`. -/
def A₂ : Matrix (Fin 2) (Fin 2) T := Matrix.of ![![w 1, 0], ![w 2, w (-3)]]

/-- `K`–`J` weights. -/
def B₂ : Matrix (Fin 2) (Fin 2) T := Matrix.of ![![w 4, 0], ![w (-1), w 5]]

/-- The (min,+) product: `(A₂ * B₂) 1 0 = min (2 + 4, -3 - 1) = -4`. -/
def P₂ : Matrix (Fin 2) (Fin 2) T := Matrix.of ![![w 5, 0], ![w (-4), w 2]]

/-- With `C 1 0 = 3`, the triangle `(1, 0, 1)` has weight `-3 - 1 + 3 = -1 < 0`. -/
def Cyes : Matrix (Fin 2) (Fin 2) T := Matrix.of ![![w 0, w 0], ![w 3, w 0]]

/-- With `C = 5`, every triangle has weight at least `1`. -/
def Cno : Matrix (Fin 2) (Fin 2) T := Matrix.of ![![w 5, w 5], ![w 5, w 5]]

/-! ### The predicates -/

example : A₂ * B₂ = P₂ := by decide +kernel
example : IsNegTriangle A₂ B₂ Cyes 1 0 1 := by decide +kernel
example : ¬ IsNegTriangle A₂ B₂ Cyes 1 0 0 := by decide +kernel
example : OnNegTriangle A₂ B₂ Cyes 1 0 := by decide +kernel
example : ¬ OnNegTriangle A₂ B₂ Cyes 0 0 := by decide +kernel
example : HasNegTriangle A₂ B₂ Cyes := by decide +kernel
example : ¬ HasNegTriangle A₂ B₂ Cno := by decide +kernel
/-- A decidable test for `FiniteEntriesBounded`. -/
theorem finiteEntriesBounded_of {n : ℕ} {P : Matrix (Fin n) (Fin n) T} {W : ℕ}
    (h : ∀ i j, untrop (P i j) ≠ ⊤ → |(untrop (P i j)).untopD 0| ≤ W) :
    FiniteEntriesBounded P W := fun i j x hx => by
  have := h i j (by rw [hx]; exact WithTop.coe_ne_top)
  rwa [hx, WithTop.untopD_coe] at this

theorem bounded_P₂ : FiniteEntriesBounded P₂ 5 := finiteEntriesBounded_of (by decide +kernel)
example : ¬ FiniteEntriesBounded P₂ 4 := fun h => by
  have := h 0 0 5 rfl
  norm_num at this

/-! ### Runs and query counts -/

/-- The schoolbook detector: one schoolbook product, `8` multiplications and `4` additions. -/
example : (negTriViaMinPlus (schoolbookMatMul 2 2 2) A₂ B₂ Cyes).eval oracle = true := by
  decide +kernel
example : (negTriViaMinPlus (schoolbookMatMul 2 2 2) A₂ B₂ Cno).eval oracle = false := by
  decide +kernel
example : (negTriViaMinPlus (schoolbookMatMul 2 2 2) A₂ B₂ Cyes).countQueries oracle = 12 := by
  decide +kernel

/-- The schoolbook detector on parts of every size. -/
def det : (m : ℕ) → Matrix (Fin m) (Fin m) T → Matrix (Fin m) (Fin m) T →
    Matrix (Fin m) (Fin m) T → FreeM (ArithQuery T) Bool :=
  fun m => negTriViaMinPlus (schoolbookMatMul m m m)

/-- Finding by halving (`L = 1`) finds the unique negative triangle with `8 + 1` calls of the
detector on parts of size `1`, one multiplication each. -/
example : (findNegTri det 1 A₂ B₂ Cyes).eval oracle = some (1, 0, 1) := by decide +kernel
example : (findNegTri det 1 A₂ B₂ Cno).eval oracle = none := by decide +kernel
example : (findNegTri det 1 A₂ B₂ Cyes).countQueries oracle = 9 := by decide +kernel

/-- The blocking reduction with `2` blocks of size `1`: only the pair `(1, 0)` is on a negative
triangle. Each of the `8` block triples is drained with one unsuccessful call, and one call
succeeds. -/
example : (allPairsNegTri (t := 2) (κ := Fin 1) (fun A B C => findNegTri det 0 A B C)
    (A₂.submatrix finProdFinEquiv finProdFinEquiv) (B₂.submatrix finProdFinEquiv finProdFinEquiv)
    (Cyes.submatrix finProdFinEquiv finProdFinEquiv)).eval oracle =
      fun x y => decide (finProdFinEquiv x = 1 ∧ finProdFinEquiv y = 0) := by
  decide +kernel
example : (allPairsNegTri (t := 2) (κ := Fin 1) (fun A B C => findNegTri det 0 A B C)
    (A₂.submatrix finProdFinEquiv finProdFinEquiv) (B₂.submatrix finProdFinEquiv finProdFinEquiv)
    (Cyes.submatrix finProdFinEquiv finProdFinEquiv)).countQueries oracle = 9 := by
  decide +kernel

/-- The honest all-pairs subroutine, issuing no queries. -/
def apnt (A B C : Matrix (Fin 2) (Fin 2) T) : FreeM (ArithQuery T) (Fin 2 → Fin 2 → Bool) :=
  pure fun i j => decide (OnNegTriangle A B C i j)

/-- The binary search recovers `A₂ * B₂` with `⌈log₂ 12⌉ = 4` calls. -/
example : (minPlusViaAPNT 5 apnt A₂ B₂).eval oracle = P₂ := by decide +kernel

/-- The bound matters: `(A₂ * B₂) 0 0 = 5`, and the search on `[-4, 4] ∪ {⊤}` gets it wrong. -/
example : (minPlusViaAPNT 4 apnt A₂ B₂).eval oracle ≠ P₂ := by decide +kernel

/-- **The whole reduction**: the (min,+) product `A₂ * B₂` with the schoolbook detector, with
blocks of size `1`, `3` blocks and `⌈log₂ 12⌉ = 4` rounds of binary search. -/
example : (minPlusViaNegTri det 5 A₂ B₂).eval oracle = P₂ := by decide +kernel
/-- `4` rounds of `27` unsuccessful calls, and `6` successful ones, of the detector on parts of
size `1` (one multiplication each). The general bound `cost_minPlusViaNegTri_le_of_det_cost_le`
gives `4 (3 ^ 3 + 3 ^ 2) = 144`. -/
example : (minPlusViaNegTri det 5 A₂ B₂).countQueries oracle = 114 := by decide +kernel

/-! ### The general theorems, instantiated -/

theorem bounded_A₂ : FiniteEntriesBounded A₂ 5 := finiteEntriesBounded_of (by decide +kernel)
theorem bounded_B₂ : FiniteEntriesBounded B₂ 5 := finiteEntriesBounded_of (by decide +kernel)

example : FiniteEntriesBounded (A₂.submatrix id id) 5 := bounded_A₂.submatrix id id
example : FiniteEntriesBounded (Matrix.of fun i j => if decide (i = j) then 0 else A₂ i j) 5 :=
  bounded_A₂.mask fun i j => decide (i = j)
example : FiniteEntriesBounded (padIsolated (negTriPad 2) (negTriPad 2) A₂) 5 :=
  bounded_A₂.padIsolated (negTriPad 2) (negTriPad 2)

example (n M : ℕ) (A B : Matrix (Fin n) (Fin n) T) (hA : FiniteEntriesBounded A M)
    (hB : FiniteEntriesBounded B M) : (minPlusViaNegTri det (2 * M) A B).eval oracle = A * B :=
  eval_minPlusViaNegTri_of_bounded oracle hA hB fun m A' B' C' _ _ _ =>
    eval_negTriViaMinPlus_schoolbook oracle oracle_add oracle_mul m A' B' C'

example : (minPlusViaNegTri det 5 A₂ B₂).eval oracle = A₂ * B₂ :=
  eval_minPlusViaNegTri oracle bounded_A₂ bounded_B₂
    ((show A₂ * B₂ = P₂ by decide +kernel) ▸ bounded_P₂)
    fun m A' B' C' _ _ _ =>
      eval_negTriViaMinPlus_schoolbook oracle oracle_add oracle_mul m A' B' C'

/-- Unit query weight in `ℝ`. -/
abbrev unitWeight : {ι : Type} → ArithQuery T ι → ℝ :=
  fun q => (Nat.castAddMonoidHom ℝ) (ArithQuery.weight 1 1 q)

/-- The schoolbook detector, with unit weights in `ℝ`, costs at most `2 m ^ 3`. -/
theorem cost_det_le (m : ℕ) (A B C : Matrix (Fin m) (Fin m) T) :
    (det m A B C).cost oracle unitWeight ≤ 2 * (m : ℝ) ^ ((3 : ℝ) - 0) := by
  rw [← FreeM.map_cost, det, cost_negTriViaMinPlus_schoolbook, sub_zero,
    show (3 : ℝ) = (3 : ℕ) from rfl, Real.rpow_natCast, Nat.coe_castAddMonoidHom]
  have : m ^ 2 * (m * 1 + (m - 1) * 1) ≤ 2 * m ^ 3 := by
    have : m - 1 ≤ m := Nat.sub_le m 1
    nlinarith
  exact_mod_cast this

/-- With `δ = 0` the call-cost exponent bound is cubic: `1088 ⌈log₂ (2 W + 2)⌉ n ^ 3`. -/
example (M W n : ℕ) (hn : n ≠ 0) (A B : Matrix (Fin n) (Fin n) T)
    (hA : FiniteEntriesBounded A M) (hB : FiniteEntriesBounded B M) :
    (minPlusViaNegTri det W A B).cost oracle unitWeight ≤
      544 * 2 * Nat.clog 2 (2 * W + 2) * (n : ℝ) ^ ((3 : ℝ) - 0 / 3) :=
  cost_minPlusViaNegTri_le_rpow_of_det_cost_le oracle unitWeight W hn hA hB
    (by norm_num) (by norm_num) fun m _ A' B' C' _ _ _ => cost_det_le m A' B' C'

/-! ### Bounded-weight detector and APNT boundary witnesses -/

/-- Boolean decision procedure for `FiniteEntriesBounded A B`. -/
def allBounded (B : ℕ) {m : ℕ} (A : Matrix (Fin m) (Fin m) T) : Bool :=
  decide (∀ i j, untrop (A i j) ≠ ⊤ → |(untrop (A i j)).untopD 0| ≤ B)

theorem allBounded_eq_true_iff (B : ℕ) {m : ℕ} (A : Matrix (Fin m) (Fin m) T) :
    allBounded B A = true ↔ FiniteEntriesBounded A B := by
  rw [allBounded, decide_eq_true_iff]
  constructor
  · exact finiteEntriesBounded_of
  · intro h i j hne
    obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← hx, WithTop.untopD_coe]
    exact h i j x hx.symm

/-- A strictly bounded-weight detector: runs the schoolbook detector only when every finite entry
of `A`, `B`, `C` lies in `[-B, B]`, and returns `false` with zero queries otherwise. -/
def detBounded (B : ℕ) (m : ℕ) (A B' C : Matrix (Fin m) (Fin m) T) : FreeM (ArithQuery T) Bool :=
  if allBounded B A && allBounded B B' && allBounded B C then det m A B' C else pure false

/-- `detBounded B` genuinely fails outside `[-B, B]`: on a `1 × 1` negative triangle with
`C 0 0 = -(B + 1)`, `HasNegTriangle` is true while `detBounded B` returns `false`. -/
theorem detBounded_fails_outside (B : ℕ) :
    let A' : Matrix (Fin 1) (Fin 1) T := Matrix.of ![![w 0]]
    let C' : Matrix (Fin 1) (Fin 1) T := Matrix.of ![![w (-((B + 1 : ℕ) : ℤ))]]
    HasNegTriangle A' A' C' ∧ (detBounded B 1 A' A' C').eval oracle = false := by
  intro A' C'
  refine ⟨⟨0, 0, 0, ?_⟩, ?_⟩
  · simp [IsNegTriangle, A', C', w, ← WithTop.coe_add, ← WithTop.coe_zero]
    omega
  · have hC : allBounded B C' = false := by
      rw [Bool.eq_false_iff, ne_eq, allBounded_eq_true_iff]
      intro h
      have := h 0 0 (-((B + 1 : ℕ) : ℤ)) rfl
      rw [abs_neg, abs_of_nonneg (by positivity)] at this
      omega
    simp [detBounded, hC]

/-- Yet `eval_minPlusViaNegTri_of_bounded` applies to `detBounded (2 * M + 1)`. -/
example (n M : ℕ) (A B : Matrix (Fin n) (Fin n) T) (hA : FiniteEntriesBounded A M)
    (hB : FiniteEntriesBounded B M) :
    (minPlusViaNegTri (detBounded (2 * M + 1)) (2 * M) A B).eval oracle = A * B := by
  refine eval_minPlusViaNegTri_of_bounded oracle hA hB fun m A' B' C' hA' hB' hC' => ?_
  have h1 : allBounded (2 * M + 1) A' = true :=
    (allBounded_eq_true_iff _ _).2 (hA'.mono (by omega))
  have h2 : allBounded (2 * M + 1) B' = true :=
    (allBounded_eq_true_iff _ _).2 (hB'.mono (by omega))
  have h3 : allBounded (2 * M + 1) C' = true :=
    (allBounded_eq_true_iff _ _).2 hC'
  simp only [detBounded, h1, h2, h3, Bool.and_self, ↓reduceIte]
  exact eval_negTriViaMinPlus_schoolbook oracle oracle_add oracle_mul m A' B' C'

/-- Concrete run with `detBounded 6` on `A₂, B₂` (`M = 5`, `W = 5`, queried `C` in `[-6, 5]`). -/
example : (minPlusViaNegTri (detBounded 6) 5 A₂ B₂).eval oracle = P₂ := by decide +kernel

/-- Program that issues exactly `k` dummy addition queries and returns `false`. -/
def burnQueries : ℕ → FreeM (ArithQuery T) Bool
  | 0 => pure false
  | k + 1 => do
    let _ ← ArithQuery.doAdd (0 : T) 0
    burnQueries k

theorem cost_burnQueries (k : ℕ) :
    (burnQueries k).cost oracle (ArithQuery.weight 1 1) = k := by
  induction k with
  | zero => simp [burnQueries]
  | succ k ih =>
    simp only [burnQueries, FreeM.cost_bind, ArithQuery.doAdd, FreeM.cost_lift,
      ArithQuery.weight, ih]
    omega

/-- A bounded-weight detector whose query cost grows with entry magnitude outside `[-B, B]`, so
no single `c * m ^ (3 - δ)` bound holds over all unbounded integer matrices. -/
def detBlowup (B : ℕ) (m : ℕ) (A B' C : Matrix (Fin m) (Fin m) T) : FreeM (ArithQuery T) Bool :=
  if allBounded B A && allBounded B B' && allBounded B C then det m A B' C
  else if hm : 0 < m then
    burnQueries |(untrop (C ⟨0, hm⟩ ⟨0, hm⟩)).untopD 0|.toNat
  else pure false

/-- For every `c : ℝ`, `detBlowup B` violates `(det m A' B' C').cost ≤ c * m ^ 3` on an
out-of-range `1 × 1` matrix `C'`. -/
theorem detBlowup_exceeds_unbounded_cost (B : ℕ) (c : ℝ) :
    ∃ A' B' C' : Matrix (Fin 1) (Fin 1) T,
      c * (1 : ℝ) ^ ((3 : ℝ) - 0) < (detBlowup B 1 A' B' C').cost oracle unitWeight := by
  let k : ℕ := max (B + 1) (Nat.floor (max c 0) + 1)
  refine ⟨Matrix.of ![![w 0]], Matrix.of ![![w 0]], Matrix.of ![![w (-(k : ℤ))]], ?_⟩
  have hC : allBounded B (Matrix.of ![![w (-(k : ℤ))]]) = false := by
    rw [Bool.eq_false_iff, ne_eq, allBounded_eq_true_iff]
    intro h
    have := h 0 0 (-(k : ℤ)) rfl
    rw [abs_neg, abs_of_nonneg (by positivity)] at this
    have hk : B + 1 ≤ k := le_max_left _ _
    omega
  have hcost : (detBlowup B 1 (Matrix.of ![![w 0]]) (Matrix.of ![![w 0]])
      (Matrix.of ![![w (-(k : ℤ))]])).cost oracle unitWeight = (k : ℝ) := by
    have hprog : detBlowup B 1 (Matrix.of ![![w 0]]) (Matrix.of ![![w 0]])
        (Matrix.of ![![w (-(k : ℤ))]]) = burnQueries k := by
      simp only [detBlowup, hC, Bool.and_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_lt_one,
        ↓reduceDIte]
      rw [show (Matrix.of ![![w (-(k : ℤ))]]) ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ =
          w (-(k : ℤ)) from rfl, w, untrop_trop, WithTop.untopD_coe, abs_neg,
        abs_of_nonneg (Int.natCast_nonneg k), Int.toNat_natCast]
    rw [hprog, ← FreeM.map_cost, cost_burnQueries, Nat.coe_castAddMonoidHom]
  rw [hcost, sub_zero, Real.one_rpow, mul_one]
  have h1 : c < (Nat.floor (max c 0) + 1 : ℕ) := by
    push_cast
    exact (le_max_left c 0).trans_lt (Nat.lt_floor_add_one (max c 0))
  have h2 : ((Nat.floor (max c 0) + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast le_max_right (B + 1) (Nat.floor (max c 0) + 1)
  exact h1.trans_le h2

/-- Yet `cost_minPlusViaNegTri_le_rpow_of_det_cost_le` applies to `detBlowup (max M (W + 1))`. -/
example (M W n : ℕ) (hn : n ≠ 0) (A B : Matrix (Fin n) (Fin n) T)
    (hA : FiniteEntriesBounded A M) (hB : FiniteEntriesBounded B M) :
    (minPlusViaNegTri (detBlowup (max M (W + 1))) W A B).cost oracle unitWeight ≤
      544 * 2 * Nat.clog 2 (2 * W + 2) * (n : ℝ) ^ ((3 : ℝ) - 0 / 3) := by
  refine cost_minPlusViaNegTri_le_rpow_of_det_cost_le oracle unitWeight W hn hA hB
    (by norm_num) (by norm_num) fun m _ A' B' C' hA' hB' hC' => ?_
  have h1 : allBounded (max M (W + 1)) A' = true :=
    (allBounded_eq_true_iff _ _).2 (hA'.mono (le_max_left _ _))
  have h2 : allBounded (max M (W + 1)) B' = true :=
    (allBounded_eq_true_iff _ _).2 (hB'.mono (le_max_left _ _))
  have h3 : allBounded (max M (W + 1)) C' = true :=
    (allBounded_eq_true_iff _ _).2 (hC'.mono (le_max_right _ _))
  simp only [detBlowup, h1, h2, h3, Bool.and_self, ↓reduceIte]
  exact cost_det_le m A' B' C'

/-- A strictly bounded-weight APNT subroutine: honest with `0` queries when `C` has finite entries
in `[-B, B]`, and burns `100` queries and returns `false` outside `[-B, B]`. -/
def apntBounded (B : ℕ) (A B' C : Matrix (Fin 2) (Fin 2) T) :
    FreeM (ArithQuery T) (Fin 2 → Fin 2 → Bool) :=
  if allBounded B C then pure fun i j => decide (OnNegTriangle A B' C i j)
  else do
    let _ ← burnQueries 100
    pure fun _ _ => false

/-- `apntBounded 6` fails correctness and costs `100` queries on an entry `-7` outside `[-6, 6]`,
yet `eval_minPlusViaAPNT` and `cost_minPlusViaAPNT_of_apnt_cost` succeed for `W = 5`. -/
example :
    let Cbad : Matrix (Fin 2) (Fin 2) T := Matrix.of ![![w (-7), 0], ![0, 0]]
    OnNegTriangle A₂ B₂ Cbad 0 0 ∧
      (apntBounded 6 A₂ B₂ Cbad).eval oracle 0 0 = false ∧
      (apntBounded 6 A₂ B₂ Cbad).countQueries oracle = 100 := by
  decide +kernel

example : (minPlusViaAPNT 5 (apntBounded 6) A₂ B₂).eval oracle = A₂ * B₂ := by
  refine eval_minPlusViaAPNT oracle ((show A₂ * B₂ = P₂ by decide +kernel) ▸ bounded_P₂)
    fun C hC x y => ?_
  have h : allBounded 6 C = true := (allBounded_eq_true_iff 6 C).2 hC
  simp [apntBounded, h]

example : (minPlusViaAPNT 5 (apntBounded 6) A₂ B₂).cost oracle (ArithQuery.weight 1 1) = 0 := by
  have h := cost_minPlusViaAPNT_of_apnt_cost oracle (ArithQuery.weight 1 1) 5
    (apnt := apntBounded 6) (A := A₂) (B := B₂) (τ := 0) fun C hC => by
      have hc : allBounded 6 C = true := (allBounded_eq_true_iff 6 C).2 hC
      simp [apntBounded, hc]
  simpa using h

end CslibFrontierTests.NegativeTriangle
