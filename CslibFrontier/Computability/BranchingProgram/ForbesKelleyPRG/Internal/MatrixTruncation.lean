/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadOnce
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix truncation and Fourier representation for read-once branching programs (internal)

Internal Layer-A machinery shared across the Forbes–Kelley PRG submodules:

* Prefix-state evaluation (`prefixState`) and width-embedding (`toFinWidth`) for `ReadOnceProgram`.
* Bijection between `Finset (Fin L)` and subsets of `Finset.range L` (`toFinSet`).
* Segment products (`segProd`), choice products (`choiceProd`), degree-`< k` truncations
  (`lowPart`), first-hit decompositions (`exactHit`, `truncProd_eq`), and row-`ℓ₁` contraction
  (`rowL1LeOne`).
* Boolean step matrices (`stepMat₀`, `stepMat₁`, `restrMat`), uniform restriction expectations
  (`expect_restr_eval_eq`, `expect_eval_eq_stepMat₀`), and the Parseval identity for choice
  products (`sum_choiceProd_sq_eq_one`).
-/

public section

namespace Cslib.BranchingPrograms.ForbesKelleyPRG.Internal

open Finset Cslib.BitString
open scoped BigOperators

/-! ### Shared arithmetic -/

/-- For `0 < ε`, the natural reciprocal `1 / (⌈1 / ε⌉ + 1)` is at most `ε`. -/
theorem inv_ceil_add_one_le {ε : ℝ} (hε : 0 < ε) :
    1 / ((Nat.ceil (1 / ε) + 1 : ℕ) : ℝ) ≤ ε := by
  rw [one_div_le (by positivity) hε]
  exact (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)

/-! ### Prefix-state execution and width embedding for `ReadOnceProgram` -/

/-- State reached by `P` after reading the first `m` coordinates of `x` (halting at `L`). -/
@[expose] def prefixState {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X) :
    ℕ → (Fin L → X) → S
  | 0, _ => P.start
  | m + 1, x =>
    if hm : m < L then P.step ⟨m, hm⟩ (prefixState P m x) (x ⟨m, hm⟩) else prefixState P m x

/-- Step recurrence for `prefixState`. -/
@[simp]
theorem prefixState_succ {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X)
    (m : ℕ) (x : Fin L → X) :
    prefixState P (m + 1) x =
      if hm : m < L then P.step ⟨m, hm⟩ (prefixState P m x) (x ⟨m, hm⟩) else prefixState P m x :=
  rfl

/-- `prefixState P m x` depends only on coordinates strictly below `m`. -/
theorem prefixState_agrees_of_lt {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X)
    (m : ℕ) {x y : Fin L → X} (h : ∀ i : Fin L, i.val < m → x i = y i) :
    prefixState P m x = prefixState P m y := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [prefixState_succ]
    split_ifs with hm
    · rw [ih fun i hi => h i (Nat.lt_succ_of_lt hi), h ⟨m, hm⟩ (Nat.lt_succ_self m)]
    · exact ih fun i hi => h i (Nat.lt_succ_of_lt hi)

/-- After `L` steps, `prefixState` equals `ReadOnceProgram.finalState`. -/
theorem prefixState_length {L : ℕ} {S X : Type*} (P : ReadOnceProgram L S X)
    (x : Fin L → X) : prefixState P L x = P.finalState x := by
  suffices h : ∀ m (hm : m ≤ L),
      prefixState P m x = Fin.foldl m (fun s i => P.step ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ s
        (x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)) P.start from h L le_rfl
  intro m hm
  induction m with
  | zero => rfl
  | succ m ih =>
    simp [dite_eq_left (Nat.lt_of_succ_le hm), Fin.foldl_succ_last, ih (Nat.le_of_succ_le hm)]

/-- Embed any read-once branching program of width at most `w` into state space `Fin w`. -/
@[expose] noncomputable def toFinWidth {L w : ℕ} {State : Type*} [Fintype State]
    (hState : Fintype.card State ≤ w) (P : ReadOnceProgram L State Bool) :
    ReadOnceProgram L (Fin w) Bool :=
  let e : State ≃ Fin (Fintype.card State) := Fintype.equivFin State
  let toF : State → Fin w := fun s => Fin.castLE hState (e s)
  let ofF : Fin w → State := fun k =>
    if hk : k.val < Fintype.card State then e.symm ⟨k.val, hk⟩ else P.start
  { start := toF P.start
    step := fun i k b => toF (P.step i (ofF k) b)
    accept := fun k => P.accept (ofF k) }

/-- Embedding states into `Fin w` preserves `ReadOnceProgram.eval`. -/
theorem eval_toFinWidth {L w : ℕ} {State : Type*} [Fintype State]
    (hState : Fintype.card State ≤ w) (P : ReadOnceProgram L State Bool) (x : Fin L → Bool) :
    (toFinWidth hState P).eval x = P.eval x := by
  have hpref (m : ℕ) : prefixState (toFinWidth hState P) m x =
      Fin.castLE hState (Fintype.equivFin State (prefixState P m x)) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [prefixState_succ]
      split_ifs <;> simp_all [toFinWidth, Fin.is_lt]
  rw [ReadOnceProgram.eval, ReadOnceProgram.eval, ← prefixState_length, ← prefixState_length,
    hpref L]
  simp [toFinWidth, Fin.is_lt]

/-! ### Conversion between `Finset (Fin L)` and subsets of `Finset.range L` -/

/-- Pull back a set of natural indices to `Finset (Fin L)`. -/
@[expose] noncomputable def toFinSet (L : ℕ) (S : Finset ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun i => i.val ∈ S

private theorem mem_toFinSet {L : ℕ} {S : Finset ℕ} {i : Fin L} :
    i ∈ toFinSet L S ↔ i.val ∈ S := by
  simp [toFinSet]

/-- Mapping `toFinSet L S` back along `Fin.valEmbedding` recovers `S ⊆ range L`. -/
theorem map_valEmbedding_toFinSet {L : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range L) :
    (toFinSet L S).map Fin.valEmbedding = S := by
  ext i
  simp only [mem_map, mem_toFinSet, Fin.valEmbedding_apply]
  exact ⟨fun ⟨_, hj, hji⟩ => hji ▸ hj, fun hi => ⟨⟨i, mem_range.1 (hS hi)⟩, hi, rfl⟩⟩

private theorem toFinSet_map_valEmbedding {L : ℕ} (U : Finset (Fin L)) :
    toFinSet L (U.map Fin.valEmbedding) = U := by
  ext i
  simp [mem_toFinSet, Fin.val_inj]

/-- `toFinSet L` preserves cardinality on subsets of `Finset.range L`. -/
theorem card_toFinSet {L : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.range L) :
    #(toFinSet L S) = #S := by
  rw [← Finset.card_map Fin.valEmbedding, map_valEmbedding_toFinSet hS]

/-- `toFinSet L` is injective on subsets of `Finset.range L`. -/
theorem toFinSet_injOn (L : ℕ) :
    Set.InjOn (toFinSet L) {S : Finset ℕ | S ⊆ Finset.range L} := fun S hS T hT h => by
  rw [← map_valEmbedding_toFinSet hS, ← map_valEmbedding_toFinSet hT, h]

/-! ### Matrix segment products, choice products, and degree-`< k` truncation -/

/-- Ordered product `F a * F (a + 1) * ... * F (a + d - 1)` of `w × w` real matrices. -/
@[expose] noncomputable def segProd {w : ℕ} (F : ℕ → Matrix (Fin w) (Fin w) ℝ) (a : ℕ) :
    ℕ → Matrix (Fin w) (Fin w) ℝ
  | 0 => 1
  | d + 1 => segProd F a d * F (a + d)

/-- Empty segment product is the identity matrix. -/
@[simp]
theorem segProd_zero {w : ℕ} (F : ℕ → Matrix (Fin w) (Fin w) ℝ) (a : ℕ) :
    segProd F a 0 = 1 := rfl

/-- Step recurrence for `segProd`. -/
@[simp]
theorem segProd_succ {w : ℕ} (F : ℕ → Matrix (Fin w) (Fin w) ℝ) (a d : ℕ) :
    segProd F a (d + 1) = segProd F a d * F (a + d) := rfl

private theorem segProd_congr {w : ℕ} {F G : ℕ → Matrix (Fin w) (Fin w) ℝ} {a d : ℕ}
    (h : ∀ i, a ≤ i → i < a + d → F i = G i) : segProd F a d = segProd G a d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [segProd_succ]
    rw [ih fun i hi hlt => h i hi (by omega), h (a + d) (by omega) (by omega)]

/-- Segment product choosing `B i` at indices `i ∈ S` and `A i` otherwise. -/
@[expose] noncomputable def choiceProd {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    (S : Finset ℕ) (a d : ℕ) : Matrix (Fin w) (Fin w) ℝ :=
  segProd (fun i => if i ∈ S then B i else A i) a d

private theorem choiceProd_succ {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    (S : Finset ℕ) (a d : ℕ) :
    choiceProd A B S a (d + 1) =
      choiceProd A B S a d * (if a + d ∈ S then B (a + d) else A (a + d)) :=
  rfl

private theorem choiceProd_smul {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    (c : ℕ → ℝ) (S : Finset ℕ) (a d : ℕ) :
    choiceProd A (fun i => c i • B i) S a d =
      (∏ i ∈ S ∩ Finset.Ico a (a + d), c i) • choiceProd A B S a d := by
  induction d with
  | zero => simp [choiceProd]
  | succ d ih =>
    rw [choiceProd_succ, choiceProd_succ, ih, Nat.add_succ,
      Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right a d)]
    by_cases had : a + d ∈ S
    · rw [Finset.inter_insert_of_mem had, Finset.prod_insert (by simp)]
      simp only [had, ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    · rw [Finset.inter_insert_of_notMem had]
      simp only [had, ↓reduceIte, Matrix.smul_mul]

/-- Pulling scalar weights `c i` out of `choiceProd` on `S ⊆ range m`. -/
theorem choiceProd_smul_zero {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    (c : ℕ → ℝ) {S : Finset ℕ} {m : ℕ} (hS : S ⊆ Finset.range m) :
    choiceProd A (fun i => c i • B i) S 0 m = (∏ i ∈ S, c i) • choiceProd A B S 0 m := by
  simpa only [show S ∩ Finset.Ico 0 (0 + m) = S by
    ext
    grind] using choiceProd_smul A B c S 0 m

private theorem choiceProd_agrees {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    {S T : Finset ℕ} (a d : ℕ) (hST : ∀ i, a ≤ i → i < a + d → (i ∈ S ↔ i ∈ T)) :
    choiceProd A B S a d = choiceProd A B T a d :=
  segProd_congr fun i hi hlt => by simp [hST i hi hlt]

private theorem choiceProd_mul_B {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    (S : Finset ℕ) (m : ℕ) :
    choiceProd A B S 0 m * B m = choiceProd A B (insert m S) 0 (m + 1) := by
  rw [choiceProd_succ, Nat.zero_add, ite_eq_left (mem_insert_self m S)]
  exact congrArg (· * B m) <| choiceProd_agrees A B 0 m fun i _ him => by grind

/-- Sum of `choiceProd` terms with fewer than `k` factors from `B`. -/
@[expose] noncomputable def lowPart {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    (k m : ℕ) : Matrix (Fin w) (Fin w) ℝ :=
  ∑ S ∈ (Finset.range m).powerset.filter (fun S => #S < k), choiceProd A B S 0 m

/-- Sum of `choiceProd` terms hitting the `k`-th factor from `B` at step `j`. -/
@[expose] noncomputable def exactHit {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    (j k : ℕ) : Matrix (Fin w) (Fin w) ℝ :=
  ∑ S ∈ (Finset.range j).powerset.filter (fun S => #S = k - 1),
    choiceProd A B (insert j S) 0 (j + 1)

private theorem lowPart_mul_add {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    lowPart A B k m * (A m + B m) = lowPart A B k (m + 1) + exactHit A B m k := by
  let P0 := (Finset.range m).powerset.filter fun S => #S < k
  let P1 := (Finset.range (m + 1)).powerset.filter fun S => #S < k
  have hnotMem {S : Finset ℕ} (hS : S ⊆ Finset.range m) : m ∉ S := fun hm =>
    Nat.lt_irrefl m (mem_range.1 (hS hm))
  have hA : lowPart A B k m * A m =
      ∑ S ∈ P1.filter (m ∉ ·), choiceProd A B S 0 (m + 1) := by
    rw [lowPart, Finset.sum_mul]
    refine sum_congr ?_ fun S hS => by
      rw [choiceProd_succ, Nat.zero_add, ite_eq_right (mem_filter.1 hS).2]
    ext S
    simp only [P1, mem_filter, mem_powerset, subset_iff, mem_range]
    grind
  have hB : lowPart A B k m * B m =
      exactHit A B m k + ∑ S ∈ P1.filter (m ∈ ·), choiceProd A B S 0 (m + 1) := by
    rw [lowPart, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not P0 (·.card = k - 1)]
    congr 1
    · refine sum_congr ?_ fun S _ => choiceProd_mul_B A B S m
      ext S
      simp only [P0, mem_filter]
      grind
    · refine Finset.sum_nbij' (insert m) (·.erase m) (fun S hS => ?_) (fun T hT => ?_)
        (fun S hS => erase_insert (hnotMem (mem_powerset.1 (mem_filter.1 (mem_filter.1 hS).1).1)))
        (fun T hT => insert_erase (mem_filter.1 hT).2) fun S _ => choiceProd_mul_B A B S m
      · simp only [P0, P1, mem_filter, mem_powerset, subset_iff, mem_range] at hS ⊢
        have := card_insert_of_notMem (s := S) (a := m) (by grind)
        grind
      · simp only [P0, P1, mem_filter, mem_powerset, subset_iff, mem_range] at hT ⊢
        have := card_erase_of_mem hT.2
        have := Finset.card_pos.2 ⟨m, hT.2⟩
        grind
  rw [Matrix.mul_add, hA, hB, lowPart, ← Finset.sum_filter_add_sum_filter_not P1 (m ∈ ·)]
  abel

/-- First-hit telescoping decomposition of `segProd (A + B) 0 m` at threshold `k ≥ 1`. -/
theorem truncProd_eq {w : ℕ} (A B : ℕ → Matrix (Fin w) (Fin w) ℝ)
    {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    segProd (fun i => A i + B i) 0 m =
      lowPart A B k m +
        ∑ j ∈ Finset.range m, exactHit A B j k *
          segProd (fun i => A i + B i) (j + 1) (m - (j + 1)) := by
  induction m with
  | zero =>
    rw [lowPart, Finset.range_zero, powerset_empty, filter_singleton, ite_eq_left (by grind)]
    simp [choiceProd]
  | succ m ih =>
    rw [segProd_succ, Nat.zero_add, ih, Matrix.add_mul, lowPart_mul_add A B hk m, Finset.sum_mul,
      Finset.sum_range_succ, Nat.sub_self, segProd_zero, Matrix.mul_one,
      sum_congr rfl fun j hj => by
        have := mem_range.1 hj
        rw [Matrix.mul_assoc,
          show A m + B m = (fun i => A i + B i) (j + 1 + (m - (j + 1))) from
            congrArg (fun i => A i + B i) (by omega),
          ← segProd_succ, show m - (j + 1) + 1 = m + 1 - (j + 1) by omega]]
    abel

/-! ### Row-`ℓ₁` contraction and ROBP transition matrices -/

/-- Every row of `M` has `ℓ₁` norm at most `1`. -/
@[expose] def rowL1LeOne {w : ℕ} (M : Matrix (Fin w) (Fin w) ℝ) : Prop :=
  ∀ u : Fin w, ∑ v : Fin w, |M u v| ≤ 1

private theorem rowL1LeOne_one {w : ℕ} : rowL1LeOne (1 : Matrix (Fin w) (Fin w) ℝ) := fun u => by
  simp [Matrix.one_apply, apply_ite abs]

private theorem rowL1LeOne_mul {w : ℕ} {A B : Matrix (Fin w) (Fin w) ℝ}
    (hA : rowL1LeOne A) (hB : rowL1LeOne B) : rowL1LeOne (A * B) := fun u =>
  (sum_le_sum fun _ _ => (abs_sum_le_sum_abs _ _).trans_eq
      (sum_congr rfl fun _ _ => abs_mul _ _)).trans <|
    (show (∑ v, ∑ r, |A u r| * |B r v|) = ∑ r, |A u r| * ∑ v, |B r v| by sum_ring).trans_le <|
      (sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hB r) (abs_nonneg _)).trans <| by
        simpa using hA u

/-- Segment products preserve `rowL1LeOne`. -/
theorem rowL1LeOne_segProd {w : ℕ} (F : ℕ → Matrix (Fin w) (Fin w) ℝ)
    (hF : ∀ i, rowL1LeOne (F i)) (a d : ℕ) : rowL1LeOne (segProd F a d) := by
  induction d with
  | zero => exact rowL1LeOne_one
  | succ d ih => exact rowL1LeOne_mul ih (hF (a + d))

private noncomputable def stepMat {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (i : ℕ) (b : Bool) : Matrix (Fin w) (Fin w) ℝ :=
  fun u v => if h : i < L then if P.step ⟨i, h⟩ u b = v then 1 else 0
    else if u = v then 1 else 0

/-- Average transition matrix `(stepMat false + stepMat true) / 2` at layer `i`. -/
noncomputable def stepMat₀ {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (i : ℕ) : Matrix (Fin w) (Fin w) ℝ :=
  (1 / 2 : ℝ) • (stepMat P i false + stepMat P i true)

/-- Signed half-difference transition matrix `(stepMat false - stepMat true) / 2` at layer `i`. -/
noncomputable def stepMat₁ {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (i : ℕ) : Matrix (Fin w) (Fin w) ℝ :=
  (1 / 2 : ℝ) • (stepMat P i false - stepMat P i true)

private theorem stepMat_eq {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (i : ℕ) (b : Bool) :
    stepMat P i b = stepMat₀ P i + (if b then (-1 : ℝ) else 1) • stepMat₁ P i := by
  ext u v
  cases b <;> simp [stepMat₀, stepMat₁] <;> ring

private theorem rowL1LeOne_stepMat {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (i : ℕ) (b : Bool) : rowL1LeOne (stepMat P i b) := fun u => by
  dsimp only [stepMat]
  split_ifs <;> simp [apply_ite abs]

private theorem rowL1LeOne_stepMat₀ {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (i : ℕ) : rowL1LeOne (stepMat₀ P i) := fun u => by
  have hle : ∑ v : Fin w, |stepMat₀ P i u v| ≤
      (1 / 2 : ℝ) * ((∑ v, |stepMat P i false u v|) + ∑ v, |stepMat P i true u v|) := by
    rw [← sum_add_distrib, Finset.mul_sum]
    exact sum_le_sum fun v _ => by
      simpa only [stepMat₀, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)] using
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
  linarith [rowL1LeOne_stepMat P i false u, rowL1LeOne_stepMat P i true u]

/-- One-hot start-state row vector of `P`. -/
@[expose] noncomputable def startVec {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool) :
    Fin w → ℝ :=
  fun u => if u = P.start then 1 else 0

/-- `0/1` acceptance column vector of `P`. -/
@[expose] noncomputable def accVec {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool) :
    Fin w → ℝ :=
  fun v => bitVal ℝ (P.accept v)

private theorem startVec_vecMul_stepMat {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (m : ℕ) (x : Fin L → Bool) :
    Matrix.vecMul (startVec P)
        (segProd (fun i => stepMat P i (if hi : i < L then x ⟨i, hi⟩ else false)) 0 m) =
      fun s => if prefixState P m x = s then 1 else 0 := by
  induction m with
  | zero => exact funext fun s => by simp [startVec, prefixState, eq_comm]
  | succ m ih =>
    rw [segProd_succ, Nat.zero_add, ← Matrix.vecMul_vecMul, ih]
    ext s
    simp only [Matrix.vecMul, dotProduct, prefixState_succ, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ↓reduceIte, stepMat]
    split_ifs <;> simp_all [eq_comm]

/-- Signed restriction weight at index `i`: `0` when `T i = true`, else `signVal (X i)`. -/
@[expose] noncomputable def restrShift {L : ℕ} (T X : Fin L → Bool) (i : ℕ) : ℝ :=
  if hi : i < L then if T ⟨i, hi⟩ then 0 else if X ⟨i, hi⟩ then -1 else 1 else 0

/-- Restricted transition matrix `stepMat₀ P i + restrShift T X i • stepMat₁ P i`. -/
@[expose] noncomputable def restrMat {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (T X : Fin L → Bool) (i : ℕ) : Matrix (Fin w) (Fin w) ℝ :=
  stepMat₀ P i + restrShift T X i • stepMat₁ P i

/-- Every restricted transition matrix has row `ℓ₁` norm at most `1`. -/
theorem restrMat_rowL1LeOne {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (T X : Fin L → Bool) (i : ℕ) : rowL1LeOne (restrMat P T X i) := by
  by_cases hi : i < L
  · cases hT : T ⟨i, hi⟩
    · rw [show restrMat P T X i = stepMat P i (X ⟨i, hi⟩) by
        simp [restrMat, restrShift, hi, hT, stepMat_eq]]
      exact rowL1LeOne_stepMat P i (X ⟨i, hi⟩)
    · simp [restrMat, restrShift, hi, hT, rowL1LeOne_stepMat₀]
  · simp [restrMat, restrShift, hi, rowL1LeOne_stepMat₀]

private theorem expect_restr_vecMul {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (T X : Fin L → Bool) (m : ℕ) (hm : m ≤ L) (s : Fin w) :
    (𝔼 u : Fin L → Bool,
        Matrix.vecMul (startVec P) (segProd (fun i =>
          stepMat P i (if hi : i < L then (T ⟨i, hi⟩ && u ⟨i, hi⟩) + X ⟨i, hi⟩ else false))
          0 m) s) =
      Matrix.vecMul (startVec P) (segProd (restrMat P T X) 0 m) s := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have hmL : m < L := Nat.lt_of_succ_le hm
    let idx : Fin L := ⟨m, hmL⟩
    let M (u : Fin L → Bool) (i : ℕ) :=
      stepMat P i (if hi : i < L then (T ⟨i, hi⟩ && u ⟨i, hi⟩) + X ⟨i, hi⟩ else false)
    have hpre (u : Fin L → Bool) (b : Bool) :
        segProd (M (Function.update u idx b)) 0 m = segProd (M u) 0 m :=
      segProd_congr fun i _ him => by
        have hiL : i < L := by omega
        simp [M, hiL, show (⟨i, hiL⟩ : Fin L) ≠ idx from Fin.ne_of_val_ne (show i ≠ m by omega)]
    have havg (r : Fin w) :
        (stepMat P m ((T idx && false) + X idx) r s +
          stepMat P m ((T idx && true) + X idx) r s) / 2 = restrMat P T X m r s := by
      dsimp only [restrMat, restrShift]
      cases hTm : T idx <;> cases hXm : X idx <;>
        simp [hmL, idx, hTm, hXm, Bool.add_eq_xor, stepMat₀, stepMat₁] <;> ring
    rw [← Fintype.expect_expect_update
      (fun u => Matrix.vecMul (startVec P) (segProd (M u) 0 (m + 1)) s) idx]
    simp_rw [Fintype.expect_bool, segProd_succ, Nat.zero_add, hpre, ← Matrix.vecMul_vecMul,
      Matrix.vecMul, dotProduct]
    rw [← expect_div, expect_add_distrib, expect_sum_comm, expect_sum_comm, ← sum_add_distrib,
      sum_div]
    refine sum_congr rfl fun r _ => ?_
    simp only [M, hmL, ↓reduceDIte, idx, Function.update_self, ← expect_mul,
      ih (Nat.le_of_succ_le hm) r, ← havg r]
    ring

/-- Averaging `P` under uniform `u` after restriction `(T ∧ u) ⊕ X` gives the `restrMat` product. -/
theorem expect_restr_eval_eq {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (T X : Fin L → Bool) :
    (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (T i && u i) + X i))) =
      startVec P ⬝ᵥ Matrix.mulVec (segProd (restrMat P T X) 0 L) (accVec P) := by
  simp_rw [show ∀ u : Fin L → Bool, bitVal ℝ (P.eval (fun i => (T i && u i) + X i)) =
    ∑ s, Matrix.vecMul (startVec P) (segProd (fun i =>
      stepMat P i (if hi : i < L then (T ⟨i, hi⟩ && u ⟨i, hi⟩) + X ⟨i, hi⟩ else false))
      0 L) s * accVec P s from fun u => by
    rw [startVec_vecMul_stepMat P L (fun i => (T i && u i) + X i), prefixState_length]
    simp [accVec, ReadOnceProgram.eval]]
  rw [expect_sum_comm, Matrix.dotProduct_mulVec, dotProduct]
  exact sum_congr rfl fun _ _ => by rw [← expect_mul, expect_restr_vecMul P T X L le_rfl]

/-- Uniform acceptance probability of `P` equals the `stepMat₀` matrix product. -/
theorem expect_eval_eq_stepMat₀ {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool) :
    (𝔼 u : Fin L → Bool, bitVal ℝ (P.eval u)) =
      startVec P ⬝ᵥ Matrix.mulVec (segProd (stepMat₀ P) 0 L) (accVec P) := by
  simpa [Bool.add_eq_xor, show segProd (restrMat P (fun _ => true) (fun _ => false)) 0 L =
    segProd (stepMat₀ P) 0 L from segProd_congr fun _ _ _ => by simp [restrMat, restrShift]] using
    expect_restr_eval_eq P (fun _ => true) (fun _ => false)

/-! ### Fourier coefficients of prefix states and Parseval identity for `choiceProd` -/

private theorem fourierCoeff_prefixState_succ {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    {m : ℕ} (hmL : m < L) (U : Finset (Fin L)) (s : Fin w) :
    fourierCoeff (fun y => if prefixState P (m + 1) y = s then (1 : ℝ) else 0) U =
      ∑ r : Fin w,
        (fourierCoeff (fun y => if prefixState P m y = r then (1 : ℝ) else 0) U *
            stepMat₀ P m r s +
          fourierCoeff (fun y => if prefixState P m y = r then (1 : ℝ) else 0)
            (symmDiff {⟨m, hmL⟩} U) * stepMat₁ P m r s) := by
  let idx : Fin L := ⟨m, hmL⟩
  let ind (r : Fin w) (y : Fin L → Bool) : ℝ := if prefixState P m y = r then 1 else 0
  have hstep : (fun y : Fin L → Bool => if prefixState P (m + 1) y = s then (1 : ℝ) else 0) =
      fun y => (∑ r, stepMat₀ P m r s * ind r y) +
        ∑ r, stepMat₁ P m r s * (chi ℝ {idx} y * ind r y) := by
    funext y
    rw [← sum_add_distrib]
    trans ∑ r, ind r y * stepMat P m (y idx) r s
    · rw [Fintype.sum_eq_single (prefixState P m y) fun r hr => by simp [ind, Ne.symm hr]]
      simp [ind, stepMat, hmL, idx]
    · exact sum_congr rfl fun r _ => by
        rw [stepMat_eq]
        cases hym : y idx <;> simp [chi_singleton, hym, idx] <;> ring
  rw [hstep, fourierCoeff_add, fourierCoeff_sum_mul, fourierCoeff_sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun r _ => by
    rw [fourierCoeff_chi_mul]
    ring

private theorem prefixState_fourierCoeff_eq {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (m : ℕ) (hm : m ≤ L) (U : Finset (Fin L)) (s : Fin w) :
    fourierCoeff (fun y => if prefixState P m y = s then (1 : ℝ) else 0) U =
      if ∀ i ∈ U, i.val < m then
        Matrix.vecMul (startVec P)
          (choiceProd (stepMat₀ P) (stepMat₁ P) (U.map Fin.valEmbedding) 0 m) s
      else 0 := by
  induction m generalizing U s with
  | zero =>
    change fourierCoeff (fun _ => if P.start = s then (1 : ℝ) else 0) U = _
    simp only [fourierCoeff_const,
      show (∀ i ∈ U, i.val < 0) ↔ U = ∅ by simp [eq_empty_iff_forall_notMem]]
    by_cases hU : U = ∅ <;> simp [hU, choiceProd, startVec, eq_comm]
  | succ m ih =>
    have hmL : m < L := Nat.lt_of_succ_le hm
    rw [fourierCoeff_prefixState_succ P hmL U s]
    set idx : Fin L := ⟨m, hmL⟩
    simp_rw [ih (Nat.le_of_succ_le hm),
      show (∀ i ∈ U, i.val < m) ↔ (∀ i ∈ U, i.val < m + 1) ∧ idx ∉ U by grind [Fin.ext_iff],
      show (∀ i ∈ symmDiff {idx} U, i.val < m) ↔ (∀ i ∈ U, i.val < m + 1) ∧ idx ∈ U by
        simp only [mem_symmDiff, mem_singleton]
        grind [Fin.ext_iff]]
    by_cases hU : ∀ i ∈ U, i.val < m + 1
    · simp only [eq_true hU, true_and, ↓reduceIte]
      rw [choiceProd_succ, Nat.zero_add, ← Matrix.vecMul_vecMul, Matrix.vecMul, dotProduct]
      have hpref := choiceProd_agrees (stepMat₀ P) (stepMat₁ P)
        (S := (symmDiff {idx} U).map Fin.valEmbedding) (T := U.map Fin.valEmbedding) 0 m
        fun i _ him => by
          simp only [mem_map, Fin.valEmbedding_apply, mem_symmDiff, mem_singleton]
          exact exists_congr fun j => by grind
      refine sum_congr rfl fun r _ => ?_
      have hm_iff : m ∈ U.map Fin.valEmbedding ↔ idx ∈ U :=
        Finset.mem_map' (a := idx) Fin.valEmbedding
      by_cases hidx : idx ∈ U <;> simp [hidx, hpref, hm_iff]
    · simp only [eq_false hU, false_and, ↓reduceIte, zero_mul, add_zero, sum_const_zero]

/-- Parseval identity for ROBP choice-product row vectors across all subsets of `range m`. -/
theorem sum_choiceProd_sq_eq_one {L w : ℕ} (P : ReadOnceProgram L (Fin w) Bool)
    (m : ℕ) (hm : m ≤ L) :
    ∑ S ∈ (Finset.range m).powerset, ∑ s : Fin w,
      Matrix.vecMul (startVec P) (choiceProd (stepMat₀ P) (stepMat₁ P) S 0 m) s ^ 2 = 1 := by
  trans ∑ U ∈ Finset.univ.filter (fun U : Finset (Fin L) => ∀ i ∈ U, i.val < m),
      ∑ s : Fin w, fourierCoeff (fun y => if prefixState P m y = s then (1 : ℝ) else 0) U ^ 2
  · refine Finset.sum_nbij' (toFinSet L) (Finset.map Fin.valEmbedding)
      (fun S hS => mem_filter.2 ⟨mem_univ _,
        fun i hi => mem_range.1 (mem_powerset.1 hS (mem_toFinSet.1 hi))⟩)
      (fun U hU => mem_powerset.2 fun _ hi => by
        rcases mem_map.1 hi with ⟨j, hj, rfl⟩
        exact mem_range.2 ((mem_filter.1 hU).2 j hj))
      (fun S hS => map_valEmbedding_toFinSet ((mem_powerset.1 hS).trans (Finset.range_mono hm)))
      (fun U _ => toFinSet_map_valEmbedding U) fun S hS => sum_congr rfl fun s _ => by
        rw [prefixState_fourierCoeff_eq P m hm (toFinSet L S) s,
          ite_eq_left fun i hi => mem_range.1 (mem_powerset.1 hS (mem_toFinSet.1 hi)),
          map_valEmbedding_toFinSet ((mem_powerset.1 hS).trans (Finset.range_mono hm))]
  · rw [Finset.sum_subset (Finset.subset_univ _) fun U _ hU => sum_eq_zero fun s _ => by
        rw [prefixState_fourierCoeff_eq P m hm U s, ite_eq_right (by simpa using hU),
          zero_pow two_ne_zero],
      Finset.sum_comm]
    simp_rw [← expect_sq_eq_sum_fourierCoeff_sq, ← expect_sum_comm]
    exact (expect_congr rfl fun _ _ => by simp [apply_ite (· ^ 2)]).trans
      (expect_const univ_nonempty _)

end Cslib.BranchingPrograms.ForbesKelleyPRG.Internal
