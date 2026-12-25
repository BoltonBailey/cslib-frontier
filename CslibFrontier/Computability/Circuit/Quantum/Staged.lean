/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.Classical
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List
import CslibFrontier.Computability.Circuit.Quantum.ReversibleArith

/-!
# Quantum circuits in stages

A **stage** on `V` qubits writes, by classical reversible gates `R`, a word `g Y` computed from
the qubits `0, …, ℓ - 1` onto the fresh block `ℓ, …, ℓ + m - 1`, and then runs a circuit `D` on
that block. Stages compose a quantum computation whose later parts depend on the measurement
outcomes of its earlier parts, with every measurement deferred to the end: the block of a stage is
a function of the qubits before it, so the branches of the earlier computation never interfere.

On a state `ψ` supported on basis strings that are zero from qubit `ℓ` on, the amplitude of the
result at `Y` is that of `ψ` at `Y` with the block cleared, times the entry of `D` from `g` of it to
the block of `Y` (`Cslib.Quantum.Circuit.eval_stage_apply`). Hence measuring after a stage is
measuring before it, then running `D` on the written word
(`Cslib.Quantum.Circuit.measureProb_stage`): the outcomes before the block keep their probabilities
(`Cslib.Quantum.Circuit.measureProb_stage_of_prefix`), and an event that needs an outcome `A`
before the stage and a block outcome of conditional probability at most `c` has probability at most
`c` times that of `A` (`Cslib.Quantum.Circuit.measureProb_stage_le`).

## Main definitions

* `Cslib.Quantum.ZeroFrom`: a basis string is zero from qubit `ℓ` on.

## Main results

* `Cslib.Quantum.Circuit.eval_stage_apply`: the amplitudes after a stage.
* `Cslib.Quantum.Circuit.measureProb_stage`: the outcome probabilities after a stage.
* `Cslib.Quantum.Circuit.measureProb_stage_of_prefix`,
  `Cslib.Quantum.Circuit.measureProb_stage_le`: events decided before the block, and conditional
  bounds.
* `Cslib.Quantum.Circuit.measureProb_stage_le_mul`: a stage that fails only after an earlier
  failure multiplies the failure probabilities.
* `Cslib.Quantum.Circuit.run_append_shift`: running a prefix, a middle part and shifted codes in
  one register.
* `Cslib.Quantum.classicalRun_eq_glue_of_xor`: reversible XOR codes write a block, the hypothesis
  on the classical part of a stage.
* `Cslib.Quantum.ofFn_readBit_classicalRun_xorCopy`: a reversible XOR computation followed by CNOT
  gates onto the first qubits leaves its result there.
* `Cslib.Quantum.Circuit.measureProb_le_eval_ofCodes`: a classical circuit maps an event into
  another one.
-/

public section

namespace Cslib.Quantum

open Finset GateCode

variable {V ℓ m : ℕ}

/-- The basis string `Y` is **zero from qubit `ℓ` on**. -/
def ZeroFrom (ℓ : ℕ) (Y : Fin V → Bool) : Prop := ∀ q : Fin V, ℓ ≤ q.val → Y q = false

instance (ℓ : ℕ) : DecidablePred (ZeroFrom (V := V) ℓ) := fun Y =>
  inferInstanceAs (Decidable (∀ q : Fin V, ℓ ≤ q.val → Y q = false))

/-- Replacing the block `ℓ, …, ℓ + m - 1` twice keeps the second replacement. -/
theorem glue_blockEmb_glue (h : ℓ + m ≤ V) (z w : Fin m → Bool) (X : Fin V → Bool) :
    glue (blockEmb ℓ h) z (glue (blockEmb ℓ h) w X) = glue (blockEmb ℓ h) z X := by
  funext q
  simp only [glue_blockEmb_apply]
  split_ifs <;> rfl

/-- A basis string zero from `ℓ` on is zero on the block `ℓ, …, ℓ + m - 1`. -/
theorem glue_blockEmb_false (h : ℓ + m ≤ V) {X : Fin V → Bool} (hX : ZeroFrom ℓ X) :
    glue (blockEmb ℓ h) (fun _ => false) X = X := by
  funext q
  simp only [glue_blockEmb_apply]
  split_ifs with hq
  · exact (hX q hq.1).symm
  · rfl

theorem zeroFrom_glue_blockEmb (h : ℓ + m ≤ V) (z : Fin m → Bool) {X : Fin V → Bool}
    (hX : ZeroFrom ℓ X) : ZeroFrom (ℓ + m) (glue (blockEmb ℓ h) z X) := fun q hq => by
  rw [glue_blockEmb_apply, dite_eq_right (by omega)]
  exact hX q (by omega)

theorem zeroFrom_glue_blockEmb_false (h : ℓ + m ≤ V) {Y : Fin V → Bool}
    (hY : ZeroFrom (ℓ + m) Y) : ZeroFrom ℓ (glue (blockEmb ℓ h) (fun _ => false) Y) :=
  fun q hq => by
    rw [glue_blockEmb_apply]
    split_ifs with h'
    · rfl
    · exact hY q (by omega)

/-- The bits of `glue (blockEmb ℓ h) z X`: those of `z` on the block and those of `X` elsewhere. -/
theorem readBit_glue_blockEmb (h : ℓ + m ≤ V) (z : Fin m → Bool) (X : Fin V → Bool) (q : ℕ) :
    readBit (glue (blockEmb ℓ h) z X) q =
      if h' : ℓ ≤ q ∧ q < ℓ + m then z ⟨q - ℓ, by omega⟩ else readBit X q := by
  by_cases hq : q < V
  · rw [readBit_of_lt _ hq, readBit_of_lt _ hq, glue_blockEmb_apply]
  · rw [readBit_of_le _ (not_lt.mp hq), readBit_of_le _ (not_lt.mp hq), dite_eq_right]
    intro h'
    omega

/-- A string is zero from `ℓ` on when its bits from `ℓ` on read `false`. -/
theorem zeroFrom_iff_readBit {Y : Fin V → Bool} :
    ZeroFrom ℓ Y ↔ ∀ q, ℓ ≤ q → readBit Y q = false := by
  refine ⟨fun hY q hq => ?_, fun hY q hq => by simpa using hY q hq⟩
  by_cases hqV : q < V
  · rw [readBit_of_lt _ hqV]
    exact hY _ hq
  · exact readBit_of_le _ (not_lt.mp hqV)

/-- Reading bits before the block of `glue (blockEmb ℓ h) z X` reads `X`. -/
theorem ofFn_readBit_glue_blockEmb_of_le (h : ℓ + m ≤ V) (z : Fin m → Bool) (X : Fin V → Bool)
    {a k : ℕ} (hk : a + k ≤ ℓ) :
    (List.ofFn fun i : Fin k => readBit (glue (blockEmb ℓ h) z X) (a + i)) =
      List.ofFn fun i : Fin k => readBit X (a + i) :=
  congrArg List.ofFn (funext fun i => by rw [readBit_glue_blockEmb, dite_eq_right (by omega)])

/-- Reading the block of `glue (blockEmb ℓ h) z X` reads `z`. -/
theorem ofFn_readBit_glue_blockEmb_self (h : ℓ + m ≤ V) (z : Fin m → Bool) (X : Fin V → Bool)
    {k : ℕ} (hk : k ≤ m) :
    (List.ofFn fun i : Fin k => readBit (glue (blockEmb ℓ h) z X) (ℓ + i)) =
      List.ofFn fun i : Fin k => readBit z i := by
  refine congrArg List.ofFn (funext fun i => ?_)
  rw [readBit_glue_blockEmb, dite_eq_left (by omega), readBit_of_lt _ (by omega)]
  congr 1
  ext
  simp

namespace Circuit

/-- **The amplitudes after a stage**: classical codes `R` write `g X` on the block
`ℓ, …, ℓ + m - 1` of every basis string `X` zero from `ℓ` on, and the circuit `D` then runs on the
block. On a state `ψ` supported on such strings, the amplitude at `Y` is zero unless `Y` is zero
from `ℓ + m` on, and otherwise that of `ψ` at `Y` with the block cleared times the entry of `D`
from `g` of it to the block of `Y`. -/
theorem eval_stage_apply (h : ℓ + m ≤ V) {R : List GateCode} (hR : IsClassical V R)
    {g : (Fin V → Bool) → Fin m → Bool}
    (hRg : ∀ X, ZeroFrom ℓ X → classicalRun R X = glue (blockEmb ℓ h) (g X) X)
    (D : Circuit m) {ψ : Qubits V} (hψ : ∀ X, ψ.ofLp X ≠ 0 → ZeroFrom ℓ X) (Y : Fin V → Bool) :
    (eval (mapWires (blockEmb ℓ h) D) (eval (ofCodes V R) ψ)).ofLp Y =
      if ZeroFrom (ℓ + m) Y then
        (matrix D : Matrix _ _ ℂ) (Y ∘ blockEmb ℓ h)
            (g (glue (blockEmb ℓ h) (fun _ => false) Y)) *
          ψ.ofLp (glue (blockEmb ℓ h) (fun _ => false) Y)
      else 0 := by
  set e := blockEmb ℓ h
  set Y₀ := glue e (fun _ => false) Y
  have hφ (w : Fin m → Bool) : (eval (ofCodes V R) ψ).ofLp (glue e w Y) =
      if ZeroFrom (ℓ + m) Y ∧ w = g Y₀ then ψ.ofLp Y₀ else 0 := by
    rw [eval_ofCodes_apply hR]
    set X := classicalUnrun R (glue e w Y)
    have hX : classicalRun R X = glue e w Y := classicalRun_classicalUnrun hR _
    by_cases hψX : ψ.ofLp X = 0
    · rw [hψX]
      split_ifs with hc
      · have hrun : classicalRun R Y₀ = glue e w Y := by
          rw [hRg Y₀ (zeroFrom_glue_blockEmb_false h hc.1), ← hc.2, glue_blockEmb_glue]
        rw [← classicalUnrun_classicalRun hR Y₀, hrun, ← hψX]
      · rfl
    · have hXz := hψ X hψX
      rw [hRg X hXz] at hX
      have hw : g X = w := by
        simpa using congrArg (· ∘ e) hX
      have hoff (q : Fin V) (hq : ¬ (ℓ ≤ q.val ∧ q.val < ℓ + m)) : X q = Y q := by
        simpa [e, glue_blockEmb_apply, hq] using congrFun hX q
      have hXY₀ : X = Y₀ := by
        funext q
        simp only [Y₀, e, glue_blockEmb_apply]
        split_ifs with hq
        · exact hXz q hq.1
        · exact hoff q hq
      have hYz : ZeroFrom (ℓ + m) Y := fun q hq => by
        rw [← hoff q (by omega)]
        exact hXz q (by omega)
      have hc : ZeroFrom (ℓ + m) Y ∧ w = g Y₀ := ⟨hYz, by rw [← hw, hXY₀]⟩
      simp only [hc, and_self, ite_true, hXY₀]
  have happly : (eval (mapWires e D) (eval (ofCodes V R) ψ)).ofLp Y =
      ∑ Z, (matrix (mapWires e D) : Matrix _ _ ℂ) Y Z * (eval (ofCodes V R) ψ).ofLp Z := by
    simp [eval, Matrix.mulVec, dotProduct]
  have hsymm (Z : Fin V → Bool) : AgreeOff e Y Z ↔ AgreeOff e Z Y := ⟨.symm, .symm⟩
  simp only [happly, matrix_mapWires, hsymm, ite_mul, zero_mul]
  rw [sum_agreeOff e Y fun Z => (matrix D : Matrix _ _ ℂ) (Y ∘ e) (Z ∘ e) *
    (eval (ofCodes V R) ψ).ofLp Z]
  simp only [glue_comp, hφ, mul_ite, mul_zero, ite_and]
  split_ifs with hY
  · simp
  · simp

/-- **The outcome probabilities after a stage**: measuring after the stage is measuring `ψ` and
then running `D` on the word written on the block. -/
theorem measureProb_stage (h : ℓ + m ≤ V) {R : List GateCode} (hR : IsClassical V R)
    {g : (Fin V → Bool) → Fin m → Bool}
    (hRg : ∀ X, ZeroFrom ℓ X → classicalRun R X = glue (blockEmb ℓ h) (g X) X)
    (D : Circuit m) {ψ : Qubits V} (hψ : ∀ X, ψ.ofLp X ≠ 0 → ZeroFrom ℓ X)
    (E : Finset (Fin V → Bool)) :
    measureProb (eval (mapWires (blockEmb ℓ h) D) (eval (ofCodes V R) ψ)) E =
      ∑ X, ‖ψ.ofLp X‖ ^ 2 * ∑ z : Fin m → Bool,
        if glue (blockEmb ℓ h) z X ∈ E then ‖(matrix D : Matrix _ _ ℂ) z (g X)‖ ^ 2 else 0 := by
  have hst := eval_stage_apply h hR hRg D hψ
  set e := blockEmb ℓ h
  have hX (X : Fin V → Bool) (hX : ¬ ZeroFrom ℓ X) : ψ.ofLp X = 0 := by
    by_contra h0
    exact hX (hψ X h0)
  have hrhs : (∑ X, ‖ψ.ofLp X‖ ^ 2 * ∑ z : Fin m → Bool,
      if glue e z X ∈ E then ‖(matrix D : Matrix _ _ ℂ) z (g X)‖ ^ 2 else 0) =
      ∑ p ∈ univ.filter (ZeroFrom ℓ) ×ˢ (univ : Finset (Fin m → Bool)),
        if glue e p.2 p.1 ∈ E then
          ‖(matrix D : Matrix _ _ ℂ) p.2 (g p.1)‖ ^ 2 * ‖ψ.ofLp p.1‖ ^ 2 else 0 := by
    rw [sum_product, ← sum_filter_add_sum_filter_not univ (ZeroFrom ℓ)]
    rw [sum_eq_zero (s := univ.filter fun X => ¬ ZeroFrom ℓ X) fun X hX' => by
      rw [hX X (mem_filter.mp hX').2]
      simp, add_zero]
    refine sum_congr rfl fun X _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    split_ifs <;> ring
  rw [hrhs, measureProb]
  simp only [hst]
  rw [← sum_filter_add_sum_filter_not E (ZeroFrom (ℓ + m))]
  rw [sum_eq_zero (s := E.filter fun Y => ¬ ZeroFrom (ℓ + m) Y) fun Y hY => by
    simp [(mem_filter.mp hY).2], add_zero]
  rw [← sum_filter_add_sum_filter_not (univ.filter (ZeroFrom ℓ) ×ˢ univ)
    fun p : (Fin V → Bool) × (Fin m → Bool) => glue e p.2 p.1 ∈ E]
  rw [sum_eq_zero (s := (univ.filter (ZeroFrom ℓ) ×ˢ univ).filter
    fun p : (Fin V → Bool) × (Fin m → Bool) => glue e p.2 p.1 ∉ E) fun p hp => by
    simp [(mem_filter.mp hp).2], add_zero]
  refine sum_nbij' (fun Y => (glue e (fun _ => false) Y, Y ∘ e)) (fun p => glue e p.2 p.1)
    (fun Y hY => ?_) (fun p hp => ?_) (fun Y hY => ?_) (fun p hp => ?_) (fun Y hY => ?_)
  · obtain ⟨hYE, hYz⟩ := mem_filter.mp hY
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,
      zeroFrom_glue_blockEmb_false h hYz⟩, mem_univ _⟩, ?_⟩
    simpa [e, glue_blockEmb_glue] using hYE
  · obtain ⟨hp', hpE⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hpE, zeroFrom_glue_blockEmb h _
      (mem_filter.mp (mem_product.mp hp').1).2⟩
  · simp [e, glue_blockEmb_glue]
  · obtain ⟨hp', -⟩ := mem_filter.mp hp
    have hpz := (mem_filter.mp (mem_product.mp hp').1).2
    simp [e, glue_blockEmb_glue, glue_blockEmb_false h hpz]
  · obtain ⟨hYE, hYz⟩ := mem_filter.mp hY
    have hE : glue e (Y ∘ e) (glue e (fun _ => false) Y) ∈ E := by
      simpa [e, glue_blockEmb_glue] using hYE
    simp only [hYz, ite_true, norm_mul, mul_pow, hE]

/-- The outcome probabilities of a circuit started in a basis state sum to one. -/
theorem sum_norm_matrix_sq (D : Circuit m) (x : Fin m → Bool) :
    ∑ z : Fin m → Bool, ‖(matrix D : Matrix _ _ ℂ) z x‖ ^ 2 = 1 := by
  have h := measureProb_univ (run D x)
  rw [norm_run, one_pow, measureProb] at h
  simpa only [run, eval_ket_apply] using h

/-- After a stage, the state is supported on basis strings zero from `ℓ + m` on. -/
theorem zeroFrom_of_eval_stage (h : ℓ + m ≤ V) {R : List GateCode} (hR : IsClassical V R)
    {g : (Fin V → Bool) → Fin m → Bool}
    (hRg : ∀ X, ZeroFrom ℓ X → classicalRun R X = glue (blockEmb ℓ h) (g X) X)
    (D : Circuit m) {ψ : Qubits V} (hψ : ∀ X, ψ.ofLp X ≠ 0 → ZeroFrom ℓ X) (Y : Fin V → Bool)
    (hY : (eval (mapWires (blockEmb ℓ h) D) (eval (ofCodes V R) ψ)).ofLp Y ≠ 0) :
    ZeroFrom (ℓ + m) Y := by
  rw [eval_stage_apply h hR hRg D hψ] at hY
  by_contra hz
  exact hY (by simp [hz])

/-- An outcome after a stage comes from an outcome before it: its bits with the block cleared. -/
theorem ofLp_ne_zero_of_eval_stage (h : ℓ + m ≤ V) {R : List GateCode} (hR : IsClassical V R)
    {g : (Fin V → Bool) → Fin m → Bool}
    (hRg : ∀ X, ZeroFrom ℓ X → classicalRun R X = glue (blockEmb ℓ h) (g X) X)
    (D : Circuit m) {ψ : Qubits V} (hψ : ∀ X, ψ.ofLp X ≠ 0 → ZeroFrom ℓ X) (Y : Fin V → Bool)
    (hY : (eval (mapWires (blockEmb ℓ h) D) (eval (ofCodes V R) ψ)).ofLp Y ≠ 0) :
    ψ.ofLp (glue (blockEmb ℓ h) (fun _ => false) Y) ≠ 0 := by
  rw [eval_stage_apply h hR hRg D hψ] at hY
  intro h0
  exact hY (by simp [h0])

/-- **Outcomes before the block keep their probabilities**: an event decided by the qubits
before the block has the same probability after the stage as before. -/
theorem measureProb_stage_of_prefix (h : ℓ + m ≤ V) {R : List GateCode} (hR : IsClassical V R)
    {g : (Fin V → Bool) → Fin m → Bool}
    (hRg : ∀ X, ZeroFrom ℓ X → classicalRun R X = glue (blockEmb ℓ h) (g X) X)
    (D : Circuit m) {ψ : Qubits V} (hψ : ∀ X, ψ.ofLp X ≠ 0 → ZeroFrom ℓ X)
    {E : Finset (Fin V → Bool)}
    (hE : ∀ X z, ZeroFrom ℓ X → (glue (blockEmb ℓ h) z X ∈ E ↔ X ∈ E)) :
    measureProb (eval (mapWires (blockEmb ℓ h) D) (eval (ofCodes V R) ψ)) E =
      measureProb ψ E := by
  rw [measureProb_stage h hR hRg D hψ, measureProb, ← sum_filter_add_sum_filter_not univ
    (· ∈ E), filter_mem_eq_inter, univ_inter]
  rw [sum_eq_zero (s := univ.filter fun X => X ∉ E) fun X hX => ?_, add_zero]
  · refine sum_congr rfl fun X hXE => ?_
    by_cases h0 : ψ.ofLp X = 0
    · simp [h0]
    · simp only [hE X _ (hψ X h0), hXE, ite_true, sum_norm_matrix_sq, mul_one]
  · by_cases h0 : ψ.ofLp X = 0
    · simp [h0]
    · simp [hE X _ (hψ X h0), (mem_filter.mp hX).2]

/-- **A conditional bound for a stage**: if every outcome `X` before the stage leads into `E` with
conditional probability at most `c` when it lies in `A`, and never otherwise, then `E` has
probability at most `c` times that of `A`. -/
theorem measureProb_stage_le (h : ℓ + m ≤ V) {R : List GateCode} (hR : IsClassical V R)
    {g : (Fin V → Bool) → Fin m → Bool}
    (hRg : ∀ X, ZeroFrom ℓ X → classicalRun R X = glue (blockEmb ℓ h) (g X) X)
    (D : Circuit m) {ψ : Qubits V} (hψ : ∀ X, ψ.ofLp X ≠ 0 → ZeroFrom ℓ X)
    {E A : Finset (Fin V → Bool)} {c : ℝ}
    (hc : ∀ X, ψ.ofLp X ≠ 0 → (∑ z : Fin m → Bool,
      if glue (blockEmb ℓ h) z X ∈ E then ‖(matrix D : Matrix _ _ ℂ) z (g X)‖ ^ 2 else 0) ≤
        if X ∈ A then c else 0) :
    measureProb (eval (mapWires (blockEmb ℓ h) D) (eval (ofCodes V R) ψ)) E ≤
      c * measureProb ψ A := by
  rw [measureProb_stage h hR hRg D hψ, measureProb, mul_sum, ← sum_filter_add_sum_filter_not
    univ (· ∈ A), filter_mem_eq_inter, univ_inter]
  refine (add_le_add (sum_le_sum fun X hX => ?_) (sum_nonpos fun X hX => ?_)).trans_eq
    (add_zero _)
  · by_cases h0 : ψ.ofLp X = 0
    · simp [h0]
    · have := hc X h0
      rw [ite_eq_left hX] at this
      calc _ ≤ ‖ψ.ofLp X‖ ^ 2 * c := mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := mul_comm _ _
  · by_cases h0 : ψ.ofLp X = 0
    · simp [h0]
    · have := hc X h0
      rw [ite_eq_right (mem_filter.mp hX).2] at this
      exact (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq (mul_zero _)


/-- **A stage fails independently**: when the outcome lands in `E` only if the earlier outcome
lies in `A` and the block outcome in `B`, and the block starts on `x₀` on `A`, the probability of
`E` is at most the probability of `B` for the block's circuit on `x₀` times that of `A`. -/
theorem measureProb_stage_le_mul (h : ℓ + m ≤ V) {R : List GateCode} (hR : IsClassical V R)
    {g : (Fin V → Bool) → Fin m → Bool}
    (hRg : ∀ X, ZeroFrom ℓ X → classicalRun R X = glue (blockEmb ℓ h) (g X) X)
    (D : Circuit m) {ψ : Qubits V} (hψ : ∀ X, ψ.ofLp X ≠ 0 → ZeroFrom ℓ X)
    {E A : Finset (Fin V → Bool)} {B : Finset (Fin m → Bool)} {x₀ : Fin m → Bool}
    (hE : ∀ X z, ψ.ofLp X ≠ 0 → glue (blockEmb ℓ h) z X ∈ E → X ∈ A ∧ z ∈ B)
    (hg : ∀ X, ψ.ofLp X ≠ 0 → X ∈ A → g X = x₀) :
    measureProb (eval (mapWires (blockEmb ℓ h) D) (eval (ofCodes V R) ψ)) E ≤
      measureProb (run D x₀) B * measureProb ψ A := by
  refine measureProb_stage_le h hR hRg D hψ fun X hX => ?_
  by_cases hXA : X ∈ A
  · rw [ite_eq_left hXA, hg X hX hXA, measureProb, ← univ_inter B, ← filter_mem_eq_inter,
      sum_filter]
    refine sum_le_sum fun z _ => ?_
    split_ifs with hz hzB hzB
    · simp [run, eval_ket_apply]
    · exact absurd (hE X z hX hz).2 hzB
    · positivity
    · exact le_rfl
  · rw [ite_eq_right hXA]
    exact (sum_eq_zero fun z _ => ite_eq_right fun hz => hXA (hE X z hX hz).1).le

/-- **A stage in gate codes**: the codes `A`, then `B`, then `C` shifted onto the block of `W`
qubits from `o` on. -/
theorem run_append_shift {o W : ℕ} (h : o + W ≤ V) (A B : List GateCode)
    {C : List GateCode} (hC : ∀ g ∈ C, g.WellFormed W) (X : Fin V → Bool) :
    run (ofCodes V (A ++ (B ++ C.map (GateCode.shift o)))) X =
      eval (mapWires (blockEmb o h) (ofCodes W C)) (eval (ofCodes V B) (run (ofCodes V A) X)) := by
  simp only [run, ofCodes_append, eval_append, ofCodes_map_shift h hC]

end Circuit

/-- **Reversible XOR codes write a block**: codes `R` that add `f (bits)` to the `m` qubits after
the first `ℓ`, for the first `ℓ` bits `bits`, write `f` of the first `ℓ` qubits on that block of
every basis string zero from `ℓ` on. This is the hypothesis on `R` of a stage. -/
theorem classicalRun_eq_glue_of_xor (h : ℓ + m ≤ V) {R : List GateCode} (hR : IsClassical V R)
    {f : List Bool → List Bool}
    (hRrun : ∀ (b : BitString ℓ) (y : BitString m),
      (Circuit.ofCodes V R).eval (ket (inputState V (List.ofFn b ++ List.ofFn y))) =
        ket (inputState V (List.ofFn b ++
          List.ofFn (y + Cslib.BitString.ofList m (f (List.ofFn b))))))
    (X : Fin V → Bool) (hX : ZeroFrom ℓ X) :
    classicalRun R X = glue (blockEmb ℓ h)
      (Cslib.BitString.ofList m (f (List.ofFn fun i : Fin ℓ => readBit X i))) X := by
  set b : BitString ℓ := fun i => readBit X i
  have hXeq : X = inputState V (List.ofFn b ++ List.ofFn (0 : BitString m)) :=
    funext_readBit fun q => by
      rw [readBit_inputState_append h]
      split_ifs with hq
      · rfl
      · exact zeroFrom_iff_readBit.mp hX q (by omega)
      · exact zeroFrom_iff_readBit.mp hX q (by omega)
  have hRX : classicalRun R X = inputState V (List.ofFn b ++ List.ofFn
      ((0 : BitString m) + Cslib.BitString.ofList m (f (List.ofFn b)))) := by
    have h1 := (Circuit.eval_ofCodes_ket hR X).symm.trans (hXeq ▸ hRrun b 0)
    have h2 := congrArg (fun ψ : Qubits V => ψ.ofLp (classicalRun R X)) h1
    simpa [ket_apply, eq_comm] using h2
  rw [hRX, zero_add]
  refine funext_readBit fun q => ?_
  rw [readBit_inputState_append h, readBit_glue_blockEmb]
  split_ifs <;> first | omega | rfl | exact (zeroFrom_iff_readBit.mp hX q (by omega)).symm

/-! ### Classical post-processing -/

/-- **Classical post-processing onto the input**: the reversible classical codes `R` add
`x ⊕ F (bits)` to the `n` zero qubits after the first `ℓ`, for the first `ℓ` measured bits `bits`
that begin with the input `x`. CNOT gates then add those qubits onto the input, which leaves
`F (bits)` on it. -/
theorem ofFn_readBit_classicalRun_xorCopy {V ℓ n : ℕ} (hnℓ : n ≤ ℓ) (hV : ℓ + n ≤ V)
    {R : List GateCode} (hR : IsClassical V R) {F : List Bool → List Bool}
    (hF : ∀ b, (F b).length = n)
    (hRrun : ∀ (b : BitString ℓ) (y : BitString n),
      (Circuit.ofCodes V R).eval (ket (inputState V (List.ofFn b ++ List.ofFn y))) =
        ket (inputState V (List.ofFn b ++ List.ofFn (y + Cslib.BitString.ofList n
          (List.zipWith xor ((List.ofFn b).take n) (F (List.ofFn b)))))))
    (Y : Fin V → Bool) (hY : ∀ q, ℓ ≤ q → readBit Y q = false) :
    List.ofFn (fun i : Fin n => readBit (classicalRun (R ++
        (List.range n).map fun i => ⟨false, i, [ℓ + i]⟩) Y) i) =
      F (List.ofFn fun i : Fin ℓ => readBit Y i) := by
  set Z := glue (blockEmb ℓ hV) (Cslib.BitString.ofList n (List.zipWith xor
    ((List.ofFn fun i : Fin ℓ => readBit Y i).take n) (F (List.ofFn fun i : Fin ℓ => readBit Y i))))
    Y
  have hRY : classicalRun R Y = Z :=
    classicalRun_eq_glue_of_xor (f := fun bs => List.zipWith xor (bs.take n) (F bs)) hV hR hRrun Y
      (zeroFrom_iff_readBit.mpr hY)
  have hcopy := (readBit_classicalRun_cnotCopy (m := V) (k := n) (fun i => i) (fun i => ℓ + i)
    (fun i hi => by omega) (fun i _ j _ h => h) (fun i hi j _ => by omega) Z).1
  refine List.ext_getElem (by simp [hF]) fun i hi _ => ?_
  have hin : i < n := by simpa using hi
  simp only [List.getElem_ofFn, classicalRun_append, hRY]
  rw [hcopy i hin, readBit_glue_blockEmb, readBit_glue_blockEmb]
  split_ifs <;> try omega
  simp [Cslib.BitString.ofList, List.getD_eq_getElem?_getD, hin, hF, show i < ℓ by omega]

/-- A segment of the bits read from a register. -/
theorem take_drop_ofFn_readBit {V ℓ a c : ℕ} (h : a + c ≤ ℓ) (Y : Fin V → Bool) :
    ((List.ofFn fun i : Fin ℓ => readBit Y i).drop a).take c =
      List.ofFn fun i : Fin c => readBit Y (a + i) := by
  refine List.ext_getElem (by simp; omega) fun i h₁ _ => ?_
  simp

/-- Reading `c` qubits from `a` on is a slice of the list of all qubits. -/
theorem ofFn_readBit_add {V a c : ℕ} (h : a + c ≤ V) (Y : Fin V → Bool) :
    (List.ofFn fun i : Fin c => readBit Y (a + i)) = ((List.ofFn Y).drop a).take c := by
  rw [← take_drop_ofFn_readBit (V := V) h]
  exact congrArg _ (congrArg _ (congrArg List.ofFn (funext fun i => readBit_of_lt Y i.isLt)))

/-- A classical circuit reaches `E` at least as often as the state is in `G` when it maps every
outcome of `G` in the support into `E`. -/
theorem Circuit.measureProb_le_eval_ofCodes {V : ℕ} {T : List GateCode} (hT : IsClassical V T)
    (ψ : Qubits V) (G E : Finset (Fin V → Bool))
    (h : ∀ Y, ψ.ofLp Y ≠ 0 → Y ∈ G → classicalRun T Y ∈ E) :
    measureProb ψ G ≤ measureProb (Circuit.eval (Circuit.ofCodes V T) ψ) E := by
  rw [Circuit.measureProb_eval_ofCodes hT, measureProb, ← sum_filter]
  rw [← Finset.sum_filter_ne_zero]
  refine sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_) fun _ _ _ => by positivity
  obtain ⟨hYG, hY0⟩ := mem_filter.mp hY
  exact mem_filter.mpr ⟨mem_univ _, h Y (fun h0 => hY0 (by simp [h0])) hYG⟩

end Cslib.Quantum
