/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.LocalTest
public import CslibFrontier.Foundations.BooleanAnalysis.HadamardTester
public import CslibFrontier.Foundations.BooleanAnalysis.LongCode
public import Mathlib.Data.Fin.VecNotation
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Foundations.Data.Hamming
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith

/-!
# The Hadamard assignment tester

An **assignment tester** [Dinur, Definition 3.1][Dinur2005] for a constraint `C` on the labels of
the two ends of an edge checks, with a constant number of queries and a constant rejection rate,
that two tables encode labels satisfying `C`. It is handed the tables and a proof; it accepts the
encodings of satisfying labels together with an honest proof, and rejects every proof with
probability at least a constant times the distance of the tables from the encodings of the closest
satisfying labels. Running it on every edge of a constraint graph over a large alphabet reduces the
alphabet to a constant one (`PCP.ConstraintGraph.compose`): for this, the number of queries and
the rejection rate must not depend on the alphabet, however large the proof is.

The tester here, for constraints on labels in a finite type `α`, follows Arora and Barak
[Arora and Barak, Chapter 22][AroraBarak09] and is built on the Hadamard tester for quadratic
equations (`BitString.exists_forall_hadamardCode_tensor_eq_of_le_blrAcceptance`).

* A label `a` is encoded by its **long code** `BitString.longCode a`, the dictator `r ↦ r a` on
  `α → Bool`, which is the Hadamard encoding of the unit vector of `a`. The long codes of distinct
  labels differ on half of the inputs, so a table within relative distance `1/4` of a long code
  determines its label (`BitString.eq_of_hammingDist_longCode_lt`).
* The labels `σ : Fin 2 → α` of the two ends are described by Boolean variables indexed by
  `Fin 2 × α`, their **one-hot encoding** `HadamardTester.oneHot σ`. The constraint becomes a
  system of quadratic
  equations in the variables (`HadamardTester.equationCoeff`): no two variables incompatible with
  `C` are both set, and an odd number of the variables of each end are set. Its solutions are the
  one-hot encodings of the labels satisfying `C`
  (`HadamardTester.forall_hadamardCode_tensor_equationCoeff_iff`). Reading the Hadamard encoding of
  the one-hot encoding at the vector that is `r` on the variables of an end and zero elsewhere
  (`HadamardTester.endEmbed`) reads the long code of the label of that end at `r`.
* The proof consists of a *linear table*, supposedly the Hadamard encoding of the variables, and a
  *quadratic table*, supposedly that of their tensor square. On independent random strings, the
  tester `hadamardTester C` runs five checks, each a local test (`PCP.LocalTest`): the linearity
  test on both tables, the tensor test, the equation test for the quadratic equations of `C`, and
  the *input test*, which compares the bit of the table of a random end at a random point with the
  self-corrected read of the linear table at the corresponding vector. It accepts when all five
  do, and makes `17` queries.

If the tester accepts with probability at least `1 - ρ` for some `ρ < 1/28`, the linear table is
within `ρ` of the Hadamard encoding of a solution of the equations, which is the one-hot encoding of
labels satisfying `C`, and the input test puts the tables within distance `3ρ` of the long codes of
these labels (`HadamardTester.exists_inputDist_le_of_le_acceptProb`). So the tester rejects with
probability at least `1/28` times the distance of the tables from the long codes of satisfying
labels (`HadamardTester.exists_inputDist_div_le_one_sub_acceptProb`). As a constraint graph, over
the alphabet `Bool × (HadamardTester.Query → Bool)` of `2 ^ 18` symbols, it is an assignment tester
in the sense of Dinur: a labelling violates a proportion of the edges at least `1/476` times that
distance (`HadamardTester.exists_inputDist_div_le_unsatFrac`).

## Main definitions

* `Cslib.PCP.HadamardTester.oneHot`: the one-hot encoding of the labels of the two ends.
* `Cslib.PCP.HadamardTester.equationCoeff`, `Cslib.PCP.HadamardTester.equationRhs`: the quadratic
  equations of a constraint.
* `Cslib.PCP.HadamardTester.blrTest`, `Cslib.PCP.HadamardTester.tensorTest`,
  `Cslib.PCP.HadamardTester.equationTest`, `Cslib.PCP.HadamardTester.inputTest`: the checks of the
  tester, as local tests.
* `Cslib.PCP.HadamardTester.test`, `Cslib.PCP.hadamardTester`: the five-check conjunction and the
  assignment tester of a constraint.
* `Cslib.PCP.HadamardTester.inputDist`: the distance of the tables of a proof from the long codes
  of labels.
* `Cslib.PCP.HadamardTester.honestProof`: the proof of satisfying labels.

## Main results

* `Cslib.PCP.HadamardTester.forall_hadamardCode_tensor_equationCoeff_iff`: the solutions of the
  quadratic equations of a constraint are the one-hot encodings of its satisfying labels.
* `Cslib.PCP.HadamardTester.passes_honestProof`: completeness of the tester.
* `Cslib.PCP.HadamardTester.exists_inputDist_le_of_le_acceptProb`,
  `Cslib.PCP.HadamardTester.exists_inputDist_div_le_one_sub_acceptProb`,
  `Cslib.PCP.HadamardTester.one_div_le_one_sub_acceptProb_of_forall_not`: soundness of the tester.
* `Cslib.PCP.HadamardTester.satisfies_toConstraintGraph_honestProof`,
  `Cslib.PCP.HadamardTester.exists_inputDist_div_le_unsatFrac`,
  `Cslib.PCP.HadamardTester.one_div_le_unsatFrac_of_forall_not`: completeness and soundness of the
  tester as a constraint graph.

## References

* [I. Dinur, *The PCP theorem by gap amplification*][Dinur2007]
* [I. Dinur, *The PCP theorem by gap amplification*, ECCC TR05-046, revision 1][Dinur2005]
* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Cslib.PCP

open BitString

variable {α ι κ : Type*}

namespace HadamardTester

/-! ### The one-hot encoding and the quadratic equations of a constraint -/

/-- The **one-hot encoding** of the labels `σ : Fin 2 → α` of the two ends of an edge, as Boolean
variables indexed by `Fin 2 × α`: the variable `(b, a)` is set exactly when the end `b` has the
label `a`. -/
def oneHot [DecidableEq α] (σ : Fin 2 → α) : Fin 2 × α → Bool :=
  fun p ↦ decide (σ p.1 = p.2)

@[simp]
theorem oneHot_apply [DecidableEq α] (σ : Fin 2 → α) (p : Fin 2 × α) :
    oneHot σ p = decide (σ p.1 = p.2) :=
  rfl

/-- Two variables, given by an end and a label, are **compatible** with the constraint `C` when
some labels satisfying `C` set both of them. -/
def Compatible (C : α → α → Prop) (p p' : Fin 2 × α) : Prop :=
  ∃ σ : Fin 2 → α, C (σ 0) (σ 1) ∧ σ p.1 = p.2 ∧ σ p'.1 = p'.2

variable [Fintype α] [DecidableEq α]

open Classical in
/-- The coefficients of the **quadratic equations of the constraint `C`** in the variables `x`, as
linear equations `hadamardCode (tensor x x) (equationCoeff C e) = equationRhs e` in the tensor
square of the variables: for every pair of variables incompatible with `C` (`inl`), the equation
saying that they are not both set, and for every end (`inr`), the equation saying that an odd
number of its variables are set. Their solutions are the one-hot encodings of the labels
satisfying `C` (`forall_hadamardCode_tensor_equationCoeff_iff`). -/
noncomputable def equationCoeff (C : α → α → Prop) :
    (Fin 2 × α) × (Fin 2 × α) ⊕ Fin 2 → (Fin 2 × α) × (Fin 2 × α) → Bool :=
  Sum.elim (fun q ↦ if Compatible C q.1 q.2 then 0 else Pi.single q true)
    fun b ↦ ∑ a, Pi.single ((b, a), (b, a)) true

/-- The right-hand sides of the quadratic equations of a constraint: `0` for the pairs of
variables, `1` for the ends. -/
def equationRhs : (Fin 2 × α) × (Fin 2 × α) ⊕ Fin 2 → Bool :=
  Sum.elim 0 1

open Classical in
/-- The quadratic equations of `C` on the tensor square of `x` split into the equations of the
pairs of variables and those of the ends. -/
private theorem forall_hadamardCode_tensor_equationCoeff_iff_and {C : α → α → Prop}
    {x : Fin 2 × α → Bool} :
    (∀ e, hadamardCode (tensor x x) (equationCoeff C e) = equationRhs e) ↔
      (∀ p p', ¬ Compatible C p p' → (x p && x p') = false) ∧
        ∀ b, ∑ a, x (b, a) = true := by
  rw [Sum.forall, Prod.forall]
  refine and_congr (forall₂_congr fun p p' ↦ ?_) (forall_congr' fun b ↦ ?_)
  · simp only [equationCoeff, equationRhs, Sum.elim_inl]
    split_ifs with h
    · simp [hadamardCode_apply, h, Bool.zero_eq_false]
    · simp [h, Bool.zero_eq_false]
  · simp only [equationCoeff, equationRhs, Sum.elim_inr, hadamardCode_apply, dotProduct_sum]
    simp [← Bool.one_eq_true]

/-- **The quadratic equations of a constraint**: their solutions are exactly the one-hot encodings
of the labels satisfying the constraint. -/
theorem forall_hadamardCode_tensor_equationCoeff_iff {C : α → α → Prop}
    {x : Fin 2 × α → Bool} :
    (∀ e, hadamardCode (tensor x x) (equationCoeff C e) = equationRhs e) ↔
      ∃ σ : Fin 2 → α, C (σ 0) (σ 1) ∧ x = oneHot σ := by
  rw [forall_hadamardCode_tensor_equationCoeff_iff_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨hpair, hsum⟩
    have hex (b : Fin 2) : ∃ a, x (b, a) = true := by
      by_contra! h
      simpa [h, ← Bool.zero_eq_false] using hsum b
    choose σ hσ using hex
    have hboth {p p' : Fin 2 × α} (hp : x p = true) (hp' : x p' = true) : Compatible C p p' :=
      by_contra fun hpp' ↦ by simpa [hp, hp'] using hpair p p' hpp'
    refine ⟨σ, ?_, funext fun ⟨b, a⟩ ↦ ?_⟩
    · obtain ⟨τ, hτ, h0, h1⟩ := hboth (hσ 0) (hσ 1)
      dsimp only at h0 h1
      exact h0 ▸ h1 ▸ hτ
    · by_cases ha : σ b = a
      · simpa [← ha] using hσ b
      · simp only [oneHot_apply, decide_eq_false ha, Bool.eq_false_iff]
        exact fun hx ↦ (hboth hx (hσ b)).elim fun _ ⟨_, hτ, hτ'⟩ ↦ ha (hτ'.symm.trans hτ)
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨fun p p' hpp' ↦ Bool.eq_false_iff.2 fun h ↦
        hpp' ⟨σ, hσ, by simpa [oneHot_apply] using h⟩,
      fun b ↦ by simpa [oneHot_apply] using
        sum_eq_single (σ b) (fun a _ ha ↦ decide_eq_false ha.symm) (by simp)⟩

/-- The assignment of the variables that is `r` on the variables of the end `b` and zero on those
of the other end. -/
def endEmbed (b : Fin 2) (r : α → Bool) : Fin 2 × α → Bool :=
  fun p ↦ decide (p.1 = b) && r p.2

/-- The Hadamard encoding of the one-hot encoding of the labels `σ`, read at `endEmbed b r`, is the
long code of the label of the end `b`, read at `r`. -/
private theorem hadamardCode_oneHot_endEmbed (σ : Fin 2 → α) (b : Fin 2) (r : α → Bool) :
    hadamardCode (oneHot σ) (endEmbed b r) = longCode (σ b) r := by
  rw [hadamardCode_apply, dotProduct, Fintype.sum_prod_type, sum_eq_single_of_mem b (mem_univ _),
    longCode_eq_hadamardCode, hadamardCode_apply, dotProduct]
  · refine sum_congr rfl fun a _ ↦ ?_
    by_cases h : σ b = a <;> simp [endEmbed, h, Ne.symm, Bool.zero_eq_false]
  · exact fun b' _ hb' ↦ sum_eq_zero fun _ _ ↦ by
      simp [endEmbed, hb', Bool.mul_eq_and, Bool.zero_eq_false]

/-! ### The checks, as local tests -/

variable (ι) in
/-- The **linearity test** of Blum, Luby and Rubinfeld, as a local test on a table
`f : (ι → Bool) → Bool`: on the random string `(x, y)`, it reads `f` at `x`, `y` and `x + y`, and
accepts when `(f x ^^ f y) = f (x + y)`. -/
def blrTest : LocalTest (ι → Bool) ((ι → Bool) × (ι → Bool)) (Fin 3) Bool where
  query ω := ![ω.1, ω.2, ω.1 + ω.2]
  Accepts _ a := (a 0 ^^ a 1) = a 2

/-- The linearity test accepts with the probability `blrAcceptance`. -/
theorem acceptProb_blrTest [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool) :
    (blrTest ι).acceptProb f = blrAcceptance f := by
  simp only [LocalTest.acceptProb, Fintype.expect_prod_type, LocalTest.Passes, blrTest,
    blrAcceptance, Matrix.cons_val]
  exact expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ by congr

/-- Second vector `z` in a tensor-test randomness tuple `(y, z, r, s, t)`. -/
abbrev tensorSecond {ι : Type*}
    (ω : (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι × ι → Bool)) : ι → Bool :=
  ω.2.1

/-- First self-correction mask `r` in a tensor-test randomness tuple `(y, z, r, s, t)`. -/
abbrev tensorMaskFirst {ι : Type*}
    (ω : (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι × ι → Bool)) : ι → Bool :=
  ω.2.2.1

/-- Second self-correction mask `s` in a tensor-test randomness tuple `(y, z, r, s, t)`. -/
abbrev tensorMaskSecond {ι : Type*}
    (ω : (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι × ι → Bool)) : ι → Bool :=
  ω.2.2.2.1

/-- Product-table self-correction mask `t` in a tensor-test randomness tuple `(y, z, r, s, t)`. -/
abbrev tensorMaskProd {ι : Type*}
    (ω : (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι × ι → Bool)) : ι × ι → Bool :=
  ω.2.2.2.2

variable (ι) in
/-- The **tensor test**, as a local test on the pair of tables `Sum.elim f g`: on the random string
`(y, z, r, s, t)`, it compares the self-corrected read of `g` at `tensor y z` with randomness `t`
with the product of the self-corrected reads of `f` at `y` and `z` with randomnesses `r` and `s`.
-/
def tensorTest : LocalTest ((ι → Bool) ⊕ (ι × ι → Bool))
    ((ι → Bool) × (ι → Bool) × (ι → Bool) × (ι → Bool) × (ι × ι → Bool)) (Fin 6) Bool where
  query ω := ![.inr (tensorMaskProd ω), .inr (tensor ω.1 (tensorSecond ω) + tensorMaskProd ω),
    .inl (tensorMaskFirst ω), .inl (ω.1 + tensorMaskFirst ω),
    .inl (tensorMaskSecond ω), .inl (tensorSecond ω + tensorMaskSecond ω)]
  Accepts _ a := (a 0 ^^ a 1) = ((a 2 ^^ a 3) && (a 4 ^^ a 5))

/-- The tensor test accepts with the probability `tensorTestAcceptance`. -/
theorem acceptProb_tensorTest [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool)
    (g : (ι × ι → Bool) → Bool) :
    (tensorTest ι).acceptProb (Sum.elim f g) = tensorTestAcceptance f g := by
  simp only [LocalTest.acceptProb, Fintype.expect_prod_type, LocalTest.Passes, tensorTest,
    tensorTestAcceptance, selfCorrect, Matrix.cons_val, Sum.elim_inl, Sum.elim_inr]
  exact expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦
    expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ by congr

/-- The **equation test** for the linear equations `hadamardCode w (A e) = b e`, as a local test on
a table `g : (ι → Bool) → Bool`: on the random string `(k, t)`, it compares the self-corrected read
of `g` at the sum of the `A e` with `k e` set, with randomness `t`, with the sum of the `b e` with
`k e` set. -/
def equationTest [Fintype κ] (A : κ → ι → Bool) (b : κ → Bool) :
    LocalTest (ι → Bool) ((κ → Bool) × (ι → Bool)) (Fin 2) Bool where
  query ω := ![ω.2, (fun j ↦ hadamardCode ω.1 fun e ↦ A e j) + ω.2]
  Accepts ω a := (a 0 ^^ a 1) = hadamardCode ω.1 b

/-- The equation test accepts with the probability `equationTestAcceptance`. -/
theorem acceptProb_equationTest [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (g : (ι → Bool) → Bool) (A : κ → ι → Bool) (b : κ → Bool) :
    (equationTest A b).acceptProb g = equationTestAcceptance g A b := by
  simp only [LocalTest.acceptProb, Fintype.expect_prod_type, LocalTest.Passes, equationTest,
    equationTestAcceptance, selfCorrect, Matrix.cons_val]
  exact expect_congr rfl fun _ _ ↦ expect_congr rfl fun _ _ ↦ by congr

/-- Point `r` in an input-test randomness tuple `(b, r, y)`. -/
abbrev inputPoint {α : Type*} (ω : Fin 2 × (α → Bool) × (Fin 2 × α → Bool)) : α → Bool := ω.2.1

/-- Self-correction mask `y` in an input-test randomness tuple `(b, r, y)`. -/
abbrev inputMask {α : Type*} (ω : Fin 2 × (α → Bool) × (Fin 2 × α → Bool)) : Fin 2 × α → Bool :=
  ω.2.2

variable (α) in
/-- The **input test**, as a local test on the tables of the two ends and the linear table,
`Sum.elim (fun p ↦ T p.1 p.2) f`: on the random string `(b, r, y)`, it compares the bit of the table
`T b` at `r` with the self-corrected read of `f` at `endEmbed b r` with randomness `y`. -/
def inputTest : LocalTest ((Fin 2 × (α → Bool)) ⊕ (Fin 2 × α → Bool))
    (Fin 2 × (α → Bool) × (Fin 2 × α → Bool)) (Fin 3) Bool where
  query ω := ![.inl (ω.1, inputPoint ω), .inr (inputMask ω),
    .inr (endEmbed ω.1 (inputPoint ω) + inputMask ω)]
  Accepts _ a := a 0 = (a 1 ^^ a 2)

open Classical in
/-- **Soundness of the input test**: if the linear table `f` is within relative distance `ε` of the
Hadamard encoding of `x`, then on average over the ends `b`, the table `T b` is within relative
distance `1 - p + 2ε` of `r ↦ hadamardCode x (endEmbed b r)`, where `p` is the acceptance
probability of the input test. -/
private theorem expect_hammingDist_div_le_one_sub_acceptProb_inputTest
    {T : Fin 2 → (α → Bool) → Bool}
    {f : (Fin 2 × α → Bool) → Bool} {x : Fin 2 × α → Bool} {ε : ℝ}
    (hf : (hammingDist f (hadamardCode x) : ℝ) / 2 ^ Fintype.card (Fin 2 × α) ≤ ε) :
    𝔼 b, (hammingDist (T b) (fun r ↦ hadamardCode x (endEmbed b r)) : ℝ) / 2 ^ Fintype.card α ≤
      1 - (inputTest α).acceptProb (Sum.elim (fun p ↦ T p.1 p.2) f) + 2 * ε := by
  have hsc : 𝔼 b : Fin 2, 𝔼 r : α → Bool, 𝔼 y,
      (1 - if selfCorrect f (endEmbed b r) y = hadamardCode x (endEmbed b r) then (1 : ℝ) else 0) ≤
      2 * ε :=
    expect_le univ_nonempty fun b _ ↦ Fintype.expect_expect_one_sub_le fun r ↦
      one_sub_two_mul_le_expect_selfCorrect_hadamardCode hf (endEmbed b r)
  calc 𝔼 b, (hammingDist (T b) (fun r ↦ hadamardCode x (endEmbed b r)) : ℝ) / 2 ^ Fintype.card α
      = 𝔼 b, 𝔼 r, 𝔼 _y : Fin 2 × α → Bool,
          if T b r ≠ hadamardCode x (endEmbed b r) then (1 : ℝ) else 0 := by
        simp only [Fintype.expect_const, ← hammingDist_div_eq_expect, Fintype.card_fun,
          Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 𝔼 b, 𝔼 r, 𝔼 y,
          ((1 - if (inputTest α).Passes (Sum.elim (fun p ↦ T p.1 p.2) f) (b, r, y) then (1 : ℝ)
              else 0) +
          (1 - if selfCorrect f (endEmbed b r) y = hadamardCode x (endEmbed b r)
              then 1 else 0)) := by
        gcongr with b _ r _ y _
        by_cases h₂ : (inputTest α).Passes (Sum.elim (fun p ↦ T p.1 p.2) f) (b, r, y) <;>
          by_cases h₃ : selfCorrect f (endEmbed b r) y = hadamardCode x (endEmbed b r) <;>
          by_cases h₁ : T b r = hadamardCode x (endEmbed b r) <;>
          first | exact absurd (Eq.trans h₂ h₃) h₁ | simp [-hadamardCode_apply, h₁, h₂, h₃]
    _ ≤ 1 - (inputTest α).acceptProb (Sum.elim (fun p ↦ T p.1 p.2) f) + 2 * ε := by
        simp only [LocalTest.acceptProb, Fintype.expect_prod_type, expect_add_distrib,
          expect_sub_distrib, Fintype.expect_const] at hsc ⊢
        linarith

/-! ### The tester -/

variable (α) in
/-- The assignments of the variables `Fin 2 × α`: the positions of the linear table, and the random
strings of its checks. -/
abbrev LinPos : Type _ :=
  Fin 2 × α → Bool

variable (α) in
/-- The assignments of the pairs of variables: the positions of the quadratic table, and the random
strings of its checks. -/
abbrev QuadPos : Type _ :=
  (Fin 2 × α) × (Fin 2 × α) → Bool

variable (α) in
/-- The random strings of the equation test: the sets of quadratic equations of a constraint. -/
abbrev EqnRand : Type _ :=
  (Fin 2 × α) × (Fin 2 × α) ⊕ Fin 2 → Bool

/- The instances on the recurring factors of the positions and random strings are declared on them,
rather than found on the function types they unfold to, so that the instances on the products of
the tester stay below the size limit of instance synthesis. -/

instance LinPos.instFintype : Fintype (LinPos α) :=
  inferInstanceAs (Fintype (Fin 2 × α → Bool))

instance QuadPos.instFintype : Fintype (QuadPos α) :=
  inferInstanceAs (Fintype ((Fin 2 × α) × (Fin 2 × α) → Bool))

instance EqnRand.instFintype : Fintype (EqnRand α) :=
  inferInstanceAs (Fintype ((Fin 2 × α) × (Fin 2 × α) ⊕ Fin 2 → Bool))

variable (α) in
/-- The positions of the proofs read by the tester for constraints on labels in `α`: the bit
`inl (b, r)` of the table of the end `b` at `r`, the bit `inr (inl y)` of the linear table at `y`,
and the bit `inr (inr z)` of the quadratic table at `z`. -/
abbrev Pos : Type _ :=
  (Fin 2 × (α → Bool)) ⊕ (LinPos α ⊕ QuadPos α)

variable (α) in
/-- The random strings of the tester: those of its five checks. -/
abbrev Rand : Type _ :=
  (LinPos α × LinPos α) × (QuadPos α × QuadPos α) ×
    (LinPos α × LinPos α × LinPos α × LinPos α × QuadPos α) × (EqnRand α × QuadPos α) ×
    (Fin 2 × (α → Bool) × LinPos α)

/-- The random strings of the tester are finitely many. -/
instance : Fintype (Rand α) :=
  inferInstanceAs (Fintype (_ × _ × _ × _ × _))

/-- The queries of the tester: three for each linearity test, six for the tensor test, two for the
equation test and three for the input test. -/
abbrev Query : Type :=
  Fin 3 ⊕ Fin 3 ⊕ Fin 6 ⊕ Fin 2 ⊕ Fin 3

/-- The tester makes `17` queries. -/
theorem card_query : Fintype.card Query = 17 :=
  rfl

/-- The tester uses `20 k² + 15 k + 3` random bits, for `k` labels. -/
theorem card_rand :
    Fintype.card (Rand α) = 2 ^ (20 * Fintype.card α ^ 2 + 15 * Fintype.card α + 3) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  ring

/-- The table of the end `b` carried by the proof `π`. -/
def inputTable (π : Pos α → Bool) (b : Fin 2) : (α → Bool) → Bool :=
  fun r ↦ π (.inl (b, r))

/-- The linear table carried by the proof `π`. -/
private def linTable (π : Pos α → Bool) : (Fin 2 × α → Bool) → Bool :=
  fun y ↦ π (.inr (.inl y))

/-- The quadratic table carried by the proof `π`. -/
private def quadTable (π : Pos α → Bool) : ((Fin 2 × α) × (Fin 2 × α) → Bool) → Bool :=
  fun z ↦ π (.inr (.inr z))

/-- The five checks of the Hadamard assignment tester on independent random strings, parameterized
by the coefficient table of the quadratic equations so that mathematical and executable constraints
share the same definition. -/
def test (coeff : ((Fin 2 × α) × (Fin 2 × α) ⊕ Fin 2) →
    (Fin 2 × α) × (Fin 2 × α) → Bool) :
    LocalTest (Pos α) (Rand α) Query Bool :=
  ((blrTest _).map fun y ↦ .inr (.inl y)).and <|
    ((blrTest _).map fun z ↦ .inr (.inr z)).and <|
    ((tensorTest _).map (Sum.elim (fun y ↦ .inr (.inl y)) fun z ↦ .inr (.inr z))).and <|
    ((equationTest coeff equationRhs).map fun z ↦ .inr (.inr z)).and <|
    (inputTest α).map (Sum.elim .inl fun y ↦ .inr (.inl y))

end HadamardTester

open HadamardTester

variable [Fintype α] [DecidableEq α]

/-- The **Hadamard assignment tester** of the constraint `C` on labels in `α`
[Arora and Barak, Chapter 22][AroraBarak09]: on independent random strings, the linearity test on
the linear and on the quadratic table, the tensor test, the equation test for the quadratic
equations of `C`, and the input test; it accepts when all five accept. -/
noncomputable def hadamardTester (C : α → α → Prop) :
    LocalTest (Pos α) (Rand α) Query Bool :=
  HadamardTester.test (equationCoeff C)

namespace HadamardTester

variable {C : α → α → Prop}

/-- The tester accepts at most as often as each of its five checks. -/
private theorem acceptProb_le (π : Pos α → Bool) :
    (hadamardTester C).acceptProb π ≤ blrAcceptance (linTable π) ∧
      (hadamardTester C).acceptProb π ≤ blrAcceptance (quadTable π) ∧
      (hadamardTester C).acceptProb π ≤ tensorTestAcceptance (linTable π) (quadTable π) ∧
      (hadamardTester C).acceptProb π ≤
        equationTestAcceptance (quadTable π) (equationCoeff C) equationRhs ∧
      (hadamardTester C).acceptProb π ≤
        (inputTest α).acceptProb (Sum.elim (fun p ↦ inputTable π p.1 p.2) (linTable π)) := by
  open LocalTest in
  have h1 : (hadamardTester C).acceptProb π ≤ _ := acceptProb_and_le_right _ π
  have h2 : (hadamardTester C).acceptProb π ≤ _ := h1.trans (acceptProb_and_le_right _ π)
  have h3 : (hadamardTester C).acceptProb π ≤ _ := h2.trans (acceptProb_and_le_right _ π)
  refine ⟨(acceptProb_and_le_left _ π).trans_eq ?_,
    (h1.trans (acceptProb_and_le_left _ π)).trans_eq ?_,
    (h2.trans (acceptProb_and_le_left _ π)).trans_eq ?_,
    (h3.trans (acceptProb_and_le_left _ π)).trans_eq ?_,
    (h3.trans (acceptProb_and_le_right _ π)).trans_eq ?_⟩ <;>
    simp only [acceptProb_map, Sum.comp_elim, acceptProb_blrTest, acceptProb_tensorTest,
      acceptProb_equationTest] <;> rfl

/-! ### Soundness -/

/-- The **distance of the tables** of the proof `π` from the long codes of the labels `σ`: the
relative Hamming distance of the table of an end from the long code of its label, averaged over the
two ends. It is the proportion of the positions of the two tables at which `π` differs from the
long codes. -/
noncomputable def inputDist (π : Pos α → Bool) (σ : Fin 2 → α) : ℝ :=
  𝔼 b, (hammingDist (inputTable π b) (longCode (σ b)) : ℝ) / 2 ^ Fintype.card α

theorem inputDist_nonneg (π : Pos α → Bool) (σ : Fin 2 → α) : 0 ≤ inputDist π σ :=
  expect_nonneg fun _ _ ↦ by positivity

theorem inputDist_le_one (π : Pos α → Bool) (σ : Fin 2 → α) : inputDist π σ ≤ 1 :=
  expect_le univ_nonempty fun b _ ↦ (div_le_one (by positivity)).2 <| by
    simpa [Fintype.card_fun, Fintype.card_bool] using
      (Nat.cast_le (α := ℝ)).2 (hammingDist_le_card_fintype (x := inputTable π b) (y := _))

/-- The distance of each table from the long code of its label is at most twice the distance of
the tables. -/
theorem hammingDist_inputTable_div_le (π : Pos α → Bool) (σ : Fin 2 → α) (b : Fin 2) :
    (hammingDist (inputTable π b) (longCode (σ b)) : ℝ) / 2 ^ Fintype.card α ≤
      2 * inputDist π σ := by
  rw [inputDist, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Nat.cast_ofNat,
    mul_div_cancel₀ _ two_ne_zero]
  exact single_le_sum (f := fun i : Fin 2 ↦
    (hammingDist (inputTable π i) (longCode (σ i)) : ℝ) / 2 ^ Fintype.card α)
    (fun _ _ ↦ by positivity) (mem_univ b)

/-- **Soundness of the Hadamard assignment tester**: if the tester of `C` accepts the proof `π`
with probability at least `1 - ρ` for some `ρ < 1/28`, then the tables of `π` are within distance
`3ρ` of the long codes of labels satisfying `C`. The linearity tests decode the linear and the
quadratic table to `x` and `w`; the tensor test forces `w` to be the tensor square of `x`, and the
equation test makes `x` a solution of the equations of `C`, hence the one-hot encoding of
satisfying labels; the input test then compares the tables with their long codes. -/
theorem exists_inputDist_le_of_le_acceptProb {π : Pos α → Bool} {ρ : ℝ} (hρ : ρ < 1 / 28)
    (h : 1 - ρ ≤ (hadamardTester C).acceptProb π) :
    ∃ σ : Fin 2 → α, C (σ 0) (σ 1) ∧ inputDist π σ ≤ 3 * ρ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := acceptProb_le (C := C) π
  obtain ⟨x, hx, heq⟩ := exists_forall_hadamardCode_tensor_eq_of_le_blrAcceptance
    (A := equationCoeff C) (b := equationRhs)
    (h.trans h₁) (h.trans h₂) (by linarith) (by linarith)
  obtain ⟨σ, hσ, rfl⟩ := forall_hadamardCode_tensor_equationCoeff_iff.1 heq
  have hin := expect_hammingDist_div_le_one_sub_acceptProb_inputTest (T := inputTable π) hx
  simp only [hadamardCode_oneHot_endEmbed] at hin
  exact ⟨σ, hσ, hin.trans (by linarith)⟩

/-- **Soundness of the Hadamard assignment tester** [Dinur, Definition 3.1][Dinur2005]: if the
constraint `C` is satisfiable, the tester of `C` rejects every proof with probability at least
`1/28` times the distance of its tables from the long codes of some labels satisfying `C`. -/
theorem exists_inputDist_div_le_one_sub_acceptProb (hC : ∃ a b, C a b) (π : Pos α → Bool) :
    ∃ σ : Fin 2 → α, C (σ 0) (σ 1) ∧
      inputDist π σ / 28 ≤ 1 - (hadamardTester C).acceptProb π := by
  by_cases hρ : 1 - (hadamardTester C).acceptProb π < 1 / 28
  · obtain ⟨σ, hσ, hd⟩ := exists_inputDist_le_of_le_acceptProb hρ (by linarith)
    exact ⟨σ, hσ, by linarith [(hadamardTester C).acceptProb_le_one π]⟩
  · obtain ⟨a, b, hab⟩ := hC
    exact ⟨![a, b], hab, by linarith [inputDist_le_one π ![a, b]]⟩

/-- **Soundness of the Hadamard assignment tester** for an unsatisfiable constraint: the tester
rejects every proof with probability at least `1/28`. -/
theorem one_div_le_one_sub_acceptProb_of_forall_not (hC : ∀ a b, ¬ C a b)
    (π : Pos α → Bool) : 1 / 28 ≤ 1 - (hadamardTester C).acceptProb π := by
  by_contra! hρ
  obtain ⟨σ, hσ, -⟩ := exists_inputDist_le_of_le_acceptProb hρ (by linarith)
  exact hC _ _ hσ

/-! ### Completeness -/

/-- The **honest proof** for the labels `σ`: the long codes of the labels as the tables of the
ends, and the Hadamard encodings of their one-hot encoding and of its tensor square as the linear
and the quadratic table. -/
def honestProof (σ : Fin 2 → α) : Pos α → Bool :=
  Sum.elim (fun p ↦ longCode (σ p.1) p.2)
    (Sum.elim (hadamardCode (oneHot σ)) (hadamardCode (tensor (oneHot σ) (oneHot σ))))

/-- The tables of the honest proof for `σ` are the long codes of `σ`. -/
@[simp]
theorem inputDist_honestProof (σ : Fin 2 → α) : inputDist (honestProof σ) σ = 0 := by
  have h (b : Fin 2) : inputTable (honestProof σ) b = longCode (σ b) := rfl
  simp [inputDist, h]

/-- **Completeness of the Hadamard assignment tester**: the honest proof for labels satisfying the
constraint passes on every random string. -/
theorem passes_honestProof {σ : Fin 2 → α} (hσ : C (σ 0) (σ 1))
    (ω : Rand α) : (hadamardTester C).Passes (honestProof σ) ω := by
  obtain ⟨ω₁, ω₂, ω₃, ω₄, b, r, y⟩ := ω
  simp only [hadamardTester, test, honestProof, LocalTest.passes_and, LocalTest.passes_map,
    Sum.comp_elim]
  refine ⟨(hadamardCode_add ..).symm, (hadamardCode_add ..).symm, ?_,
    ((equationTest (equationCoeff C) equationRhs).acceptProb_eq_one_iff
      (π := hadamardCode (tensor (oneHot σ) (oneHot σ)))).1
      (by rw [acceptProb_equationTest, equationTestAcceptance_hadamardCode
        (forall_hadamardCode_tensor_equationCoeff_iff.2 ⟨σ, hσ, rfl⟩)]) ω₄, ?_⟩
  · change selfCorrect (hadamardCode (tensor (oneHot σ) (oneHot σ))) _ _ =
      (selfCorrect (hadamardCode (oneHot σ)) _ _ && selfCorrect (hadamardCode (oneHot σ)) _ _)
    simp only [selfCorrect_hadamardCode, hadamardCode_tensor_tensor]
  · change longCode (σ b) r = selfCorrect (hadamardCode (oneHot σ)) (endEmbed b r) y
    rw [selfCorrect_hadamardCode, hadamardCode_oneHot_endEmbed]

/-- **Completeness of the Hadamard assignment tester**: the honest proof for labels satisfying the
constraint is accepted with probability one. -/
theorem acceptProb_honestProof {σ : Fin 2 → α} (hσ : C (σ 0) (σ 1)) :
    (hadamardTester C).acceptProb (honestProof σ) = 1 :=
  ((hadamardTester C).acceptProb_eq_one_iff).2 (passes_honestProof hσ)

/-! ### The tester as a constraint graph -/

/-- **Completeness of the tester as a constraint graph** [Dinur, Definition 3.1][Dinur2005]: for
labels satisfying the constraint, the labelling of the constraint graph of the tester by the honest
proof, whose positions of the tables carry the long codes of the labels, satisfies every edge. -/
theorem satisfies_toConstraintGraph_honestProof {σ : Fin 2 → α}
    (hσ : C (σ 0) (σ 1)) (γ : Bool) (x : Rand α × Query) :
    (hadamardTester C).toConstraintGraph.Satisfies
      ((hadamardTester C).labellingOf (honestProof σ) γ) x :=
  LocalTest.satisfies_labellingOf (passes_honestProof hσ x.1)

/-- **Soundness of the tester as a constraint graph** [Dinur, Definition 3.1][Dinur2005]: if the
constraint `C` is satisfiable, every labelling of the constraint graph of the tester violates a
proportion of the edges at least `1/476` times the distance of the tables it carries from the long
codes of some labels satisfying `C`. -/
theorem exists_inputDist_div_le_unsatFrac (hC : ∃ a b, C a b)
    (A : Pos α ⊕ Rand α → Bool × (Query → Bool)) :
    ∃ σ : Fin 2 → α, C (σ 0) (σ 1) ∧
      inputDist (LocalTest.proofOf A) σ / 476 ≤
        (hadamardTester C).toConstraintGraph.unsatFrac A := by
  obtain ⟨σ, hσ, h⟩ := exists_inputDist_div_le_one_sub_acceptProb hC (LocalTest.proofOf A)
  have h' := LocalTest.one_sub_acceptProb_le_card_mul_unsatFrac (T := hadamardTester C) A
  rw [card_query, Nat.cast_ofNat] at h'
  exact ⟨σ, hσ, by linarith⟩

/-- **Soundness of the tester as a constraint graph** for an unsatisfiable constraint: every
labelling violates a proportion at least `1/476` of the edges. -/
theorem one_div_le_unsatFrac_of_forall_not (hC : ∀ a b, ¬ C a b)
    (A : Pos α ⊕ Rand α → Bool × (Query → Bool)) :
    1 / 476 ≤ (hadamardTester C).toConstraintGraph.unsatFrac A := by
  have h := one_div_le_one_sub_acceptProb_of_forall_not hC (LocalTest.proofOf A)
  have h' := LocalTest.one_sub_acceptProb_le_card_mul_unsatFrac (T := hadamardTester C) A
  rw [card_query, Nat.cast_ofNat] at h'
  linarith

end HadamardTester

end Cslib.PCP
