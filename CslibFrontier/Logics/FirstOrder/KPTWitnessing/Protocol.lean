/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Theorem
import CslibFrontier.Tactic.FirstOrder.Simp

/-!
# Interactive `k`-Round Student–Teacher Protocols and Structural Invariance

This module formalizes deterministic `k`-round Student strategies (`StudentTeacherStrategy`),
adaptive history-dependent and memoryless Teacher strategies (`TeacherStrategy`,
`SimpleTeacherStrategy`), inductive play transcripts (`PlayTranscript`, `playPrefix`,
`playTranscript`), honest-teacher equivalence, and structural properties of winning strategies
(padding monotonicity, 1-round/0-round characterizations, language homomorphisms, substructure
inheritance, isomorphism invariance, and sequential strategy concatenation).

## Main definitions

- `Cslib.Logic.FO.StudentTeacherStrategy`, `Cslib.Logic.FO.StudentTeacherStrategy.evalRound`,
  `Cslib.Logic.FO.StudentTeacherStrategy.winsIn`,
  `Cslib.Logic.FO.StudentTeacherStrategy.WinsOverTheory`: deterministic interactive Student
  strategies and winning conditions.
- `Cslib.Logic.FO.TeacherStrategy`, `Cslib.Logic.FO.SimpleTeacherStrategy`,
  `Cslib.Logic.FO.TeacherStrategy.IsHonest`, `Cslib.Logic.FO.PlayTranscript`,
  `Cslib.Logic.FO.playPrefix`, `Cslib.Logic.FO.playTranscript`: adaptive Teacher strategies and
  inductive play transcripts.
- `Cslib.Logic.FO.StudentTeacherStrategy.pad`, `Cslib.Logic.FO.StudentTeacherStrategy.ofSingleTerm`,
  `Cslib.Logic.FO.StudentTeacherStrategy.toSingleTerm`,
  `Cslib.Logic.FO.StudentTeacherStrategy.toHerbrandTerms`,
  `Cslib.Logic.FO.StudentTeacherStrategy.onLHom`,
  `Cslib.Logic.FO.StudentTeacherStrategy.append`: strategy combinators and translations.

## Main results

- `Cslib.Logic.FO.winsIn_iff_realize_kptDisjunction`,
  `Cslib.Logic.FO.winsOverTheory_iff_kptDisjunction`,
  `Cslib.Logic.FO.kpt_student_teacher_witnessing_iff`: equivalence between KPT disjunctions and
  Student–Teacher winning strategies.
- `Cslib.Logic.FO.winsIn_iff_forall_teacherStrategy`,
  `Cslib.Logic.FO.winsIn_iff_forall_simpleTeacherStrategy`,
  `Cslib.Logic.FO.winsIn_iff_forall_honest_teacherStrategy`: equivalence across static adversaries,
  adaptive Teachers, round-local Teachers, and honest Teachers.
- `Cslib.Logic.FO.StudentTeacherStrategy.winsOverTheory_onLHom`,
  `Cslib.Logic.FO.StudentTeacherStrategy.winsIn_of_embedding_isQF`,
  `Cslib.Logic.FO.StudentTeacherStrategy.winsIn_iff_of_equiv`,
  `Cslib.Logic.FO.StudentTeacherStrategy.winsIn_append_sup`: functoriality, substructure
  inheritance, isomorphism invariance, and sequential concatenation.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Logic.FO

open FirstOrder Language

/-- A `k`-round deterministic Student strategy in the KPT witnessing game: at round `i`, the
Student outputs a candidate witness term depending only on the input `x` and prior Teacher
counterexamples `z₀, …, z_{i-1}`. -/
structure StudentTeacherStrategy (L : Language.{0, 0}) (k : ℕ) where
  /-- Round-`i` term proposing candidate `y_i` from input `x` and prior counterexamples `z_{<i}`. -/
  roundTerm : ∀ i : Fin k, L.Term (Unit ⊕ Fin i.val)

/-- Evaluate the Student's round-`i` candidate witness in a structure `M`. -/
@[expose] def StudentTeacherStrategy.evalRound {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) {M : Type} [L.Structure M]
    (x : M) (zs : Fin k → M) (i : Fin k) : M :=
  (S.roundTerm i).realize
    (Sum.elim (fun _ => x) (fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩))

/-- The Student strategy `S` wins for `φ(x, y, z)` in structure `M` against every tuple of Teacher
responses `zs : Fin k → M`. -/
@[expose] def StudentTeacherStrategy.winsIn {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit))
    (M : Type) [L.Structure M] : Prop :=
  ∀ (x : M) (zs : Fin k → M),
    ∃ i : Fin k,
      φ.Realize (Sum.elim (Sum.elim (fun _ => x) (fun _ => S.evalRound x zs i)) (fun _ => zs i))

/-- The Student strategy `S` wins for `φ(x, y, z)` across every `Type 0` model of `T`. -/
@[expose] def StudentTeacherStrategy.WinsOverTheory {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (T : L.Theory)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) : Prop :=
  ∀ (M : T.ModelType.{0, 0, 0}), S.winsIn φ M

/-- Model-level equivalence: `S` wins for `φ` in `M` iff `M ⊨ kptDisjunction φ S.roundTerm`. -/
theorem winsIn_iff_realize_kptDisjunction {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit))
    (M : Type) [L.Structure M] :
    S.winsIn φ M ↔ M ⊨ kptDisjunction φ S.roundTerm :=
  (realize_kptDisjunction φ S.roundTerm).symm

/-- Theory-level equivalence: `S` wins for `φ` over every model of `T` iff
`T ⊨ᵇ kptDisjunction φ S.roundTerm`. -/
theorem winsOverTheory_iff_kptDisjunction {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (T : L.Theory)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) :
    S.WinsOverTheory T φ ↔
      Theory.ModelsBoundedFormula.{0, 0, 0} T (kptDisjunction φ S.roundTerm) := by
  rw [StudentTeacherStrategy.WinsOverTheory, Theory.models_sentence_iff]
  exact forall_congr' (fun M => winsIn_iff_realize_kptDisjunction S φ M)

/-- **KPT Student–Teacher Protocol Witnessing Theorem**: for any universal theory `T` and
quantifier-free `φ(x, y, z)`, `T ⊨ᵇ ∀ x ∃ y ∀ z, φ(x, y, z)` iff there exist `k ≥ 1` and a
deterministic `k`-round Student strategy `S` winning over `T`. -/
theorem kpt_student_teacher_witnessing_iff
    (L : Language.{0, 0}) (T : L.Theory) [T.IsUniversal]
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) (hφ : φ.IsQF) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T
        (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit φ))) ↔
      ∃ (k : ℕ) (_ : 1 ≤ k) (S : StudentTeacherStrategy L k), S.WinsOverTheory T φ := by
  rw [kpt_witnessing_iff L T φ hφ]
  exact ⟨fun ⟨k, hk, ts, hts⟩ =>
      ⟨k, hk, ⟨ts⟩, (winsOverTheory_iff_kptDisjunction ⟨ts⟩ T φ).mpr hts⟩,
    fun ⟨k, hk, S, hS⟩ =>
      ⟨k, hk, S.roundTerm, (winsOverTheory_iff_kptDisjunction S T φ).mp hS⟩⟩

/-- A full history-dependent adaptive Teacher strategy for a `k`-round game on `M`. -/
structure TeacherStrategy (M : Type*) (k : ℕ) where
  /-- Round-`i` Teacher response as a function of `x`, `y_{≤ i}`, and `z_{< i}`. -/
  respond : ∀ i : Fin k, M → (Fin (i.val + 1) → M) → (Fin i.val → M) → M

/-- A memoryless / round-local adaptive Teacher strategy depending only on `(i, x, y_i)`. -/
structure SimpleTeacherStrategy (M : Type*) (k : ℕ) where
  /-- Round-`i` response given input `x` and current Student proposal `y_i`. -/
  respond : Fin k → M → M → M

/-- View a round-local `SimpleTeacherStrategy` as a full history-dependent `TeacherStrategy`. -/
@[expose] def SimpleTeacherStrategy.toTeacherStrategy {M : Type*} {k : ℕ}
    (τ : SimpleTeacherStrategy M k) : TeacherStrategy M k where
  respond i x ys _ := τ.respond i x (ys (Fin.last i.val))

/-- View a static counterexample tuple `zs : Fin k → M` as a `SimpleTeacherStrategy`. -/
@[expose] def SimpleTeacherStrategy.ofStatic {M : Type*} {k : ℕ} (zs : Fin k → M) :
    SimpleTeacherStrategy M k where
  respond i _ _ := zs i

/-- View a static counterexample tuple `zs : Fin k → M` as a `TeacherStrategy`. -/
@[expose] def TeacherStrategy.ofStatic {M : Type*} {k : ℕ} (zs : Fin k → M) :
    TeacherStrategy M k :=
  (SimpleTeacherStrategy.ofStatic zs).toTeacherStrategy

/-- Transcript of the first `m` rounds of an interactive Student–Teacher play. -/
structure PlayTranscript (M : Type*) (m : ℕ) where
  /-- Student's proposals `y₀, …, y_{m-1}`. -/
  student : Fin m → M
  /-- Teacher's responses `z₀, …, z_{m-1}`. -/
  teacher : Fin m → M

/-- Inductive prefix of the interactive play between Student `S` and Teacher `τ` on input `x`. -/
@[expose] def playPrefix {L : Language.{0, 0}} {M : Type*} [L.Structure M] {k : ℕ}
    (S : StudentTeacherStrategy L k) (τ : TeacherStrategy M k) (x : M) :
    (m : ℕ) → m ≤ k → PlayTranscript M m
  | 0, _ => ⟨Fin.elim0, Fin.elim0⟩
  | m + 1, hm =>
      let prev := playPrefix S τ x m (Nat.le_of_succ_le hm)
      let i : Fin k := ⟨m, hm⟩
      let yi : M := (S.roundTerm i).realize (Sum.elim (fun _ => x) prev.teacher)
      let ys' : Fin (m + 1) → M := Fin.snoc prev.student yi
      let zi : M := τ.respond i x ys' prev.teacher
      let zs' : Fin (m + 1) → M := Fin.snoc prev.teacher zi
      ⟨ys', zs'⟩

/-- Full `k`-round interactive play transcript of Student `S` against Teacher `τ` on input `x`. -/
@[expose] def playTranscript {L : Language.{0, 0}} {M : Type*} [L.Structure M] {k : ℕ}
    (S : StudentTeacherStrategy L k) (τ : TeacherStrategy M k) (x : M) :
    PlayTranscript M k :=
  playPrefix S τ x k (le_refl k)

private theorem playPrefix_eq {L : Language.{0, 0}} {M : Type*} [L.Structure M] {k : ℕ}
    (S : StudentTeacherStrategy L k) (τ : TeacherStrategy M k) (x : M) :
    ∀ {m n : ℕ} (hm : m ≤ n) (hn : n ≤ k) (j : Fin m),
      (playPrefix S τ x n hn).student ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ =
        (playPrefix S τ x m (le_trans hm hn)).student j ∧
      (playPrefix S τ x n hn).teacher ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ =
        (playPrefix S τ x m (le_trans hm hn)).teacher j := by
  intro m n hm
  induction n with
  | zero =>
    intro hn j
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    exact Fin.elim0 j
  | succ n ih =>
    intro hn j
    by_cases hmn : m ≤ n
    · have hcast : (⟨j.val, lt_of_lt_of_le j.isLt hm⟩ : Fin (n + 1)) =
          Fin.castSucc (⟨j.val, lt_of_lt_of_le j.isLt hmn⟩ : Fin n) := rfl
      rw [hcast]
      dsimp only [playPrefix]
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact ih hmn (Nat.le_of_succ_le hn) j
    · obtain rfl : m = n + 1 := by omega
      exact ⟨rfl, rfl⟩

private theorem playTranscript_eq_last {L : Language.{0, 0}} {M : Type*} [L.Structure M] {k : ℕ}
    (S : StudentTeacherStrategy L k) (τ : TeacherStrategy M k) (x : M) (i : Fin k) :
    (playTranscript S τ x).student i =
        (playPrefix S τ x (i.val + 1) i.isLt).student (Fin.last i.val) ∧
      (playTranscript S τ x).teacher i =
        (playPrefix S τ x (i.val + 1) i.isLt).teacher (Fin.last i.val) :=
  playPrefix_eq S τ x i.isLt (le_refl k) (Fin.last i.val)

/-- At every round `i`, the Student's interactive move equals `S.evalRound` on Teacher's play. -/
theorem playTranscript_student_eq_evalRound {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {k : ℕ} (S : StudentTeacherStrategy L k) (τ : TeacherStrategy M k) (x : M) (i : Fin k) :
    (playTranscript S τ x).student i =
      S.evalRound x (playTranscript S τ x).teacher i := by
  rw [(playTranscript_eq_last S τ x i).1]
  dsimp only [playPrefix]
  rw [Fin.snoc_last]
  unfold StudentTeacherStrategy.evalRound
  congr 1
  funext u
  cases u with
  | inl _ => rfl
  | inr j => exact (playPrefix_eq S τ x (Nat.le_of_lt i.isLt) (le_refl k) j).2.symm

/-- At every round `i`, the Teacher's interactive response equals `τ.respond` on the transcript
prefix up to round `i`. -/
theorem playTranscript_teacher_eq_respond {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    {k : ℕ} (S : StudentTeacherStrategy L k) (τ : TeacherStrategy M k) (x : M) (i : Fin k) :
    (playTranscript S τ x).teacher i =
      τ.respond i x
        (fun j : Fin (i.val + 1) => (playTranscript S τ x).student ⟨j.val, by omega⟩)
        (fun j : Fin i.val => (playTranscript S τ x).teacher ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
  rw [(playTranscript_eq_last S τ x i).2]
  dsimp only [playPrefix]
  rw [Fin.snoc_last]
  have hys : Fin.snoc (playPrefix S τ x i.val (Nat.le_of_lt i.isLt)).student
        ((S.roundTerm i).realize
          (Sum.elim (fun _ => x) (playPrefix S τ x i.val (Nat.le_of_lt i.isLt)).teacher)) =
      fun j : Fin (i.val + 1) =>
        (playPrefix S τ x k (le_refl k)).student ⟨j.val, by omega⟩ :=
    funext fun j => (playPrefix_eq S τ x i.isLt (le_refl k) j).1.symm
  have hzs : (playPrefix S τ x i.val (Nat.le_of_lt i.isLt)).teacher =
      fun j : Fin i.val =>
        (playPrefix S τ x k (le_refl k)).teacher ⟨j.val, lt_trans j.isLt i.isLt⟩ :=
    funext fun j => (playPrefix_eq S τ x (Nat.le_of_lt i.isLt) (le_refl k) j).2.symm
  rw [hys, hzs]
  rfl

/-- Against a static Teacher `TeacherStrategy.ofStatic zs`, the Teacher transcript is `zs`. -/
theorem playTranscript_ofStatic_teacher {L : Language.{0, 0}} {M : Type*} [L.Structure M]
    {k : ℕ} (S : StudentTeacherStrategy L k) (zs : Fin k → M) (x : M) :
    (playTranscript S (TeacherStrategy.ofStatic zs) x).teacher = zs := by
  funext i
  rw [playTranscript_teacher_eq_respond]
  rfl

/-- Exact game-theoretic equivalence: winning against static tuples `zs : Fin k → M` is equivalent
to winning against every adaptive history-dependent Teacher `τ : TeacherStrategy M k`. -/
theorem winsIn_iff_forall_teacherStrategy {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit))
    (M : Type) [L.Structure M] :
    S.winsIn φ M ↔
      ∀ (x : M) (τ : TeacherStrategy M k), ∃ i : Fin k,
        φ.Realize (Sum.elim
          (Sum.elim (fun _ => x) (fun _ => (playTranscript S τ x).student i))
          (fun _ => (playTranscript S τ x).teacher i)) := by
  constructor
  · intro hwin x τ
    rcases hwin x (playTranscript S τ x).teacher with ⟨i, hi⟩
    exact ⟨i, by rwa [playTranscript_student_eq_evalRound]⟩
  · intro hgame x zs
    rcases hgame x (TeacherStrategy.ofStatic zs) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    simpa only [playTranscript_student_eq_evalRound, playTranscript_ofStatic_teacher] using hi

/-- Exact equivalence with round-local adaptive Teachers `SimpleTeacherStrategy M k`. -/
theorem winsIn_iff_forall_simpleTeacherStrategy {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit))
    (M : Type) [L.Structure M] :
    S.winsIn φ M ↔
      ∀ (x : M) (τ : SimpleTeacherStrategy M k), ∃ i : Fin k,
        φ.Realize (Sum.elim
          (Sum.elim (fun _ => x) (fun _ => (playTranscript S τ.toTeacherStrategy x).student i))
          (fun _ => (playTranscript S τ.toTeacherStrategy x).teacher i)) := by
  constructor
  · intro hwin x τ
    exact (winsIn_iff_forall_teacherStrategy S φ M).mp hwin x τ.toTeacherStrategy
  · intro hsimple x zs
    rcases hsimple x (SimpleTeacherStrategy.ofStatic zs) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [← TeacherStrategy.ofStatic] at hi
    simpa only [playTranscript_student_eq_evalRound, playTranscript_ofStatic_teacher] using hi

/-- Theory-level interactive Teacher-strategy equivalence. -/
theorem winsOverTheory_iff_forall_teacherStrategy {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (T : L.Theory)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) :
    S.WinsOverTheory T φ ↔
      ∀ (M : T.ModelType.{0, 0, 0}) (x : M) (τ : TeacherStrategy M k), ∃ i : Fin k,
        φ.Realize (Sum.elim
          (Sum.elim (fun _ => x) (fun _ => (playTranscript S τ x).student i))
          (fun _ => (playTranscript S τ x).teacher i)) :=
  forall_congr' fun M => winsIn_iff_forall_teacherStrategy S φ M

/-- A Teacher strategy is honest for `φ` if whenever the Student's round-`i` proposal `y_i` has a
counterexample in `M`, the Teacher returns a genuine counterexample falsifying `φ(x, y_i, z_i)`. -/
@[expose] def TeacherStrategy.IsHonest {L : Language.{0, 0}} {M : Type*} [L.Structure M] {k : ℕ}
    (τ : TeacherStrategy M k) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) : Prop :=
  ∀ (i : Fin k) (x : M) (ys : Fin (i.val + 1) → M) (zs : Fin i.val → M),
    (∃ z : M, ¬ φ.Realize (Sum.elim (Sum.elim (fun _ => x) (fun _ => ys (Fin.last i.val)))
      (fun _ => z))) →
    ¬ φ.Realize (Sum.elim (Sum.elim (fun _ => x) (fun _ => ys (Fin.last i.val)))
      (fun _ => τ.respond i x ys zs))

/-- Restricting the adversary to honest counterexample-producing Teachers preserves exact winning
equivalence (`winsIn`). -/
theorem winsIn_iff_forall_honest_teacherStrategy {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit))
    (M : Type) [L.Structure M] :
    S.winsIn φ M ↔
      ∀ (x : M) (τ : TeacherStrategy M k), τ.IsHonest φ → ∃ i : Fin k,
        φ.Realize (Sum.elim
          (Sum.elim (fun _ => x) (fun _ => (playTranscript S τ x).student i))
          (fun _ => (playTranscript S τ x).teacher i)) := by
  classical
  refine ⟨fun hwin x τ _ => (winsIn_iff_forall_teacherStrategy S φ M).mp hwin x τ,
    fun hhonest => ?_⟩
  by_contra hnot
  unfold StudentTeacherStrategy.winsIn at hnot
  push Not at hnot
  rcases hnot with ⟨x, zs, hfail⟩
  let τ : TeacherStrategy M k :=
    { respond := fun i x' ys _ =>
        if ¬ φ.Realize (Sum.elim (Sum.elim (fun _ => x') (fun _ => ys (Fin.last i.val)))
            (fun _ => zs i)) then zs i
        else if h : ∃ z : M, ¬ φ.Realize
            (Sum.elim (Sum.elim (fun _ => x') (fun _ => ys (Fin.last i.val))) (fun _ => z)) then
          Classical.choose h
        else x' }
  have hτHonest : τ.IsHonest φ := by
    intro i x' ys _ hex
    dsimp only [τ]
    split_ifs with h1
    · exact Classical.choose_spec hex
    · exact h1
  have hagree : ∀ (m : ℕ) (hm : m ≤ k) (j : Fin m),
      (playPrefix S τ x m hm).teacher j = zs ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ := by
    intro m
    induction m with
    | zero => exact fun _ j => Fin.elim0 j
    | succ m ih =>
      intro hm j
      refine Fin.lastCases ?_ (fun j₀ => ?_) j
      · dsimp only [playPrefix]
        rw [Fin.snoc_last]
        have hprev : (playPrefix S τ x m (Nat.le_of_succ_le hm)).teacher =
            fun r : Fin m => zs ⟨r.val, lt_trans r.isLt hm⟩ :=
          funext fun r => ih (Nat.le_of_succ_le hm) r
        have hy : (S.roundTerm ⟨m, hm⟩).realize
            (Sum.elim (fun _ => x) (playPrefix S τ x m (Nat.le_of_succ_le hm)).teacher) =
            S.evalRound x zs ⟨m, hm⟩ := by
          rw [hprev]
          rfl
        dsimp only [τ]
        rw [Fin.snoc_last, hy]
        simp only [hfail ⟨m, hm⟩]
        rfl
      · dsimp only [playPrefix]
        rw [Fin.snoc_castSucc]
        exact ih (Nat.le_of_succ_le hm) j₀
  have hteacher : (playTranscript S τ x).teacher = zs := funext fun i => hagree k (le_refl k) i
  rcases hhonest x τ hτHonest with ⟨i, hi⟩
  rw [playTranscript_student_eq_evalRound, hteacher] at hi
  exact hfail i hi

/-- Lift a `k₁`-round Student strategy to a `k₂`-round strategy by preserving the first `min k₁ k₂`
rounds and padding any extra rounds with the input variable `x`. -/
@[expose] def StudentTeacherStrategy.pad {L : Language.{0, 0}} {k₁ : ℕ}
    (S : StudentTeacherStrategy L k₁) (k₂ : ℕ) : StudentTeacherStrategy L k₂ where
  roundTerm i :=
    if hi : i.val < k₁ then S.roundTerm ⟨i.val, hi⟩
    else Term.var (Sum.inl ())

/-- Padding a winning strategy preserves winning in every structure `M`. -/
theorem StudentTeacherStrategy.winsIn_pad {L : Language.{0, 0}} {k₁ k₂ : ℕ}
    (S : StudentTeacherStrategy L k₁) (h : k₁ ≤ k₂)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) (M : Type) [L.Structure M]
    (hwin : S.winsIn φ M) : (S.pad k₂).winsIn φ M := by
  intro x zs
  let zs₁ : Fin k₁ → M := fun j => zs ⟨j.val, lt_of_lt_of_le j.isLt h⟩
  rcases hwin x zs₁ with ⟨i, hi⟩
  refine ⟨⟨i.val, lt_of_lt_of_le i.isLt h⟩, ?_⟩
  have heval : (S.pad k₂).evalRound x zs ⟨i.val, lt_of_lt_of_le i.isLt h⟩ =
      S.evalRound x zs₁ i := by
    simp only [StudentTeacherStrategy.evalRound, StudentTeacherStrategy.pad, i.isLt, ↓reduceDIte]
    rfl
  rwa [heval]

/-- Padding a winning strategy preserves winning over any theory `T`. -/
theorem StudentTeacherStrategy.winsOverTheory_pad {L : Language.{0, 0}} {k₁ k₂ : ℕ}
    (S : StudentTeacherStrategy L k₁) (h : k₁ ≤ k₂)
    (T : L.Theory) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit))
    (hwin : S.WinsOverTheory T φ) : (S.pad k₂).WinsOverTheory T φ :=
  fun M => S.winsIn_pad h φ M (hwin M)

/-- Existence of a winning Student strategy is monotone in the round count `k`. -/
theorem exists_winsOverTheory_mono {L : Language.{0, 0}} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    (T : L.Theory) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) :
    (∃ S : StudentTeacherStrategy L k₁, S.WinsOverTheory T φ) →
      ∃ S : StudentTeacherStrategy L k₂, S.WinsOverTheory T φ :=
  fun ⟨S, hS⟩ => ⟨S.pad k₂, S.winsOverTheory_pad h T φ hS⟩

/-- Build a 1-round Student strategy from a single witness term `t : L.Term Unit`. -/
@[expose] def StudentTeacherStrategy.ofSingleTerm {L : Language.{0, 0}} (t : L.Term Unit) :
    StudentTeacherStrategy L 1 where
  roundTerm _ := t.relabel Sum.inl

/-- Extract the single term `L.Term Unit` underlying a 1-round Student strategy. -/
@[expose] def StudentTeacherStrategy.toSingleTerm {L : Language.{0, 0}}
    (S : StudentTeacherStrategy L 1) : L.Term Unit :=
  (S.roundTerm 0).relabel (Sum.elim id Fin.elim0)

private theorem realize_toSingleTerm {L : Language.{0, 0}} {M : Type} [L.Structure M]
    (S : StudentTeacherStrategy L 1) (x : M) (zs : Fin 1 → M) :
    S.evalRound x zs 0 = S.toSingleTerm.realize (fun _ => x) := by
  unfold StudentTeacherStrategy.evalRound StudentTeacherStrategy.toSingleTerm
  rw [Term.realize_relabel]
  congr 1
  funext u
  cases u with
  | inl _ => rfl
  | inr j => exact Fin.elim0 j

/-- 1-round Student winning in `M` is equivalent to universal single-term witnessing
`∀ x z : M, φ(x, t(x), z)`. -/
theorem winsIn_one_iff {L : Language.{0, 0}} (S : StudentTeacherStrategy L 1)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) (M : Type) [L.Structure M] :
    S.winsIn φ M ↔
      ∀ x z : M, φ.Realize (Sum.elim
        (Sum.elim (fun _ => x) (fun _ => S.toSingleTerm.realize (fun _ => x)))
        (fun _ => z)) := by
  constructor
  · intro hwin x z
    rcases hwin x (fun _ => z) with ⟨i, hi⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    rwa [realize_toSingleTerm] at hi
  · intro h x zs
    exact ⟨0, by rw [realize_toSingleTerm]; exact h x (zs 0)⟩

/-- Existence of a winning 1-round Student strategy over `T` is equivalent to single-term
witnessing `∃ t : L.Term Unit, ∀ M ⊨ T, ∀ x z, φ(x, t(x), z)`. -/
theorem exists_winsOverTheory_one_iff {L : Language.{0, 0}} (T : L.Theory)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) :
    (∃ S : StudentTeacherStrategy L 1, S.WinsOverTheory T φ) ↔
      ∃ t : L.Term Unit, ∀ (M : T.ModelType.{0, 0, 0}) (x z : M),
        φ.Realize (Sum.elim (Sum.elim (fun _ => x) (fun _ => t.realize (fun _ => x)))
          (fun _ => z)) := by
  constructor
  · rintro ⟨S, hS⟩
    exact ⟨S.toSingleTerm, fun M => (winsIn_one_iff S φ M).mp (hS M)⟩
  · rintro ⟨t, ht⟩
    refine ⟨StudentTeacherStrategy.ofSingleTerm t,
      fun M => (winsIn_one_iff _ φ M).mpr fun x z => ?_⟩
    have hrel : (StudentTeacherStrategy.ofSingleTerm t).toSingleTerm.realize (fun _ => x) =
        t.realize (fun _ => x) := by
      simp only [StudentTeacherStrategy.toSingleTerm, StudentTeacherStrategy.ofSingleTerm,
        Term.realize_relabel]
      rfl
    rw [hrel]
    exact ht M x z

/-- Collapse a `k`-round Student strategy to `k` unary Herbrand terms by substituting `x` for all
Teacher counterexample variables `z_j`. -/
@[expose] def StudentTeacherStrategy.toHerbrandTerms {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) : Fin k → L.Term Unit :=
  fun i => (S.roundTerm i).relabel (fun _ => ())

/-- For a `z`-independent formula `ψ.relabel Sum.inl`, any winning `k`-round Student strategy
directly yields a valid `k`-term Herbrand disjunction `T ⊨ᵇ herbrandDisjunction ψ ts`. -/
theorem herbrandDisjunction_of_winsOverTheory_relabel {L : Language.{0, 0}} {k : ℕ}
    (T : L.Theory) (ψ : L.Formula (Unit ⊕ Unit)) (S : StudentTeacherStrategy L k)
    (hwin : S.WinsOverTheory T (Formula.relabel Sum.inl ψ)) :
    Theory.ModelsBoundedFormula.{0, 0, 0} T (herbrandDisjunction ψ S.toHerbrandTerms) := by
  rw [Theory.models_sentence_iff]
  intro M
  fo_simp
  intro x
  rcases hwin M x (fun _ => x) with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  fo_simp at hi
  convert hi using 1
  funext a
  rcases a with ⟨⟩ | ⟨⟩
  · rfl
  · simp only [StudentTeacherStrategy.toHerbrandTerms, StudentTeacherStrategy.evalRound,
      Term.realize_relabel, Sum.elim_inr]
    congr 1
    funext w
    cases w <;> rfl

/-- No `0`-round Student strategy can win in a nonempty structure `M`. -/
theorem not_winsIn_zero {L : Language.{0, 0}} (S : StudentTeacherStrategy L 0)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) (M : Type) [L.Structure M] [Nonempty M] :
    ¬ S.winsIn φ M := by
  intro hwin
  obtain ⟨x⟩ := ‹Nonempty M›
  rcases hwin x Fin.elim0 with ⟨i, _⟩
  exact Fin.elim0 i

/-- No `0`-round Student strategy can win over a satisfiable theory `T`. -/
theorem not_winsOverTheory_zero {L : Language.{0, 0}} (S : StudentTeacherStrategy L 0)
    (T : L.Theory) (hT : T.IsSatisfiable) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) :
    ¬ S.WinsOverTheory T φ :=
  fun hwin => let ⟨M⟩ := hT; not_winsIn_zero S φ M (hwin M)

/-- Winning over `T₁` implies winning over any stronger theory `T₂ ⊇ T₁`. -/
theorem winsOverTheory_mono_theory {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) {T₁ T₂ : L.Theory} (hsub : T₁ ⊆ T₂)
    (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) (hwin : S.WinsOverTheory T₁ φ) :
    S.WinsOverTheory T₂ φ :=
  fun M =>
    hwin (@Theory.ModelType.of L T₁ M M.struc (Theory.Model.mono M.is_model hsub) M.nonempty')

/-- Translate a `k`-round Student strategy along a language homomorphism `f : L₁ →ᴸ L₂`. -/
@[expose] def StudentTeacherStrategy.onLHom {L₁ L₂ : Language.{0, 0}} {k : ℕ}
    (f : L₁ →ᴸ L₂) (S : StudentTeacherStrategy L₁ k) : StudentTeacherStrategy L₂ k where
  roundTerm i := f.onTerm (S.roundTerm i)

/-- Under an expansion `f : L₁ →ᴸ L₂` on `M`, `onLHom` preserves round evaluation. -/
theorem StudentTeacherStrategy.evalRound_onLHom {L₁ L₂ : Language.{0, 0}} {k : ℕ}
    (f : L₁ →ᴸ L₂) (S : StudentTeacherStrategy L₁ k) {M : Type}
    [L₁.Structure M] [L₂.Structure M] [f.IsExpansionOn M]
    (x : M) (zs : Fin k → M) (i : Fin k) :
    (S.onLHom f).evalRound x zs i = S.evalRound x zs i :=
  f.realize_onTerm (S.roundTerm i) _

/-- Under an expansion `f : L₁ →ᴸ L₂` on `M`, `S.onLHom f` wins for `f.onFormula φ` iff
`S` wins for `φ`. -/
theorem StudentTeacherStrategy.winsIn_onLHom {L₁ L₂ : Language.{0, 0}} {k : ℕ}
    (f : L₁ →ᴸ L₂) (S : StudentTeacherStrategy L₁ k)
    (φ : L₁.Formula ((Unit ⊕ Unit) ⊕ Unit)) (M : Type)
    [L₁.Structure M] [L₂.Structure M] [f.IsExpansionOn M] :
    (S.onLHom f).winsIn (f.onFormula φ) M ↔ S.winsIn φ M := by
  fo_simp [StudentTeacherStrategy.winsIn, StudentTeacherStrategy.evalRound_onLHom]

/-- Lifting a winning strategy along a theory interpretation `f.onTheory T₁ ⊆ T₂`. -/
theorem StudentTeacherStrategy.winsOverTheory_onLHom {L₁ L₂ : Language.{0, 0}} {k : ℕ}
    (f : L₁ →ᴸ L₂) (S : StudentTeacherStrategy L₁ k)
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} (hsub : f.onTheory T₁ ⊆ T₂)
    (φ : L₁.Formula ((Unit ⊕ Unit) ⊕ Unit)) (hwin : S.WinsOverTheory T₁ φ) :
    (S.onLHom f).WinsOverTheory T₂ (f.onFormula φ) := by
  intro M₂
  let _ : L₁.Structure M₂ := f.reduct M₂
  have _ : f.IsExpansionOn M₂ := f.isExpansionOn_reduct M₂
  have hM1 : M₂ ⊨ T₁ := (f.onTheory_model T₁).mp (Theory.Model.mono M₂.is_model hsub)
  exact (S.winsIn_onLHom f φ M₂).mpr
    (hwin (@Theory.ModelType.of L₁ T₁ M₂ (f.reduct M₂) hM1 M₂.nonempty'))

/-- Any `L`-homomorphism commutes with `StudentTeacherStrategy.evalRound`. -/
theorem StudentTeacherStrategy.evalRound_homClass {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) {M N : Type} [L.Structure M] [L.Structure N]
    {F : Type*} [FunLike F M N] [L.HomClass F M N] (g : F)
    (x : M) (zs : Fin k → M) (i : Fin k) :
    S.evalRound (g x) (g ∘ zs) i = g (S.evalRound x zs i) := by
  unfold StudentTeacherStrategy.evalRound
  have hcomp :
      Sum.elim (fun _ : Unit => g x)
        (fun j : Fin i.val => (g ∘ zs) ⟨j.val, lt_trans j.isLt i.isLt⟩) =
      g ∘ Sum.elim (fun _ : Unit => x)
        (fun j : Fin i.val => zs ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
    funext u
    cases u <;> rfl
  rw [hcomp]
  exact HomClass.realize_term g

private lemma sumElim_triple_comp {M N : Type} (g : M → N) (x y z : M) :
    Sum.elim (Sum.elim (fun _ : Unit => g x) (fun _ : Unit => g y)) (fun _ : Unit => g z) =
      g ∘ Sum.elim (Sum.elim (fun _ : Unit => x) (fun _ : Unit => y)) (fun _ : Unit => z) := by
  funext u
  rcases u with (_ | _) | _ <;> rfl

/-- Winning strategies for quantifier-free formulas inherit downward along any `L`-embedding
(in particular, to every substructure). -/
theorem StudentTeacherStrategy.winsIn_of_embedding_isQF {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) {φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)} (hφ : φ.IsQF)
    {M N : Type} [L.Structure M] [L.Structure N]
    {F : Type*} [FunLike F M N] [EmbeddingLike F M N] [L.StrongHomClass F M N] (g : F)
    (hwin : S.winsIn φ N) : S.winsIn φ M := by
  intro x zs
  rcases hwin (g x) (g ∘ zs) with ⟨i, hi⟩
  refine ⟨i, ?_⟩
  rw [S.evalRound_homClass g x zs i] at hi
  dsimp only [Function.comp_apply] at hi
  rw [sumElim_triple_comp g] at hi
  have h0 : (⇑g ∘ (Fin.elim0 : Fin 0 → M)) = Fin.elim0 := funext fun j => Fin.elim0 j
  have hrew := hφ.realize_embedding g (v := Sum.elim (Sum.elim (fun _ => x)
    (fun _ => S.evalRound x zs i)) (fun _ => zs i)) (xs := Fin.elim0)
  rw [h0] at hrew
  exact hrew.mp hi

/-- Winning a `k`-round KPT game is invariant under `L`-isomorphisms `M ≃[L] N` for arbitrary
formulas `φ`. -/
theorem StudentTeacherStrategy.winsIn_iff_of_equiv {L : Language.{0, 0}} {k : ℕ}
    (S : StudentTeacherStrategy L k) (φ : L.Formula ((Unit ⊕ Unit) ⊕ Unit))
    {M N : Type} [L.Structure M] [L.Structure N] (g : M ≃[L] N) :
    S.winsIn φ M ↔ S.winsIn φ N := by
  have hdir : ∀ {A B : Type} [L.Structure A] [L.Structure B] (e : A ≃[L] B),
      S.winsIn φ B → S.winsIn φ A := by
    intro A B _ _ e hwin x zs
    rcases hwin (e x) (e ∘ zs) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [S.evalRound_homClass e x zs i] at hi
    dsimp only [Function.comp_apply] at hi
    rw [sumElim_triple_comp e] at hi
    exact (StrongHomClass.realize_formula e φ).mp hi
  exact ⟨hdir g.symm, hdir g⟩

/-- Sequential concatenation `S₁.append S₂` of a `k₁`-round strategy and a `k₂`-round strategy:
executes `S₁` on rounds `0 .. k₁ - 1` and `S₂` on rounds `k₁ .. k₁ + k₂ - 1`. -/
@[expose] def StudentTeacherStrategy.append {L : Language.{0, 0}} {k₁ k₂ : ℕ}
    (S₁ : StudentTeacherStrategy L k₁) (S₂ : StudentTeacherStrategy L k₂) :
    StudentTeacherStrategy L (k₁ + k₂) where
  roundTerm i :=
    if hi : i.val < k₁ then
      S₁.roundTerm ⟨i.val, hi⟩
    else
      (S₂.roundTerm ⟨i.val - k₁, by omega⟩).relabel
        (Sum.map id (fun j : Fin (i.val - k₁) => (⟨k₁ + j.val, by omega⟩ : Fin i.val)))

/-- On the first `k₁` rounds, `(S₁.append S₂).evalRound` agrees with `S₁.evalRound`. -/
theorem StudentTeacherStrategy.evalRound_append_left {L : Language.{0, 0}} {k₁ k₂ : ℕ}
    (S₁ : StudentTeacherStrategy L k₁) (S₂ : StudentTeacherStrategy L k₂)
    {M : Type} [L.Structure M] (x : M) (zs : Fin (k₁ + k₂) → M) (i : Fin k₁) :
    (S₁.append S₂).evalRound x zs ⟨i.val, by omega⟩ =
      S₁.evalRound x (fun j : Fin k₁ => zs ⟨j.val, by omega⟩) i := by
  simp only [StudentTeacherStrategy.evalRound, StudentTeacherStrategy.append, i.isLt, ↓reduceDIte]

/-- On the remaining `k₂` rounds, `(S₁.append S₂).evalRound` agrees with `S₂.evalRound` evaluated
on the suffix counterexample stream `j ↦ zs (k₁ + j)`. -/
theorem StudentTeacherStrategy.evalRound_append_right {L : Language.{0, 0}} {k₁ k₂ : ℕ}
    (S₁ : StudentTeacherStrategy L k₁) (S₂ : StudentTeacherStrategy L k₂)
    {M : Type} [L.Structure M] (x : M) (zs : Fin (k₁ + k₂) → M) (j : Fin k₂) :
    (S₁.append S₂).evalRound x zs ⟨k₁ + j.val, by omega⟩ =
      S₂.evalRound x (fun r : Fin k₂ => zs ⟨k₁ + r.val, by omega⟩) j := by
  unfold StudentTeacherStrategy.evalRound StudentTeacherStrategy.append
  have hnot : ¬ (k₁ + j.val < k₁) := by omega
  simp only [hnot, ↓reduceDIte, Term.realize_relabel]
  have hgen : ∀ (m : ℕ) (hm : m < k₂) (heq : m = j.val),
      (S₂.roundTerm ⟨m, hm⟩).realize
        (Sum.elim (fun _ => x)
          (fun r : Fin (k₁ + j.val) => zs ⟨r.val, lt_trans r.isLt (by omega)⟩) ∘
          Sum.map id (fun r : Fin m => (⟨k₁ + r.val, by omega⟩ : Fin (k₁ + j.val)))) =
      (S₂.roundTerm j).realize
        (Sum.elim (fun _ => x) (fun r : Fin j.val => zs ⟨k₁ + r.val, by omega⟩)) := by
    rintro _ hm rfl
    congr 1
    funext u
    cases u <;> rfl
  exact hgen (k₁ + j.val - k₁) (by omega) (Nat.add_sub_cancel_left k₁ j.val)

/-- Pointwise disjunctive case-splitting without conditional symbols: if for every `x : M`, either
`S₁` wins for `φ₁` at `x` or `S₂` wins for `φ₂` at `x`, then `S₁.append S₂` wins for `φ₁ ⊔ φ₂` in
`k₁ + k₂` rounds. -/
theorem StudentTeacherStrategy.winsIn_append_sup {L : Language.{0, 0}} {k₁ k₂ : ℕ}
    (S₁ : StudentTeacherStrategy L k₁) (S₂ : StudentTeacherStrategy L k₂)
    (φ₁ φ₂ : L.Formula ((Unit ⊕ Unit) ⊕ Unit)) (M : Type) [L.Structure M]
    (hsplit : ∀ x : M,
      (∀ zs₁ : Fin k₁ → M, ∃ i : Fin k₁,
        φ₁.Realize (Sum.elim (Sum.elim (fun _ => x) (fun _ => S₁.evalRound x zs₁ i))
          (fun _ => zs₁ i))) ∨
      (∀ zs₂ : Fin k₂ → M, ∃ j : Fin k₂,
        φ₂.Realize (Sum.elim (Sum.elim (fun _ => x) (fun _ => S₂.evalRound x zs₂ j))
          (fun _ => zs₂ j)))) :
    (S₁.append S₂).winsIn (φ₁ ⊔ φ₂) M := by
  intro x zs
  rcases hsplit x with h1 | h2
  · rcases h1 (fun r : Fin k₁ => zs ⟨r.val, by omega⟩) with ⟨i, hi⟩
    refine ⟨⟨i.val, by omega⟩, ?_⟩
    fo_simp [S₁.evalRound_append_left]
    exact Or.inl hi
  · rcases h2 (fun r : Fin k₂ => zs ⟨k₁ + r.val, by omega⟩) with ⟨j, hj⟩
    refine ⟨⟨k₁ + j.val, by omega⟩, ?_⟩
    fo_simp [S₁.evalRound_append_right]
    exact Or.inr hj

end Cslib.Logic.FO
