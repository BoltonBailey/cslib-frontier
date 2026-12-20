/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Automata.NA.OmegaHierarchy
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Logics.SecondOrder.WordMSO.OfRegular
import Cslib.Computability.Languages.Congruences.BuchiCongruence
import CslibFrontier.Computability.Automata.Omega.KupfermanVardiAndMichel
import CslibFrontier.Foundations.Data.Nat.LeastGreatest

/-!
# Büchi's theorem for ω-words (`S1S = ω-regular`) and computable `S1S` decidability

This module formalizes Büchi's theorem [Buchi1962] (see also [Thomas1990], [Thomas1997]) on
infinite words (`Cslib.ωSequence α`), reusing CSLib's canonical nondeterministic Büchi automata
(`Cslib.Automata.NA.Buchi`), ω-languages (`Cslib.ωLanguage`), ω-regular languages
(`Cslib.ωLanguage.IsRegular`), projection (`NA.Buchi.map`, `ωLanguage.IsRegular.map`) and
bounded-lasso nonemptiness (`NA.Buchi.decideNonempty`) from `NA.Map` / `NA.OmegaHierarchy`,
universe-polymorphic complementation (`ωLanguage.IsRegular.compl_kv`) from
`Omega.KupfermanVardiAndMichel`, and `Cslib.Logic.WordMSO`'s monadic second-order syntax
(`Formula`, `Sentence`, `ExtLetter`, `Formula.exSets`).

## Main definitions

* `Cslib.Logic.WordMSO.Formula.OmegaRealize`, `Cslib.Logic.WordMSO.Sentence.omegaLanguage`,
  `Cslib.Logic.WordMSO.OmegaDefinable`: monadic second-order semantics over `(ℕ, <)` (`S1S`) for
  infinite words `ωSequence α`.
* `Cslib.Logic.WordMSO.Formula.omegaExtLanguage`: the ω-language of an MSO formula with free
  variables over the extended alphabet `ExtLetter α m n`.
* `Cslib.Logic.WordMSO.buchiSentence`: the `S1S` sentence describing accepting runs of a finite
  nondeterministic Büchi automaton.
* `Cslib.Logic.WordMSO.FinBuchi`, `Cslib.Logic.WordMSO.FinBuchi.isNonempty`,
  `Cslib.Logic.WordMSO.FinBuchi.compl`, `Cslib.Logic.WordMSO.formulaToFinBuchi`,
  `Cslib.Logic.WordMSO.sentenceToFinBuchi`, `Cslib.Logic.WordMSO.s1sSatTest`,
  `Cslib.Logic.WordMSO.s1sValidTest`: computable finite Büchi automata, computable Büchi
  complementation via transition-matrix profiles, and computable `S1S` satisfiability and validity
  decision procedures.

## Main results

* `Cslib.Logic.WordMSO.Formula.isRegular_omegaExtLanguage`,
  `Cslib.Logic.WordMSO.Sentence.isRegular_omegaLanguage`,
  `Cslib.Logic.WordMSO.OmegaDefinable.isRegular`: **`S1S ⇒ ω-regular`**, over any alphabet.
* `Cslib.Logic.WordMSO.buchiSentence_omegaLanguage`,
  `Cslib.Logic.WordMSO.omegaDefinable_of_isRegular`: **`ω-regular ⇒ S1S`**, over any finite
  alphabet.
* `Cslib.Logic.WordMSO.omegaDefinable_iff_isRegular`: **Büchi's theorem (1962)** — over a finite
  alphabet, an ω-language is `S1S`-definable iff it is ω-regular (accepted by a finite
  nondeterministic Büchi automaton).
* `Cslib.Logic.WordMSO.FinBuchi.isNonempty_eq_true_iff`,
  `Cslib.Logic.WordMSO.FinBuchi.compl_language_eq`,
  `Cslib.Logic.WordMSO.formulaToFinBuchi_language_eq`,
  `Cslib.Logic.WordMSO.sentenceToFinBuchi_language_eq`,
  `Cslib.Logic.WordMSO.s1sSatTest_eq_true_iff`, `Cslib.Logic.WordMSO.s1sValidTest_eq_true_iff`,
  `Cslib.Logic.WordMSO.decidableS1SSatisfiable`, `Cslib.Logic.WordMSO.decidableS1SValid`:
  correctness of computable Büchi complementation and computable decidability of `S1S`.

## References

* [J. R. Büchi, *On a Decision Method in Restricted Second Order Arithmetic*][Buchi1962]
* [W. Thomas, *Automata on Infinite Objects*][Thomas1990]
* [W. Thomas, *Languages, Automata, and Logic*][Thomas1997]
-/

public section

open Set Filter Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata Cslib.Automata.ωAcceptor

/-! ### Part 1: Computable `FinBuchi` primitives -/

namespace Cslib.Logic.WordMSO

universe u

/-- Computable finite-state nondeterministic Büchi automaton with state space `Fin numStates`.
Its accepted ω-language is defined directly via `toBuchi : NA.Buchi (Fin numStates) Symbol`. -/
structure FinBuchi (Symbol : Type u) where
  /-- Number of states. -/
  numStates : ℕ
  /-- Start-state indicator. -/
  start : Fin numStates → Bool
  /-- Accepting-state indicator. -/
  accept : Fin numStates → Bool
  /-- Transition relation indicator `step s a t`. -/
  step : Fin numStates → Symbol → Fin numStates → Bool

namespace FinBuchi

variable {Symbol : Type u}

/-- Embed a computable `FinBuchi` into CSLib's canonical `Cslib.Automata.NA.Buchi`. -/
@[expose] def toBuchi (A : FinBuchi Symbol) : NA.Buchi (Fin A.numStates) Symbol where
  Tr s a t := A.step s a t = true
  start := {s | A.start s = true}
  accept := {s | A.accept s = true}

/-- Transition relation of `A.toBuchi`. -/
@[simp, scoped grind =] theorem toBuchi_Tr (A : FinBuchi Symbol) (s : Fin A.numStates)
    (a : Symbol) (t : Fin A.numStates) : A.toBuchi.Tr s a t ↔ A.step s a t = true := Iff.rfl

/-- Start-state membership in `A.toBuchi`. -/
@[simp, scoped grind =] theorem mem_toBuchi_start (A : FinBuchi Symbol) (s : Fin A.numStates) :
    s ∈ A.toBuchi.start ↔ A.start s = true := Iff.rfl

/-- Accepting-state membership in `A.toBuchi`. -/
@[simp, scoped grind =] theorem mem_toBuchi_accept (A : FinBuchi Symbol) (s : Fin A.numStates) :
    s ∈ A.toBuchi.accept ↔ A.accept s = true := Iff.rfl

/-- Membership in the accepted ω-language of `A.toBuchi`. -/
@[scoped grind =] theorem mem_toBuchi_language (A : FinBuchi Symbol) {w : ωSequence Symbol} :
    w ∈ language A.toBuchi ↔
      ∃ ss : ωSequence (Fin A.numStates),
        A.start (ss 0) = true ∧ (∀ k, A.step (ss k) (w k) (ss (k + 1)) = true) ∧
        ∃ᶠ k in Filter.atTop, A.accept (ss k) = true :=
  ⟨fun ⟨ss, ⟨h0, ht⟩, hi⟩ => ⟨ss, (mem_toBuchi_start A _).1 h0,
      fun k => (toBuchi_Tr A _ _ _).1 (ht k), hi.mono fun _ => (mem_toBuchi_accept A _).1⟩,
   fun ⟨ss, h0, ht, hi⟩ => ⟨ss, ⟨(mem_toBuchi_start A _).2 h0,
      fun k => (toBuchi_Tr A _ _ _).2 (ht k)⟩, hi.mono fun _ => (mem_toBuchi_accept A _).2⟩⟩

/-- Empty 0-state `FinBuchi`. -/
@[expose] def bot : FinBuchi Symbol where
  numStates := 0
  start := Fin.elim0
  accept := Fin.elim0
  step s := s.elim0

/-- `FinBuchi.bot` accepts the empty ω-language. -/
theorem bot_language_eq : language (bot (Symbol := Symbol)).toBuchi = ⊥ :=
  ωLanguage.mem_ext fun _ => ⟨fun ⟨ss, _⟩ => (ss 0).elim0, False.elim⟩

/-- Universal 1-state `FinBuchi`. -/
@[expose] def top : FinBuchi Symbol where
  numStates := 1
  start _ := true
  accept _ := true
  step _ _ _ := true

/-- `FinBuchi.top` accepts every ω-word. -/
theorem top_language_eq : language (top (Symbol := Symbol)).toBuchi = ⊤ :=
  ωLanguage.mem_ext fun _ =>
    ⟨fun _ => trivial,
     fun _ => ⟨ωSequence.const ⟨0, Nat.zero_lt_one⟩, ⟨rfl, fun _ => rfl⟩, .of_forall fun _ => rfl⟩⟩

/-- 1-state `FinBuchi` accepting ω-words where every letter satisfies `p`. -/
@[expose] def forallPred (p : Symbol → Bool) : FinBuchi Symbol where
  numStates := 1
  start _ := true
  accept _ := true
  step _ a _ := p a

private theorem forallPred_language_eq (p : Symbol → Bool) :
    language (forallPred p).toBuchi = ⟨{w | ∀ k, p (w k) = true}⟩ :=
  ωLanguage.mem_ext fun _ =>
    ⟨fun ⟨_, ⟨_, ht⟩, _⟩ => ht,
     fun hw => ⟨ωSequence.const ⟨0, Nat.zero_lt_one⟩, ⟨rfl, hw⟩, .of_forall fun _ => rfl⟩⟩

/-- 2-state `FinBuchi` accepting ω-words where a unique position satisfies `p`. -/
@[expose] def existsUniquePred (p : Symbol → Bool) : FinBuchi Symbol where
  numStates := 2
  start s := s.val == 0
  accept s := s.val == 1
  step s a t :=
    if s.val == 0 then
      if t.val == 0 then !p a else p a
    else
      if t.val == 1 then !p a else false

private theorem exists_succ_find_eq {State : Type*} [DecidableEq State] {f : ℕ → State}
    {s : State} (h0 : f 0 ≠ s) (hex : ∃ k, f k = s) :
    ∃ i, Nat.find hex = i + 1 ∧ f (i + 1) = s ∧ ∀ j ≤ i, f j ≠ s := by
  cases h : Nat.find hex with
  | zero => exact absurd (h ▸ Nat.find_spec hex) h0
  | succ i => exact ⟨i, rfl, h ▸ Nat.find_spec hex, fun j hj => Nat.find_min hex (by omega)⟩

private theorem existsUniquePred_step_spec (p : Symbol → Bool) (s t : Fin 2) (a : Symbol)
    (h : (existsUniquePred p).step s a t = true) :
    s.val ≤ t.val ∧ (p a = true ↔ s.val = 0 ∧ t.val = 1) := by
  rcases s with ⟨_ | _ | _, _⟩ <;> rcases t with ⟨_ | _ | _, _⟩ <;> cases hp : p a <;>
    first | omega | simp_all [existsUniquePred]

private theorem existsUniquePred_mem_of_run (p : Symbol → Bool) {w : ωSequence Symbol}
    (hw : w ∈ language (existsUniquePred p).toBuchi) : ∃! k : ℕ, p (w k) = true := by
  classical
  obtain ⟨ss₀, hinit, htr, hinf⟩ := (mem_toBuchi_language _).1 hw
  let ss : ωSequence (Fin 2) := ⟨fun k => ss₀ k⟩
  obtain ⟨m, -, hm⟩ := Filter.frequently_atTop.1 hinf 0
  have hinit' : (ss 0).val = 0 := beq_iff_eq.1 hinit
  have hstep (k : ℕ) := existsUniquePred_step_spec p (ss k) (ss (k + 1)) (w k) (htr k)
  obtain ⟨i, -, hsi1, hne⟩ :=
    exists_succ_find_eq (f := fun n => (ss n).val) (by omega) ⟨m, beq_iff_eq.1 hm⟩
  have hmono : Monotone fun n => (ss n).val := monotone_nat_of_le_succ fun n => (hstep n).1
  have hval (n : ℕ) : (ss n).val = if i < n then 1 else 0 := by
    have hbd : (ss n).val < 2 := (ss n).isLt
    split_ifs with h
    · have : (ss (i + 1)).val ≤ (ss n).val := hmono h
      omega
    · have := hne n (by omega)
      omega
  refine ⟨i, (hstep i).2.2 (by simp [hval]), fun j hj => ?_⟩
  obtain ⟨h0, h1⟩ := (hstep j).2.1 hj
  simp only [hval] at h0 h1
  split_ifs at h0 h1
  omega

private theorem existsUniquePred_run_of_mem (p : Symbol → Bool) {w : ωSequence Symbol}
    (hw : ∃! k : ℕ, p (w k) = true) : w ∈ language (existsUniquePred p).toBuchi := by
  rcases hw with ⟨i, hi, huniq⟩
  let f : ℕ → Fin 2 := fun k => if i < k then 1 else 0
  refine (mem_toBuchi_language _).2 ⟨⟨f⟩, rfl, fun k => ?_,
    Filter.frequently_atTop.2 fun n => ⟨max n (i + 1), le_max_left _ _, by
      change ((f (max n (i + 1))).val == 1) = true
      dsimp only [f]
      split_ifs <;> grind⟩⟩
  have hpk : k ≠ i → p (w k) = false := fun h => Bool.eq_false_iff.2 fun hp => h (huniq k hp)
  change (existsUniquePred p).step (f k) (w k) (f (k + 1)) = true
  dsimp only [existsUniquePred, f]
  split_ifs <;> grind

private theorem existsUniquePred_language_eq (p : Symbol → Bool) :
    language (existsUniquePred p).toBuchi = ⟨{w | ∃! k : ℕ, p (w k) = true}⟩ :=
  ωLanguage.mem_ext fun _ => ⟨existsUniquePred_mem_of_run p, existsUniquePred_run_of_mem p⟩

/-- 3-state `FinBuchi` accepting ω-words with `i < j` such that `p (w i)` and `q (w j)`. -/
@[expose] def existsLtPred (p q : Symbol → Bool) : FinBuchi Symbol where
  numStates := 3
  start s := s.val == 0
  accept s := s.val == 2
  step s a t :=
    match s.val, t.val with
    | 0, 0 => true
    | 0, 1 => p a
    | 1, 1 => true
    | 1, 2 => q a
    | 2, 2 => true
    | _, _ => false

private theorem existsLtPred_step_spec (p q : Symbol → Bool) (s t : Fin 3) (a : Symbol)
    (h : (existsLtPred p q).step s a t = true) :
    (t.val = 2 → s.val ≠ 2 → s.val = 1 ∧ q a = true) ∧
    (t.val = 1 → s.val ≠ 1 → s.val ≠ 2 → p a = true) := by
  rcases s with ⟨_ | _ | _ | _, _⟩ <;> rcases t with ⟨_ | _ | _ | _, _⟩ <;>
    first | omega | simp_all [existsLtPred]

private theorem existsLtPred_mem_of_run (p q : Symbol → Bool) {w : ωSequence Symbol}
    (hw : w ∈ language (existsLtPred p q).toBuchi) :
    ∃ i j : ℕ, i < j ∧ p (w i) = true ∧ q (w j) = true := by
  classical
  obtain ⟨ss₀, hinit, htr, hinf⟩ := (mem_toBuchi_language _).1 hw
  let ss : ωSequence (Fin 3) := ⟨fun k => ss₀ k⟩
  have hinit' : (ss 0).val = 0 := beq_iff_eq.1 hinit
  obtain ⟨m, -, hm⟩ := Filter.frequently_atTop.1 hinf 0
  obtain ⟨j, -, hsj1, hne2⟩ :=
    exists_succ_find_eq (f := fun n => (ss n).val) (by omega) ⟨m, beq_iff_eq.1 hm⟩
  have hj1 := (existsLtPred_step_spec p q (ss j) (ss (j + 1)) (w j) (htr j)).1 hsj1 (hne2 j le_rfl)
  have hex1 : ∃ n, (ss n).val = 1 := ⟨j, hj1.1⟩
  have hk1_le : Nat.find hex1 ≤ j := Nat.find_min' hex1 hj1.1
  obtain ⟨i, hk1, hsi1, hne1⟩ := exists_succ_find_eq (f := fun n => (ss n).val) (by omega) hex1
  have hi0 := (existsLtPred_step_spec p q (ss i) (ss (i + 1)) (w i) (htr i)).2 hsi1
    (hne1 i le_rfl) (hne2 i (by omega))
  exact ⟨i, j, by omega, hi0, hj1.2⟩

private theorem existsLtPred_run_of_mem (p q : Symbol → Bool) {w : ωSequence Symbol}
    (hw : ∃ i j : ℕ, i < j ∧ p (w i) = true ∧ q (w j) = true) :
    w ∈ language (existsLtPred p q).toBuchi := by
  rcases hw with ⟨i, j, hij, hi, hj⟩
  let f : ℕ → Fin 3 := fun k => if k ≤ i then 0 else if k ≤ j then 1 else 2
  refine (mem_toBuchi_language _).2 ⟨⟨f⟩, rfl, fun k => ?_,
    Filter.frequently_atTop.2 fun n => ⟨max n (j + 1), le_max_left _ _, by
      change ((f (max n (j + 1))).val == 2) = true
      dsimp only [f]
      split_ifs <;> grind⟩⟩
  change (existsLtPred p q).step (f k) (w k) (f (k + 1)) = true
  dsimp only [existsLtPred, f]
  split_ifs <;> first
    | rfl
    | omega
    | exact (show k = i by omega) ▸ hi
    | exact (show k = j by omega) ▸ hj

private theorem existsLtPred_language_eq (p q : Symbol → Bool) :
    language (existsLtPred p q).toBuchi =
      ⟨{w | ∃ i j : ℕ, i < j ∧ p (w i) = true ∧ q (w j) = true}⟩ :=
  ωLanguage.mem_ext fun _ => ⟨existsLtPred_mem_of_run p q, existsLtPred_run_of_mem p q⟩

end FinBuchi

end Cslib.Logic.WordMSO

namespace Cslib.ωLanguage

open Logic.WordMSO.FinBuchi in
private theorem isRegular_setOf_forall {Symbol : Type*} (p : Symbol → Prop) :
    (⟨{w : ωSequence Symbol | ∀ k, p (w k)}⟩ : ωLanguage Symbol).IsRegular := by
  classical
  exact ⟨_, inferInstance, (forallPred fun a => decide (p a)).toBuchi,
    by simpa only [decide_eq_true_eq] using forallPred_language_eq (fun a : Symbol => decide (p a))⟩

open Logic.WordMSO.FinBuchi in
private theorem isRegular_setOf_existsUnique {Symbol : Type*} (p : Symbol → Prop) :
    (⟨{w : ωSequence Symbol | ∃! k : ℕ, p (w k)}⟩ : ωLanguage Symbol).IsRegular := by
  classical
  exact ⟨_, inferInstance, (existsUniquePred fun a => decide (p a)).toBuchi,
    by simpa only [decide_eq_true_eq] using
      existsUniquePred_language_eq (fun a : Symbol => decide (p a))⟩

open Logic.WordMSO.FinBuchi in
private theorem isRegular_setOf_exists_lt {Symbol : Type*} (p q : Symbol → Prop) :
    (⟨{w : ωSequence Symbol | ∃ i j : ℕ, i < j ∧ p (w i) ∧ q (w j)}⟩ :
      ωLanguage Symbol).IsRegular := by
  classical
  exact ⟨_, inferInstance,
    (existsLtPred (fun a => decide (p a)) (fun a => decide (q a))).toBuchi,
    by simpa only [decide_eq_true_eq] using
      existsLtPred_language_eq (fun a : Symbol => decide (p a)) (fun a : Symbol => decide (q a))⟩

private theorem isRegular_setOf_forall_index {Symbol ι : Type*} [Finite ι]
    {P : ι → ωSequence Symbol → Prop}
    (h : ∀ i, (⟨{w | P i w}⟩ : ωLanguage Symbol).IsRegular) :
    (⟨{w | ∀ i, P i w}⟩ : ωLanguage Symbol).IsRegular :=
  (ωLanguage.mem_ext fun _ => by
    simp only [ωLanguage.mem_iInf, Set.mem_univ, forall_const]
    rfl : (⟨{w | ∀ i, P i w}⟩ : ωLanguage Symbol) =
      ⨅ i ∈ (Set.univ : Set ι), (⟨{w | P i w}⟩ : ωLanguage Symbol)) ▸
    IsRegular.iInf fun i _ => h i

end Cslib.ωLanguage

/-! ### Part 2: `S1S` semantics and Büchi's theorem (`S1S = ω-regular`) -/

namespace Cslib.Logic.WordMSO

universe u

namespace Formula

variable {α : Type u}

/-- Satisfaction of a `WordMSO.Formula α m n` in the infinite-word structure `(ℕ, <, (P_a)_{a ∈ α})`
of `w : ωSequence α` (`S1S` semantics), under position assignment `v : Fin m → ℕ` and monadic set
assignment `V : Fin n → Set ℕ`. -/
@[expose] def OmegaRealize (w : ωSequence α) :
    {m n : ℕ} → Formula α m n → (Fin m → ℕ) → (Fin n → Set ℕ) → Prop
  | _, _, .letter a x, v, _ => w (v x) = a
  | _, _, .lt x y, v, _ => v x < v y
  | _, _, .mem x X, v, V => v x ∈ V X
  | _, _, .falsum, _, _ => False
  | _, _, .imp φ ψ, v, V => φ.OmegaRealize w v V → ψ.OmegaRealize w v V
  | _, _, .ex φ, v, V => ∃ i : ℕ, φ.OmegaRealize w (Fin.snoc v i) V
  | _, _, .exSet φ, v, V => ∃ S : Set ℕ, φ.OmegaRealize w v (Fin.snoc V S)

section OmegaRealize

variable {m n : ℕ} {w : ωSequence α} {v : Fin m → ℕ} {V : Fin n → Set ℕ}

@[simp, scoped grind =] theorem omegaRealize_letter (a : α) (x : Fin m) :
    (letter a x : Formula α m n).OmegaRealize w v V ↔ w (v x) = a := Iff.rfl

@[simp, scoped grind =] theorem omegaRealize_lt (x y : Fin m) :
    (lt x y : Formula α m n).OmegaRealize w v V ↔ v x < v y := Iff.rfl

@[simp, scoped grind =] theorem omegaRealize_mem (x : Fin m) (X : Fin n) :
    (mem x X : Formula α m n).OmegaRealize w v V ↔ v x ∈ V X := Iff.rfl

@[simp, scoped grind =] theorem omegaRealize_falsum :
    (falsum : Formula α m n).OmegaRealize w v V ↔ False := Iff.rfl

@[simp, scoped grind =] theorem omegaRealize_imp {φ ψ : Formula α m n} :
    (imp φ ψ).OmegaRealize w v V ↔ (φ.OmegaRealize w v V → ψ.OmegaRealize w v V) := Iff.rfl

@[simp] theorem omegaRealize_ex {φ : Formula α (m + 1) n} :
    (ex φ).OmegaRealize w v V ↔ ∃ i : ℕ, φ.OmegaRealize w (Fin.snoc v i) V := Iff.rfl

@[simp] theorem omegaRealize_exSet {φ : Formula α m (n + 1)} :
    (exSet φ).OmegaRealize w v V ↔ ∃ S : Set ℕ, φ.OmegaRealize w v (Fin.snoc V S) := Iff.rfl

@[simp, scoped grind =] theorem omegaRealize_not {φ : Formula α m n} :
    (not φ).OmegaRealize w v V ↔ ¬ φ.OmegaRealize w v V := Iff.rfl

@[simp] theorem omegaRealize_top : (top : Formula α m n).OmegaRealize w v V := id

@[simp, scoped grind =] theorem omegaRealize_and {φ ψ : Formula α m n} :
    (and φ ψ).OmegaRealize w v V ↔ φ.OmegaRealize w v V ∧ ψ.OmegaRealize w v V := by grind [and]

@[simp, scoped grind =] theorem omegaRealize_or {φ ψ : Formula α m n} :
    (or φ ψ).OmegaRealize w v V ↔ φ.OmegaRealize w v V ∨ ψ.OmegaRealize w v V := by grind [or]

@[simp] theorem omegaRealize_all {φ : Formula α (m + 1) n} :
    (all φ).OmegaRealize w v V ↔ ∀ i : ℕ, φ.OmegaRealize w (Fin.snoc v i) V := by
  simp only [all, omegaRealize_not, omegaRealize_ex, not_exists, not_not]

@[simp] theorem omegaRealize_allSet {φ : Formula α m (n + 1)} :
    (allSet φ).OmegaRealize w v V ↔ ∀ S : Set ℕ, φ.OmegaRealize w v (Fin.snoc V S) := by
  simp only [allSet, omegaRealize_not, omegaRealize_exSet, not_exists, not_not]

@[simp, scoped grind =] theorem omegaRealize_eq (x y : Fin m) :
    (eq x y : Formula α m n).OmegaRealize w v V ↔ v x = v y := by grind [eq]

private theorem omegaRealize_foldr_and (l : List (Formula α m n)) :
    (l.foldr and top).OmegaRealize w v V ↔ ∀ φ ∈ l, φ.OmegaRealize w v V := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private theorem omegaRealize_foldr_or (l : List (Formula α m n)) :
    (l.foldr or falsum).OmegaRealize w v V ↔ ∃ φ ∈ l, φ.OmegaRealize w v V := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

@[simp] theorem omegaRealize_iInf {ι : Type*} (s : Finset ι) (φ : ι → Formula α m n) :
    (iInf s φ).OmegaRealize w v V ↔ ∀ i ∈ s, (φ i).OmegaRealize w v V := by
  simp [iInf, omegaRealize_foldr_and]

@[simp] theorem omegaRealize_iSup {ι : Type*} (s : Finset ι) (φ : ι → Formula α m n) :
    (iSup s φ).OmegaRealize w v V ↔ ∃ i ∈ s, (φ i).OmegaRealize w v V := by
  simp [iSup, omegaRealize_foldr_or]

@[simp] theorem omegaRealize_first (x : Fin m) :
    (first x : Formula α m n).OmegaRealize w v V ↔ v x = 0 := by
  simp only [first, omegaRealize_all, omegaRealize_not, omegaRealize_lt, Fin.snoc_last,
    Fin.snoc_castSucc, not_lt]
  exact ⟨fun h => Nat.eq_zero_of_le_zero (h 0), fun h _ => by omega⟩

@[simp] theorem omegaRealize_succ (x y : Fin m) :
    (succ x y : Formula α m n).OmegaRealize w v V ↔ v y = v x + 1 := by
  simp only [succ, omegaRealize_and, omegaRealize_lt, omegaRealize_all, omegaRealize_not,
    Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨fun ⟨hxy, h⟩ => Classical.byContradiction fun hne => h (v x + 1) ⟨by omega, by omega⟩,
    fun h => ⟨by omega, fun _ ⟨_, _⟩ => by omega⟩⟩

@[simp] theorem omegaRealize_exSets {V : Fin 0 → Set ℕ} (φ : Formula α m n) :
    (exSets φ).OmegaRealize w v V ↔ ∃ W : Fin n → Set ℕ, φ.OmegaRealize w v W := by
  induction n with
  | zero => exact ⟨fun h => ⟨V, h⟩, fun ⟨W, h⟩ => Subsingleton.elim V W ▸ h⟩
  | succ n ih =>
    simp only [exSets, ih, omegaRealize_exSet]
    exact ⟨fun ⟨_, _, h⟩ => ⟨_, h⟩,
      fun ⟨W, h⟩ => ⟨Fin.init W, W (Fin.last n), by rwa [Fin.snoc_init_self]⟩⟩

end OmegaRealize

end Formula

/-- The ω-language defined by an `S1S` sentence `φ : Sentence α`. -/
@[expose] def Sentence.omegaLanguage {α : Type u} (φ : Sentence α) : ωLanguage α :=
  ⟨{w | φ.OmegaRealize w Fin.elim0 Fin.elim0}⟩

@[simp] theorem Sentence.mem_omegaLanguage {α : Type u} {φ : Sentence α} {w : ωSequence α} :
    w ∈ φ.omegaLanguage ↔ φ.OmegaRealize w Fin.elim0 Fin.elim0 := Iff.rfl

/-- An ω-language is **`S1S`-definable** (`OmegaDefinable`) when it is the ω-language of some
`WordMSO.Sentence α`. -/
@[expose] def OmegaDefinable {α : Type u} (p : ωLanguage α) : Prop :=
  ∃ φ : Sentence α, φ.omegaLanguage = p

/-! #### Direction 1: `S1S ⇒ ω-regular` -/

namespace Formula

variable {α : Type u} {m n : ℕ}

/-- The ω-language of `φ : Formula α m n` over the extended alphabet `ExtLetter α m n`: the
extended ω-words in which every first-order variable `x` is marked at a unique position `v x : ℕ`
and whose underlying ω-word and encoded assignment satisfy `φ`. -/
@[expose] def omegaExtLanguage (φ : Formula α m n) : ωLanguage (ExtLetter α m n) :=
  ⟨{u | ∃ v : Fin m → ℕ, (∀ i x, (u i).vars x = true ↔ v x = i) ∧
    φ.OmegaRealize (u.map ExtLetter.letter) v (fun X => {i | (u i).sets X = true})}⟩

theorem mem_omegaExtLanguage {φ : Formula α m n} {u : ωSequence (ExtLetter α m n)} :
    u ∈ φ.omegaExtLanguage ↔
      ∃ v : Fin m → ℕ, (∀ i x, (u i).vars x = true ↔ v x = i) ∧
        φ.OmegaRealize (u.map ExtLetter.letter) v (fun X => {i | (u i).sets X = true}) := Iff.rfl

private def OmegaMarks (u : ωSequence (ExtLetter α m n)) (v : Fin m → ℕ) : Prop :=
  ∀ i x, (u i).vars x = true ↔ v x = i

private def OmegaValid (u : ωSequence (ExtLetter α m n)) : Prop :=
  ∃ v : Fin m → ℕ, OmegaMarks u v

private theorem OmegaMarks.unique {u : ωSequence (ExtLetter α m n)} {v v' : Fin m → ℕ}
    (hv : OmegaMarks u v) (hv' : OmegaMarks u v') : v = v' :=
  funext fun x => ((hv' (v x) x).1 ((hv (v x) x).2 rfl)).symm

private theorem omegaValid_iff (u : ωSequence (ExtLetter α m n)) :
    OmegaValid u ↔ ∀ x : Fin m, ∃! i : ℕ, (u i).vars x = true :=
  ⟨fun ⟨v, hv⟩ x => ⟨v x, (hv _ x).2 rfl, fun i hi => ((hv i x).1 hi).symm⟩,
   fun h => by
     choose v hv huniq using h
     exact ⟨v, fun i x => ⟨fun hi => (huniq x i hi).symm, fun hi => hi ▸ hv x⟩⟩⟩

private theorem isRegular_omegaValid :
    (⟨{u : ωSequence (ExtLetter α m n) | OmegaValid u}⟩ :
      ωLanguage (ExtLetter α m n)).IsRegular :=
  (ωLanguage.mem_ext fun u => omegaValid_iff u :
    (⟨{u : ωSequence (ExtLetter α m n) | OmegaValid u}⟩ : ωLanguage _) =
      ⟨{u | ∀ x : Fin m, ∃! i : ℕ, (u i).vars x = true}⟩) ▸
    ωLanguage.isRegular_setOf_forall_index fun x =>
      ωLanguage.isRegular_setOf_existsUnique fun e : ExtLetter α m n => e.vars x = true

private theorem omegaExt_at_var (x : Fin m) {P : ExtLetter α m n → Prop} {φ : Formula α m n}
    (hφ : ∀ (u : ωSequence (ExtLetter α m n)) (v : Fin m → ℕ),
      φ.OmegaRealize (u.map ExtLetter.letter) v (fun X => {i | (u i).sets X = true}) ↔
        P (u (v x))) :
    φ.omegaExtLanguage = ⟨{u | OmegaValid u}⟩ ⊓ ⟨{u | ∀ i, (u i).vars x = true → P (u i)}⟩ :=
  ωLanguage.mem_ext fun u =>
    ⟨fun ⟨v, hv, h⟩ => ⟨⟨v, hv⟩, fun i hi => (hv i x).1 hi ▸ (hφ u v).1 h⟩,
     fun ⟨⟨v, hv⟩, h⟩ => ⟨v, hv, (hφ u v).2 (h (v x) ((hv _ x).2 rfl))⟩⟩

private theorem omegaExt_letter (a : α) (x : Fin m) :
    (letter a x : Formula α m n).omegaExtLanguage =
      ⟨{u | OmegaValid u}⟩ ⊓ ⟨{u | ∀ i, (u i).vars x = true → (u i).letter = a}⟩ :=
  omegaExt_at_var x (P := fun e => e.letter = a) fun _ _ => Iff.rfl

private theorem omegaExt_lt (x y : Fin m) :
    (lt x y : Formula α m n).omegaExtLanguage =
      ⟨{u | OmegaValid u}⟩ ⊓
        ⟨{u | ∃ i j : ℕ, i < j ∧ (u i).vars x = true ∧ (u j).vars y = true}⟩ :=
  ωLanguage.mem_ext fun _ =>
    ⟨fun ⟨v, hv, h⟩ => ⟨⟨v, hv⟩, v x, v y, h, (hv _ x).2 rfl, (hv _ y).2 rfl⟩,
     fun ⟨⟨v, hv⟩, i, j, hij, hi, hj⟩ =>
       ⟨v, hv, show v x < v y from ((hv i x).1 hi).symm ▸ ((hv j y).1 hj).symm ▸ hij⟩⟩

private theorem omegaExt_mem (x : Fin m) (X : Fin n) :
    (mem x X : Formula α m n).omegaExtLanguage =
      ⟨{u | OmegaValid u}⟩ ⊓ ⟨{u | ∀ i, (u i).vars x = true → (u i).sets X = true}⟩ :=
  omegaExt_at_var x (P := fun e => e.sets X = true) fun _ _ => Iff.rfl

private theorem omegaExt_falsum : (falsum : Formula α m n).omegaExtLanguage = ⊥ :=
  ωLanguage.mem_ext fun _ => by simp [mem_omegaExtLanguage]

private theorem omegaExt_imp (φ ψ : Formula α m n) :
    (imp φ ψ).omegaExtLanguage =
      ⟨{u | OmegaValid u}⟩ ⊓ (φ.omegaExtLanguageᶜ ⊔ ψ.omegaExtLanguage) := by
  classical
  refine ωLanguage.mem_ext fun u => ⟨fun ⟨v, hv, himp⟩ => ⟨⟨v, hv⟩, ?_⟩, ?_⟩
  · by_cases hφ : u ∈ φ.omegaExtLanguage
    · obtain ⟨v', hv', hφ'⟩ := hφ
      exact Or.inr ⟨v, hv, himp ((OmegaMarks.unique hv hv').symm ▸ hφ')⟩
    · exact Or.inl hφ
  · rintro ⟨⟨v, hv⟩, hnot | ⟨v', hv', hψ⟩⟩
    · exact ⟨v, hv, fun hφ => absurd ⟨v, hv, hφ⟩ hnot⟩
    · exact ⟨v, hv, fun _ => (OmegaMarks.unique hv hv').symm ▸ hψ⟩

private theorem omegaExt_ex (φ : Formula α (m + 1) n) :
    (ex φ).omegaExtLanguage = φ.omegaExtLanguage.map ExtLetter.dropVar := by
  classical
  refine ωLanguage.mem_ext fun u' => ⟨?_, ?_⟩
  · rintro ⟨v, hv, j, hφ⟩
    let u : ωSequence (ExtLetter α (m + 1) n) :=
      ⟨fun i => ⟨(u' i).letter, Fin.snoc (u' i).vars (decide (i = j)), (u' i).sets⟩⟩
    exact ⟨u, ⟨Fin.snoc v j, fun i => Fin.lastCases (by simp [u, eq_comm])
        (fun x => by simpa [u] using hv i x),
      (show u.map ExtLetter.letter = u'.map ExtLetter.letter from ωSequence.ext fun _ => rfl) ▸ hφ⟩,
      ωSequence.ext fun i => by simp [u, ExtLetter.dropVar, Fin.init_snoc]⟩
  · rintro ⟨u, ⟨v, hv, hφ⟩, rfl⟩
    refine ⟨Fin.init v, fun i x => hv i x.castSucc, v (Fin.last m), ?_⟩
    rwa [show (u.map ExtLetter.dropVar).map ExtLetter.letter = u.map ExtLetter.letter from
      ωSequence.ext fun _ => rfl, Fin.snoc_init_self]

private theorem omegaExt_exSet (φ : Formula α m (n + 1)) :
    (exSet φ).omegaExtLanguage = φ.omegaExtLanguage.map ExtLetter.dropSet := by
  classical
  refine ωLanguage.mem_ext fun u' => ⟨?_, ?_⟩
  · rintro ⟨v, hv, S, hφ⟩
    let u : ωSequence (ExtLetter α m (n + 1)) :=
      ⟨fun i => ⟨(u' i).letter, (u' i).vars, Fin.snoc (u' i).sets (decide (i ∈ S))⟩⟩
    refine ⟨u, ⟨v, hv, ?_⟩, ωSequence.ext fun i => by simp [u, ExtLetter.dropSet, Fin.init_snoc]⟩
    rwa [show u.map ExtLetter.letter = u'.map ExtLetter.letter from ωSequence.ext fun _ => rfl,
      show (fun X => {i | (u i).sets X = true}) =
          Fin.snoc (fun X => {i | (u' i).sets X = true}) S from
        funext <| Fin.lastCases (Set.ext fun i => by simp [u])
          (fun X => Set.ext fun i => by simp [u])]
  · rintro ⟨u, ⟨v, hv, hφ⟩, rfl⟩
    refine ⟨v, hv, {i | (u i).sets (Fin.last n) = true}, ?_⟩
    rwa [show (u.map ExtLetter.dropSet).map ExtLetter.letter = u.map ExtLetter.letter from
      ωSequence.ext fun _ => rfl,
      show Fin.snoc (fun X => {i | (u.map ExtLetter.dropSet i).sets X = true})
          {i | (u i).sets (Fin.last n) = true} = fun X => {i | (u i).sets X = true} from
        funext <| Fin.lastCases (Fin.snoc_last _ _) (fun X => Fin.snoc_castSucc _ _ X)]

/-- **`S1S ⇒ ω-regular`, with free variables.** The extended-alphabet ω-language of any MSO formula
over any alphabet `α : Type u` is ω-regular [Buchi1962], [Thomas1997]. -/
theorem isRegular_omegaExtLanguage {α : Type u} :
    ∀ {m n : ℕ} (φ : Formula α m n), φ.omegaExtLanguage.IsRegular
  | _, _, .letter a x => omegaExt_letter a x ▸ isRegular_omegaValid.inf
      (ωLanguage.isRegular_setOf_forall fun e : ExtLetter α _ _ => e.vars x = true → e.letter = a)
  | _, _, .lt x y => omegaExt_lt x y ▸ isRegular_omegaValid.inf
      (ωLanguage.isRegular_setOf_exists_lt (fun e : ExtLetter α _ _ => e.vars x = true)
        (fun e : ExtLetter α _ _ => e.vars y = true))
  | _, _, .mem x X => omegaExt_mem x X ▸ isRegular_omegaValid.inf
      (ωLanguage.isRegular_setOf_forall fun e : ExtLetter α _ _ =>
        e.vars x = true → e.sets X = true)
  | _, _, .falsum => omegaExt_falsum ▸ ωLanguage.IsRegular.bot
  | _, _, .imp φ ψ => omegaExt_imp φ ψ ▸ isRegular_omegaValid.inf
      ((isRegular_omegaExtLanguage φ).compl_kv.sup (isRegular_omegaExtLanguage ψ))
  | _, _, .ex φ => omegaExt_ex φ ▸ (isRegular_omegaExtLanguage φ).map ExtLetter.dropVar
  | _, _, .exSet φ => omegaExt_exSet φ ▸ (isRegular_omegaExtLanguage φ).map ExtLetter.dropSet

end Formula

private theorem Sentence.omegaLanguage_eq_map {α : Type u} (φ : Sentence α) :
    φ.omegaLanguage = φ.omegaExtLanguage.map ExtLetter.letter :=
  ωLanguage.mem_ext fun w => ⟨fun h => by
    let u : ωSequence (ExtLetter α 0 0) := ⟨fun i => ⟨w i, Fin.elim0, Fin.elim0⟩⟩
    have hlet : u.map ExtLetter.letter = w := ωSequence.ext fun _ => rfl
    refine ⟨u, ⟨Fin.elim0, fun _ x => x.elim0, ?_⟩, hlet⟩
    rwa [hlet, Subsingleton.elim (fun X : Fin 0 => {i | (u i).sets X = true}) Fin.elim0],
    fun ⟨u, ⟨v, _, h⟩, hw⟩ => by
      subst hw
      rwa [Subsingleton.elim v Fin.elim0,
        Subsingleton.elim (fun X : Fin 0 => {i | (u i).sets X = true}) Fin.elim0] at h⟩

/-- **`S1S ⇒ ω-regular`.** The ω-language of every `S1S` sentence over any alphabet `α : Type u` is
ω-regular [Buchi1962]. -/
theorem Sentence.isRegular_omegaLanguage {α : Type u} (φ : Sentence α) :
    φ.omegaLanguage.IsRegular :=
  Sentence.omegaLanguage_eq_map φ ▸ φ.isRegular_omegaExtLanguage.map ExtLetter.letter

/-- **`S1S`-definable ω-languages are ω-regular**, over any alphabet `α : Type u`. -/
theorem OmegaDefinable.isRegular {α : Type u} {p : ωLanguage α} (h : OmegaDefinable p) :
    p.IsRegular :=
  let ⟨φ, hφ⟩ := h
  hφ ▸ φ.isRegular_omegaLanguage

/-! #### Direction 2: `ω-regular ⇒ S1S` and Büchi's theorem -/

section BuchiToS1S

open Formula

open Classical in
/-- The `S1S` sentence describing accepting runs of a finite nondeterministic Büchi automaton
`na : NA.Buchi σ α`. Existentially quantifying one monadic set variable `X_q` per state `q : σ`
(indexed via `Fintype.equivFin σ`), it asserts that the sets partition `ℕ` into a valid run:
* every position belongs to a unique `X_q`;
* position `0` belongs to `X_q` for some `q ∈ na.start`;
* whenever `y = x + 1`, `x ∈ X_q`, and `P_a(x)`, there is `q'` with `na.Tr q a q'` and `y ∈ X_{q'}`;
* for every `x`, there exists `y > x` in `X_q` for some `q ∈ na.accept`. -/
noncomputable def buchiSentence {σ α : Type*} [Fintype σ] [Fintype α]
    (na : NA.Buchi σ α) : Sentence α :=
  let k := Fintype.card σ
  let X : σ → Fin k := Fintype.equivFin σ
  let x0 : Fin 1 := Fin.last 0
  let y0 : Fin 2 := Fin.castSucc (Fin.last 0)
  let y1 : Fin 2 := Fin.last 1
  let cover : Formula α 0 k :=
    all (Formula.iSup (Finset.univ : Finset σ) fun q => mem x0 (X q))
  let disj : Formula α 0 k :=
    all (Formula.iInf (Finset.univ : Finset σ) fun q =>
      Formula.iInf ((Finset.univ : Finset σ).filter fun q' => q' ≠ q) fun q' =>
        not (and (mem x0 (X q)) (mem x0 (X q'))))
  let init : Formula α 0 k :=
    all (imp (first x0)
      (Formula.iSup ((Finset.univ : Finset σ).filter (· ∈ na.start)) fun q => mem x0 (X q)))
  let trans : Formula α 0 k :=
    all (all (imp (succ y0 y1)
      (Formula.iInf (Finset.univ : Finset σ) fun q =>
        Formula.iInf (Finset.univ : Finset α) fun a =>
          imp (and (mem y0 (X q)) (letter a y0))
            (Formula.iSup ((Finset.univ : Finset σ).filter (na.Tr q a ·)) fun q' =>
              mem y1 (X q')))))
  let acc : Formula α 0 k :=
    all (ex (and (lt y0 y1)
      (Formula.iSup ((Finset.univ : Finset σ).filter (· ∈ na.accept)) fun q => mem y1 (X q))))
  exSets (and cover (and disj (and init (and trans acc))))

/-- **`ω-regular ⇒ S1S`.** The sentence `buchiSentence na` defines `ωAcceptor.language na`. -/
theorem buchiSentence_omegaLanguage {σ α : Type*} [Fintype σ] [Fintype α]
    (na : NA.Buchi σ α) : (buchiSentence na).omegaLanguage = language na := by
  classical
  refine ωLanguage.mem_ext fun w => ?_
  rw [Sentence.mem_omegaLanguage, mem_language, Accepts]
  let X : σ → Fin (Fintype.card σ) := Fintype.equivFin σ
  simp only [buchiSentence, omegaRealize_exSets, omegaRealize_and, omegaRealize_all,
    omegaRealize_iSup, omegaRealize_iInf, omegaRealize_not, omegaRealize_imp, omegaRealize_first,
    omegaRealize_succ, omegaRealize_ex, omegaRealize_lt, omegaRealize_mem, omegaRealize_letter,
    Finset.mem_univ, Finset.mem_filter, true_and, true_implies, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨W, hcov, hdisj, hinit, htrans, hacc⟩
    choose ss hss using hcov
    have huniq (i : ℕ) (q : σ) (hq : i ∈ W (X q)) : q = ss i :=
      by_contra fun hne => hdisj i (ss i) q hne ⟨hss i, hq⟩
    refine ⟨⟨ss⟩, ⟨?_, fun i => ?_⟩, Filter.frequently_atTop.2 fun n => ?_⟩
    · obtain ⟨q0, hq0_s, hq0_m⟩ := hinit 0 rfl
      exact show ss 0 ∈ na.start from huniq 0 q0 hq0_m ▸ hq0_s
    · obtain ⟨q', htr, hq'm⟩ := htrans i (i + 1) rfl (ss i) (w i) ⟨hss i, rfl⟩
      exact show na.Tr (ss i) (w i) (ss (i + 1)) from huniq (i + 1) q' hq'm ▸ htr
    · obtain ⟨j, hj_gt, q, hq_a, hq_m⟩ := hacc n
      exact ⟨j, by omega, show ss j ∈ na.accept from huniq j q hq_m ▸ hq_a⟩
  · rintro ⟨ss, ⟨hinit, htrans⟩, hinf⟩
    refine ⟨fun c => {i : ℕ | X (ss i) = c}, fun i => ⟨ss i, rfl⟩,
      fun i q q' hne ⟨h1, h2⟩ => hne ((Fintype.equivFin σ).injective (h2.symm.trans h1)),
      fun _ hi => hi ▸ ⟨ss 0, hinit, rfl⟩,
      fun i _ hij q _ ⟨hq, ha⟩ =>
        hij ▸ ha ▸ (Fintype.equivFin σ).injective hq ▸ ⟨ss (i + 1), htrans i, rfl⟩,
      fun i => let ⟨j, hj, hj_acc⟩ := Filter.frequently_atTop.1 hinf (i + 1)
        ⟨j, by omega, ss j, hj_acc, rfl⟩⟩

/-- **`ω-regular ⇒ S1S`.** Every ω-regular language over a finite alphabet `α : Type u` is
`S1S`-definable [Buchi1962]. -/
theorem omegaDefinable_of_isRegular {α : Type u} [Finite α] {p : ωLanguage α}
    (h : p.IsRegular) : OmegaDefinable p :=
  have := Fintype.ofFinite α
  let ⟨σ, _, na, hna⟩ := h
  have := Fintype.ofFinite σ
  ⟨buchiSentence na, (buchiSentence_omegaLanguage na).trans hna⟩

/-- **Büchi's theorem (1962).** Over a finite alphabet `α : Type u`, an ω-language is
`S1S`-definable if and only if it is ω-regular (accepted by a finite nondeterministic Büchi
automaton) [Buchi1962], [Thomas1997]. -/
theorem omegaDefinable_iff_isRegular {α : Type u} [Finite α] {p : ωLanguage α} :
    OmegaDefinable p ↔ p.IsRegular :=
  ⟨OmegaDefinable.isRegular, omegaDefinable_of_isRegular⟩

end BuchiToS1S

/-! ### Part 3: Computable Büchi automata, Ramsey complementation, and `S1S` decidability -/

section ComputableEncodings

/-- Computable equivalence `ExtLetter α m n ≃ α × Fin (2 ^ m) × Fin (2 ^ n)`. -/
@[expose] def extLetterEquivFin (α : Type u) (m n : ℕ) :
    ExtLetter α m n ≃ α × Fin (2 ^ m) × Fin (2 ^ n) where
  toFun e := (e.letter, BitString.equivFin m e.vars, BitString.equivFin n e.sets)
  invFun := fun (a, x, y) =>
    ⟨a, (BitString.equivFin m).symm x, (BitString.equivFin n).symm y⟩
  left_inv := fun ⟨_, _, _⟩ => by simp
  right_inv := fun ⟨_, _, _⟩ => by simp

/-- Computable `Fintype` instance on `ExtLetter α m n` via `extLetterEquivFin`. -/
@[instance_reducible, expose] def extLetterFintype {α : Type u} [Fintype α] (m n : ℕ) :
    Fintype (ExtLetter α m n) :=
  Fintype.ofEquiv (α × Fin (2 ^ m) × Fin (2 ^ n)) (extLetterEquivFin α m n).symm

/-- Pair of `n × n` Boolean matrices representing reachability (`fst`) and reachability via an
accepting state (`snd`) in Büchi's transition-profile congruence. -/
abbrev BuchiProfile (n : ℕ) : Type :=
  (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool)

/-- Computable equivalence `BuchiProfile n ≃ Fin (2 ^ (n * n) * 2 ^ (n * n))`. -/
@[expose] def buchiProfileEquivFin (n : ℕ) :
    BuchiProfile n ≃ Fin (2 ^ (n * n) * 2 ^ (n * n)) :=
  let matEquiv : (Fin n → Fin n → Bool) ≃ Fin (2 ^ (n * n)) :=
    (Equiv.curry (Fin n) (Fin n) Bool).symm.trans
      ((Equiv.arrowCongr finProdFinEquiv (Equiv.refl Bool)).trans (BitString.equivFin (n * n)))
  (Equiv.prodCongr matEquiv matEquiv).trans finProdFinEquiv

end ComputableEncodings

namespace FinBuchi

variable {Symbol : Type u}

/-- Computable nonemptiness test for a `FinBuchi` over a finite alphabet `Symbol`, delegating
directly to `NA.Buchi.decideNonempty`. -/
@[expose] def isNonempty [Fintype Symbol] (A : FinBuchi Symbol) : Bool :=
  @NA.Buchi.decideNonempty (Fin A.numStates) Symbol _ _ _ A.toBuchi
    (fun s => inferInstanceAs (Decidable (A.start s = true)))
    (fun s => inferInstanceAs (Decidable (A.accept s = true)))
    (fun s a t => inferInstanceAs (Decidable (A.step s a t = true)))

/-- Soundness and completeness of `FinBuchi.isNonempty`. -/
theorem isNonempty_eq_true_iff [Fintype Symbol] (A : FinBuchi Symbol) :
    A.isNonempty = true ↔ (language A.toBuchi).toSet.Nonempty :=
  @NA.Buchi.decideNonempty_eq_true_iff (Fin A.numStates) Symbol _ _ _ A.toBuchi
    (fun s => inferInstanceAs (Decidable (A.start s = true)))
    (fun s => inferInstanceAs (Decidable (A.accept s = true)))
    (fun s a t => inferInstanceAs (Decidable (A.step s a t = true)))

/-- Computable disjoint union of two `FinBuchi` automata. -/
@[expose] def union (A B : FinBuchi Symbol) : FinBuchi Symbol where
  numStates := A.numStates + B.numStates
  start s := match finSumFinEquiv.symm s with
    | .inl s₁ => A.start s₁
    | .inr s₂ => B.start s₂
  accept s := match finSumFinEquiv.symm s with
    | .inl s₁ => A.accept s₁
    | .inr s₂ => B.accept s₂
  step s a t := match finSumFinEquiv.symm s, finSumFinEquiv.symm t with
    | .inl s₁, .inl t₁ => A.step s₁ a t₁
    | .inr s₂, .inr t₂ => B.step s₂ a t₂
    | _, _ => false

private theorem mem_language_of_embed {A B : FinBuchi Symbol}
    (f : Fin A.numStates → Fin B.numStates) (h0 : ∀ s, B.start (f s) = A.start s)
    (ht : ∀ s a t, B.step (f s) a (f t) = A.step s a t) (ha : ∀ s, B.accept (f s) = A.accept s)
    {w : ωSequence Symbol} (hw : w ∈ language A.toBuchi) : w ∈ language B.toBuchi := by
  obtain ⟨ss, hinit, htr, hinf⟩ := (mem_toBuchi_language A).1 hw
  exact (mem_toBuchi_language B).2 ⟨ss.map f, by simpa [h0] using hinit,
    fun k => by simpa [ht] using htr k, hinf.mono fun k hk => by simpa [ha] using hk⟩

private theorem mem_left_of_union_run {A B : FinBuchi Symbol} {w : ωSequence Symbol}
    {ss : ωSequence (Fin (A.numStates + B.numStates))}
    (hinit : (A.union B).start (ss 0) = true)
    (htr : ∀ k, (A.union B).step (ss k) (w k) (ss (k + 1)) = true)
    (hinf : ∃ᶠ k in Filter.atTop, (A.union B).accept (ss k) = true)
    {s₀ : Fin A.numStates} (h0 : finSumFinEquiv.symm (ss 0) = .inl s₀) :
    w ∈ language A.toBuchi := by
  have hleft (k : ℕ) : ∃ s, finSumFinEquiv.symm (ss k) = .inl s := by
    induction k with
    | zero => exact ⟨s₀, h0⟩
    | succ k ih =>
      obtain ⟨sk, hsk⟩ := ih
      have hstep := htr k
      dsimp only [union] at hstep
      rw [hsk] at hstep
      cases hk1 : finSumFinEquiv.symm (ss (k + 1)) with
      | inl tk => exact ⟨tk, rfl⟩
      | inr _ => simp [hk1] at hstep
  choose ss₁ hss₁ using hleft
  exact (mem_toBuchi_language A).2 ⟨⟨ss₁⟩, by simpa [union, hss₁ 0] using hinit,
    fun k => by simpa [union, hss₁ k, hss₁ (k + 1)] using htr k,
    hinf.mono fun k hk => by simpa [union, hss₁ k] using hk⟩

/-- `A.union B` accepts the union of the ω-languages of `A` and `B`. -/
theorem union_language_eq (A B : FinBuchi Symbol) :
    language (A.union B).toBuchi = language A.toBuchi ⊔ language B.toBuchi := by
  refine ωLanguage.mem_ext fun w => ?_
  rw [ωLanguage.mem_sup]
  refine ⟨fun hw => ?_, fun h => h.elim
    (mem_language_of_embed (fun s => finSumFinEquiv (.inl s))
      (fun _ => by simp [union]) (fun _ _ _ => by simp [union]) (fun _ => by simp [union]))
    (mem_language_of_embed (fun s => finSumFinEquiv (.inr s))
      (fun _ => by simp [union]) (fun _ _ _ => by simp [union]) (fun _ => by simp [union]))⟩
  obtain ⟨ss₀, hinit, htr, hinf⟩ := (mem_toBuchi_language (A.union B)).1 hw
  let ss : ωSequence (Fin (A.numStates + B.numStates)) := ⟨fun k => ss₀ k⟩
  cases h0 : finSumFinEquiv.symm (ss 0) with
  | inl s₀ => exact Or.inl (mem_left_of_union_run hinit htr hinf h0)
  | inr s₀ =>
    let sw : Fin (A.numStates + B.numStates) → Fin (B.numStates + A.numStates) :=
      fun s => finSumFinEquiv (Sum.swap (finSumFinEquiv.symm s))
    have hsw (s) : (B.union A).start (sw s) = (A.union B).start s ∧
        (B.union A).accept (sw s) = (A.union B).accept s ∧
        ∀ a t, (B.union A).step (sw s) a (sw t) = (A.union B).step s a t := by
      simp only [union, sw, Equiv.symm_apply_apply]
      exact ⟨by cases finSumFinEquiv.symm s <;> rfl, by cases finSumFinEquiv.symm s <;> rfl,
        fun _ t => by cases finSumFinEquiv.symm s <;> cases finSumFinEquiv.symm t <;> rfl⟩
    exact Or.inr (mem_left_of_union_run (ss := ss.map sw)
      ((hsw (ss 0)).1.trans hinit)
      (fun k => ((hsw (ss k)).2.2 (w k) (ss (k + 1))).trans (htr k))
      (hinf.mono fun k hk => (hsw (ss k)).2.1.trans hk)
      (s₀ := s₀) (by simp [ωSequence.get_map, sw, h0]))

/-- Computable 2-flag product intersection of two `FinBuchi` automata. -/
@[expose] def inter (A B : FinBuchi Symbol) : FinBuchi Symbol :=
  let eqv : (Fin A.numStates × Fin B.numStates) × Bool ≃
      Fin ((A.numStates * B.numStates) * 2) :=
    (Equiv.prodCongr finProdFinEquiv finTwoEquiv.symm).trans finProdFinEquiv
  { numStates := (A.numStates * B.numStates) * 2
    start s :=
      let ((s₁, s₂), flag) := eqv.symm s
      A.start s₁ && B.start s₂ && !flag
    accept s :=
      let ((s₁, _), flag) := eqv.symm s
      !flag && A.accept s₁
    step s a t :=
      let ((s₁, s₂), flag) := eqv.symm s
      let ((t₁, t₂), flag') := eqv.symm t
      let nextFlag := if flag then !B.accept s₂ else A.accept s₁
      A.step s₁ a t₁ && B.step s₂ a t₂ && (flag' == nextFlag) }

private abbrev interEquiv (m n : ℕ) : (Fin m × Fin n) × Bool ≃ Fin (m * n * 2) :=
  (Equiv.prodCongr finProdFinEquiv finTwoEquiv.symm).trans finProdFinEquiv

private theorem inter_mem_of_run (A B : FinBuchi Symbol) {w : ωSequence Symbol}
    (hw : w ∈ language (A.inter B).toBuchi) :
    w ∈ language A.toBuchi ∧ w ∈ language B.toBuchi := by
  classical
  obtain ⟨ss, hinit, htr, hinf⟩ := (mem_toBuchi_language (A.inter B)).1 hw
  let s₁ : ωSequence (Fin A.numStates) := ⟨fun k => ((interEquiv _ _).symm (ss k)).1.1⟩
  let s₂ : ωSequence (Fin B.numStates) := ⟨fun k => ((interEquiv _ _).symm (ss k)).1.2⟩
  let fl : ℕ → Bool := fun k => ((interEquiv _ _).symm (ss k)).2
  dsimp only [inter] at hinit htr hinf
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hinit htr hinf
  refine ⟨(mem_toBuchi_language A).2 ⟨s₁, hinit.1.1, fun k => (htr k).1.1,
      hinf.mono fun _ hk => hk.2⟩,
    (mem_toBuchi_language B).2 ⟨s₂, hinit.1.2, fun k => (htr k).1.2,
      Filter.frequently_atTop.2 fun N => ?_⟩⟩
  obtain ⟨k₁, hk₁, hfl₁, hacc₁⟩ := Filter.frequently_atTop.1 hinf N
  have hfl_next : fl (k₁ + 1) = true := by
    have h : fl (k₁ + 1) = if fl k₁ then !B.accept (s₂ k₁) else A.accept (s₁ k₁) := (htr k₁).2
    rw [show fl k₁ = false from hfl₁, show A.accept (s₁ k₁) = true from hacc₁] at h
    simpa only [Bool.false_eq_true, ↓reduceIte] using h
  obtain ⟨k₂, hk₂, hfl₂, -⟩ := Filter.frequently_atTop.1 hinf (k₁ + 1)
  obtain ⟨d, -, hd1, hne⟩ := exists_succ_find_eq (f := fun d => fl (k₁ + 1 + d)) (s := false)
    (by simp [hfl_next]) ⟨k₂ - (k₁ + 1), by rwa [Nat.add_sub_of_le hk₂]⟩
  have hstep := (htr (k₁ + 1 + d)).2
  change fl (k₁ + 1 + d + 1) =
    (if fl (k₁ + 1 + d) then !B.accept (s₂ (k₁ + 1 + d)) else A.accept (s₁ (k₁ + 1 + d))) at hstep
  rw [Bool.eq_true_of_not_eq_false (hne d le_rfl),
    show k₁ + 1 + d + 1 = k₁ + 1 + (d + 1) by omega, hd1] at hstep
  exact ⟨k₁ + 1 + d, by omega, by simpa using hstep.symm⟩

private theorem inter_flag_frequently_accept (p q : ℕ → Bool)
    (hp : ∃ᶠ k in Filter.atTop, p k = true) (hq : ∃ᶠ k in Filter.atTop, q k = true) :
    let fl : ℕ → Bool := Nat.rec false fun k prev => if prev then !q k else p k
    ∃ᶠ k in Filter.atTop, fl k = false ∧ p k = true := by
  classical
  intro fl
  have hflS (k : ℕ) : fl (k + 1) = if fl k then !q k else p k := rfl
  refine Filter.frequently_atTop.2 fun N => ?_
  obtain ⟨j, hj, hqj⟩ := Filter.frequently_atTop.1 hq N
  obtain ⟨m, hm, hm_f⟩ : ∃ m ≥ N, fl m = false := by
    cases hfj : fl j
    · exact ⟨j, hj, hfj⟩
    · exact ⟨j + 1, by omega, by grind⟩
  obtain ⟨r, hr, hpr⟩ := Filter.frequently_atTop.1 hp m
  have hex : ∃ d, p (m + d) = true := ⟨r - m, by rwa [Nat.add_sub_of_le hr]⟩
  have hd_fl (j : ℕ) (hj : j ≤ Nat.find hex) : fl (m + j) = false := by
    induction j with
    | zero => simpa using hm_f
    | succ j ih =>
      have := ih (by omega)
      have := Bool.eq_false_iff.2 (Nat.find_min hex (show j < Nat.find hex by omega))
      grind
  exact ⟨m + Nat.find hex, by omega, hd_fl _ le_rfl, Nat.find_spec hex⟩

private theorem inter_run_of_mem (A B : FinBuchi Symbol) {w : ωSequence Symbol}
    (hw : w ∈ language A.toBuchi ∧ w ∈ language B.toBuchi) :
    w ∈ language (A.inter B).toBuchi := by
  obtain ⟨s₁, hinit₁, htr₁, hinf₁⟩ := (mem_toBuchi_language A).1 hw.1
  obtain ⟨s₂, hinit₂, htr₂, hinf₂⟩ := (mem_toBuchi_language B).1 hw.2
  let fl : ℕ → Bool :=
    Nat.rec false fun k prev => if prev then !B.accept (s₂ k) else A.accept (s₁ k)
  let f (k : ℕ) := interEquiv A.numStates B.numStates ((s₁ k, s₂ k), fl k)
  let p (k : ℕ) := (interEquiv A.numStates B.numStates).symm (f k)
  have hf (k : ℕ) : p k = ((s₁ k, s₂ k), fl k) := (interEquiv _ _).symm_apply_apply _
  refine (mem_toBuchi_language (A.inter B)).2 ⟨⟨f⟩, ?_, fun k => ?_,
    (inter_flag_frequently_accept (fun k => A.accept (s₁ k)) (fun k => B.accept (s₂ k))
      hinf₁ hinf₂).mono fun k ⟨hfl, hacc⟩ => ?_⟩
  · change (A.start (p 0).1.1 && B.start (p 0).1.2 && !(p 0).2) = true
    simp [hf 0, fl, hinit₁, hinit₂]
  · change (A.step (p k).1.1 (w k) (p (k + 1)).1.1 && B.step (p k).1.2 (w k) (p (k + 1)).1.2 &&
      ((p (k + 1)).2 == if (p k).2 then !B.accept (p k).1.2 else A.accept (p k).1.1)) = true
    simp [hf k, hf (k + 1), fl, htr₁ k, htr₂ k]
  · change (!(p k).2 && A.accept (p k).1.1) = true
    simp [hf k, fl, hfl, hacc]

/-- `A.inter B` accepts the intersection of the ω-languages of `A` and `B`. -/
theorem inter_language_eq (A B : FinBuchi Symbol) :
    language (A.inter B).toBuchi = language A.toBuchi ⊓ language B.toBuchi :=
  ωLanguage.mem_ext fun _ => ⟨inter_mem_of_run A B, inter_run_of_mem A B⟩

private theorem language_eq_map_of_step {Symbol' : Type u} (A : FinBuchi Symbol)
    (step' : Fin A.numStates → Symbol' → Fin A.numStates → Bool) (f : Symbol → Symbol')
    (htr : ∀ s b t, step' s b t = true ↔ ∃ a, f a = b ∧ A.step s a t = true) :
    language (FinBuchi.mk A.numStates A.start A.accept step').toBuchi =
      (language A.toBuchi).map f := by
  rw [← NA.Buchi.map_language_eq f A.toBuchi]
  refine ωLanguage.mem_ext fun w => ?_
  simp only [mem_language, Accepts, NA.Buchi.map, toBuchi_Tr, mem_toBuchi_accept]
  exact exists_congr fun _ =>
    and_congr ⟨fun ⟨h0, ht⟩ => ⟨h0, fun k => (htr _ _ _).1 (ht k)⟩,
      fun ⟨h0, ht⟩ => ⟨h0, fun k => (htr _ _ _).2 (ht k)⟩⟩ Iff.rfl

private theorem language_eq_map_of_boolLift {Symbol' : Type u} (A : FinBuchi Symbol)
    (f : Symbol → Symbol') (lift : Symbol' → Bool → Symbol) (bitOf : Symbol → Bool)
    (hlift : ∀ b bit, f (lift b bit) = b) (hret : ∀ a, lift (f a) (bitOf a) = a) :
    language (FinBuchi.mk A.numStates A.start A.accept
      (fun s b t => A.step s (lift b false) t || A.step s (lift b true) t)).toBuchi =
      (language A.toBuchi).map f := by
  refine language_eq_map_of_step A _ f fun s b t => ⟨?_, ?_⟩
  · rw [Bool.or_eq_true]
    rintro (h | h) <;> exact ⟨_, hlift _ _, h⟩
  · rintro ⟨a, rfl, ha⟩
    rw [Bool.or_eq_true]
    cases hb : bitOf a
    · exact Or.inl (by simpa [← hb, hret] using ha)
    · exact Or.inr (by simpa [← hb, hret] using ha)

/-- Computable `O(2)` projection forgetting the last first-order variable bit. -/
@[expose] def projVar {α : Type u} {m n : ℕ} (A : FinBuchi (ExtLetter α (m + 1) n)) :
    FinBuchi (ExtLetter α m n) where
  numStates := A.numStates
  start := A.start
  accept := A.accept
  step s e t :=
    A.step s ⟨e.letter, Fin.snoc e.vars false, e.sets⟩ t ||
    A.step s ⟨e.letter, Fin.snoc e.vars true, e.sets⟩ t

private theorem projVar_language_eq {α : Type u} {m n : ℕ}
    (A : FinBuchi (ExtLetter α (m + 1) n)) :
    language A.projVar.toBuchi = (language A.toBuchi).map ExtLetter.dropVar :=
  language_eq_map_of_boolLift A ExtLetter.dropVar
    (fun e bit => ⟨e.letter, Fin.snoc e.vars bit, e.sets⟩) (fun a => a.vars (Fin.last m))
    (fun ⟨_, _, _⟩ _ => by simp [ExtLetter.dropVar, Fin.init_snoc])
    (fun ⟨_, _, _⟩ => by simp [ExtLetter.dropVar, Fin.snoc_init_self])

/-- Computable `O(2)` projection forgetting the last monadic set variable bit. -/
@[expose] def projSet {α : Type u} {m n : ℕ} (A : FinBuchi (ExtLetter α m (n + 1))) :
    FinBuchi (ExtLetter α m n) where
  numStates := A.numStates
  start := A.start
  accept := A.accept
  step s e t :=
    A.step s ⟨e.letter, e.vars, Fin.snoc e.sets false⟩ t ||
    A.step s ⟨e.letter, e.vars, Fin.snoc e.sets true⟩ t

private theorem projSet_language_eq {α : Type u} {m n : ℕ}
    (A : FinBuchi (ExtLetter α m (n + 1))) :
    language A.projSet.toBuchi = (language A.toBuchi).map ExtLetter.dropSet :=
  language_eq_map_of_boolLift A ExtLetter.dropSet
    (fun e bit => ⟨e.letter, e.vars, Fin.snoc e.sets bit⟩) (fun a => a.sets (Fin.last n))
    (fun ⟨_, _, _⟩ _ => by simp [ExtLetter.dropSet, Fin.init_snoc])
    (fun ⟨_, _, _⟩ => by simp [ExtLetter.dropSet, Fin.snoc_init_self])

/-- Computable `O(1)` stripping of empty variable tuples from `ExtLetter α 0 0` to `α`. -/
@[expose] def unext {α : Type u} (A : FinBuchi (ExtLetter α 0 0)) : FinBuchi α where
  numStates := A.numStates
  start := A.start
  accept := A.accept
  step s a t := A.step s ⟨a, Fin.elim0, Fin.elim0⟩ t

private theorem unext_language_eq {α : Type u} (A : FinBuchi (ExtLetter α 0 0)) :
    language A.unext.toBuchi = (language A.toBuchi).map ExtLetter.letter :=
  language_eq_map_of_step A _ ExtLetter.letter fun s a t =>
    ⟨fun h => ⟨⟨a, Fin.elim0, Fin.elim0⟩, rfl, h⟩,
     fun ⟨⟨_, vs, ss⟩, rfl, he⟩ => by rwa [Subsingleton.elim vs Fin.elim0,
       Subsingleton.elim ss Fin.elim0] at he⟩

/-! #### Computable Büchi complementation via transition-matrix congruence and infinite Ramsey -/

/-- Identity Büchi transition profile (empty word `[]`). -/
@[expose] def profOne (A : FinBuchi Symbol) : BuchiProfile A.numStates :=
  (fun s t => decide (s = t), fun s t => decide (s = t ∧ A.accept s = true))

/-- Single-letter Büchi transition profile (`[a]`). -/
@[expose] def profChar (A : FinBuchi Symbol) (a : Symbol) : BuchiProfile A.numStates :=
  (fun s t => A.step s a t, fun s t => A.step s a t && (A.accept s || A.accept t))

/-- Composition of two Büchi transition profiles. -/
@[expose] def profMul {n : ℕ} (P Q : BuchiProfile n) : BuchiProfile n :=
  (fun s t => decide (∃ r : Fin n, P.1 s r = true ∧ Q.1 r t = true),
   fun s t => decide (∃ r : Fin n,
     (P.2 s r = true ∧ Q.1 r t = true) ∨ (P.1 s r = true ∧ Q.2 r t = true)))

private def evalProfile (A : FinBuchi Symbol) (u : List Symbol) : BuchiProfile A.numStates :=
  u.foldl (fun P a => profMul P (A.profChar a)) A.profOne

private theorem evalProfile_append_singleton (A : FinBuchi Symbol) (u : List Symbol) (a : Symbol) :
    A.evalProfile (u ++ [a]) = profMul (A.evalProfile u) (A.profChar a) :=
  List.foldl_append ..

private theorem profChar_spec (A : FinBuchi Symbol) (a : Symbol) :
    (∀ s t, (A.profChar a).1 s t = true ↔ [a] ∈ A.toBuchi.pairLang s t) ∧
    (∀ s t, (A.profChar a).2 s t = true ↔
      [a] ∈ A.toBuchi.pairViaLang A.toBuchi.accept s t) := by
  refine ⟨fun s t => by simp [profChar, LTS.mem_pairLang, LTS.MTr.cons_iff, LTS.MTr.nil_iff],
    fun s t => ?_⟩
  simp only [profChar, Bool.and_eq_true, Bool.or_eq_true, LTS.mem_pairViaLang]
  refine ⟨?_, ?_⟩
  · rintro ⟨hst, hs | ht⟩
    · exact ⟨s, hs, [], [a], .refl, .stepL hst .refl, rfl⟩
    · exact ⟨t, ht, [a], [], .stepL hst .refl, .refl, by simp⟩
  · rintro ⟨r, hr, u₁, u₂, h₁, h₂, heq⟩
    rcases (show (u₁ = [] ∧ u₂ = [a]) ∨ (u₁ = [a] ∧ u₂ = []) by cases u₁ <;> simp_all) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [LTS.MTr.nil_iff, LTS.MTr.cons_iff, exists_eq_right, toBuchi_Tr] at h₁ h₂ <;>
      grind

private theorem profMul_char_spec (A : FinBuchi Symbol) {P : BuchiProfile A.numStates}
    {v : List Symbol}
    (hP1 : ∀ s t, P.1 s t = true ↔ v ∈ A.toBuchi.pairLang s t)
    (hP2 : ∀ s t, P.2 s t = true ↔ v ∈ A.toBuchi.pairViaLang A.toBuchi.accept s t) (a : Symbol) :
    (∀ s t, (profMul P (A.profChar a)).1 s t = true ↔ v ++ [a] ∈ A.toBuchi.pairLang s t) ∧
    (∀ s t, (profMul P (A.profChar a)).2 s t = true ↔
      v ++ [a] ∈ A.toBuchi.pairViaLang A.toBuchi.accept s t) := by
  have ⟨hchar1, hchar2⟩ := A.profChar_spec a
  refine ⟨fun s t => by
    simp only [profMul, decide_eq_true_eq, hP1, hchar1]
    exact ⟨fun ⟨_, h1, h2⟩ => LTS.pairLang_append h1 h2, LTS.pairLang_split⟩,
    fun s t => by
      simp only [profMul, decide_eq_true_eq, hP1, hP2, hchar1, hchar2]
      exact ⟨fun ⟨_, h⟩ => h.elim (fun ⟨h1, h2⟩ => LTS.pairViaLang_append_pairLang h1 h2)
        (fun ⟨h1, h2⟩ => LTS.pairLang_append_pairViaLang h1 h2), LTS.pairViaLang_split⟩⟩

private theorem evalProfile_spec (A : FinBuchi Symbol) (u : List Symbol) :
    (∀ s t, (A.evalProfile u).1 s t = true ↔ u ∈ A.toBuchi.pairLang s t) ∧
    (∀ s t, (A.evalProfile u).2 s t = true ↔ u ∈ A.toBuchi.pairViaLang A.toBuchi.accept s t) := by
  induction u using List.reverseRecOn with
  | nil =>
    refine ⟨fun s t => by simp [evalProfile, profOne, LTS.mem_pairLang, LTS.MTr.nil_iff],
      fun s t => ?_⟩
    simp only [evalProfile, List.foldl_nil, profOne, decide_eq_true_eq, LTS.mem_pairViaLang,
      List.append_eq_nil_iff]
    exact ⟨fun ⟨h, hs⟩ => h ▸ ⟨s, hs, [], [], .refl, .refl, rfl, rfl⟩,
      fun ⟨r, hr, _, _, h₁, h₂, rfl, rfl⟩ => by
        simp only [LTS.MTr.nil_iff] at h₁ h₂
        grind⟩
  | append_singleton u a ih =>
    exact evalProfile_append_singleton A u a ▸ A.profMul_char_spec ih.1 ih.2 a

private theorem evalProfile_eq_iff_buchiCongruence (A : FinBuchi Symbol) (u v : List Symbol) :
    A.evalProfile u = A.evalProfile v ↔ A.toBuchi.BuchiCongruence.eq u v := by
  have ⟨hu1, hu2⟩ := A.evalProfile_spec u
  have ⟨hv1, hv2⟩ := A.evalProfile_spec v
  exact ⟨fun h s t => by simp [← hu1, ← hu2, ← hv1, ← hv2, h],
    fun h => Prod.ext
      (funext₂ fun s t => Bool.eq_iff_iff.2 ((hu1 s t).trans ((h s t).1.trans (hv1 s t).symm)))
      (funext₂ fun s t => Bool.eq_iff_iff.2 ((hu2 s t).trans ((h s t).2.trans (hv2 s t).symm)))⟩

/-- State-encoding equivalence for `FinBuchi.profileClass`. -/
@[expose] def profileClassStateEquiv (n : ℕ) :
    BuchiProfile n ⊕ (BuchiProfile n × Bool) ≃
      Fin (2 ^ (n * n) * 2 ^ (n * n) + 2 ^ (n * n) * 2 ^ (n * n) * 2) :=
  let eqP := buchiProfileEquivFin n
  (Equiv.sumCongr eqP ((Equiv.prodCongr eqP finTwoEquiv.symm).trans finProdFinEquiv)).trans
    finSumFinEquiv

/-- Computable `FinBuchi` accepting `L_P * (L_Q - 1)^ω`, where `L_R = {u | A.evalProfile u = R}`.
States encode `BuchiProfile n ⊕ (BuchiProfile n × Bool)`: left states accumulate the prefix `u`,
right states accumulate nonempty blocks `v` with `evalProfile v = Q`, and the unique accepting
state `inr (profOne, true)` is visited precisely at block boundaries. -/
@[expose] def profileClass (A : FinBuchi Symbol) (P Q : BuchiProfile A.numStates) :
    FinBuchi Symbol :=
  let eqv := profileClassStateEquiv A.numStates
  { numStates :=
      2 ^ (A.numStates * A.numStates) * 2 ^ (A.numStates * A.numStates) +
      2 ^ (A.numStates * A.numStates) * 2 ^ (A.numStates * A.numStates) * 2
    start s := match eqv.symm s with
      | .inl R => decide (R = A.profOne)
      | .inr (R, b) => decide (P = A.profOne ∧ R = A.profOne ∧ b = true)
    accept s := match eqv.symm s with
      | .inr (R, b) => decide (R = A.profOne ∧ b = true)
      | .inl _ => false
    step s a t :=
      match eqv.symm s, eqv.symm t with
      | .inl R, .inl R' => decide (R' = profMul R (A.profChar a))
      | .inl R, .inr (R', b') =>
        decide (profMul R (A.profChar a) = P ∧ R' = A.profOne ∧ b' = true)
      | .inr (R, _), .inr (R', b') =>
        let next := profMul R (A.profChar a)
        decide ((R' = next ∧ b' = false) ∨ (next = Q ∧ R' = A.profOne ∧ b' = true))
      | .inr _, .inl _ => false }

private abbrev profileClassNumStates (n : ℕ) : ℕ :=
  2 ^ (n * n) * 2 ^ (n * n) + 2 ^ (n * n) * 2 ^ (n * n) * 2

section ProfileClass

variable (A : FinBuchi Symbol) (P Q : BuchiProfile A.numStates)

private theorem profileClass_accept_iff (s : Fin (profileClassNumStates A.numStates)) :
    (A.profileClass P Q).accept s = true ↔
      (profileClassStateEquiv A.numStates).symm s = .inr (A.profOne, true) := by
  dsimp only [profileClass]
  rcases (profileClassStateEquiv A.numStates).symm s with _ | ⟨R, b⟩ <;> simp

private theorem profileClass_start_iff (s : Fin (profileClassNumStates A.numStates)) :
    (A.profileClass P Q).start s = true ↔
      (profileClassStateEquiv A.numStates).symm s = .inl A.profOne ∨
      (P = A.profOne ∧ (profileClassStateEquiv A.numStates).symm s = .inr (A.profOne, true)) := by
  dsimp only [profileClass]
  rcases (profileClassStateEquiv A.numStates).symm s with R | ⟨R, b⟩ <;> simp

private theorem profileClass_step_inl {s t : Fin (profileClassNumStates A.numStates)}
    {a : Symbol} {R : BuchiProfile A.numStates}
    (hs : (profileClassStateEquiv A.numStates).symm s = .inl R) :
    (A.profileClass P Q).step s a t = true ↔
      (profileClassStateEquiv A.numStates).symm t = .inl (profMul R (A.profChar a)) ∨
      (profMul R (A.profChar a) = P ∧
        (profileClassStateEquiv A.numStates).symm t = .inr (A.profOne, true)) := by
  dsimp only [profileClass]
  rw [hs]
  rcases (profileClassStateEquiv A.numStates).symm t with R' | ⟨R', b'⟩
  · simp [eq_comm]
  · simp

private theorem profileClass_step_inr {s t : Fin (profileClassNumStates A.numStates)}
    {a : Symbol} {R : BuchiProfile A.numStates} {b : Bool}
    (hs : (profileClassStateEquiv A.numStates).symm s = .inr (R, b)) :
    (A.profileClass P Q).step s a t = true ↔
      (profileClassStateEquiv A.numStates).symm t = .inr (profMul R (A.profChar a), false) ∨
      (profMul R (A.profChar a) = Q ∧
        (profileClassStateEquiv A.numStates).symm t = .inr (A.profOne, true)) := by
  dsimp only [profileClass]
  rw [hs]
  rcases (profileClassStateEquiv A.numStates).symm t with _ | ⟨R', b'⟩ <;> simp

private theorem profileClass_prefix_eval {w : ωSequence Symbol}
    {ss : ωSequence (Fin (profileClassNumStates A.numStates))}
    (hinit : (A.profileClass P Q).start (ss 0) = true)
    (htr : ∀ k, (A.profileClass P Q).step (ss k) (w k) (ss (k + 1)) = true) {k₀ : ℕ}
    (hk₀ : (profileClassStateEquiv A.numStates).symm (ss k₀) = .inr (A.profOne, true))
    (hmin : ∀ i < k₀, (profileClassStateEquiv A.numStates).symm (ss i) ≠ .inr (A.profOne, true)) :
    A.evalProfile (w.take k₀) = P := by
  have hpre (i : ℕ) (hi : i < k₀) :
      (profileClassStateEquiv A.numStates).symm (ss i) = .inl (A.evalProfile (w.take i)) := by
    induction i with
    | zero =>
      rcases (profileClass_start_iff A P Q (ss 0)).1 hinit with h | ⟨_, h⟩
      · simpa [evalProfile, ωSequence.take] using h
      · exact absurd h (hmin 0 hi)
    | succ i ih =>
      rcases (profileClass_step_inl A P Q (ih (by omega))).1 (htr i) with h | ⟨_, h⟩
      · rwa [← evalProfile_append_singleton, ← ωSequence.take_succ'] at h
      · exact absurd h (hmin (i + 1) hi)
  cases k₀ with
  | zero =>
    rcases (profileClass_start_iff A P Q (ss 0)).1 hinit with h | ⟨hP, _⟩
    · simp [hk₀] at h
    · simpa [evalProfile, ωSequence.take] using hP.symm
  | succ i =>
    rcases (profileClass_step_inl A P Q (hpre i (Nat.lt_succ_self i))).1 (htr i) with h | ⟨hP, _⟩
    · simp [hk₀] at h
    · rw [ωSequence.take_succ', evalProfile_append_singleton, hP]

private theorem profileClass_next_visit {w : ωSequence Symbol}
    {ss : ωSequence (Fin (profileClassNumStates A.numStates))}
    (htr : ∀ k, (A.profileClass P Q).step (ss k) (w k) (ss (k + 1)) = true)
    (hinf' : ∃ᶠ k in Filter.atTop,
      (profileClassStateEquiv A.numStates).symm (ss k) = .inr (A.profOne, true))
    {a : ℕ} (hss_a : (profileClassStateEquiv A.numStates).symm (ss a) = .inr (A.profOne, true)) :
    ∃ b > a, (profileClassStateEquiv A.numStates).symm (ss b) = .inr (A.profOne, true) ∧
      A.evalProfile (w.extract a b) = Q := by
  obtain ⟨m, hm_ge, hm_acc⟩ := Filter.frequently_atTop.1 hinf' (a + 1)
  obtain ⟨b, hab, -, hss_b, hb_min⟩ := Nat.exists_least_between
    (P := fun b => (profileClassStateEquiv A.numStates).symm (ss b) = .inr (A.profOne, true))
    hm_ge hm_acc
  have hmid (d : ℕ) (hd : a + d < b) :
      (profileClassStateEquiv A.numStates).symm (ss (a + d)) =
        .inr (A.evalProfile (w.extract a (a + d)), decide (d = 0)) := by
    induction d with
    | zero => simpa [evalProfile, ωSequence.extract, ωSequence.take] using hss_a
    | succ d ih =>
      rcases (profileClass_step_inr A P Q (ih (by omega))).1 (htr (a + d)) with h | ⟨-, h⟩
      · rw [← Nat.add_assoc, ωSequence.extract_succ_right (Nat.le_add_right a d),
          evalProfile_append_singleton]
        simpa using h
      · exact absurd h (hb_min (a + d + 1) (by omega) (by omega))
  obtain ⟨d, hd_eq⟩ : ∃ d, b = a + d + 1 := ⟨b - a - 1, by omega⟩
  refine ⟨b, hab, hss_b, ?_⟩
  rcases (profileClass_step_inr A P Q (hmid d (by omega))).1 (htr (a + d)) with h | ⟨hQ, -⟩
  · simp [← hd_eq, hss_b] at h
  · rw [hd_eq, ωSequence.extract_succ_right (Nat.le_add_right a d),
      evalProfile_append_singleton, hQ]

private theorem profileClass_mem_of_run {w : ωSequence Symbol}
    (hw : w ∈ language (A.profileClass P Q).toBuchi) :
    ∃ k₀, A.evalProfile (w.take k₀) = P ∧
      ∃ g : ℕ → ℕ, StrictMono g ∧ g 0 = 0 ∧
        ∀ m, A.evalProfile ((w.drop k₀).extract (g m) (g (m + 1))) = Q := by
  classical
  obtain ⟨ss₀, hinit, htr, hinf⟩ := (mem_toBuchi_language (A.profileClass P Q)).1 hw
  let ss : ωSequence (Fin (profileClassNumStates A.numStates)) := ⟨fun k => ss₀ k⟩
  have hinf' := hinf.mono fun k => (profileClass_accept_iff A P Q (ss k)).1
  obtain ⟨m0, -, hm0⟩ := Filter.frequently_atTop.1 hinf' 0
  have hex0 : ∃ n, (profileClassStateEquiv A.numStates).symm (ss n) = .inr (A.profOne, true) :=
    ⟨m0, hm0⟩
  let k₀ := Nat.find hex0
  let Acc := {a : ℕ // k₀ ≤ a ∧
    (profileClassStateEquiv A.numStates).symm (ss a) = .inr (A.profOne, true)}
  let next (p : Acc) := profileClass_next_visit A P Q htr hinf' p.property.2
  let gSub : ℕ → Acc := Nat.rec ⟨k₀, le_rfl, Nat.find_spec hex0⟩ fun _ p =>
    ⟨Classical.choose (next p), le_trans p.property.1 (le_of_lt (Classical.choose_spec (next p)).1),
      (Classical.choose_spec (next p)).2.1⟩
  refine ⟨k₀,
    profileClass_prefix_eval A P Q hinit htr (Nat.find_spec hex0) fun _ => Nat.find_min hex0,
    fun m => (gSub m).val - k₀, strictMono_nat_of_lt_succ fun m =>
      Nat.sub_lt_sub_right (gSub m).property.1 (Classical.choose_spec (next (gSub m))).1,
    by simp [gSub], fun m => ?_⟩
  rw [ωSequence.extract_drop, Nat.add_sub_of_le (gSub m).property.1,
    Nat.add_sub_of_le (gSub (m + 1)).property.1]
  exact (Classical.choose_spec (next (gSub m))).2.2

private theorem strictMono_block_index {k₀ : ℕ} {g : ℕ → ℕ} (hg_mono : StrictMono g)
    (hg0 : g 0 = 0) :
    ∃ idx : ℕ → ℕ,
      (∀ n, k₀ ≤ n → k₀ + g (idx n) ≤ n ∧ n < k₀ + g (idx n + 1)) ∧
      (∀ n, k₀ ≤ n → n + 1 = k₀ + g (idx n + 1) → idx (n + 1) = idx n + 1) ∧
      (∀ n, k₀ ≤ n → n + 1 ≠ k₀ + g (idx n + 1) → idx (n + 1) = idx n) ∧
      (∀ N, g (idx (k₀ + g N)) = g N) := by
  classical
  have hgt (n : ℕ) : ∃ m, n < k₀ + g m :=
    ⟨n - k₀ + 1, Nat.lt_of_lt_of_le (by omega)
      (Nat.add_le_add_left (show n - k₀ + 1 ≤ g (n - k₀ + 1) from hg_mono.id_le _) k₀)⟩
  let idx (n : ℕ) : ℕ := if k₀ ≤ n then Nat.find (hgt n) - 1 else 0
  have hspec (n : ℕ) (hn : k₀ ≤ n) : k₀ + g (idx n) ≤ n ∧ n < k₀ + g (idx n + 1) := by
    let r := Nat.find (hgt n)
    have hr_gt : n < k₀ + g r := Nat.find_spec (hgt n)
    have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 => by grind
    have hr_min : ¬ n < k₀ + g (r - 1) := Nat.find_min (hgt n) (by omega)
    rw [show idx n = r - 1 by simp [idx, hn, r]]
    exact ⟨by omega, by rwa [Nat.sub_add_cancel hr_pos]⟩
  have huniq (n m : ℕ) (hn : k₀ ≤ n) (hm1 : k₀ + g m ≤ n) (hm2 : n < k₀ + g (m + 1)) :
      idx n = m := by
    obtain ⟨h1, h2⟩ := hspec n hn
    exact le_antisymm (Nat.lt_add_one_iff.1 (hg_mono.lt_iff_lt.1 (by omega)))
      (Nat.lt_add_one_iff.1 (hg_mono.lt_iff_lt.1 (by omega)))
  refine ⟨idx, hspec, fun n hn hbd => huniq (n + 1) (idx n + 1) (by omega) (by omega)
      (lt_of_eq_of_lt hbd (Nat.add_lt_add_left (hg_mono (Nat.lt_add_one _)) k₀)),
    fun n hn hbd =>
      let ⟨_, _⟩ := hspec n hn
      huniq (n + 1) (idx n) (by omega) (by omega) (by omega),
    fun N => congrArg g (huniq (k₀ + g N) N (Nat.le_add_right _ _) le_rfl
      (Nat.add_lt_add_left (hg_mono (Nat.lt_add_one N)) k₀))⟩

private def profileClassStateOf (w : ωSequence Symbol) (k₀ : ℕ) (g idx : ℕ → ℕ) (m : ℕ) :
    BuchiProfile A.numStates ⊕ (BuchiProfile A.numStates × Bool) :=
  if k₀ ≤ m then
    let a := k₀ + g (idx m)
    .inr (A.evalProfile (w.extract a m), decide (m = a))
  else .inl (A.evalProfile (w.take m))

private theorem profileClass_run_step {w : ωSequence Symbol} {k₀ : ℕ}
    (hu_eq : A.evalProfile (w.take k₀) = P) {g idx : ℕ → ℕ}
    (hg_eval : ∀ m, A.evalProfile ((w.drop k₀).extract (g m) (g (m + 1))) = Q)
    (hidx_spec : ∀ n, k₀ ≤ n → k₀ + g (idx n) ≤ n ∧ n < k₀ + g (idx n + 1))
    (hidx_step : ∀ n, k₀ ≤ n → n + 1 = k₀ + g (idx n + 1) → idx (n + 1) = idx n + 1)
    (hidx_stay : ∀ n, k₀ ≤ n → n + 1 ≠ k₀ + g (idx n + 1) → idx (n + 1) = idx n)
    (n : ℕ) :
    (A.profileClass P Q).step
      ((profileClassStateEquiv A.numStates) (A.profileClassStateOf w k₀ g idx n)) (w n)
      ((profileClassStateEquiv A.numStates) (A.profileClassStateOf w k₀ g idx (n + 1))) = true := by
  dsimp only [profileClass]
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  by_cases hn : k₀ ≤ n
  · have hn1 : k₀ ≤ n + 1 := by omega
    obtain ⟨ha1, _⟩ := hidx_spec n hn
    simp only [profileClassStateOf, hn, hn1, ↓reduceIte, decide_eq_true_eq]
    by_cases hbd : n + 1 = k₀ + g (idx n + 1)
    · refine Or.inr ⟨?_, by simp [hidx_step n hn hbd, ← hbd, ωSequence.extract, evalProfile],
        by simp [hidx_step n hn hbd, ← hbd]⟩
      rw [← evalProfile_append_singleton, ← ωSequence.extract_succ_right ha1, hbd,
        ← ωSequence.extract_drop]
      exact hg_eval (idx n)
    · rw [hidx_stay n hn hbd, ωSequence.extract_succ_right ha1, evalProfile_append_singleton]
      exact Or.inl ⟨rfl, decide_eq_false (by omega)⟩
  · by_cases hn1 : k₀ ≤ n + 1
    · have heq : n + 1 = k₀ := by omega
      have hidx_k0 : g (idx (n + 1)) = 0 :=
        Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left (a := k₀)
          (by simpa [heq] using (hidx_spec (n + 1) hn1).1))
      simp only [profileClassStateOf, hn, hn1, ↓reduceIte, decide_eq_true_eq]
      exact ⟨by rw [← evalProfile_append_singleton, ← ωSequence.take_succ', heq, hu_eq],
        by simp [heq, ωSequence.extract, evalProfile], by rw [hidx_k0, add_zero, heq]⟩
    · simp only [profileClassStateOf, hn, hn1, ↓reduceIte, decide_eq_true_eq]
      rw [ωSequence.take_succ', evalProfile_append_singleton]

private theorem profileClass_run_of_mem {w : ωSequence Symbol} {k₀ : ℕ}
    (hu_eq : A.evalProfile (w.take k₀) = P) {g : ℕ → ℕ} (hg_mono : StrictMono g) (hg0 : g 0 = 0)
    (hg_eval : ∀ m, A.evalProfile ((w.drop k₀).extract (g m) (g (m + 1))) = Q) :
    w ∈ language (A.profileClass P Q).toBuchi := by
  obtain ⟨idx, hidx_spec, hidx_step, hidx_stay, hidx_g⟩ :=
    strictMono_block_index (k₀ := k₀) hg_mono hg0
  let ss : ωSequence (Fin (profileClassNumStates A.numStates)) :=
    ⟨fun n => (profileClassStateEquiv A.numStates) (A.profileClassStateOf w k₀ g idx n)⟩
  have hss (n : ℕ) : (profileClassStateEquiv A.numStates).symm (ss n) =
      A.profileClassStateOf w k₀ g idx n := (profileClassStateEquiv A.numStates).symm_apply_apply _
  refine (mem_toBuchi_language (A.profileClass P Q)).2
    ⟨ss, ?_, profileClass_run_step A P Q hu_eq hg_eval hidx_spec hidx_step hidx_stay,
      Filter.frequently_atTop.2 fun N => ⟨k₀ + g N,
        Nat.le_trans (hg_mono.id_le N) (Nat.le_add_left _ _),
        (profileClass_accept_iff A P Q (ss (k₀ + g N))).2 (by
          rw [hss]
          simp [profileClassStateOf, hidx_g N, ωSequence.extract, evalProfile])⟩⟩
  change (A.profileClass P Q).start (ss 0) = true
  rw [profileClass_start_iff A P Q (ss 0), hss 0]
  by_cases hk0 : k₀ = 0
  · subst hk0
    have hidx0 : g (idx 0) = 0 := Nat.eq_zero_of_le_zero (by simpa using (hidx_spec 0 le_rfl).1)
    exact Or.inr ⟨by simpa [ωSequence.take, evalProfile] using hu_eq.symm,
      by simp [profileClassStateOf, hidx0, ωSequence.extract, evalProfile]⟩
  · exact Or.inl
      (by simp [profileClassStateOf, show ¬ k₀ ≤ 0 by omega, ωSequence.take, evalProfile])

private theorem profileClass_language_eq [Inhabited Symbol] :
    let LP : Language Symbol := {u | A.evalProfile u = P}
    let LQ : Language Symbol := {v | A.evalProfile v = Q}
    language (A.profileClass P Q).toBuchi = LP * LQ^ω := by
  intro LP LQ
  refine ωLanguage.mem_ext fun _ => ?_
  rw [ωLanguage.hmul_seq_prop]
  simp only [ωLanguage.mem_def, Set.mem_ofPred_eq, ωLanguage.omegaPow_seq_prop]
  exact ⟨profileClass_mem_of_run A P Q, fun ⟨_, hu, _, hmono, h0, heval⟩ =>
    profileClass_run_of_mem A P Q hu hmono h0 heval⟩

end ProfileClass

/-- Computable union of a list of `FinBuchi` automata. -/
@[expose] def unionList : List (FinBuchi Symbol) → FinBuchi Symbol
  | [] => bot
  | A :: rest => A.union (unionList rest)

private theorem unionList_language_eq (As : List (FinBuchi Symbol)) :
    language (unionList As).toBuchi = ⨆ A ∈ As, language A.toBuchi := by
  induction As with
  | nil => exact (bot_language_eq (Symbol := Symbol)).trans (ωLanguage.mem_ext fun _ => by simp)
  | cons A rest ih =>
    rw [unionList, union_language_eq, ih]
    exact ωLanguage.mem_ext fun _ => by simp [ωLanguage.mem_sup, ωLanguage.mem_iSup]

/-- **Computable Büchi complementation**: eagerly filters all transition-profile pairs `(P, Q)` to
those disjoint from `A` (evaluating `FinBuchi.isNonempty` once per pair via `List.filterMap`) and
takes their `unionList` [Buchi1962]. -/
@[expose] def compl {Symbol : Type} [Fintype Symbol] (A : FinBuchi Symbol) : FinBuchi Symbol :=
  let M := 2 ^ (A.numStates * A.numStates) * 2 ^ (A.numStates * A.numStates)
  let eqP : BuchiProfile A.numStates ≃ Fin M := buchiProfileEquivFin A.numStates
  let surviving : List (FinBuchi Symbol) :=
    (List.finRange (M * M)).filterMap fun idx =>
      let (i, j) := finProdFinEquiv.symm idx
      let C := A.profileClass (eqP.symm i) (eqP.symm j)
      if (C.inter A).isNonempty then none else some C
  unionList surviving

private theorem profileClass_eq_buchiFamily {Symbol : Type} [Inhabited Symbol]
    (A : FinBuchi Symbol) (a b : Quotient A.toBuchi.BuchiCongruence.eq) :
    language (A.profileClass (A.evalProfile a.out) (A.evalProfile b.out)).toBuchi =
      A.toBuchi.buchiFamily (a, b) := by
  have heqv (c : Quotient A.toBuchi.BuchiCongruence.eq) :
      ({u | A.evalProfile u = A.evalProfile c.out} : Language Symbol) =
        A.toBuchi.BuchiCongruence.eqvCls c :=
    Set.ext fun u => (evalProfile_eq_iff_buchiCongruence A u c.out).trans
      ⟨fun h => (Quotient.sound h).trans (Quotient.out_eq c),
       fun h => Quotient.exact (h.trans (Quotient.out_eq c).symm)⟩
  rw [profileClass_language_eq]
  exact congrArg₂ (· * ·^ω) (heqv a) (heqv b)

/-- **Correctness of computable Büchi complementation** (via Büchi's transition-profile congruence
and infinite Ramsey's theorem `NA.Buchi.buchiFamily_cover` / `buchiFamily_saturation`)
[Buchi1962]. -/
theorem compl_language_eq {Symbol : Type} [Fintype Symbol] (A : FinBuchi Symbol) :
    language A.compl.toBuchi = (language A.toBuchi)ᶜ := by
  rcases isEmpty_or_nonempty Symbol with _ | hN
  · simp [ωLanguage.eq_bot_ofIsEmpty]
  · have : Inhabited Symbol := Classical.inhabited_of_nonempty hN
    refine ωLanguage.mem_ext fun w => ?_
    rw [ωLanguage.mem_compl, compl, unionList_language_eq]
    simp only [ωLanguage.mem_iSup, List.mem_filterMap, List.mem_finRange, true_and]
    constructor
    · rintro ⟨C, ⟨idx, hfilt⟩, hw⟩ hwA
      split_ifs at hfilt with hne
      cases hfilt
      exact hne ((isNonempty_eq_true_iff _).2 ⟨w, (inter_language_eq _ _).symm ▸ ⟨hw, hwA⟩⟩)
    · intro hnotA
      obtain ⟨⟨a, b⟩, hw_ab⟩ :=
        ωLanguage.mem_iSup.1 (NA.Buchi.buchiFamily_cover (na := A.toBuchi) ▸ ωLanguage.mem_top w)
      have hclass_eq := profileClass_eq_buchiFamily A a b
      have hdisj : ¬ ((A.profileClass (A.evalProfile a.out)
          (A.evalProfile b.out)).inter A).isNonempty = true := fun h => by
        obtain ⟨w', hw'⟩ := (isNonempty_eq_true_iff _).1 h
        rw [← ωLanguage.mem_def, inter_language_eq, ωLanguage.mem_inf, hclass_eq] at hw'
        exact hnotA (NA.Buchi.buchiFamily_saturation (na := A.toBuchi) (a, b) ⟨w', hw'⟩ hw_ab)
      exact ⟨_, ⟨finProdFinEquiv (buchiProfileEquivFin _ (A.evalProfile a.out),
        buchiProfileEquivFin _ (A.evalProfile b.out)), by
        simp [Equiv.symm_apply_apply, ite_eq_right hdisj]⟩, hclass_eq.symm ▸ hw_ab⟩

end FinBuchi

/-! #### Computable `S1S` → `FinBuchi` compiler and computable `S1S` decidability -/

/-- Recursive helper intersecting `existsUniquePred` over variables `0, …, k - 1`. -/
@[expose] def validFinBuchiAux (α : Type) (m n : ℕ) :
    (k : ℕ) → k ≤ m → FinBuchi (ExtLetter α m n)
  | 0, _ => FinBuchi.top
  | 1, hk => FinBuchi.existsUniquePred fun e : ExtLetter α m n => e.vars ⟨0, by omega⟩
  | k + 2, hk =>
    (FinBuchi.existsUniquePred fun e : ExtLetter α m n => e.vars ⟨k + 1, by omega⟩).inter
      (validFinBuchiAux α m n (k + 1) (by omega))

/-- Computable `FinBuchi` checking that every free first-order variable `x : Fin m` is marked at a
unique position (`OmegaValid`). -/
@[expose] def validFinBuchi (α : Type) (m n : ℕ) : FinBuchi (ExtLetter α m n) :=
  validFinBuchiAux α m n m le_rfl

private theorem validFinBuchiAux_language_eq (α : Type) (m n : ℕ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      language (validFinBuchiAux α m n k hk).toBuchi =
        ⟨{u : ωSequence (ExtLetter α m n) |
          ∀ j (hj : j < k), ∃! i : ℕ, (u i).vars ⟨j, by omega⟩ = true}⟩
  | 0, _ => FinBuchi.top_language_eq.trans <|
      ωLanguage.mem_ext fun _ => ⟨fun _ _ hj => by omega, fun _ => trivial⟩
  | 1, _ => (FinBuchi.existsUniquePred_language_eq _).trans <|
      ωLanguage.mem_ext fun _ =>
        ⟨fun h j hj => (show j = 0 by omega) ▸ h, fun h => h 0 Nat.zero_lt_one⟩
  | k + 2, hk => by
    rw [validFinBuchiAux, FinBuchi.inter_language_eq, FinBuchi.existsUniquePred_language_eq,
      validFinBuchiAux_language_eq α m n (k + 1) (by omega)]
    exact ωLanguage.mem_ext fun _ =>
      ⟨fun ⟨hk1, hprev⟩ j hj =>
          if hlt : j < k + 1 then hprev j hlt else (show j = k + 1 by omega) ▸ hk1,
       fun h => ⟨h (k + 1) (Nat.lt_succ_self _), fun j hj => h j (by omega)⟩⟩

private theorem validFinBuchi_language_eq (α : Type) (m n : ℕ) :
    language (validFinBuchi α m n).toBuchi =
      ⟨{u : ωSequence (ExtLetter α m n) | Formula.OmegaValid u}⟩ :=
  (validFinBuchiAux_language_eq α m n m le_rfl).trans <| ωLanguage.mem_ext fun u =>
    ⟨fun h => (Formula.omegaValid_iff u).2 fun x => h x.val x.isLt,
     fun h j hj => (Formula.omegaValid_iff u).1 h ⟨j, hj⟩⟩

/-- **Computable `S1S` → `FinBuchi` compiler**: translates any `WordMSO.Formula α m n` over a
finite decidable alphabet `α : Type` into an equivalent computable `FinBuchi (ExtLetter α m n)`. -/
@[expose] def formulaToFinBuchi {α : Type} [Fintype α] [DecidableEq α] :
    {m n : ℕ} → Formula α m n → FinBuchi (ExtLetter α m n)
  | m, n, .letter a x =>
    (validFinBuchi α m n).inter
      (FinBuchi.forallPred fun e : ExtLetter α m n => !e.vars x || decide (e.letter = a))
  | m, n, .lt x y =>
    (validFinBuchi α m n).inter
      (FinBuchi.existsLtPred (fun e : ExtLetter α m n => e.vars x)
        (fun e : ExtLetter α m n => e.vars y))
  | m, n, .mem x X =>
    (validFinBuchi α m n).inter
      (FinBuchi.forallPred fun e : ExtLetter α m n => !e.vars x || e.sets X)
  | _, _, .falsum => FinBuchi.bot
  | 0, n, .imp φ ψ =>
    (@FinBuchi.compl _ (extLetterFintype 0 n) (formulaToFinBuchi φ)).union (formulaToFinBuchi ψ)
  | m + 1, n, .imp φ ψ =>
    (validFinBuchi α (m + 1) n).inter
      ((@FinBuchi.compl _ (extLetterFintype (m + 1) n) (formulaToFinBuchi φ)).union
        (formulaToFinBuchi ψ))
  | _, _, .ex φ => (formulaToFinBuchi φ).projVar
  | _, _, .exSet φ => (formulaToFinBuchi φ).projSet

private theorem forallPred_imp_eq {α : Type u} {m n : ℕ} (x : Fin m)
    (q : ExtLetter α m n → Bool) :
    language (FinBuchi.forallPred fun e : ExtLetter α m n => !e.vars x || q e).toBuchi =
      ⟨{u | ∀ i, (u i).vars x = true → q (u i) = true}⟩ := by
  rw [FinBuchi.forallPred_language_eq]
  exact ωLanguage.mem_ext fun u => forall_congr' fun i => by cases (u i).vars x <;> simp

/-- Correctness of the computable `S1S` → `FinBuchi` compiler for arbitrary open formulas. -/
theorem formulaToFinBuchi_language_eq {α : Type} [Fintype α] [DecidableEq α] :
    ∀ {m n : ℕ} (φ : Formula α m n),
      language (formulaToFinBuchi φ).toBuchi = φ.omegaExtLanguage
  | _, _, .letter _ _ => by
    rw [formulaToFinBuchi, FinBuchi.inter_language_eq, validFinBuchi_language_eq,
      forallPred_imp_eq, Formula.omegaExt_letter]
    simp only [decide_eq_true_eq]
  | _, _, .lt _ _ => by rw [formulaToFinBuchi, FinBuchi.inter_language_eq,
      validFinBuchi_language_eq, FinBuchi.existsLtPred_language_eq, Formula.omegaExt_lt]
  | _, _, .mem _ _ => by rw [formulaToFinBuchi, FinBuchi.inter_language_eq,
      validFinBuchi_language_eq, forallPred_imp_eq, Formula.omegaExt_mem]
  | _, _, .falsum => by rw [formulaToFinBuchi, FinBuchi.bot_language_eq, Formula.omegaExt_falsum]
  | 0, n, .imp φ ψ => by rw [formulaToFinBuchi, FinBuchi.union_language_eq,
      @FinBuchi.compl_language_eq _ (extLetterFintype 0 n), formulaToFinBuchi_language_eq φ,
      formulaToFinBuchi_language_eq ψ, Formula.omegaExt_imp,
      show (⟨{u : ωSequence (ExtLetter α 0 n) | Formula.OmegaValid u}⟩ : ωLanguage _) = ⊤ from
        ωLanguage.mem_ext fun _ => ⟨fun _ => trivial, fun _ => ⟨Fin.elim0, fun _ x => x.elim0⟩⟩,
      top_inf_eq]
  | m + 1, n, .imp φ ψ => by rw [formulaToFinBuchi, FinBuchi.inter_language_eq,
      validFinBuchi_language_eq, FinBuchi.union_language_eq,
      @FinBuchi.compl_language_eq _ (extLetterFintype (m + 1) n),
      formulaToFinBuchi_language_eq φ, formulaToFinBuchi_language_eq ψ, Formula.omegaExt_imp]
  | _, _, .ex φ => by rw [formulaToFinBuchi, FinBuchi.projVar_language_eq,
      formulaToFinBuchi_language_eq φ, Formula.omegaExt_ex]
  | _, _, .exSet φ => by rw [formulaToFinBuchi, FinBuchi.projSet_language_eq,
      formulaToFinBuchi_language_eq φ, Formula.omegaExt_exSet]

/-- Computable compiler from an `S1S` sentence `φ : Sentence α` to an equivalent `FinBuchi α`. -/
@[expose] def sentenceToFinBuchi {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    FinBuchi α :=
  (formulaToFinBuchi φ).unext

/-- Correctness of `sentenceToFinBuchi`. -/
theorem sentenceToFinBuchi_language_eq {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    language (sentenceToFinBuchi φ).toBuchi = φ.omegaLanguage := by
  rw [sentenceToFinBuchi, FinBuchi.unext_language_eq, formulaToFinBuchi_language_eq,
    ← Sentence.omegaLanguage_eq_map]

/-- **Computable `S1S` satisfiability decision procedure** [Buchi1962]: compiles `φ : Sentence α`
to a finite Büchi automaton and runs the computable lasso nonemptiness test. -/
@[expose] def s1sSatTest {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) : Bool :=
  (sentenceToFinBuchi φ).isNonempty

/-- Soundness and completeness of the computable `S1S` satisfiability test [Buchi1962]. -/
theorem s1sSatTest_eq_true_iff {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    s1sSatTest φ = true ↔ (φ.omegaLanguage).toSet.Nonempty := by
  rw [s1sSatTest, FinBuchi.isNonempty_eq_true_iff, sentenceToFinBuchi_language_eq]

/-- **Computable `S1S` validity decision procedure** [Buchi1962]: `φ` is valid over all ω-words
iff its negation `φ → ⊥` is unsatisfiable. -/
@[expose] def s1sValidTest {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) : Bool :=
  !s1sSatTest (.imp φ .falsum)

/-- Soundness and completeness of the computable `S1S` validity test [Buchi1962]. -/
theorem s1sValidTest_eq_true_iff {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    s1sValidTest φ = true ↔ φ.omegaLanguage = ⊤ := by
  rw [s1sValidTest, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, s1sSatTest_eq_true_iff]
  exact ⟨fun h => ωLanguage.mem_ext fun w =>
      ⟨fun _ => trivial, fun _ => Classical.byContradiction fun hnw => h ⟨w, hnw⟩⟩,
    fun h ⟨w, hw⟩ => hw (show w ∈ φ.omegaLanguage from h ▸ ωLanguage.mem_top w)⟩

/-- Computable decidability of `S1S` satisfiability over any finite alphabet [Buchi1962]. -/
@[expose] def decidableS1SSatisfiable {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    Decidable (φ.omegaLanguage).toSet.Nonempty :=
  decidable_of_iff (s1sSatTest φ = true) (s1sSatTest_eq_true_iff φ)

/-- Computable decidability of `S1S` validity over any finite decidable alphabet [Buchi1962]. -/
@[expose] def decidableS1SValid {α : Type} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    Decidable (φ.omegaLanguage = ⊤) :=
  decidable_of_iff (s1sValidTest φ = true) (s1sValidTest_eq_true_iff φ)

end Cslib.Logic.WordMSO
