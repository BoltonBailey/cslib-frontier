/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Tree.InfiniteComplementation
public import CslibFrontier.Init
public import CslibFrontier.Logics.SecondOrder.WordMSO.ToRegular
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.List.FoldrForall

/-!
# Rabin's Tree Theorem (`S2S = parity/Rabin-tree regular`) and Decidability of S2S

Formalizes **Rabin's Theorem for infinite binary trees** ([Rabin1969], [Thomas1997] §6.3,
Theorems 6.7 and 6.8) directly on top of `Cslib.Automata.Tree.InfTree`,
`Cslib.Automata.Tree.ParityTreeAutomaton`, `ParityTreeAutomaton.decideNonempty`
(`CslibFrontier.Computability.Automata.Tree.Infinite`), and `ParityTreeAutomaton.compl`
(`CslibFrontier.Computability.Automata.Tree.InfiniteComplementation`):

1. **MSO syntax and semantics on infinite binary labeled trees** (`Cslib.Logic.S2S`):
   formulas `Formula α m n` over the infinite binary tree `({0, 1}^*, S_0, S_1)` with unary
   letter predicates `P_a(x)`, left/right successor relations `succ false x y` (`y = x0`) and
   `succ true x y` (`y = x1`), set membership `x ∈ X`, Boolean connectives, and first- and
   second-order quantifiers. Reuses `Cslib.Logic.WordMSO.ExtLetter` for variable-annotated
   alphabets, in its own `Cslib.Logic.S2S` namespace distinct from finite-ranked-tree MSO
   (`Cslib.Logic.TreeMSO`).
2. **Computable `S2S` → `ParityTreeAutomaton` compiler** (`formulaToParityTree`,
   `sentenceToParityTree`): translates every open formula `φ : Formula α m n` into an equivalent
   computable finite parity tree automaton `DecidableParityTree (ExtLetter α m n)`, using
   `ParityTreeAutomaton.compl` ([Thomas1997] Theorem 6.3) for negation/implication and
   `ParityTreeAutomaton.map` with `O(2)` decidable Boolean fibers for quantifiers.
3. **Converse translation `parityTreeSentence`**: encodes accepting runs of any finite
   `ParityTreeAutomaton (Fin k) α` over a finite alphabet as an `S2S` sentence via existential set
   quantification and definable infinite branches `isBranch`.
4. **Rabin's Theorem — Theorem 6.7** (`definable_iff_isParityTreeRegular`,
   `definable_iff_isRabinTreeRegular`): over a finite alphabet, an infinite binary tree language is
   `S2S`-definable iff it is recognized by a finite parity (equivalently Rabin) tree automaton.
5. **Decidability of S2S — Theorem 6.8** (`s2sSatTest`, `s2sValidTest`, `decidableS2SSatisfiable`,
   `decidableS2SValid`, `decidableS2STheory`): computable satisfiability, validity, and pure-S2S
   theory decision procedures obtained by composing `sentenceToParityTree` directly with
   `ParityTreeAutomaton.decideNonempty` (`CslibFrontier.Computability.Automata.Tree.Infinite`,
   [Thomas1997] Theorem 6.6).

## Main definitions

* `Cslib.Logic.S2S.Formula`, `Cslib.Logic.S2S.Formula.Realize`,
  `Cslib.Logic.S2S.Sentence`, `Cslib.Logic.S2S.Sentence.language`,
  `Cslib.Logic.S2S.Definable`: syntax and semantics of MSO over infinite binary trees (`S2S`).
* `Cslib.Logic.S2S.Formula.eq`, `root`, `isPrefix`, `isBranch`: definable tree relations in `S2S`.
* `Cslib.Logic.S2S.DecidableParityTree`, `Cslib.Logic.S2S.formulaToParityTree`,
  `Cslib.Logic.S2S.sentenceToParityTree`: computable compiler from `S2S` to
  `ParityTreeAutomaton`.
* `Cslib.Logic.S2S.parityTreeSentence`: `S2S` sentence characterizing accepting runs of a
  finite `ParityTreeAutomaton`.
* `Cslib.Logic.S2S.s2sSatTest`, `Cslib.Logic.S2S.s2sValidTest`,
  `Cslib.Logic.S2S.decidableS2SSatisfiable`, `Cslib.Logic.S2S.decidableS2SValid`,
  `Cslib.Logic.S2S.decidableS2STheory`: computable `S2S` decision procedures.

## Main results

* `Cslib.Logic.S2S.formulaToParityTree_language_eq`,
  `Cslib.Logic.S2S.sentenceToParityTree_language_eq`: correctness of the `S2S` compiler.
* `Cslib.Logic.S2S.parityTreeSentence_language`: correctness of `parityTreeSentence`.
* `Cslib.Logic.S2S.definable_iff_isParityTreeRegular`,
  `Cslib.Logic.S2S.definable_iff_isRabinTreeRegular`: **Rabin's Theorem** ([Rabin1969],
  [Thomas1997] Theorem 6.7).
* `Cslib.Logic.S2S.s2sSatTest_eq_true_iff`, `Cslib.Logic.S2S.s2sValidTest_eq_true_iff`:
  soundness and completeness of the computable `S2S` decision procedures ([Rabin1969],
  [Thomas1997] Theorem 6.8).

## References

* [Rabin1969]
* [Thomas1990]
* [Thomas1997]
-/

assert_not_exists Complex

public section

open Filter Set Cslib Cslib.Automata.Tree
open Cslib.Logic.WordMSO (ExtLetter)
open Cslib.ForMathlib.List (apply_foldr_iff_forall)

namespace Cslib.Logic.S2S

universe u

/-! ### Part 1: Syntax and semantics of `S2S` (MSO over infinite binary trees) -/

/-- Formulas of monadic second-order logic over infinite binary labeled trees (`S2S`) with
alphabet `α`, `m` free first-order (node) variables, and `n` free monadic second-order (node-set)
variables. Quantifiers bind the last variable of their sort (`Fin.last`). -/
inductive Formula (α : Type u) : ℕ → ℕ → Type u where
  /-- `P_a(x)`: node `x` carries the label `a`. -/
  | letter {m n : ℕ} (a : α) (x : Fin m) : Formula α m n
  /-- `S_b(x, y)`: node `y` is the `b`-successor (`false` = left, `true` = right) of node `x`. -/
  | succ {m n : ℕ} (b : Bool) (x y : Fin m) : Formula α m n
  /-- `x ∈ X`: node `x` belongs to the set `X`. -/
  | mem {m n : ℕ} (x : Fin m) (X : Fin n) : Formula α m n
  /-- Falsity. -/
  | falsum {m n : ℕ} : Formula α m n
  /-- Implication. -/
  | imp {m n : ℕ} (φ ψ : Formula α m n) : Formula α m n
  /-- Existential quantification over tree nodes, binding `Fin.last m`. -/
  | ex {m n : ℕ} (φ : Formula α (m + 1) n) : Formula α m n
  /-- Existential quantification over sets of tree nodes, binding `Fin.last n`. -/
  | exSet {m n : ℕ} (φ : Formula α m (n + 1)) : Formula α m n

namespace Formula

variable {α : Type u}

/-- Satisfaction of an `S2S` formula in an infinite binary tree `t : InfTree α` under
assignment `v : Fin m → List Bool` of nodes and `V : Fin n → Set (List Bool)` of node sets. -/
@[expose] def Realize (t : InfTree α) : {m n : ℕ} → Formula α m n →
    (Fin m → List Bool) → (Fin n → Set (List Bool)) → Prop
  | _, _, letter a x, v, _ => t (v x) = a
  | _, _, succ b x y, v, _ => v y = v x ++ [b]
  | _, _, mem x X, v, V => v x ∈ V X
  | _, _, falsum, _, _ => False
  | _, _, imp φ ψ, v, V => Realize t φ v V → Realize t ψ v V
  | _, _, ex φ, v, V => ∃ u : List Bool, Realize t φ (Fin.snoc v u) V
  | _, _, exSet φ, v, V => ∃ S : Set (List Bool), Realize t φ v (Fin.snoc V S)

variable {m n : ℕ}

/-- Negation. -/
@[expose] def not (φ : Formula α m n) : Formula α m n := imp φ falsum

/-- Truth. -/
@[expose] def top : Formula α m n := imp falsum falsum

/-- Conjunction. -/
@[expose] def and (φ ψ : Formula α m n) : Formula α m n := not (imp φ (not ψ))

/-- Disjunction. -/
@[expose] def or (φ ψ : Formula α m n) : Formula α m n := imp (not φ) ψ

/-- Universal quantification over nodes. -/
@[expose] def all (φ : Formula α (m + 1) n) : Formula α m n := not (ex (not φ))

/-- Universal quantification over sets of nodes. -/
@[expose] def allSet (φ : Formula α m (n + 1)) : Formula α m n := not (exSet (not φ))

/-- Existential closure over all set variables: `∃ X₀ … ∃ X_{n-1}, φ`. -/
@[expose] def exSets {m : ℕ} : {n : ℕ} → Formula α m n → Formula α m 0
  | 0, φ => φ
  | _ + 1, φ => exSets (exSet φ)

/-- Finite conjunction over a `Finset`. -/
@[expose] noncomputable def iInf {ι : Type*} (s : Finset ι) (φ : ι → Formula α m n) :
    Formula α m n :=
  (s.toList.map φ).foldr and top

/-- Finite disjunction over a `Finset`. -/
@[expose] noncomputable def iSup {ι : Type*} (s : Finset ι) (φ : ι → Formula α m n) :
    Formula α m n :=
  (s.toList.map φ).foldr or falsum

/-- Equality of nodes, defined in MSO via Leibniz indiscernibility: `∀ X, x ∈ X → y ∈ X`. -/
@[expose] def eq (x y : Fin m) : Formula α m n :=
  allSet (imp (mem x (Fin.last n)) (mem y (Fin.last n)))

/-- `x` is the root `[]` of the binary tree: no node has `x` as left or right child. -/
@[expose] def root (x : Fin m) : Formula α m n :=
  all (and (not (succ false (Fin.last m) x.castSucc))
    (not (succ true (Fin.last m) x.castSucc)))

/-- `x` is a prefix of `y` (`v x <+: v y`): `y` lies in every successor-closed set containing
`x`. -/
@[expose] def isPrefix (x y : Fin m) : Formula α m n :=
  let closed : Formula α m (n + 1) :=
    all (all (imp (mem (Fin.last m).castSucc (Fin.last n))
      (imp (or (succ false (Fin.last m).castSucc (Fin.last (m + 1)))
          (succ true (Fin.last m).castSucc (Fin.last (m + 1))))
        (mem (Fin.last (m + 1)) (Fin.last n)))))
  allSet (imp (and (mem x (Fin.last n)) closed) (mem y (Fin.last n)))

/-- Set `B` is an infinite branch of the binary tree: contains the root, every member has exactly
one child in `B`, and non-members have no child in `B`. -/
@[expose] def isBranch (B : Fin n) : Formula α m n :=
  let hasRoot : Formula α m n := ex (and (root (Fin.last m)) (mem (Fin.last m) B))
  let oneChild : Formula α m n :=
    all (imp (mem (Fin.last m) B)
      (all (all
        (imp (succ false (Fin.last m).castSucc.castSucc (Fin.last (m + 1)).castSucc)
          (imp (succ true (Fin.last m).castSucc.castSucc (Fin.last (m + 2)))
            (or (and (mem (Fin.last (m + 1)).castSucc B) (not (mem (Fin.last (m + 2)) B)))
              (and (not (mem (Fin.last (m + 1)).castSucc B)) (mem (Fin.last (m + 2)) B))))))))
  let upClosed : Formula α m n :=
    all (imp (not (mem (Fin.last m) B))
      (all (imp (or (succ false (Fin.last m).castSucc (Fin.last (m + 1)))
          (succ true (Fin.last m).castSucc (Fin.last (m + 1))))
        (not (mem (Fin.last (m + 1)) B)))))
  and hasRoot (and oneChild upClosed)

section Realize

variable {t : InfTree α} {v : Fin m → List Bool} {V : Fin n → Set (List Bool)}

@[simp] theorem realize_letter (a : α) (x : Fin m) :
    (letter a x : Formula α m n).Realize t v V ↔ t (v x) = a := Iff.rfl

@[simp] theorem realize_succ (b : Bool) (x y : Fin m) :
    (succ b x y : Formula α m n).Realize t v V ↔ v y = v x ++ [b] := Iff.rfl

@[simp] theorem realize_mem (x : Fin m) (X : Fin n) :
    (mem x X : Formula α m n).Realize t v V ↔ v x ∈ V X := Iff.rfl

@[simp] theorem realize_falsum : (falsum : Formula α m n).Realize t v V ↔ False := Iff.rfl

@[simp] theorem realize_imp {φ ψ : Formula α m n} :
    (imp φ ψ).Realize t v V ↔ (φ.Realize t v V → ψ.Realize t v V) := Iff.rfl

@[simp] theorem realize_ex {φ : Formula α (m + 1) n} :
    (ex φ).Realize t v V ↔ ∃ u, φ.Realize t (Fin.snoc v u) V := Iff.rfl

@[simp] theorem realize_exSet {φ : Formula α m (n + 1)} :
    (exSet φ).Realize t v V ↔ ∃ S, φ.Realize t v (Fin.snoc V S) := Iff.rfl

@[simp] theorem realize_not {φ : Formula α m n} :
    (not φ).Realize t v V ↔ ¬ φ.Realize t v V := Iff.rfl

@[simp] theorem realize_top : (top : Formula α m n).Realize t v V := fun h => h

@[simp] theorem realize_and {φ ψ : Formula α m n} :
    (and φ ψ).Realize t v V ↔ φ.Realize t v V ∧ ψ.Realize t v V := by
  simp only [and, realize_not, realize_imp]
  tauto

@[simp] theorem realize_or {φ ψ : Formula α m n} :
    (or φ ψ).Realize t v V ↔ φ.Realize t v V ∨ ψ.Realize t v V := by
  simp only [or, realize_not, realize_imp]
  tauto

@[simp] theorem realize_all {φ : Formula α (m + 1) n} :
    (all φ).Realize t v V ↔ ∀ u, φ.Realize t (Fin.snoc v u) V := by
  simp only [all, realize_not, realize_ex, not_exists, not_not]

@[simp] theorem realize_allSet {φ : Formula α m (n + 1)} :
    (allSet φ).Realize t v V ↔ ∀ S, φ.Realize t v (Fin.snoc V S) := by
  simp only [allSet, realize_not, realize_exSet, not_exists, not_not]

@[simp] theorem realize_exSets {V₀ : Fin 0 → Set (List Bool)} (φ : Formula α m n) :
    (exSets φ).Realize t v V₀ ↔ ∃ W : Fin n → Set (List Bool), φ.Realize t v W := by
  induction n with
  | zero =>
    refine ⟨fun h => ⟨V₀, h⟩, fun ⟨W, h⟩ => ?_⟩
    rwa [Subsingleton.elim V₀ W]
  | succ n ih =>
    rw [exSets, ih]
    simp only [realize_exSet]
    constructor
    · rintro ⟨W, S, h⟩
      exact ⟨Fin.snoc W S, h⟩
    · rintro ⟨W, h⟩
      exact ⟨Fin.init W, W (Fin.last n), by rwa [Fin.snoc_init_self]⟩

private theorem realize_foldr_or (l : List (Formula α m n)) :
    (l.foldr or falsum).Realize t v V ↔ ∃ φ ∈ l, φ.Realize t v V := by
  induction l with
  | nil => simp
  | cons φ l ih => simp [ih]

@[simp] theorem realize_iInf {ι : Type*} (s : Finset ι) (φ : ι → Formula α m n) :
    (iInf s φ).Realize t v V ↔ ∀ i ∈ s, (φ i).Realize t v V := by
  rw [iInf, apply_foldr_iff_forall (p := fun ψ => ψ.Realize t v V) (op := and) (init := top)
    (fun _ _ => realize_and) realize_top (s.toList.map φ)]
  simp only [List.mem_map, Finset.mem_toList, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]

@[simp] theorem realize_iSup {ι : Type*} (s : Finset ι) (φ : ι → Formula α m n) :
    (iSup s φ).Realize t v V ↔ ∃ i ∈ s, (φ i).Realize t v V := by
  simp [iSup, realize_foldr_or]

@[simp] theorem realize_eq (x y : Fin m) :
    (eq x y : Formula α m n).Realize t v V ↔ v x = v y := by
  simp only [eq, realize_allSet, realize_imp, realize_mem, Fin.snoc_last]
  exact ⟨fun h => (h {v x} rfl).symm, fun h S hx => h ▸ hx⟩

@[simp] theorem realize_root (x : Fin m) :
    (root x : Formula α m n).Realize t v V ↔ v x = [] := by
  simp only [root, realize_all, realize_and, realize_not, realize_succ, Fin.snoc_last,
    Fin.snoc_castSucc]
  constructor
  · intro h
    cases hu : v x using List.reverseRecOn with
    | nil => rfl
    | append_singleton u b =>
      cases b
      · exact absurd hu (h u).1
      · exact absurd hu (h u).2
  · intro h u
    rw [h]
    exact ⟨fun hc => by simp at hc, fun hc => by simp at hc⟩

@[simp] theorem realize_isPrefix (x y : Fin m) :
    (isPrefix x y : Formula α m n).Realize t v V ↔ v x <+: v y := by
  simp only [isPrefix, realize_allSet, realize_imp, realize_and, realize_mem, realize_all,
    realize_or, realize_succ, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h
    refine h {z | v x <+: z} ⟨List.prefix_refl (v x), fun u w hu hstep => ?_⟩
    rcases hstep with rfl | rfl
    · exact hu.trans ⟨[false], rfl⟩
    · exact hu.trans ⟨[true], rfl⟩
  · rintro ⟨suf, hsuf⟩ S ⟨hx, hcl⟩
    rw [← hsuf]
    clear hsuf
    induction suf using List.reverseRecOn with
    | nil => simpa only [List.append_nil] using hx
    | append_singleton suf b ih =>
      rw [← List.append_assoc]
      cases b
      · exact hcl (v x ++ suf) (v x ++ suf ++ [false]) ih (Or.inl rfl)
      · exact hcl (v x ++ suf) (v x ++ suf ++ [true]) ih (Or.inr rfl)

/-- `isBranch B` holds iff `V B` is the set of nodes along some infinite branch `π : ℕ → Bool`. -/
@[simp] theorem realize_isBranch (B : Fin n) :
    (isBranch B : Formula α m n).Realize t v V ↔
      ∃ π : ℕ → Bool, V B = Set.range (branchPrefix π) := by
  classical
  simp only [isBranch, realize_and, realize_ex, realize_root, realize_mem, realize_all,
    realize_imp, realize_succ, realize_or, realize_not, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨_, rfl, hrB⟩, hone, hup⟩
    have hparent : ∀ u b, u ++ [b] ∈ V B → u ∈ V B := fun u b hub => by
      by_contra hu
      cases b
      · exact hup u hu (u ++ [false]) (Or.inl rfl) hub
      · exact hup u hu (u ++ [true]) (Or.inr rfl) hub
    obtain ⟨π, hπ⟩ := exists_branch_of_step
      (P := (· ∈ V B)) (R := fun u b => u ++ [!b] ∉ V B) hrB fun u hu => by
        rcases hone u hu (u ++ [false]) (u ++ [true]) rfl rfl with ⟨hL, hnoR⟩ | ⟨hnoL, hR⟩
        · exact ⟨false, hL, hnoR⟩
        · exact ⟨true, hR, hnoL⟩
    have hunique : ∀ k (u : List Bool), u.length = k → (u ∈ V B ↔ u = branchPrefix π k) := by
      intro k
      induction k with
      | zero =>
        intro u hlen
        have hu := List.eq_nil_of_length_eq_zero hlen
        subst hu
        exact ⟨fun _ => rfl, fun _ => hrB⟩
      | succ k ih =>
        intro u hlen
        refine ⟨fun huB => ?_, fun hu_eq => hu_eq ▸ (hπ (k + 1)).1⟩
        cases hu : u using List.reverseRecOn with
        | nil =>
          rw [hu] at hlen
          simp at hlen
        | append_singleton w b =>
          have hw_len : w.length = k := by
            rw [hu, List.length_append, List.length_singleton] at hlen
            omega
          have hw_eq : w = branchPrefix π k := (ih w hw_len).mp (hparent w b (hu ▸ huB))
          rw [branchPrefix_succ, ← hw_eq]
          have hb : b = π k := by
            by_contra hne
            have hnot : b = !π k := Bool.eq_not_iff.mpr hne
            exact (hπ k).2 (hw_eq ▸ hnot ▸ hu ▸ huB)
          rw [hb]
    refine ⟨π, Set.ext fun u => ?_⟩
    simp only [Set.mem_range]
    exact ⟨fun huB => ⟨u.length, ((hunique u.length u rfl).mp huB).symm⟩,
      fun ⟨k, hk⟩ => hk ▸ (hπ k).1⟩
  · rintro ⟨π, hVB⟩
    rw [hVB]
    have hother : ∀ k b, b ≠ π k → branchPrefix π k ++ [b] ∉ Set.range (branchPrefix π) := by
      rintro k b hne ⟨m, hm⟩
      have hlen : m = k + 1 := by
        have := congrArg List.length hm
        simp only [length_branchPrefix, List.length_append, List.length_singleton] at this
        exact this
      subst hlen
      rw [branchPrefix_succ] at hm
      exact hne (List.cons.inj (List.append_cancel_left hm)).1.symm
    refine ⟨⟨[], rfl, ⟨0, rfl⟩⟩, ?_, ?_⟩
    · rintro u ⟨k, rfl⟩ _ _ rfl rfl
      cases hπ : π k
      · exact Or.inl ⟨⟨k + 1, by rw [branchPrefix_succ, hπ]⟩, hother k true (by simp [hπ])⟩
      · exact Or.inr ⟨hother k false (by simp [hπ]), ⟨k + 1, by rw [branchPrefix_succ, hπ]⟩⟩
    · rintro u hu v hstep ⟨m, hm⟩
      have ⟨b, hb⟩ : ∃ b, v = u ++ [b] := hstep.elim (fun h => ⟨false, h⟩) (fun h => ⟨true, h⟩)
      subst hb
      cases m with
      | zero => simp [branchPrefix] at hm
      | succ m =>
        rw [branchPrefix_succ] at hm
        exact hu ⟨m, List.append_inj_left' hm rfl⟩

end Realize

end Formula

/-- An `S2S` sentence (closed formula with no free variables). -/
abbrev Sentence (α : Type u) : Type u := Formula α 0 0

/-- Satisfaction of an `S2S` sentence in an infinite binary tree `t : InfTree α`. -/
@[expose] def Sentence.Realize {α : Type u} (φ : Sentence α) (t : InfTree α) : Prop :=
  Formula.Realize t φ Fin.elim0 Fin.elim0

/-- The language of infinite binary trees satisfying an `S2S` sentence `φ`. -/
@[expose] def Sentence.language {α : Type u} (φ : Sentence α) : Set (InfTree α) :=
  {t | φ.Realize t}

@[simp] theorem Sentence.mem_language {α : Type u} {φ : Sentence α} {t : InfTree α} :
    t ∈ φ.language ↔ φ.Realize t := Iff.rfl

/-- An infinite binary tree language `L` is `S2S`-definable if it is the language of some `S2S`
sentence `φ : Sentence α`. -/
@[expose] def Definable {α : Type u} (L : Set (InfTree α)) : Prop :=
  ∃ φ : Sentence α, φ.language = L

/-! ### Part 2: Extended tree languages and computable `S2S` → `ParityTreeAutomaton` compiler -/

namespace Formula

variable {α : Type u} {m n : ℕ}

/-- Predicate stating that every free first-order variable `x : Fin m` is marked at a unique node
in an extended infinite binary tree `t : InfTree (ExtLetter α m n)`. -/
private def ValidTree (t : InfTree (ExtLetter α m n)) : Prop :=
  ∃ v : Fin m → List Bool, ∀ u x, (t u).vars x = true ↔ v x = u

private theorem validTree_iff (t : InfTree (ExtLetter α m n)) :
    ValidTree t ↔ ∀ x : Fin m, ∃! u : List Bool, (t u).vars x = true := by
  constructor
  · rintro ⟨v, hv⟩ x
    exact ⟨v x, (hv (v x) x).mpr rfl, fun u hu => ((hv u x).mp hu).symm⟩
  · intro h
    choose v hv huniq using h
    refine ⟨v, fun u x => ⟨fun hu => (huniq x u hu).symm, fun heq => heq ▸ hv x⟩⟩

/-- The extended infinite-tree language of a formula `φ : Formula α m n` over `ExtLetter α m n`. -/
@[expose] def extLanguage (φ : Formula α m n) : Set (InfTree (ExtLetter α m n)) :=
  {t | ∃ v : Fin m → List Bool, (∀ u x, (t u).vars x = true ↔ v x = u) ∧
    φ.Realize (fun u => (t u).letter) v (fun X => {u | (t u).sets X = true})}

private theorem extLanguage_letter (a : α) (x : Fin m) :
    (letter a x : Formula α m n).extLanguage =
      {t | ValidTree t} ∩ {t | ∀ u, (t u).vars x = true → (t u).letter = a} := by
  ext t
  simp only [extLanguage, ValidTree, Set.mem_inter_iff, Set.mem_ofPred_eq, realize_letter]
  constructor
  · rintro ⟨v, hv, hlt⟩
    exact ⟨⟨v, hv⟩, fun u hu => ((hv u x).mp hu) ▸ hlt⟩
  · rintro ⟨⟨v, hv⟩, hall⟩
    exact ⟨v, hv, hall (v x) ((hv (v x) x).mpr rfl)⟩

private theorem extLanguage_succ (b : Bool) (x y : Fin m) :
    (succ b x y : Formula α m n).extLanguage =
      {t | ValidTree t} ∩ {t | ∀ u, (t u).vars x = true → (t (u ++ [b])).vars y = true} := by
  ext t
  simp only [extLanguage, ValidTree, Set.mem_inter_iff, Set.mem_ofPred_eq, realize_succ]
  constructor
  · rintro ⟨v, hv, hsy⟩
    refine ⟨⟨v, hv⟩, fun u hu => ?_⟩
    have hux : v x = u := (hv u x).mp hu
    rw [← hux, ← hsy]
    exact (hv (v y) y).mpr rfl
  · rintro ⟨⟨v, hv⟩, hall⟩
    refine ⟨v, hv, ?_⟩
    have hy := hall (v x) ((hv (v x) x).mpr rfl)
    exact (hv (v x ++ [b]) y).mp hy

private theorem extLanguage_mem (x : Fin m) (X : Fin n) :
    (mem x X : Formula α m n).extLanguage =
      {t | ValidTree t} ∩ {t | ∀ u, (t u).vars x = true → (t u).sets X = true} := by
  ext t
  simp only [extLanguage, ValidTree, Set.mem_inter_iff, Set.mem_ofPred_eq, realize_mem]
  constructor
  · rintro ⟨v, hv, hm⟩
    exact ⟨⟨v, hv⟩, fun u hu => ((hv u x).mp hu) ▸ hm⟩
  · rintro ⟨⟨v, hv⟩, hall⟩
    exact ⟨v, hv, hall (v x) ((hv (v x) x).mpr rfl)⟩

private theorem extLanguage_falsum :
    (falsum : Formula α m n).extLanguage = ∅ := by
  ext t
  simp [extLanguage]

private theorem extLanguage_imp (φ ψ : Formula α m n) :
    (imp φ ψ).extLanguage = {t | ValidTree t} ∩ (φ.extLanguageᶜ ∪ ψ.extLanguage) := by
  ext t
  simp only [extLanguage, ValidTree, Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff,
    Set.mem_ofPred_eq, realize_imp]
  constructor
  · rintro ⟨v, hv, himp⟩
    refine ⟨⟨v, hv⟩, ?_⟩
    by_cases hφ : φ.Realize (fun u => (t u).letter) v (fun X => {u | (t u).sets X = true})
    · exact Or.inr ⟨v, hv, himp hφ⟩
    · left
      rintro ⟨v', hv', hφ'⟩
      have hvv' : v' = v := funext fun x => (hv (v' x) x).mp ((hv' (v' x) x).mpr rfl) |>.symm
      exact hφ (hvv' ▸ hφ')
  · rintro ⟨⟨v, hv⟩, hnot | ⟨v', hv', hψ⟩⟩
    · exact ⟨v, hv, fun hφ => absurd ⟨v, hv, hφ⟩ hnot⟩
    · have hvv' : v' = v := funext fun x => (hv (v' x) x).mp ((hv' (v' x) x).mpr rfl) |>.symm
      exact ⟨v, hv, fun _ => hvv' ▸ hψ⟩

private theorem extLanguage_ex (φ : Formula α (m + 1) n) :
    (ex φ).extLanguage =
      (fun t : InfTree (ExtLetter α (m + 1) n) => fun u => (t u).dropVar) '' φ.extLanguage := by
  classical
  ext t
  simp only [extLanguage, Set.mem_image, Set.mem_ofPred_eq, realize_ex]
  constructor
  · rintro ⟨v, hv, w, hreal⟩
    let t' : InfTree (ExtLetter α (m + 1) n) :=
      fun u => ⟨(t u).letter, Fin.snoc (t u).vars (decide (w = u)), (t u).sets⟩
    refine ⟨t', ⟨Fin.snoc v w, fun u x => ?_, ?_⟩, ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) x
      · simp only [t', Fin.snoc_last, decide_eq_true_eq]
      · simp only [t', Fin.snoc_castSucc]
        exact hv u i
    · exact hreal
    · funext u
      simp only [ExtLetter.dropVar, t', Fin.init_snoc]
  · rintro ⟨t', ⟨v', hv', hreal⟩, rfl⟩
    refine ⟨Fin.init v', fun u x => ?_, v' (Fin.last m), ?_⟩
    · simp only [ExtLetter.dropVar, Fin.init]
      exact hv' u x.castSucc
    · have hsnoc : Fin.snoc (Fin.init v') (v' (Fin.last m)) = v' := Fin.snoc_init_self v'
      simpa only [ExtLetter.dropVar, hsnoc] using hreal

private theorem extLanguage_exSet (φ : Formula α m (n + 1)) :
    (exSet φ).extLanguage =
      (fun t : InfTree (ExtLetter α m (n + 1)) => fun u => (t u).dropSet) '' φ.extLanguage := by
  classical
  ext t
  simp only [extLanguage, Set.mem_image, Set.mem_ofPred_eq, realize_exSet]
  constructor
  · rintro ⟨v, hv, S, hreal⟩
    let t' : InfTree (ExtLetter α m (n + 1)) :=
      fun u => ⟨(t u).letter, (t u).vars, Fin.snoc (t u).sets (decide (u ∈ S))⟩
    refine ⟨t', ⟨v, hv, ?_⟩, ?_⟩
    · have hsets : (fun X : Fin (n + 1) => {u | (t' u).sets X = true}) =
          Fin.snoc (fun X => {u | (t u).sets X = true}) S := by
        funext X
        refine Fin.lastCases ?_ (fun i => ?_) X
        · ext u
          simp only [t', Fin.snoc_last, Set.mem_ofPred_eq, decide_eq_true_eq]
        · ext u
          simp only [t', Fin.snoc_castSucc, Set.mem_ofPred_eq]
      rw [hsets]
      exact hreal
    · funext u
      simp only [ExtLetter.dropSet, t', Fin.init_snoc]
  · rintro ⟨t', ⟨v, hv, hreal⟩, rfl⟩
    refine ⟨v, hv, {u | (t' u).sets (Fin.last n) = true}, ?_⟩
    have hsets : Fin.snoc (fun X => {u | (t' u).dropSet.sets X = true})
        {u | (t' u).sets (Fin.last n) = true} = fun X => {u | (t' u).sets X = true} := by
      funext X
      refine Fin.lastCases ?_ (fun i => ?_) X
      · simp only [Fin.snoc_last]
      · simp only [Fin.snoc_castSucc, ExtLetter.dropSet, Fin.init]
    rw [hsets]
    exact hreal

private theorem sentence_language_eq_map (φ : Sentence α) :
    φ.language =
      (fun t : InfTree (ExtLetter α 0 0) => fun u => (t u).letter) '' φ.extLanguage := by
  ext t
  simp only [Sentence.language, Sentence.Realize, extLanguage, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro hreal
    refine ⟨fun u => ⟨t u, Fin.elim0, Fin.elim0⟩, ⟨Fin.elim0, fun _ x => x.elim0, ?_⟩, rfl⟩
    convert hreal using 1
  · rintro ⟨t', ⟨v, _, hreal⟩, rfl⟩
    have hv : v = Fin.elim0 := funext fun x => x.elim0
    have hV : (fun X : Fin 0 => {u | (t' u).sets X = true}) = Fin.elim0 :=
      funext fun X => X.elim0
    rw [hv, hV] at hreal
    exact hreal

end Formula

/-- A finite `ParityTreeAutomaton (Fin numStates) α` bundled with computable `Decidable` instances
for its initial states and transitions, enabling recursive `S2S` compilation and executable
emptiness checking via `ParityTreeAutomaton.decideNonempty`. -/
structure DecidableParityTree (α : Type u) where
  /-- Number of automaton states. -/
  numStates : ℕ
  /-- Underlying top-down max-parity tree automaton on `Fin numStates`. -/
  automaton : ParityTreeAutomaton (Fin numStates) α
  /-- Computable decidability of initial states. -/
  decStart : DecidablePred (· ∈ automaton.start)
  /-- Computable decidability of transitions. -/
  decTr : ∀ q a qL qR, Decidable (automaton.Tr q a qL qR)

instance instDecidablePredDecidableParityTreeStart {α : Type u} (D : DecidableParityTree α) :
    DecidablePred (· ∈ D.automaton.start) :=
  D.decStart

instance instDecidableDecidableParityTreeTr {α : Type u} (D : DecidableParityTree α) :
    ∀ q a qL qR, Decidable (D.automaton.Tr q a qL qR) :=
  D.decTr

/-- Computable `2^m`-state parity tree automaton checking `Formula.ValidTree` (each first-order
variable `x : Fin m` is marked at a unique node of the infinite binary tree). -/
@[noinline]
private def validTree (α : Type u) (m n : ℕ) :
    ParityTreeAutomaton (Fin (2 ^ m)) (ExtLetter α m n) where
  start := {st | ((List.finRange m).all fun x => (BitString.equivFin m).symm st x) = true}
  Tr st e stL stR :=
    let S := (BitString.equivFin m).symm st
    let SL := (BitString.equivFin m).symm stL
    let SR := (BitString.equivFin m).symm stR
    ((List.finRange m).all fun x =>
      if S x then
        (e.vars x && !SL x && !SR x) || (!e.vars x && (SL x != SR x))
      else
        !e.vars x && !SL x && !SR x) = true
  prio st :=
    if (List.finRange m).all fun x => !(BitString.equivFin m).symm st x then 2 else 1

@[noinline]
private local instance instDecidablePredValidTreeStart (α : Type u) (m n : ℕ) :
    DecidablePred (· ∈ (validTree α m n).start) := fun _ =>
  inferInstanceAs (Decidable (_ = true))

@[noinline]
private local instance instDecidableValidTreeTr (α : Type u) (m n : ℕ) :
    ∀ q a qL qR, Decidable ((validTree α m n).Tr q a qL qR) := fun _ _ _ _ =>
  inferInstanceAs (Decidable (_ = true))

private theorem validTree_tr_spec {α : Type u} {m n : ℕ} {st stL stR : Fin (2 ^ m)}
    {e : ExtLetter α m n} (h : (validTree α m n).Tr st e stL stR) (x : Fin m) :
    let S := (BitString.equivFin m).symm st x
    let SL := (BitString.equivFin m).symm stL x
    let SR := (BitString.equivFin m).symm stR x
    (S = false → e.vars x = false ∧ SL = false ∧ SR = false) ∧
    (S = true → (e.vars x = true ∧ SL = false ∧ SR = false) ∨ (e.vars x = false ∧ SL ≠ SR)) := by
  simp only [validTree, List.all_eq_true, List.mem_finRange, true_implies] at h
  have hx := h x
  constructor
  · intro hF
    rw [hF] at hx
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hx
    exact ⟨hx.1.1, hx.1.2, hx.2⟩
  · intro hT
    rw [hT] at hx
    simp only [↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne] at hx
    exact hx.elim (fun ⟨⟨h1, h2⟩, h3⟩ => Or.inl ⟨h1, h2, h3⟩) Or.inr

private theorem validTree_false_sub {α : Type u} {m n : ℕ} {t : InfTree (ExtLetter α m n)}
    {ρ : List Bool → Fin (2 ^ m)}
    (hstep : ∀ u, (validTree α m n).Tr (ρ u) (t u) (ρ (u ++ [false])) (ρ (u ++ [true])))
    {u : List Bool} {x : Fin m} (hF : (BitString.equivFin m).symm (ρ u) x = false) (w : List Bool) :
    (BitString.equivFin m).symm (ρ (u ++ w)) x = false ∧ (t (u ++ w)).vars x = false := by
  induction w using List.reverseRecOn with
  | nil => simpa only [List.append_nil] using ⟨hF, ((validTree_tr_spec (hstep u) x).1 hF).1⟩
  | append_singleton w b ih =>
    rw [← List.append_assoc]
    have hb : (BitString.equivFin m).symm (ρ (u ++ w ++ [b])) x = false := by
      cases b
      · exact ((validTree_tr_spec (hstep (u ++ w)) x).1 ih.1).2.1
      · exact ((validTree_tr_spec (hstep (u ++ w)) x).1 ih.1).2.2
    exact ⟨hb, ((validTree_tr_spec (hstep (u ++ w ++ [b])) x).1 hb).1⟩

private theorem validTree_prio_eq_one {α : Type u} {m n : ℕ} {st : Fin (2 ^ m)} {x : Fin m}
    (hx : (BitString.equivFin m).symm st x = true) : (validTree α m n).prio st = 1 := by
  have hall : ((List.finRange m).all fun y => !(BitString.equivFin m).symm st y) = false := by
    cases h : (List.finRange m).all fun y => !(BitString.equivFin m).symm st y
    · rfl
    · rw [List.all_eq_true] at h
      have := h x (List.mem_finRange x)
      rw [hx] at this
      exact Bool.noConfusion this
  simp only [validTree, hall, Bool.false_eq_true, ↓reduceIte]

private theorem validTree_coord_prefix (u v : List Bool) :
    (if decide (u <+: v) then
      (decide (u = v) && !decide (u ++ [false] <+: v) && !decide (u ++ [true] <+: v)) ||
        (!decide (u = v) && (decide (u ++ [false] <+: v) != decide (u ++ [true] <+: v)))
    else
      !decide (u = v) && !decide (u ++ [false] <+: v) && !decide (u ++ [true] <+: v)) = true := by
  by_cases hpref : u <+: v
  · by_cases heq : u = v
    · subst heq
      have hno : ∀ b : Bool, ¬ (u ++ [b] <+: u) := fun b h => by
        have := h.length_le
        simp at this
      simp [hno false, hno true]
    · obtain ⟨_ | ⟨b, rest⟩, hw⟩ := hpref
      · exact absurd (by simpa using hw) heq
      · cases b <;> simp [List.prefix_append, ← hw]
  · have hno : ∀ b : Bool, ¬ (u ++ [b] <+: v) := fun b h =>
      hpref ((List.prefix_append u [b]).trans h)
    have hne : u ≠ v := fun h => hpref (h ▸ List.prefix_refl u)
    simp [hpref, hne, hno false, hno true]

private theorem validTree_language_eq (α : Type u) (m n : ℕ) :
    (validTree α m n).language = {t : InfTree (ExtLetter α m n) | Formula.ValidTree t} := by
  classical
  ext t
  change t ∈ (validTree α m n).language ↔ Formula.ValidTree t
  rw [Formula.validTree_iff]
  constructor
  · rintro ⟨ρ, ⟨hstart, hstep⟩, hpar⟩
    let S (u : List Bool) : Fin m → Bool := (BitString.equivFin m).symm (ρ u)
    have hS0 : ∀ x, S [] x = true := by
      simpa only [validTree, Set.mem_ofPred_eq, List.all_eq_true, List.mem_finRange,
        true_implies] using hstart
    intro x
    have hex : ∃ u : List Bool, (t u).vars x = true := by
      by_contra hnone
      push Not at hnone
      obtain ⟨π, hπ⟩ := exists_branch_of_step
        (P := fun u => S u x = true) (R := fun _ _ => True) (hS0 x) fun u hSu => by
          rcases (validTree_tr_spec (hstep u) x).2 hSu with ⟨hT, _⟩ | ⟨_, hne⟩
          · exact absurd hT (hnone u)
          · by_cases hL : S (u ++ [false]) x = true
            · exact ⟨false, hL, trivial⟩
            · exact ⟨true, Bool.eq_true_of_not_eq_false fun hR =>
                hne ((Bool.eq_false_iff.mpr hL).trans hR.symm), trivial⟩
      obtain ⟨p, ⟨r, hr⟩, hinf, _⟩ := hpar π
      obtain ⟨k, _, hpk⟩ := Filter.frequently_atTop.mp hinf 0
      exact absurd ((validTree_prio_eq_one (α := α) (n := n) (hπ k).1).symm.trans hpk) (by omega)
    obtain ⟨u₀, hu₀⟩ := hex
    have hanc : ∀ {u₁ u₂}, u₁ <+: u₂ → S u₂ x = true ∨ (t u₂).vars x = true → S u₁ x = true := by
      rintro u₁ _ ⟨w, rfl⟩ hT
      cases hS : S u₁ x
      · exact hT.elim (fun h => Bool.noConfusion (h.symm.trans (validTree_false_sub hstep hS w).1))
          (fun h => Bool.noConfusion (h.symm.trans (validTree_false_sub hstep hS w).2))
      · rfl
    have hS_uniq : ∀ u₁ u₂, u₁.length = u₂.length → S u₁ x = true → S u₂ x = true → u₁ = u₂ := by
      intro u₁
      induction u₁ using List.reverseRecOn with
      | nil => exact fun u₂ h _ _ => (List.eq_nil_of_length_eq_zero h.symm).symm
      | append_singleton p₁ b₁ ih =>
        intro u₂ h hS1 hS2
        cases u₂ using List.reverseRecOn with
        | nil => simp at h
        | append_singleton p₂ b₂ =>
          have hpS1 := hanc (List.prefix_append p₁ [b₁]) (Or.inl hS1)
          obtain rfl := ih p₂ (by simpa using h) hpS1
            (hanc (List.prefix_append p₂ [b₂]) (Or.inl hS2))
          rcases (validTree_tr_spec (hstep p₁) x).2 hpS1 with ⟨_, hL, hR⟩ | ⟨_, hdiff⟩
          · cases b₁ <;> exact Bool.noConfusion (by simpa only [S, hL, hR] using hS1)
          · cases b₁ <;> cases b₂ <;> first | rfl | exact absurd (hS1.trans hS2.symm) hdiff |
              exact absurd (hS2.trans hS1.symm) hdiff
    have hle : ∀ {u₁ u₂}, u₁.length ≤ u₂.length →
        (t u₁).vars x = true → (t u₂).vars x = true → u₁ = u₂ := by
      intro u₁ u₂ hlen hT₁ hT₂
      have htake : u₁ = u₂.take u₁.length := hS_uniq u₁ (u₂.take u₁.length)
        (List.length_take_of_le hlen).symm (hanc List.prefix_rfl (Or.inr hT₁))
        (hanc (List.take_prefix _ _) (Or.inr hT₂))
      cases hdrop : u₂.drop u₁.length with
      | nil => simpa only [← htake, hdrop, List.append_nil] using List.take_append_drop u₁.length u₂
      | cons b rest =>
        have hS1 := hanc (⟨rest, by
          rw [htake, List.append_assoc, List.singleton_append, ← hdrop,
            List.take_append_drop]⟩ : u₁ ++ [b] <+: u₂) (Or.inr hT₂)
        rcases (validTree_tr_spec (hstep u₁) x).2 (hanc List.prefix_rfl (Or.inr hT₁)) with
          ⟨_, hL, hR⟩ | ⟨hF, _⟩
        · cases b <;> exact Bool.noConfusion (by simpa only [S, hL, hR] using hS1)
        · exact Bool.noConfusion (hT₁.symm.trans hF)
    exact ⟨u₀, hu₀, fun u hu => (le_total u.length u₀.length).elim
      (fun h => hle h hu hu₀) (fun h => (hle h hu₀ hu).symm)⟩
  · intro hall
    choose v hv huniq using hall
    let ρ : InfTree (Fin (2 ^ m)) := fun u => BitString.equivFin m (fun x => decide (u <+: v x))
    refine ⟨ρ, ⟨by simpa only [validTree, ρ, Set.mem_ofPred_eq, Equiv.symm_apply_apply,
        List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] using
        fun _ => List.nil_prefix, fun u => ?_⟩, fun π => ?_⟩
    · simp only [validTree, ρ, Equiv.symm_apply_apply, List.all_eq_true, List.mem_finRange,
        true_implies]
      intro x
      rw [(Bool.eq_iff_iff (a := (t u).vars x) (b := decide (u = v x))).mpr
        ⟨fun h => decide_eq_true (huniq x u h), fun h => of_decide_eq_true h ▸ hv x⟩]
      exact validTree_coord_prefix u (v x)
    · let M := Finset.univ.sup (fun x : Fin m => (v x).length) + 1
      have hprio2 : ∀ k ≥ M, (validTree α m n).prio (ρ (branchPrefix π k)) = 2 := fun k hk => by
        suffices hall_true : ((List.finRange m).all fun x =>
            !decide (branchPrefix π k <+: v x)) = true by
          simp only [validTree, ρ, Equiv.symm_apply_apply, hall_true, ↓reduceIte]
        simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true',
          decide_eq_false_iff_not]
        intro x hpref
        have hlen := length_branchPrefix π k ▸ hpref.length_le
        have hleM := Finset.le_sup (f := fun y : Fin m => (v y).length) (Finset.mem_univ x)
        omega
      exact ⟨2, ⟨1, rfl⟩, Filter.frequently_atTop.mpr fun N =>
        ⟨max N M, le_max_left _ _, hprio2 _ (le_max_right _ _)⟩,
        Filter.eventually_atTop.mpr ⟨M, fun k hk => le_of_eq (hprio2 k hk)⟩⟩

/-- Computable 2-state safety parity tree automaton (all priorities `0`) checking that every node
where variable `x` is marked has its `b`-child marked with variable `y`. -/
private def succSafety (α : Type u) (m n : ℕ) (b : Bool) (x y : Fin m) :
    ParityTreeAutomaton (Fin 2) (ExtLetter α m n) where
  start := {q | q.val = 0}
  Tr q e qL qR :=
    (((q.val == 0) || e.vars y) &&
      (if b then
        (qL.val == 0) && (qR.val == if e.vars x then 1 else 0)
      else
        (qL.val == if e.vars x then 1 else 0) && (qR.val == 0))) = true
  prio _ := 0

private local instance instDecidablePredSuccSafetyStart (α : Type u) (m n : ℕ) (b : Bool)
    (x y : Fin m) : DecidablePred (· ∈ (succSafety α m n b x y).start) := fun q =>
  inferInstanceAs (Decidable (q.val = 0))

private local instance instDecidableSuccSafetyTr (α : Type u) (m n : ℕ) (b : Bool)
    (x y : Fin m) : ∀ q a qL qR, Decidable ((succSafety α m n b x y).Tr q a qL qR) :=
  fun _ _ _ _ => inferInstanceAs (Decidable (_ = true))

private theorem succSafety_language_eq (α : Type u) (m n : ℕ) (b : Bool) (x y : Fin m) :
    (succSafety α m n b x y).language =
      {t : InfTree (ExtLetter α m n) |
        ∀ u, (t u).vars x = true → (t (u ++ [b])).vars y = true} := by
  ext t
  simp only [ParityTreeAutomaton.language, ParityTreeAutomaton.IsAcceptingRun,
    ParityTreeAutomaton.IsRun, succSafety, Set.mem_ofPred_eq, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq]
  constructor
  · rintro ⟨ρ, ⟨_, htr⟩, _⟩ u hux
    have hu := (htr u).2
    have hchild : (ρ (u ++ [b])).val = 1 := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, hux] at hu
        exact hu.1
      · simp only [↓reduceIte, Bool.and_eq_true, beq_iff_eq, hux] at hu
        exact hu.2
    rcases (htr (u ++ [b])).1 with h0 | hy
    · omega
    · exact hy
  · intro hall
    let ρ : InfTree (Fin 2) := fun u =>
      match u.reverse with
      | [] => ⟨0, by omega⟩
      | c :: rev => if c == b && (t rev.reverse).vars x then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hρ_app : ∀ u c, (ρ (u ++ [c])).val = if c == b && (t u).vars x then 1 else 0 := by
      intro u c
      simp only [ρ, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, List.reverse_reverse]
      split_ifs <;> rfl
    refine ⟨ρ, ⟨rfl, fun u => ⟨?_, ?_⟩⟩, fun _ =>
      ⟨0, Even.zero, Frequently.of_forall fun _ => rfl, Eventually.of_forall fun _ => le_rfl⟩⟩
    · cases hu : u using List.reverseRecOn with
      | nil => exact Or.inl rfl
      | append_singleton w c =>
        rw [hρ_app]
        by_cases hcb : (c == b && (t w).vars x) = true
        · right
          simp only [Bool.and_eq_true, beq_iff_eq] at hcb
          rw [hcb.1]
          exact hall w hcb.2
        · left
          rw [ite_eq_right hcb]
    · cases b <;> cases hx : (t u).vars x <;> simp [hρ_app, hx]

/-- Computable `O(2)` decidability of `(A.map f).Tr` when every fiber of `f` is indexed by
`Bool`. -/
private def decidableMapBoolLift {Q α β : Type*} (A : ParityTreeAutomaton Q α)
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)]
    (f : α → β) (lift : β → Bool → α) (bitOf : α → Bool)
    (hlift : ∀ b bit, f (lift b bit) = b) (hret : ∀ a, lift (f a) (bitOf a) = a) :
    ∀ q b qL qR, Decidable ((A.map f).Tr q b qL qR) := fun q b qL qR =>
  decidable_of_iff (A.Tr q (lift b false) qL qR ∨ A.Tr q (lift b true) qL qR) <| by
    constructor
    · rintro (h | h)
      · exact ⟨lift b false, hlift b false, h⟩
      · exact ⟨lift b true, hlift b true, h⟩
    · rintro ⟨a, rfl, ha⟩
      have h := hret a
      cases hb : bitOf a
      · rw [hb] at h
        exact Or.inl (by rwa [h])
      · rw [hb] at h
        exact Or.inr (by rwa [h])

/-- Computable decidability of `(A.map ExtLetter.letter).Tr` on `ExtLetter α 0 0`. -/
private def decidableMapUnext {Q : Type*} {α : Type u}
    (A : ParityTreeAutomaton Q (ExtLetter α 0 0))
    [∀ q a qL qR, Decidable (A.Tr q a qL qR)] :
    ∀ q a qL qR, Decidable ((A.map ExtLetter.letter).Tr q a qL qR) := fun q a qL qR =>
  decidable_of_iff (A.Tr q ⟨a, Fin.elim0, Fin.elim0⟩ qL qR) <| by
    constructor
    · intro h
      exact ⟨⟨a, Fin.elim0, Fin.elim0⟩, rfl, h⟩
    · rintro ⟨⟨a', v, s⟩, rfl, h⟩
      rw [Subsingleton.elim v Fin.elim0, Subsingleton.elim s Fin.elim0] at h
      exact h

/-- **Computable `S2S` → `ParityTreeAutomaton` compiler** ([Rabin1969], [Thomas1997] Theorem 6.7):
translates any `S2S.Formula α m n` over an alphabet with decidable equality into an equivalent
computable finite `ParityTreeAutomaton` over `ExtLetter α m n`, reusing
`ParityTreeAutomaton.union`, `ParityTreeAutomaton.map`, `ParityTreeAutomaton.compl`, and
`ParityTreeAutomaton.inter`. -/
@[nospecialize]
def formulaToParityTree {α : Type u} [DecidableEq α] :
    {m n : ℕ} → Formula α m n → DecidableParityTree (ExtLetter α m n)
  | m, n, .letter a x =>
    let A := ((validTree α m n).interSafety
      (ParityTreeAutomaton.forallNode fun e : ExtLetter α m n =>
        !e.vars x || decide (e.letter = a))).reindex finProdFinEquiv
    ⟨2 ^ m * 1, A, inferInstance, inferInstance⟩
  | m, n, .succ b x y =>
    let A := ((validTree α m n).interSafety (succSafety α m n b x y)).reindex finProdFinEquiv
    ⟨2 ^ m * 2, A, inferInstance, inferInstance⟩
  | m, n, .mem x X =>
    let A := ((validTree α m n).interSafety
      (ParityTreeAutomaton.forallNode fun e : ExtLetter α m n =>
        !e.vars x || e.sets X)).reindex finProdFinEquiv
    ⟨2 ^ m * 1, A, inferInstance, inferInstance⟩
  | _, _, .falsum =>
    ⟨0, ParityTreeAutomaton.bot, inferInstance, inferInstance⟩
  | 0, _, .imp φ ψ =>
    let Dφ := formulaToParityTree φ
    let Dψ := formulaToParityTree ψ
    letI := Dφ.decStart
    letI := Dφ.decTr
    letI := Dψ.decStart
    letI := Dψ.decTr
    let A := (Dφ.automaton.compl.union Dψ.automaton).reindex finSumFinEquiv
    ⟨Dφ.automaton.complNumStates + Dψ.numStates, A, inferInstance, inferInstance⟩
  | m + 1, n, .imp φ ψ =>
    let Dφ := formulaToParityTree φ
    let Dψ := formulaToParityTree ψ
    letI := Dφ.decStart
    letI := Dφ.decTr
    letI := Dψ.decStart
    letI := Dψ.decTr
    let U := (Dφ.automaton.compl.union Dψ.automaton).reindex finSumFinEquiv
    let A := (validTree α (m + 1) n).inter U
    ⟨(validTree α (m + 1) n).interNumStates U, A, inferInstance, inferInstance⟩
  | m, n, .ex φ =>
    let Dφ := formulaToParityTree φ
    letI := Dφ.decStart
    letI := Dφ.decTr
    ⟨Dφ.numStates, Dφ.automaton.map ExtLetter.dropVar, Dφ.decStart,
      decidableMapBoolLift Dφ.automaton ExtLetter.dropVar
        (fun e bit => ⟨e.letter, Fin.snoc e.vars bit, e.sets⟩)
        (fun e => e.vars (Fin.last m))
        (fun ⟨_, _, _⟩ _ => by simp only [ExtLetter.dropVar, Fin.init_snoc])
        (fun ⟨_, _, _⟩ => by simp only [ExtLetter.dropVar, Fin.snoc_init_self])⟩
  | m, n, .exSet φ =>
    let Dφ := formulaToParityTree φ
    letI := Dφ.decStart
    letI := Dφ.decTr
    ⟨Dφ.numStates, Dφ.automaton.map ExtLetter.dropSet, Dφ.decStart,
      decidableMapBoolLift Dφ.automaton ExtLetter.dropSet
        (fun e bit => ⟨e.letter, e.vars, Fin.snoc e.sets bit⟩)
        (fun e => e.sets (Fin.last n))
        (fun ⟨_, _, _⟩ _ => by simp only [ExtLetter.dropSet, Fin.init_snoc])
        (fun ⟨_, _, _⟩ => by simp only [ExtLetter.dropSet, Fin.snoc_init_self])⟩

/-- Correctness of the computable `S2S` → `ParityTreeAutomaton` compiler for all open formulas. -/
theorem formulaToParityTree_language_eq {α : Type u} [DecidableEq α] :
    ∀ {m n : ℕ} (φ : Formula α m n),
      (formulaToParityTree φ).automaton.language = φ.extLanguage
  | m, n, .letter a x => by
    rw [formulaToParityTree, ParityTreeAutomaton.language_reindex,
      ParityTreeAutomaton.language_interSafety _ _ (fun _ => rfl),
      validTree_language_eq, ParityTreeAutomaton.language_forallNode, Formula.extLanguage_letter]
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine forall_congr' fun u => ?_
    cases (t u).vars x <;> simp
  | m, n, .succ b x y => by
    rw [formulaToParityTree, ParityTreeAutomaton.language_reindex,
      ParityTreeAutomaton.language_interSafety _ _ (fun _ => rfl),
      validTree_language_eq, succSafety_language_eq, Formula.extLanguage_succ]
  | m, n, .mem x X => by
    rw [formulaToParityTree, ParityTreeAutomaton.language_reindex,
      ParityTreeAutomaton.language_interSafety _ _ (fun _ => rfl),
      validTree_language_eq, ParityTreeAutomaton.language_forallNode, Formula.extLanguage_mem]
    congr 1
    ext t
    simp only [Set.mem_ofPred_eq, Bool.or_eq_true, Bool.not_eq_true']
    refine forall_congr' fun u => ?_
    cases (t u).vars x <;> simp
  | _, _, .falsum => by
    rw [formulaToParityTree, ParityTreeAutomaton.language_bot, Formula.extLanguage_falsum]
  | 0, n, .imp φ ψ => by
    rw [formulaToParityTree]
    dsimp only
    rw [ParityTreeAutomaton.language_reindex, ParityTreeAutomaton.language_union,
      ParityTreeAutomaton.language_compl, formulaToParityTree_language_eq φ,
      formulaToParityTree_language_eq ψ, Formula.extLanguage_imp]
    have huniv : {t : InfTree (ExtLetter α 0 n) | Formula.ValidTree t} = Set.univ :=
      Set.eq_univ_of_forall fun _ => ⟨Fin.elim0, fun _ x => x.elim0⟩
    rw [huniv, Set.univ_inter]
  | m + 1, n, .imp φ ψ => by
    rw [formulaToParityTree]
    dsimp only
    rw [ParityTreeAutomaton.language_inter, validTree_language_eq,
      ParityTreeAutomaton.language_reindex, ParityTreeAutomaton.language_union,
      ParityTreeAutomaton.language_compl, formulaToParityTree_language_eq φ,
      formulaToParityTree_language_eq ψ, Formula.extLanguage_imp]
  | _, _, .ex φ => by
    rw [formulaToParityTree]
    dsimp only
    rw [ParityTreeAutomaton.language_map, formulaToParityTree_language_eq φ, Formula.extLanguage_ex]
  | _, _, .exSet φ => by
    rw [formulaToParityTree]
    dsimp only
    rw [ParityTreeAutomaton.language_map, formulaToParityTree_language_eq φ,
      Formula.extLanguage_exSet]

/-- Computable compiler from an `S2S` sentence `φ : Sentence α` to an equivalent
`DecidableParityTree α`. -/
def sentenceToParityTree {α : Type u} [DecidableEq α] (φ : Sentence α) :
    DecidableParityTree α :=
  let D := formulaToParityTree φ
  letI := D.decStart
  letI := D.decTr
  ⟨D.numStates, D.automaton.map ExtLetter.letter, D.decStart, decidableMapUnext D.automaton⟩

/-- Correctness of `sentenceToParityTree`. -/
theorem sentenceToParityTree_language_eq {α : Type u} [DecidableEq α] (φ : Sentence α) :
    (sentenceToParityTree φ).automaton.language = φ.language := by
  rw [sentenceToParityTree]
  dsimp only
  rw [ParityTreeAutomaton.language_map, formulaToParityTree_language_eq,
    ← Formula.sentence_language_eq_map]

/-- Every `S2S`-definable language of infinite binary trees is parity-tree regular (for an
arbitrary alphabet `α : Type u`). -/
theorem Definable.isParityTreeRegular {α : Type u} {L : Set (InfTree α)} (h : Definable L) :
    IsParityTreeRegular L := by
  classical
  obtain ⟨φ, rfl⟩ := h
  exact ⟨Fin (sentenceToParityTree φ).numStates, inferInstance,
    (sentenceToParityTree φ).automaton, sentenceToParityTree_language_eq φ⟩

/-! ### Part 3: Converse translation (`IsParityTreeRegular → Definable`) and Theorem 6.7 -/

open scoped Classical in
open Formula in
/-- `S2S` sentence describing accepting runs of a finite `ParityTreeAutomaton (Fin k) α` over a
finite alphabet `α` ([Rabin1969], [Thomas1997] Theorem 6.7). -/
noncomputable def parityTreeSentence {α : Type u} [Fintype α] {k : ℕ}
    (A : ParityTreeAutomaton (Fin k) α) : Sentence α :=
  let M : ℕ := Finset.univ.sup A.prio
  let partition : Formula α 0 k :=
    all (and (iSup Finset.univ fun q : Fin k => mem (Fin.last 0) q)
      (iInf Finset.univ fun q₁ : Fin k =>
        iInf Finset.univ fun q₂ : Fin k =>
          if q₁ = q₂ then top
          else not (and (mem (Fin.last 0) q₁) (mem (Fin.last 0) q₂))))
  let rootStart : Formula α 0 k :=
    all (imp (root (Fin.last 0))
      (iSup (Finset.univ.filter fun q : Fin k => q ∈ A.start) fun q => mem (Fin.last 0) q))
  let transOk : Formula α 0 k :=
    all (all (all
      (imp (succ false (Fin.last 0).castSucc.castSucc (Fin.last 1).castSucc)
        (imp (succ true (Fin.last 0).castSucc.castSucc (Fin.last 2))
          (iInf Finset.univ fun q : Fin k =>
            iInf Finset.univ fun a : α =>
              imp (and (mem (Fin.last 0).castSucc.castSucc q)
                  (letter a (Fin.last 0).castSucc.castSucc))
                (iSup Finset.univ fun qL : Fin k =>
                  iSup Finset.univ fun qR : Fin k =>
                    if A.Tr q a qL qR then
                      and (mem (Fin.last 1).castSucc qL) (mem (Fin.last 2) qR)
                    else falsum))))))
  let parityOnBranches : Formula α 0 k :=
    allSet (imp (isBranch (Fin.last k))
      (iSup (Finset.range (M / 2 + 1)) fun e =>
        let infEq : Formula α 0 (k + 1) :=
          all (imp (mem (Fin.last 0) (Fin.last k))
            (ex (and (mem (Fin.last 1) (Fin.last k))
              (and (isPrefix (Fin.last 0).castSucc (Fin.last 1))
                (iSup (Finset.univ.filter fun q : Fin k => A.prio q = 2 * e) fun q =>
                  mem (Fin.last 1) q.castSucc)))))
        let evLe : Formula α 0 (k + 1) :=
          ex (and (mem (Fin.last 0) (Fin.last k))
            (all (imp (and (mem (Fin.last 1) (Fin.last k))
                (isPrefix (Fin.last 0).castSucc (Fin.last 1)))
              (iSup (Finset.univ.filter fun q : Fin k => A.prio q ≤ 2 * e) fun q =>
                mem (Fin.last 1) q.castSucc))))
        and infEq evLe))
  exSets (and partition (and rootStart (and transOk parityOnBranches)))

/-- `parityTreeSentence A` defines the exact language `A.language`. -/
theorem parityTreeSentence_language {α : Type u} [Fintype α] {k : ℕ}
    (A : ParityTreeAutomaton (Fin k) α) :
    (parityTreeSentence A).language = A.language := by
  classical
  let M : ℕ := Finset.univ.sup A.prio
  ext t
  simp only [Sentence.language, Sentence.Realize, parityTreeSentence, Formula.realize_exSets,
    Formula.realize_and, Formula.realize_all, Formula.realize_allSet, Formula.realize_ex,
    Formula.realize_imp, Formula.realize_iInf, Formula.realize_iSup, Formula.realize_mem,
    Formula.realize_root, Formula.realize_succ, Formula.realize_letter,
    Formula.realize_isBranch, Formula.realize_isPrefix, Fin.snoc_last, Fin.snoc_castSucc,
    Finset.mem_univ, Finset.mem_filter, Finset.mem_range, true_and, true_implies]
  constructor
  · rintro ⟨W, hpart, hroot, htrans, hpar⟩
    have hex_q : ∀ u : List Bool, ∃ q : Fin k, u ∈ W q := fun u => (hpart u).1
    choose ρ hρ using hex_q
    have huniq_q : ∀ u q, u ∈ W q → q = ρ u := by
      intro u q hq
      by_contra hne
      have hdisj := (hpart u).2 q (ρ u)
      rw [ite_eq_right hne] at hdisj
      simp only [Formula.realize_not, Formula.realize_and, Formula.realize_mem,
        Fin.snoc_last] at hdisj
      exact hdisj ⟨hq, hρ u⟩
    refine ⟨ρ, ⟨?_, fun u => ?_⟩, fun π => ?_⟩
    · obtain ⟨q, hqs, hq0⟩ := hroot [] rfl
      rwa [← huniq_q [] q hq0]
    · have htu := htrans u (u ++ [false]) (u ++ [true]) rfl rfl (ρ u) (t u) ⟨hρ u, rfl⟩
      obtain ⟨qL, qR, hq⟩ := htu
      by_cases htr : A.Tr (ρ u) (t u) qL qR
      · rw [ite_eq_left htr] at hq
        simp only [Formula.realize_and, Formula.realize_mem, Fin.snoc_last, Fin.snoc_castSucc] at hq
        rw [← huniq_q (u ++ [false]) qL hq.1, ← huniq_q (u ++ [true]) qR hq.2]
        exact htr
      · rw [ite_eq_right htr] at hq
        exact False.elim hq
    · obtain ⟨e, _, hinf, ⟨z, hzB, hbd⟩⟩ := hpar (Set.range (branchPrefix π)) ⟨π, rfl⟩
      obtain ⟨N, rfl⟩ := hzB
      refine ⟨2 * e, ⟨e, by omega⟩, Filter.frequently_atTop.mpr fun N' => ?_,
        Filter.eventually_atTop.mpr ⟨N, fun j hj => ?_⟩⟩
      · obtain ⟨y, ⟨j, rfl⟩, hpref, q, hqp, hyq⟩ := hinf (branchPrefix π N') ⟨N', rfl⟩
        rw [branchPrefix_isPrefix_iff] at hpref
        rw [huniq_q (branchPrefix π j) q hyq] at hqp
        exact ⟨j, hpref, hqp⟩
      · obtain ⟨q, hqp, hyq⟩ := hbd (branchPrefix π j)
          ⟨⟨j, rfl⟩, (branchPrefix_isPrefix_iff π N j).mpr hj⟩
        rw [huniq_q (branchPrefix π j) q hyq] at hqp
        exact hqp
  · rintro ⟨ρ, ⟨hstart, hstep⟩, hpar⟩
    refine ⟨fun q => {u | ρ u = q}, ?_, ?_, ?_, ?_⟩
    · intro u
      refine ⟨⟨ρ u, rfl⟩, fun q₁ q₂ => ?_⟩
      by_cases h : q₁ = q₂
      · simp [h]
      · simp only [h, ↓reduceIte, Formula.realize_not, Formula.realize_and, Formula.realize_mem,
          Fin.snoc_last, Set.mem_ofPred_eq]
        rintro ⟨rfl, h2⟩
        exact h h2
    · intro u hu
      subst hu
      exact ⟨ρ [], hstart, rfl⟩
    · rintro u _ _ rfl rfl q a ⟨hq, ha⟩
      simp only [Set.mem_ofPred_eq] at hq
      subst hq
      subst ha
      refine ⟨ρ (u ++ [false]), ρ (u ++ [true]), ?_⟩
      rw [ite_eq_left (hstep u)]
      simp only [Formula.realize_and, Formula.realize_mem, Fin.snoc_last, Fin.snoc_castSucc,
        Set.mem_ofPred_eq, and_self]
    · rintro B ⟨π, rfl⟩
      obtain ⟨p, ⟨e, he⟩, hinf, hbd⟩ := hpar π
      rw [Filter.frequently_atTop] at hinf
      rw [Filter.eventually_atTop] at hbd
      obtain ⟨N, hN⟩ := hbd
      have hp : p = 2 * e := by omega
      subst hp
      obtain ⟨k₀, _, hk₀⟩ := hinf 0
      have he_lt : e < M / 2 + 1 := by
        have hleM : 2 * e ≤ M := hk₀ ▸ Finset.le_sup (Finset.mem_univ (ρ (branchPrefix π k₀)))
        omega
      refine ⟨e, he_lt, ?_, ⟨branchPrefix π N, ⟨N, rfl⟩, ?_⟩⟩
      · rintro x ⟨i, rfl⟩
        obtain ⟨j, hij, hpj⟩ := hinf i
        exact ⟨branchPrefix π j, ⟨j, rfl⟩, (branchPrefix_isPrefix_iff π i j).mpr hij,
          ρ (branchPrefix π j), hpj, rfl⟩
      · rintro y ⟨⟨j, rfl⟩, hpref⟩
        rw [branchPrefix_isPrefix_iff] at hpref
        exact ⟨ρ (branchPrefix π j), hN j hpref, rfl⟩

/-- Every parity-tree regular language over a finite alphabet is `S2S`-definable. -/
theorem definable_of_isParityTreeRegular {α : Type u} [Finite α] {L : Set (InfTree α)}
    (h : IsParityTreeRegular L) : Definable L := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨Q, _, A, rfl⟩ := h
  have : Fintype Q := Fintype.ofFinite Q
  let A' := A.reindex (Fintype.equivFin Q)
  exact ⟨parityTreeSentence A',
    (parityTreeSentence_language A').trans (ParityTreeAutomaton.language_reindex _ A)⟩

/-- **Rabin's Theorem for parity tree automata** ([Rabin1969], [Thomas1997] §6.3, Theorem 6.7):
over a finite alphabet, an infinite binary tree language is `S2S`-definable if and only if it is
recognized by a finite parity tree automaton. -/
theorem definable_iff_isParityTreeRegular {α : Type u} [Finite α] {L : Set (InfTree α)} :
    Definable L ↔ IsParityTreeRegular L :=
  ⟨Definable.isParityTreeRegular, definable_of_isParityTreeRegular⟩

/-- **Rabin's Theorem for Rabin tree automata** ([Rabin1969], [Thomas1997] §6.3, Theorem 6.7):
over a finite alphabet, an infinite binary tree language is `S2S`-definable if and only if it is
recognized by a finite Rabin tree automaton. -/
theorem definable_iff_isRabinTreeRegular {α : Type u} [Finite α] {L : Set (InfTree α)} :
    Definable L ↔ IsRabinTreeRegular L :=
  definable_iff_isParityTreeRegular.trans isParityTreeRegular_iff_isRabinTreeRegular

/-! ### Part 4: Theorem 6.8 — Computable Decidability of `S2S` -/

/-- **Computable `S2S` satisfiability decision procedure** ([Rabin1969], [Thomas1997] §6.3,
Theorem 6.8): compiles `φ : Sentence α` into a `ParityTreeAutomaton` and invokes
`ParityTreeAutomaton.decideNonempty` (`CslibFrontier.Computability.Automata.Tree.Infinite`,
Zielonka's solver). -/
def s2sSatTest {α : Type u} [Fintype α] [DecidableEq α] (φ : Sentence α) : Bool :=
  (sentenceToParityTree φ).automaton.decideNonempty

/-- Soundness and completeness of `s2sSatTest` ([Rabin1969], [Thomas1997] Theorem 6.8). -/
theorem s2sSatTest_eq_true_iff {α : Type u} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    s2sSatTest φ = true ↔ φ.language.Nonempty := by
  rw [s2sSatTest, ParityTreeAutomaton.decideNonempty_eq_true_iff, sentenceToParityTree_language_eq]

/-- **Computable `S2S` validity decision procedure** ([Rabin1969], [Thomas1997] §6.3, Theorem 6.8):
`φ` holds on all infinite binary `α`-trees iff `¬ φ` is unsatisfiable. -/
def s2sValidTest {α : Type u} [Fintype α] [DecidableEq α] (φ : Sentence α) : Bool :=
  !s2sSatTest (.imp φ .falsum)

/-- Soundness and completeness of `s2sValidTest` ([Rabin1969], [Thomas1997] Theorem 6.8). -/
theorem s2sValidTest_eq_true_iff {α : Type u} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    s2sValidTest φ = true ↔ φ.language = Set.univ := by
  rw [s2sValidTest, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, s2sSatTest_eq_true_iff]
  constructor
  · intro h
    refine Set.eq_univ_of_forall fun t => ?_
    by_contra hnt
    exact h ⟨t, hnt⟩
  · rintro h ⟨t, ht⟩
    have ht' : t ∈ φ.language := h.symm ▸ trivial
    exact ht ht'

/-- Computable decidability of `S2S` satisfiability over any finite decidable alphabet
([Rabin1969], [Thomas1997] Theorem 6.8). -/
def decidableS2SSatisfiable {α : Type u} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    Decidable φ.language.Nonempty :=
  decidable_of_iff (s2sSatTest φ = true) (s2sSatTest_eq_true_iff φ)

/-- Computable decidability of `S2S` validity over any finite decidable alphabet
([Rabin1969], [Thomas1997] Theorem 6.8). -/
def decidableS2SValid {α : Type u} [Fintype α] [DecidableEq α] (φ : Sentence α) :
    Decidable (φ.language = Set.univ) :=
  decidable_of_iff (s2sValidTest φ = true) (s2sValidTest_eq_true_iff φ)

/-- **Computable decidability of the pure monadic second-order theory `S2S`** of the unlabeled
infinite binary tree `({0, 1}^*, S_0, S_1)` ([Rabin1969], [Thomas1997] §6.3, Theorem 6.8). -/
def decidableS2STheory (φ : Sentence Unit) : Decidable (φ.Realize (fun _ => ())) :=
  decidable_of_iff (s2sSatTest φ = true) <| by
    rw [s2sSatTest_eq_true_iff]
    constructor
    · rintro ⟨t, ht⟩
      have hteq : t = fun _ => () := funext fun _ => Subsingleton.elim _ _
      exact hteq ▸ ht
    · intro h
      exact ⟨fun _ => (), h⟩

/-! ### Part 5: Non-vacuity and boundary witnesses -/

/-- Witness: every node in `({0, 1}^*, S_0, S_1)` has a left child (`∀ x, ∃ y, S_0(x, y)`). -/
private example :
    Sentence.Realize
      (Formula.all (Formula.ex (Formula.succ false (Fin.last 0).castSucc (Fin.last 1))) :
        Sentence Unit) (fun _ => ()) := by
  simp only [Sentence.Realize, Formula.realize_all, Formula.realize_ex, Formula.realize_succ,
    Fin.snoc_last, Fin.snoc_castSucc]
  exact fun u => ⟨u ++ [false], rfl⟩

/-- Counterexample: no node in `({0, 1}^*, S_0, S_1)` is its own left child. -/
private example :
    ¬ Sentence.Realize
      (Formula.ex (Formula.succ false (Fin.last 0) (Fin.last 0)) : Sentence Unit)
      (fun _ => ()) := by
  simp only [Sentence.Realize, Formula.realize_ex, Formula.realize_succ, Fin.snoc_last]
  rintro ⟨u, hu⟩
  have := congrArg List.length hu
  simp at this

/-- Witness: the constant `true` tree is a regular infinite binary tree. -/
private example : InfTree.IsRegularTree (fun _ : List Bool => true) :=
  InfTree.isRegularTree_ofGenerator () (fun _ => true) id id

end Cslib.Logic.S2S
