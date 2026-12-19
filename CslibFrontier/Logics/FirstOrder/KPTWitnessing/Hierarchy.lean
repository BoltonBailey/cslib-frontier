/-
Copyright (c) 2026 Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.FirstOrder.KPTWitnessing.Protocol
import CslibFrontier.Logics.FirstOrder.QuantifierFree
import CslibFrontier.Tactic.FirstOrder.Simp
import Mathlib.Data.Finset.Max

/-!
# Sharp Round-Count and Herbrand-Width Hierarchy Separations

This module proves three sharp hierarchy separations for KPT witnessing and Universal Herbrand
disjunctions:
1. A unary-chain KPT round hierarchy (`chainLang`, `chainTheory`, `chainFormula`) yielding a
   strict `(n + 1)`-vs-`n` separation for every `n` and a zero-axiom `1`-vs-`2` Drinker separation
   over `∅`.
2. A fixed-signature strict `k`-round KPT hierarchy over the single binary relation language
   `orderLang` (`noChainTheory`, `minElemFormula`, `chainStrategy`).
3. An arbitrary-width Universal Herbrand hierarchy over `finConstLang N` (`finConstDistinctTheory`,
   `distinctFromAllFormula`), where `N + 1` terms succeed and every `k ≤ N` fails.

## Main definitions

- `Cslib.Logic.FO.chainLang`, `Cslib.Logic.FO.chainTheory`, `Cslib.Logic.FO.chainFormula`,
  `Cslib.Logic.FO.chainWinningStrategy`, `Cslib.Logic.FO.chainModelStructure`: unary-chain
  hierarchy family yielding a zero-axiom one-versus-two separation at one predicate.
- `Cslib.Logic.FO.orderLang`, `Cslib.Logic.FO.noChainTheory`, `Cslib.Logic.FO.minElemFormula`,
  `Cslib.Logic.FO.chainStrategy`: fixed-signature family separating every round count.
- `Cslib.Logic.FO.finConstLang`, `Cslib.Logic.FO.finConstTerm`,
  `Cslib.Logic.FO.finConstDistinctTheory`, `Cslib.Logic.FO.distinctFromAllFormula`: arbitrary-width
  Herbrand disjunction hierarchy family.

## Main results

- `Cslib.Logic.FO.kpt_round_hierarchy_strict`, `Cslib.Logic.FO.kpt_one_vs_two_separation`,
  `Cslib.Logic.FO.kpt_strict_round_hierarchy`,
  `Cslib.Logic.FO.herbrand_finConst_width_separation`: sharp round-count and Herbrand-width
  separation theorems.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Logic.FO

open FirstOrder Language

/-! ### Part A: Unary-Chain KPT Hierarchy & Zero-Axiom `1`-vs-`2` Drinker Separation -/

/-- Purely relational language with `n` unary predicates `P₀, …, P_{n-1}` and zero functions. -/
@[expose] def chainLang (n : ℕ) : Language.{0, 0} where
  Functions _ := PEmpty
  Relations
    | 1 => Fin n
    | _ => PEmpty

private theorem chainLang_term_isVar {n : ℕ} {α : Type*} (t : (chainLang n).Term α) :
    ∃ a : α, t = Term.var a := by
  cases t with
  | var a => exact ⟨a, rfl⟩
  | func f _ => exact PEmpty.elim f

/-- Interpretation of the `j`-th unary predicate `P_j(u)` in a `chainLang n`-structure `M`. -/
@[expose] def chainHolds {n : ℕ} {M : Type*} [(chainLang n).Structure M] (j : Fin n) (u : M) :
    Prop :=
  @Structure.RelMap (chainLang n) M _ 1 j (fun _ => u)

/-- Unary atomic formula `P_j(u)` in `chainLang n`. -/
@[expose] def chainRel (n : ℕ) (j : Fin n) {α : Type} (u : α) : (chainLang n).Formula α :=
  BoundedFormula.rel (l := 1) j (fun _ => Term.var (Sum.inl u))

private theorem chainRel_isQF (n : ℕ) (j : Fin n) {α : Type} (u : α) :
    (chainRel n j u).IsQF :=
  (BoundedFormula.IsAtomic.rel (L := chainLang n) (l := 1) j _).isQF

private theorem realize_chainRel {n : ℕ} (j : Fin n) {α : Type} (u : α)
    {M : Type*} [(chainLang n).Structure M] (v : α → M) :
    (chainRel n j u).Realize v ↔ chainHolds j (v u) :=
  Iff.rfl

/-- Universal monotonicity axiom `∀ u, P_{j+1}(u) → P_j(u)` for `j : Fin (n - 1)`. -/
@[expose] def chainAxiom (n : ℕ) (j : Fin (n - 1)) : (chainLang n).Sentence :=
  ∀' (BoundedFormula.rel (l := 1) (⟨j.val + 1, by omega⟩ : Fin n)
        (fun _ => Term.var (Sum.inr 0)) ⟹
      BoundedFormula.rel (l := 1) (⟨j.val, by omega⟩ : Fin n)
        (fun _ => Term.var (Sum.inr 0)))

private theorem chainAxiom_isUniversal (n : ℕ) (j : Fin (n - 1)) :
    (chainAxiom n j).IsUniversal :=
  (BoundedFormula.IsQF.imp
    (BoundedFormula.IsAtomic.rel (L := chainLang n) (l := 1) _ _).isQF
    (BoundedFormula.IsAtomic.rel (L := chainLang n) (l := 1) _ _).isQF).isUniversal.all

private theorem realize_chainAxiom {n : ℕ} (j : Fin (n - 1))
    {M : Type*} [(chainLang n).Structure M] :
    M ⊨ chainAxiom n j ↔
      ∀ u : M,
        chainHolds (⟨j.val + 1, by omega⟩ : Fin n) u →
        chainHolds (⟨j.val, by omega⟩ : Fin n) u := by
  fo_simp [Sentence.Realize, chainAxiom, chainHolds, BoundedFormula.Realize]

/-- Universal theory asserting the linear inclusion chain `P_{n-1} ⊆ … ⊆ P₁ ⊆ P₀`. -/
@[expose] def chainTheory (n : ℕ) : (chainLang n).Theory :=
  Set.range (chainAxiom n)

/-- `chainTheory n` is a universal theory for every `n : ℕ`. -/
theorem chainTheory_isUniversal (n : ℕ) : (chainTheory n).IsUniversal :=
  ⟨fun _ ⟨j, hj⟩ => hj ▸ chainAxiom_isUniversal n j⟩

/-- At `n = 1`, `chainTheory 1` is the empty theory `∅`. -/
theorem chainTheory_one_eq_empty : chainTheory 1 = ∅ := by
  ext σ
  simp only [chainTheory, Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
  exact fun j => Fin.elim0 j

/-- Prefix conjunction `⋀_{j < m} (P_j(z) → P_j(y))` built explicitly for `m ≤ n`. -/
@[expose] def chainFormulaPrefix (n : ℕ) : (m : ℕ) → m ≤ n →
    (chainLang n).Formula ((Unit ⊕ Unit) ⊕ Unit)
  | 0, _ => ⊤
  | m + 1, hm =>
      chainFormulaPrefix n m (Nat.le_of_succ_le hm) ⊓
        (chainRel n ⟨m, hm⟩ (Sum.inr ()) ⟹ chainRel n ⟨m, hm⟩ (Sum.inl (Sum.inr ())))

/-- Quantifier-free formula `φ_n(x, y, z) := ⋀_{j < n} (P_j(z) → P_j(y))`. -/
@[expose] def chainFormula (n : ℕ) : (chainLang n).Formula ((Unit ⊕ Unit) ⊕ Unit) :=
  chainFormulaPrefix n n (le_refl n)

private theorem chainFormulaPrefix_isQF (n : ℕ) :
    ∀ (m : ℕ) (hm : m ≤ n), (chainFormulaPrefix n m hm).IsQF
  | 0, _ => BoundedFormula.IsQF.top
  | m + 1, hm =>
      BoundedFormula.IsQF.inf (chainFormulaPrefix_isQF n m (Nat.le_of_succ_le hm))
        (BoundedFormula.IsQF.imp (chainRel_isQF n ⟨m, hm⟩ _) (chainRel_isQF n ⟨m, hm⟩ _))

/-- `chainFormula n` is quantifier-free for every `n : ℕ`. -/
theorem chainFormula_isQF (n : ℕ) : (chainFormula n).IsQF :=
  chainFormulaPrefix_isQF n n (le_refl n)

private theorem realize_chainFormulaPrefix {n : ℕ} {M : Type*} [(chainLang n).Structure M]
    (v : (Unit ⊕ Unit) ⊕ Unit → M) :
    ∀ (m : ℕ) (hm : m ≤ n),
      (chainFormulaPrefix n m hm).Realize v ↔
        ∀ j : Fin n, j.val < m →
          chainHolds j (v (Sum.inr ())) →
          chainHolds j (v (Sum.inl (Sum.inr ())))
  | 0, _ => by
    fo_simp [chainFormulaPrefix]
    exact ⟨fun _ _ hj => absurd hj (Nat.not_lt_zero _), fun _ => trivial⟩
  | m + 1, hm => by
    fo_simp [chainFormulaPrefix, realize_chainFormulaPrefix v m (Nat.le_of_succ_le hm),
      realize_chainRel]
    refine ⟨fun ⟨hprev, hlast⟩ j hj => ?_,
      fun hall => ⟨fun j hj => hall j (by omega), hall ⟨m, hm⟩ (Nat.lt_succ_self m)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact hprev j hlt
    · exact (Fin.ext heq : j = ⟨m, hm⟩) ▸ hlast

/-- Realization of `chainFormula n` at `(x, y, z)`. -/
theorem realize_chainFormula {n : ℕ} {M : Type*} [(chainLang n).Structure M]
    (x y z : M) :
    (chainFormula n).Realize (Sum.elim (Sum.elim (fun _ => x) (fun _ => y)) (fun _ => z)) ↔
      ∀ j : Fin n, chainHolds j z → chainHolds j y := by
  unfold chainFormula
  rw [realize_chainFormulaPrefix]
  simp only [Fin.is_lt, forall_true_left, Sum.elim_inr, Sum.elim_inl]

private theorem chainTheory_mono_rel {n : ℕ} {M : Type*} [(chainLang n).Structure M]
    [M ⊨ chainTheory n] {i j : Fin n} (hij : i.val ≤ j.val) (u : M)
    (hj : chainHolds j u) :
    chainHolds i u := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  induction d generalizing j with
  | zero => exact (Fin.ext (by omega) : i = j) ▸ hj
  | succ d ih =>
    let step : Fin (n - 1) := ⟨i.val + d, by omega⟩
    have hstep := (realize_chainAxiom step).mp
      (Theory.realize_sentence_of_mem (chainTheory n) ⟨step, rfl⟩) u
    have hjEq : (⟨step.val + 1, by omega⟩ : Fin n) = j := Fin.ext (by dsimp [step]; omega)
    rw [hjEq] at hstep
    exact ih (j := ⟨i.val + d, by omega⟩) (Nat.le_add_right i.val d) (hstep hj) rfl

/-- `chainTheory n` entails the `∀ x ∃ y ∀ z` sentence for `chainFormula n`. -/
theorem chainTheory_models_forall_exists_forall (n : ℕ) :
    Theory.ModelsBoundedFormula.{0, 0, 0} (chainTheory n)
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit (chainFormula n)))) := by
  classical
  rw [Theory.models_sentence_iff]
  intro M
  fo_simp
  intro vx
  let hit : Finset (Fin n) := Finset.univ.filter fun j : Fin n => ∃ w : M, chainHolds j w
  have hnorm (y : M) (vz : Unit → M) :
      Sum.elim (Sum.elim vx (fun _ : Unit => y)) vz =
        Sum.elim (Sum.elim (fun _ => vx ()) (fun _ => y)) (fun _ => vz ()) := by
    funext a
    rcases a with (⟨⟩ | ⟨⟩) | ⟨⟩ <;> rfl
  by_cases hne : hit.Nonempty
  · rcases (Finset.mem_filter.mp (Finset.max'_mem hit hne)).right with ⟨y, hy⟩
    refine ⟨fun _ => y, fun vz => ?_⟩
    rw [hnorm, realize_chainFormula]
    intro j hjz
    exact chainTheory_mono_rel
      (Finset.le_max' hit j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, vz (), hjz⟩)) y hy
  · refine ⟨fun _ => vx (), fun vz => ?_⟩
    rw [hnorm, realize_chainFormula]
    intro j hjz
    exact False.elim (hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, vz (), hjz⟩⟩)

/-- Explicit `(n + 1)`-round Student strategy for `chainFormula n`: propose `x` at round `0`, and
propose the previous Teacher counterexample `z_{i-1}` at round `i`. -/
@[expose] def chainWinningStrategy (n : ℕ) : StudentTeacherStrategy (chainLang n) (n + 1) where
  roundTerm i :=
    if hi : 0 < i.val then
      Term.var (Sum.inr ⟨i.val - 1, by omega⟩)
    else
      Term.var (Sum.inl ())

/-- The explicit `(n + 1)`-round strategy `chainWinningStrategy n` wins over `chainTheory n`. -/
theorem chainWinningStrategy_winsOverTheory (n : ℕ) :
    (chainWinningStrategy n).WinsOverTheory (chainTheory n) (chainFormula n) := by
  classical
  intro M x zs
  by_contra hnot
  push Not at hnot
  have hfail (i : Fin (n + 1)) : ∃ j : Fin n,
      chainHolds j (zs i) ∧ ¬ chainHolds j ((chainWinningStrategy n).evalRound x zs i) := by
    simpa only [realize_chainFormula, not_forall, exists_prop] using hnot i
  have heval (m : ℕ) (hm : m + 1 < n + 1) :
      (chainWinningStrategy n).evalRound x zs ⟨m + 1, hm⟩ = zs ⟨m, by omega⟩ := by
    simp only [StudentTeacherStrategy.evalRound, chainWinningStrategy, Nat.succ_pos, ↓reduceDIte,
      Nat.add_sub_cancel]
    rfl
  have hclimb : ∀ (m : ℕ) (hm : m < n + 1) (j : Fin n), j.val ≤ m →
      chainHolds j (zs ⟨m, hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro hm j hj
      rcases hfail ⟨0, hm⟩ with ⟨j₀, hj₀, _⟩
      exact chainTheory_mono_rel (by omega) (zs ⟨0, hm⟩) hj₀
    | succ m ih =>
      intro hm j hj
      rcases hfail ⟨m + 1, hm⟩ with ⟨j₀, hj₀z, hj₀y⟩
      rw [heval m hm] at hj₀y
      have hgt : m < j₀.val := by
        by_contra hle
        exact hj₀y (ih (by omega) j₀ (by omega))
      exact chainTheory_mono_rel (by omega) (zs ⟨m + 1, hm⟩) hj₀z
  rcases hfail ⟨n, Nat.lt_succ_self n⟩ with ⟨j₀, _, hj₀y⟩
  cases n with
  | zero => exact Fin.elim0 j₀
  | succ m =>
    rw [heval m (Nat.lt_succ_self (m + 1))] at hj₀y
    exact hj₀y (hclimb m (by omega) j₀ (by omega))

/-- The `(n + 1)`-element canonical separating structure `Fin (n + 1)` for `chainLang n`,
interpreting `P_j(a) ↔ j.val < a.val`. -/
@[expose, instance_reducible]
def chainModelStructure (n : ℕ) : (chainLang n).Structure (Fin (n + 1)) where
  funMap f := PEmpty.elim f
  RelMap := fun {l} r v =>
    match l, r with
    | 1, j => j.val < (v 0).val
    | 0, r => PEmpty.elim r
    | _ + 2, r => PEmpty.elim r

private theorem chainModel_models_chainTheory (n : ℕ) :
    @Theory.Model (chainLang n) (Fin (n + 1)) (chainModelStructure n) (chainTheory n) := by
  let _ : (chainLang n).Structure (Fin (n + 1)) := chainModelStructure n
  rw [Theory.model_iff]
  rintro _ ⟨j, rfl⟩
  rw [realize_chainAxiom]
  intro u hu
  change j.val < u.val
  change j.val + 1 < u.val at hu
  omega

/-- No `n`-round Student strategy wins for `chainFormula n` over `chainTheory n`. -/
theorem not_winsOverTheory_chain (n : ℕ) (S : StudentTeacherStrategy (chainLang n) n) :
    ¬ S.WinsOverTheory (chainTheory n) (chainFormula n) := by
  intro hwin
  let M : (chainTheory n).ModelType.{0, 0, 0} :=
    @Theory.ModelType.of (chainLang n) (chainTheory n) (Fin (n + 1))
      (chainModelStructure n) (chainModel_models_chainTheory n) ⟨0⟩
  let x : M := (0 : Fin (n + 1))
  let zs : Fin n → M := fun i => (⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩ : Fin (n + 1))
  rcases hwin M x zs with ⟨i, hi⟩
  rw [realize_chainFormula] at hi
  have hle : (S.evalRound (M := M) x zs i : Fin (n + 1)).val ≤ i.val := by
    unfold StudentTeacherStrategy.evalRound
    rcases chainLang_term_isVar (S.roundTerm i) with ⟨a, ha⟩
    rw [ha]
    cases a with
    | inl _ => exact Nat.zero_le i.val
    | inr j =>
      change j.val + 1 ≤ i.val
      omega
  have hy : i.val < (S.evalRound (M := M) x zs i : Fin (n + 1)).val :=
    hi i (Nat.lt_succ_self i.val)
  omega

/-- **Strict Infinite KPT Round Hierarchy**: for every `n : ℕ`, `chainTheory n` is a universal
theory, `chainFormula n` is quantifier-free, `chainTheory n ⊨ᵇ ∀ x ∃ y ∀ z, chainFormula n`,
there is an explicit winning `(n + 1)`-round Student strategy, and no `n`-round strategy wins. -/
theorem kpt_round_hierarchy_strict (n : ℕ) :
    (chainTheory n).IsUniversal ∧
    (chainFormula n).IsQF ∧
    Theory.ModelsBoundedFormula.{0, 0, 0} (chainTheory n)
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit (chainFormula n)))) ∧
    (∃ S : StudentTeacherStrategy (chainLang n) (n + 1),
      S.WinsOverTheory (chainTheory n) (chainFormula n)) ∧
    (¬ ∃ S : StudentTeacherStrategy (chainLang n) n,
      S.WinsOverTheory (chainTheory n) (chainFormula n)) :=
  ⟨chainTheory_isUniversal n, chainFormula_isQF n, chainTheory_models_forall_exists_forall n,
    ⟨chainWinningStrategy n, chainWinningStrategy_winsOverTheory n⟩,
    fun ⟨S, hS⟩ => not_winsOverTheory_chain n S hS⟩

/-- **Concrete `1`-vs-`2` KPT Round Separation over the Empty Theory**: for the universal Drinker
formula `P(z) → P(y)` over `∅`, `∅ ⊨ᵇ ∀ x ∃ y ∀ z φ`, the explicit 2-round strategy `(x, z₀)`
wins, and no 1-round strategy wins. -/
theorem kpt_one_vs_two_separation :
    (chainFormula 1).IsQF ∧
    Theory.ModelsBoundedFormula.{0, 0, 0} (∅ : (chainLang 1).Theory)
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit (chainFormula 1)))) ∧
    (chainWinningStrategy 1).WinsOverTheory (∅ : (chainLang 1).Theory) (chainFormula 1) ∧
    (¬ ∃ S : StudentTeacherStrategy (chainLang 1) 1,
      S.WinsOverTheory (∅ : (chainLang 1).Theory) (chainFormula 1)) := by
  rcases kpt_round_hierarchy_strict 1 with ⟨_, hqf, hmod, _, hno⟩
  have hwin := chainWinningStrategy_winsOverTheory 1
  rw [chainTheory_one_eq_empty] at hmod hno hwin
  exact ⟨hqf, hmod, hwin, hno⟩

/-! ### Part B: Fixed-Signature Strict `k`-Round KPT Hierarchy (`orderLang`) -/

/-- Pure binary-relation language with a single binary relation symbol and no function or constant
symbols. -/
@[expose] def orderLang : Language.{0, 0} where
  Functions _ := Empty
  Relations
    | 2 => PUnit
    | _ => Empty

/-- The unique binary relation symbol of `orderLang`. -/
@[expose] def orderRelSym : orderLang.Relations 2 := PUnit.unit

private lemma realize_orderRelAtom {α M : Type} [orderLang.Structure M]
    (t₁ t₂ : orderLang.Term α) (v : α → M) :
    (Relations.formula (L := orderLang) orderRelSym ![t₁, t₂]).Realize v ↔
      Structure.RelMap orderRelSym ![t₁.realize v, t₂.realize v] := by
  have h0 : (Relations.formula (L := orderLang) orderRelSym ![t₁, t₂]).Realize v ↔
      Structure.RelMap orderRelSym (fun i => Term.realize v (![t₁, t₂] i)) :=
    Formula.realize_rel (L := orderLang) (R := orderRelSym)
  refine h0.trans (iff_of_eq (congrArg (Structure.RelMap orderRelSym) ?_))
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ => rfl

private lemma isQF_orderRelAtom {α : Type} (t₁ t₂ : orderLang.Term α) :
    (Relations.formula (L := orderLang) orderRelSym ![t₁, t₂]).IsQF :=
  (BoundedFormula.IsAtomic.rel _ _).isQF

/-- Quantifier-free formula over `orderLang` asserting that `u₀, …, u_k` is not a strictly
descending `R`-chain of length `k`. -/
@[expose] def noChainFormula : (k : ℕ) → orderLang.Formula (Fin (k + 1))
  | 0 => BoundedFormula.falsum
  | k + 1 =>
    (noChainFormula k).relabel Fin.castSucc ⊔
      (Relations.formula (L := orderLang) orderRelSym
        ![Term.var (Fin.last (k + 1)), Term.var (Fin.last k).castSucc]).not

private lemma isQF_noChainFormula : ∀ k : ℕ, (noChainFormula k).IsQF
  | 0 => BoundedFormula.IsQF.falsum
  | k + 1 =>
    BoundedFormula.IsQF.sup ((isQF_noChainFormula k).relabel _)
      (isQF_orderRelAtom _ _).not

private lemma realize_noChainFormula {M : Type} [orderLang.Structure M] :
    ∀ (k : ℕ) (u : Fin (k + 1) → M),
      (noChainFormula k).Realize u ↔
        ∃ j : Fin k, ¬ Structure.RelMap orderRelSym ![u j.succ, u j.castSucc]
  | 0, _ => ⟨False.elim, fun ⟨j, _⟩ => Fin.elim0 j⟩
  | k + 1, u => by
    fo_simp [noChainFormula, realize_noChainFormula k, realize_orderRelAtom]
    constructor
    · rintro (⟨j, hj⟩ | hlast)
      · exact ⟨j.castSucc, hj⟩
      · exact ⟨Fin.last k, hlast⟩
    · rintro ⟨j, hj⟩
      exact Fin.lastCases (fun h => Or.inr h) (fun j0 h0 => Or.inl ⟨j0, h0⟩) j hj

/-- Universal theory over `orderLang` asserting that there is no descending `R`-chain of length
`k` (i.e., `k + 1` vertices `u₀, …, u_k` with `R(u_{j+1}, u_j)` for all `j < k`). -/
@[expose] noncomputable def noChainTheory (k : ℕ) : orderLang.Theory :=
  {closeAll (Fin (k + 1)) (noChainFormula k)}

/-- `noChainTheory k` is a universal theory for every `k : ℕ`. -/
theorem isUniversal_noChainTheory (k : ℕ) : (noChainTheory k).IsUniversal :=
  ⟨fun _ hψ => by
    rw [noChainTheory, Set.mem_singleton_iff] at hψ
    exact hψ ▸ isUniversal_closeAll (Fin (k + 1)) (isQF_noChainFormula k)⟩

/-- Quantifier-free formula `¬ R(z, y)` expressing that `z` does not witness non-minimality of
`y`. -/
@[expose] def minElemFormula : orderLang.Formula ((Unit ⊕ Unit) ⊕ Unit) :=
  (Relations.formula (L := orderLang) orderRelSym
    ![Term.var (Sum.inr ()), Term.var (Sum.inl (Sum.inr ()))]).not

/-- `minElemFormula` is quantifier-free. -/
theorem minElemFormula_isQF : minElemFormula.IsQF :=
  (isQF_orderRelAtom _ _).not

/-- Explicit `(k + 1)`-round adaptive KPT strategy for `orderLang`: propose `x` in round `0`, and
propose the Teacher's previous counterexample `z_{i-1}` in round `i ≥ 1`. -/
@[expose] def chainStrategy (k : ℕ) : ∀ i : Fin (k + 1), orderLang.Term (Unit ⊕ Fin i.val) :=
  fun i =>
    match i with
    | ⟨0, _⟩ => Term.var (Sum.inl ())
    | ⟨j + 1, _⟩ => Term.var (Sum.inr ⟨j, Nat.lt_succ_self j⟩)

/-- `noChainTheory (k + 1)` models the `(k + 1)`-round KPT disjunction of `minElemFormula` using
`chainStrategy k`. -/
theorem noChainTheory_models_kptDisjunction (k : ℕ) :
    Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory (k + 1))
      (kptDisjunction minElemFormula (chainStrategy k)) := by
  rw [Theory.models_sentence_iff]
  intro M
  fo_simp [minElemFormula, realize_orderRelAtom]
  intro x zs
  have hMod : (M : Type) ⊨ closeAll (Fin (k + 2)) (noChainFormula (k + 1)) :=
    (Theory.model_iff (noChainTheory (k + 1))).mp M.is_model _ (Set.mem_singleton _)
  let u : Fin (k + 2) → M := Fin.cons x zs
  rcases (realize_noChainFormula (k + 1) u).mp ((realize_closeAll (Fin (k + 2)) _).mp hMod u) with
    ⟨j, hj⟩
  refine ⟨j, ?_⟩
  have hval : (chainStrategy k j).realize
      (Sum.elim (fun _ => x) (fun r => zs ⟨r.val, lt_trans r.isLt j.isLt⟩)) = u j.castSucc := by
    rcases j with ⟨_ | _, _⟩ <;> rfl
  rwa [hval]

/-- `noChainTheory (k + 1)` models `∀ x ∃ y ∀ z, ¬ R(z, y)`. -/
theorem noChainTheory_models_exists_min (k : ℕ) :
    Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory (k + 1))
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit minElemFormula))) := by
  have _ : (noChainTheory (k + 1)).IsUniversal := isUniversal_noChainTheory (k + 1)
  exact (kpt_witnessing_iff orderLang (noChainTheory (k + 1))
      minElemFormula minElemFormula_isQF).mpr
    ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), chainStrategy k,
      noChainTheory_models_kptDisjunction k⟩

@[instance_reducible]
private def finOrderStruct (k : ℕ) : orderLang.Structure (Fin (k + 1)) where
  funMap {_} f := Empty.elim f
  RelMap {n} R v :=
    match n, R with
    | 2, PUnit.unit => (v 0).val < (v 1).val

private lemma orderLang_term_is_var {α : Type} (t : orderLang.Term α) :
    ∃ a : α, t = Term.var a := by
  cases t with
  | var a => exact ⟨a, rfl⟩
  | func f _ => exact Empty.elim f

private lemma finOrder_models_noChain (k : ℕ) :
    let _ : orderLang.Structure (Fin (k + 1)) := finOrderStruct k
    (Fin (k + 1)) ⊨ noChainTheory (k + 1) := by
  let _ : orderLang.Structure (Fin (k + 1)) := finOrderStruct k
  refine ⟨fun ψ hψ => ?_⟩
  rw [noChainTheory, Set.mem_singleton_iff] at hψ
  subst hψ
  fo_simp [realize_noChainFormula]
  intro u
  by_contra hAll
  push Not at hAll
  have hStep : ∀ (r : ℕ) (hr : r ≤ k + 1), (u ⟨r, Nat.lt_succ_of_le hr⟩).val + r ≤ (u 0).val := by
    intro r
    induction r with
    | zero => exact fun _ => le_refl _
    | succ r ih =>
      intro hr
      have := ih (Nat.le_of_succ_le hr)
      have : (u ⟨r + 1, Nat.lt_succ_of_le hr⟩).val <
          (u ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩).val := hAll ⟨r, hr⟩
      omega
  have := hStep (k + 1) (le_refl (k + 1))
  have := (u 0).isLt
  omega

/-- No `m`-round KPT strategy with `m ≤ k` can witness `minElemFormula` over
`noChainTheory (k + 1)` (refuted by `Fin (k + 1)` with `<`). -/
theorem noChainTheory_not_kpt_le (k m : ℕ) (hm : m ≤ k)
    (ts : ∀ i : Fin m, orderLang.Term (Unit ⊕ Fin i.val)) :
    ¬ Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory (k + 1))
        (kptDisjunction minElemFormula ts) := by
  intro hMod
  let _ : orderLang.Structure (Fin (k + 1)) := finOrderStruct k
  have _ : (Fin (k + 1)) ⊨ noChainTheory (k + 1) := finOrder_models_noChain k
  let M : (noChainTheory (k + 1)).ModelType.{0, 0, 0} :=
    Theory.ModelType.of (noChainTheory (k + 1)) (Fin (k + 1))
  have hDisj := (realize_kptDisjunction minElemFormula ts).mp
    ((Theory.models_sentence_iff (T := noChainTheory (k + 1))).mp hMod M)
  let zs : Fin m → Fin (k + 1) := fun i => ⟨k - 1 - i.val, by omega⟩
  rcases hDisj (Fin.last k) zs with ⟨i, hi⟩
  fo_simp [minElemFormula, realize_orderRelAtom] at hi
  rcases orderLang_term_is_var (ts i) with ⟨v, hv⟩
  rw [hv] at hi
  rcases v with ⟨⟩ | j
  · apply hi
    change k - 1 - i.val < k
    omega
  · apply hi
    change k - 1 - i.val < k - 1 - j.val
    have := j.isLt
    have := i.isLt
    omega

/-- **Fixed-Signature Infinite Strict `k`-Round KPT Hierarchy**: over the fixed single-relation
language `orderLang`, for every `k : ℕ`, `noChainTheory (k + 1)` is universal and models
`∀ x ∃ y ∀ z, ¬ R(z, y)` with a `(k + 1)`-round KPT disjunction, yet no `m`-round KPT disjunction
exists for any `m ≤ k`. -/
theorem kpt_strict_round_hierarchy (k : ℕ) :
    (noChainTheory (k + 1)).IsUniversal ∧
    minElemFormula.IsQF ∧
    Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory (k + 1))
      (closeAll Unit (Formula.iExs Unit (Formula.iAlls Unit minElemFormula))) ∧
    (∃ ts : ∀ i : Fin (k + 1), orderLang.Term (Unit ⊕ Fin i.val),
      Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory (k + 1))
        (kptDisjunction minElemFormula ts)) ∧
    (∀ (m : ℕ), m ≤ k → ∀ (ts : ∀ i : Fin m, orderLang.Term (Unit ⊕ Fin i.val)),
      ¬ Theory.ModelsBoundedFormula.{0, 0, 0} (noChainTheory (k + 1))
        (kptDisjunction minElemFormula ts)) :=
  ⟨isUniversal_noChainTheory (k + 1), minElemFormula_isQF, noChainTheory_models_exists_min k,
    ⟨chainStrategy k, noChainTheory_models_kptDisjunction k⟩,
    fun m hm ts => noChainTheory_not_kpt_le k m hm ts⟩

/-! ### Part C: Arbitrary-Width Herbrand Hierarchy Separation (`k ≤ N` Fails, `N + 1` Succeeds) -/

/-- The language with `N + 1` constant symbols indexed by `Fin (N + 1)`. -/
abbrev finConstLang (N : ℕ) : Language.{0, 0} := Language.constantsOn (Fin (N + 1))

/-- Constant term for `c : Fin (N + 1)` in `finConstLang N`. -/
abbrev finConstTerm {N : ℕ} {α : Type} (c : Fin (N + 1)) : (finConstLang N).Term α :=
  Constants.term (L := finConstLang N) c

/-- The universal theory asserting all `N + 1` constants of `finConstLang N` are distinct. -/
@[expose] def finConstDistinctTheory (N : ℕ) : (finConstLang N).Theory :=
  {ψ | ∃ (a b : Fin (N + 1)), a ≠ b ∧
    ψ = ((finConstTerm (N := N) (α := Empty) a).equal
      (finConstTerm (N := N) (α := Empty) b)).not}

/-- The quantifier-free formula asserting that `y` is distinct from all `N` inputs
`x₀, …, x_{N-1}`. -/
@[expose] noncomputable def distinctFromAllFormula (N : ℕ) :
    (finConstLang N).Formula (Fin N ⊕ Unit) :=
  Formula.iInf fun r : Fin N =>
    ((Term.var (Sum.inl r) : (finConstLang N).Term (Fin N ⊕ Unit)).equal
      (Term.var (Sum.inr ()))).not

/-- `finConstDistinctTheory N` is a universal theory for every `N : ℕ`. -/
theorem isUniversal_finConstDistinctTheory (N : ℕ) :
    (finConstDistinctTheory N).IsUniversal :=
  ⟨fun _ ⟨_, _, _, hψ⟩ => hψ ▸ ((BoundedFormula.IsAtomic.equal _ _).isQF.not).isUniversal⟩

/-- `distinctFromAllFormula N` is quantifier-free for every `N : ℕ`. -/
theorem isQF_distinctFromAllFormula (N : ℕ) : (distinctFromAllFormula N).IsQF :=
  Formula.isQF_iInf _ fun _ => (BoundedFormula.IsAtomic.equal _ _).isQF.not

private theorem realize_finConstTerm {N : ℕ} {M : Type} [(finConstLang N).Structure M]
    {α : Type} (v : α → M) (c : Fin (N + 1)) :
    Term.realize v (finConstTerm (N := N) c) =
      Structure.funMap (L := finConstLang N) (M := M) (n := 0) c Fin.elim0 := by
  simp only [finConstTerm, Constants.term, Term.realize]
  congr 1
  exact Subsingleton.elim _ _

private theorem finConst_injective_of_model (N : ℕ)
    (M : (finConstDistinctTheory N).ModelType.{0, 0, 0}) :
    Function.Injective (fun c : Fin (N + 1) =>
      Structure.funMap (L := finConstLang N) (M := M) (n := 0) c Fin.elim0) := by
  intro a b hab
  by_contra hne
  have hreal := (Theory.model_iff (finConstDistinctTheory N)).mp M.is_model _ ⟨a, b, hne, rfl⟩
  fo_simp [Sentence.Realize, realize_finConstTerm] at hreal
  exact hreal hab

/-- **Quantitative Arbitrary-Width Herbrand Hierarchy Separation**: for every `N : ℕ`, over the
universal theory `finConstDistinctTheory N` of `N + 1` distinct constants,
`finConstDistinctTheory N ⊨ᵇ ∀ x : Fin N → _, ∃ y, ∀ r, x r ≠ y`, the explicit `(N + 1)`-term
Herbrand disjunction succeeds, and no `k`-term Herbrand disjunction with `k ≤ N` is valid. -/
theorem herbrand_finConst_width_separation (N : ℕ) :
    Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory N)
        (closeAll (Fin N) (Formula.iExs Unit (distinctFromAllFormula N))) ∧
      Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory N)
        (mvHerbrandDisjunction (distinctFromAllFormula N)
          (fun c : Fin (N + 1) => fun _ : Unit => finConstTerm (N := N) c)) ∧
      ∀ (k : ℕ), k ≤ N →
        ∀ (ts : Fin k → Unit → (finConstLang N).Term (Fin N)),
          ¬ Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory N)
              (mvHerbrandDisjunction (distinctFromAllFormula N) ts) := by
  classical
  have _ : (finConstDistinctTheory N).IsUniversal := isUniversal_finConstDistinctTheory N
  have hdisj :
      Theory.ModelsBoundedFormula.{0, 0, 0} (finConstDistinctTheory N)
        (mvHerbrandDisjunction (distinctFromAllFormula N)
          (fun c : Fin (N + 1) => fun _ : Unit => finConstTerm (N := N) c)) := by
    rw [Theory.models_sentence_iff]
    intro M
    fo_simp [distinctFromAllFormula, realize_finConstTerm]
    intro x
    let f : Fin (N + 1) → M :=
      fun c => Structure.funMap (L := finConstLang N) (M := M) (n := 0) c Fin.elim0
    have hnotSub : ¬ Finset.image f Finset.univ ⊆ Finset.image x Finset.univ := fun hsub => by
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (finConst_injective_of_model N M),
        Finset.card_univ, Fintype.card_fin] at hcard
      have : (Finset.image x Finset.univ).card ≤ N :=
        le_trans Finset.card_image_le (by rw [Finset.card_univ, Fintype.card_fin])
      omega
    rcases Finset.not_subset.mp hnotSub with ⟨_, hmImg, hmNotX⟩
    rcases Finset.mem_image.mp hmImg with ⟨c, _, rfl⟩
    exact ⟨c, fun r heq => hmNotX (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, heq⟩)⟩
  refine ⟨(herbrand_multivar_iff (finConstLang N) ⟨finConstTerm (N := N) 0⟩
      (finConstDistinctTheory N) (distinctFromAllFormula N)
      (isQF_distinctFromAllFormula N)).mpr ⟨N + 1, by omega, _, hdisj⟩, hdisj, ?_⟩
  intro k hk ts hts
  let instF : (finConstLang N).Structure (Fin (N + 1)) := constantsOn.structure id
  have hMF : @Theory.Model (finConstLang N) (Fin (N + 1)) instF (finConstDistinctTheory N) := by
    let _ : (finConstLang N).Structure (Fin (N + 1)) := instF
    refine (Theory.model_iff _).mpr fun _ ⟨a, b, hab, hψ⟩ => ?_
    subst hψ
    fo_simp [Sentence.Realize, realize_finConstTerm]
    exact hab
  let MF : (finConstDistinctTheory N).ModelType.{0, 0, 0} :=
    @Theory.ModelType.of (finConstLang N) (finConstDistinctTheory N) (Fin (N + 1)) instF hMF ⟨0⟩
  have hM := (@realize_mvHerbrandDisjunction (finConstLang N) (Fin N) Unit (Fin (N + 1)) _ instF
    (distinctFromAllFormula N) k ts).mp ((Theory.models_sentence_iff.mp hts) MF)
  let x : Fin N → Fin (N + 1) := fun r =>
    if hr : r.val < k then
      match ts ⟨r.val, hr⟩ () with
      | Term.var _ => 0
      | Term.func (l := 0) c _ => c
      | Term.func (l := _ + 1) f _ => PEmpty.elim f
    else 0
  rcases hM x with ⟨i, hi⟩
  let _ : (finConstLang N).Structure (Fin (N + 1)) := instF
  fo_simp [distinctFromAllFormula] at hi
  cases ht : ts i () with
  | var r => exact hi r (by rw [ht]; rfl)
  | func f args =>
    rename_i n
    cases n with
    | zero =>
      refine hi ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ?_
      simp only [x, i.isLt, ↓reduceDIte, ht]
      rfl
    | succ _ => exact PEmpty.elim f

end Cslib.Logic.FO
