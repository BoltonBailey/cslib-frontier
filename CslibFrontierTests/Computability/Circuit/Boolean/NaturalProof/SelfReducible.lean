/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Circuit.Boolean.NaturalProof.SelfReducible
import CslibFrontier.Computability.Circuit.Boolean.PPolyHard
import CslibFrontier.Computability.Circuit.Boolean.TC0
import CslibFrontier.Computability.Circuit.FanIn
import Mathlib.Tactic.Ring

/-!
# Tests for Natural Properties against One-Sided and Self-Certifying Solvers

Client-level non-vacuity and anti-collapse regression checks for
`CslibFrontier.Computability.Circuit.Boolean.NaturalProof.SelfReducible` using ordinary `import`
(not `import all`):

* A nontrivial polynomial-size one-sided `SAT` solver produced by
  `exists_selfCertifying_SAT_solver` that accepts `encCNF [[(0, true)]]` while rejecting
  `encCNF [[]]` and every word outside `encCNF '' SAT`.
* A concrete nonempty singleton solver `{encCNF []} ∈ OneSidedPPoly (encCNF '' SAT)`.
* An unconditional witness of `notMem_PPoly_iff_exists_isDirectNatural_oneSidedPPoly` and its
  direct `AC⁰`-, `TC⁰`-, and `P/poly`-natural consequences on a Shannon-hard language `A ∉ PPoly`.
* Regression checks verifying that the trivial `z_n`-advice subset loophole
  (`C n = D n ∪ {A.slice n}` with `A.slice n ∉ D n`) and the 2-gate nonuniform-`AC⁰` shortcut
  `{f | f z_n = true ∨ ∀ x, A.slice n x = true → f x = true}` are blocked by `PositiveSupported`
  and `SubpolyDepthTwoAC0`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Computability.Circuit.Boolean.NaturalProof.SelfReducible

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Circuits.Boolean.NaturalProof
  Cslib.Complexity Turing.MultiTapeTM Filter Finset

/-- Upgrading the trivial all-true language `⊤ ∈ PPoly` via `exists_selfCertifying_SAT_solver`
yields a nontrivial one-sided `SAT` solver in `OneSidedPPoly (encCNF '' SAT)` that accepts
`encCNF [[(0, true)]]` while rejecting the unsatisfiable formula `encCNF [[]]` and every word
outside `encCNF '' SAT`. -/
example : ∃ L' ∈ OneSidedPPoly (encCNF '' SAT),
    encCNF [[(0, true)]] ∈ L' ∧ encCNF [[]] ∉ L' := by
  obtain ⟨L', hL', hspec, -⟩ := exists_selfCertifying_SAT_solver ⊤ PPoly.top_mem
  refine ⟨L', hL', (hspec _).2 ⟨[[(0, true)]], rfl, ?_⟩, fun hmem => ?_⟩
  · have htriv : (fun ψ : Cslib.Logic.PL.CNF ℕ =>
        @decide (encCNF ψ ∈ (⊤ : Language Bool)) (Classical.propDecidable _)) =
        fun _ => true :=
      funext fun _ => @decide_eq_true _ (Classical.propDecidable _) trivial
    rw [htriv]
    decide
  · obtain ⟨φ, ⟨σ, hσ⟩, heq⟩ := (mem_oneSidedPPoly_iff.1 hL').2 hmem
    cases encCNF.injective heq
    exact Bool.false_ne_true hσ

/-- The singleton language `{encCNF []}` (accepting only the empty, trivially satisfiable CNF) is a
strictly nonempty member of `OneSidedPPoly (encCNF '' SAT)` that rejects `encCNF [[]]`. -/
example : ∃ L ∈ OneSidedPPoly (encCNF '' SAT), L ≠ ⊥ ∧ encCNF [] ∈ L ∧ encCNF [[]] ∉ L := by
  let L : Language Bool := {w | w = encCNF []}
  have hP : L ∈ PPoly := by
    have hf : ComputableInPolyTime (fun w : List Bool => decide (w = encCNF [])) encBits encBool :=
      by fun_prop
    exact mem_PPolyOn_encBits_iff.1 (P_subset_PPolyOn ⟨_, hf, fun _ => decide_eq_true_iff.symm⟩)
  have hle : L ≤ (encCNF '' SAT : Language Bool) := by
    rintro w rfl
    exact ⟨[], ⟨fun _ => false, rfl⟩, rfl⟩
  have hmem : encCNF [] ∈ L := rfl
  refine ⟨L, mem_oneSidedPPoly_iff.2 ⟨hP, hle⟩, fun hbot => ?_, hmem, fun hbad => ?_⟩
  · rw [hbot] at hmem
    exact hmem
  · exact List.cons_ne_nil _ _ (encCNF.injective hbad)

/-- Unconditional witness of the fixed Chapman–Williams equivalence: by Shannon's counting lower
bound (`PPoly.exists_not_mem`), there exist a language `A ∉ PPoly`, a constant `c`, and a
positive-supported property `C` directly natural for `PWithSqrtLogAdvice c ∩ SubpolyDepthTwoAC0 c`
(hence also directly `AC⁰`-, `TC⁰`-, and `P/poly`-natural) accepting `A.slice n` for every `n` and
infinitely-often useful against `OneSidedPPoly A`. -/
example : ∃ (A : Language Bool) (c : ℕ) (C : ∀ n, Set (BooleanFunction n)),
    IsDirectNatural (PWithSqrtLogAdvice c ∩ SubpolyDepthTwoAC0 c) C ∧
    IsDirectNatural AC0 C ∧ IsDirectNatural TC0 C ∧ IsDirectNatural PPoly C ∧
    IsNatural PPoly C ∧ PositiveSupported A C ∧
    IsUsefulInfinitelyOften (OneSidedPPoly A) C ∧
    ∀ n, A.slice n ∈ C n := by
  obtain ⟨A, hA⟩ := PPoly.exists_not_mem
  obtain ⟨c, C, hnat, hpos, huseful, hacc⟩ :=
    notMem_PPoly_iff_exists_isDirectNatural_oneSidedPPoly.1 hA
  have hAC0 : IsDirectNatural AC0 C :=
    hnat.mono_class (Set.inter_subset_right.trans (SubpolyDepthTwoAC0_subset_AC0 c))
  have hPPoly : IsDirectNatural PPoly C :=
    hnat.mono_class (Set.inter_subset_left.trans (PWithSqrtLogAdvice_subset_PPoly c))
  exact ⟨A, c, C, hnat, hAC0, hAC0.mono_class AC0_subset_TC0, hPPoly, hPPoly.isNatural,
    hpos, huseful, hacc⟩

private def halfLang : Language Bool := {w | w.headD false = true}

private theorem halfLang_slice_eq {n : ℕ} (hn : 1 ≤ n) (x : BitString n) :
    halfLang.slice n x = x ⟨0, hn⟩ := by
  rw [Bool.eq_iff_iff, Language.slice_eq_true_iff]
  change (List.ofFn x).headD false = true ↔ x ⟨0, hn⟩ = true
  cases n with
  | zero => omega
  | succ m =>
    rw [List.ofFn_succ, List.headD_cons]
    rfl

private def trivialNegSubset (n : ℕ) : Set (BooleanFunction n) :=
  {f | f (fun _ => false) = true}

private def trivialNegShortcut (n : ℕ) : Set (BooleanFunction n) :=
  {f | f (fun _ => false) = true ∨ ∀ x, halfLang.slice n x = true → f x = true}

/-- Regression check blocking the `IsNatural` (`∃ D ⊆ C`) subset loophole and negative-witness
dependence: `halfLang.slice n ∉ trivialNegSubset n` for all `n ≥ 1`, and neither
`fun n => trivialNegSubset n ∪ {halfLang.slice n}` nor `trivialNegShortcut` is
`PositiveSupported halfLang`. -/
example :
    (∀ n, 1 ≤ n → halfLang.slice n ∉ trivialNegSubset n) ∧
    ¬ PositiveSupported halfLang (fun n => trivialNegSubset n ∪ {halfLang.slice n}) ∧
    ¬ PositiveSupported halfLang trivialNegShortcut := by
  classical
  have hzero (n : ℕ) (hn : 1 ≤ n) : halfLang.slice n (fun _ => false) = false := by
    rw [halfLang_slice_eq hn]
  have hagree : ∀ x : BitString 1, halfLang.slice 1 x = true →
      (fun _ : BitString 1 => false) x =
        (fun y : BitString 1 => decide (y = fun _ => false)) x := by
    intro x hx
    rw [halfLang_slice_eq le_rfl] at hx
    have hne : x ≠ fun _ => false := fun heq => by
      rw [heq] at hx
      exact Bool.false_ne_true hx
    simp only [decide_eq_false hne]
  refine ⟨fun n hn hmem => Bool.false_ne_true ((hzero n hn).symm.trans hmem), ?_, ?_⟩
  · intro hpos
    have hiff := hpos 1 (fun _ => false) (fun y => decide (y = fun _ => false)) hagree
    have hmem_rhs : (fun y : BitString 1 => decide (y = fun _ => false)) ∈
        trivialNegSubset 1 ∪ {halfLang.slice 1} :=
      Or.inl (by simp only [trivialNegSubset, Set.mem_ofPred_eq, decide_true])
    rcases hiff.2 hmem_rhs with hD | hEq
    · exact Bool.false_ne_true hD
    · have h1 := congrFun hEq (fun _ => true)
      rw [halfLang_slice_eq le_rfl] at h1
      exact Bool.false_ne_true h1
  · intro hpos
    have hiff := hpos 1 (fun _ => false) (fun y => decide (y = fun _ => false)) hagree
    have hmem_rhs : (fun y : BitString 1 => decide (y = fun _ => false)) ∈ trivialNegShortcut 1 :=
      Or.inl (by simp only [decide_true])
    rcases hiff.2 hmem_rhs with h0 | hall
    · exact Bool.false_ne_true h0
    · exact Bool.false_ne_true (hall (fun _ => true) (by rw [halfLang_slice_eq le_rfl]))

private theorem essentialAt_trivialNegShortcut {n : ℕ} (hn1 : 1 ≤ n) {k : Fin (2 ^ n)}
    (hk_true : ((BitString.equivFin n).symm k) ⟨0, hn1⟩ = true) :
    EssentialAt (single (truthTableTest (trivialNegShortcut n))) k := by
  classical
  let T₁ : BitString (2 ^ n) := MCSP.truthTable n (halfLang.slice n)
  let T₂ : BitString (2 ^ n) := Function.update T₁ k false
  refine ⟨T₁, T₂, fun j hj => (Function.update_of_ne hj false T₁).symm, fun heq => ?_⟩
  have hval := congrFun heq 0
  simp only [single_apply] at hval
  have hT₁ : truthTableTest (trivialNegShortcut n) T₁ = true := by
    rw [truthTableTest_eq_true_iff]
    simp only [T₁, Equiv.symm_apply_apply, trivialNegShortcut, Set.mem_ofPred_eq]
    exact Or.inr fun _ h => h
  have hT₂ : truthTableTest (trivialNegShortcut n) T₂ = false := by
    rw [Bool.eq_false_iff, ne_eq, truthTableTest_eq_true_iff]
    simp only [trivialNegShortcut, Set.mem_ofPred_eq, not_or, not_forall]
    have hkz : BitString.equivFin n (fun _ => false) ≠ k := fun he => by
      have := congrArg (BitString.equivFin n).symm he
      simp only [Equiv.symm_apply_apply] at this
      rw [← this] at hk_true
      exact Bool.false_ne_true hk_true
    refine ⟨?_, (BitString.equivFin n).symm k, by rw [halfLang_slice_eq hn1, hk_true], ?_⟩
    · change T₂ (BitString.equivFin n (fun _ => false)) ≠ true
      rw [show T₂ (BitString.equivFin n (fun _ => false)) =
          T₁ (BitString.equivFin n (fun _ => false)) from Function.update_of_ne hkz false T₁]
      simp only [T₁, MCSP.truthTable_apply, Equiv.symm_apply_apply, halfLang_slice_eq hn1]
      exact Bool.false_ne_true
    · change T₂ (BitString.equivFin n ((BitString.equivFin n).symm k)) ≠ true
      simp only [T₂, Equiv.apply_symm_apply, Function.update_self]
      exact Bool.false_ne_true
  rw [hT₁, hT₂] at hval
  exact Bool.false_ne_true hval.symm

/-- Regression check blocking the 2-gate nonuniform-`AC⁰` shortcut under `SubpolyDepthTwoAC0`:
all `2 ^ (n - 1)` positive inputs of `halfLang.slice n` are essential to
`truthTableTest (trivialNegShortcut n)`, so `Circuit.essential_le_depth` rules out
`truthTableLanguage trivialNegShortcut ∈ SubpolyDepthTwoAC0 c` for every `c : ℕ`. -/
example (c : ℕ) : truthTableLanguage trivialNegShortcut ∉ SubpolyDepthTwoAC0 c := by
  classical
  intro hsub
  let r : ℕ := 4 * c + 4
  let n : ℕ := r * r
  have hn1 : 1 ≤ n := by
    dsimp only [n, r]
    nlinarith
  have hsqrt_n : Nat.sqrt n = r := Nat.sqrt_eq r
  obtain ⟨Ccirc, hCc, hCd, -, hCwire⟩ := hsub (2 ^ n)
  rw [slice_truthTableLanguage] at hCc
  rw [Nat.log_pow one_lt_two, hsqrt_n] at hCwire
  let Pos : Finset (Fin (2 ^ n)) :=
    Finset.univ.filter fun k => ((BitString.equivFin n).symm k) ⟨0, hn1⟩ = true
  have hPos_card : 2 * #Pos = 2 ^ n := by
    let Neg : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter fun k => ((BitString.equivFin n).symm k) ⟨0, hn1⟩ = false
    have hsum : #Pos + #Neg = 2 ^ n := by
      simpa only [Pos, Neg, Bool.not_eq_true, card_univ, Fintype.card_fin] using
        card_filter_add_card_filter_not (s := (univ : Finset (Fin (2 ^ n))))
          fun k => ((BitString.equivFin n).symm k) ⟨0, hn1⟩ = true
    have hflip : #Pos = #Neg := by
      refine Finset.card_bij
        (fun k _ => BitString.equivFin n (fun i => !((BitString.equivFin n).symm k i)))
        (fun k hk => ?_) (fun k₁ _ k₂ _ heq => ?_) (fun k hk => ?_)
      · simp only [Pos, Neg, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply] at hk ⊢
        rw [hk]
        rfl
      · have h1 := (BitString.equivFin n).injective heq
        exact (BitString.equivFin n).symm.injective (funext fun i => Bool.not_inj (congrFun h1 i))
      · refine ⟨BitString.equivFin n (fun i => !((BitString.equivFin n).symm k i)), ?_, ?_⟩
        · simp only [Pos, Neg, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply] at hk ⊢
          rw [hk]
          rfl
        · simp only [Equiv.symm_apply_apply, Bool.not_not, Equiv.apply_symm_apply]
    omega
  have hfan : Ccirc.FanInAtMost (2 ^ (c * (r + 1))) := Ccirc.fanInAtMost_totalFanIn.mono hCwire
  have hcard_le := Ccirc.essential_le_depth (selected := Pos) hCc
    (fun k hk => essentialAt_trivialNegShortcut hn1 (mem_filter.1 hk).2) hfan
  have hmax : max 1 (2 ^ (c * (r + 1))) = 2 ^ (c * (r + 1)) :=
    Nat.max_eq_right Nat.one_le_two_pow
  rw [hmax, one_mul] at hcard_le
  have hpow_le : #Pos ≤ (2 ^ (c * (r + 1))) ^ 2 :=
    hcard_le.trans (Nat.pow_le_pow_right Nat.one_le_two_pow hCd)
  have hexp_lt : 2 * c * (r + 1) + 1 < n := by
    dsimp only [n, r]
    nlinarith
  have hcontra : 2 * #Pos < 2 ^ n :=
    calc 2 * #Pos ≤ 2 * (2 ^ (c * (r + 1))) ^ 2 := Nat.mul_le_mul_left 2 hpow_le
      _ = 2 ^ (2 * c * (r + 1) + 1) := by
          rw [← pow_mul, pow_succ, mul_comm 2]
          congr 1
          ring
      _ < 2 ^ n := Nat.pow_lt_pow_right one_lt_two hexp_lt
  omega

end CslibFrontierTests.Computability.Circuit.Boolean.NaturalProof.SelfReducible
