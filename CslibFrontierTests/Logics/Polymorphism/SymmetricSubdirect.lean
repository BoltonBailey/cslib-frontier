/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Polymorphism.SymmetricSubdirect
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-! # Tests for symmetric algebras, absorption, and subdirect products -/

set_option linter.privateModule false

/-! ## Logics/Polymorphism/SymmetricAlgebra.lean -/

section
namespace CslibFrontierTests.Logics.Polymorphism.SymmetricAlgebra

open Cslib.Logic.Polymorphism

/-- Bounded join-semilattice `SymAlg` on `Fin (k + 1)`: `op r hr x` is the maximum of `x`. -/
def finSupSymAlg (k : ℕ) : SymAlg (Fin (k + 1)) where
  op r hr x :=
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    Finset.univ.sup' Finset.univ_nonempty x
  op_perm _ x σ := by
    apply le_antisymm <;> refine Finset.sup'_le _ _ fun i _ => ?_
    · exact Finset.le_sup' x (Finset.mem_univ (σ i))
    · exact (show x i = (x ∘ σ) (σ.symm i) by simp).trans_le
        (Finset.le_sup' (x ∘ σ) (Finset.mem_univ (σ.symm i)))
  op_idem hr a := by
    have : Nonempty (Fin _) := ⟨⟨0, hr⟩⟩
    exact Finset.sup'_const Finset.univ_nonempty a

/-- Term substitution and evaluation on the three-element join-semilattice `finSupSymAlg 2`. -/
example :
    let A := finSupSymAlg 2
    let t : SymTerm 2 := SymTerm.op2 (.var 0) (.var 1)
    t.eval A ![0, 2] = 2 ∧ (t.subst ![.var 1, .var 1]).eval A ![2, 1] = 1 := by
  refine ⟨?_, ?_⟩
  · simp only [SymTerm.eval_op2, SymTerm.eval_var, SymAlg.op2, finSupSymAlg]
    decide
  · rw [SymTerm.eval_subst]
    simp only [SymTerm.eval_op2, SymTerm.eval_var, SymAlg.op2, finSupSymAlg]
    decide

/-- On `finSupSymAlg 2`, identifying `{0, 1}` while separating `2` is a maximal congruence, so
its quotient is simple. -/
example :
    let A := finSupSymAlg 2
    let θ : SymCong A :=
      { r := fun x y => (x = 2 ↔ y = 2)
        refl := fun _ => Iff.rfl
        symm := fun h => h.symm
        trans := fun h₁ h₂ => h₁.trans h₂
        op_rel := fun {n} hn x y hxy => by
          have htop : ∀ z : Fin n → Fin 3, A.op n hn z = 2 ↔ ∃ i, z i = 2 := fun z => by
            constructor
            · intro hz
              by_contra hall
              push Not at hall
              have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
              have hle : A.op n hn z ≤ 1 :=
                Finset.sup'_le Finset.univ_nonempty z fun i _ =>
                  Fin.le_def.mpr (by have := hall i; omega)
              exact absurd hle (by rw [hz]; decide)
            · rintro ⟨i, hi⟩
              exact le_antisymm (Fin.le_def.mpr (Nat.le_pred_of_lt (A.op n hn z).isLt))
                (hi ▸ Finset.le_sup' z (Finset.mem_univ i))
          rw [htop x, htop y]
          exact ⟨fun ⟨i, hi⟩ => ⟨i, (hxy i).mp hi⟩, fun ⟨i, hi⟩ => ⟨i, (hxy i).mpr hi⟩⟩ }
    SymCong.IsSimple θ.quotAlg := by
  intro A θ
  rw [SymCong.isSimple_quotAlg_iff_isMaxCong]
  refine ⟨fun htop => ?_, fun η hle => ?_⟩
  · have h02 : θ.r 0 2 := by rw [htop]; trivial
    exact absurd (h02.mpr rfl) (by decide)
  · by_cases h02 : η.r 0 2
    · right
      ext x y
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have h01 : η.r 0 1 := hle 0 1 (by decide)
      have h12 : η.r 1 2 := η.trans (η.symm h01) h02
      fin_cases x <;> fin_cases y
      · exact η.refl 0
      · exact h01
      · exact h02
      · exact η.symm h01
      · exact η.refl 1
      · exact h12
      · exact η.symm h02
      · exact η.symm h12
      · exact η.refl 2
    · left
      ext x y
      refine ⟨fun hxy => ?_, hle x y⟩
      have h01 : η.r 0 1 := hle 0 1 (by decide)
      fin_cases x <;> fin_cases y <;>
        first
        | decide
        | exact (h02 hxy).elim
        | exact (h02 (η.symm hxy)).elim
        | exact (h02 (η.trans h01 hxy)).elim
        | exact (h02 (η.trans h01 (η.symm hxy))).elim

/-- On `finSupSymAlg 2`, the irreflexive-at-`1` relation `R = {(a, b) | 3 ≤ a.val + b.val}` is a
subalgebra of `A × A` with positive out-degree on `S = {1, 2}` (mapping `1 ↦ 2` and `2 ↦ 1`), and
`exists_diag_of_outdeg_pos` extracts the unique diagonal witness `a = 2`. -/
example :
    let S : Set (Fin 3) := {x | 1 ≤ x}
    let R : Set (Fin 3 × Fin 3) := {p | 3 ≤ p.1.val + p.2.val}
    (∃ a ∈ S, (a, a) ∈ R) ∧ ∀ a ∈ S, (a, a) ∈ R → a = 2 := by
  intro S R
  let A := finSupSymAlg 2
  have hS : IsSubalg A S := fun hr x hx =>
    le_trans (hx ⟨0, hr⟩) (Finset.le_sup' x (Finset.mem_univ _))
  have hR : IsSubalg (A.prod A) R := fun {r} hr x hx => by
    have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    have h0 : 3 ≤ (x ⟨0, hr⟩).1.val + (x ⟨0, hr⟩).2.val := hx ⟨0, hr⟩
    have h1 : (x ⟨0, hr⟩).1.val ≤ ((A.prod A).op r hr x).1.val :=
      Fin.le_def.mp (show (Prod.fst ∘ x) ⟨0, hr⟩ ≤ A.op r hr (Prod.fst ∘ x) from
        Finset.le_sup' (Prod.fst ∘ x) (Finset.mem_univ ⟨0, hr⟩))
    have h2 : (x ⟨0, hr⟩).2.val ≤ ((A.prod A).op r hr x).2.val :=
      Fin.le_def.mp (show (Prod.snd ∘ x) ⟨0, hr⟩ ≤ A.op r hr (Prod.snd ∘ x) from
        Finset.le_sup' (Prod.snd ∘ x) (Finset.mem_univ ⟨0, hr⟩))
    exact h0.trans (Nat.add_le_add h1 h2)
  refine ⟨exists_diag_of_outdeg_pos hS hR ⟨1, by decide⟩ fun a ha => ?_, fun a _ haR => ?_⟩
  · fin_cases a
    · exact absurd ha (by decide)
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
  · fin_cases a <;> first | rfl | exact absurd haR (by decide)

/-- No `Bool.xor` quasigroup structure is compatible with any `SymAlg` on `Bool`. -/
example (A : SymAlg Bool) :
    ¬ ∃ f : SymHom (A.prod A) A, f.toFun = fun p => xor p.1 p.2 := by
  rintro ⟨f, hf⟩
  have hsub : Subsingleton Bool := subsingleton_of_quasigroup f
    (fun a => by rw [hf]; cases a <;> exact ⟨by decide, by decide⟩)
    (fun b => by rw [hf]; cases b <;> exact ⟨by decide, by decide⟩)
  exact absurd (@Subsingleton.elim Bool hsub false true) (by decide)

end CslibFrontierTests.Logics.Polymorphism.SymmetricAlgebra
end

/-! ## Logics/Polymorphism/SymmetricAbsorption.lean -/

section
namespace CslibFrontierTests.Logics.Polymorphism.SymmetricAbsorption

open Cslib.Logic.Polymorphism

/-- Concrete 2-element join-semilattice `SymAlg Bool` (`op r hr x = true` iff `true` occurs). -/
def boolJoinAlg : SymAlg Bool where
  op r _ x := decide (∃ i : Fin r, x i = true)
  op_perm _ x σ := by
    simp only [Function.comp_apply, decide_eq_decide]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩
  op_idem hr a := by
    cases a
    · simp
    · simp [show Nonempty (Fin _) from ⟨⟨0, hr⟩⟩]

/-- In `boolJoinAlg`, `{true}` absorbs `Bool` via `SymTerm.op2 (.var 0) (.var 1)`. -/
example :
    IsAbsorbingBy boolJoinAlg (SymTerm.op2 (.var 0) (.var 1) : SymTerm 2) {true} ∧
      ¬ IsBinAbsFree boolJoinAlg := by
  have habs : IsAbsorbingBy boolJoinAlg (SymTerm.op2 (.var 0) (.var 1) : SymTerm 2) {true} := by
    refine ⟨fun hr x hx => decide_eq_true ⟨⟨0, hr⟩, hx _⟩,
      isSubalg_univ _, Set.subset_univ _, fun x j _ hx => ?_⟩
    rw [SymTerm.eval_op2, SymTerm.eval_var, SymTerm.eval_var]
    change decide (∃ i : Fin 2, (![x 0, x 1] : Fin 2 → Bool) i = true) = true
    fin_cases j
    · exact decide_eq_true ⟨1, hx 1 (by decide)⟩
    · exact decide_eq_true ⟨0, hx 0 (by decide)⟩
  exact ⟨habs, fun hfree =>
    hfree {true} ⟨true, rfl⟩ (fun hU => by
      have : false ∈ ({true} : Set Bool) := by rw [hU]; trivial
      cases this) ⟨_, habs⟩⟩

/-- Concrete nontrivial 3-element rock-paper-scissors set-function `SymAlg (Fin 3)`:
constant on singletons, cyclic tournament winner (`0 < 1 < 2 < 0`) on 2-element supports, and `0`
on `{0, 1, 2}`. -/
def rpsSetOp (h0 h1 h2 : Bool) : Fin 3 :=
  match h0, h1, h2 with
  | true, false, false => 0
  | false, true, false => 1
  | false, false, true => 2
  | true, true, false => 1
  | false, true, true => 2
  | true, false, true => 0
  | _, _, _ => 0

/-- Concrete nontrivial 3-element rock-paper-scissors `SymAlg (Fin 3)` induced by `rpsSetOp`. -/
def rpsAlg : SymAlg (Fin 3) where
  op r _ x :=
    rpsSetOp (decide (∃ i : Fin r, x i = 0))
      (decide (∃ i : Fin r, x i = 1)) (decide (∃ i : Fin r, x i = 2))
  op_perm _ x σ := by
    have hmem : ∀ v : Fin 3, decide (∃ i, x (σ i) = v) = decide (∃ i, x i = v) := fun v =>
      decide_eq_decide.mpr ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩
    simp only [Function.comp_apply, hmem]
  op_idem hr a := by
    have : Nonempty (Fin _) := ⟨⟨0, hr⟩⟩
    fin_cases a <;> simp [rpsSetOp]

/-- Every 2-element cyclic edge `{a, a + 1}` in `rpsAlg` is a join-semilattice subalgebra with
absorbing top `a + 1`, so `rpsAlg` has no proper nonempty absorbing subalgebra of any arity and in
particular satisfies `IsAbsFree23 rpsAlg` and `IsBinAbsFree rpsAlg`. -/
theorem rpsAlg_isAbsFree23 : IsAbsFree23 rpsAlg := by
  have htop : ∀ (a : Fin 3) {r : ℕ} (hr : 0 < r) (y : Fin r → Fin 3),
      (∀ i, y i = a ∨ y i = a + 1) → (∃ i, y i = a + 1) → rpsAlg.op r hr y = a + 1 := by
    intro a r hr y hsub ⟨i₀, hi₀⟩
    have hno : ¬ ∃ i, y i = a + 2 := fun ⟨i, hi⟩ => by
      rcases hsub i with h | h <;> fin_cases a <;> simp_all
    have hyes : ∃ i, y i = a + 1 := ⟨i₀, hi₀⟩
    fin_cases a
    · change rpsSetOp _ (decide (∃ i, y i = 1)) (decide (∃ i, y i = 2)) = 1
      rw [decide_eq_true (p := ∃ i, y i = 1) hyes, decide_eq_false (p := ∃ i, y i = 2) hno]
      cases decide (∃ i, y i = 0) <;> rfl
    · change rpsSetOp (decide (∃ i, y i = 0)) _ (decide (∃ i, y i = 2)) = 2
      rw [decide_eq_true (p := ∃ i, y i = 2) hyes, decide_eq_false (p := ∃ i, y i = 0) hno]
      cases decide (∃ i, y i = 1) <;> rfl
    · change rpsSetOp (decide (∃ i, y i = 0)) (decide (∃ i, y i = 1)) _ = 0
      rw [decide_eq_true (p := ∃ i, y i = 0) hyes, decide_eq_false (p := ∃ i, y i = 1) hno]
      cases decide (∃ i, y i = 2) <;> rfl
  have hpair : ∀ a : Fin 3, IsSubalg rpsAlg ({a, a + 1} : Set (Fin 3)) := fun a {_} hr y hy => by
    by_cases hex : ∃ i, y i = a + 1
    · exact Or.inr (htop a hr y hy hex)
    · have hall : ∀ i, y i = a := fun i => (hy i).resolve_right fun h => hex ⟨i, h⟩
      rw [show y = fun _ => a from funext hall, rpsAlg.op_idem hr]
      exact Or.inl rfl
  have heval : ∀ (a : Fin 3) {k : ℕ} (t : SymTerm k),
      ∃ j : Fin k, t.eval rpsAlg (fun i => if i = j then a + 1 else a) = a + 1 := by
    intro a k t
    induction t with
    | var j => exact ⟨j, by simp⟩
    | op r hr ts ih =>
      obtain ⟨j, hj⟩ := ih ⟨0, hr⟩
      refine ⟨j, htop a hr _ (fun l => IsSubalg.eval_mem (hpair a) (ts l) fun i => ?_)
        ⟨⟨0, hr⟩, hj⟩⟩
      split_ifs <;> simp
  intro k _ S ⟨a₀, ha₀⟩ hneU ⟨t, ht⟩
  have ⟨a, haS, ha1⟩ : ∃ a : Fin 3, a ∈ S ∧ a + 1 ∉ S := by
    by_contra h; push Not at h
    have ha1 := h a₀ ha₀
    have ha2 := h (a₀ + 1) ha1
    exact hneU <| Set.eq_univ_of_forall fun x => by fin_cases a₀ <;> fin_cases x <;> assumption
  obtain ⟨j, hj⟩ := heval a t
  exact ha1 (hj ▸ ht.2.2.2 _ j (fun _ => trivial) fun i hi => by simp [hi, haS])

/-- Concrete nontrivial instantiation of `IsAbsFree23.prod` and `IsAbsFree23.pi` on `rpsAlg`. -/
example :
    IsBinAbsFree rpsAlg ∧ IsAbsFree23 (rpsAlg.prod rpsAlg) ∧
      IsAbsFree23 (SymAlg.pi fun _ : Fin 2 => rpsAlg) :=
  ⟨rpsAlg_isAbsFree23.isBinAbsFree, rpsAlg_isAbsFree23.prod rpsAlg_isAbsFree23,
    IsAbsFree23.pi fun _ => rpsAlg_isAbsFree23⟩

/-- Concrete nontrivial application of `left_center_ternary_absorbing_of_no_binabs`: for
`R = {(a, b) ∈ Bool × Fin 3 | a = true ∨ b = 0} ≤ boolJoinAlg × rpsAlg`, the proper nonempty left
center `{true}` is forced to be `3`-ary absorbing in `boolJoinAlg`. -/
example : IsAbsorbing boolJoinAlg 3 ({true} : Set Bool) := by
  let R : Set (Bool × Fin 3) := {p | p.1 = true ∨ p.2 = 0}
  have hR : IsSubalg (boolJoinAlg.prod rpsAlg) R := fun hr x hx => by
    by_cases ht : ∃ i, (x i).1 = true
    · exact Or.inl (decide_eq_true ht)
    · have hall0 : ∀ i, (x i).2 = 0 := fun i => (hx i).resolve_left fun h => ht ⟨i, h⟩
      refine Or.inr ?_
      change rpsAlg.op _ hr (Prod.snd ∘ x) = 0
      rw [show (Prod.snd ∘ x) = fun _ => (0 : Fin 3) from funext hall0, rpsAlg.op_idem hr]
  have hC : {a : Bool | ∀ b : Fin 3, (a, b) ∈ R} = {true} := by
    ext a; cases a
    · refine ⟨fun h => ?_, fun h => Bool.noConfusion h⟩
      rcases h 1 with h1 | h1
      · exact Bool.noConfusion h1
      · exact absurd h1 (by decide)
    · simp [R]
  rw [← hC]
  exact left_center_ternary_absorbing_of_no_binabs rpsAlg_isAbsFree23.isBinAbsFree hR
    (fun a => ⟨0, Or.inr rfl⟩)

/-- Boundary applications of `left_center_ternary_absorbing_of_no_binabs` with empty left center
(diagonal relation on `rpsAlg × rpsAlg`) and universal left center (`Set.univ` on
`boolJoinAlg × rpsAlg`). -/
example :
    IsAbsorbing rpsAlg 3 (∅ : Set (Fin 3)) ∧ IsAbsorbing boolJoinAlg 3 (Set.univ : Set Bool) := by
  refine ⟨?_, ?_⟩
  · have hC : {a : Fin 3 | ∀ b : Fin 3, (a, b) ∈ ({p : Fin 3 × Fin 3 | p.1 = p.2} : Set _)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun a ha => by
        have h := ha (a + 1); fin_cases a <;> cases h
    have hR : IsSubalg (rpsAlg.prod rpsAlg) {p : Fin 3 × Fin 3 | p.1 = p.2} := fun hr x hx =>
      congrArg (rpsAlg.op _ hr) (funext hx)
    exact hC ▸ left_center_ternary_absorbing_of_no_binabs rpsAlg_isAbsFree23.isBinAbsFree hR
      (fun a => ⟨a, rfl⟩)
  · have hC : {a : Bool | ∀ b : Fin 3, (a, b) ∈ (Set.univ : Set (Bool × Fin 3))} = Set.univ :=
      Set.eq_univ_of_forall fun _ _ => trivial
    exact hC ▸ left_center_ternary_absorbing_of_no_binabs rpsAlg_isAbsFree23.isBinAbsFree
      (isSubalg_univ (boolJoinAlg.prod rpsAlg)) (fun _ => ⟨0, trivial⟩)

/-- Concrete nontrivial application of `subdirect_linked_eq_univ` and `linkedCongL`: the subalgebra
of `rpsAlg × rpsAlg` generated by the off-diagonal relation `{(a, b) | a ≠ b}` is subdirect and
linked (hence has top left linkedness congruence) and therefore equals `Set.univ`, forcing every
diagonal pair `(a, a)` into `Subgen (rpsAlg.prod rpsAlg) {p | p.1 ≠ p.2}`. -/
example :
    let R : Set (Fin 3 × Fin 3) := {p | Subgen (rpsAlg.prod rpsAlg) {q | q.1 ≠ q.2} p}
    ∃ (hR : IsSubalg (rpsAlg.prod rpsAlg) R) (hSub : IsSubdirect R),
      linkedCongL hR hSub = SymCong.top rpsAlg ∧ R = Set.univ ∧
        ∀ a : Fin 3, Subgen (rpsAlg.prod rpsAlg) {q | q.1 ≠ q.2} (a, a) := by
  intro R
  have hmem : ∀ {a b : Fin 3}, a ≠ b → (a, b) ∈ R := fun h => Subgen.mem h
  have hR : IsSubalg (rpsAlg.prod rpsAlg) R := isSubalg_subgen _ _
  have hSub : IsSubdirect R :=
    ⟨fun a => ⟨a + 1, hmem (by fin_cases a <;> decide)⟩,
     fun b => ⟨b + 1, hmem (by fin_cases b <;> decide)⟩⟩
  have hLink : IsLinked R := ⟨1, Nat.one_pos, Set.eq_univ_of_forall fun ⟨a₁, a₂⟩ => by
    simp only [relPow, SetRel.id_comp]
    obtain ⟨b, hb1, hb2⟩ : ∃ b : Fin 3, a₁ ≠ b ∧ a₂ ≠ b := by
      fin_cases a₁ <;> fin_cases a₂ <;> decide
    exact ⟨b, hmem hb1, hmem hb2⟩⟩
  have hU := subdirect_linked_eq_univ rpsAlg_isAbsFree23 rpsAlg_isAbsFree23 hR hSub hLink
  exact ⟨hR, hSub, (linkedCongL_top_iff_isLinked hR hSub).mpr hLink, hU,
    fun a => show (a, a) ∈ R by rw [hU]; trivial⟩

end CslibFrontierTests.Logics.Polymorphism.SymmetricAbsorption
end

/-! ## Logics/Polymorphism/SymmetricSubdirect.lean -/

section
namespace CslibFrontierTests.Logics.Polymorphism.SymmetricSubdirect

open Cslib.Logic.Polymorphism

/-- Concrete Boolean join-semilattice `SymAlg Bool`. -/
def joinBoolAlg : SymAlg Bool where
  op r _ x := decide (∃ i : Fin r, x i = true)
  op_perm _ x σ := decide_eq_decide.mpr
    ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩
  op_idem hr a := by
    have : Nonempty (Fin _) := ⟨⟨0, hr⟩⟩
    cases a <;> simp

/-- Concrete nontrivial instantiation of `helly2_ternary_absorbing` on four coordinate-absorbing
subalgebras of `Fin 4 → joinBoolAlg` absorbed by the ternary join term. -/
example :
    let F : Fin 4 → Set (Fin 4 → Bool) := fun k => {f | f k = true}
    (⋂ k : Fin 4, F k).Nonempty := by
  intro F
  let P := SymAlg.pi fun _ : Fin 4 => joinBoolAlg
  let t : SymTerm 3 := SymTerm.op 3 (by decide) ![.var 0, .var 1, .var 2]
  have habs : ∀ k : Fin 4, IsAbsorbingInBy P t (F k) Set.univ := fun k =>
    ⟨fun hr x hx =>
        decide_eq_true (p := ∃ i, x i k = true) ⟨⟨0, hr⟩, hx _⟩,
      isSubalg_univ P, Set.subset_univ _, fun x j _ hx => by
        let i₀ : Fin 3 := if j = 0 then 1 else 0
        have hne : i₀ ≠ j := by fin_cases j <;> decide
        change decide (∃ i : Fin 3, x i k = true) = true
        exact decide_eq_true (p := ∃ i : Fin 3, x i k = true) ⟨i₀, hx i₀ hne⟩⟩
  exact helly2_ternary_absorbing (by decide : 0 < 4) F habs fun _ _ =>
    ⟨fun _ => true, rfl, rfl⟩

/-- Concrete 3-element cyclic tournament `SymAlg (Fin 3)` in which `a + 1` absorbs `{a, a + 1}` and
full 3-element subsets map to `0`. -/
def tourAlg : SymAlg (Fin 3) where
  op r hr x :=
    let S : Finset (Fin 3) := Finset.univ.image x
    if S = {0, 1} then 1 else if S = {1, 2} then 2 else if S = {0, 2} then 0
    else if S.card = 1 then x ⟨0, hr⟩ else 0
  op_perm hr x σ := by
    have hS : Finset.univ.image (x ∘ σ) = Finset.univ.image x := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ.symm i, by simpa using hi⟩⟩
    simp only [hS]
    split_ifs with _ _ _ hc
    · rfl
    · rfl
    · rfl
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc
      have hmem : ∀ i, x i = v := fun i =>
        Finset.mem_singleton.mp (hv ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
      exact (hmem (σ ⟨0, hr⟩)).trans (hmem ⟨0, hr⟩).symm
    · rfl
  op_idem hr a := by
    have hS : (Finset.univ.image fun _ : Fin _ => a) = {a} :=
      Finset.image_const ⟨⟨0, hr⟩, Finset.mem_univ _⟩ a
    simp only [hS]
    fin_cases a <;> decide

private theorem tourAlg_op_edge (a : Fin 3) {k : ℕ} (hk : 0 < k) (z : Fin k → Fin 3)
    (hz : ∀ i, z i = a ∨ z i = a + 1) (hex : ∃ i, z i = a + 1) :
    tourAlg.op k hk z = a + 1 := by
  obtain ⟨i₁, hi₁⟩ := hex
  by_cases hza : ∃ i, z i = a
  · obtain ⟨i₀, hi₀⟩ := hza
    have hS : Finset.univ.image z = {a, a + 1} := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨i, hi⟩ => hi ▸ hz i, fun h => h.elim (fun h => ⟨i₀, hi₀.trans h.symm⟩)
        (fun h => ⟨i₁, hi₁.trans h.symm⟩)⟩
    simp only [tourAlg, hS]
    fin_cases a
    · simp
    · rw [ite_eq_right (by decide), ite_eq_left (by decide)]; rfl
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]; rfl
  · have hall : z = fun _ => a + 1 := funext fun i => (hz i).resolve_left fun h => hza ⟨i, h⟩
    simpa [hall] using tourAlg.op_idem hk (a + 1)

private theorem tourAlg_exists_var {r : ℕ} (t : SymTerm r) :
    ∃ j : Fin r, ∀ (a : Fin 3) (y : Fin r → Fin 3),
      (∀ i, y i = a ∨ y i = a + 1) → y j = a + 1 → t.eval tourAlg y = a + 1 := by
  have hsub : ∀ a : Fin 3, IsSubalg tourAlg ({a, a + 1} : Set (Fin 3)) := fun a _ hs z hz => by
    by_cases hex : ∃ m, z m = a + 1
    · exact Or.inr (tourAlg_op_edge a hs z hz hex)
    · have hall : z = fun _ => a := funext fun m => (hz m).resolve_right fun h => hex ⟨m, h⟩
      simpa [hall] using Or.inl (tourAlg.op_idem hs a)
  have hmem : ∀ (a : Fin 3) {r : ℕ} (s : SymTerm r) (y : Fin r → Fin 3),
      (∀ i, y i = a ∨ y i = a + 1) → s.eval tourAlg y ∈ ({a, a + 1} : Set (Fin 3)) := by
    intro a _ s y hy
    induction s with
    | var i => exact hy i
    | op k hk ts ih => exact hsub a hk _ ih
  induction t with
  | var j => exact ⟨j, fun _ _ _ hj => hj⟩
  | op k hk ts ih =>
    obtain ⟨j, hj⟩ := ih ⟨0, hk⟩
    exact ⟨j, fun a y hy hyj =>
      tourAlg_op_edge a hk _ (fun i => hmem a (ts i) y hy) ⟨⟨0, hk⟩, hj a y hy hyj⟩⟩

theorem tourAlg_isAbsFree23 : IsAbsFree23 tourAlg := fun _ _ B ⟨a₀, ha₀⟩ hne ⟨t, hB⟩ => by
  obtain ⟨j, hj⟩ := tourAlg_exists_var t
  have hsucc : ∀ a ∈ B, a + 1 ∈ B := fun a ha => by
    let y := fun i => if i = j then a + 1 else a
    have hmem : t.eval tourAlg y ∈ B :=
      hB.2.2.2 y j (fun _ => trivial) fun i hi => by simp [y, hi, ha]
    rwa [hj a y (fun i => by by_cases h : i = j <;> simp [y, h]) (by simp [y])] at hmem
  refine hne (Set.eq_univ_of_forall fun b => ?_)
  have h1 := hsucc a₀ ha₀
  have h2 := hsucc (a₀ + 1) h1
  fin_cases a₀ <;> fin_cases b <;> assumption

/-- The 3-element cyclic tournament algebra `tourAlg` is congruence-simple. -/
theorem tourAlg_isSimple : SymCong.IsSimple tourAlg := by
  refine ⟨⟨0, 1, by decide⟩, fun θ => ?_⟩
  by_cases h : ∃ a b : Fin 3, a ≠ b ∧ θ.r a b
  · refine Or.inr ?_; ext x y; refine ⟨fun _ => trivial, fun _ => ?_⟩
    obtain ⟨a, b, hab, hr⟩ := h
    have hop : ∀ u v w : Fin 3, θ.r u v → θ.r (tourAlg.op2 u w) (tourAlg.op2 v w) :=
      fun u v w huv => θ.op_rel (by decide : 0 < 2) ![u, w] ![v, w] fun i => by
        fin_cases i
        · exact huv
        · exact θ.refl w
    have h01_02 : θ.r 0 1 → θ.r 0 2 := fun h01 => by
      have := hop 0 1 2 h01
      rwa [show tourAlg.op2 0 2 = 0 by decide, show tourAlg.op2 1 2 = 2 by decide] at this
    have h12_10 : θ.r 1 2 → θ.r 1 0 := fun h12 => by
      have := hop 1 2 0 h12
      rwa [show tourAlg.op2 1 0 = 1 by decide, show tourAlg.op2 2 0 = 0 by decide] at this
    have h20_21 : θ.r 2 0 → θ.r 2 1 := fun h20 => by
      have := hop 2 0 1 h20
      rwa [show tourAlg.op2 2 1 = 2 by decide, show tourAlg.op2 0 1 = 1 by decide] at this
    have ⟨h01, h02⟩ : θ.r 0 1 ∧ θ.r 0 2 := by
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact ⟨hr, h01_02 hr⟩
      · exact ⟨θ.trans hr (h20_21 (θ.symm hr)), hr⟩
      · exact ⟨θ.symm hr, h01_02 (θ.symm hr)⟩
      · exact (hab rfl).elim
      · have h01' := θ.symm (h12_10 hr); exact ⟨h01', h01_02 h01'⟩
      · exact ⟨θ.trans (θ.symm hr) (h20_21 hr), θ.symm hr⟩
      · have h01' := θ.symm (h12_10 (θ.symm hr)); exact ⟨h01', h01_02 h01'⟩
      · exact (hab rfl).elim
    have h0 : ∀ z : Fin 3, θ.r 0 z := fun z => by
      fin_cases z
      · exact θ.refl 0
      · exact h01
      · exact h02
    exact θ.trans (θ.symm (h0 x)) (h0 y)
  · refine Or.inl ?_; ext x y; refine ⟨fun hxy => ?_, fun hxy => hxy ▸ θ.refl x⟩
    by_contra hne
    exact h ⟨x, y, hne, hxy⟩

/-- Concrete nontrivial instantiation of `cong_prod_simple_eq_proj`,
`exists_subdirect_pi_simple_basis`, `subdirect_pi_simple_mem_iff`, and `chinese_remainder_surj` on
finite products of the 3-element simple absorption-free algebra `tourAlg` (including the 9-element
subdirect subalgebra `Z = {z : Fin 3 → Fin 3 | z 2 = z 0} ⊊ Fin 3 → Fin 3` and the 9-element
non-simple product `tourAlg.prod tourAlg`). -/
example :
    let Z : Set (Fin 3 → Fin 3) := {z | z 2 = z 0}
    (∃ S : Finset (Fin 3),
      Function.Bijective (fun (w : Z) (i : ↥S) => w.val i.val) ∧
      ∀ i : Fin 3, ∃ j ∈ S, {p : Fin 3 × Fin 3 | ∃ w ∈ Z, w i = p.1 ∧ w j = p.2} ≠ Set.univ) ∧
    (∀ z : Fin 3 → Fin 3, z ∈ Z ↔ ∀ i j : Fin 3, ∃ w ∈ Z, w i = z i ∧ w j = z j) ∧
    (∀ θ : SymCong (tourAlg.prod tourAlg),
      θ = SymCong.bot _ ∨ θ = SymCong.top _ ∨
        (∀ p q, θ.r p q ↔ p.1 = q.1) ∨ (∀ p q, θ.r p q ↔ p.2 = q.2)) ∧
    Function.Surjective (fun (p : Fin 3 × Fin 3)
      (θ : {θ : SymCong (tourAlg.prod tourAlg) // SymCong.IsMaxCong θ}) =>
        θ.val.mkHom.toFun p) := by
  intro Z
  have hZ : IsSubalg (SymAlg.pi fun _ : Fin 3 => tourAlg) Z := fun hr x hx => by
    simp only [Z, Set.mem_ofPred_eq, SymAlg.pi_op]
    exact congrArg (tourAlg.op _ hr) (funext hx)
  have hSub : ∀ (i : Fin 3) (b : Fin 3), ∃ z ∈ Z, z i = b := fun _ b =>
    ⟨fun _ => b, rfl, rfl⟩
  exact ⟨exists_subdirect_pi_simple_basis (fun _ => tourAlg_isAbsFree23)
      (fun _ => tourAlg_isSimple) hZ ⟨fun _ => 0, rfl⟩ hSub,
    subdirect_pi_simple_mem_iff (fun _ => tourAlg_isAbsFree23) (fun _ => tourAlg_isSimple)
      hZ ⟨fun _ => 0, rfl⟩ hSub,
    cong_prod_simple_eq_proj tourAlg_isAbsFree23 tourAlg_isSimple tourAlg_isAbsFree23
      tourAlg_isSimple,
    chinese_remainder_surj (tourAlg_isAbsFree23.prod tourAlg_isAbsFree23)⟩

end CslibFrontierTests.Logics.Polymorphism.SymmetricSubdirect
end
