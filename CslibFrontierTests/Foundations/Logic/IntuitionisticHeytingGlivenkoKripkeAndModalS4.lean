/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.IntuitionisticHeytingGlivenkoKripkeAndModalS4

set_option linter.privateModule false

/-!
# Witness, Non-Vacuity, and Axiom Tests for `IntuitionisticHeytingGlivenkoKripkeAndModalS4`

Ordinary-`import` `module`-client tests (strictly zero-`Real`, zero-`Complex`,
zero-`TopologicalSpace`, and zero-`noncomputable`, with zero `import all` and zero public
declarations) exercising all 75 public declarations of
`CslibFrontier.Logics.Propositional.IntuitionisticHeytingGlivenkoKripkeAndModalS4`:

1. `Cslib.Logic.PL.Proposition ℕ` subformula/variable closure, `IPCProvable` and
   `Cslib.Logic.PL.Frege.IsProof` deduction and weakening, computable `LindenbaumIPC`
   `HeytingAlgebra`, Heyting and Boolean/truth-table completeness, Glivenko double-negation
   theorems, and Gödel–Gentzen negative translation;
2. Kripke `FinPosetKripke` forcing, explicit bounded `< 2 ^ |ipcSubforms|` FMP, kernel `by decide`
   on `ipcDecideBool`/`instDecidableIPCProvableNil` (restricted to `|ipcSubforms| = 1`, including
   compressed valuation on `.atom 100`), explicit `2`–`3`-world countermodels for
   LEM/DNE/Peirce/Dummett/WEM, linear-frame Dummett validity, `gluePosetKripkeRoot` root pins and
   branch preservation, and the exact disjunction property;
3. Modal `S4` syntax, explicit bounded `2 ^ |s4Subforms|` preorder-Kripke FMP, boxed disjunction
   property, `S5`/`B` countermodels, kernel `by decide` on `s4DecideBool` /
   `instDecidableS4ProvableNil` (restricted to `|s4Subforms| = 1`, including `.var 100`), and the
   faithful Gödel–McKinsey–Tarski `IPC ↪ S4` box embedding;
4. Constructive (choice-free) `#guard_msgs (whitespace := lax) in #print axioms` guards.
-/

assert_not_exists Real
assert_not_exists Complex
assert_not_exists TopologicalSpace

namespace CslibFrontierTests.Foundations.Logic.IntuitionisticHeytingKripkeS4

open Cslib.Logic.PL Cslib.Logic.IntuitionisticHeytingAndKripke

/-! ### 1. IPC & Frege calculi, deduction, Heyting completeness, Glivenko, & Gödel–Gentzen -/

example : ipcDneg (.atom 0) = Proposition.imp (.imp (.atom 0) .falsum) .falsum := rfl
example : (ipcSubforms .falsum).card = 1 := by decide
example : (ipcSubforms (.atom 0)).card = 1 := by decide
example : (ipcSubforms (.imp (.and (.atom 0) (.atom 1)) (.or (.atom 0) .falsum))).card = 6 := by
  simp [ipcSubforms]
example : ipcVars (.imp (.and (.atom 0) (.atom 1)) (.or (.atom 0) .falsum)) = {0, 1} := by decide

-- Focused subformula & variable closure witnesses
example :
    let φ : Proposition ℕ :=
      .and (.imp (.atom 0) (.atom 1)) (.or (.and (.atom 0) (.atom 1)) (.or (.atom 0) (.atom 1)))
    φ ∈ ipcSubforms φ :=
  mem_ipcSubforms_self _

example : 1 ≤ (ipcSubforms (.atom 0)).card := one_le_card_ipcSubforms (.atom 0)

example :
    .atom 0 ∈ ipcSubforms (.and (.atom 0) (.atom 1)) ∧
      .atom 1 ∈ ipcSubforms (.and (.atom 0) (.atom 1)) :=
  mem_ipcSubforms_of_and (mem_ipcSubforms_self (.and (.atom 0) (.atom 1)))

example :
    .atom 0 ∈ ipcSubforms (.or (.atom 0) (.atom 1)) ∧
      .atom 1 ∈ ipcSubforms (.or (.atom 0) (.atom 1)) :=
  mem_ipcSubforms_of_or (mem_ipcSubforms_self (.or (.atom 0) (.atom 1)))

example :
    .atom 0 ∈ ipcSubforms (.imp (.atom 0) (.atom 1)) ∧
      .atom 1 ∈ ipcSubforms (.imp (.atom 0) (.atom 1)) :=
  mem_ipcSubforms_of_imp (mem_ipcSubforms_self (.imp (.atom 0) (.atom 1)))

example :
    .atom 0 ∈ ipcSubforms (.imp (.atom 0) (.atom 1)) ↔
      0 ∈ ipcVars (.imp (.atom 0) (.atom 1)) :=
  atom_mem_ipcSubforms_iff (.imp (.atom 0) (.atom 1)) 0

-- Focused deduction and weakening witnesses for IPC and Frege
example :
    IPCProvable [.atom 1, .atom 0] (.atom 0) ↔
      IPCProvable [.atom 0] (.imp (.atom 1) (.atom 0)) :=
  ipc_deduction_iff [.atom 0] (.atom 1) (.atom 0)

example : IPCProvable [.atom 0, .atom 1] (.atom 0) :=
  ipc_weaken (fun _ h => by simp_all) (.ax (by simp : Proposition.atom 0 ∈ [.atom 0]))

example :
    (∃ L, Frege.IsProof [.atom 1, .atom 0] L ∧ .atom 0 ∈ L) ↔
      (∃ L, Frege.IsProof [.atom 0] L ∧ Proposition.imp (.atom 1) (.atom 0) ∈ L) :=
  frege_deduction_iff [.atom 0] (.atom 1) (.atom 0)

example : ∃ L, Frege.IsProof [.atom 0, .atom 1] L ∧ .atom 0 ∈ L :=
  frege_weaken (Γ := [.atom 0]) (fun _ h => by simp_all)
    ⟨[.atom 0], Frege.IsProof.nil.hyp List.mem_cons_self, List.mem_cons_self⟩

-- Concrete `Proposition.eval` over `Bool`
example :
    Proposition.eval (fun p => decide (p = 0))
      (.imp (.and (.atom 0) (.atom 1)) (.or (.atom 0) .falsum)) = true := by decide

-- Focused `ipcEquivSetoid` and `LindenbaumIPC` witnesses
example :
    (ipcEquivSetoid [.atom 0]).r (.atom 0) (.atom 0) ↔
      IPCProvable [.atom 0] (.imp (.atom 0) (.atom 0)) ∧
        IPCProvable [.atom 0] (.imp (.atom 0) (.atom 0)) :=
  ipcEquivSetoid_r_iff [.atom 0] (.atom 0) (.atom 0)

example :
    (Quotient.mk (ipcEquivSetoid [.atom 0]) (.atom 0) : LindenbaumIPC [.atom 0]) ≤
      Quotient.mk (ipcEquivSetoid [.atom 0]) (.or (.atom 0) (.atom 1)) ↔
      IPCProvable [.atom 0] (.imp (.atom 0) (.or (.atom 0) (.atom 1))) :=
  lindenbaumIPC_mk_le_iff [.atom 0] (.atom 0) (.or (.atom 0) (.atom 1))

example :
    Proposition.eval
      (fun p => (Quotient.mk (ipcEquivSetoid [.atom 0]) (.atom p) : LindenbaumIPC [.atom 0]))
      (.atom 0) = Quotient.mk (ipcEquivSetoid [.atom 0]) (.atom 0) :=
  lindenbaumIPC_eval_eq_mk [.atom 0] (.atom 0)

example :
    (Quotient.mk (ipcEquivSetoid [.atom 0]) (.atom 0) : LindenbaumIPC [.atom 0]) = ⊤ ↔
      IPCProvable [.atom 0] (.atom 0) :=
  lindenbaumIPC_mk_eq_top_iff [.atom 0] (.atom 0)

-- Direct soundness witness for `ipc_heyting_soundness` on `Bool`
example :
    Proposition.eval (fun p => decide (p = 0)) (.imp (.atom 0) (.or (.atom 0) (.atom 1))) = ⊤ :=
  ipc_heyting_soundness (.orIntroL (.atom 0) (.atom 1)) (fun p => decide (p = 0))
    (fun _ h => (List.not_mem_nil h).elim)

-- Two-way witness for `ipc_heyting_completeness_iff`
example :
    IPCProvable [] (.imp (.atom 0) (.imp (.atom 1) (.atom 0))) ↔
      ∀ (H : Type) [HeytingAlgebra H] (v : ℕ → H),
        (∀ ψ ∈ ([] : List (Proposition ℕ)), Proposition.eval v ψ = ⊤) →
        Proposition.eval v (.imp (.atom 0) (.imp (.atom 1) (.atom 0))) = ⊤ :=
  ipc_heyting_completeness_iff [] (.imp (.atom 0) (.imp (.atom 1) (.atom 0)))

-- Focused Boolean-algebra and `Bool` completeness witnesses for classical `Frege.IsProof`
example :
    (∃ L, Frege.IsProof [] L ∧ Proposition.or (.atom 0) (Proposition.atom 0).neg ∈ L) ↔
      ∀ (B : Type) [BooleanAlgebra B] (v : ℕ → B),
        (∀ ψ ∈ ([] : List (Proposition ℕ)), Proposition.eval v ψ = ⊤) →
        Proposition.eval v (Proposition.or (.atom 0) (Proposition.atom 0).neg) = ⊤ :=
  frege_boolean_completeness_iff [] (Proposition.or (.atom 0) (Proposition.atom 0).neg)

example :
    (∃ L, Frege.IsProof [] L ∧ Proposition.or (.atom 0) (Proposition.atom 0).neg ∈ L) ↔
      ∀ v : ℕ → Bool,
        (∀ ψ ∈ ([] : List (Proposition ℕ)), Proposition.eval v ψ = true) →
        Proposition.eval v (Proposition.or (.atom 0) (Proposition.atom 0).neg) = true :=
  frege_bool_completeness_iff [] (Proposition.or (.atom 0) (Proposition.atom 0).neg)

-- Focused Glivenko witnesses
example :
    (∃ L, Frege.IsProof [] L ∧ Proposition.or (.atom 0) (Proposition.atom 0).neg ∈ L) ↔
      IPCProvable [] (ipcDneg (Proposition.or (.atom 0) (Proposition.atom 0).neg)) :=
  glivenko_double_negation_iff [] (Proposition.or (.atom 0) (Proposition.atom 0).neg)

example :
    (∃ L, Frege.IsProof [] L ∧ (Proposition.atom 0).neg ∈ L) ↔
      IPCProvable [] (Proposition.atom 0).neg :=
  glivenko_neg_iff [] (.atom 0)

example :
    (∃ L, Frege.IsProof ([] : List (Proposition ℕ)) L ∧ .falsum ∈ L) ↔ IPCProvable [] .falsum :=
  glivenko_falsum_iff []

-- Concrete consequence of Glivenko: double-negated LEM IS provable in IPC
example : IPCProvable [] (ipcDneg (Proposition.or (.atom 0) (Proposition.atom 0).neg)) := by
  have hcpc : ∃ L, Frege.IsProof [] L ∧ Proposition.or (.atom 0) (Proposition.atom 0).neg ∈ L :=
    (frege_bool_completeness_iff [] _).mpr fun v _ => by
      simp only [Proposition.neg, Proposition.eval_or_bool, Proposition.eval_imp_bool,
        Proposition.eval_atom_bool, Proposition.eval_bot_bool]
      cases v 0 <;> decide
  exact (glivenko_double_negation_iff [] _).mp hcpc

-- Concrete reduction of `godelGentzenTrans` and focused Gödel–Gentzen witnesses
example :
    godelGentzenTrans (.or (.atom 0) (.atom 1)) =
      (Proposition.and (ipcDneg (.atom 0)).neg (ipcDneg (.atom 1)).neg).neg := rfl

example :
    IPCProvable [] (.imp (ipcDneg (godelGentzenTrans (.or (.atom 0) (.atom 1))))
      (godelGentzenTrans (.or (.atom 0) (.atom 1)))) :=
  godelGentzenTrans_dneg_stable (.or (.atom 0) (.atom 1))

example :
    (∃ L, Frege.IsProof [] L ∧
        Proposition.imp (.or (.atom 0) (.atom 1)) (godelGentzenTrans (.or (.atom 0) (.atom 1))) ∈
          L) ∧
      (∃ L, Frege.IsProof [] L ∧
        Proposition.imp (godelGentzenTrans (.or (.atom 0) (.atom 1))) (.or (.atom 0) (.atom 1)) ∈
          L) :=
  godelGentzenTrans_frege_equiv (.or (.atom 0) (.atom 1))

example :
    IPCProvable [] (godelGentzenTrans (Proposition.or (.atom 0) (Proposition.atom 0).neg)) := by
  have hcpc : ∃ L, Frege.IsProof [] L ∧ Proposition.or (.atom 0) (Proposition.atom 0).neg ∈ L :=
    (frege_bool_completeness_iff [] _).mpr fun v _ => by
      simp only [Proposition.neg, Proposition.eval_or_bool, Proposition.eval_imp_bool,
        Proposition.eval_atom_bool, Proposition.eval_bot_bool]
      cases v 0 <;> decide
  exact (godel_gentzen_negative_translation_iff [] _).mp hcpc

/-! ### 2. Kripke FMP, computable decidability (H1-safe), Dummett, root gluing, & DP -/

private def countermodelM2 : FinPosetKripke 2 where
  leRel := fun u v => decide (u.val ≤ v.val)
  val := fun u p => decide (u.val = 1 ∧ p = 0)
  refl := fun _ => decide_eq_true (Nat.le_refl _)
  trans := fun _ _ _ huv hvw =>
    decide_eq_true (Nat.le_trans (of_decide_eq_true huv) (of_decide_eq_true hvw))
  antisymm := fun _ _ huv hvu =>
    Fin.ext (Nat.le_antisymm (of_decide_eq_true huv) (of_decide_eq_true hvu))
  monotone_val := fun u v p huv hu => by
    have hle := of_decide_eq_true huv
    rcases of_decide_eq_true hu with ⟨hu1, hp0⟩
    exact decide_eq_true ⟨by omega, hp0⟩

private def countermodelM3 : FinPosetKripke 3 where
  leRel := fun u v => decide (u.val = 0 ∨ u = v)
  val := fun u p => decide ((u.val = 1 ∧ p = 0) ∨ (u.val = 2 ∧ p = 1))
  refl := fun _ => decide_eq_true (Or.inr rfl)
  trans := fun _ _ _ huv hvw => by
    rcases of_decide_eq_true huv with h0 | rfl
    · exact decide_eq_true (Or.inl h0)
    · exact hvw
  antisymm := fun _ _ huv hvu => by
    rcases of_decide_eq_true huv with hu0 | rfl
    · rcases of_decide_eq_true hvu with hv0 | hEq
      · exact Fin.ext (hu0.trans hv0.symm)
      · exact hEq.symm
    · rfl
  monotone_val := fun _ _ _ huv hu => by
    rcases of_decide_eq_true huv with hu0 | rfl
    · rcases of_decide_eq_true hu with ⟨h1, _⟩ | ⟨h2, _⟩ <;> omega
    · exact hu

private def singleWorldPoset (b : Bool) : FinPosetKripke 1 where
  leRel := fun _ _ => true
  val := fun _ _ => b
  refl := fun _ => rfl
  trans := fun _ _ _ _ _ => rfl
  antisymm := fun u v _ _ => Fin.ext (by have := u.isLt; have := v.isLt; omega)
  monotone_val := fun _ _ _ _ h => h

-- Millisecond `by decide` countermodel evaluations via `@[expose]` `ipcKripkeForces`
example :
    ipcKripkeForces countermodelM2 0 (Proposition.or (.atom 0) (Proposition.atom 0).neg) = false ∧
      ipcKripkeForces countermodelM2 0 (Proposition.imp (ipcDneg (.atom 0)) (.atom 0)) = false ∧
      ipcKripkeForces countermodelM2 0
        (Proposition.imp (.imp (.imp (.atom 0) (.atom 1)) (.atom 0)) (.atom 0)) = false ∧
      ipcKripkeForces countermodelM2 0
        (Proposition.or (.imp (.atom 0) (.atom 1)) (.imp (.atom 1) (.atom 0))) = true := by
  decide

example :
    ipcKripkeForces countermodelM3 0
        (Proposition.or (.imp (.atom 0) (.atom 1)) (.imp (.atom 1) (.atom 0))) = false ∧
      ipcKripkeForces countermodelM3 0
        (Proposition.or (Proposition.atom 0).neg (ipcDneg (.atom 0))) = false := by
  decide

-- Focused monotonicity & soundness witnesses
example (h0 : ipcKripkeForces countermodelM2 0 (.atom 0) = true) :
    ipcKripkeForces countermodelM2 1 (.atom 0) = true :=
  ipcKripkeForces_monotone countermodelM2 (.atom 0) (by decide) h0

example :
    ipcKripkeForces countermodelM2 0 (.imp (.atom 0) (.atom 0)) = true :=
  ipcKripkeForces_sound countermodelM2 0
    ((ipc_deduction_iff [] (.atom 0) (.atom 0)).mp (.ax List.mem_cons_self))
    (fun _ hm => (List.not_mem_nil hm).elim)

-- Explicit bounded `< 2 ^ |ipcSubforms|` FMP witness (no `falsum ∈ subforms` premise)
example :
    IPCProvable [] (.atom 0) ↔
      ∀ (m : ℕ), 1 ≤ m → m < 2 ^ (ipcSubforms (.atom 0)).card →
        ∀ (M : FinPosetKripke m) (w : Fin m), ipcKripkeForces M w (.atom 0) = true :=
  ipc_kripke_fmp_completeness_iff (.atom 0)

-- H1-safe kernel `by decide` on `ipcDecideBool` & `instDecidableIPCProvableNil` (`|subforms| = 1`,
-- including compressed valuation for large atom index `100`)
example : ipcDecideBool .falsum = false := by decide
example : ipcDecideBool (.atom 0) = false := by decide
example : ipcDecideBool (.atom 100) = false := by decide
example : ¬ IPCProvable [] .falsum := by decide
example : ¬ IPCProvable [] (.atom 0) := by decide

-- Fast `ipcDecideBool_eq_true_iff` witnesses on multi-subformula formulas (zero brute-force blowup)
example : ipcDecideBool (.imp (.atom 0) (.atom 0)) = true :=
  (ipcDecideBool_eq_true_iff (.imp (.atom 0) (.atom 0))).mpr
    ((ipc_deduction_iff [] (.atom 0) (.atom 0)).mp (.ax List.mem_cons_self))

example : ipcDecideBool (Proposition.or (.atom 0) (Proposition.atom 0).neg) = false :=
  Bool.eq_false_iff.mpr fun h =>
    ipc_not_provable_lem 0 ((ipcDecideBool_eq_true_iff _).mp h)

-- Focused unprovability and linear-frame Dummett validity witnesses (zero unused args)
example : ¬ IPCProvable [] (Proposition.or (.atom 0) (Proposition.atom 0).neg) :=
  ipc_not_provable_lem 0

example : ¬ IPCProvable [] (Proposition.imp (ipcDneg (.atom 0)) (.atom 0)) :=
  ipc_not_provable_dne 0

example :
    ¬ IPCProvable [] (Proposition.imp (.imp (.imp (.atom 0) (.atom 1)) (.atom 0)) (.atom 0)) :=
  ipc_not_provable_peirce (by decide : (0 : ℕ) ≠ 1)

example :
    ¬ IPCProvable [] (Proposition.or (.imp (.atom 0) (.atom 1)) (.imp (.atom 1) (.atom 0))) :=
  ipc_not_provable_dummett (by decide : (0 : ℕ) ≠ 1)

example : ¬ IPCProvable [] (Proposition.or (Proposition.atom 0).neg (ipcDneg (.atom 0))) :=
  ipc_not_provable_wem 0

example :
    ipcKripkeForces countermodelM2 0
      (.or (.imp (.atom 0) (.atom 1)) (.imp (.atom 1) (.atom 0))) = true :=
  ipcKripkeForces_dummett_of_linear countermodelM2
    (fun u v => by simp only [countermodelM2, decide_eq_true_eq]; omega) (.atom 0) (.atom 1) 0

-- Focused root-pin and branch-preservation witnesses for `gluePosetKripkeRoot`
example (w : Fin (1 + 1 + 1)) :
    (gluePosetKripkeRoot (singleWorldPoset true) (singleWorldPoset false)).leRel
      ⟨0, Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one 1) 1⟩ w = true :=
  gluePosetKripkeRoot_leRel_root (singleWorldPoset true) (singleWorldPoset false) w

example (p : ℕ) :
    (gluePosetKripkeRoot (singleWorldPoset true) (singleWorldPoset false)).val
      ⟨0, Nat.add_pos_left (Nat.add_pos_left Nat.zero_lt_one 1) 1⟩ p = false :=
  gluePosetKripkeRoot_val_root (singleWorldPoset true) (singleWorldPoset false) p

example :
    ipcKripkeForces (gluePosetKripkeRoot (singleWorldPoset true) (singleWorldPoset false))
      ⟨1 + (0 : Fin 1).val, Nat.lt_of_lt_of_le (Nat.add_lt_add_left (0 : Fin 1).isLt 1)
        (Nat.le_add_right _ 1)⟩ (.atom 0) =
      ipcKripkeForces (singleWorldPoset true) 0 (.atom 0) :=
  gluePosetKripkeRoot_forces_left (singleWorldPoset true) (singleWorldPoset false) 0 (.atom 0)

example :
    ipcKripkeForces (gluePosetKripkeRoot (singleWorldPoset true) (singleWorldPoset false))
      ⟨1 + 1 + (0 : Fin 1).val, Nat.add_lt_add_left (0 : Fin 1).isLt (1 + 1)⟩ (.atom 0) =
      ipcKripkeForces (singleWorldPoset false) 0 (.atom 0) :=
  gluePosetKripkeRoot_forces_right (singleWorldPoset true) (singleWorldPoset false) 0 (.atom 0)

-- Two-way witness for `ipc_disjunction_property_iff`
example :
    IPCProvable [] (Proposition.or (.atom 0) (Proposition.atom 0).neg) ↔
      IPCProvable [] (.atom 0) ∨ IPCProvable [] (Proposition.atom 0).neg :=
  ipc_disjunction_property_iff (.atom 0) (Proposition.atom 0).neg

example : IPCProvable [] (.or Proposition.verum (.atom 0)) :=
  (ipc_disjunction_property_iff Proposition.verum (.atom 0)).mpr
    (Or.inl ((ipc_deduction_iff [] .falsum .falsum).mp (.ax List.mem_cons_self)))

/-! ### 3. Modal logic `S4`, preorder Kripke FMP, `S5`/`B` separation, & Gödel–McKinsey–Tarski -/

private def countermodelS5B : FinS4Kripke 2 where
  acc := fun u v => decide (u.val ≤ v.val)
  val := fun u _ => decide (u.val = 0)
  refl := fun _ => decide_eq_true (Nat.le_refl _)
  trans := fun _ _ _ huv hvw =>
    decide_eq_true (Nat.le_trans (of_decide_eq_true huv) (of_decide_eq_true hvw))

example : (S4Form.var 0).s4Neg = S4Form.imp (.var 0) .bot := rfl
example : (S4Form.var 0).s4And (.var 1) =
    (S4Form.imp (.var 0) (S4Form.var 1).s4Neg).s4Neg := rfl
example : (S4Form.var 0).s4Or (.var 1) = S4Form.imp (S4Form.var 0).s4Neg (.var 1) := rfl
example : (S4Form.var 0).s4Dia = (S4Form.box (S4Form.var 0).s4Neg).s4Neg := rfl
example : S4Form.bot.s4Subforms.card = 1 := by decide
example : (S4Form.var 0).s4Subforms.card = 1 := by decide
example : (S4Form.box (.imp (.var 0) .bot)).s4Subforms.card = 4 := by
  simp [S4Form.s4Subforms]
example : (S4Form.box (.imp (.var 0) (.var 1))).s4VarList = [0, 1] := rfl
example : ipcVarList (.imp (.atom 0) (.atom 1)) = [0, 1] := rfl

-- Explicit 2-world S5/B countermodel (`0 ≤ 1`, `val w p = (w == 0)`)
example :
    s4KripkeForces countermodelS5B 0 (.imp (S4Form.var 0).s4Dia (.box (S4Form.var 0).s4Dia)) =
        false ∧
      s4KripkeForces countermodelS5B 0 (.imp (.var 0) (.box (S4Form.var 0).s4Dia)) = false ∧
      s4KripkeForces countermodelS5B 0 (.imp (.box (.var 0)) (.var 0)) = true ∧
      s4KripkeForces countermodelS5B 0 (.imp (.box (.var 0)) (.box (.box (.var 0)))) = true := by
  decide

-- Focused witnesses for the split `S4` theorems (zero dummy arguments!)
example : S4Form.imp (.box (.var 0)) (.var 0) ∈ (S4Form.imp (.box (.var 0)) (.var 0)).s4Subforms :=
  mem_s4Subforms_self _

example : S4Provable [.var 0] (.var 0) ↔ S4Provable [] (.imp (.var 0) (.var 0)) :=
  s4_deduction_iff [] (.var 0) (.var 0)

example :
    let φ : S4Form := .imp (.box (.var 0)) (.var 0)
    S4Provable [] φ ↔
      ∀ (m : ℕ), 1 ≤ m → m ≤ 2 ^ φ.s4Subforms.card →
        ∀ (M : FinS4Kripke m) (w : Fin m), s4KripkeForces M w φ = true :=
  s4_kripke_fmp_completeness_iff (.imp (.box (.var 0)) (.var 0))

example :
    S4Provable [] (S4Form.s4Or (.box (.imp (.box (.var 0)) (.var 0))) (.box (.var 0))) ↔
      S4Provable [] (.imp (.box (.var 0)) (.var 0)) ∨ S4Provable [] (.var 0) :=
  s4_boxed_disjunction_property_iff (.imp (.box (.var 0)) (.var 0)) (.var 0)

example : ¬ S4Provable [] (.imp (S4Form.var 0).s4Dia (.box (S4Form.var 0).s4Dia)) :=
  s4_not_provable_ax5 0

example : ¬ S4Provable [] (.imp (.var 0) (.box (S4Form.var 0).s4Dia)) :=
  s4_not_provable_axB 0

-- H1-safe kernel `by decide` on `s4DecideBool` & `instDecidableS4ProvableNil` (`|s4Subforms| = 1`,
-- including compressed valuation for `.var 100`)
example : s4DecideBool .bot = false := by decide
example : s4DecideBool (.var 0) = false := by decide
example : s4DecideBool (.var 100) = false := by decide
example : ¬ S4Provable [] .bot := by decide
example : ¬ S4Provable [] (.var 0) := by decide

-- Fast `s4DecideBool_eq_true_iff` witnesses on multi-subformula `S4` formulas
example : s4DecideBool (.imp (.box (.var 0)) (.var 0)) = true :=
  (s4DecideBool_eq_true_iff (.imp (.box (.var 0)) (.var 0))).mpr (.axT [] (.var 0))

example : s4DecideBool (.imp (S4Form.var 0).s4Dia (.box (S4Form.var 0).s4Dia)) = false :=
  Bool.eq_false_iff.mpr fun h => s4_not_provable_ax5 0 ((s4DecideBool_eq_true_iff _).mp h)

-- Concrete `godelBoxTrans` reduction and focused Gödel–McKinsey–Tarski witnesses
example :
    godelBoxTrans (.imp (.atom 0) (.atom 0)) =
      S4Form.box (S4Form.imp (S4Form.box (.var 0)) (S4Form.box (.var 0))) := rfl

example :
    let lem : Proposition ℕ := Proposition.or (.atom 0) (Proposition.atom 0).neg
    S4Provable [] (.imp (godelBoxTrans lem) (.box (godelBoxTrans lem))) :=
  godelBoxTrans_box_stable (Proposition.or (.atom 0) (Proposition.atom 0).neg)

example : S4Provable [] (godelBoxTrans (.imp (.atom 0) (.atom 0))) :=
  (godel_mckinsey_tarski_s4_embedding_iff (.imp (.atom 0) (.atom 0))).mp
    ((ipc_deduction_iff [] (.atom 0) (.atom 0)).mp (.ax List.mem_cons_self))

example : ¬ S4Provable [] (godelBoxTrans (Proposition.or (.atom 0) (Proposition.atom 0).neg)) :=
  fun h => ipc_not_provable_lem 0 ((godel_mckinsey_tarski_s4_embedding_iff _).mpr h)

/-! ### Constructive (choice-free) `#print axioms` guards -/

/--
info: 'Cslib.Logic.IntuitionisticHeytingAndKripke.ipc_deduction_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms ipc_deduction_iff

/--
info: 'Cslib.Logic.IntuitionisticHeytingAndKripke.ipc_weaken' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms ipc_weaken

/--
info: 'Cslib.Logic.IntuitionisticHeytingAndKripke.ipcEquivSetoid_r_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms ipcEquivSetoid_r_iff

/--
info: 'Cslib.Logic.IntuitionisticHeytingAndKripke.lindenbaumIPC_mk_le_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lindenbaumIPC_mk_le_iff

/--
info: 'Cslib.Logic.IntuitionisticHeytingAndKripke.lindenbaumIPC_eval_eq_mk' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lindenbaumIPC_eval_eq_mk

/--
info: 'Cslib.Logic.IntuitionisticHeytingAndKripke.lindenbaumIPC_mk_eq_top_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lindenbaumIPC_mk_eq_top_iff

/--
info: 'Cslib.Logic.IntuitionisticHeytingAndKripke.ipc_heyting_soundness' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms ipc_heyting_soundness

/--
info: 'Cslib.Logic.IntuitionisticHeytingAndKripke.ipc_heyting_completeness_iff' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ipc_heyting_completeness_iff

/--
info: 'Cslib.Logic.IntuitionisticHeytingAndKripke.godelGentzenTrans_dneg_stable' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms godelGentzenTrans_dneg_stable

/--
info: 'Cslib.Logic.IntuitionisticHeytingAndKripke.ipcKripkeForces_monotone' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms ipcKripkeForces_monotone

/--
info: 'Cslib.Logic.IntuitionisticHeytingAndKripke.s4_deduction_iff' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms s4_deduction_iff

end CslibFrontierTests.Foundations.Logic.IntuitionisticHeytingKripkeS4
