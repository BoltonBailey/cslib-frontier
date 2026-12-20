/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.FirstOrder.Trakhtenbrot.Binary
import CslibFrontier.Logics.FirstOrder.Trakhtenbrot.Sentence
import CslibFrontier.Logics.FirstOrder.Trakhtenbrot.Undecidability
import Mathlib.ModelTheory.Graph

/-! # Trakhtenbrot's theorem, fixed-vocabulary reductions, and monadic dichotomy: checked instances
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Trakhtenbrot

section RawAndBinary

open Cslib.Logic.FO Cslib.Logic.FO.RawFormula Cslib.Logic.FO.Trakhtenbrot
open Nat.Partrec (Code)

private theorem finSat_equal : FinSat (equal 0 0) :=
  ⟨Unit, inferInstance, inferInstance, fun _ _ => False, fun _ => (), rfl⟩

/-- "Relation `0` is a strict order without a maximal element": an axiom of infinity. -/
private def infAx : RawFormula :=
  conj (all 0 (neg (rel 0 [0, 0])))
    (conj (all 0 (all 1 (all 2 (imp (rel 0 [0, 1]) (imp (rel 0 [1, 2]) (rel 0 [0, 2]))))))
      (all 0 (ex 1 (rel 0 [0, 1]))))

private theorem realize_infAx {M : Type} {I : ℕ → List M → Prop} {v : ℕ → M} :
    infAx.Realize I v ↔ (∀ a, ¬I 0 [a, a]) ∧
      (∀ a b c, I 0 [a, b] → I 0 [b, c] → I 0 [a, c]) ∧ ∀ a, ∃ b, I 0 [a, b] := by
  simp [infAx]

private def ltInterp : ℕ → List ℕ → Prop
  | 0, [a, b] => a < b
  | _, _ => False

private theorem not_finSat_infAx : ¬FinSat infAx := by
  rintro ⟨M, _, ⟨m⟩, I, v, h⟩
  obtain ⟨hirr, htr, hser⟩ := realize_infAx.1 h
  let r : M → M → Prop := fun a b => I 0 [b, a]
  have : IsTrans M r := ⟨fun a b c hab hbc => htr c b a hbc hab⟩
  have : Std.Irrefl r := ⟨fun a => hirr a⟩
  obtain ⟨a, -, ha⟩ := (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ ⟨m, trivial⟩
  obtain ⟨b, hb⟩ := hser a
  exact ha b trivial hb

example : infAx.Realize ltInterp (fun _ => 0) ∧ FinValid (neg infAx) ∧
    FinSat (haltSentence Code.zero) ∧ ¬FinSat (haltSentence (Code.rfind' Code.succ)) := by
  refine ⟨realize_infAx.2 ⟨fun a => lt_irrefl a, fun _ _ _ => lt_trans,
      fun a => ⟨a + 1, a.lt_succ_self⟩⟩,
    (finValid_neg_iff _).2 not_finSat_infAx,
    (eval_dom_iff_finSat _).1 trivial, fun h => ?_⟩
  have : ¬(Nat.rfind fun _ => Part.some false).Dom := fun hr => by
    obtain ⟨n, hn, -⟩ := Nat.rfind_dom.1 hr
    simp at hn
  exact this (by simpa [Code.eval] using (eval_dom_iff_finSat _).2 h)

private def twoDistinct : RawFormula := ex 0 (ex 1 (neg (equal 0 1)))

example : quantifierDepth falsum = 0 ∧ quantifierDepth infAx = 3 ∧
    quantifierDepth twoDistinct = 2 ∧
    IsSentence (all 0 (rel 0 [0, 0])) ∧ ¬IsSentence (rel 0 [0, 1]) ∧
    ¬IsSentence (all 0 (rel 0 [0, 1])) ∧ IsSentence (exClosure (rel 0 [0, 1])) ∧
    IsSentence infAx := by decide

example : checkSatOnFin 0 falsum = false ∧ checkSatOnFin 0 (equal 0 0) = true ∧
    SatOnFin 0 (rel 0 []) ∧ SatOnFin 0 (neg (rel 0 [])) ∧
    ¬SatOnFin 0 twoDistinct ∧ SatOnFin 1 twoDistinct := by
  refine ⟨Bool.eq_false_iff.2 fun h => by
        obtain ⟨_, _, hf⟩ := checkSatOnFin_eq_true_iff.1 h
        exact hf,
    checkSatOnFin_eq_true_iff.2 ⟨fun _ _ => False, fun _ => 0, rfl⟩,
    ⟨fun _ _ => True, fun _ => 0, trivial⟩, ⟨fun _ _ => False, fun _ => 0, id⟩, ?_, ?_⟩
  · rintro ⟨I, v, h⟩
    simp only [twoDistinct, realize_ex, realize_neg, realize_equal, Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)] at h
    obtain ⟨a, b, hab⟩ := h
    exact hab (Fin.ext (by omega))
  · refine ⟨fun _ _ => False, fun _ => 0, ?_⟩
    simp only [twoDistinct, realize_ex, realize_neg, realize_equal, Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
    exact ⟨0, 1, by decide⟩

private def pairInterp : ℕ → List (Fin 2) → Prop := fun _ l => l = [0, 1]

example : IsTupleGadget (tupleGraph pairInterp 2) ([0, 1].map Sum.inl) ∧
    ¬IsTupleGadget (tupleGraph pairInterp 2) ([1, 0].map Sum.inl) ∧
    padArgs 2 (rel 5 [0, 1]) = rel 5 [0, 1] ∧
    padArgs 3 (rel 5 [0, 1]) = rel 5 [0, 1, 1] ∧
    padArgs 4 (all 0 (rel 5 [0, 0])) = all 0 (rel 5 [0, 0, 0, 0]) ∧
    padArgs 3 (rel 5 []) = rel 5 [] ∧
    ¬IsSentenceOver {(5, 1)} (padArgs 1 (all 0 (rel 5 [0, 0]))) ∧
    ¬FinSat (padArgs 3 infAx) ∧
    IsSentenceOver {(5, 3)} (neg (singleRel 5 3 infAx)) ∧
    FinValid (neg (singleRel 5 3 infAx)) ∧ FinSat (singleRel 0 4 (equal 0 0)) := by
  have hbin : ∀ a ∈ infAx.atoms, a.2 = 2 := by decide
  exact ⟨(isTupleGadget_tupleGraph_iff pairInterp 2 (by decide) (by decide)).2 rfl,
    fun h => absurd ((isTupleGadget_tupleGraph_iff pairInterp 2 (by decide) (by decide)).1 h)
      (by simp [pairInterp]),
    by simp, by simp, by simp, padArgs_rel_of_length_ne 3 5 (by decide),
    fun h => by
      have := h.2 (5, 2) (by simp [atoms])
      simp at this,
    fun h => not_finSat_infAx ((finSat_padArgs 3 hbin).1 h),
    isSentenceOver_neg.2 (isSentenceOver_singleRel (by decide) infAx),
    (finValid_neg_iff _).2 fun h => not_finSat_infAx ((finSat_singleRel 5 3 infAx).1 h),
    (finSat_singleRel 0 4 _).2 finSat_equal⟩

end RawAndBinary

section Sentence

open FirstOrder FirstOrder.Language FirstOrder.Language.BoundedFormula Cslib.Logic.FO
  Cslib.ForMathlib.FirstOrder.Language.BoundedFormula
open Cslib.ForMathlib.FirstOrder.Language.Sentence (FinSat FinValid finValid_iff_toRaw
  primrecPred_finSat_of_monadic exists_structure_fin_realize_iff_satOnFin)
open scoped Cslib.ForMathlib.FirstOrder.Language.BoundedFormula.RawCoding

private def graphSymbols : (Σ l, Language.graph.Relations l) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨2, .adj⟩
  left_inv := fun ⟨_, .adj⟩ => rfl
  right_inv := fun _ => rfl

private instance : Encodable (Σ l, Language.graph.Relations l) :=
  Encodable.ofEquiv Unit graphSymbols
private instance : Finite (Σ l, Language.graph.Relations l) :=
  .of_equiv Unit graphSymbols.symm

private def symm : Language.graph.Sentence :=
  ∀' ∀' (adj.boundedFormula₂ &0 &1 ⟹ adj.boundedFormula₂ &1 &0)

private def irrefl : Language.graph.Sentence := ∀' ∼(adj.boundedFormula₂ &0 &0)

example : Encodable.encode (⟨2, adj⟩ : Σ l, Language.graph.Relations l) = 0 ∧
    toRaw symm = .all 0 (.all 2 (.imp (.rel 0 [0, 2]) (.rel 0 [2, 0]))) := ⟨rfl, rfl⟩

example : quantifierRank symm = 2 ∧ quantifierRank irrefl = 1 ∧
    RawFormula.levels (.all 5 (.all 3 (.rel 0 [3, 5]))) = .all 0 (.all 2 (.rel 0 [2, 0])) := by
  rw [← quantifierDepth_toRaw, ← quantifierDepth_toRaw]
  decide

example : (fromRaw (L := Language.graph) (α := Empty) 0 (.all 0 (.rel 0 [0, 0]))).isSome ∧
    fromRaw (L := Language.graph) (α := Empty) 0 (.all 2 (.rel 0 [2, 2])) = none ∧
    fromRaw (L := Language.graph) (α := Empty) 0 (.all 0 (.rel 0 [0, 2])) = none ∧
    fromRaw (L := Language.graph) (α := Empty) 0 (.all 0 (.rel 0 [0, 1])) = none ∧
    (fromRaw (L := Language.graph) (α := ℕ) 0 (.all 0 (.rel 0 [0, 1]))).isSome ∧
    fromRaw (L := Language.graph) (α := Empty) 0 (.all 0 (.rel 1 [0, 0])) = none ∧
    fromRaw (L := Language.graph) (α := Empty) 0 (.all 0 (.rel 0 [0, 0, 0])) = none := by
  refine ⟨isSome_fromRaw.2 ⟨rfl, ⟨⟨2, adj⟩, rfl, rfl⟩, by simp [RawFormula.NameOk]⟩,
    by
      rw [← Option.not_isSome_iff_eq_none, isSome_fromRaw]
      simp [RawFormula.WellScoped],
    by
      rw [← Option.not_isSome_iff_eq_none, isSome_fromRaw]
      simp [RawFormula.WellScoped, RawFormula.NameOk],
    by
      rw [← Option.not_isSome_iff_eq_none, isSome_fromRaw]
      simp [RawFormula.WellScoped, RawFormula.NameOk],
    isSome_fromRaw.2 ⟨rfl, ⟨⟨2, adj⟩, rfl, rfl⟩, by
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨Or.inl ⟨rfl, by decide⟩, Or.inr ⟨rfl, 0, rfl⟩⟩⟩,
    by
      rw [← Option.not_isSome_iff_eq_none, isSome_fromRaw]
      rintro ⟨-, ⟨R, hR, -⟩, -⟩
      have : Encodable.encode R = 0 := rfl
      omega,
    by
      rw [← Option.not_isSome_iff_eq_none, isSome_fromRaw]
      rintro ⟨-, ⟨⟨_, R⟩, -, h⟩, -⟩
      cases R
      simp at h⟩

example : fromRaw 0 (RawFormula.levels (.all 5 (.all 3 (.rel 0 [3, 5])))) =
    some (∀' ∀' adj.boundedFormula₂ &1 &0 : Language.graph.Sentence) := by
  rw [show RawFormula.levels (.all 5 (.all 3 (.rel 0 [3, 5]))) =
      toRaw (∀' ∀' adj.boundedFormula₂ &1 &0 : Language.graph.Sentence) by decide, fromRaw_toRaw]

@[instance_reducible]
private def noLoop : Language.graph.Structure Unit := (⊥ : SimpleGraph Unit).structure

@[instance_reducible]
private def loop : Language.graph.Structure Unit where
  RelMap _ _ := True

example : FinSat irrefl ∧ ¬FinValid irrefl ∧
    FinValid (∀' (&0 =' &0) : Language.graph.Sentence) := by
  refine ⟨⟨Unit, noLoop, inferInstance, inferInstance, ?_⟩, fun h => ?_,
    (finValid_iff_toRaw _).2 fun M _ _ I ρ => by simp [Term.bdEqual]⟩
  · simp only [irrefl, Sentence.Realize, Formula.Realize, realize_all, realize_not, realize_rel₂]
    exact fun _ h => h
  · have := @h Unit loop _ _
    simp only [irrefl, Sentence.Realize, Formula.Realize, realize_all, realize_not,
      realize_rel₂] at this
    exact this () trivial

private inductive TernaryRel : ℕ → Type
  | rel3 : TernaryRel 3
  deriving DecidableEq

private def ternaryLang : Language := ⟨fun _ => Empty, TernaryRel⟩
  deriving Language.IsRelational

private def ternarySymbols : (Σ l, ternaryLang.Relations l) ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨3, .rel3⟩
  left_inv := fun ⟨_, .rel3⟩ => rfl
  right_inv := fun _ => rfl

private instance : Encodable (Σ l, ternaryLang.Relations l) :=
  Encodable.ofEquiv Unit ternarySymbols
private instance : Finite (Σ l, ternaryLang.Relations l) :=
  .of_equiv Unit ternarySymbols.symm

example : ¬ComputablePred (FinSat (L := ternaryLang)) ∧
    ¬REPred (FinValid (L := ternaryLang)) :=
  ⟨Sentence.not_computablePred_finSat (TernaryRel.rel3 : ternaryLang.Relations 3) (by decide),
    Sentence.not_rePred_finValid (TernaryRel.rel3 : ternaryLang.Relations 3) (by decide)⟩

private inductive MonadicRel : ℕ → Type
  | flag : MonadicRel 0
  | p0 : MonadicRel 1
  | p1 : MonadicRel 1
  deriving DecidableEq

private def monadicLang : Language := ⟨fun _ => Empty, MonadicRel⟩
  deriving Language.IsRelational

private def monadicSymbols : (Σ l, monadicLang.Relations l) ≃ Fin 3 where
  toFun | ⟨_, .flag⟩ => 0 | ⟨_, .p0⟩ => 1 | ⟨_, .p1⟩ => 2
  invFun | ⟨0, _⟩ => ⟨0, .flag⟩ | ⟨1, _⟩ => ⟨1, .p0⟩ | ⟨_ + 2, _⟩ => ⟨1, .p1⟩
  left_inv := fun ⟨_, r⟩ => by cases r <;> rfl
  right_inv := fun ⟨i, hi⟩ => by rcases i with _ | _ | _ | i <;> first | rfl | omega

private instance : Encodable (Σ l, monadicLang.Relations l) :=
  Encodable.ofEquiv (Fin 3) monadicSymbols
private instance : Finite (Σ l, monadicLang.Relations l) :=
  .of_equiv (Fin 3) monadicSymbols.symm

private def monadicUnary : monadicLang.Relations 1 ≃ Bool where
  toFun | .p0 => false | .p1 => true
  invFun | false => .p0 | true => .p1
  left_inv := fun r => by cases r <;> rfl
  right_inv := fun b => by cases b <;> rfl

private instance : Finite (monadicLang.Relations 1) := .of_equiv Bool monadicUnary.symm

private theorem monadicLang_monadic : ∀ l, 2 ≤ l → IsEmpty (monadicLang.Relations l) :=
  fun _ hl => ⟨fun r => by cases r <;> omega⟩

private def flagSentence : monadicLang.Sentence :=
  BoundedFormula.rel (MonadicRel.flag : monadicLang.Relations 0) ![]

private def allFourColors : monadicLang.Sentence :=
  let r0 : monadicLang.Relations 1 := .p0
  let r1 : monadicLang.Relations 1 := .p1
  ((∃' (r0.boundedFormula₁ &0 ⊓ r1.boundedFormula₁ &0)) ⊓
    (∃' (r0.boundedFormula₁ &0 ⊓ ∼(r1.boundedFormula₁ &0)))) ⊓
  ((∃' (∼(r0.boundedFormula₁ &0) ⊓ r1.boundedFormula₁ &0)) ⊓
    (∃' (∼(r0.boundedFormula₁ &0) ⊓ ∼(r1.boundedFormula₁ &0))))

@[instance_reducible]
private def fourColorStruct : monadicLang.Structure (Fin 4) where
  RelMap
    | .flag, _ => False
    | .p0, xs => (xs 0).val / 2 = 1
    | .p1, xs => (xs 0).val % 2 = 1

/-- Rank-0 boundary and tight `2 ^ 2 = 4` small-model threshold for `monadicLang`. -/
example : quantifierRank flagSentence = 0 ∧ quantifierRank allFourColors = 1 ∧
    ¬RawFormula.SatOnFin 2 (toRaw allFourColors) ∧ RawFormula.SatOnFin 3 (toRaw allFourColors) ∧
    PrimrecPred (FinSat (L := monadicLang)) := by
  refine ⟨by
      rw [← quantifierDepth_toRaw]
      decide,
    by
      rw [← quantifierDepth_toRaw]
      decide,
    ?_, ?_, primrecPred_finSat_of_monadic monadicLang_monadic⟩
  · intro h
    obtain ⟨S, hS⟩ := (exists_structure_fin_realize_iff_satOnFin 2 allFourColors).2 h
    simp only [allFourColors, Sentence.Realize, Formula.Realize, realize_inf, realize_ex,
      realize_not] at hS
    obtain ⟨⟨⟨a, ha0, ha1⟩, ⟨b, hb0, hb1⟩⟩, ⟨⟨c, hc0, hc1⟩, ⟨d, hd0, hd1⟩⟩⟩ := hS
    have hab : a.val ≠ b.val := fun heq => hb1 (Fin.ext heq ▸ ha1)
    have hac : a.val ≠ c.val := fun heq => hc0 (Fin.ext heq ▸ ha0)
    have had : a.val ≠ d.val := fun heq => hd0 (Fin.ext heq ▸ ha0)
    have hbc : b.val ≠ c.val := fun heq => hc0 (Fin.ext heq ▸ hb0)
    have hbd : b.val ≠ d.val := fun heq => hd0 (Fin.ext heq ▸ hb0)
    have hcd : c.val ≠ d.val := fun heq => hd1 (Fin.ext heq ▸ hc1)
    omega
  · refine (exists_structure_fin_realize_iff_satOnFin 3 allFourColors).1
      ⟨fourColorStruct, ?_⟩
    simp only [allFourColors, Sentence.Realize, Formula.Realize, realize_inf, realize_ex,
      realize_not]
    exact ⟨⟨⟨3, rfl, rfl⟩, ⟨2, rfl, fun (h : (2 : Fin 4).val % 2 = 1) => by omega⟩⟩,
      ⟨⟨1, fun (h : (1 : Fin 4).val / 2 = 1) => by omega, rfl⟩,
       ⟨0, fun (h : (0 : Fin 4).val / 2 = 1) => by omega,
           fun (h : (0 : Fin 4).val % 2 = 1) => by omega⟩⟩⟩

end Sentence

end CslibFrontierTests.Trakhtenbrot
