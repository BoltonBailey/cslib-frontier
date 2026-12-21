/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

import CslibFrontier.Computability.Communication.AlgebraicQuery
import CslibFrontier.Computability.Complexity.Classes.Oracle.Algebrization
import CslibFrontier.Computability.Complexity.Classes.Oracle.AlgebrizationBPP
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.QueryComplexity.AlgebraicOr
import CslibFrontier.Foundations.BooleanAnalysis.BooleanQuotient
import CslibFrontier.Foundations.Data.MvPolynomial.DisjointVars
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree

/-! Two moduli for the field of order eight, a degree-one extension of a nonempty oracle read under
either of them and under every naming, a whole value read at a root, the independence of the naming
of the language of the multilinear extension, words that code no query, and the reason why the
extensions in Aaronson and Wigderson's Lemma 4.3 cannot be multilinear. On one variable over
`ZMod 3`, `OR` needs fewer queries with multilinear extensions than with those of degree two (their
Theorem 4.4). The protocol that Theorem 4.11 makes of the one query, Theorem 5.3 recovered from the
separation of `RP`, the language that separates `NP` from `BPP`, and the consequences of that
separation for `P` and for whole values. -/

namespace CslibFrontierTests.Algebrization

open Cslib Cslib.Complexity Cslib.BitString Polynomial Turing.MultiTapeTM

open MvPolynomial (eval)

/-! ### Two moduli for the field of order eight -/

theorem natDegree_cubic : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by
  compute_degree!

theorem natDegree_cubic' : (X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X]).natDegree = 3 := by
  compute_degree!

/-- The field of order eight, named by `X ^ 3 + X + 1`. -/
noncomputable def cubic : FiniteFieldCode where
  p := 2
  prime := inferInstance
  f := X ^ 3 + X + 1
  monic := by monicity!
  irreducible := irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_cubic]; decide)
    fun x => by
      rw [IsRoot, eval_add, eval_add, eval_pow, eval_X, eval_one]
      revert x
      decide

/-- The field of order eight, named by `X ^ 3 + X ^ 2 + 1`. -/
noncomputable def cubic' : FiniteFieldCode where
  p := 2
  prime := inferInstance
  f := X ^ 3 + X ^ 2 + 1
  monic := by monicity!
  irreducible := irreducible_of_degree_le_three_of_not_isRoot (by rw [natDegree_cubic']; decide)
    fun x => by
      rw [IsRoot, eval_add, eval_add, eval_pow, eval_pow, eval_X, eval_one]
      revert x
      decide

/-- There is a naming, and the two codes are different names. -/
example : Nonempty FieldNaming ∧ cubic.f ≠ cubic'.f := by
  refine ⟨inferInstance, fun h => ?_⟩
  have := congrArg (fun g : (ZMod 2)[X] => g.coeff 1) h
  simp [cubic, cubic', coeff_one, coeff_X] at this

/-- Under every naming the two codes name one field and one polynomial: some isomorphism of the
named fields carries the values of an extension oracle at points with one coordinate to its values
at the carried points. -/
example {A : Set (List Bool)} {d : ℕ} (E : ExtensionOracle A d) (ν : FieldNaming) :
    ∃ e : AdjoinRoot cubic.f ≃+* AdjoinRoot cubic'.f,
      ∀ r, E.value ν cubic' [e r] = e (E.value ν cubic [r]) := by
  have hvalue (c : FiniteFieldCode) (r : AdjoinRoot c.f) :
      E.value ν c [r] =
        (ν c).symm (eval (fun _ : Fin 1 => ν c r) (E.poly c.p c.f.natDegree 1)) := by
    change (ν c).symm (eval (fun i : Fin 1 => ν c ([r].get i)) (E.poly c.p c.f.natDegree 1)) = _
    simp
  -- over arbitrary rings, so that nothing unfolds the construction of `GaloisField`
  have key (R S : Type) [CommRing R] [CommRing S] (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
      (n m : ℕ) [NeZero n] [NeZero m] (hp : p = q) (hnm : n = m) (φ : R ≃+* GaloisField p n)
      (ψ : S ≃+* GaloisField q m) : ∃ e : R ≃+* S, ∀ r,
        ψ.symm (eval (fun _ : Fin 1 => ψ (e r)) (E.poly q m 1)) =
          e (φ.symm (eval (fun _ => φ r) (E.poly p n 1))) := by
    subst hp hnm
    exact ⟨φ.trans ψ.symm, fun r => by simp⟩
  simp only [hvalue]
  exact key (AdjoinRoot cubic.f) (AdjoinRoot cubic'.f) cubic.p cubic'.p cubic.f.natDegree
    cubic'.f.natDegree rfl (natDegree_cubic.trans natDegree_cubic'.symm) (ν cubic) (ν cubic')

/-! ### A degree-one extension of a nonempty oracle -/

/-- A degree-one extension of the oracle containing exactly the word `1` is the variable at one
variable, so under every naming its value takes a point of a named field to itself. -/
theorem value_singleton (E : ExtensionOracle {[true]} 1) (ν : FieldNaming) (c : FiniteFieldCode)
    (r : AdjoinRoot c.f) : E.value ν c [r] = r := by
  have hpoly : E.poly c.p c.f.natDegree 1 = MvPolynomial.X 0 :=
    eq_of_mem_restrictDegree_of_forall_eval_bitPoint (E.poly_mem_restrictDegree ..)
      (Cslib.ForMathlib.MvPolynomial.X_mem_restrictDegree le_rfl 0) fun x => by
        rw [E.eval_poly, MvPolynomial.eval_X]
        simp [bitVal, List.ofFn_succ]
  change (ν c).symm (eval (fun i : Fin 1 => ν c ([r].get i)) (E.poly c.p c.f.natDegree 1)) = r
  rw [hpoly, MvPolynomial.eval_X]
  exact (ν c).symm_apply_apply r

/-- In the power basis the root of a modulus of degree at least two is `X`. -/
theorem modByMonicHom_root (c : FiniteFieldCode) (hc : 1 < c.f.natDegree) :
    AdjoinRoot.modByMonicHom c.monic (AdjoinRoot.root c.f) = X := by
  have : Fact (1 < c.p) := ⟨c.prime.out.one_lt⟩
  rw [← AdjoinRoot.mk_X, AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff c.monic,
    degree_X, degree_eq_natDegree c.monic.ne_zero]
  exact_mod_cast hc

/-- The query for bit `0` of coefficient `i` of the value at the root of the modulus is answered
positively exactly for `i = 1`. -/
theorem mem_language_root (E : ExtensionOracle {[true]} 1) (ν : FieldNaming)
    (c : FiniteFieldCode) (hc : 1 < c.f.natDegree) (i : ℕ) :
    encExtensionQuery ⟨c, [AdjoinRoot.root c.f], i, 0⟩ ∈ E.language ν ↔ i = 1 := by
  have : Fact (1 < c.p) := ⟨c.prime.out.one_lt⟩
  refine (encExtensionQuery.injective.mem_set_image).trans ?_
  change ((AdjoinRoot.modByMonicHom c.monic (E.value ν c [_])).coeff i).val.testBit 0 = true ↔ _
  rw [value_singleton, modByMonicHom_root c hc, coeff_X]
  split_ifs with h <;> simp [h, ZMod.val_one]

/-- Under either modulus, and every naming, the multilinear extension of the oracle containing the
word `1` answers the query for coefficient `1` of the value at the root positively, and the one for
coefficient `0` negatively. -/
example (ν : FieldNaming) (c : FiniteFieldCode) (hc : c = cubic ∨ c = cubic') :
    encExtensionQuery ⟨c, [AdjoinRoot.root c.f], 1, 0⟩ ∈
        (ExtensionOracle.multilinear {[true]}).language ν ∧
      encExtensionQuery ⟨c, [AdjoinRoot.root c.f], 0, 0⟩ ∉
        (ExtensionOracle.multilinear {[true]}).language ν := by
  have hdeg : 1 < c.f.natDegree := by
    rcases hc with rfl | rfl
    exacts [natDegree_cubic ▸ by decide, natDegree_cubic' ▸ by decide]
  exact ⟨(mem_language_root _ ν c hdeg 1).mpr rfl,
    fun h => zero_ne_one ((mem_language_root _ ν c hdeg 0).mp h)⟩

/-! ### Whole values -/

/-- Asked for the value at the root of `X ^ 3 + X + 1`, the value oracle of a degree-one extension
of the oracle containing the word `1` replies with the coefficients `0`, `1`, `0`, under every
naming. -/
example (E : ExtensionOracle {[true]} 1) (ν : FieldNaming) :
    E.valueOracle ν (encExtensionQuery ⟨cubic, [AdjoinRoot.root cubic.f], 0, 0⟩) =
      encList encNat [0, 1, 0] := by
  have : Fact (1 < cubic.p) := ⟨cubic.prime.out.one_lt⟩
  have hdeg : cubic.f.natDegree = 3 := natDegree_cubic
  rw [E.valueOracle_encExtensionQuery]
  refine congrArg (encList encNat ·) (List.ext_getElem (by simp [hdeg]) fun i _ hi => ?_)
  rw [List.getElem_ofFn]
  change ((AdjoinRoot.modByMonicHom cubic.monic
    (E.value ν cubic [AdjoinRoot.root cubic.f])).coeff i).val = _
  rw [value_singleton, modByMonicHom_root cubic (by omega), coeff_X]
  have : i < 3 := by simpa using hi
  interval_cases i <;> simp [ZMod.val_one]

/-- When the word function answers one bit of an oracle language, polynomial time with that function
oracle is polynomial time relative to the language. -/
example (A : Set (List Bool)) :
    PWithFunctionOracle (fun w => languageOracle (Operation := Unit) A ((), w)) encBits =
      PWithOracle A encBits := by
  ext L
  constructor
  · rintro ⟨program, h, hL⟩
    exact ⟨_, ⟨program, h.isOraclePolyTimeOn, fun _ => rfl⟩, hL⟩
  · rintro ⟨f, ⟨program, h, hf⟩, hL⟩
    exact ⟨program, h.isOraclePPTOn, fun a => (hL a).trans (by rw [← hf a])⟩

/-- The same for nondeterministic polynomial time. -/
example (A : Set (List Bool)) :
    NPWithFunctionOracle (fun w => languageOracle (Operation := Unit) A ((), w)) encBits =
      NPWithOracle A encBits := by
  ext L
  constructor
  · rintro ⟨W, hW, ⟨program, h, hWP⟩, hL⟩
    exact ⟨W, hW, ⟨_, ⟨program, h.isOraclePolyTimeOn, fun _ => rfl⟩, hWP⟩, hL⟩
  · rintro ⟨W, hW, ⟨f, ⟨program, h, hf⟩, hWP⟩, hL⟩
    exact ⟨W, hW, ⟨program, h.isOraclePPTOn, fun a => (hWP a).trans (by rw [← hf a])⟩, hL⟩

/-! ### Words that code no query -/

/-- The empty word codes no query: the field of a query has positive degree, which is at most the
length of its word. -/
example {A : Set (List Bool)} {d : ℕ} (E : ExtensionOracle A d) (ν : FieldNaming) :
    [] ∉ E.language ν := by
  rintro ⟨q, -, h⟩
  have := q.natDegree_le_length
  rw [h, List.length_nil] at this
  exact q.code.irreducible.natDegree_pos.ne' (Nat.le_zero.mp this)

/-- A word with the reducible modulus `X ^ 2` over `ZMod 2` is not in the language of any
extension. -/
example {A : Set (List Bool)} {d : ℕ} (E : ExtensionOracle A d) (ν : FieldNaming) :
    encExtensionQueryData ⟨2, [0, 0], [], 0, 0⟩ ∉ E.language ν := by
  rintro ⟨⟨⟨p, hp, f, hf, hirr⟩, y, i, j⟩, -, h⟩
  have h := encExtensionQueryData.injective h
  simp only [ExtensionQuery.data, ExtensionQueryData.mk.injEq] at h
  obtain ⟨rfl, hmod, -⟩ := h
  have hdeg : f.natDegree = 2 := by simpa using congrArg List.length hmod
  have h0 : f.coeff 0 = 0 := by
    have := congrArg (fun l : List ℕ => l[0]?) hmod
    simpa [hdeg, ZMod.val_eq_zero] using this
  obtain ⟨g, rfl⟩ := X_dvd_iff.mpr h0
  rcases hirr.isUnit_or_isUnit rfl with hX | hg
  · exact not_isUnit_X hX
  · rw [natDegree_mul X_ne_zero hg.ne_zero, natDegree_X, natDegree_eq_zero_of_isUnit hg] at hdeg
    omega

/-! ### Multilinear polynomials cannot hide a point -/

/-- Over `ZMod 3`, the value of a multilinear extension at `(1 / 2, ..., 1 / 2)` determines the sum
of the function over the cube. So one query reveals it, and Lemma 4.3 needs degree two. -/
theorem two_pow_mul_eval_half (n : ℕ) (g : (Fin n → Bool) → ZMod 3) :
    2 ^ n * eval (fun _ => (1 / 2 : ZMod 3)) (multilinearExtension g) = ∑ x, g x := by
  have hhalf : (1 / 2 : ZMod 3) = 2 := by
    rw [div_eq_iff (by decide : (2 : ZMod 3) ≠ 0)]
    decide
  have hcompl : (1 : ZMod 3) - 2 = 2 := by decide
  have htwo : (2 : ZMod 3) * 2 = 1 := by decide
  simp only [eval_multilinearExtension_eq_sum, eval_indicatorPoly_apply, hhalf, hcompl, ite_self,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [mul_left_comm, ← mul_pow, htwo, one_pow, mul_one]

/-! ### The algebraic query complexity of `OR` -/

/-- Ask for the value at `1 / 2` and answer whether it is nonzero. -/
def halfQuery : OracleComp (fun _ : Fin 1 → ZMod 3 => ZMod 3) Bool :=
  OracleComp.query (spec := fun _ : Fin 1 → ZMod 3 => ZMod 3) (fun _ => 1 / 2) >>= fun a : ZMod 3 =>
    pure (decide (a ≠ 0))

/-- With multilinear extensions over `ZMod 3`, one query decides `OR` of one variable, whose value
at `1 / 2` is half the number of points where the function is `true`. -/
theorem computesFromExtensions_halfQuery :
    ComputesFromExtensions 1 (fun f => decide (∃ x, f x = true)) halfQuery 1 := by
  intro f p hp hf
  refine ⟨?_, le_rfl⟩
  have hp' : p = multilinearExtension fun x => bitVal (ZMod 3) (f x) :=
    (eq_multilinearExtension_of_mem_restrictDegree hp).trans (congrArg _ (funext hf))
  have hhalf := two_pow_mul_eval_half 1 fun x => bitVal (ZMod 3) (f x)
  rw [← hp', pow_one] at hhalf
  have hne : eval (fun _ => (1 / 2 : ZMod 3)) p ≠ 0 ↔ (∑ x, bitVal (ZMod 3) (f x)) ≠ 0 := by
    rw [← hhalf, mul_ne_zero_iff, and_iff_right (by decide : (2 : ZMod 3) ≠ 0)]
  change decide (eval (fun _ => (1 / 2 : ZMod 3)) p ≠ 0) = decide (∃ x, f x = true)
  rw [decide_eq_decide, hne]
  clear hf hne hhalf hp' hp
  revert f
  decide

/-- The degree bound matters: on one variable over `ZMod 3`, one query decides `OR` from
multilinear extensions, while extensions of degree two need two (Theorem 4.4). -/
example : algebraicQueryComplexity (Fin 1) (ZMod 3) 1 (fun f => decide (∃ x, f x = true)) <
    algebraicQueryComplexity (Fin 1) (ZMod 3) 2 (fun f => decide (∃ x, f x = true)) := by
  rw [algebraicQueryComplexity_two_or, Fintype.card_fin, pow_one]
  exact Nat.lt_succ_of_le (Nat.sInf_le ⟨halfQuery, computesFromExtensions_halfQuery⟩)

/-! ### The protocol of a query algorithm -/

/-- Theorem 4.11 turns that query into a protocol of four bits for the `OR` of Alice's bit and Bob's
bit. -/
example : ∃ P : Communication.Protocol ((Fin 0 → Bool) → Bool) ((Fin 0 → Bool) → Bool) Bool,
    P.depth ≤ 4 ∧ ∀ x w, P.run x w =
      decide (∃ z : Fin 1 → Bool, (bif z 0 then w (Fin.tail z) else x (Fin.tail z)) = true) :=
  Communication.exists_protocol_of_computesFromExtensions_one computesFromExtensions_halfQuery

/-- The randomized form gives the same distribution of outputs: here the one program, with
certainty. -/
example : ∃ ν : Communication.PublicCoin ((Fin 0 → Bool) → Bool) ((Fin 0 → Bool) → Bool) Bool,
    ν.depth ≤ 4 ∧ ∀ x w, ν.map (fun P => P.run x w) = PMF.pure (OracleComp.interpret (m := Id)
      ((fun y => eval y (multilinearExtension fun z =>
        bitVal (ZMod 3) (bif z 0 then w (Fin.tail z) else x (Fin.tail z)))) :
          (Fin 1 → ZMod 3) → ZMod 3) halfQuery) := by
  obtain ⟨ν, hdepth, hrun⟩ :=
    Communication.exists_publicCoin_map_run_eq_interpret_multilinearExtension
      (n := 0) (PMF.pure halfQuery) 1 fun program hp f => by
      rw [PMF.mem_support_pure_iff] at hp
      subst hp
      exact le_rfl
  exact ⟨ν, hdepth, fun x w => (hrun x w).trans (PMF.pure_map _ _)⟩

/-! ### `RP` and `NP` -/

/-- The separation of `RP` gives Theorem 5.3 again, since `RP` relative to `A` is in `NP` relative
to `A`. -/
example : ∃ (A : Set (List Bool)) (E : ExtensionOracle A 2),
    ∀ ν : FieldNaming, ¬NPWithOracle A encBits ⊆ PWithOracle (E.language ν) encBits := by
  obtain ⟨A, E, h⟩ := exists_not_RPWithOracle_subset_PWithOracle_extension
  exact ⟨A, E, fun ν hsub => h ν ((RPWithOracle_subset_NPWithOracle A encBits).trans hsub)⟩

/-! ### `NP` and `BPP` -/

/-- With both one-letter words in the oracle, the empty word is in the separating language. -/
example : [] ∈ unaryIntersectionLanguage {[false], [true]} :=
  ⟨by simp, [], rfl, by simp, by simp⟩

/-- With only one of them it is not. -/
example : [] ∉ unaryIntersectionLanguage {[false]} := by
  rintro ⟨-, u, hu, -, h⟩
  simp at h

/-- The separation gives `NP` outside `P` with a multilinear extension. -/
example : ∃ A : Set (List Bool), ∀ ν : FieldNaming, ¬NPWithOracle A encBits ⊆
    PWithOracle ((ExtensionOracle.multilinear A).language ν) encBits := by
  obtain ⟨A, h⟩ := exists_not_NPWithOracle_subset_BPPWithOracle_multilinear
  exact ⟨A, fun ν hsub => h ν (hsub.trans (PWithOracle_subset_BPPWithOracle _ _))⟩

/-- It also holds when a request receives the whole value of the extension: a bounded-error verifier
with whole values is a verifier relative to the language of the extension. -/
example : ∃ A : Set (List Bool), ∀ ν : FieldNaming, ¬NPWithOracle A encBits ⊆
    {L | ∃ (p : Polynomial ℕ) (v : List Bool × List Bool → Bool),
      {x | v x = true} ∈ PWithFunctionOracle ((ExtensionOracle.multilinear A).valueOracle ν)
        (encProd encBits encBits) ∧ DecidesWithBoundedError encBits p v L} := by
  obtain ⟨A, h⟩ := exists_not_NPWithOracle_subset_BPPWithOracle_multilinear
  refine ⟨A, fun ν hsub => h ν (hsub.trans ?_)⟩
  rintro L ⟨p, v, hv, hL⟩
  obtain ⟨f, hf, hfv⟩ := (ExtensionOracle.multilinear A).PWithFunctionOracle_valueOracle_subset ν
    (encProd encBits encBits) hv
  have e : f = v := funext fun x => Bool.eq_iff_iff.mpr (hfv x).symm
  exact ⟨p, v, e ▸ hf, hL⟩

end CslibFrontierTests.Algebrization
