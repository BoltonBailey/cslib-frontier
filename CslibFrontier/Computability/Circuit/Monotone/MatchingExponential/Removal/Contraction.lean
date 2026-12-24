/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.Removal.Joint
import CslibFrontier.Probability.Divergence.Finite
import CslibFrontier.Probability.PMF.ExpectCalculus
import CslibFrontier.Probability.Product.Reindex

/-!
# Channels that contract relative entropy

This is Lemma 3.2(b): if each of several channels shrinks relative entropy by the factor `η`, then
so do all of them together. We
allow an additive term `ζ`, and these terms add up. Shearer's lemma, part (a), is needed only for a
set that contains each
coordinate independently. That is the case of part (b) in which the channels erase their inputs
(`contracts_erase`).

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching.Removal

open Cslib.Probability InformationTheory

variable {X X' Z Z' : Type} {P : PMF X} {P' : PMF X'} {T : X → PMF Z} {T' : X' → PMF Z'}
  {η ζ ζ' : ℝ}

/-- The pair `(P, T)` has contraction coefficient at most `η`, up to the additive term `ζ`. The
types are finite, so that the divergences compared are finite. -/
-- Finite types make the real values `D[·, ·]` the divergences (see `KLAtMost`).
@[nolint unusedArguments]
def Contracts [Finite X] [Finite Z] (P : PMF X) (T : X → PMF Z) (η ζ : ℝ) : Prop :=
  ∀ Q : PMF X, Q.support ⊆ P.support → D[Q.bind T, P.bind T] ≤ η * D[Q, P] + ζ

/-- A determined input has nothing to contract. -/
theorem contracts_pure [Finite X] [Finite Z] (x : X) (T : X → PMF Z) (η : ℝ) :
    Contracts (.pure x) T η 0 := by
  intro Q hQ
  obtain rfl : Q = .pure x := by
    rw [← PMF.map_id Q, ← PMF.map_const Q x]
    exact PMF.map_congr_on_support Q _ _ fun a ha => by simpa using hQ ha
  simp [PMF.efDiv_self klFun_one]

/-- A channel that gives a constant with probability `1/2` has contraction coefficient at most
`1/2`, by convexity. -/
theorem contracts_erase [Finite X] [Finite Z] (P : PMF X) (f : X → Z) (z : Z) :
    Contracts P (fun x => (PMF.uniformOfFintype Bool).map fun keep => if keep then f x else z)
      (1 / 2) 0 := by
  have := Fintype.ofFinite X
  intro Q hQ
  have mixture (Q : PMF X) :
      (Q.bind fun x => (PMF.uniformOfFintype Bool).map fun keep => if keep then f x else z) =
        (PMF.uniformOfFintype Bool).bind fun keep => Q.map fun x => if keep then f x else z := by
    simp only [← PMF.bind_pure_comp, Function.comp_def]
    exact PMF.bind_comm _ _ _
  rw [mixture, mixture]
  have bound := (KLAtMost.refl (PMF.uniformOfFintype Bool)).bind
    (f := fun keep => Q.map fun x => if keep then f x else z)
    (g := fun keep => P.map fun x => if keep then f x else z)
    fun keep _ => ⟨support_map_mono hQ _, le_rfl⟩
  refine bound.2.trans ?_
  have erased (R : PMF X) : (R.map fun _ => z) = PMF.pure z := PMF.map_const R z
  simp only [zero_add, PMF.expect_uniformOfFintype_bool, Bool.false_eq_true, ite_false, ite_true,
    erased, PMF.efDiv_self klFun_one, ENNReal.toReal_zero]
  linarith [PMF.toReal_efDiv_klFun_map_le hQ f]

/-- The inputs can be renamed, and a function can be applied to the output. -/
theorem Contracts.map [Finite X] [Finite X'] [Finite Z] [Finite Z'] (h : Contracts P T η ζ)
    {e : X → X'}
    (he : e.Injective) (f : Z → Z') (hP : P' = P.map e) (hT : ∀ x, T' (e x) = (T x).map f) :
    Contracts P' T' η ζ := by
  subst hP
  intro Q' hQ'
  obtain ⟨x₀, -⟩ := P.support_nonempty
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨back, hback⟩ := he.hasLeftInverse
  have retract (R : PMF X) : (R.map e).map back = R := by
    rw [PMF.map_comp, show back ∘ e = id from funext hback, PMF.map_id]
  obtain ⟨Q, hQ, rfl⟩ : ∃ Q : PMF X, Q.support ⊆ P.support ∧ Q.map e = Q' := by
    refine ⟨Q'.map back, by simpa only [retract] using support_map_mono hQ' back, ?_⟩
    rw [PMF.map_comp]
    refine (PMF.map_congr_on_support Q' _ id fun x' hx' => ?_).trans (PMF.map_id Q')
    obtain ⟨x, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (hQ' hx')
    exact congrArg e (hback x)
  have output (Q : PMF X) : (Q.map e).bind T' = (Q.bind T).map f := by
    rw [PMF.bind_map, PMF.map_bind]
    exact congrArg Q.bind (funext hT)
  rw [output, output, PMF.efDiv_map_of_injective _ _ _ _ he]
  exact (PMF.toReal_efDiv_klFun_map_le (support_bind_mono hQ fun _ _ => subset_rfl) f).trans
    (h Q hQ)

/-- Tensorization for two channels. -/
private theorem Contracts.prod [Finite X] [Finite X'] [Finite Z] [Finite Z'] (h : Contracts P T η ζ)
    (h' : Contracts P' T' η ζ') :
    Contracts (joint P fun _ => P') (fun x => joint (T x.1) fun _ => T' x.2) η (ζ + ζ') := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite X'
  have := Fintype.ofFinite Z
  have := Fintype.ofFinite Z'
  intro Q₀ hQ₀
  obtain ⟨Q, Q', rfl⟩ : ∃ Q Q', Q₀ = joint Q Q' := ⟨_, _, (PMF.bind_conditionalSnd Q₀).symm⟩
  obtain ⟨hQ, hQ'⟩ := support_joint_subset (C := fun _ => P') hQ₀
  -- Given the first output `z`, the first input has the law `D z`, and the law of the second output
  -- is an average over it.
  obtain ⟨D, hD⟩ := exists_isReverse Q T
  have output : ((joint Q Q').bind fun x => joint (T x.1) fun _ => T' x.2) =
      joint (Q.bind T) fun z => (D z).bind fun x => (Q' x).bind T' := by
    have := hD.bind_eq fun x z => (Q' x).bind fun x' => (T' x').map (z, ·)
    simp only [joint, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.map_bind] at this ⊢
    rw [this]
    exact congrArg Q.bind (funext fun y => PMF.bind_comm _ _ _)
  have sub (z) (hz : z ∈ (Q.bind T).support) (x) (hx : x ∈ (D z).support) :
      ((Q' x).bind T').support ⊆ (P'.bind T').support :=
    support_bind_mono (hQ' x (hD.mem_support hz hx)) fun _ _ => subset_rfl
  -- So by convexity the second output contributes no more than it would if the first input were
  -- known.
  have second (z) (hz : z ∈ (Q.bind T).support) :
      KLAtMost ((D z).bind fun x => (Q' x).bind T') (P'.bind T')
        (PMF.expect (D z) fun x => η * D[Q' x, P'] + ζ') := by
    simpa only [PMF.bind_const, zero_add] using
      (KLAtMost.refl (D z)).bind fun x hx =>
        ⟨sub z hz x hx, h' _ (hQ' x (hD.mem_support hz hx))⟩
  have first : KLAtMost (Q.bind T) (P.bind T) (η * D[Q, P] + ζ) :=
    ⟨support_bind_mono hQ fun _ _ => subset_rfl, h Q hQ⟩
  have reference : ((joint P fun _ => P').bind fun x => joint (T x.1) fun _ => T' x.2) =
      joint (P.bind T) fun _ => P'.bind T' := by
    simp only [joint, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.map_bind]
    exact congrArg P.bind (funext fun x => PMF.bind_comm _ _ _)
  rw [output, reference, klDiv_joint hQ₀]
  refine (first.bind fun z hz => (second z hz).map fun z' => (z, z')).2.trans_eq ?_
  rw [hD.expect_eq fun x _ => η * D[Q' x, P'] + ζ']
  simp only [PMF.expect_const, PMF.expect_add, PMF.expect_const_mul]
  ring

/-- A product over `Fin (n + 1)` is a draw at `0` followed by a draw of the others. -/
private theorem pi_eq_map_consEquiv {n : ℕ} {X : Fin (n + 1) → Type} [∀ u, Finite (X u)]
    (P : ∀ u, PMF (X u)) :
    PMF.pi P = (joint (P 0) fun _ => PMF.pi fun u : Fin n => P u.succ).map (Fin.consEquiv X) := by
  rw [PMF.pi_fin_succ_dep, joint, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

private theorem Contracts.pi_fin {n : ℕ} {X Z : Fin n → Type} [∀ u, Finite (X u)]
    [∀ u, Finite (Z u)] {P : ∀ u, PMF (X u)} {T : ∀ u, X u → PMF (Z u)}
    (h : ∀ u, Contracts (P u) (T u) η ζ) :
    Contracts (PMF.pi P) (fun x => PMF.pi fun u => T u (x u)) η (n * ζ) := by
  induction n with
  | zero =>
    have empty : PMF.pi P = PMF.pure fun u => u.elim0 := PMF.ext fun x => by
      rw [show x = (fun u => u.elim0) from funext fun u => u.elim0]
      simp [PMF.pi_apply]
    rw [empty, Nat.cast_zero, zero_mul]
    exact contracts_pure _ _ _
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℝ) * ζ = ζ + n * ζ by push_cast; ring]
    exact ((h 0).prod (ih fun u => h u.succ)).map (Fin.consEquiv X).injective
      (Fin.consEquiv Z) (pi_eq_map_consEquiv P) fun x => pi_eq_map_consEquiv _

/-- **Lemma 3.2(b).** The contraction coefficient of a product is at most the largest one of the
factors. -/
theorem Contracts.pi {V : Type} [Fintype V] {X Z : V → Type} [∀ u, Finite (X u)]
    [∀ u, Finite (Z u)] {P : ∀ u, PMF (X u)} {T : ∀ u, X u → PMF (Z u)}
    (h : ∀ u, Contracts (P u) (T u) η ζ) :
    Contracts (PMF.pi P) (fun x => PMF.pi fun u => T u (x u)) η (Fintype.card V * ζ) := by
  let e := (Fintype.equivFin V).symm
  have renumber {A : V → Type} [∀ u, Finite (A u)] (μ : ∀ u, PMF (A u)) :
      PMF.pi μ = (PMF.pi fun i => μ (e i)).map (Equiv.piCongrLeft A e) := by
    rw [← PMF.pi_map_piCongrLeft_symm μ e, PMF.map_comp, Equiv.self_comp_symm, PMF.map_id]
  refine (Contracts.pi_fin fun i => h (e i)).map (Equiv.piCongrLeft X e).injective
    (Equiv.piCongrLeft Z e) (renumber P) fun x => ?_
  rw [renumber]
  simp only [Equiv.piCongrLeft_apply_apply]

end MonotoneMatching.Removal

end Cslib.CryptoNotes
