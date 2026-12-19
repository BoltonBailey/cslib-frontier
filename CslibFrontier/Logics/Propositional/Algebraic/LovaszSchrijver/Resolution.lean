/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Basic
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.Logics.Propositional.Algebraic.LovaszSchrijver.Internal
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Tactic.Ring

/-!
# Polynomial Simulation `Resolution ≤_p LS` and Refutation Completeness

Translates resolution proofs into Lovász–Schrijver (`LS` and `LS_+`) line derivations with
polynomial size overhead [GrigorievHirschPasechnik2002], yielding refutation completeness of `LS`
and `LS_+` for unsatisfiable CNF formulas.
-/

public section

open MvPolynomial Finset Cslib.Logic.PL.LS.Internal

namespace Cslib.Logic.PL.LS

section ResolutionSim

variable {V R : Type*} [DecidableEq V] [CommRing R] [LinearOrder R]

private noncomputable def litPoly {V R : Type*} [CommRing R] (l : Literal V) :
    MvPolynomial V R :=
  bif l.2 then X l.1 else 1 - X l.1

omit [DecidableEq V] [LinearOrder R] in
private theorem litPoly_totalDegree_le (l : Literal V) :
    (litPoly (R := R) l).totalDegree ≤ 1 := by
  rcases l with ⟨v, _ | _⟩ <;> simp only [litPoly, Bool.cond_false, Bool.cond_true] <;> total_degree

omit [DecidableEq V] in
private theorem derivableInSize_litPoly {k : Variant} {Γ : Set (MvPolynomial V R)}
    (l : Literal V) : DerivableInSize k Γ (litPoly l) 1 := by
  rcases l with ⟨u, _ | _⟩
  · exact derivableInSize_rule_nil (.leOne u)
  · exact derivableInSize_rule_nil (.nonneg u)

omit [LinearOrder R] in
private theorem clause_toPoly_erase_lit {c : Clause V} {l : Literal V} (hl : l ∈ c) :
    (c.toIneq.toPoly : MvPolynomial V R) =
      litPoly l + ∑ l' ∈ c.toFinset.erase l, litPoly l' - 1 := by
  rw [show (c.toIneq.toPoly : MvPolynomial V R) = ∑ l' ∈ c.toFinset, litPoly l' - 1 from
    Clause.toPoly_toIneq c, ← Finset.add_sum_erase _ _ (List.mem_toFinset.2 hl)]

omit [LinearOrder R] in
private theorem sum_resolvent_identity (A B : Finset (Literal V)) (v : V) :
    (1 - X v) * (X v + ∑ l ∈ A, litPoly l - 1) +
        X v * ((1 - X v) + ∑ l ∈ B, litPoly l - 1) +
        ∑ l ∈ A \ B, X v * litPoly l +
        ∑ l ∈ B \ A, (1 - X v) * litPoly l +
        C (2 : R) * (X v ^ 2 - X v) =
      ∑ l ∈ A ∪ B, litPoly (R := R) l - 1 := by
  have hA := (Finset.sum_inter_add_sum_sdiff A B (litPoly (R := R))).symm
  have hB : ∑ l ∈ B, litPoly (R := R) l = ∑ l ∈ A ∩ B, litPoly l + ∑ l ∈ B \ A, litPoly l := by
    rw [Finset.inter_comm A B]
    exact (Finset.sum_inter_add_sum_sdiff B A litPoly).symm
  have hU : ∑ l ∈ A ∪ B, litPoly (R := R) l = ∑ l ∈ A \ B, litPoly l + ∑ l ∈ B, litPoly l := by
    rw [← Finset.sdiff_union_self_eq_union, Finset.sum_union disjoint_sdiff_self_left]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hU, hA, hB, map_ofNat]
  ring

/-- **One resolution step in Lovász–Schrijver (`LS`, `LS_+`):** from the inequalities of
`c₁` and `c₂`, the inequality of `c₁.resolvent c₂ v` is derivable in at most
`3 * c₁.width + 3 * c₂.width + 8` lines. -/
theorem derivableInSize_toIneq_resolvent [IsOrderedRing R] {k : Variant}
    (hk : k.hasBool = true) {c₁ c₂ : Clause V} {v : V}
    (hv₁ : (v, true) ∈ c₁) (hv₂ : (v, false) ∈ c₂) :
    DerivableInSize (R := R) k {c₁.toIneq.toPoly, c₂.toIneq.toPoly}
      (c₁.resolvent c₂ v).toIneq.toPoly (3 * c₁.width + 3 * c₂.width + 8) := by
  let Γ : Set (MvPolynomial V R) := {c₁.toIneq.toPoly, c₂.toIneq.toPoly}
  let A := c₁.toFinset.erase (v, true)
  let B := c₂.toFinset.erase (v, false)
  have ht₁ : DerivableInSize k Γ ((1 - X v) * c₁.toIneq.toPoly) 2 :=
    derivableInSize_rule_unary (.mulOneSubX v (Ineq.totalDegree_toPoly_le _))
      (derivableInSize_hyp (Set.mem_insert _ _))
  have ht₂ : DerivableInSize k Γ (X v * c₂.toIneq.toPoly) 2 :=
    derivableInSize_rule_unary (.mulX v (Ineq.totalDegree_toPoly_le _))
      (derivableInSize_hyp (Set.mem_insert_of_mem _ rfl))
  have hs₁ : DerivableInSize k Γ (∑ l ∈ A \ B, X v * litPoly l) (3 * #(A \ B) + 1) :=
    derivableInSize_sum (A \ B) _ fun l _ =>
      derivableInSize_rule_unary (.mulX v (litPoly_totalDegree_le l)) (derivableInSize_litPoly l)
  have hs₂ : DerivableInSize k Γ (∑ l ∈ B \ A, (1 - X v) * litPoly l) (3 * #(B \ A) + 1) :=
    derivableInSize_sum (B \ A) _ fun l _ =>
      derivableInSize_rule_unary (.mulOneSubX v (litPoly_totalDegree_le l))
        (derivableInSize_litPoly l)
  have hb : DerivableInSize k Γ (C (2 : R) * (X v ^ 2 - X v)) 2 :=
    derivableInSize_rule_unary (.smul (by norm_num) _) (derivableInSize_rule_nil (.boolPos hk v))
  have hsum_eq :
      (1 - X v) * (c₁.toIneq.toPoly : MvPolynomial V R) + X v * c₂.toIneq.toPoly +
        ∑ l ∈ A \ B, X v * litPoly l + ∑ l ∈ B \ A, (1 - X v) * litPoly l +
        C (2 : R) * (X v ^ 2 - X v) = (c₁.resolvent c₂ v).toIneq.toPoly := by
    have hres : (c₁.resolvent c₂ v).toFinset = A ∪ B := by
      ext l
      simp only [A, B, List.mem_toFinset, Clause.mem_resolvent, mem_union, mem_erase]
      tauto
    rw [show ((c₁.resolvent c₂ v).toIneq.toPoly : MvPolynomial V R) =
      ∑ l ∈ (c₁.resolvent c₂ v).toFinset, litPoly l - 1 from Clause.toPoly_toIneq _, hres,
      clause_toPoly_erase_lit hv₁, clause_toPoly_erase_lit hv₂]
    simpa [litPoly] using sum_resolvent_identity (R := R) A B v
  have hmem₁ : (v, true) ∈ c₁.toFinset := List.mem_toFinset.2 hv₁
  have hmem₂ : (v, false) ∈ c₂.toFinset := List.mem_toFinset.2 hv₂
  refine hsum_eq ▸ derivableInSize_mono ?_
    (derivableInSize_add (derivableInSize_add (derivableInSize_add
      (derivableInSize_add ht₁ ht₂) hs₁) hs₂) hb)
  dsimp only [A, B]
  finset_card [Clause.width]

/-- **Lovász–Schrijver simulates resolution** (`Resolution ≤_p LS`, hence `≤_p LS_+`): every
`s`-line resolution proof of width at most `w` translates into an `LS` proof from `cnfIneqs φ` of
at most `(6 * w + 8) * s` lines containing the inequality of every clause of the resolution proof
[GrigorievHirschPasechnik2002]. -/
theorem _root_.Cslib.Logic.PL.CNF.IsProof.ls [IsOrderedRing R] {k : Variant}
    (hk : k.hasBool = true) {φ : CNF V} {ls : List (Clause V)} (h : φ.IsProof ls) {w : ℕ}
    (hw : ∀ c ∈ ls, c.width ≤ w) :
    ∃ ls', IsProof k (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial V R)) ls' ∧
      (∀ c ∈ ls, (c.toIneq.toPoly : MvPolynomial V R) ∈ ls') ∧
      ls'.length ≤ (6 * w + 8) * ls.length := by
  refine (CNF.isProof_iff_lineProof.1 h).simulate
    (fun c => (c.toIneq.toPoly : MvPolynomial V R)) (6 * w + 8)
    (fun c hc _ => ⟨[c.toIneq.toPoly], LineProof.nil.hyp (SOS.Psatz.toPoly_mem_cnfIneqs hc),
      List.mem_cons_self, by simp⟩)
    fun r hr _ hp => ?_
  obtain ⟨c₁, c₂, v, hv₁, hv₂, rfl⟩ := hr
  obtain ⟨m, hm, hR, hmlen⟩ := derivableInSize_toIneq_resolvent (R := R) hk hv₁ hv₂
  have hw₁ := hw c₁ (hp c₁ (by simp))
  have hw₂ := hw c₂ (hp c₂ (by simp))
  refine ⟨m, hm.mono_hyp fun I hI => Or.inr ?_, hR, by omega⟩
  rcases hI with rfl | rfl <;> simp

/-- **Lovász–Schrijver simulates resolution refutations in polynomial size**
[GrigorievHirschPasechnik2002]: an `s`-line resolution refutation of a CNF on `N` variables yields
an `LS` (and `LS_+`) refutation of size at most `(12 * N + 8) * s`. -/
theorem _root_.Cslib.Logic.PL.CNF.RefutableInSize.ls [IsOrderedRing R] {k : Variant}
    (hk : k.hasBool = true) {φ : CNF V} {s : ℕ} (h : φ.RefutableInSize s) :
    RefutableInSize k (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial V R))
      ((12 * #φ.vars.toFinset + 8) * s) := by
  obtain ⟨ls, hp, hnil, hlen⟩ := h
  obtain ⟨ls', h', hmem, hlen'⟩ := hp.ls (R := R) hk fun c hc => hp.width_le hc
  refine ⟨ls', h', by simpa using hmem _ hnil, hlen'.trans ?_⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_left _ hlen

/-- **Refutation completeness of `LS` and `LS_+` for CNFs**: over any strictly ordered commutative
ring, a CNF is refutable in `LS` (or `LS_+`) iff it is unsatisfiable. -/
theorem exists_refutableInSize_iff_not_satisfiable {k : Variant} (hk : k.hasBool = true)
    [IsStrictOrderedRing R] (φ : CNF V) :
    (∃ s, RefutableInSize k (SOS.Psatz.cnfIneqs φ : Set (MvPolynomial V R)) s) ↔
      ¬ φ.Satisfiable :=
  ⟨fun ⟨_, h⟩ => h.not_satisfiable, fun h =>
    let ⟨_, hs⟩ := CNF.exists_refutableInSize_iff_not_satisfiable.2 h
    ⟨_, hs.ls hk⟩⟩

end ResolutionSim

end Cslib.Logic.PL.LS
