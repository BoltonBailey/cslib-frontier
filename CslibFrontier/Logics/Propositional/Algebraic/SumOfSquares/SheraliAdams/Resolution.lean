/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.CNF
public import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Basic
public import CslibFrontier.Logics.Propositional.Resolution.SizeWidth
import CslibFrontier.Logics.Propositional.Algebraic.SumOfSquares.SheraliAdams.Decomp
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.TotalDegree

/-!
# Resolution width simulation in static Sherali–Adams

Constructively converts any Resolution refutation of width `w` into a static Sherali–Adams
refutation of degree at most `w + 1` (`CNF.RefutableInWidth.sheraliAdams`) over every strictly
ordered commutative ring.

## Main results

* `Cslib.Logic.PL.CNF.RefutableInWidth.sheraliAdams`: width-`w` resolution simulates in
  Sherali–Adams degree `w + 1`.

## References

* [S. Dantchev, B. Martin, M. Rhodes, *Tight rank lower bounds for the Sherali–Adams proof
  system*][DantchevMartinRhodes2009]
* [N. Fleming, P. K. Kothari, T. Pitassi, *Semialgebraic Proofs and Efficient Algorithm
  Design*][FlemingKothariPitassi2019]
-/

public section

namespace Cslib.Logic.PL.CNF

open MvPolynomial Finset SheraliAdams SOS.Psatz

section ResolutionHelpers

variable {σ R : Type*} [CommRing R]

/-- The linear polynomial falsified by a literal: `1 - X v` for `(v, true)` and `X v` for
`(v, false)`. -/
private noncomputable def litNegPoly (l : Literal σ) : MvPolynomial σ R :=
  if l.2 then 1 - X l.1 else X l.1

/-- The product of `litNegPoly` over a finite set of literals. -/
private noncomputable abbrev prodLit (S : Finset (Literal σ)) : MvPolynomial σ R :=
  ∏ l ∈ S, litNegPoly l

/-- The polynomial of a negated clause: `∏ l ∈ c.toFinset, litNegPoly l`. -/
private noncomputable abbrev negJuntaPoly [DecidableEq σ] (c : Clause σ) : MvPolynomial σ R :=
  prodLit c.toFinset

private theorem exists_junta_of_nonTaut (S : Finset (Literal σ))
    (htaut : ¬ ∃ v : σ, (v, true) ∈ S ∧ (v, false) ∈ S) :
    ∃ (pos neg : Finset σ), Disjoint pos neg ∧ #pos + #neg = #S ∧
      juntaPoly (R := R) pos neg = prodLit S := by
  classical
  have hpi : Set.InjOn Prod.fst (S.filter (¬ ·.2 = true) : Set (Literal σ)) :=
    fun _ h₁ _ h₂ h => Prod.ext h (by simp_all)
  have hni : Set.InjOn Prod.fst (S.filter (·.2 = true) : Set (Literal σ)) :=
    fun _ h₁ _ h₂ h => Prod.ext h (by simp_all)
  refine ⟨(S.filter (¬ ·.2 = true)).image Prod.fst, (S.filter (·.2 = true)).image Prod.fst,
    disjoint_left.2 fun _ h1 h2 => ?_,
    by rw [card_image_of_injOn hpi, card_image_of_injOn hni, add_comm,
      card_filter_add_card_filter_not], ?_⟩
  · obtain ⟨⟨v₁, _⟩, h1', rfl⟩ := mem_image.1 h1
    obtain ⟨⟨_, _⟩, h2', h⟩ := mem_image.1 h2
    exact htaut ⟨v₁, by simp_all⟩
  · rw [juntaPoly_def, prod_image hpi, prod_image hni, mul_comm, prodLit,
      ← prod_filter_mul_prod_filter_not S (·.2 = true) (litNegPoly (R := R))]
    refine congrArg₂ (· * ·) ?_ ?_ <;>
      exact prod_congr rfl fun _ hl => by simp [litNegPoly, (mem_filter.1 hl).2]

end ResolutionHelpers

variable {σ R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [DecidableEq σ]

private theorem decomp_prod_litNegPoly_factor {φ : CNF σ} {d : ℕ} (S : Finset (Literal σ))
    (factor : Option (MvPolynomial σ R)) (hf : ∀ f ∈ factor, f ∈ cnfIneqs φ)
    (hdeg : #S + factor.elim 0 MvPolynomial.totalDegree ≤ d) :
    SheraliAdams.Decomp (R := R) φ d (prodLit S * factor.elim 1 id) := by
  classical
  by_cases htaut : ∃ v : σ, (v, true) ∈ S ∧ (v, false) ∈ S
  · obtain ⟨v, hv1, hv2⟩ := htaut
    have hne : ((v, true) : Literal σ) ≠ (v, false) := by simp
    have hcard : #((S.erase (v, true)).erase (v, false)) + 2 = #S := by finset_card
    rw [show prodLit (R := R) S * factor.elim 1 id =
        (-prodLit ((S.erase (v, true)).erase (v, false)) * factor.elim 1 id) * (X v ^ 2 - X v) by
      rw [prodLit, prodLit, ← prod_erase_mul S _ hv1,
        ← prod_erase_mul _ _ (mem_erase.2 ⟨hne.symm, hv2⟩)]
      simp only [litNegPoly, ↓reduceIte, Bool.false_eq_true]
      ring]
    refine SheraliAdams.decomp_eqTerm _ v ?_
    cases factor <;> simp only [Option.elim_none, Option.elim_some, id_eq] at hdeg ⊢ <;>
      total_degree [prodLit, litNegPoly]
  · obtain ⟨pos, neg, hdisj, hcard, hprod⟩ := exists_junta_of_nonTaut (R := R) S htaut
    exact hprod ▸ SheraliAdams.decomp_juntaPoly_factor hdisj factor hf (hcard.symm ▸ hdeg)

omit [IsStrictOrderedRing R] in
private theorem decomp_prod_mul_lit_diff {φ : CNF σ} {d : ℕ} (S : Finset (Literal σ))
    (a : Literal σ) (hd : #S + 1 ≤ d) (sign : Bool) :
    SheraliAdams.Decomp (R := R) φ d
      (if sign then prodLit S * litNegPoly a - prodLit (insert a S)
       else prodLit (insert a S) - litNegPoly a * prodLit S) := by
  by_cases ha : a ∈ S
  · rw [show (if sign then prodLit (R := R) S * litNegPoly a - prodLit (insert a S)
        else prodLit (insert a S) - litNegPoly a * prodLit S) =
        ((if sign then 1 else -1) * prodLit (S.erase a)) * (X a.1 ^ 2 - X a.1) by
      rw [insert_eq_of_mem ha, prodLit, prodLit, ← prod_erase_mul _ _ ha]
      rcases a with ⟨v, _ | _⟩ <;> cases sign <;>
        simp only [litNegPoly, Bool.false_eq_true, ↓reduceIte] <;> ring]
    exact SheraliAdams.decomp_eqTerm _ a.1
      (by total_degree [prodLit, litNegPoly, card_erase_of_mem ha, card_pos.2 ⟨a, ha⟩])
  · simp only [prodLit, prod_insert ha]
    cases sign <;> simpa [mul_comm] using SheraliAdams.decomp_zero (R := R) φ d

private theorem decomp_one_sub_negJunta_prod {φ : CNF σ} {w : ℕ}
    (S₁ S₂ : Finset (Literal σ)) (hdisj : Disjoint S₁ S₂) (hcard : #(S₁ ∪ S₂) ≤ w) :
    SheraliAdams.Decomp (R := R) φ w (prodLit S₁ * (1 - prodLit S₂)) := by
  classical
  induction S₂ using Finset.induction_on generalizing S₁ with
  | empty => simpa using SheraliAdams.decomp_zero φ w
  | @insert a S₂ ha ih =>
    have haS₁ : a ∉ S₁ := disjoint_right.1 hdisj (mem_insert_self a S₂)
    have hS₁ : #S₁ + 1 ≤ w := by finset_card
    let a' : Literal σ := (a.1, !a.2)
    rw [show prodLit (R := R) S₁ * (1 - prodLit (insert a S₂)) =
        (prodLit (insert a' S₁) + (prodLit S₁ * litNegPoly a' - prodLit (insert a' S₁))) +
        prodLit (insert a S₁) * (1 - prodLit S₂) by
      simp only [prodLit, prod_insert ha, prod_insert haS₁]
      rcases a with ⟨v, _ | _⟩ <;>
        simp only [a', litNegPoly, Bool.not_true, Bool.not_false, ↓reduceIte,
          Bool.false_eq_true] <;> ring]
    exact SheraliAdams.decomp_add (SheraliAdams.decomp_add
        (by
          simpa using decomp_prod_litNegPoly_factor (R := R) (φ := φ) (insert a' S₁) none
            (by simp) (by simpa using (card_insert_le _ _).trans hS₁))
        (decomp_prod_mul_lit_diff S₁ a' hS₁ true))
      (ih (insert a S₁) (disjoint_insert_left.2 ⟨ha, hdisj.mono_right (subset_insert a S₂)⟩)
        (by rwa [insert_union, ← union_insert]))

private theorem decomp_negJunta_of_mem {φ : CNF σ} {w : ℕ} {c : Clause σ} (hc : c ∈ φ)
    (hcw : c.width ≤ w) :
    SheraliAdams.Decomp (R := R) φ (w + 1) (-negJuntaPoly c) := by
  have hlit (l : Literal σ) : (bif l.2 then X l.1 else 1 - X l.1 : MvPolynomial σ R) =
      1 - litNegPoly l := by rcases l with ⟨v, _ | _⟩ <;> simp [litNegPoly]
  rw [show -negJuntaPoly (R := R) c = negJuntaPoly c * c.toIneq.toPoly +
      ∑ l ∈ c.toFinset, (negJuntaPoly c * litNegPoly l - negJuntaPoly c) by
    sum_ring [Clause.toPoly_toIneq, hlit]]
  exact SheraliAdams.decomp_add
    (decomp_prod_litNegPoly_factor c.toFinset (some c.toIneq.toPoly)
      (by simpa using toPoly_mem_cnfIneqs hc) (add_le_add hcw (Ineq.totalDegree_toPoly_le _)))
    (SheraliAdams.decomp_sum c.toFinset _ fun l hl => by
      simpa only [insert_eq_of_mem hl, ↓reduceIte] using
        decomp_prod_mul_lit_diff c.toFinset l (Nat.add_le_add_right hcw 1) true)

private theorem decomp_neg_litNegPoly_mul {φ : CNF σ} {w : ℕ} {a : Literal σ}
    {c c' : Clause σ} (hsub : c'.toFinset.erase a ⊆ c.toFinset) (hcw : c.width ≤ w)
    (hdec : SheraliAdams.Decomp (R := R) φ (w + 1) (-negJuntaPoly c')) :
    SheraliAdams.Decomp (R := R) φ (w + 1) (-(litNegPoly a * negJuntaPoly c)) := by
  classical
  let D : Finset (Literal σ) := insert a c.toFinset \ c'.toFinset
  have hun : c'.toFinset ∪ D = insert a c.toFinset := union_sdiff_of_subset fun l hl =>
    if hla : l = a then hla ▸ mem_insert_self _ _
    else mem_insert_of_mem (hsub (mem_erase.2 ⟨hla, hl⟩))
  rw [show -(litNegPoly (R := R) a * negJuntaPoly c) =
      (-negJuntaPoly c' + negJuntaPoly c' * (1 - prodLit D)) +
        (prodLit (insert a c.toFinset) - litNegPoly a * negJuntaPoly c) by
    simp only [negJuntaPoly, prodLit]
    rw [← hun, prod_union (disjoint_sdiff_self_right : Disjoint c'.toFinset D)]
    ring]
  exact SheraliAdams.decomp_add
    (SheraliAdams.decomp_add hdec
      (decomp_one_sub_negJunta_prod c'.toFinset D disjoint_sdiff_self_right
        (hun ▸ (card_insert_le _ _).trans (Nat.add_le_add_right hcw 1))))
    (decomp_prod_mul_lit_diff c.toFinset a (Nat.add_le_add_right hcw 1) false)

private theorem decomp_negJunta_of_isProof {φ : CNF σ} {w : ℕ} {ls : List (Clause σ)}
    (h : φ.IsProof ls) (hw : ∀ c ∈ ls, c.width ≤ w) {c : Clause σ} (hc : c ∈ ls) :
    SheraliAdams.Decomp (R := R) φ (w + 1) (-negJuntaPoly c) := by
  induction h generalizing c with
  | nil => cases hc
  | @mem ls d _ hd ih =>
    exact (List.mem_cons.1 hc).elim (fun h => h ▸ decomp_negJunta_of_mem hd (hw _ (.head _)))
      (ih fun _ he => hw _ (.tail _ he))
  | @resolvent ls c₁ c₂ v _ h₁ h₂ _ _ ih =>
    refine (List.mem_cons.1 hc).elim (fun h => h ▸ ?_) (ih fun _ he => hw _ (.tail _ he))
    let r := c₁.resolvent c₂ v
    have hw' : ∀ e ∈ ls, e.width ≤ w := fun _ he => hw _ (.tail _ he)
    rw [show -negJuntaPoly (R := R) r = -(litNegPoly (v, true) * negJuntaPoly r) +
        -(litNegPoly (v, false) * negJuntaPoly r) by
      simp only [litNegPoly, ↓reduceIte, Bool.false_eq_true]
      ring]
    exact SheraliAdams.decomp_add
      (decomp_neg_litNegPoly_mul
        (fun _ hl => by simpa [r, Clause.mem_resolvent] using Or.inl (mem_erase.1 hl).symm)
        (hw _ (.head _)) (ih hw' h₁))
      (decomp_neg_litNegPoly_mul
        (fun _ hl => by simpa [r, Clause.mem_resolvent] using Or.inr (mem_erase.1 hl).symm)
        (hw _ (.head _)) (ih hw' h₂))

/-- **Resolution width simulates in Sherali–Adams degree**: every CNF refutable in Resolution
width `w` admits a static Sherali–Adams refutation of degree at most `w + 1`. -/
theorem RefutableInWidth.sheraliAdams {φ : CNF σ} {w : ℕ}
    (h : φ.RefutableInWidth w) :
    SheraliAdams.RefutableInDegree (cnfIneqs φ) (booleanAxioms σ R) (w + 1) :=
  let ⟨_, hls, hnil, hw⟩ := h
  SheraliAdams.decomp_of_neg_one
    (by simpa [negJuntaPoly, prodLit] using decomp_negJunta_of_isProof hls hw hnil)

end Cslib.Logic.PL.CNF
