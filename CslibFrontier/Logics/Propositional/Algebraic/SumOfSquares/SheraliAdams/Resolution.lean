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
import Mathlib.Tactic.Ring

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

/-- The polynomial of a negated clause: `∏ l ∈ c.toFinset, litNegPoly l`. -/
private noncomputable def negJuntaPoly [DecidableEq σ] (c : Clause σ) : MvPolynomial σ R :=
  ∏ l ∈ c.toFinset, litNegPoly l

private theorem litNegPoly_add_litNegPoly_not (v : σ) :
    (litNegPoly (R := R) (v, true)) + litNegPoly (v, false) = 1 := by
  simp only [litNegPoly, ↓reduceIte, Bool.false_eq_true]
  ring

private theorem litNegPoly_sq_sub (l : Literal σ) :
    litNegPoly (R := R) l * litNegPoly l - litNegPoly l = X l.1 ^ 2 - X l.1 := by
  rcases l with ⟨v, _ | _⟩ <;> simp [litNegPoly] <;> ring

private theorem exists_junta_of_nonTaut (S : Finset (Literal σ))
    (htaut : ¬ ∃ v : σ, (v, true) ∈ S ∧ (v, false) ∈ S) :
    ∃ (pos neg : Finset σ), Disjoint pos neg ∧ #pos + #neg = #S ∧
      juntaPoly (R := R) pos neg = ∏ l ∈ S, litNegPoly l := by
  classical
  push Not at htaut
  let Spos := S.filter fun l => !l.2
  let Sneg := S.filter fun l => l.2
  have hdisj : Disjoint (Spos.image Prod.fst) (Sneg.image Prod.fst) :=
    disjoint_left.2 fun _ hv1 hv2 => by
      obtain ⟨⟨v₁, b₁⟩, h₁, rfl⟩ := mem_image.1 hv1
      obtain ⟨⟨v₂, b₂⟩, h₂, hEq⟩ := mem_image.1 hv2
      simp only [Spos, Sneg, mem_filter, Bool.not_eq_true'] at h₁ h₂
      cases hEq
      exact htaut _ (h₂.2 ▸ h₂.1) (h₁.2 ▸ h₁.1)
  have hpos_inj : Set.InjOn (Prod.fst : Literal σ → σ) ↑Spos := by
    rintro ⟨v₁, b₁⟩ h₁ ⟨v₂, b₂⟩ h₂ hEq
    simp only [Spos, mem_coe, mem_filter, Bool.not_eq_true'] at h₁ h₂
    exact Prod.ext hEq (h₁.2.trans h₂.2.symm)
  have hneg_inj : Set.InjOn (Prod.fst : Literal σ → σ) ↑Sneg := by
    rintro ⟨v₁, b₁⟩ h₁ ⟨v₂, b₂⟩ h₂ hEq
    simp only [Sneg, mem_coe, mem_filter] at h₁ h₂
    exact Prod.ext hEq (h₁.2.trans h₂.2.symm)
  have hSneg_eq : Sneg = S.filter (fun l => ¬ (!l.2 = true)) := by
    ext ⟨_, b⟩
    cases b <;> simp [Sneg]
  refine ⟨Spos.image Prod.fst, Sneg.image Prod.fst, hdisj, ?_, ?_⟩
  · rw [card_image_of_injOn hpos_inj, card_image_of_injOn hneg_inj, hSneg_eq]
    exact card_filter_add_card_filter_not _
  · rw [juntaPoly_def, prod_image hpos_inj, prod_image hneg_inj,
      ← prod_filter_mul_prod_filter_not S (fun l => !l.2 = true) (litNegPoly (R := R)), ← hSneg_eq]
    congr 1
    · refine prod_congr rfl fun ⟨_, b⟩ hl => ?_
      have hb : b = false := by simpa [Spos] using (mem_filter.1 hl).2
      simp [litNegPoly, hb]
    · refine prod_congr rfl fun ⟨_, b⟩ hl => ?_
      have hb : b = true := (mem_filter.1 hl).2
      simp [litNegPoly, hb]

private theorem taut_prod_eq [DecidableEq σ] {S : Finset (Literal σ)} {v : σ}
    (hv1 : (v, true) ∈ S) (hv2 : (v, false) ∈ S) :
    (∏ l ∈ S, litNegPoly (R := R) l) =
      (-(∏ l ∈ (S.erase (v, true)).erase (v, false), litNegPoly l)) * (X v ^ 2 - X v) := by
  have hv2' : (v, false) ∈ S.erase (v, true) := mem_erase.2 ⟨by simp, hv2⟩
  rw [← prod_erase_mul S _ hv1, ← prod_erase_mul (S.erase (v, true)) _ hv2']
  simp only [litNegPoly, ↓reduceIte, Bool.false_eq_true]
  ring

private theorem card_erase_compl_pair [DecidableEq σ] {S : Finset (Literal σ)} {v : σ}
    (hv1 : (v, true) ∈ S) (hv2 : (v, false) ∈ S) :
    #((S.erase (v, true)).erase (v, false)) + 2 = #S := by
  have : ((v, true) : Literal σ) ≠ (v, false) := by simp
  finset_card

private theorem taut_prod_deg [DecidableEq σ] {S : Finset (Literal σ)} {v : σ}
    (hv1 : (v, true) ∈ S) (hv2 : (v, false) ∈ S) {w : ℕ} (hSw : #S ≤ w) :
    ((-(∏ l ∈ (S.erase (v, true)).erase (v, false), litNegPoly (R := R) l)) *
        (X v ^ 2 - X v)).totalDegree ≤ w := by
  total_degree [litNegPoly, card_erase_compl_pair hv1 hv2]

end ResolutionHelpers

variable {σ R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [DecidableEq σ]

private theorem prod_litNegPoly_decomp {φ : CNF σ} {w : ℕ} (S : Finset (Literal σ))
    (hSw : #S ≤ w) :
    SheraliAdams.Decomp (R := R) φ w (∏ l ∈ S, litNegPoly l) := by
  classical
  by_cases htaut : ∃ v : σ, (v, true) ∈ S ∧ (v, false) ∈ S
  · obtain ⟨v, hv1, hv2⟩ := htaut
    rw [taut_prod_eq hv1 hv2]
    exact SheraliAdams.decomp_eqTerm _ v (taut_prod_deg hv1 hv2 hSw)
  · obtain ⟨pos, neg, hdisj, hcard, hprod⟩ := exists_junta_of_nonTaut (R := R) S htaut
    rw [← hprod]
    simpa using SheraliAdams.decomp_juntaPoly_factor (R := R) (φ := φ) hdisj none (by simp)
      (by simpa [hcard] using hSw)

private theorem decomp_prod_litNegPoly_mul_lit {φ : CNF σ} {w : ℕ}
    (S₁ : Finset (Literal σ)) (a' : Literal σ) (hS₁ : #S₁ + 1 ≤ w) :
    SheraliAdams.Decomp (R := R) φ w ((∏ l ∈ S₁, litNegPoly l) * litNegPoly a') := by
  classical
  by_cases ha' : a' ∈ S₁
  · have hprod1 : (∏ l ∈ S₁, litNegPoly (R := R) l) * litNegPoly a' =
        (∏ l ∈ S₁, litNegPoly l) +
          (∏ l ∈ S₁.erase a', litNegPoly l) * (X a'.1 ^ 2 - X a'.1) := by
      rw [← litNegPoly_sq_sub a']
      conv_lhs => rw [← prod_erase_mul _ _ ha']
      conv_rhs =>
        arg 1
        rw [← prod_erase_mul _ _ ha']
      ring
    have hdeg1 : ((∏ l ∈ S₁.erase a', litNegPoly (R := R) l) *
        (X a'.1 ^ 2 - X a'.1)).totalDegree ≤ w := by
      total_degree [litNegPoly, card_erase_of_mem ha', card_pos.2 ⟨a', ha'⟩]
    rw [hprod1]
    exact SheraliAdams.decomp_add (prod_litNegPoly_decomp S₁ (by omega))
      (SheraliAdams.decomp_eqTerm _ a'.1 hdeg1)
  · have hS₁a' : #(insert a' S₁) ≤ w := (card_insert_of_notMem ha').symm ▸ hS₁
    have hdec := prod_litNegPoly_decomp (R := R) (φ := φ) (insert a' S₁) hS₁a'
    rwa [prod_insert ha', mul_comm (litNegPoly a')] at hdec

private theorem decomp_one_sub_negJunta_prod {φ : CNF σ} {w : ℕ}
    (S₁ S₂ : Finset (Literal σ)) (hdisj : Disjoint S₁ S₂) (hcard : #(S₁ ∪ S₂) ≤ w) :
    SheraliAdams.Decomp (R := R) φ w
      ((∏ l ∈ S₁, litNegPoly l) * (1 - ∏ l ∈ S₂, litNegPoly l)) := by
  classical
  induction S₂ using Finset.induction_on generalizing S₁ with
  | empty => simpa using SheraliAdams.decomp_zero φ w
  | @insert a S₂ ha ih =>
    have haS₁ : a ∉ S₁ := fun h => (disjoint_left.1 hdisj) h (mem_insert_self a S₂)
    have hdisj' : Disjoint (insert a S₁) S₂ :=
      disjoint_insert_left.2 ⟨ha, hdisj.mono_right (subset_insert a S₂)⟩
    have hcard' : #(insert a S₁ ∪ S₂) ≤ w := by rwa [insert_union, ← union_insert]
    have hid : (∏ l ∈ S₁, litNegPoly (R := R) l) * (1 - ∏ l ∈ insert a S₂, litNegPoly l) =
        (∏ l ∈ S₁, litNegPoly l) * litNegPoly (a.1, !a.2) +
          (∏ l ∈ insert a S₁, litNegPoly l) * (1 - ∏ l ∈ S₂, litNegPoly l) := by
      rw [prod_insert ha, prod_insert haS₁]
      have hcomp : (1 - litNegPoly (R := R) a) = litNegPoly (a.1, !a.2) := by
        rcases a with ⟨v, _ | _⟩ <;> simp [litNegPoly]
      rw [← hcomp]
      ring
    have hS₁ : #S₁ + 1 ≤ w := by
      have hle : #(insert a S₁) ≤ #(insert a S₁ ∪ S₂) := card_le_card subset_union_left
      rw [card_insert_of_notMem haS₁] at hle
      exact hle.trans hcard'
    rw [hid]
    exact SheraliAdams.decomp_add (decomp_prod_litNegPoly_mul_lit S₁ (a.1, !a.2) hS₁)
      (ih (insert a S₁) hdisj' hcard')

private theorem decomp_negJunta_mul_clause {φ : CNF σ} {w : ℕ} {c : Clause σ} (hc : c ∈ φ)
    (hcw : c.width ≤ w) :
    SheraliAdams.Decomp (R := R) φ (w + 1) (negJuntaPoly c * c.toIneq.toPoly) := by
  classical
  by_cases htaut : ∃ v : σ, (v, true) ∈ c.toFinset ∧ (v, false) ∈ c.toFinset
  · obtain ⟨v, hv1, hv2⟩ := htaut
    let S' := (c.toFinset.erase (v, true)).erase (v, false)
    have hid : negJuntaPoly (R := R) c * c.toIneq.toPoly =
        ((-(∏ l ∈ S', litNegPoly l)) * c.toIneq.toPoly) * (X v ^ 2 - X v) := by
      rw [negJuntaPoly, taut_prod_eq hv1 hv2]
      ring
    have hdeg : (((-(∏ l ∈ S', litNegPoly (R := R) l)) * c.toIneq.toPoly) *
        (X v ^ 2 - X v)).totalDegree ≤ w + 1 := by
      have hcard : #S' + 2 = #c.toFinset := card_erase_compl_pair hv1 hv2
      total_degree [litNegPoly, Ineq.totalDegree_toPoly_le, Clause.width]
    rw [hid]
    exact SheraliAdams.decomp_eqTerm _ v hdeg
  · obtain ⟨pos, neg, hdisj, hcard, hprod⟩ :=
      exists_junta_of_nonTaut (R := R) c.toFinset htaut
    rw [negJuntaPoly, ← hprod]
    refine SheraliAdams.decomp_juntaPoly_factor hdisj (some c.toIneq.toPoly)
      (by simpa using toPoly_mem_cnfIneqs hc) ?_
    simp only [Option.elim_some, hcard]
    exact add_le_add hcw (Ineq.totalDegree_toPoly_le _)

omit [IsStrictOrderedRing R] in
private theorem decomp_neg_negJunta_mul_lit {φ : CNF σ} {w : ℕ} {c : Clause σ}
    (hcw : c.width ≤ w) {l : Literal σ} (hl : l ∈ c.toFinset) :
    SheraliAdams.Decomp (R := R) φ (w + 1)
      (-(negJuntaPoly c * (bif l.2 then X l.1 else 1 - X l.1))) := by
  have hid : -(negJuntaPoly (R := R) c * (bif l.2 then X l.1 else 1 - X l.1)) =
      (∏ l' ∈ c.toFinset.erase l, litNegPoly l') * (X l.1 ^ 2 - X l.1) := by
    rw [negJuntaPoly, ← prod_erase_mul _ _ hl]
    rcases l with ⟨v, _ | _⟩ <;> simp [litNegPoly] <;> ring
  have hdeg : ((∏ l' ∈ c.toFinset.erase l, litNegPoly (R := R) l') *
      (X l.1 ^ 2 - X l.1)).totalDegree ≤ w + 1 := by
    total_degree [litNegPoly, card_erase_of_mem hl, card_pos.2 ⟨l, hl⟩, Clause.width]
  rw [hid]
  exact SheraliAdams.decomp_eqTerm _ l.1 hdeg

private theorem decomp_negJunta_of_mem {φ : CNF σ} {w : ℕ} {c : Clause σ} (hc : c ∈ φ)
    (hcw : c.width ≤ w) :
    SheraliAdams.Decomp (R := R) φ (w + 1) (-negJuntaPoly c) := by
  have hid_eq : -negJuntaPoly (R := R) c =
      negJuntaPoly c * c.toIneq.toPoly +
        ∑ l ∈ c.toFinset, -(negJuntaPoly c * (bif l.2 then X l.1 else 1 - X l.1)) := by
    sum_ring [Clause.toPoly_toIneq, sum_neg_distrib]
  rw [hid_eq]
  exact SheraliAdams.decomp_add (decomp_negJunta_mul_clause hc hcw)
    (SheraliAdams.decomp_sum c.toFinset _ fun _ hl => decomp_neg_negJunta_mul_lit hcw hl)

private theorem decomp_neg_litNegPoly_mul {φ : CNF σ} {w : ℕ} {a : Literal σ}
    {c c' : Clause σ} (hsub : c'.toFinset.erase a ⊆ c.toFinset) (hcw : c.width ≤ w)
    (hdec : SheraliAdams.Decomp (R := R) φ (w + 1) (-negJuntaPoly c')) :
    SheraliAdams.Decomp (R := R) φ (w + 1) (-(litNegPoly a * negJuntaPoly c)) := by
  classical
  have h1 : SheraliAdams.Decomp (R := R) φ (w + 1)
      (∏ l ∈ insert a c.toFinset, litNegPoly l - litNegPoly a * negJuntaPoly c) := by
    by_cases hac : a ∈ c.toFinset
    · have hid : (∏ l ∈ insert a c.toFinset, litNegPoly (R := R) l) -
          litNegPoly a * negJuntaPoly c =
          (-(∏ l ∈ c.toFinset.erase a, litNegPoly l)) * (X a.1 ^ 2 - X a.1) := by
        rw [insert_eq_of_mem hac, negJuntaPoly, ← prod_erase_mul _ _ hac, ← litNegPoly_sq_sub a]
        ring
      have hdeg : ((-(∏ l ∈ c.toFinset.erase a, litNegPoly (R := R) l)) *
          (X a.1 ^ 2 - X a.1)).totalDegree ≤ w + 1 := by
        total_degree [litNegPoly, card_erase_of_mem hac, card_pos.2 ⟨a, hac⟩, Clause.width]
      rw [hid]
      exact SheraliAdams.decomp_eqTerm _ a.1 hdeg
    · rw [negJuntaPoly, prod_insert hac, sub_self]
      exact SheraliAdams.decomp_zero φ (w + 1)
  let D : Finset (Literal σ) := insert a c.toFinset \ c'.toFinset
  have hdisj : Disjoint c'.toFinset D := disjoint_sdiff_self_right
  have hc'_sub : c'.toFinset ⊆ insert a c.toFinset := fun l hl =>
    if hla : l = a then hla ▸ mem_insert_self _ _
    else mem_insert_of_mem (hsub (mem_erase.2 ⟨hla, hl⟩))
  have hun : c'.toFinset ∪ D = insert a c.toFinset := Finset.union_sdiff_of_subset hc'_sub
  have hcard : #(c'.toFinset ∪ D) ≤ w + 1 :=
    hun ▸ (card_insert_le _ _).trans (Nat.add_le_add_right hcw 1)
  have hdiff := decomp_one_sub_negJunta_prod (R := R) (φ := φ) c'.toFinset D hdisj hcard
  have hprod_un : (∏ l ∈ insert a c.toFinset, litNegPoly (R := R) l) =
      negJuntaPoly c' * ∏ l ∈ D, litNegPoly l := by
    rw [← hun, prod_union hdisj, negJuntaPoly]
  have hid_main : -(litNegPoly (R := R) a * negJuntaPoly c) =
      ((-negJuntaPoly c') + negJuntaPoly c' * (1 - ∏ l ∈ D, litNegPoly l)) +
        ((∏ l ∈ insert a c.toFinset, litNegPoly l) - litNegPoly a * negJuntaPoly c) := by
    rw [hprod_un]
    ring
  rw [hid_main]
  exact SheraliAdams.decomp_add (SheraliAdams.decomp_add hdec hdiff) h1

private theorem erase_subset_resolvent (c₁ c₂ : Clause σ) (v : σ) :
    c₁.toFinset.erase (v, true) ⊆ (c₁.resolvent c₂ v).toFinset ∧
      c₂.toFinset.erase (v, false) ⊆ (c₁.resolvent c₂ v).toFinset :=
  ⟨fun _ hl => List.mem_toFinset.2 <| Clause.mem_resolvent.2 <|
      Or.inl ⟨List.mem_toFinset.1 (mem_erase.1 hl).2, (mem_erase.1 hl).1⟩,
    fun _ hl => List.mem_toFinset.2 <| Clause.mem_resolvent.2 <|
      Or.inr ⟨List.mem_toFinset.1 (mem_erase.1 hl).2, (mem_erase.1 hl).1⟩⟩

private theorem decomp_negJunta_of_isProof {φ : CNF σ} {w : ℕ} {ls : List (Clause σ)}
    (h : φ.IsProof ls) (hw : ∀ c ∈ ls, c.width ≤ w) {c : Clause σ} (hc : c ∈ ls) :
    SheraliAdams.Decomp (R := R) φ (w + 1) (-negJuntaPoly c) := by
  induction h generalizing c with
  | nil => simp at hc
  | @mem ls d hls hd ih =>
    rcases List.mem_cons.1 hc with rfl | hmem
    · exact decomp_negJunta_of_mem hd (hw _ List.mem_cons_self)
    · exact ih (fun e he => hw e (List.mem_cons_of_mem _ he)) hmem
  | @resolvent ls c₁ c₂ v hls h₁ h₂ hv₁ hv₂ ih =>
    rcases List.mem_cons.1 hc with rfl | hmem
    · have hw' : ∀ e ∈ ls, e.width ≤ w := fun e he => hw e (List.mem_cons_of_mem _ he)
      have hc_w : (c₁.resolvent c₂ v).width ≤ w := hw _ List.mem_cons_self
      obtain ⟨hsub₁, hsub₂⟩ := erase_subset_resolvent c₁ c₂ v
      have hp1 := decomp_neg_litNegPoly_mul hsub₁ hc_w (ih hw' h₁)
      have hp2 := decomp_neg_litNegPoly_mul hsub₂ hc_w (ih hw' h₂)
      have hid : -negJuntaPoly (R := R) (c₁.resolvent c₂ v) =
          -(litNegPoly (v, true) * negJuntaPoly (c₁.resolvent c₂ v)) +
            -(litNegPoly (v, false) * negJuntaPoly (c₁.resolvent c₂ v)) := by
        have h1' := congrArg (· * negJuntaPoly (R := R) (c₁.resolvent c₂ v))
          (litNegPoly_add_litNegPoly_not (R := R) v)
        rw [add_mul, one_mul] at h1'
        conv_lhs => rw [← h1']
        ring
      rw [hid]
      exact SheraliAdams.decomp_add hp1 hp2
    · exact ih (fun e he => hw e (List.mem_cons_of_mem _ he)) hmem

/-- **Resolution width simulates in Sherali–Adams degree**: every CNF refutable in Resolution
width `w` admits a static Sherali–Adams refutation of degree at most `w + 1`. -/
theorem RefutableInWidth.sheraliAdams {φ : CNF σ} {w : ℕ}
    (h : φ.RefutableInWidth w) :
    SheraliAdams.RefutableInDegree (cnfIneqs φ) (booleanAxioms σ R) (w + 1) := by
  obtain ⟨ls, hls, hnil, hw⟩ := h
  have hdec := decomp_negJunta_of_isProof (R := R) hls hw hnil
  have hneg1 : (- negJuntaPoly (R := R) ([] : Clause σ)) = -1 := by
    simp [negJuntaPoly]
  rw [hneg1] at hdec
  exact SheraliAdams.decomp_of_neg_one hdec

end Cslib.Logic.PL.CNF
