/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BlockExclusion.LOPDynamicDegree.LowerBounds
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.BlockExclusion.LOPDynamicDegree.Primitives
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PCRProjection
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Tactic.TotalDegree

/-!
# Exact Dynamic `PC`/`PCR` Degree and Polynomial-Size Refutations on `LOP_n`

This module constructs explicit zero-`boolAxiom` `PCR` refutations of `CNF.lopCondensed n` for
all `n ≥ 4` over every nontrivial commutative ring `R`, achieving simultaneous exact degree
`n - 1` and polynomial monomial size `≤ 3 * n ^ 4`, and derives the single-variable `PC` exact
degree and unsatisfiability corollaries.

## Main results

* `Cslib.Logic.PL.CNF.lopCondensed_pcr_exact_deg_and_poly_size`: simultaneous exact `PCR` degree
  `n - 1` and monomial size `≤ 3 * n ^ 4` without Boolean axioms (`n ≥ 4`).
* `Cslib.Logic.PL.CNF.lopCondensed_pc_exact_deg`: exact single-variable `PC` degree `n - 1` via
  `PC.RefutableInDegree.of_pcr`.
* `Cslib.Logic.PL.CNF.not_satisfiable_lopCondensed`: unsatisfiability of `CNF.lopCondensed n` for
  all `n ≥ 4`.

## Implementation notes

The refutation walks an `O(n ^ 2)`-subset DAG over `U_{k, a} = {0, ..., k - 2} ∪ {a}` (`3 ≤ k ≤ n`,
`k - 1 ≤ a`), maintaining the subset polynomial `SU U = 1 - ∑ i ∈ U, nominU U i`. Each inductive
step `k - 1 → k` initializes `suState` from `SU (U_{k - 1, k - 2})` and `SU (U_{k - 1, a})`, peels
elements `x ∈ {0, ..., k - 3}` using `extend_embQ` and `extend_mulList`, and finally cancels
`SU Finset.univ` against the `n` no-source clauses via `extend_cancel_sum`.
-/

public section

namespace Cslib.Logic.PL

open MvPolynomial Algebraic PC.BlockExclusion

/-! ### Zero-`boolAxiom` system and subset-DAG polynomials -/

section SubsetPolynomials

variable {n : ℕ} {R : Type*} [CommRing R]

private noncomputable def lopNoBool (n : ℕ) (R : Type*) [CommRing R] :
    List (MvPolynomial (Literal (OrderedPair n)) R) :=
  (CNF.lopCondensed n).map (fun c => c.toPCRPoly R) ++
    Finset.univ.toList.map (PCR.complementAxiom (R := R))

private theorem lopNoBool_subset_toPCRPolys :
    lopNoBool n R ⊆ (CNF.lopCondensed n).toPCRPolys R := by
  intro p hp
  simp only [lopNoBool, CNF.toPCRPolys, PCR.axioms, List.mem_append] at hp ⊢
  exact hp.imp id Or.inl

private theorem embT_id_mem_lopNoBool {i j : Fin n} (hij : i ≠ j) :
    embT (R := R) id i j ∈ lopNoBool n R := by
  have hlt_mem : ∀ {p q : Fin n}, p < q → embT (R := R) id p q ∈ lopNoBool n R :=
    fun {p q} hpq => by
    have heq : embT (R := R) id p q = PCR.complementAxiom ⟨p, q, hpq⟩ := by
      simp [embT, embEx, hpq.ne, hpq.ne', lopEdgeLit, hpq, not_lt.mpr hpq.le, PCR.complementAxiom]
    exact heq ▸ List.mem_append_right _
      (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩)
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hlt_mem hlt
  · exact embT_comm (R := R) id i j ▸ hlt_mem hlt

private theorem toPCRPoly_lopCyc_eq {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (lopCycClause a b c hab hbc hca).toPCRPoly R = embCyc id a b c := by
  have hnd : (lopCycClause a b c hab hbc hca).Nodup :=
    List.Nodup.of_map Prod.fst (lopCycClause_vars_nodup hab hbc hca)
  rw [Clause.toPCRPoly_eq_prod, List.prod_toFinset _ hnd]
  simp only [lopCycClause, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  simp only [lopEdgeLit_negate, embCyc, embEx, hab, hbc, hca, ↓reduceDIte, id]
  ring

private theorem embCyc_id_mem_lopNoBool {a b c : Fin n} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    embCyc (R := R) id a b c ∈ lopNoBool n R :=
  embCyc_mem_of_ord id (fun hpq hqr => ⟨by
      rw [← toPCRPoly_lopCyc_eq hpq.ne hqr.ne (hpq.trans hqr).ne']
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨_, mem_lopCondensed_iff.mpr (Or.inr ⟨_, _, _, hpq, hqr, Or.inl rfl⟩), rfl⟩),
    by
      rw [← toPCRPoly_lopCyc_eq (hpq.trans hqr).ne hqr.ne' hpq.ne']
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨_, mem_lopCondensed_iff.mpr (Or.inr ⟨_, _, _, hpq, hqr, Or.inr rfl⟩), rfl⟩)⟩)
    hab hbc hca

private noncomputable def nominU (U : Finset (Fin n)) (i : Fin n) :
    MvPolynomial (Literal (OrderedPair n)) R :=
  ∏ j ∈ U.erase i, embEx id i j

private noncomputable def SU (U : Finset (Fin n)) :
    MvPolynomial (Literal (OrderedPair n)) R :=
  1 - ∑ i ∈ U, nominU U i

private theorem listProd_embEx_eq_listProd_X {i : Fin n} (xs : List (Fin n))
    (hne : ∀ j ∈ xs, j ≠ i) :
    (xs.map fun j => embEx (R := R) id i j).prod =
      ((xs.pmap (fun j hj => lopEdgeLit i j hj) (fun j hj => (hne j hj).symm)).map X).prod := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    simp only [List.map_cons, List.prod_cons, List.pmap]
    rw [embEx_eq_X id (hne j List.mem_cons_self).symm,
      ih fun x hx => hne x (List.mem_cons_of_mem _ hx)]
    rfl

private theorem card_support_nominU_le (U : Finset (Fin n)) (i : Fin n) :
    (nominU (R := R) U i).support.card ≤ 1 := by
  have heq : nominU (R := R) U i =
      (((U.erase i).toList.pmap (fun j hj => lopEdgeLit i j hj)
        (fun _ hj => (Finset.ne_of_mem_erase (Finset.mem_toList.mp hj)).symm)).map X).prod := by
    conv_lhs =>
      rw [nominU, ← Finset.toList_toFinset (U.erase i),
        List.prod_toFinset (fun j => embEx (R := R) id i j) (U.erase i).nodup_toList]
    exact listProd_embEx_eq_listProd_X (U.erase i).toList fun _ hj =>
      Finset.ne_of_mem_erase (Finset.mem_toList.mp hj)
  rw [heq]
  exact card_support_listProd_X_le_one _

private theorem totalDegree_nominU_le (U : Finset (Fin n)) (i : Fin n) :
    (nominU (R := R) U i).totalDegree ≤ (U.erase i).card := by
  calc (nominU (R := R) U i).totalDegree
      ≤ ∑ j ∈ U.erase i, (embEx (R := R) id i j).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ _ ∈ U.erase i, 1 := Finset.sum_le_sum fun j _ => totalDegree_embEx_le id i j
    _ = (U.erase i).card := by simp

private theorem card_support_SU_le (U : Finset (Fin n)) :
    (SU (R := R) U).support.card ≤ U.card + 1 := by
  dsimp only [SU]
  have h1 := card_support_sub_le (1 : MvPolynomial _ R) (∑ i ∈ U, nominU U i)
  have h2 : (∑ i ∈ U, nominU (R := R) U i).support.card ≤ U.card := by
    calc (∑ i ∈ U, nominU (R := R) U i).support.card
        ≤ ∑ i ∈ U, (nominU (R := R) U i).support.card := card_support_finsetSum_le _ _
      _ ≤ ∑ _ ∈ U, 1 := Finset.sum_le_sum fun i _ => card_support_nominU_le U i
      _ = U.card := by simp
  have h3 := card_support_one_le_one (W := Literal (OrderedPair n)) (R := R)
  omega

private theorem totalDegree_SU_le (U : Finset (Fin n)) :
    (SU (R := R) U).totalDegree ≤ U.card - 1 := by
  have hsum : (∑ i ∈ U, nominU (R := R) U i).totalDegree ≤ U.card - 1 :=
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi =>
      (totalDegree_nominU_le U i).trans (by rw [Finset.card_erase_of_mem hi]))
  total_degree [SU]

private theorem nominU_univ_mem_lopNoBool (i : Fin n) :
    nominU (R := R) Finset.univ i ∈ lopNoBool n R := by
  have heq : (lopNominClause n i).toPCRPoly R = nominU Finset.univ i := by
    have hnd : (lopNominClause n i).Nodup :=
      List.Nodup.of_map Prod.fst (lopNominClause_vars_nodup n i)
    rw [Clause.toPCRPoly_eq_prod, List.prod_toFinset _ hnd, nominU]
    have hfin : ((List.finRange n).filter (· != i)).toFinset = Finset.univ.erase i := by
      ext j
      simp
    rw [← hfin, List.prod_toFinset _ ((List.nodup_finRange n).filter _)]
    unfold lopNominClause
    have hgen : ∀ (xs : List (Fin n)) (hne : ∀ j ∈ xs, j ≠ i),
        ((xs.pmap (fun j hj => lopEdgeLit j i hj) hne).map
          fun l => (X l.negate : MvPolynomial _ R)).prod =
        (xs.map fun j => embEx (R := R) id i j).prod := fun xs => by
      induction xs with
      | nil => intro _; simp
      | cons j xs ih =>
        intro hne
        simp only [List.pmap, List.map_cons, List.prod_cons, lopEdgeLit_negate]
        rw [embEx_eq_X id (hne j List.mem_cons_self).symm,
          ih fun x hx => hne x (List.mem_cons_of_mem _ hx)]
        rfl
    exact hgen _ _
  exact heq ▸ List.mem_append_left _ (List.mem_map.mpr
    ⟨_, mem_lopCondensed_iff.mpr (Or.inl ⟨i, rfl⟩), rfl⟩)

private noncomputable def suState (U Wu Wv : Finset (Fin n)) (u v : Fin n)
    (done rem : List (Fin n)) : MvPolynomial (Literal (OrderedPair n)) R :=
  1 - nominU U u - nominU U v - (done.map (nominU U)).sum -
    (rem.map fun x => embEx id u v * nominU Wu x + embEx id v u * nominU Wv x).sum

private theorem card_support_suState_le {U Wu Wv : Finset (Fin n)} {u v : Fin n} (huv : u ≠ v)
    (done rem : List (Fin n)) :
    (suState (R := R) U Wu Wv u v done rem).support.card ≤ 3 + done.length + 2 * rem.length := by
  have h4 := card_support_sub4_le (1 : MvPolynomial _ R) (nominU U u) (nominU U v)
    (done.map (nominU U)).sum
    (rem.map fun y => embEx id u v * nominU Wu y + embEx id v u * nominU Wv y).sum
  have := card_support_one_le_one (W := Literal (OrderedPair n)) (R := R)
  have := card_support_nominU_le (R := R) U u
  have := card_support_nominU_le (R := R) U v
  have hcd : ((done.map (nominU (R := R) U)).sum).support.card ≤ done.length := by
    simpa only [one_mul] using
      card_support_listMap_sum_le (nominU (R := R) U) 1 done fun z _ => card_support_nominU_le U z
  have hcr : ((rem.map fun y =>
      embEx (R := R) id u v * nominU Wu y + embEx id v u * nominU Wv y).sum).support.card ≤
      2 * rem.length :=
    card_support_listMap_sum_le _ 2 rem fun y _ => by
      have := card_support_add_le (embEx (R := R) id u v * nominU Wu y)
        (embEx id v u * nominU Wv y)
      have := card_support_embEx_mul_le (R := R) id huv (card_support_nominU_le Wu y)
      have := card_support_embEx_mul_le (R := R) id huv.symm (card_support_nominU_le Wv y)
      omega
  exact h4.trans (by omega)

private theorem totalDegree_suState_le {k : ℕ} (hk2 : 2 ≤ k) {U Wu Wv : Finset (Fin n)}
    {u v : Fin n}
    (huv : u ≠ v) (hU_c : U.card = k) (hWu_c : Wu.card = k - 1) (hWv_c : Wv.card = k - 1)
    (huU : u ∈ U) (hvU : v ∈ U) (done rem : List (Fin n))
    (hdone : ∀ z ∈ done, z ∈ U)
    (hrem_u : ∀ y ∈ rem, y ∈ Wu) (hrem_v : ∀ y ∈ rem, y ∈ Wv) :
    (suState (R := R) U Wu Wv u v done rem).totalDegree ≤ k - 1 := by
  have hnom {W : Finset (Fin n)} {m : ℕ} (hW : W.card = m) {y : Fin n} (hy : y ∈ W) :
      (nominU (R := R) W y).totalDegree ≤ m - 1 :=
    (totalDegree_nominU_le W y).trans (by rw [Finset.card_erase_of_mem hy, hW])
  exact totalDegree_sub4_le _ _ _ _ _ (k - 1) (by total_degree)
    (hnom hU_c huU) (hnom hU_c hvU)
    (totalDegree_listMap_sum_le (nominU (R := R) U) (k - 1) done fun z hz => hnom hU_c (hdone z hz))
    (totalDegree_listMap_sum_le _ (k - 1) rem fun y hy => by
      have h1 : (embEx (R := R) id u v * nominU Wu y).totalDegree ≤ k - 1 :=
        (totalDegree_embEx_mul_le id huv (hnom hWu_c (hrem_u y hy))).trans (by omega)
      have h2 : (embEx (R := R) id v u * nominU Wv y).totalDegree ≤ k - 1 :=
        (totalDegree_embEx_mul_le id huv.symm (hnom hWv_c (hrem_v y hy))).trans (by omega)
      total_degree)

end SubsetPolynomials

/-! ### Subset-DAG inductive refutation -/

section LOPDAGRefutation

variable {n : ℕ} {R : Type*} [CommRing R]

/-- Inserting `y ∉ S` (`x ≠ y`) multiplies `nominU S x` by `embEx id x y`. -/
private theorem nominU_insert {S : Finset (Fin n)} {x y : Fin n} (hxy : x ≠ y) (hy : y ∉ S) :
    nominU (R := R) (insert y S) x = embEx id x y * nominU S x := by
  rw [nominU, nominU, Finset.erase_insert_of_ne hxy.symm,
    Finset.prod_insert fun h => hy (Finset.mem_of_mem_erase h)]

/-- Peeling loop over `lopPrefixA n k` inside `extend_SU_step`. -/
private theorem extend_SU_peel {k : ℕ} (hk4 : 4 ≤ k) {u a : Fin n}
    (hu : u.val = k - 2) (ha : k - 1 ≤ a.val)
    {ls : List (MvPolynomial (Literal (OrderedPair n)) R)}
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) id i j ∈ ls)
    (rem done : List (Fin n)) (ls₀ : List (MvPolynomial (Literal (OrderedPair n)) R))
    (hrem : ∀ x ∈ rem, x ∈ lopPrefixA n k) (hdone : ∀ x ∈ done, x ∈ lopPrefixA n k)
    (hlen : rem.length + done.length = k - 2)
    (hsub₀ : ls ⊆ ls₀) (hpf₀ : PC.IsProof (lopNoBool n R) ls₀)
    (hm₀ : suState (lopPrefixSet n k a) (lopPrefixSet n (k - 1) u)
      (lopPrefixSet n (k - 1) a) u a done rem ∈ ls₀) :
    ∃ ls', ls₀ ⊆ ls' ∧ PC.IsProof (lopNoBool n R) ls' ∧
      suState (lopPrefixSet n k a) (lopPrefixSet n (k - 1) u)
        (lopPrefixSet n (k - 1) a) u a (rem.reverse ++ done) [] ∈ ls' ∧
      ls'.length ≤ ls₀.length + rem.length * (k + 10) ∧
      PC.size ls' ≤ PC.size ls₀ + rem.length * (5 * k + 28) ∧
      PC.degree ls' ≤ max (PC.degree ls₀) (k - 1) := by
  obtain ⟨huv, huA, hvA, hWu_eq, hWv_eq, hU_eq, hA_card⟩ :=
    lopPrefixSet_step_decomp hk4 hu ha
  have hWu_card : (lopPrefixSet n (k - 1) u).card = k - 1 :=
    card_lopPrefixSet (by omega) (by omega)
  have hWv_card : (lopPrefixSet n (k - 1) a).card = k - 1 :=
    card_lopPrefixSet (by omega) (by omega)
  have hU_card : (lopPrefixSet n k a).card = k := card_lopPrefixSet (by omega) ha
  induction rem generalizing done ls₀ with
  | nil =>
    exact ⟨ls₀, List.Subset.refl _, hpf₀, by simpa using hm₀, by simp, by simp, by simp⟩
  | cons x rem ih =>
    have hxA : x ∈ lopPrefixA n k := hrem x List.mem_cons_self
    have hxu : x ≠ u := fun h => huA (h ▸ hxA)
    have hxv : x ≠ a := fun h => hvA (h ▸ hxA)
    have hu' : u ∉ (lopPrefixA n k).erase x := fun h => huA (Finset.mem_of_mem_erase h)
    have hv' : a ∉ (lopPrefixA n k).erase x := fun h => hvA (Finset.mem_of_mem_erase h)
    obtain ⟨ls₁, hsub₁, hpf₁, hQm₁, hlen₁, hs₁, hd₁⟩ := extend_embQ hpf₀ id hxu hxv huv
      (hsub₀ (ht u a huv)) (hsub₀ (ht x a hxv)) (hsub₀ (ht x u hxu))
      (embCyc_id_mem_lopNoBool hxu huv hxv.symm)
      (embCyc_id_mem_lopNoBool hxv huv.symm hxu.symm)
    let xlits : List (Literal (OrderedPair n)) :=
      ((lopPrefixA n k).erase x).toList.pmap (fun y hy => lopEdgeLit x y hy)
        (fun _ hy => (Finset.ne_of_mem_erase (Finset.mem_toList.mp hy)).symm)
    have hxlits_len : xlits.length = k - 3 := by
      simp only [xlits, List.length_pmap, Finset.length_toList,
        Finset.card_erase_of_mem hxA, hA_card]
      omega
    have hxlits_prod : (xlits.map (X (R := R))).prod = nominU (lopPrefixA n k) x := by
      rw [nominU, ← Finset.toList_toFinset ((lopPrefixA n k).erase x),
        List.prod_toFinset (fun j => embEx (R := R) id x j) ((lopPrefixA n k).erase x).nodup_toList]
      exact (listProd_embEx_eq_listProd_X ((lopPrefixA n k).erase x).toList fun _ hy =>
        Finset.ne_of_mem_erase (Finset.mem_toList.mp hy)).symm
    obtain ⟨ls₂, hsub₂, hpf₂, hm₂, hlen₂, hs₂, hd₂⟩ := extend_mulList hpf₁ hQm₁ xlits
    rw [hxlits_prod] at hm₂
    let nxt := suState (R := R) (lopPrefixSet n k a) (lopPrefixSet n (k - 1) u)
      (lopPrefixSet n (k - 1) a) u a (x :: done) rem
    have hnxt_eq : nxt =
        suState (lopPrefixSet n k a) (lopPrefixSet n (k - 1) u)
          (lopPrefixSet n (k - 1) a) u a done (x :: rem) +
        nominU (lopPrefixA n k) x * embQ id x u a := by
      have h1 : nominU (R := R) (lopPrefixSet n (k - 1) u) x =
          embEx id x u * nominU (lopPrefixA n k) x := hWu_eq ▸ nominU_insert hxu huA
      have h2 : nominU (R := R) (lopPrefixSet n (k - 1) a) x =
          embEx id x a * nominU (lopPrefixA n k) x := hWv_eq ▸ nominU_insert hxv hvA
      have h3 : nominU (R := R) (lopPrefixSet n k a) x =
          embEx id x a * (embEx id x u * nominU (lopPrefixA n k) x) :=
        hU_eq ▸ (nominU_insert hxv (by simp [huv.symm, hvA])).trans (by rw [nominU_insert hxu huA])
      dsimp only [nxt, suState, embQ]
      simp only [List.map_cons, List.sum_cons, h1, h2, h3]
      ring
    have hnxt_c : nxt.support.card ≤ 2 * k - 1 := by
      have h1 := card_support_suState_le (R := R) (U := lopPrefixSet n k a)
        (Wu := lopPrefixSet n (k - 1) u) (Wv := lopPrefixSet n (k - 1) a) huv (x :: done) rem
      simp only [List.length_cons] at hlen h1
      exact h1.trans (by omega)
    have hnxt_d : nxt.totalDegree ≤ k - 1 :=
      totalDegree_suState_le (by omega) huv hU_card hWu_card hWv_card
        (hU_eq ▸ by simp) (hU_eq ▸ by simp) (x :: done) rem
        (fun z hz => hU_eq ▸ (List.mem_cons.mp hz).elim (fun h => by simp [h, hxA])
          (fun hz' => by simp [hdone z hz']))
        (fun y hy => hWu_eq ▸ Finset.mem_insert_of_mem (hrem y (List.mem_cons_of_mem _ hy)))
        (fun y hy => hWv_eq ▸ Finset.mem_insert_of_mem (hrem y (List.mem_cons_of_mem _ hy)))
    obtain ⟨hrem', hdone', hlen', hsub'⟩ := lopPeel_cons_hyps hrem hdone hlen hsub₀ hsub₁ hsub₂
    obtain ⟨ls_f, hsub_f, hpf_f, hm_f, hlen_f, hs_f, hd_f⟩ := ih (x :: done) (nxt :: ls₂) hrem'
      hdone' hlen' hsub' (hnxt_eq ▸ isProof_add_cons hpf₂ (hsub₂ (hsub₁ hm₀)) hm₂)
      List.mem_cons_self
    have hm2_le : xlits.length * (embQ (R := R) id x u a).support.card ≤ 3 * (k - 3) :=
      hxlits_len ▸ (Nat.mul_le_mul_left _ (card_support_embQ_le id hxu hxv huv)).trans_eq
        (mul_comm _ _)
    have hQd := totalDegree_embQ_le (R := R) id x u a
    simp only [List.length_cons, PC.size_cons, PC.degree_cons, Nat.add_mul,
      one_mul] at hlen_f hs_f hd_f ⊢
    rw [hxlits_len] at hd₂
    exact ⟨ls_f, List.Subset.trans hsub₁ (List.Subset.trans hsub₂
      (List.Subset.trans (List.subset_cons_self _ _) hsub_f)), hpf_f, by simpa using hm_f,
      by omega, by omega, by omega⟩

/-- Inductive DAG step deriving `SU (lopPrefixSet n k a)` in degree `≤ k - 1` and size
`≤ 10 * k ^ 2`. -/
private theorem extend_SU_step {k : ℕ} (hk4 : 4 ≤ k) (hkn : k ≤ n) {a : Fin n} (ha : k - 1 ≤ a.val)
    {ls : List (MvPolynomial (Literal (OrderedPair n)) R)}
    (hls : PC.IsProof (lopNoBool n R) ls)
    (ht : ∀ i j : Fin n, i ≠ j → embT (R := R) id i j ∈ ls)
    (hSu : SU (R := R) (lopPrefixSet n (k - 1) ⟨k - 2, by omega⟩) ∈ ls)
    (hSv : SU (R := R) (lopPrefixSet n (k - 1) a) ∈ ls) :
    ∃ ls', ls ⊆ ls' ∧ PC.IsProof (lopNoBool n R) ls' ∧
      SU (R := R) (lopPrefixSet n k a) ∈ ls' ∧
      ls'.length ≤ ls.length + (5 + (k - 2) * (k + 10)) ∧
      PC.size ls' ≤ PC.size ls + 10 * k ^ 2 ∧
      PC.degree ls' ≤ max (PC.degree ls) (k - 1) := by
  set A := lopPrefixA n k
  set u : Fin n := ⟨k - 2, by omega⟩
  set Wu := lopPrefixSet n (k - 1) u
  set Wv := lopPrefixSet n (k - 1) a
  set U := lopPrefixSet n k a
  obtain ⟨huv, huA, hvA, hWu_eq, hWv_eq, hU_eq, hA_card⟩ :=
    lopPrefixSet_step_decomp hk4 (u := u) (a := a) rfl ha
  have hWu_card : Wu.card = k - 1 := card_lopPrefixSet (by omega) (by dsimp only [u]; omega)
  have hWv_card : Wv.card = k - 1 := card_lopPrefixSet (by omega) (by omega)
  have e := (PCExt.refl hls (k - 1)).combineEmbT (c := k) id huv (ht u a huv) hSu hSv
    ((card_support_SU_le Wu).trans (by omega))
    ((card_support_SU_le Wv).trans (by omega))
    ((Nat.add_le_add_right (totalDegree_SU_le Wu) 1).trans (by omega))
    ((Nat.add_le_add_right (totalDegree_SU_le Wv) 1).trans (by omega)) (by omega)
  have hl4_state : (-embT (R := R) id u a + embEx id u a * SU Wu) + embEx id a u * SU Wv =
      suState U Wu Wv u a [] A.toList := by
    have hnom_u : nominU (R := R) U u = embEx id u a * nominU Wu u :=
      (show U = insert a Wu from hU_eq.trans (by rw [← hWu_eq])) ▸
        nominU_insert huv (by simp [Wu, hWu_eq, huv.symm, hvA])
    have hnom_v : nominU (R := R) U a = embEx id a u * nominU Wv a :=
      (show U = insert u Wv from hU_eq.trans (by rw [Finset.insert_comm, ← hWv_eq])) ▸
        nominU_insert huv.symm (by simp [Wv, hWv_eq, huv, huA])
    dsimp only [SU, embT, suState]
    simp only [List.map_nil, List.sum_nil, sub_zero]
    rw [← List.sum_toFinset _ A.nodup_toList, Finset.toList_toFinset,
      show ∑ x ∈ Wu, nominU (R := R) Wu x = nominU Wu u + ∑ x ∈ A, nominU Wu x by
        rw [show Wu = insert u A from hWu_eq, Finset.sum_insert huA],
      show ∑ x ∈ Wv, nominU (R := R) Wv x = nominU Wv a + ∑ x ∈ A, nominU Wv x by
        rw [show Wv = insert a A from hWv_eq, Finset.sum_insert hvA],
      hnom_u, hnom_v]
    simp only [mul_sub, mul_one, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    ring
  obtain ⟨ls_end, hsub_end, hpf_end, hm_end, hlen_end, hs_end, hd_end⟩ :=
    extend_SU_peel hk4 (u := u) (a := a) rfl ha ht A.toList [] _ (fun x hx => A.mem_toList.mp hx)
      (fun _ h => by cases h) (by simp [A, hA_card]) e.1 e.2.1 (hl4_state ▸ List.mem_cons_self)
  have hfin_eq : suState U Wu Wv u a (A.toList.reverse ++ []) [] = SU (R := R) U := by
    dsimp only [suState, SU]
    simp only [List.append_nil, List.map_nil, List.sum_nil, sub_zero]
    rw [(List.nodup_reverse.mpr A.nodup_toList).sum_map_eq_sum_of_mem_iff (s := A) fun i => by simp]
    dsimp only [U, A]
    rw [hU_eq, Finset.sum_insert (by simp [huv.symm, hvA]), Finset.sum_insert huA]
    ring
  refine ⟨ls_end, List.Subset.trans e.1 hsub_end, hpf_end, hfin_eq ▸ hm_end, ?_, ?_, ?_⟩
  · have := e.2.2.1
    rw [Finset.length_toList, hA_card] at hlen_end
    omega
  · have he_sz := e.2.2.2.1
    rw [Finset.length_toList, hA_card] at hs_end
    have hmul : (k - 2) * (5 * k + 28) + 2 * (5 * k + 28) = k * (5 * k + 28) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have hquad : 5 * k + 9 + k * (5 * k + 28) ≤ 10 * k ^ 2 + 2 * (5 * k + 28) := by nlinarith
    omega
  · have := e.2.2.2.2
    omega

/-- Derive all base `k = 3` polynomials `SU (lopPrefixSet n 3 a)` for `2 ≤ a < n`. -/
private theorem lop_pcr_step1 (hn : 4 ≤ n)
    {ls₀ : List (MvPolynomial (Literal (OrderedPair n)) R)}
    (hpf₀ : PC.IsProof (lopNoBool n R) ls₀)
    (ht₀ : ∀ i j : Fin n, i ≠ j → embT (R := R) id i j ∈ ls₀) (hd₀ : PC.degree ls₀ ≤ 1) :
    ∃ ls₁, ls₀ ⊆ ls₁ ∧ PC.IsProof (lopNoBool n R) ls₁ ∧
      (∀ a : Fin n, 2 ≤ a.val → SU (R := R) (lopPrefixSet n 3 a) ∈ ls₁) ∧
      PC.size ls₁ ≤ PC.size ls₀ + 86 * (n - 2) ∧ PC.degree ls₁ ≤ 3 := by
  obtain ⟨ls₁, hsub₁, hpf₁, hm₁, _, hs₁, hd₁⟩ := extend_for_finRange_ge (m := 2) (l := 18) (c := 86)
    (d := 3) (by omega) (fun a ls => SU (R := R) (lopPrefixSet n 3 a) ∈ ls)
    (fun hsub h => hsub h) hpf₀ fun a ha2 ls hsub hpf _ => by
      set z0 : Fin n := ⟨0, by omega⟩
      set z1 : Fin n := ⟨1, by omega⟩
      obtain ⟨h01, h0a, h1a⟩ := lopThree_ne (by omega : 3 ≤ n) ha2
      obtain ⟨ls', hsub', hpf', hm', hlen', hs', hd'⟩ := extend_embS3 hpf id h01 h0a h1a
        (hsub (ht₀ z0 z1 h01)) (hsub (ht₀ z0 a h0a)) (hsub (ht₀ z1 a h1a))
        (embCyc_id_mem_lopNoBool h01 h1a h0a.symm) (embCyc_id_mem_lopNoBool h0a h1a.symm h01.symm)
      have hS3_eq : embS3 (R := R) id z0 z1 a = SU (lopPrefixSet n 3 a) := by
        dsimp only [z0, z1]
        rw [lopPrefixSet_three (by omega) a, SU, Finset.sum_insert (by simp [h01, h0a]),
          Finset.sum_pair h1a]
        simp only [nominU, Finset.erase_insert (by simp [h01, h0a] :
            (⟨0, by omega⟩ : Fin n) ∉ ({⟨1, by omega⟩, a} : Finset _)),
          erase_triple_mid h01 h1a, erase_triple_last h0a h1a,
          Finset.prod_pair h1a, Finset.prod_pair h0a, Finset.prod_pair h01, embS3]
        ring
      exact ⟨ls', hsub', hpf', hS3_eq ▸ hm', hlen'.le, hs', hd'⟩
  exact ⟨ls₁, hsub₁, hpf₁, hm₁, by rw [mul_comm] at hs₁; exact hs₁, by omega⟩

/-- Inductively derive `SU (lopPrefixSet n (m + 3) a)` along the subset DAG. -/
private theorem lop_pcr_step2
    {ls₀ ls₁ : List (MvPolynomial (Literal (OrderedPair n)) R)}
    (hsub₁ : ls₀ ⊆ ls₁) (hpf₁ : PC.IsProof (lopNoBool n R) ls₁)
    (ht₀ : ∀ i j : Fin n, i ≠ j → embT (R := R) id i j ∈ ls₀)
    (hS1 : ∀ a : Fin n, 2 ≤ a.val → SU (R := R) (lopPrefixSet n 3 a) ∈ ls₁)
    (hd₁ : PC.degree ls₁ ≤ 3) :
    ∀ m : ℕ, m + 3 ≤ n →
      ∃ ls₂, ls₁ ⊆ ls₂ ∧ PC.IsProof (lopNoBool n R) ls₂ ∧
        (∀ a : Fin n, m + 2 ≤ a.val → SU (R := R) (lopPrefixSet n (m + 3) a) ∈ ls₂) ∧
        PC.size ls₂ ≤ PC.size ls₁ +
          10 * (∑ k ∈ Finset.Ico 4 (m + 4), (n + 1 - k) * k ^ 2) ∧
        PC.degree ls₂ ≤ max 3 (m + 2) := by
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨ls₁, List.Subset.refl _, hpf₁, hS1, by simp, by omega⟩
  | succ m ihm =>
    intro hmn
    obtain ⟨ls_p, hsub_p, hpf_p, hSp, hs_p, hd_p⟩ := ihm (by omega)
    set k := m + 4
    obtain ⟨ls_n, hsub_n, hpf_n, hm_n, _, hs_n, hd_n⟩ := extend_for_finRange_ge (m := k - 1)
      (l := 5 + (k - 2) * (k + 10)) (c := 10 * k ^ 2) (d := k - 1) (by omega)
      (fun a ls => SU (R := R) (lopPrefixSet n k a) ∈ ls) (fun hsub h => hsub h) hpf_p
      fun a haK ls hsub hpf _ => extend_SU_step (k := k) (by omega) (by omega)
        haK hpf (fun i j hij => hsub (hsub_p (hsub₁ (ht₀ i j hij))))
        (hsub (hSp ⟨k - 2, by omega⟩ le_rfl)) (hsub (hSp a (Nat.le_of_succ_le haK)))
    refine ⟨ls_n, List.Subset.trans hsub_p hsub_n, hpf_n, fun a ha => hm_n a (by omega), ?_,
      by omega⟩
    rw [Finset.sum_Ico_succ_top (by omega : 4 ≤ k), mul_add]
    have hcomm : (n - (k - 1)) * (10 * k ^ 2) = 10 * ((n + 1 - k) * k ^ 2) := by
      rw [show n - (k - 1) = n + 1 - k by omega]
      ring
    omega

end LOPDAGRefutation

/-! ### Exact `PCR`/`PC` degree headlines and unsatisfiability -/

section LOPHeadlines

/-- **Exact `PCR.degree = n - 1` & polynomial size `≤ 3 * n ^ 4` (zero `boolAxiom`):**
for every `n ≥ 4` and every nontrivial commutative ring `R`, `CNF.lopCondensed n` has `PCR` degree
at least `n - 1` (even with all Boolean axioms), and admits an explicit zero-`boolAxiom` `PCR`
refutation achieving exact degree `n - 1` and monomial size at most `3 * n ^ 4`. -/
theorem CNF.lopCondensed_pcr_exact_deg_and_poly_size
    (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 4 ≤ n) :
    (∀ d, PC.RefutableInDegree ((CNF.lopCondensed n).toPCRPolys R) d → n - 1 ≤ d) ∧
    ∃ ls : List (MvPolynomial (Literal (OrderedPair n)) R),
      PC.IsProof ((CNF.lopCondensed n).map (fun c => c.toPCRPoly R) ++
        Finset.univ.toList.map (PCR.complementAxiom (R := R))) ls ∧
      (1 : MvPolynomial (Literal (OrderedPair n)) R) ∈ ls ∧
      PC.degree ls = n - 1 ∧ PC.size ls ≤ 3 * n ^ 4 := by
  refine ⟨fun d hd => CNF.lopCondensed_pcr_degree_ge R hn hd, ?_⟩
  change ∃ ls, PC.IsProof (lopNoBool n R) ls ∧ 1 ∈ ls ∧ PC.degree ls = n - 1 ∧
    PC.size ls ≤ 3 * n ^ 4
  -- Assemble the four phases: load `embT`, base `k = 3`, DAG induction, and final cancellation.
  obtain ⟨ls₀, hpf₀, ht₀, _, hs₀, hd₀⟩ :=
    extend_load_embT (F := lopNoBool n R) id (fun _ _ hij => embT_id_mem_lopNoBool hij)
  obtain ⟨ls₁, hsub₁, hpf₁, hS1, hs₁, hd₁⟩ := lop_pcr_step1 hn hpf₀ ht₀ hd₀
  obtain ⟨ls₂, _, hpf₂, hS₂, hs₂, hd₂⟩ := lop_pcr_step2 hsub₁ hpf₁ ht₀ hS1 hd₁ (n - 3) (by omega)
  have hUn : lopPrefixSet n (n - 3 + 3) ⟨n - 1, by omega⟩ = Finset.univ := by
    ext i
    simp only [mem_lopPrefixSet, Finset.mem_univ, iff_true, Fin.ext_iff]
    omega
  have hSn_list : SU (R := R) Finset.univ =
      1 - ((List.finRange n).map (nominU Finset.univ)).sum := by
    rw [SU, (List.nodup_finRange n).sum_map_eq_sum_of_mem_iff (s := Finset.univ) fun i => by simp]
  have hlast : n - 3 + 2 ≤ n - 1 := by omega
  obtain ⟨ls_f, _, hpf_f, h1_f, _, hs_f, hd_f⟩ := extend_cancel_sum (d := n - 1)
    (nominU (R := R) Finset.univ) nominU_univ_mem_lopNoBool
    (fun i => card_support_nominU_le Finset.univ i)
    (fun i => (totalDegree_nominU_le Finset.univ i).trans
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]))
    (List.finRange n) hpf₂
    (hSn_list ▸ (hUn ▸ hS₂ ⟨n - 1, by omega⟩ hlast))
  -- Match the exact degree `n - 1` and bound total monomial size by `3 * n ^ 4`.
  have hdeg_le : PC.degree ls_f ≤ n - 1 := by omega
  have hdeg_ge : n - 1 ≤ PC.degree ls_f :=
    CNF.lopCondensed_pcr_degree_ge R hn ⟨ls_f, hpf_f.mono lopNoBool_subset_toPCRPolys, h1_f, le_rfl⟩
  rw [List.length_finRange] at hs_f
  have hIco_hi : n - 3 + 4 = n + 1 := by omega
  rw [hIco_hi] at hs₂
  have hsum := sum_weighted_sq_le n
  have htot : 12 * (2 * n ^ 2 + 86 * (n - 2) + n * (n + 2)) +
      10 * (n * (n + 1) ^ 2 * (n + 2)) ≤ 12 * (3 * n ^ 4) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hsub : 4 + m - 2 = m + 2 := by omega
    rw [hsub]
    have hpoly : 12 * (2 * (4 + m) ^ 2 + 86 * (m + 2) + (4 + m) * (4 + m + 2)) +
        10 * ((4 + m) * (4 + m + 1) ^ 2 * (4 + m + 2)) +
        (26 * m ^ 4 + 376 * m ^ 3 + 1930 * m ^ 2 + 2972 * m + 480) =
        12 * (3 * (4 + m) ^ 4) := by ring
    omega
  exact ⟨ls_f, hpf_f, h1_f, le_antisymm hdeg_le hdeg_ge, by omega⟩

/-- **Single-variable `PC` exact degree `= n - 1` on `CNF.lopCondensed n`:** projecting the `PCR`
refutation via `PC.RefutableInDegree.of_pcr` settles exact single-variable `PC` degree `n - 1` on
`(CNF.lopCondensed n).toBoolPolys R ++ boolAxioms (OrderedPair n) R` for all `n ≥ 4`. -/
theorem CNF.lopCondensed_pc_exact_deg
    (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} (hn : 4 ≤ n) :
    (∀ d, PC.RefutableInDegree
      ((CNF.lopCondensed n).toBoolPolys R ++ boolAxioms (OrderedPair n) R) d → n - 1 ≤ d) ∧
    PC.RefutableInDegree
      ((CNF.lopCondensed n).toBoolPolys R ++ boolAxioms (OrderedPair n) R) (n - 1) := by
  refine ⟨fun d hd => CNF.lopCondensed_pc_degree_ge R hn hd, ?_⟩
  obtain ⟨_, ls, hpf, h1, hdeg, _⟩ := CNF.lopCondensed_pcr_exact_deg_and_poly_size R hn
  have hpcr : PC.RefutableInDegree ((CNF.lopCondensed n).toPCRPolys R) (n - 1) :=
    ⟨ls, hpf.mono lopNoBool_subset_toPCRPolys, h1, hdeg.le⟩
  have hcl_nodup : ∀ cl ∈ CNF.lopCondensed n, cl.Nodup := by
    intro cl hcl
    rcases mem_lopCondensed_iff.mp hcl with ⟨i, rfl⟩ | ⟨a, b, c, hab, hbc, rfl | rfl⟩
    · exact List.Nodup.of_map Prod.fst (lopNominClause_vars_nodup n i)
    · exact List.Nodup.of_map Prod.fst (lopCycClause_vars_nodup _ _ _)
    · exact List.Nodup.of_map Prod.fst (lopCycClause_vars_nodup _ _ _)
  exact PC.RefutableInDegree.of_pcr hcl_nodup hpcr

/-- `CNF.lopCondensed n` is unsatisfiable for all `n ≥ 4` (soundness corollary). -/
theorem CNF.not_satisfiable_lopCondensed {n : ℕ} (hn : 4 ≤ n) :
    ¬ (CNF.lopCondensed n).Satisfiable := by
  obtain ⟨_, ls, hpf, h1, _, _⟩ := CNF.lopCondensed_pcr_exact_deg_and_poly_size ℤ hn
  exact CNF.not_satisfiable_of_pcr (hpf.mono lopNoBool_subset_toPCRPolys) h1

end LOPHeadlines

end Cslib.Logic.PL
