/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Godsil–Gutman Theorem and Heilmann–Lieb Matching-Polynomial Root Bound

Matching-polynomial pillar of the Marcus–Spielman–Srivastava proof: the Godsil–Gutman expected
characteristic polynomial identity, the vertex-deletion recurrence, isomorphism invariance, and
the Heilmann–Lieb positivity bound above `2 √(d - 1)`.

## Main results

* `Cslib.Ramanujan.expected_charpoly_signedAdj_eq_matchingPoly`: Godsil–Gutman expected
  characteristic polynomial identity.
* `Cslib.Ramanujan.matchingPoly_eq_sub_sum`: vertex-deletion recurrence for `matchingPoly`.
* `Cslib.Ramanujan.matchingPoly_congr_iso`: isomorphism invariance of `matchingPoly`.
* `Cslib.Ramanujan.matchingPoly_pos_of_two_mul_sqrt_le`: strict positivity of `matchingPoly G`
  at all `x ≥ 2 √(d - 1)` for graphs of maximum degree at most `d`.

## References

* [C. D. Godsil and I. Gutman, *On the Theory of the Matching Polynomial*][GodsilGutman1981]
* [O. J. Heilmann and E. H. Lieb, *Theory of Monomer-Dimer Systems*][HeilmannLieb1972]
* [A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing Families I: Bipartite
  Ramanujan Graphs of All Degrees*][MarcusSpielmanSrivastava2015]
-/

namespace Cslib.Ramanujan

open Matrix Polynomial Finset
open scoped BigOperators

section GodsilGutman

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Extend an edge signing on `G.edgeFinset` by `false` outside `G.edgeFinset`. -/
private def extEdgeSign (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : {e : Sym2 V // e ∈ G.edgeFinset} → Bool) (e : Sym2 V) : Bool :=
  if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false

/-- A permutation `σ` is a graph-supported involution if `σ ∘ σ = id` and every moved vertex is
adjacent to its image. -/
private def IsGraphInvolution (G : SimpleGraph V) (σ : Equiv.Perm V) : Prop :=
  (∀ v, σ (σ v) = v) ∧ ∀ v, σ v ≠ v → G.Adj (σ v) v

private instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidablePred (IsGraphInvolution G) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Unordered `2`-cycles `{v, σ v}` of a permutation `σ`. -/
private def invMatchings (σ : Equiv.Perm V) : Finset (Sym2 V) :=
  σ.supportFinset.image fun v => s(v, σ v)

/-- Off-diagonal entries of `(signedAdjMatrix G s).charmatrix`. -/
private lemma signedAdjMatrix_charmatrix_apply_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sym2 V → Bool) {u v : V} (hne : u ≠ v) :
    (signedAdjMatrix G s).charmatrix u v =
      if G.Adj u v then Polynomial.C (if s s(u, v) then (1 : ℝ) else -1) else 0 := by
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, hne, ↓reduceIte, zero_sub, signedAdjMatrix,
    Matrix.of_apply]
  by_cases hadj : G.Adj u v
  · cases s s(u, v) <;> simp [hadj]
  · simp [hadj]

/-- Sign of an involution `σ : Equiv.Perm V` equals `(-1) ^ k` where `k` is the number of
unordered `2`-cycles `{v, σ v}` (`σ v ≠ v`). -/
private theorem sign_involution_eq_neg_one_pow (σ : Equiv.Perm V) (hinv : ∀ v, σ (σ v) = v) :
    (Equiv.Perm.sign σ : ℝ) = (-1 : ℝ) ^ (invMatchings σ).card ∧
      2 * (invMatchings σ).card = σ.supportFinset.card := by
  classical
  set n := σ.supportFinset.card
  induction h : n using Nat.strong_induction_on generalizing σ with
  | ind m ih =>
    by_cases hm : m = 0
    · subst hm
      have hσ1 : σ = 1 := Equiv.Perm.supportFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp h)
      subst hσ1
      simp [invMatchings]
    · obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < σ.supportFinset.card)
      have hv₀_ne : σ v₀ ≠ v₀ := Equiv.Perm.mem_supportFinset_iff.mp hv₀
      let u₀ := σ v₀
      let σ' : Equiv.Perm V := Equiv.swap v₀ u₀ * σ
      have hσ'_apply (v : V) : σ' v = if v = v₀ then v₀ else if v = u₀ then u₀ else σ v := by
        split_ifs with h1 h2
        · simp [σ', u₀, h1]
        · simp [σ', u₀, h2, hinv v₀]
        · exact Equiv.swap_apply_of_ne_of_ne
            (fun heq => h2 (σ.injective (heq.trans (hinv v₀).symm))) (σ.injective.ne h1)
      have hinv' (v : V) : σ' (σ' v) = v := by
        by_cases h1 : v = v₀
        · simp [hσ'_apply, h1]
        · by_cases h2 : v = u₀
          · simp [hσ'_apply, h2, u₀, hv₀_ne]
          · simp [hσ'_apply, h1, h2, show σ v ≠ v₀ from fun heq => h2 (by rw [← hinv v, heq]),
              show σ v ≠ u₀ from σ.injective.ne h1, hinv]
      have hsupp' : σ'.supportFinset = (σ.supportFinset.erase v₀).erase u₀ := by
        ext v
        simp only [Equiv.Perm.mem_supportFinset_iff, Finset.mem_erase, hσ'_apply]
        split_ifs <;> simp_all
      have hu₀_mem : u₀ ∈ σ.supportFinset.erase v₀ :=
        Finset.mem_erase.mpr ⟨hv₀_ne, Equiv.Perm.mem_supportFinset_iff.mpr (by
          rw [show σ u₀ = v₀ from hinv v₀]; exact hv₀_ne.symm)⟩
      have hcard' : σ'.supportFinset.card + 2 = m := by
        have hsm : σ.supportFinset.card = m := h
        rw [hsupp']
        finset_card
      obtain ⟨hsgn', h2c'⟩ := ih σ'.supportFinset.card (by omega) σ' hinv' rfl
      have hpairs_eq : invMatchings σ = insert s(v₀, u₀) (invMatchings σ') := by
        rw [invMatchings, show σ.supportFinset = insert v₀ (insert u₀ σ'.supportFinset) by
            rw [hsupp', Finset.insert_erase hu₀_mem, Finset.insert_erase hv₀],
          Finset.image_insert, Finset.image_insert, show σ u₀ = v₀ from hinv v₀,
          Sym2.eq_swap (a := u₀), Finset.insert_idem]
        congr 1
        refine Finset.image_congr fun v hv => ?_
        simp only [hsupp', Finset.mem_coe, Finset.mem_erase] at hv
        simp [hσ'_apply, hv.1, hv.2.1]
      have hnotmem : s(v₀, u₀) ∉ invMatchings σ' := fun hmem => by
        obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp hmem
        simp only [hsupp', Finset.mem_erase] at hv
        rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all
      have hcard_p : (invMatchings σ).card = (invMatchings σ').card + 1 := by
        rw [hpairs_eq, Finset.card_insert_of_notMem hnotmem]
      refine ⟨?_, by omega⟩
      rw [hcard_p, pow_succ]
      conv_lhs => rw [show σ = Equiv.swap v₀ u₀ * σ' by simp [σ', ← mul_assoc]]
      rw [map_mul, Equiv.Perm.sign_swap hv₀_ne.symm, Units.val_mul, Int.cast_mul, hsgn']
      simp [mul_comm]

/-- For a graph-supported involution `σ`, every edge signing gives the same Leibniz product
`X ^ (|V| - 2 |M|)`, so the sum over all `2 ^ |E|` edge signings is
`2 ^ |E| * X ^ (|V| - 2 |M|)`. -/
private theorem sum_charmatrix_prod_of_inv (G : SimpleGraph V) [DecidableRel G.Adj]
    {σ : Equiv.Perm V} (hσ : IsGraphInvolution G σ) :
    ∑ s : {e : Sym2 V // e ∈ G.edgeFinset} → Bool,
        ∏ v : V, (signedAdjMatrix G (extEdgeSign G s)).charmatrix (σ v) v =
      Polynomial.C ((2 : ℝ) ^ G.edgeFinset.card) *
        Polynomial.X ^ (Fintype.card V - 2 * (invMatchings σ).card) := by
  classical
  obtain ⟨hinv, hadj⟩ := hσ
  have hprod_eq (s : {e : Sym2 V // e ∈ G.edgeFinset} → Bool) :
      ∏ v : V, (signedAdjMatrix G (extEdgeSign G s)).charmatrix (σ v) v =
        Polynomial.X ^ (Fintype.card V - 2 * (invMatchings σ).card) := by
    have hfix : ∏ v ∈ σ.supportFinsetᶜ,
          (signedAdjMatrix G (extEdgeSign G s)).charmatrix (σ v) v =
        Polynomial.X ^ (Fintype.card V - 2 * (invMatchings σ).card) := by
      rw [Finset.prod_congr rfl fun v hv =>
          show (signedAdjMatrix G (extEdgeSign G s)).charmatrix (σ v) v = Polynomial.X by
            have hf : σ v = v := Equiv.Perm.notMem_supportFinset_iff.mp (Finset.mem_compl.mp hv)
            simp [hf, Matrix.charmatrix_apply_eq, signedAdjMatrix],
        Finset.prod_const, Finset.card_compl, ← (sign_involution_eq_neg_one_pow σ hinv).2]
    have hmov : ∏ v ∈ σ.supportFinset,
        (signedAdjMatrix G (extEdgeSign G s)).charmatrix (σ v) v = 1 := by
      rw [Finset.prod_congr rfl fun v hv =>
          let hne : σ v ≠ v := Equiv.Perm.mem_supportFinset_iff.mp hv
          (signedAdjMatrix_charmatrix_apply_ne G _ hne).trans (ite_eq_left (hadj v hne)),
        ← Finset.prod_fiberwise_of_maps_to (g := fun v => s(v, σ v)) (t := invMatchings σ)
          (fun _ hv => Finset.mem_image_of_mem _ hv)]
      refine Finset.prod_eq_one fun e he => ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      have hne_u : σ u ≠ u := Equiv.Perm.mem_supportFinset_iff.mp hu
      have hfib : σ.supportFinset.filter (fun v => s(v, σ v) = s(u, σ u)) = {u, σ u} := by
        ext v
        simp only [Finset.mem_filter, Equiv.Perm.mem_supportFinset_iff, Finset.mem_insert,
          Finset.mem_singleton, Sym2.eq_iff]
        refine ⟨fun ⟨_, h⟩ => h.imp (·.1) (·.1), ?_⟩
        rintro (rfl | rfl)
        · exact ⟨hne_u, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨by rw [hinv u]; exact hne_u.symm, Or.inr ⟨rfl, hinv u⟩⟩
      rw [hfib, Finset.prod_pair hne_u.symm, hinv u, Sym2.eq_swap]
      cases extEdgeSign G s s(u, σ u) <;> simp
    rw [← Finset.prod_mul_prod_compl σ.supportFinset, hmov, hfix, one_mul]
  simp_rw [hprod_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    nsmul_eq_mul, map_pow]
  simp [Polynomial.C_ofNat]

/-- For any permutation `σ` that is not a graph-supported involution, the sum of its Leibniz
characteristic-matrix products over all edge signings cancels to `0`. -/
private theorem sum_charmatrix_prod_eq_zero_of_not_inv (G : SimpleGraph V) [DecidableRel G.Adj]
    {σ : Equiv.Perm V} (hnot : ¬ IsGraphInvolution G σ) :
    ∑ s : {e : Sym2 V // e ∈ G.edgeFinset} → Bool,
        ∏ v : V, (signedAdjMatrix G (extEdgeSign G s)).charmatrix (σ v) v = 0 := by
  classical
  let E := {e : Sym2 V // e ∈ G.edgeFinset}
  by_cases hadj : ∀ v, σ v ≠ v → G.Adj (σ v) v
  · obtain ⟨v₀, hv₀⟩ : ∃ v, σ (σ v) ≠ v := by
      by_contra hall
      push Not at hall
      exact hnot ⟨hall, hadj⟩
    have hv₀_ne : σ v₀ ≠ v₀ := fun h => hv₀ (by rw [h, h])
    have hadj₀ : G.Adj (σ v₀) v₀ := hadj v₀ hv₀_ne
    let e₀ : E := ⟨s(σ v₀, v₀), G.mem_edgeFinset.mpr hadj₀⟩
    let flip : Equiv.Perm (E → Bool) :=
      let f (s : E → Bool) := Function.update s e₀ (! s e₀)
      have hf : Function.Involutive f := fun s =>
        funext fun e => by by_cases h : e = e₀ <;> simp [f, h]
      ⟨f, f, hf, hf⟩
    refine CharZero.eq_neg_self_iff.mp ?_
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv flip _ _ fun s => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
    have hfac₀ : (signedAdjMatrix G (extEdgeSign G (flip s))).charmatrix (σ v₀) v₀ =
        -((signedAdjMatrix G (extEdgeSign G s)).charmatrix (σ v₀) v₀) := by
      have hmem : s(σ v₀, v₀) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj₀
      rw [signedAdjMatrix_charmatrix_apply_ne G _ hv₀_ne,
        signedAdjMatrix_charmatrix_apply_ne G _ hv₀_ne, ite_eq_left hadj₀, ite_eq_left hadj₀]
      simp only [extEdgeSign, hmem, ↓reduceDIte, flip, Equiv.coe_fn_mk, e₀, Function.update_self]
      cases s ⟨s(σ v₀, v₀), hmem⟩ <;> simp
    have hrest (v : V) (hv : v ∈ Finset.univ.erase v₀) :
        (signedAdjMatrix G (extEdgeSign G (flip s))).charmatrix (σ v) v =
        (signedAdjMatrix G (extEdgeSign G s)).charmatrix (σ v) v := by
      by_cases hfix : σ v = v
      · simp [hfix, Matrix.charmatrix_apply_eq, signedAdjMatrix]
      · rw [signedAdjMatrix_charmatrix_apply_ne G _ hfix,
          signedAdjMatrix_charmatrix_apply_ne G _ hfix]
        by_cases ha : G.Adj (σ v) v
        · have hmem : s(σ v, v) ∈ G.edgeFinset := G.mem_edgeFinset.mpr ha
          have hne_e : (⟨s(σ v, v), hmem⟩ : E) ≠ e₀ := fun heq =>
            (Sym2.eq_iff.mp (congrArg Subtype.val heq)).elim
              (fun h => (Finset.mem_erase.mp hv).1 h.2) (fun h => hv₀ (h.2 ▸ h.1))
          simp [ha, extEdgeSign, hmem, flip, Function.update_of_ne hne_e]
        · simp [ha]
    rw [hfac₀, Finset.prod_congr rfl hrest, neg_mul, neg_neg]
  · push Not at hadj
    obtain ⟨v₀, hv₀_ne, hna⟩ := hadj
    exact Finset.sum_eq_zero fun _ _ => Finset.prod_eq_zero (Finset.mem_univ v₀)
      (by rw [signedAdjMatrix_charmatrix_apply_ne G _ hv₀_ne, ite_eq_right hna])

/-- In a matching `M ∈ matchingsFinset G`, each vertex `v` is incident to at most one edge. -/
private lemma eq_of_mem_matchingsFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : M ∈ matchingsFinset G) {v u₁ u₂ : V}
    (h1 : s(v, u₁) ∈ M) (h2 : s(v, u₂) ∈ M) : u₁ = u₂ := by
  by_contra hne
  exact ((mem_matchingsFinset G).mp hM).2 _ h1 _ h2
    (fun heq => (Sym2.eq_iff.mp heq).elim (fun h => hne h.2) (fun h => hne (h.2.trans h.1)))
    v ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

/-- Canonical bijection between graph-supported involutions of `V` and matchings in
`matchingsFinset G`, transporting any matching-dependent sum. -/
private theorem sum_graphInvolution_eq_sum_matchingsFinset {α : Type*} [AddCommMonoid α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : Finset (Sym2 V) → α) :
    ∑ σ ∈ Finset.univ.filter (IsGraphInvolution G), g (invMatchings σ) =
      ∑ M ∈ matchingsFinset G, g M := by
  classical
  let mkFun (M : Finset (Sym2 V)) (v : V) : V :=
    if h : ∃ u : V, s(v, u) ∈ M then h.choose else v
  have hmk_edge {M} (hM : M ∈ matchingsFinset G) {v u} (hvu : s(v, u) ∈ M) : mkFun M v = u := by
    have hex : ∃ w, s(v, w) ∈ M := ⟨u, hvu⟩
    simpa only [mkFun, hex, ↓reduceDIte] using eq_of_mem_matchingsFinset hM hex.choose_spec hvu
  have hmk_ne {M} (hM : M ∈ matchingsFinset G) {v} (hne : mkFun M v ≠ v) : s(v, mkFun M v) ∈ M :=
    if hex : ∃ u, s(v, u) ∈ M then let ⟨_, hu⟩ := hex; hmk_edge hM hu ▸ hu
    else absurd (by simp [mkFun, hex]) hne
  have hmk_inv {M} (hM : M ∈ matchingsFinset G) (v : V) : mkFun M (mkFun M v) = v := by
    by_cases hex : ∃ u, s(v, u) ∈ M
    · obtain ⟨_, hu⟩ := hex
      rw [hmk_edge hM hu]
      exact hmk_edge hM (Sym2.eq_swap ▸ hu)
    · simp [mkFun, hex]
  have htoMatch_mem {σ : Equiv.Perm V} (hσ : IsGraphInvolution G σ) :
      invMatchings σ ∈ matchingsFinset G := by
    obtain ⟨hinv, hadj⟩ := hσ
    rw [mem_matchingsFinset]
    refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne v ⟨hv1, hv2⟩ => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
      exact G.mem_edgeFinset.mpr
        ((G.adj_comm _ _).mp (hadj v (Equiv.Perm.mem_supportFinset_iff.mp hv)))
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he₁
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he₂
      rcases Sym2.mem_iff.mp hv1 with rfl | rfl <;> rcases Sym2.mem_iff.mp hv2 with h | h
      · exact hne (by rw [h])
      · exact hne (by rw [h, hinv b, Sym2.eq_swap])
      · exact hne (by rw [← h, hinv a, Sym2.eq_swap])
      · exact hne (by rw [show a = b by rw [← hinv a, h, hinv b]])
  let ofMatch (M : Finset (Sym2 V)) : Equiv.Perm V :=
    if hM : M ∈ matchingsFinset G then
      { toFun := mkFun M, invFun := mkFun M, left_inv := hmk_inv hM, right_inv := hmk_inv hM }
    else 1
  refine Finset.sum_nbij' invMatchings ofMatch
    (fun _ hσ => htoMatch_mem (Finset.mem_filter.mp hσ).2) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro M hM
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v => by simp [ofMatch, hM, hmk_inv hM],
      fun v hne => ?_⟩
    simp only [ofMatch, hM, ↓reduceDIte, Equiv.coe_fn_mk] at hne ⊢
    exact (G.adj_comm _ _).mp (G.mem_edgeFinset.mp (((mem_matchingsFinset G).mp hM).1
      (hmk_ne hM hne)))
  · intro σ hσ
    have hval := (Finset.mem_filter.mp hσ).2
    have hmem := htoMatch_mem hval
    ext v
    simp only [ofMatch, hmem, ↓reduceDIte, Equiv.coe_fn_mk]
    by_cases hv : σ v = v
    · have hno : ¬ ∃ u, s(v, u) ∈ invMatchings σ := fun ⟨_, hu⟩ => by
        obtain ⟨w, hw, hsym⟩ := Finset.mem_image.mp hu
        rcases Sym2.eq_iff.mp hsym with ⟨rfl, _⟩ | ⟨_, h2⟩
        · exact Equiv.Perm.mem_supportFinset_iff.mp hw hv
        · exact Equiv.Perm.mem_supportFinset_iff.mp hw (by rw [← h2, hval.1 w] at hv; exact hv.symm)
      simp [mkFun, hno, hv]
    · exact hmk_edge hmem
        (Finset.mem_image.mpr ⟨v, Equiv.Perm.mem_supportFinset_iff.mpr hv, rfl⟩)
  · intro M hM
    ext e
    induction e using Sym2.ind with | _ a b =>
    simp only [invMatchings, Finset.mem_image, Equiv.Perm.mem_supportFinset_iff, ofMatch, hM,
      ↓reduceDIte, Equiv.coe_fn_mk]
    refine ⟨fun ⟨_, hne, heq⟩ => heq ▸ hmk_ne hM hne, fun he => ?_⟩
    have hne : a ≠ b := G.ne_of_adj (G.mem_edgeFinset.mp (((mem_matchingsFinset G).mp hM).1 he))
    exact ⟨a, by rw [hmk_edge hM he]; exact hne.symm, by rw [hmk_edge hM he]⟩

/-- **Godsil–Gutman theorem** [Godsil and Gutman][GodsilGutman1981]:
the uniform expectation of `(signedAdjMatrix G s).charpoly` over all edge signings
`s : G.edgeFinset → Bool` equals `matchingPoly G`. -/
public theorem expected_charpoly_signedAdj_eq_matchingPoly (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Polynomial.C ((1 / 2 : ℝ) ^ G.edgeFinset.card) *
      ∑ s : {e : Sym2 V // e ∈ G.edgeFinset} → Bool,
        (signedAdjMatrix G (fun e => if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false)).charpoly =
      matchingPoly G := by
  classical
  have hexpand : ∑ s : {e : Sym2 V // e ∈ G.edgeFinset} → Bool,
        (signedAdjMatrix G (extEdgeSign G s)).charpoly =
      ∑ σ : Equiv.Perm V, Polynomial.C (Equiv.Perm.sign σ : ℝ) *
        ∑ s : {e : Sym2 V // e ∈ G.edgeFinset} → Bool,
          ∏ v : V, (signedAdjMatrix G (extEdgeSign G s)).charmatrix (σ v) v := by
    simp_rw [Matrix.charpoly, Matrix.det_apply, Units.smul_def, zsmul_eq_mul,
      ← map_intCast (Polynomial.C (R := ℝ))]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
  have hzero : ∑ σ ∈ Finset.univ.filter (fun σ => ¬ IsGraphInvolution G σ),
      Polynomial.C (Equiv.Perm.sign σ : ℝ) *
        ∑ s : {e : Sym2 V // e ∈ G.edgeFinset} → Bool,
          ∏ v : V, (signedAdjMatrix G (extEdgeSign G s)).charmatrix (σ v) v = 0 :=
    Finset.sum_eq_zero fun _ hσ => by
      rw [sum_charmatrix_prod_eq_zero_of_not_inv G (Finset.mem_filter.mp hσ).2, mul_zero]
  change Polynomial.C _ * (∑ s, (signedAdjMatrix G (extEdgeSign G s)).charpoly) = _
  rw [hexpand, ← Finset.sum_filter_add_sum_filter_not Finset.univ (IsGraphInvolution G), hzero,
    add_zero, Finset.mul_sum]
  change _ = ∑ M ∈ matchingsFinset G, _
  rw [← sum_graphInvolution_eq_sum_matchingsFinset G
    (fun M => ((-1 : ℝ) ^ M.card) • Polynomial.X ^ (Fintype.card V - 2 * M.card))]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hval := (Finset.mem_filter.mp hσ).2
  rw [sum_charmatrix_prod_of_inv G hval, (sign_involution_eq_neg_one_pow σ hval.1).1,
    ← mul_assoc, mul_comm (Polynomial.C ((1 / 2 : ℝ) ^ G.edgeFinset.card)), mul_assoc,
    ← mul_assoc (Polynomial.C ((1 / 2 : ℝ) ^ G.edgeFinset.card)), ← map_mul, ← mul_pow,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, map_one, one_mul, Polynomial.C_mul']

end GodsilGutman

section HeilmannLieb

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {w : V // w ≠ v} = Fintype.card V - 1 := by
  rw [Fintype.card_subtype, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]

/-- Bijection between matchings of an induced subgraph `G.induce S` and matchings of `G` whose
edges all have both endpoints in `S`. -/
private theorem sum_matchingsFinset_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)]
    {α : Type*} [AddCommMonoid α] (g : Finset (Sym2 V) → α) :
    ∑ M ∈ (matchingsFinset G).filter (fun M => ∀ e ∈ M, ∀ w ∈ e, w ∈ S), g M =
      ∑ M ∈ matchingsFinset (G.induce S), g (M.image (Sym2.map Subtype.val)) := by
  classical
  let emb : S ↪ V := Function.Embedding.subtype _
  refine (Finset.sum_bij (fun M _ => M.image (Sym2.map emb))
    (fun M hM => Finset.mem_filter.mpr
      ⟨image_map_mem_matchingsFinset emb emb.injective (fun h => h) hM, fun e he w hw => by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨w', _, rfl⟩ := Sym2.mem_map.mp hw
        exact w'.property⟩)
    (fun _ _ _ _ heq => Finset.image_injective (Sym2.map.injective emb.injective) heq)
    ?_ (fun _ _ => rfl)).symm
  intro M hM
  obtain ⟨hM_m, hinS⟩ := Finset.mem_filter.mp hM
  obtain ⟨hsub, hdisj⟩ := (mem_matchingsFinset G).mp hM_m
  let M' := (G.induce S).edgeFinset.filter fun e' => Sym2.map emb e' ∈ M
  refine ⟨M', (mem_matchingsFinset _).mpr ⟨Finset.filter_subset _ _,
    fun e₁' h1 e₂' h2 hne w ⟨hw1, hw2⟩ =>
      hdisj _ (Finset.mem_filter.mp h1).2 _ (Finset.mem_filter.mp h2).2
        (fun h => hne (Sym2.map.injective emb.injective h)) (emb w)
        ⟨Sym2.mem_map.mpr ⟨w, hw1, rfl⟩, Sym2.mem_map.mpr ⟨w, hw2, rfl⟩⟩⟩, ?_⟩
  ext e
  induction e using Sym2.ind with | _ a b =>
  simp only [Finset.mem_image, M', Finset.mem_filter]
  refine ⟨fun ⟨_, ⟨_, hm⟩, heq⟩ => heq ▸ hm, fun heM =>
    ⟨s(⟨a, hinS _ heM _ (Sym2.mem_mk_left _ _)⟩, ⟨b, hinS _ heM _ (Sym2.mem_mk_right _ _)⟩),
      ⟨SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeFinset.mp (hsub heM)), heM⟩, rfl⟩⟩

/-- Vertex-deletion recurrence for the matching polynomial:
`μ_G(X) = X * μ_{G - v}(X) - ∑_{u ~ v} μ_{G - v - u}(X)`. -/
public theorem matchingPoly_eq_sub_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    matchingPoly G =
      Polynomial.X * matchingPoly (G.induce {w : V | w ≠ v}) -
      ∑ u ∈ G.neighborFinset v, matchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u}) := by
  classical
  let S₁ : Set V := {w : V | w ≠ v}
  let M_avoid := (matchingsFinset G).filter fun M => ∀ e ∈ M, ∀ w ∈ e, w ∈ S₁
  let M_hit (u : V) := (matchingsFinset G).filter fun M => s(v, u) ∈ M
  have hpart : matchingsFinset G = M_avoid ∪ (G.neighborFinset v).biUnion M_hit := by
    ext M
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, M_avoid, M_hit, S₁,
      Set.mem_ofPred_eq]
    refine ⟨fun hM => ?_, fun h => h.elim (·.1) (fun ⟨_, _, hM, _⟩ => hM)⟩
    by_cases hav : ∀ e ∈ M, ∀ w ∈ e, w ≠ v
    · exact Or.inl ⟨hM, hav⟩
    · push Not at hav
      obtain ⟨e, heM, _, hwe, rfl⟩ := hav
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hwe
      exact Or.inr ⟨u, (SimpleGraph.mem_neighborFinset G _ _).mpr
        (G.mem_edgeFinset.mp (((mem_matchingsFinset G).mp hM).1 heM)), hM, heM⟩
  have hdisj_top : Disjoint M_avoid ((G.neighborFinset v).biUnion M_hit) :=
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      let ⟨u, _, hMu⟩ := Finset.mem_biUnion.mp h2
      (Finset.mem_filter.mp h1).2 s(v, u) (Finset.mem_filter.mp hMu).2 v (Sym2.mem_mk_left v u) rfl
  have hdisj_u : (G.neighborFinset v : Set V).PairwiseDisjoint M_hit := fun _ _ _ _ hne =>
    Finset.disjoint_left.mpr fun _ h1 h2 => hne <| eq_of_mem_matchingsFinset
      (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  rw [matchingPoly, show G.edgeFinset.powerset.filter _ = matchingsFinset G from rfl, hpart,
    Finset.sum_union hdisj_top, Finset.sum_biUnion hdisj_u, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  congr 1
  · rw [show M_avoid = (matchingsFinset G).filter _ from rfl, sum_matchingsFinset_induce G S₁,
      matchingPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M hM => ?_
    have hcard_sub : Fintype.card S₁ = Fintype.card V - 1 := card_subtype_ne v
    have h2le : 2 * M.card ≤ Fintype.card S₁ := two_mul_card_le_of_mem_matchingsFinset hM
    have hv_pos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    rw [Finset.card_image_of_injective M (Sym2.map.injective Subtype.val_injective), mul_smul_comm,
      ← pow_succ' Polynomial.X,
      show Fintype.card V - 2 * M.card = Fintype.card S₁ - 2 * M.card + 1 by omega]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    let S₂ : Set V := {w : V | w ≠ v ∧ w ≠ u}
    let M_sub := (matchingsFinset G).filter fun M => ∀ e ∈ M, ∀ w ∈ e, w ∈ S₂
    have hnot {M} (hM : M ∈ M_sub) : s(v, u) ∉ M := fun h =>
      ((Finset.mem_filter.mp hM).2 s(v, u) h v (Sym2.mem_mk_left _ _)).1 rfl
    trans ∑ M ∈ M_sub,
        ((-1 : ℝ) ^ (M.card + 1)) • Polynomial.X ^ (Fintype.card V - 2 * (M.card + 1))
    · refine (Finset.sum_nbij' (insert s(v, u)) (·.erase s(v, u)) ?_ ?_
        (fun _ hM => Finset.erase_insert (hnot hM))
        (fun _ hM => Finset.insert_erase (Finset.mem_filter.mp hM).2)
        (fun _ hM => by rw [Finset.card_insert_of_notMem (hnot hM)])).symm
      · intro M hM
        obtain ⟨hsub, hdisj⟩ := (mem_matchingsFinset G).mp (Finset.mem_filter.mp hM).1
        have hav := (Finset.mem_filter.mp hM).2
        refine Finset.mem_filter.mpr ⟨(mem_matchingsFinset G).mpr
          ⟨Finset.insert_subset (G.mem_edgeFinset.mpr huv) hsub, fun e₁ h1 e₂ h2 hne w hw => ?_⟩,
          Finset.mem_insert_self _ _⟩
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
        rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact hne rfl
        · exact (Sym2.mem_iff.mp hw.1).elim (hav _ h2' _ hw.2).1 (hav _ h2' _ hw.2).2
        · exact (Sym2.mem_iff.mp hw.2).elim (hav _ h1' _ hw.1).1 (hav _ h1' _ hw.1).2
        · exact hdisj _ h1' _ h2' hne w hw
      · intro M hM
        obtain ⟨hsub, hdisj⟩ := (mem_matchingsFinset G).mp (Finset.mem_filter.mp hM).1
        have hvu_in := (Finset.mem_filter.mp hM).2
        refine Finset.mem_filter.mpr ⟨(mem_matchingsFinset G).mpr
          ⟨(Finset.erase_subset _ _).trans hsub, fun _ h1 _ h2 =>
            hdisj _ (Finset.mem_of_mem_erase h1) _ (Finset.mem_of_mem_erase h2)⟩,
          fun _ he _ hw =>
            let ⟨hne, heM⟩ := Finset.mem_erase.mp he
            ⟨fun hv => hdisj _ heM _ hvu_in hne v ⟨hv ▸ hw, Sym2.mem_mk_left _ _⟩,
             fun hu' => hdisj _ heM _ hvu_in hne u ⟨hu' ▸ hw, Sym2.mem_mk_right _ _⟩⟩⟩
    · rw [show M_sub = (matchingsFinset G).filter _ from rfl, sum_matchingsFinset_induce G S₂,
        matchingPoly, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun M _ => ?_
      have hcard_sub : Fintype.card S₂ = Fintype.card V - 2 := by
        have := Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, Finset.mem_univ u⟩
        rw [Fintype.card_subtype, show Finset.univ.filter (· ∈ S₂) = (Finset.univ.erase v).erase u
          from Finset.ext fun _ => by simp [S₂, and_comm], ← Finset.card_univ]
        finset_card
      rw [Finset.card_image_of_injective M (Sym2.map.injective Subtype.val_injective), pow_succ,
        mul_neg_one, neg_smul,
        show Fintype.card V - 2 * (M.card + 1) = Fintype.card S₂ - 2 * M.card by omega]

/-- Isomorphic finite simple graphs have the same matching polynomial. -/
public theorem matchingPoly_congr_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    matchingPoly G₁ = matchingPoly G₂ := by
  simp only [matchingPoly]
  change ∑ M ∈ matchingsFinset G₁, _ = ∑ M ∈ matchingsFinset G₂, _
  refine Finset.sum_nbij' (·.image (Sym2.map e)) (·.image (Sym2.map e.symm))
    (fun _ hM => image_map_mem_matchingsFinset e e.injective (fun h => e.map_rel_iff.mpr h) hM)
    (fun _ hM => image_map_mem_matchingsFinset e.symm e.symm.injective
      (fun h => e.symm.map_rel_iff.mpr h) hM)
    (fun M _ => by
      rw [Finset.image_image, ← Sym2.map_comp]
      simp [Function.comp_def])
    (fun M _ => by
      rw [Finset.image_image, ← Sym2.map_comp]
      simp [Function.comp_def])
    (fun M _ => by
      rw [Finset.card_image_of_injective M (Sym2.map.injective e.injective),
        Fintype.card_congr e.toEquiv])

/-- Inductive core of the Heilmann–Lieb matching-polynomial root bound
[Heilmann and Lieb][HeilmannLieb1972]: for `2 ≤ d` and `x ≥ 2 √(d - 1)`,
every graph `G` of max degree `≤ d` satisfies `0 < μ_G(x)`, and for every vertex `v` of degree
`≤ d - 1`, `√(d - 1) * μ_{G - v}(x) < μ_G(x)`. -/
private theorem heilmannLieb_ind {d : ℕ} (hd2 : 2 ≤ d) {x : ℝ}
    (hx : 2 * Real.sqrt ((d : ℝ) - 1) ≤ x) :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n → (∀ v : V, G.degree v ≤ d) →
      0 < (matchingPoly G).eval x ∧
      (∀ v : V, G.degree v ≤ d - 1 →
        Real.sqrt ((d : ℝ) - 1) * (matchingPoly (G.induce {w : V | w ≠ v})).eval x <
          (matchingPoly G).eval x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    intro V _ _ G _ hcard hdeg
    set α := Real.sqrt ((d : ℝ) - 1)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (by cast_linarith)
    have hα_sq : α * α = (d : ℝ) - 1 := Real.mul_self_sqrt (by cast_linarith)
    have hstep (v : V) (c : ℝ) (hc : c ≤ x - (G.degree v : ℝ) / α) (hcx : c < x) :
        c * (matchingPoly (G.induce {w : V | w ≠ v})).eval x < (matchingPoly G).eval x := by
      let S₁ : Set V := {w : V | w ≠ v}
      let G₁ := G.induce S₁
      have hcard₁_lt : Fintype.card S₁ < m :=
        (card_subtype_ne v).trans_lt (hcard ▸ Nat.sub_lt (Fintype.card_pos_iff.mpr ⟨v⟩) Nat.one_pos)
      have hdeg_ind (w : S₁) : G₁.degree w = (G.neighborFinset w.val ∩ S₁.toFinset).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map,
          SimpleGraph.map_neighborFinset_induce]
      have hdeg₁ (w : S₁) : G₁.degree w ≤ d :=
        hdeg_ind w ▸ (Finset.card_le_card Finset.inter_subset_left).trans
          (SimpleGraph.card_neighborFinset_eq_degree G w.val ▸ hdeg w.val)
      obtain ⟨hpos₁, hratio₁⟩ := ih (Fintype.card S₁) hcard₁_lt G₁ rfl hdeg₁
      have hrec : (matchingPoly G).eval x = x * (matchingPoly G₁).eval x -
          ∑ u ∈ G.neighborFinset v, (matchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u})).eval x := by
        rw [matchingPoly_eq_sub_sum G v, Polynomial.eval_sub, Polynomial.eval_mul,
          Polynomial.eval_X]
        exact congrArg _ (map_sum (Polynomial.evalRingHom x) _ _)
      have hterm (u : V) (hu : u ∈ G.neighborFinset v) :
          (matchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u})).eval x <
            (1 / α) * (matchingPoly G₁).eval x := by
        have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
        let u₁ : S₁ := ⟨u, (G.ne_of_adj huv).symm⟩
        have hu₁_deg : G₁.degree u₁ ≤ d - 1 :=
          Nat.le_sub_one_of_lt ((by
            rw [hdeg_ind, ← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.inter_subset_left, fun heq =>
                (Set.mem_toFinset.mp (Finset.mem_inter.mp (heq.symm ▸
                  (SimpleGraph.mem_neighborFinset G u v).mpr huv.symm :
                  v ∈ G.neighborFinset u ∩ S₁.toFinset)).2) rfl⟩) :
            G₁.degree u₁ < G.degree u).trans_le (hdeg u))
        let eIso : G.induce {w : V | w ≠ v ∧ w ≠ u} ≃g G₁.induce {w₁ : S₁ | w₁ ≠ u₁} :=
          { toFun := fun w =>
              ⟨⟨w.val, w.property.1⟩, fun h => w.property.2 (congrArg Subtype.val h)⟩
            invFun := fun w => ⟨w.val.val, w.val.property, fun h => w.property (Subtype.ext h)⟩
            left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_rel_iff' := Iff.rfl }
        rw [matchingPoly_congr_iso eIso, one_div, inv_mul_eq_div, lt_div_iff₀ hα_pos, mul_comm]
        exact hratio₁ u₁ hu₁_deg
      by_cases hne : (G.neighborFinset v).Nonempty
      · have hsum_lt : ∑ u ∈ G.neighborFinset v,
              (matchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u})).eval x <
            ((G.degree v : ℝ) / α) * (matchingPoly G₁).eval x :=
          (Finset.sum_lt_sum_of_nonempty hne hterm).trans_eq <| by
            rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
            ring
        linarith [mul_le_mul_of_nonneg_right hc hpos₁.le]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, sub_zero] at hrec
        exact hrec ▸ mul_lt_mul_of_pos_right hcx hpos₁
    refine ⟨?_, fun v hv => ?_⟩
    · by_cases hempty : IsEmpty V
      · have he : G.edgeFinset = ∅ := Finset.eq_empty_of_isEmpty _
        simp [matchingPoly, he, Fintype.card_eq_zero]
      · obtain ⟨v₀⟩ := not_isEmpty_iff.mp hempty
        have hd_le : (G.degree v₀ : ℝ) / α ≤ 2 * α := by
          rw [div_le_iff₀ hα_pos, mul_assoc, hα_sq]
          have := hdeg v₀
          cast_linarith
        simpa using hstep v₀ 0 (by linarith) (by linarith)
    · have hv_le : (G.degree v : ℝ) / α ≤ α := by
        rw [div_le_iff₀ hα_pos, hα_sq]
        have : G.degree v + 1 ≤ d := by omega
        cast_linarith
      exact hstep v α (by linarith) (by linarith)

/-- **Strict Heilmann–Lieb matching-polynomial root bound**
[Heilmann and Lieb][HeilmannLieb1972]: for every `2 ≤ d`, every finite simple graph
`G` of maximum degree at most `d`, and every `x ≥ 2 √(d - 1)`, `(matchingPoly G).eval x > 0`. -/
public theorem matchingPoly_pos_of_two_mul_sqrt_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) {x : ℝ} (hx : 2 * Real.sqrt ((d : ℝ) - 1) ≤ x) :
    0 < (matchingPoly G).eval x :=
  (heilmannLieb_ind hd2 hx (Fintype.card V) G rfl hdeg).1

end HeilmannLieb

end Cslib.Ramanujan
