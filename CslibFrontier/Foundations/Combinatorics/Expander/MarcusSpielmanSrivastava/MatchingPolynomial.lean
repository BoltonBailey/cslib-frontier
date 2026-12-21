/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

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
  simp only [Matrix.charmatrix_apply_ne _ _ _ hne, signedAdjMatrix, Matrix.of_apply]
  split_ifs <;> simp

/-- Sign of an involution `σ : Equiv.Perm V` equals `(-1) ^ k` where `k` is the number of
unordered `2`-cycles `{v, σ v}` (`σ v ≠ v`). -/
private theorem sign_involution_eq_neg_one_pow (σ : Equiv.Perm V) (hinv : ∀ v, σ (σ v) = v) :
    (Equiv.Perm.sign σ : ℝ) = (-1 : ℝ) ^ (invMatchings σ).card ∧
      2 * (invMatchings σ).card = σ.supportFinset.card := by
  induction h : σ.supportFinset.card using Nat.strong_induction_on generalizing σ with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain rfl := Equiv.Perm.supportFinset_eq_empty_iff.mp (Finset.card_eq_zero.mp h)
      simp [invMatchings]
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (h.symm ▸ hm)
    have hv₀_ne : σ v₀ ≠ v₀ := Equiv.Perm.mem_supportFinset_iff.mp hv₀
    let u₀ := σ v₀
    let σ' : Equiv.Perm V := Equiv.swap v₀ u₀ * σ
    have hσ'_apply (v : V) : σ' v = if v = v₀ then v₀ else if v = u₀ then u₀ else σ v := by
      simp only [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_def]
      grind
    have hsupp' : σ'.supportFinset = (σ.supportFinset.erase v₀).erase u₀ := Finset.ext fun v => by
      simp only [Equiv.Perm.mem_supportFinset_iff, Finset.mem_erase, hσ'_apply]
      grind
    have hu₀_mem : u₀ ∈ σ.supportFinset.erase v₀ :=
      Finset.mem_erase.mpr ⟨hv₀_ne, Equiv.Perm.mem_supportFinset_iff.mpr (by grind)⟩
    have hcard' : σ'.supportFinset.card + 2 = m := by
      linarith [Finset.card_erase_add_one hu₀_mem, Finset.card_erase_add_one hv₀,
        congrArg Finset.card hsupp']
    obtain ⟨hsgn', h2c'⟩ := ih σ'.supportFinset.card (by omega) σ' (fun v => by grind) rfl
    have hpairs_eq : invMatchings σ = insert s(v₀, u₀) (invMatchings σ') := by
      rw [invMatchings, ← Finset.insert_erase hv₀, ← Finset.insert_erase hu₀_mem, ← hsupp',
        Finset.image_insert, Finset.image_insert, hinv v₀, Sym2.eq_swap (a := u₀),
        Finset.insert_idem]
      exact congrArg _ (Finset.image_congr fun v hv => by
        have ⟨h1, h2⟩ := Finset.mem_erase.mp (hsupp' ▸ Finset.mem_coe.mp hv)
        simp [hσ'_apply, h1, (Finset.mem_erase.mp h2).left])
    rw [hpairs_eq, Finset.card_insert_of_notMem (by
      simp only [invMatchings, Finset.mem_image, hsupp', Finset.mem_erase, Sym2.eq_iff]
      grind), pow_succ, ← hsgn']
    exact ⟨by simp [σ', u₀, Equiv.Perm.sign_swap hv₀_ne.symm], by omega⟩

/-- For a graph-supported involution `σ`, every edge signing gives the same Leibniz product
`X ^ (|V| - 2 |M|)`, so the sum over all `2 ^ |E|` edge signings is
`2 ^ |E| * X ^ (|V| - 2 |M|)`. -/
private theorem sum_charmatrix_prod_of_inv (G : SimpleGraph V) [DecidableRel G.Adj]
    {σ : Equiv.Perm V} (hσ : IsGraphInvolution G σ) :
    ∑ s : {e : Sym2 V // e ∈ G.edgeFinset} → Bool,
        ∏ v : V, (signedAdjMatrix G (extEdgeSign G s)).charmatrix (σ v) v =
      Polynomial.C ((2 : ℝ) ^ G.edgeFinset.card) *
        Polynomial.X ^ (Fintype.card V - 2 * (invMatchings σ).card) := by
  obtain ⟨hinv, hadj⟩ := hσ
  suffices ∀ s : {e : Sym2 V // e ∈ G.edgeFinset} → Bool,
      ∏ v : V, (signedAdjMatrix G (extEdgeSign G s)).charmatrix (σ v) v =
        Polynomial.X ^ (Fintype.card V - 2 * (invMatchings σ).card) by
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, map_pow, Polynomial.C_ofNat]
  intro s
  rw [← Finset.prod_mul_prod_compl σ.supportFinset,
    show ∏ v ∈ σ.supportFinset,
        (signedAdjMatrix G (extEdgeSign G s)).charmatrix (σ v) v = 1 by
      rw [Finset.prod_congr rfl fun v hv =>
          let hne := Equiv.Perm.mem_supportFinset_iff.mp hv
          (signedAdjMatrix_charmatrix_apply_ne G _ hne).trans (ite_eq_left (hadj v hne)),
        ← Finset.prod_fiberwise_of_maps_to (g := fun v => s(v, σ v)) (t := invMatchings σ)
          (fun _ => Finset.mem_image_of_mem _)]
      refine Finset.prod_eq_one fun e he => ?_
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp he
      have hne_u := Equiv.Perm.mem_supportFinset_iff.mp hu
      rw [show σ.supportFinset.filter (fun v => s(v, σ v) = s(u, σ u)) = {u, σ u} from
          Finset.ext fun v => by
            simp only [Finset.mem_filter, Equiv.Perm.mem_supportFinset_iff, Finset.mem_insert,
              Finset.mem_singleton, Sym2.eq_iff]
            grind,
        Finset.prod_pair hne_u.symm, hinv u, Sym2.eq_swap]
      cases extEdgeSign G s s(u, σ u) <;> simp,
    one_mul, Finset.prod_congr (g := fun _ => Polynomial.X) rfl fun v hv => by
      simp [Equiv.Perm.notMem_supportFinset_iff.mp (Finset.mem_compl.mp hv),
        Matrix.charmatrix_apply_eq, signedAdjMatrix],
    Finset.prod_const, Finset.card_compl, ← (sign_involution_eq_neg_one_pow σ hinv).right]

/-- For any permutation `σ` that is not a graph-supported involution, the sum of its Leibniz
characteristic-matrix products over all edge signings cancels to `0`. -/
private theorem sum_charmatrix_prod_eq_zero_of_not_inv (G : SimpleGraph V) [DecidableRel G.Adj]
    {σ : Equiv.Perm V} (hnot : ¬ IsGraphInvolution G σ) :
    ∑ s : {e : Sym2 V // e ∈ G.edgeFinset} → Bool,
        ∏ v : V, (signedAdjMatrix G (extEdgeSign G s)).charmatrix (σ v) v = 0 := by
  let E := {e : Sym2 V // e ∈ G.edgeFinset}
  by_cases hadj : ∀ v, σ v ≠ v → G.Adj (σ v) v
  · obtain ⟨v₀, hv₀⟩ := Classical.not_forall.mp fun h => hnot ⟨h, hadj⟩
    have hv₀_ne : σ v₀ ≠ v₀ := fun h => hv₀ (by rw [h, h])
    have hmem₀ : s(σ v₀, v₀) ∈ G.edgeFinset := G.mem_edgeFinset.mpr (hadj v₀ hv₀_ne)
    let e₀ : E := ⟨s(σ v₀, v₀), hmem₀⟩
    let flip : Equiv.Perm (E → Bool) := Function.Involutive.toPerm
      (fun s => Function.update s e₀ (! s e₀))
      fun s => funext fun e => by by_cases h : e = e₀ <;> simp [h]
    have hflip (s : E → Bool) : flip s = Function.update s e₀ (! s e₀) := rfl
    refine CharZero.eq_neg_self_iff.mp
      ((Fintype.sum_equiv flip _ _ fun s => ?_).trans (Finset.sum_neg_distrib _))
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀), ← neg_mul]
    refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun v hv => ?_)
    · simp only [signedAdjMatrix_charmatrix_apply_ne G _ hv₀_ne, hadj v₀ hv₀_ne, ↓reduceIte,
        extEdgeSign, hmem₀, ↓reduceDIte, hflip, e₀, Function.update_self]
      cases s ⟨s(σ v₀, v₀), hmem₀⟩ <;> simp
    · rcases eq_or_ne (σ v) v with hfix | hfix
      · simp [hfix, Matrix.charmatrix_apply_eq, signedAdjMatrix]
      · have hne : ∀ h, (⟨s(σ v, v), h⟩ : E) ≠ e₀ := fun _ he => by
          have := (Finset.mem_erase.mp hv).left
          simp only [Subtype.mk.injEq, e₀, Sym2.eq_iff] at he
          grind
        by_cases ha : G.Adj (σ v) v <;>
          simp [signedAdjMatrix_charmatrix_apply_ne G _ hfix, extEdgeSign, hflip, ha,
            G.mem_edgeFinset, hne]
  · obtain ⟨v₀, hv₀_ne, hna⟩ := by simpa only [not_forall, Classical.not_imp] using hadj
    exact Finset.sum_eq_zero fun _ _ => Finset.prod_eq_zero (Finset.mem_univ v₀)
      (by rw [signedAdjMatrix_charmatrix_apply_ne G _ hv₀_ne, ite_eq_right hna])

/-- In a matching `M ∈ matchingsFinset G`, each vertex `v` is incident to at most one edge. -/
private lemma eq_of_mem_matchingsFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : M ∈ matchingsFinset G) {v u₁ u₂ : V}
    (h1 : s(v, u₁) ∈ M) (h2 : s(v, u₂) ∈ M) : u₁ = u₂ := by
  by_contra hne
  exact ((mem_matchingsFinset G).mp hM).right _ h1 _ h2
    (fun heq => (Sym2.eq_iff.mp heq).elim (fun h => hne h.right)
      (fun h => hne (h.right.trans h.left)))
    v ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

/-- Canonical bijection between graph-supported involutions of `V` and matchings in
`matchingsFinset G`, transporting any matching-dependent sum. -/
private theorem sum_graphInvolution_eq_sum_matchingsFinset {α : Type*} [AddCommMonoid α]
    (G : SimpleGraph V) [DecidableRel G.Adj] (g : Finset (Sym2 V) → α) :
    ∑ σ ∈ Finset.univ.filter (IsGraphInvolution G), g (invMatchings σ) =
      ∑ M ∈ matchingsFinset G, g M := by
  refine Finset.sum_bij (fun σ _ => invMatchings σ) (fun σ hσ => (mem_matchingsFinset G).mpr
    ⟨fun _ he =>
        let ⟨v, hv, h⟩ := Finset.mem_image.mp he
        h ▸ G.mem_edgeFinset.mpr
          ((Finset.mem_filter.mp hσ).right.right v (Equiv.Perm.mem_supportFinset_iff.mp hv)).symm,
      fun e₁ he₁ e₂ he₂ hne v ⟨hv1, hv2⟩ => by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he₁
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he₂
        have := (Finset.mem_filter.mp hσ).right.left
        simp only [ne_eq, Sym2.eq_iff] at hne
        grind⟩) ?_ ?_ (fun _ _ => rfl)
  · intro σ₁ h₁ σ₂ h₂ heq
    have hstep {τ₁ τ₂ : Equiv.Perm V} (ht₂ : ∀ v, τ₂ (τ₂ v) = v)
        (h : invMatchings τ₁ = invMatchings τ₂) {v : V} (hv : τ₁ v ≠ v) : τ₁ v = τ₂ v := by
      have hm : s(v, τ₁ v) ∈ invMatchings τ₂ :=
        h ▸ Finset.mem_image_of_mem _ (Equiv.Perm.mem_supportFinset_iff.mpr hv)
      obtain ⟨u, hu, he⟩ := Finset.mem_image.mp hm
      simp only [Equiv.Perm.mem_supportFinset_iff, Sym2.eq_iff] at hu he
      grind
    exact Equiv.ext fun v => if hv : σ₁ v = v then
      if hv₂ : σ₂ v = v then hv.trans hv₂.symm
      else (hstep (Finset.mem_filter.mp h₁).right.left heq.symm hv₂).symm
    else hstep (Finset.mem_filter.mp h₂).right.left heq hv
  · intro M hM
    have hsub := ((mem_matchingsFinset G).mp hM).left
    let f (v : V) : V := if h : ∃ u : V, s(v, u) ∈ M then h.choose else v
    have hf_edge {v u} (hvu : s(v, u) ∈ M) : f v = u :=
      let hex : ∃ w, s(v, w) ∈ M := ⟨u, hvu⟩
      (dite_eq_left hex).trans (eq_of_mem_matchingsFinset hM hex.choose_spec hvu)
    have hf_ne {v} (hne : f v ≠ v) : s(v, f v) ∈ M :=
      by_contra fun h => hne (dite_eq_right fun ⟨u, hu⟩ => h (hf_edge hu ▸ hu))
    have hf_inv (v : V) : f (f v) = v := if h : ∃ u, s(v, u) ∈ M then
      (hf_edge h.choose_spec).symm ▸ hf_edge (Sym2.eq_swap ▸ h.choose_spec) else by simp [f, h]
    refine ⟨⟨f, f, hf_inv, hf_inv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_inv, fun v hne =>
      (G.mem_edgeFinset.mp (hsub (hf_ne hne))).symm⟩,
      Finset.ext fun e => Sym2.ind (fun a b => ?_) e⟩
    simp only [invMatchings, Finset.mem_image, Equiv.Perm.mem_supportFinset_iff, Equiv.coe_fn_mk]
    exact ⟨fun ⟨_, hne, heq⟩ => heq ▸ hf_ne hne, fun he =>
      ⟨a, (hf_edge he).symm ▸ (G.ne_of_adj (G.mem_edgeFinset.mp (hsub he))).symm,
        (hf_edge he).symm ▸ rfl⟩⟩

/-- **Godsil–Gutman theorem** [Godsil and Gutman][GodsilGutman1981]:
the uniform expectation of `(signedAdjMatrix G s).charpoly` over all edge signings
`s : G.edgeFinset → Bool` equals `matchingPoly G`. -/
public theorem expected_charpoly_signedAdj_eq_matchingPoly (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    Polynomial.C ((1 / 2 : ℝ) ^ G.edgeFinset.card) *
      ∑ s : {e : Sym2 V // e ∈ G.edgeFinset} → Bool,
        (signedAdjMatrix G (fun e => if h : e ∈ G.edgeFinset then s ⟨e, h⟩ else false)).charpoly =
      matchingPoly G := by
  change Polynomial.C _ * ∑ s, (signedAdjMatrix G (extEdgeSign G s)).charpoly =
    ∑ M ∈ matchingsFinset G, _
  simp_rw [Matrix.charpoly, Matrix.det_apply, Units.smul_def, zsmul_eq_mul,
    ← map_intCast (Polynomial.C (R := ℝ))]
  rw [Finset.sum_comm, ← Finset.sum_filter_add_sum_filter_not Finset.univ (IsGraphInvolution G),
    Finset.sum_eq_zero (s := Finset.univ.filter fun σ => ¬ IsGraphInvolution G σ) (fun σ hσ => by
      rw [← Finset.mul_sum,
        sum_charmatrix_prod_eq_zero_of_not_inv G (Finset.mem_filter.mp hσ).right, mul_zero]),
    add_zero, Finset.mul_sum, ← sum_graphInvolution_eq_sum_matchingsFinset G]
  refine Finset.sum_congr rfl fun σ hσ => ?_
  have hval := (Finset.mem_filter.mp hσ).right
  rw [← Finset.mul_sum, sum_charmatrix_prod_of_inv G hval,
    (sign_involution_eq_neg_one_pow σ hval.left).left, mul_left_comm,
    ← mul_assoc (Polynomial.C ((1 / 2 : ℝ) ^ G.edgeFinset.card)), ← map_mul, ← mul_pow,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow, map_one, one_mul, Polynomial.C_mul']

end GodsilGutman

section HeilmannLieb

private lemma card_subtype_ne {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card ({w : V | w ≠ v} : Set V) + 1 = Fintype.card V := by
  simp only [Fintype.card_subtype, Set.mem_ofPred_eq, Finset.filter_ne',
    Finset.card_erase_add_one (Finset.mem_univ v), Finset.card_univ]

/-- Bijection between matchings of an induced subgraph `G.induce S` and matchings of `G` whose
edges all have both endpoints in `S`, expressed in matching-polynomial form. -/
private theorem sum_matchingsFinset_induce {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [DecidablePred (· ∈ S)] (k : ℕ) :
    ∑ M ∈ (matchingsFinset G).filter (fun M => ∀ e ∈ M, ∀ w ∈ e, w ∈ S),
        ((-1 : ℝ) ^ M.card) • Polynomial.X ^ (Fintype.card S + k - 2 * M.card) =
      Polynomial.X ^ k * matchingPoly (G.induce S) := by
  let emb : S ↪ V := Function.Embedding.subtype _
  have hinj := Sym2.map.injective emb.injective
  rw [matchingPoly, Finset.mul_sum]
  refine (Finset.sum_bij (fun M _ => M.image (Sym2.map emb))
    (fun M hM => Finset.mem_filter.mpr
      ⟨image_map_mem_matchingsFinset emb emb.injective id hM, fun _ he _ hw =>
        let ⟨_, _, h1⟩ := Finset.mem_image.mp he
        let ⟨w', _, h2⟩ := Sym2.mem_map.mp (h1 ▸ hw)
        h2 ▸ w'.property⟩)
    (fun _ _ _ _ heq => Finset.image_injective hinj heq) ?_ fun M hM => by
      rw [Finset.card_image_of_injective M hinj, mul_smul_comm, ← pow_add,
        ← Nat.add_sub_assoc (two_mul_card_le_of_mem_matchingsFinset hM), add_comm k]).symm
  intro M hM
  obtain ⟨⟨hsub, hdisj⟩, hinS⟩ := And.imp_left (mem_matchingsFinset G).mp (Finset.mem_filter.mp hM)
  refine ⟨(G.induce S).edgeFinset.filter (Sym2.map emb · ∈ M),
    (mem_matchingsFinset _).mpr ⟨Finset.filter_subset _ _, fun e₁' h1 e₂' h2 hne w ⟨hw1, hw2⟩ =>
      hdisj _ (Finset.mem_filter.mp h1).right _ (Finset.mem_filter.mp h2).right (hne <| hinj ·)
        (emb w) ⟨Sym2.mem_map.mpr ⟨w, hw1, rfl⟩, Sym2.mem_map.mpr ⟨w, hw2, rfl⟩⟩⟩,
    Finset.ext fun e => Sym2.ind (fun a b => by
      simp only [Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨_, ⟨_, hm⟩, heq⟩ => heq ▸ hm, fun heM =>
        ⟨s(⟨a, hinS _ heM _ (Sym2.mem_mk_left _ _)⟩, ⟨b, hinS _ heM _ (Sym2.mem_mk_right _ _)⟩),
          ⟨SimpleGraph.mem_edgeFinset.mpr (G.mem_edgeFinset.mp (hsub heM)), heM⟩, rfl⟩⟩) e⟩

/-- Vertex-deletion recurrence for the matching polynomial:
`μ_G(X) = X * μ_{G - v}(X) - ∑_{u ~ v} μ_{G - v - u}(X)`. -/
public theorem matchingPoly_eq_sub_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    matchingPoly G =
      Polynomial.X * matchingPoly (G.induce {w : V | w ≠ v}) -
      ∑ u ∈ G.neighborFinset v, matchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u}) := by
  let S₁ : Set V := {w : V | w ≠ v}
  let avoid (S : Set V) [DecidablePred (· ∈ S)] :=
    (matchingsFinset G).filter fun M => ∀ e ∈ M, ∀ w ∈ e, w ∈ S
  let M_hit (u : V) := (matchingsFinset G).filter fun M => s(v, u) ∈ M
  have hpart : matchingsFinset G = avoid S₁ ∪ (G.neighborFinset v).biUnion M_hit :=
    Finset.ext fun M => by
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion, avoid, M_hit, S₁,
        Set.mem_ofPred_eq, SimpleGraph.mem_neighborFinset]
      refine ⟨fun hM => by_cases (fun h => Or.inl ⟨hM, h⟩) fun h => ?_, by grind⟩
      obtain ⟨_, heM, _, hwe, rfl⟩ := by simpa only [not_forall, Classical.not_imp, not_not] using h
      obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hwe
      exact Or.inr ⟨u, G.mem_edgeFinset.mp (((mem_matchingsFinset G).mp hM).left heM), hM, heM⟩
  rw [matchingPoly, show G.edgeFinset.powerset.filter _ = matchingsFinset G from rfl, hpart,
    Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 =>
      let ⟨_, _, hM⟩ := Finset.mem_biUnion.mp h2
      (Finset.mem_filter.mp h1).right _ (Finset.mem_filter.mp hM).right v
        (Sym2.mem_mk_left _ _) rfl),
    Finset.sum_biUnion fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne <|
      eq_of_mem_matchingsFinset (Finset.mem_filter.mp h1).left (Finset.mem_filter.mp h1).right
        (Finset.mem_filter.mp h2).right,
    sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · rw [← card_subtype_ne v, sum_matchingsFinset_induce G S₁ 1, pow_one]
  · refine Finset.sum_congr rfl fun u hu => ?_
    have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
    let S₂ : Set V := {w : V | w ≠ v ∧ w ≠ u}
    have hnot {M} (hM : M ∈ avoid S₂) : s(v, u) ∉ M := fun h =>
      ((Finset.mem_filter.mp hM).right s(v, u) h v (Sym2.mem_mk_left _ _)).left rfl
    have hc2 : Fintype.card S₂ + 2 = Fintype.card V := by
      rw [Fintype.card_subtype, show Finset.univ.filter (· ∈ S₂) = ({v, u} : Finset V)ᶜ from
        Finset.ext fun _ => by simp [S₂], ← Finset.card_pair (G.ne_of_adj huv),
        Finset.card_compl_add_card]
    rw [← one_mul (matchingPoly _), ← pow_zero Polynomial.X, ← sum_matchingsFinset_induce G S₂ 0,
      ← Finset.sum_neg_distrib]
    exact (Finset.sum_nbij' (insert s(v, u)) (·.erase s(v, u))
      (fun M hM => by
        simp only [avoid, S₂, Finset.mem_filter, mem_matchingsFinset, Finset.insert_subset_iff,
          (G.mem_edgeFinset (e := s(v, u))).mpr huv, Finset.mem_insert, Set.mem_ofPred_eq] at hM ⊢
        grind)
      (fun M hM => by
        simp only [avoid, S₂, Finset.mem_filter, mem_matchingsFinset, Finset.subset_iff,
          Finset.mem_erase, Set.mem_ofPred_eq] at hM ⊢
        grind)
      (fun _ hM => Finset.erase_insert (hnot hM))
      (fun _ hM => Finset.insert_erase (Finset.mem_filter.mp hM).right)
      fun M hM => by
        rw [Finset.card_insert_of_notMem (hnot hM), pow_succ, mul_neg_one, neg_smul,
          show Fintype.card V - 2 * (M.card + 1) = Fintype.card S₂ + 0 - 2 * M.card by omega]).symm

/-- Isomorphic finite simple graphs have the same matching polynomial. -/
public theorem matchingPoly_congr_iso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] (e : G₁ ≃g G₂) :
    matchingPoly G₁ = matchingPoly G₂ := by
  change ∑ M ∈ matchingsFinset G₁, _ = ∑ M ∈ matchingsFinset G₂, _
  refine Finset.sum_nbij' (·.image (Sym2.map e)) (·.image (Sym2.map e.symm))
    (fun _ hM => image_map_mem_matchingsFinset e e.injective e.map_rel_iff.mpr hM)
    (fun _ hM => image_map_mem_matchingsFinset e.symm e.symm.injective e.symm.map_rel_iff.mpr hM)
    (fun _ _ => by simp [Finset.image_image, Sym2.map_map, Function.comp_def])
    (fun _ _ => by simp [Finset.image_image, Sym2.map_map, Function.comp_def])
    fun M _ => by rw [Finset.card_image_of_injective M (Sym2.map.injective e.injective),
      Fintype.card_congr e.toEquiv]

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
    have hd2' : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd2
    set α := Real.sqrt ((d : ℝ) - 1)
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (by linarith)
    have hα_sq : α * α = (d : ℝ) - 1 := Real.mul_self_sqrt (by linarith)
    have hstep (v : V) (c : ℝ) (hc : c ≤ x - (G.degree v : ℝ) / α) (hcx : c < x) :
        c * (matchingPoly (G.induce {w : V | w ≠ v})).eval x < (matchingPoly G).eval x := by
      let S₁ : Set V := {w : V | w ≠ v}
      let G₁ := G.induce S₁
      have hdeg_ind (w : S₁) : G₁.degree w = ((G.neighborFinset w.val).erase v).card := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_map,
          SimpleGraph.map_neighborFinset_induce]
        exact congrArg Finset.card (Finset.ext fun _ => by simp [S₁, and_comm])
      obtain ⟨hpos₁, hratio₁⟩ := ih (Fintype.card S₁)
        (Nat.lt_of_succ_le (hcard ▸ (card_subtype_ne v).le)) G₁ rfl fun w => hdeg_ind w ▸
          Finset.card_erase_le.trans
            (SimpleGraph.card_neighborFinset_eq_degree G w.val ▸ hdeg w.val)
      rw [matchingPoly_eq_sub_sum G v, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_finsetSum]
      rcases (G.neighborFinset v).eq_empty_or_nonempty with hem | hne
      · simp only [hem, Finset.sum_empty, sub_zero]
        exact mul_lt_mul_of_pos_right hcx hpos₁
      · have hsum_lt : ∑ u ∈ G.neighborFinset v,
            (matchingPoly (G.induce {w : V | w ≠ v ∧ w ≠ u})).eval x <
            ∑ _ ∈ G.neighborFinset v, (matchingPoly G₁).eval x / α :=
          Finset.sum_lt_sum_of_nonempty hne fun u hu => by
          have huv : G.Adj v u := (SimpleGraph.mem_neighborFinset G v u).mp hu
          let u₁ : S₁ := ⟨u, (G.ne_of_adj huv).symm⟩
          rw [matchingPoly_congr_iso (⟨⟨fun w => ⟨⟨w.val, w.property.left⟩,
              fun h => w.property.right (congrArg Subtype.val h)⟩,
            fun w => ⟨w.val.val, w.val.property, fun h => w.property (Subtype.ext h)⟩,
            fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩ :
              G.induce {w : V | w ≠ v ∧ w ≠ u} ≃g G₁.induce {w₁ : S₁ | w₁ ≠ u₁}),
            lt_div_iff₀ hα_pos, mul_comm]
          exact hratio₁ u₁ (Nat.le_sub_one_of_lt <| lt_of_lt_of_le (hdeg_ind u₁ ▸
            Finset.card_erase_lt_of_mem ((SimpleGraph.mem_neighborFinset G u v).mpr huv.symm))
            (SimpleGraph.card_neighborFinset_eq_degree G u ▸ hdeg u))
        simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul,
          ← mul_div_assoc, ← div_mul_eq_mul_div] at hsum_lt
        linarith [mul_le_mul_of_nonneg_right hc hpos₁.le]
    refine ⟨?_, fun v hv => hstep v α (le_sub_comm.mpr <| (div_le_iff₀ hα_pos).mpr (by
        have : (G.degree v : ℝ) + 1 ≤ d := by exact_mod_cast (show G.degree v + 1 ≤ d by omega)
        nlinarith)) (by linarith)⟩
    exact (isEmpty_or_nonempty V).elim
      (fun _ => by
        simp [matchingPoly, Finset.eq_empty_of_isEmpty G.edgeFinset, Fintype.card_eq_zero])
      fun ⟨v₀⟩ => by simpa using hstep v₀ 0 (sub_nonneg.mpr <| (div_le_iff₀ hα_pos).mpr
        (by nlinarith [Nat.cast_le (α := ℝ).mpr (hdeg v₀)])) (by linarith)

/-- **Strict Heilmann–Lieb matching-polynomial root bound**
[Heilmann and Lieb][HeilmannLieb1972]: for every `2 ≤ d`, every finite simple graph
`G` of maximum degree at most `d`, and every `x ≥ 2 √(d - 1)`, `(matchingPoly G).eval x > 0`. -/
public theorem matchingPoly_pos_of_two_mul_sqrt_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd2 : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d) {x : ℝ} (hx : 2 * Real.sqrt ((d : ℝ) - 1) ≤ x) :
    0 < (matchingPoly G).eval x :=
  (heilmannLieb_ind hd2 hx (Fintype.card V) G rfl hdeg).left

end HeilmannLieb

end Cslib.Ramanujan
