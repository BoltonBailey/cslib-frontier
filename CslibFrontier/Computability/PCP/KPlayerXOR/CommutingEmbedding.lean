/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.KPlayerXOR.CommutingEmbedding.OrderedContradiction
public import CslibFrontier.Computability.PCP.KPlayerXOR.CommutingEmbedding.BLR
import CslibFrontier.Foundations.Analysis.Fourier.Product
import CslibFrontier.Tactic.SumRing

/-!
# The BLR-Trick, Commuting Embeddings, and Ordered Contradictions

This module re-exports `CommutingEmbedding`, `OrderedContradiction`,
`exists_orderedContradiction_of_no_commutingEmbedding`, `blr`, and `powValue_le_powValue_blr` from
`CslibFrontier/Computability/PCP/KPlayerXOR/CommutingEmbedding/OrderedContradiction.lean` and
`CslibFrontier/Computability/PCP/KPlayerXOR/CommutingEmbedding/BLR.lean`, and completes the
simultaneous-diagonalization proof that `Φ.value < 1` rules out any commuting embedding of `Φ.blr`
([Braverman and Minzer][BravermanMinzer2026]).

## Scope

This module supplies the BLR-trick and commuting-embedding-to-ordered-contradiction step toward
parallel repetition for `k`-player XOR games over `𝔽_p` ([BravermanMinzer2026]). Combining this
step with the tensor-bias decay step in `Gluing.lean` and the Fourier expansion in `Basic.lean`
to prove the top-level parallel-repetition decay theorem for `KPlayerXORGame` is completed in
`CslibFrontier/Computability/PCP/KPlayerXOR/ParallelRepetition.lean`.

## Main results

* `Cslib.PCP.GeneralizedXORGame.no_commutingEmbedding_blr_of_value_lt_one`: `Φ.value < 1` implies
  `Φ.blr` admits no commuting embedding ([BravermanMinzer2026]).

## References

* [M. Braverman, D. Minzer, *Parallel Repetition for k-Player XOR Games*][BravermanMinzer2026]
-/

public section

namespace Cslib.PCP.GeneralizedXORGame

open Finset

section BLRSimultaneousDiag

variable {p : ℕ} [Fact p.Prime] {P : Type*} [Fintype P] [DecidableEq P]
  {Q : P → Type*} {Φ : GeneralizedXORGame p P Q}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Supported question index `Σ i : P, {x : Q i // ∃ q ∈ supp Φ, q.1 i = x}`. -/
private abbrev SuppIdx (Φ : GeneralizedXORGame p P Q) :=
  Σ i : P, {x : Q i // ∃ q ∈ Φ.dist.support, q.fst i = x}

private def evalBlrWord (E : CommutingEmbedding Φ.blr V)
    (L : List (SuppIdx Φ × ZMod p)) : V ≃ₗ[ℂ] V :=
  (L.map fun s => blrNormL E s.1.1 s.1.2.val s.2).prod

private theorem blrNormL_comm_single (E : CommutingEmbedding Φ.blr V)
    {i : P} {x y : Q i} (hx : ∃ q ∈ Φ.dist.support, q.fst i = x)
    (hy : ∃ q ∈ Φ.dist.support, q.fst i = y) (α γ : ZMod p)
    (L : List ({z : Q i // ∃ q ∈ Φ.dist.support, q.fst i = z} × ZMod p)) :
    blrNormL E i x α (blrNormL E i y γ
        ((L.map fun a => blrNormL E i a.1.val a.2).prod E.state)) =
      blrNormL E i y γ (blrNormL E i x α
        ((L.map fun a => blrNormL E i a.1.val a.2).prod E.state)) := by
  let evalS (l : List ({z : Q i // ∃ q ∈ Φ.dist.support, q.fst i = z} × ZMod p)) : V ≃ₗ[ℂ] V :=
    (l.map fun a => blrNormL E i a.1.val a.2).prod
  obtain ⟨P_op, hP0, hPL, hPR⟩ := blrNorm_exists_other_op E hx α
  have hPop (l : List ({z : Q i // ∃ q ∈ Φ.dist.support, q.fst i = z} × ZMod p)) :
      blrNormL E i x α (evalS l E.state) = P_op (evalS l E.state) := by
    induction l using List.reverseRecOn with
    | nil =>
      simpa only [evalS, List.map_nil, List.prod_nil, one_apply_eq_self] using hP0.symm
    | append_singleton L' a ih =>
      have hcomm_L' : Commute (evalS L') (blrNormR E i a.1.val a.2) :=
        Commute.list_prod_left _ _ fun _ hmem => by
          rcases List.mem_map.mp hmem with ⟨b, -, rfl⟩
          exact commute_blrNormL_blrNormR E i i _ _ _ _
      have hstep : evalS (L' ++ [a]) E.state = blrNormR E i a.1.val a.2 (evalS L' E.state) := by
        simp only [evalS, List.map_append, List.map_singleton, List.prod_append,
          List.prod_singleton, mul_apply_eq_comp]
        rw [blrNormL_eq_blrNormR_state E a.1.property a.2]
        exact LinearEquiv.congr_fun hcomm_L'.eq E.state
      rw [hstep]
      have hcomm_step : blrNormL E i x α (blrNormR E i a.1.val a.2 (evalS L' E.state)) =
          blrNormR E i a.1.val a.2 (blrNormL E i x α (evalS L' E.state)) :=
        LinearEquiv.congr_fun (commute_blrNormL_blrNormR E i i x α a.1.val a.2).eq _
      rw [hcomm_step, ih, ← hPR]
  have h1 := hPop L
  have h2 := hPop ((⟨y, hy⟩, γ) :: L)
  simp only [evalS, List.map_cons, List.prod_cons, mul_apply_eq_comp] at h2
  rw [h2, hPL, ← h1]

private theorem blrNormL_comm_word (E : CommutingEmbedding Φ.blr V)
    (u₁ u₂ : SuppIdx Φ) (α γ : ZMod p) (L : List (SuppIdx Φ × ZMod p)) :
    blrNormL E u₁.1 u₁.2.val α (blrNormL E u₂.1 u₂.2.val γ (evalBlrWord E L E.state)) =
      blrNormL E u₂.1 u₂.2.val γ (blrNormL E u₁.1 u₁.2.val α (evalBlrWord E L E.state)) := by
  rcases u₁ with ⟨i, x⟩
  rcases u₂ with ⟨j, y⟩
  dsimp only
  by_cases hij : i = j
  · subst hij
    have hsplit : ∀ l : List (SuppIdx Φ × ZMod p),
        ∃ (Lneq : List (SuppIdx Φ × ZMod p))
          (Leq : List ({z : Q i // ∃ q ∈ Φ.dist.support, q.fst i = z} × ZMod p)),
          (∀ s ∈ Lneq, s.1.1 ≠ i) ∧
          evalBlrWord E l =
            evalBlrWord E Lneq * (Leq.map fun a => blrNormL E i a.1.val a.2).prod := by
      intro l
      induction l with
      | nil => exact ⟨[], [], (fun _ h => by cases h), by simp [evalBlrWord]⟩
      | cons a l' ih =>
        obtain ⟨Lneq, Leq, hneq, heq⟩ := ih
        by_cases hi : a.1.1 = i
        · rcases a with ⟨⟨k, z⟩, δ⟩
          dsimp only at hi
          subst hi
          have hcomm : Commute (blrNormL E k z.val δ) (evalBlrWord E Lneq) :=
            Commute.list_prod_right _ _ fun _ hmem => by
              rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
              exact commute_blrNormL_blrNormL E (hneq b hb).symm _ _ _ _
          refine ⟨Lneq, (z, δ) :: Leq, hneq, ?_⟩
          change blrNormL E k z.val δ * evalBlrWord E l' =
            evalBlrWord E Lneq *
              (blrNormL E k z.val δ * (Leq.map fun a => blrNormL E k a.1.val a.2).prod)
          rw [heq, ← mul_assoc, hcomm.eq, mul_assoc]
        · refine ⟨a :: Lneq, Leq, fun s hs =>
            (List.mem_cons.mp hs).elim (· ▸ hi) (hneq s), ?_⟩
          change blrNormL E a.1.1 a.1.2.val a.2 * evalBlrWord E l' =
            (blrNormL E a.1.1 a.1.2.val a.2 * evalBlrWord E Lneq) * _
          rw [heq]
          exact (mul_assoc (blrNormL E a.1.1 a.1.2.val a.2) (evalBlrWord E Lneq) _).symm
    obtain ⟨Lneq, Leq, hneq, heq⟩ := hsplit L
    have hcomm (z : Q i) (δ : ZMod p) (w : V) :
        blrNormL E i z δ (evalBlrWord E Lneq w) = evalBlrWord E Lneq (blrNormL E i z δ w) := by
      have hc : Commute (blrNormL E i z δ) (evalBlrWord E Lneq) :=
        Commute.list_prod_right _ _ fun _ hmem => by
          rcases List.mem_map.mp hmem with ⟨b, hb, rfl⟩
          exact commute_blrNormL_blrNormL E (hneq b hb).symm z δ b.1.2.val b.2
      exact LinearEquiv.congr_fun hc.eq w
    rw [heq, mul_apply_eq_comp (evalBlrWord E Lneq), hcomm y.val γ, hcomm x.val α,
      blrNormL_comm_single E x.property y.property α γ Leq, ← hcomm y.val γ, ← hcomm x.val α]
  · exact LinearEquiv.congr_fun (commute_blrNormL_blrNormL E hij x.val α y.val γ).eq _

private theorem blrNormL_add_word (E : CommutingEmbedding Φ.blr V)
    (u : SuppIdx Φ) (α β : ZMod p) (L : List (SuppIdx Φ × ZMod p)) :
    blrNormL E u.1 u.2.val α (blrNormL E u.1 u.2.val β (evalBlrWord E L E.state)) =
      blrNormL E u.1 u.2.val (α + β) (evalBlrWord E L E.state) := by
  induction L with
  | nil =>
    simpa only [evalBlrWord, List.map_nil, List.prod_nil, one_apply_eq_self] using
      blrNormL_add_state E u.2.property α β
  | cons a L' ih =>
    change blrNormL E u.1 u.2.val α
        (blrNormL E u.1 u.2.val β (blrNormL E a.1.1 a.1.2.val a.2 (evalBlrWord E L' E.state))) =
      blrNormL E u.1 u.2.val (α + β) (blrNormL E a.1.1 a.1.2.val a.2 (evalBlrWord E L' E.state))
    have hcomm2 : blrNormL E u.1 u.2.val α
          (blrNormL E a.1.1 a.1.2.val a.2 (blrNormL E u.1 u.2.val β (evalBlrWord E L' E.state))) =
        blrNormL E a.1.1 a.1.2.val a.2
          (blrNormL E u.1 u.2.val α (blrNormL E u.1 u.2.val β (evalBlrWord E L' E.state))) :=
      blrNormL_comm_word E u a.1 α a.2 ((u, β) :: L')
    rw [blrNormL_comm_word E u a.1 β a.2 L', hcomm2, ih,
      ← blrNormL_comm_word E u a.1 (α + β) a.2 L']

private theorem blrOpList_add (E : CommutingEmbedding Φ.blr V)
    (l : List (SuppIdx Φ)) (a b : SuppIdx Φ → ZMod p) :
    evalBlrWord E (l.map fun u => (u, a u)) (evalBlrWord E (l.map fun u => (u, b u)) E.state) =
      evalBlrWord E (l.map fun u => (u, (a + b) u)) E.state := by
  have hcomm (u : SuppIdx Φ) (α : ZMod p) (l' : List (SuppIdx Φ)) (c : SuppIdx Φ → ZMod p)
      (L : List (SuppIdx Φ × ZMod p)) :
      blrNormL E u.1 u.2.val α
          (evalBlrWord E (l'.map fun v => (v, c v)) (evalBlrWord E L E.state)) =
        evalBlrWord E (l'.map fun v => (v, c v))
          (blrNormL E u.1 u.2.val α (evalBlrWord E L E.state)) := by
    induction l' with
    | nil => simp [evalBlrWord]
    | cons w t ih =>
      have harg : evalBlrWord E (t.map fun v => (v, c v)) (evalBlrWord E L E.state) =
          evalBlrWord E ((t.map fun v => (v, c v)) ++ L) E.state := by
        simp [evalBlrWord, List.map_append, List.prod_append]
      have hcons : evalBlrWord E ((w :: t).map fun v => (v, c v)) =
          blrNormL E w.1 w.2.val (c w) * evalBlrWord E (t.map fun v => (v, c v)) := by
        simp [evalBlrWord]
      rw [hcons, mul_apply_eq_comp (blrNormL E w.1 w.2.val (c w)),
        mul_apply_eq_comp (blrNormL E w.1 w.2.val (c w)), harg,
        blrNormL_comm_word E u w α (c w), ← harg, ih]
  induction l with
  | nil => simp [evalBlrWord]
  | cons u l' ih =>
    have h1 : evalBlrWord E ((u :: l').map fun v => (v, a v)) =
        blrNormL E u.1 u.2.val (a u) * evalBlrWord E (l'.map fun v => (v, a v)) := by
      simp [evalBlrWord]
    have h2 : evalBlrWord E ((u :: l').map fun v => (v, b v)) =
        blrNormL E u.1 u.2.val (b u) * evalBlrWord E (l'.map fun v => (v, b v)) := by
      simp [evalBlrWord]
    have h3 : evalBlrWord E ((u :: l').map fun v => (v, (a + b) v)) =
        blrNormL E u.1 u.2.val (a u + b u) * evalBlrWord E (l'.map fun v => (v, (a + b) v)) := by
      simp [evalBlrWord, Pi.add_apply]
    have harg : evalBlrWord E (l'.map fun v => (v, a v))
          (evalBlrWord E (l'.map fun v => (v, b v)) E.state) =
        evalBlrWord E ((l'.map fun v => (v, a v)) ++ (l'.map fun v => (v, b v))) E.state := by
      simp [evalBlrWord, List.map_append, List.prod_append]
    rw [h1, h2, h3, mul_apply_eq_comp (blrNormL E u.1 u.2.val (a u)),
      mul_apply_eq_comp (blrNormL E u.1 u.2.val (b u)),
      mul_apply_eq_comp (blrNormL E u.1 u.2.val (a u + b u)),
      ← hcomm u (b u) l' a (l'.map fun v => (v, b v)), harg, blrNormL_add_word E u (a u) (b u),
      ← harg, ih]

private theorem blrOpList_zero (E : CommutingEmbedding Φ.blr V) (l : List (SuppIdx Φ)) :
    evalBlrWord E (l.map fun u => (u, (0 : ZMod p))) E.state = E.state := by
  induction l with
  | nil => simp [evalBlrWord]
  | cons u l' ih =>
    have h1 : evalBlrWord E ((u :: l').map fun v => (v, (0 : ZMod p))) =
        blrNormL E u.1 u.2.val 0 * evalBlrWord E (l'.map fun v => (v, 0)) := by
      simp [evalBlrWord]
    rw [h1, blrNormL_zero, one_mul, ih]

private theorem blrOpList_indicator_state [∀ i, DecidableEq (Q i)]
    (E : CommutingEmbedding Φ.blr V)
    {q : (∀ i : P, Q i) × ZMod p} (hq : q ∈ Φ.dist.support)
    (idxList : List (SuppIdx Φ)) (hnodup : idxList.Nodup) (hmem : ∀ u : SuppIdx Φ, u ∈ idxList) :
    evalBlrWord E (idxList.map fun u => (u, if u.2.val = q.fst u.1 then (1 : ZMod p) else 0))
        E.state =
      ZMod.stdAddChar q.snd • E.state := by
  have hprod_filter (l : List (SuppIdx Φ)) :
      evalBlrWord E (l.map fun u => (u, if u.2.val = q.fst u.1 then (1 : ZMod p) else 0)) =
        ((l.filter fun u => decide (u.2.val = q.fst u.1)).map
          fun u => blrNormL E u.1 (q.fst u.1) 1).prod := by
    induction l with
    | nil => simp [evalBlrWord]
    | cons u l' ih =>
      dsimp only [evalBlrWord] at ih ⊢
      simp only [List.map_cons, List.prod_cons, List.filter_cons]
      by_cases hu : u.2.val = q.fst u.1
      · simp only [hu, ↓reduceIte, decide_true, List.map_cons, List.prod_cons, ih]
      · simp only [hu, ↓reduceIte, decide_false, Bool.false_eq_true, blrNormL_zero, one_mul, ih]
  let fl : List (SuppIdx Φ) := idxList.filter fun u => decide (u.2.val = q.fst u.1)
  have hmap_nodup : (fl.map Sigma.fst).Nodup := by
    rw [List.nodup_map_iff_inj_on (hnodup.filter _)]
    rintro ⟨i₁, ⟨x₁, hx₁⟩⟩ hu ⟨i₂, ⟨x₂, hx₂⟩⟩ hv heq
    have hu' : x₁ = q.fst i₁ := of_decide_eq_true (List.mem_filter.mp hu).2
    have hv' : x₂ = q.fst i₂ := of_decide_eq_true (List.mem_filter.mp hv).2
    dsimp only at heq
    subst heq
    subst hu'
    subst hv'
    rfl
  have htoFinset : (fl.map Sigma.fst).toFinset = Finset.univ := by
    ext i
    simp only [Finset.mem_univ, iff_true, List.mem_toFinset, List.mem_map]
    exact ⟨⟨i, ⟨q.fst i, ⟨q, hq, rfl⟩⟩⟩,
      List.mem_filter.mpr ⟨hmem _, decide_eq_true rfl⟩, rfl⟩
  have heq_prod :
      evalBlrWord E (idxList.map fun u => (u, if u.2.val = q.fst u.1 then (1 : ZMod p) else 0)) =
        Finset.univ.noncommProd (fun i : P => blrNormL E i (q.fst i) 1)
          (fun _ _ _ _ hab => commute_blrNormL_blrNormL E hab _ _ _ _) := by
    rw [hprod_filter idxList, show (fl.map fun u => blrNormL E u.1 (q.fst u.1) 1) =
        (fl.map Sigma.fst).map fun i => blrNormL E i (q.fst i) 1 from by rw [List.map_map]; rfl,
      ← Finset.noncommProd_toFinset _ _ (fun _ _ _ _ hab => commute_blrNormL_blrNormL E hab _ _ _ _)
        hmap_nodup]
    exact Finset.noncommProd_congr htoFinset (fun _ _ => rfl) _
  rw [heq_prod]
  have h := blrNorm_eigen E hq 1 (fun _ => 1)
  have hR1 : Finset.univ.noncommProd (fun i : P => blrNormR E i (q.fst i) (1 - 1))
      (fun _ _ _ _ hab => commute_blrNormR_blrNormR E hab _ _ _ _) = 1 :=
    (Finset.noncommProd_congr rfl (fun i _ => by rw [sub_self, blrNormR_zero]) _).trans
      ((Finset.noncommProd_eq_pow_card _ _ _ 1 fun _ _ => rfl).trans (one_pow _))
  rwa [hR1, mul_one, one_mul] at h

end BLRSimultaneousDiag

/-- If a generalized XOR game `Φ` over `𝔽_p` satisfies `Φ.value < 1`, then its `2k`-player
BLR-transformed game `Φ.blr` admits no commuting embedding over any complex vector space `V`
([BravermanMinzer2026]). -/
theorem no_commutingEmbedding_blr_of_value_lt_one {p : ℕ} [Fact p.Prime]
    {P : Type*} [Fintype P] [DecidableEq P] {Q : P → Type*} [∀ i, Finite (Q i)]
    (Φ : GeneralizedXORGame p P Q) (hval : Φ.value < 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] :
    IsEmpty (CommutingEmbedding Φ.blr V) := by
  classical
  have (i : P) : Fintype (Q i) := Fintype.ofFinite (Q i)
  refine ⟨fun E => ?_⟩
  let Idx := SuppIdx Φ
  let idxList : List Idx := (Finset.univ : Finset Idx).toList
  let Op (a : Idx → ZMod p) : V ≃ₗ[ℂ] V := evalBlrWord E (idxList.map fun u => (u, a u))
  let vProj (f : Idx → ZMod p) : V :=
    ∑ a : Idx → ZMod p, ZMod.stdAddChar (- ∑ u : Idx, a u * f u) • Op a E.state
  have hsum_vProj : ∑ f : Idx → ZMod p, vProj f = ((p : ℂ) ^ Fintype.card Idx) • E.state := by
    dsimp only [vProj]
    rw [Finset.sum_comm]
    have hterm (a : Idx → ZMod p) :
        (∑ f : Idx → ZMod p, ZMod.stdAddChar (- ∑ u : Idx, a u * f u) • Op a E.state) =
          if a = 0 then ((p : ℂ) ^ Fintype.card Idx) • E.state else 0 := by
      rw [← Finset.sum_smul]
      have hchar : (∑ f : Idx → ZMod p, ZMod.stdAddChar (- ∑ u : Idx, a u * f u)) =
          if a = 0 then (p : ℂ) ^ Fintype.card Idx else 0 := by
        simpa only [Cslib.Fourier.zmodPiChar_apply, Pi.neg_apply, neg_mul,
          Finset.sum_neg_distrib, neg_eq_zero, Fintype.card_fun, ZMod.card, Nat.cast_pow] using
          Cslib.Fourier.sum_zmodPiChar (-a)
      rw [hchar]
      split_ifs with ha
      · subst ha
        rw [show Op 0 E.state = E.state from blrOpList_zero E idxList]
      · exact zero_smul _ _
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  obtain ⟨f, hvf_ne⟩ : ∃ f : Idx → ZMod p, vProj f ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ((p : ℂ) ^ Fintype.card Idx) • E.state = 0 :=
      hsum_vProj.symm.trans (Finset.sum_eq_zero fun f _ => hall f)
    have hpow_ne : ((p : ℂ) ^ Fintype.card Idx) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
    exact E.state_ne_zero ((smul_eq_zero.mp h0).resolve_left hpow_ne)
  have hOp_vProj (b : Idx → ZMod p) :
      Op b (vProj f) = ZMod.stdAddChar (∑ u : Idx, b u * f u) • vProj f := by
    dsimp only [vProj]
    rw [map_sum, Finset.smul_sum]
    simp_rw [map_smul, show ∀ a, Op b (Op a E.state) = Op (b + a) E.state from
      fun a => blrOpList_add E idxList b a]
    refine Fintype.sum_equiv (Equiv.addLeft b) _ _ fun a => ?_
    change ZMod.stdAddChar (- ∑ u : Idx, a u * f u) • Op (b + a) E.state =
      ZMod.stdAddChar (∑ u : Idx, b u * f u) •
        (ZMod.stdAddChar (- ∑ u : Idx, (b + a) u * f u) • Op (b + a) E.state)
    rw [smul_smul, ← AddChar.map_add_eq_mul]
    congr 2
    sum_ring [Pi.add_apply]
  let strat : ∀ i : P, Q i → ZMod p := fun i x =>
    if hx : ∃ q ∈ Φ.dist.support, q.fst i = x then f ⟨i, ⟨x, hx⟩⟩ else 0
  obtain ⟨q, hq, hne⟩ := (Φ.value_lt_one_iff.mp hval) strat
  apply hne
  let bq : Idx → ZMod p := fun u => if u.2.val = q.fst u.1 then 1 else 0
  have hOp_bq_vProj : Op bq (vProj f) = ZMod.stdAddChar q.snd • vProj f := by
    dsimp only [vProj]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, blrOpList_add E idxList bq a, add_comm bq a, ← blrOpList_add E idxList a bq,
      blrOpList_indicator_state E hq idxList (Finset.nodup_toList _)
        (fun u => Finset.mem_toList.mpr (Finset.mem_univ u)),
      map_smul, smul_comm]
  have hsub0 : (ZMod.stdAddChar (∑ u : Idx, bq u * f u) - ZMod.stdAddChar q.snd) • vProj f = 0 := by
    rw [sub_smul, (hOp_vProj bq).symm.trans hOp_bq_vProj, sub_self]
  have hsum_eq : ∑ u : Idx, bq u * f u = q.snd :=
    ZMod.injective_stdAddChar (sub_eq_zero.mp ((smul_eq_zero.mp hsub0).resolve_right hvf_ne))
  rw [← hsum_eq, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : ∃ q' ∈ Φ.dist.support, q'.fst i = q.fst i := ⟨q, hq, rfl⟩
  dsimp only [strat, bq]
  rw [dite_eq_left hi, Finset.sum_eq_single ⟨q.fst i, hi⟩]
  · simp only [↓reduceIte, one_mul]
  · intro y _ hy
    simp only [show y.val ≠ q.fst i from fun h => hy (Subtype.ext h), ↓reduceIte, zero_mul]
  · exact fun hmem => absurd (Finset.mem_univ _) hmem

end Cslib.PCP.GeneralizedXORGame
