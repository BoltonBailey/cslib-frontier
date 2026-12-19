/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.CellProbe.InnerGame.PoolDist
public import CslibFrontier.Probability.Entropy
import CslibFrontier.Foundations.Data.List.Counting
import CslibFrontier.Probability.Coding.PrefixFreeEntropy
import CslibFrontier.Probability.PMF.Symmetry
import CslibFrontier.Tactic.FinsetCard

/-!
# Internal Engine for Section 5 Inner Game

Candidate-prefix deletion test, structured Section 5 observation/target records (`InnerObs`,
`InnerTgt`), and the orbit-averaging conditional-entropy lower bound shared privately by
`InnerGame.Section5`. Not re-exported by `InnerGame`.

## Main definitions

* `InnerGame.Internal.queryOutAt`
* `InnerGame.Internal.passesDeletionTest`
* `InnerGame.Internal.InnerObs`
* `InnerGame.Internal.InnerTgt`
* `InnerGame.Internal.innerObs`
* `InnerGame.Internal.innerTgt`

## Main results

* `InnerGame.Internal.subset_union_of_passesDeletionTest`
* `InnerGame.Internal.passesDeletionTest_and_queryOutAt_eq`
* `InnerGame.Internal.logb_prob_add_logb_innerPool_le_conditionalEntropy`
-/

public section

namespace Cslib.DataStructure.Dictionary.CellProbe.InnerGame.Internal

open Cslib.CellProbe Cslib.DataStructure Cslib.DataStructure.Dictionary
open Cslib.Probability Cslib.Probability.Coding InformationTheory
open Finset (orderSubset orderSubset_apply image_orderSubset embSetPermEquiv embSetPermEquiv_fst)
open scoped BigOperators ENNReal

/-! ### Candidate-prefix replay and deletion test -/

private abbrev specState (U V n : ℕ) (ops : List (Dynamic.Op U)) : Dictionary.State U :=
  ((Dynamic.spec U V n).run (Dictionary.empty U) ops).1

private theorem orderSubset_mem {α : Type*} [LinearOrder α] (S : Finset α) {m : ℕ}
    (hS : S.card = m) (π : Equiv.Perm (Fin m)) (r : Fin m) : orderSubset S hS π r ∈ S :=
  orderSubset_apply S hS π r ▸ Finset.orderEmbOfFin_mem S hS (π r)

private def candPrefix {U V m : ℕ} (d b : Fin m → Fin U) (kv : Fin U → Fin V) (r : ℕ) :
    List (Dynamic.Op U) :=
  ((List.finRange m).take r).flatMap fun i =>
    [.query (d i), .delete (d i), .insert (b i) (kv (b i)).val]

/-- Query result at index `r` (position `3 * r`) of a candidate `(query, delete, insert)` trace. -/
@[expose] def queryOutAt {U : ℕ} (outs : List (Σ o : Dynamic.Op U, Dynamic.Op.Result o))
    (r : ℕ) : Option ℕ :=
  match outs[3 * r]? with | some ⟨.query _, res⟩ => res | _ => none

/-- Deletion test for a candidate deleted key set `D_cand` against mixed memory `C_mix` and
separator mask `mask`. -/
@[expose] noncomputable def passesDeletionTest {U V m cells w : ℕ}
    (D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w) (step₀ : ℕ)
    (C_mix : Mem cells w) (mask : Finset (Fin cells)) (B : Finset (Fin U)) (hB : B.card = m)
    (π σ : Equiv.Perm (Fin m)) (kv : Fin U → Fin V)
    (D_cand : Finset (Fin U)) (hD : D_cand.card = m) : Prop :=
  let ops := candidateQueryDeleteInsertOps (orderSubset D_cand hD σ) (orderSubset B hB π) kv
  D_det.probedCellsInterval step₀ C_mix ops ⊆ mask ∧
    ∀ r : Fin m, (queryOutAt (D_det.runInterval step₀ C_mix ops).1 r.val).isSome

private theorem candPrefix_run_inv {U V n m : ℕ} {pref_bef : List (Dynamic.Op U)}
    {d b : Fin m → Fin U} {kv : Fin U → Fin V}
    (hvh₀ : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_bef)
    (P : ℕ → Dictionary.State U → Prop) (hP₀ : P 0 (specState U V n pref_bef))
    (hstep : ∀ (k : ℕ) (hk : k < m),
      let pref_k := pref_bef ++ candPrefix d b kv k
      (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_k →
        (Dictionary.dom (specState U V n pref_k)).card ≤ n → P k (specState U V n pref_k) →
        (specState U V n pref_k (d ⟨k, hk⟩)).isSome ∧
          P (k + 1) (Function.update (Function.update (specState U V n pref_k) (d ⟨k, hk⟩) none)
            (b ⟨k, hk⟩) (some (kv (b ⟨k, hk⟩)).val))) :
    ∀ k ≤ m,
      let pref_k := pref_bef ++ candPrefix d b kv k
      (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_k ∧
        (Dictionary.dom (specState U V n pref_k)).card ≤ n ∧ P k (specState U V n pref_k) := by
  intro k hk
  induction k with
  | zero =>
    simpa only [candPrefix, List.take_zero, List.flatMap_nil, List.append_nil] using
      ⟨hvh₀, Dynamic.card_dom_run_empty_le hvh₀, hP₀⟩
  | succ k ih =>
    obtain ⟨hvh_k, hcard_k, hP_k⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨hd_some, hP_s⟩ := hstep k hk hvh_k hcard_k hP_k
    set pref_k := pref_bef ++ candPrefix d b kv k
    set s_k := specState U V n pref_k
    have hpos : 1 ≤ (Dictionary.dom s_k).card :=
      Finset.card_pos.mpr ⟨d ⟨k, hk⟩, Dictionary.mem_dom_iff_isSome.mpr hd_some⟩
    have hcard_del : (Dictionary.dom (Function.update s_k (d ⟨k, hk⟩) none)).card < n := by
      rw [Dynamic.card_dom_delete_eq_of_isSome hd_some]
      omega
    have hsucc : candPrefix d b kv (k + 1) = candPrefix d b kv k ++
        [.query (d ⟨k, hk⟩), .delete (d ⟨k, hk⟩), .insert (b ⟨k, hk⟩) (kv (b ⟨k, hk⟩)).val] := by
      rw [candPrefix, List.take_add_one, List.getElem?_eq_getElem (by simpa using hk)]
      simp [candPrefix]
    dsimp only [specState]
    rw [hsucc, ← List.append_assoc, StateTransitionSpec.validHistory_append,
      (Dynamic.spec U V n).run_append (Dictionary.empty U) pref_k]
    refine ⟨⟨hvh_k, trivial, trivial, ⟨Or.inl hcard_del, (kv (b ⟨k, hk⟩)).isLt⟩, trivial⟩,
      (Dictionary.card_dom_insert_le (Function.update s_k (d ⟨k, hk⟩) none) (b ⟨k, hk⟩)
        (kv (b ⟨k, hk⟩)).val).trans hcard_del, hP_s⟩

section DeletionTest

variable {U V n t₀ m cells w : ℕ}
  {D_det : IndexedScheme (Dynamic.Op U) Dynamic.Op.Result cells w}
  (hcorr : ∀ ops ∈ validHistoriesUpTo U V n (4 * n + 1),
    (D_det.runSeq ops).1 = ((Dynamic.spec U V n).run (Dictionary.empty U) ops).2)
  {pref_bef : List (Dynamic.Op U)} (hlen_bef : pref_bef.length = n + 3 * t₀) (ht : t₀ + m ≤ n)

include hcorr hlen_bef ht

private theorem queryOutAt_candPrefix_eq {d b : Fin m → Fin U} {kv : Fin U → Fin V} (r : Fin m)
    (hvh : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U)
      (pref_bef ++ candPrefix d b kv r.val)) :
    queryOutAt (D_det.runInterval (n + 3 * t₀) (D_det.runSeq pref_bef).2
        (candidateQueryDeleteInsertOps d b kv)).1 r.val =
      specState U V n (pref_bef ++ candPrefix d b kv r.val) (d r) := by
  have hlen_c : (candPrefix d b kv r.val).length = 3 * r.val := by
    rw [candPrefix, List.length_flatMap_of_forall_length_eq (k := 3) (fun _ _ => rfl),
      List.length_take, List.length_finRange, min_eq_left r.isLt.le, Nat.mul_comm]
  have hsplit : candidateQueryDeleteInsertOps d b kv = candPrefix d b kv r.val ++
      ([.query (d r), .delete (d r), .insert (b r) (kv (b r)).val] ++
        ((List.finRange m).drop (r.val + 1)).flatMap fun i =>
          [.query (d i), .delete (d i), .insert (b i) (kv (b i)).val]) := by
    simp only [candidateQueryDeleteInsertOps, candPrefix]
    conv_lhs => rw [← List.take_append_drop r.val (List.finRange m),
      List.drop_eq_getElem_cons (by simp [r.isLt])]
    simp [List.flatMap_append]
  have hlen_l := (D_det.length_runInterval_fst (n + 3 * t₀) (D_det.runSeq pref_bef).2
    (candPrefix d b kv r.val)).trans hlen_c
  have hmem : (D_det.runSeq (pref_bef ++ candPrefix d b kv r.val)).2 =
      (D_det.runInterval (n + 3 * t₀) (D_det.runSeq pref_bef).2 (candPrefix d b kv r.val)).2 := by
    rw [IndexedScheme.runSeq, IndexedScheme.runInterval_append, Nat.zero_add, hlen_bef]
    rfl
  have hdec := congrFun (decodeDict_runSeq_eq (M := 4 * n) hcorr hvh (by
    rw [List.length_append, hlen_bef, hlen_c]
    omega)) (d r)
  dsimp only [decodeDict] at hdec
  rw [hsplit, IndexedScheme.runInterval_append, hlen_c, queryOutAt,
    List.getElem?_append_right hlen_l.le]
  simpa [hlen_l, IndexedScheme.runInterval_cons, ← hmem, List.length_append, hlen_bef, hlen_c]
    using hdec

variable (hvh_bef : (Dynamic.spec U V n).ValidHistory (Dictionary.empty U) pref_bef)

include hvh_bef

/-- Any candidate deleted set passing `passesDeletionTest` lies inside `dom s₀ ∪ B`. -/
theorem subset_union_of_passesDeletionTest
    {C_after : Mem cells w} {mask : Finset (Fin cells)} {B D_cand : Finset (Fin U)}
    (hB : B.card = m) (hD : D_cand.card = m) {π σ : Equiv.Perm (Fin m)} {kv : Fin U → Fin V}
    (hpass : passesDeletionTest D_det (n + 3 * t₀)
      (mixMem (D_det.runSeq pref_bef).2 C_after mask) mask B hB π σ kv D_cand hD) :
    D_cand ⊆ Dictionary.dom ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1 ∪ B := by
  set d_c := orderSubset D_cand hD σ
  have hrun_eq := (D_det.runInterval_eq_of_eq_on_probedCellsInterval (n + 3 * t₀)
    (candidateQueryDeleteInsertOps d_c (orderSubset B hB π) kv)
    fun _ hj => (mixMem_of_mem (hpass.1 hj)).symm).1
  have hind := candPrefix_run_inv (d := d_c) (b := orderSubset B hB π) (kv := kv) hvh_bef
    (P := fun k s => Dictionary.dom s ⊆ Dictionary.dom (specState U V n pref_bef) ∪ B ∧
      ∀ r : Fin m, r.val < k → d_c r ∈ Dictionary.dom (specState U V n pref_bef) ∪ B)
    ⟨Finset.subset_union_left, fun _ hr => (Nat.not_lt_zero _ hr).elim⟩
    (fun k hk hvh_k _ ⟨hdom_k, hmem_k⟩ => by
      let r₀ : Fin m := ⟨k, hk⟩
      have hsome : (specState U V n (pref_bef ++ candPrefix d_c (orderSubset B hB π) kv k)
          (d_c r₀)).isSome := by
        rw [← queryOutAt_candPrefix_eq hcorr hlen_bef ht r₀ hvh_k, hrun_eq]
        exact hpass.2 r₀
      refine ⟨hsome, ?_, fun r hr => (Nat.lt_succ_iff_lt_or_eq.mp hr).elim (hmem_k r) fun heq =>
        (Fin.ext heq : r = r₀) ▸ hdom_k (Dictionary.mem_dom_iff_isSome.mpr hsome)⟩
      rw [Dictionary.dom_insert, Dynamic.dom_delete]
      exact Finset.insert_subset (Finset.mem_union_right _ (orderSubset_mem B hB π r₀))
        ((Finset.erase_subset _ _).trans hdom_k)) m le_rfl
  intro x hx
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (image_orderSubset D_cand hD σ ▸ hx)
  exact hind.2.2.2 r r.isLt

/-- The true deleted set passes `passesDeletionTest` and its queries recover `kv` on `D`. -/
theorem passesDeletionTest_and_queryOutAt_eq
    {B D : Finset (Fin U)} (hB : B.card = m) (hD : D.card = m) {kv : Fin U → Fin V}
    (hs₀_val : ∀ u ∈ D,
      ((Dynamic.spec U V n).run (Dictionary.empty U) pref_bef).1 u = some (kv u).val)
    {C_after : Mem cells w} {mask : Finset (Fin cells)} {π σ : Equiv.Perm (Fin m)}
    (hmask : D_det.probedCellsInterval (n + 3 * t₀) (D_det.runSeq pref_bef).2
      (candidateQueryDeleteInsertOps (orderSubset D hD σ) (orderSubset B hB π) kv) ⊆ mask) :
    let C_mix := mixMem (D_det.runSeq pref_bef).2 C_after mask
    let ops_B := candidateQueryDeleteInsertOps (orderSubset D hD σ) (orderSubset B hB π) kv
    passesDeletionTest D_det (n + 3 * t₀) C_mix mask B hB π σ kv D hD ∧
      ∀ r : Fin m, queryOutAt (D_det.runInterval (n + 3 * t₀) C_mix ops_B).1 r.val =
        some (kv (orderSubset D hD σ r)).val := by
  dsimp only
  set d := orderSubset D hD σ
  set ops_B := candidateQueryDeleteInsertOps d (orderSubset B hB π) kv
  obtain ⟨hout_eq, _, hcells_eq, _⟩ :=
    runInterval_mixMem_eq_of_probedCellsInterval_subset D_det (n + 3 * t₀)
      (D_det.runSeq pref_bef).2 C_after mask ops_B hmask
  have hind := candPrefix_run_inv (d := d) (b := orderSubset B hB π) (kv := kv) hvh_bef
    (P := fun k s => ∀ r : Fin m, k ≤ r.val → s (d r) = some (kv (d r)).val)
    (fun r _ => hs₀_val (d r) (orderSubset_mem D hD σ r))
    (fun k hk _ _ hval_k => by
      let r₀ : Fin m := ⟨k, hk⟩
      refine ⟨(hval_k r₀ le_rfl).symm ▸ rfl, fun r hr => ?_⟩
      have hne_d : d r ≠ d r₀ := fun heq => Nat.ne_of_gt hr (congrArg Fin.val (d.injective heq))
      by_cases hdb : d r = orderSubset B hB π r₀
      · simp [hdb, r₀]
      · rw [Function.update_of_ne hdb, Function.update_of_ne hne_d]
        exact hval_k r (Nat.le_of_succ_le hr))
  have hq_eq (r : Fin m) :
      queryOutAt (D_det.runInterval (n + 3 * t₀)
        (mixMem (D_det.runSeq pref_bef).2 C_after mask) ops_B).1 r.val = some (kv (d r)).val := by
    obtain ⟨hvh_r, _, hval_r⟩ := hind r.val r.isLt.le
    rw [hout_eq, queryOutAt_candPrefix_eq hcorr hlen_bef ht r hvh_r]
    exact hval_r r le_rfl
  exact ⟨⟨hcells_eq ▸ hmask, fun r => (hq_eq r).symm ▸ rfl⟩, hq_eq⟩

end DeletionTest

/-! ### Structured observation/target records and orbit-averaging entropy lower bound -/

/-- Publicly shared insertion and deletion order permutations in the Section 5 encoding game. -/
@[ext] structure InnerObs (m : ℕ) where
  /-- Order permutation of the `m` segment-inserted keys. -/
  insPerm : Equiv.Perm (Fin m)
  /-- Order permutation of the `m` segment-deleted keys. -/
  delPerm : Equiv.Perm (Fin m)
  deriving DecidableEq

instance (m : ℕ) : Fintype (InnerObs m) :=
  Fintype.ofEquiv (Equiv.Perm (Fin m) × Equiv.Perm (Fin m))
    ⟨fun p => ⟨p.1, p.2⟩, fun o => (o.insPerm, o.delPerm), fun _ => rfl, fun _ => rfl⟩

private theorem card_innerObs (m : ℕ) : Fintype.card (InnerObs m) = m.factorial * m.factorial := by
  simpa only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin] using
    Fintype.card_congr (⟨fun o => (o.insPerm, o.delPerm), fun p => ⟨p.1, p.2⟩,
      fun _ => rfl, fun _ => rfl⟩ : InnerObs m ≃ Equiv.Perm (Fin m) × Equiv.Perm (Fin m))

/-- Target record `(K, D, A, B, kv|_{K ∪ B})` reconstructed by the Section 5 decoder. -/
@[ext] structure InnerTgt (U V : ℕ) where
  /-- Active key set immediately before the segment. -/
  K : Finset (Fin U)
  /-- Keys deleted during the segment. -/
  D : Finset (Fin U)
  /-- Keys inserted during the segment. -/
  A : Finset (Fin U)
  /-- Candidate replacement key set `B`. -/
  B : Finset (Fin U)
  /-- Key-value restriction `kv|_{K ∪ B}`. -/
  kv : Fin U → Option (Fin V)

instance (U V : ℕ) : Finite (InnerTgt U V) :=
  Finite.of_injective (fun t : InnerTgt U V => (t.K, t.D, t.A, t.B, t.kv))
    fun t₁ t₂ h => by
      cases t₁
      cases t₂
      simp_all

/-- Shared order observation `(insPerm, delPerm)` extracted from `(s, B)`. -/
@[expose] noncomputable def innerObs {U V n : ℕ} (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n) :
    HardKeyValSeed U V n × Finset (Fin U) → InnerObs m
  | (s, _) =>
    { insPerm := (embSetPermEquiv (Fin U) m (segInsertedKeys s.keys t₀ m ht₀)).2
      delPerm := (embSetPermEquiv (Fin U) m (segDeletedKeys s.keys s.delPerm t₀ m ht₀)).2 }

open Classical in
/-- Reconstructed target record `(K, D, A, B, kv|_{K ∪ B})` extracted from `(s, B)`. -/
@[expose] def innerTgt {U V n : ℕ} (t₀ m : ℕ) (ht₀ : t₀ + m ≤ n) :
    HardKeyValSeed U V n × Finset (Fin U) → InnerTgt U V
  | (s, B) =>
    let K := s.activeKeys t₀ (Nat.le_of_add_right_le ht₀)
    { K := K
      D := Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)
      A := s.insertedSet t₀ m ht₀
      B := B
      kv := fun u => if u ∈ K ∪ B then some (s.kv u) else none }

private theorem inner_orbit_card_mul_eq {U V n m g : ℕ}
    (hU : n + (2 * m - g) ≤ U) (hm_n : m ≤ n) (hg : g ≤ m) :
    ((n - m).factorial * (m - g).factorial * (U - (n + 2 * m - g)).factorial * V ^ (U - (n + m))) *
        (m.factorial * m.factorial *
          (U.choose n * n.choose m * (U - n).choose m * (U - n - m).choose (m - g) * V ^ (n + m))) =
      U.factorial * V ^ U := by
  have h4 := Nat.choose_mul_factorial_mul_factorial (show m - g ≤ U - n - m by omega)
  rw [show U - n - m - (m - g) = U - (n + 2 * m - g) by omega] at h4
  rw [← Nat.choose_mul_factorial_mul_factorial (show n ≤ U by omega),
    ← Nat.choose_mul_factorial_mul_factorial (show m ≤ n by omega),
    ← Nat.choose_mul_factorial_mul_factorial (show m ≤ U - n by omega), ← h4,
    show V ^ U = V ^ (U - (n + m)) * V ^ (n + m) by rw [← pow_add, Nat.sub_add_cancel (by omega)]]
  ring

private theorem eq_on_emb_of_map_eq {U m : ℕ} {e : Fin m ↪ Fin U} {τ₁ τ₂ : Equiv.Perm (Fin U)}
    (himg : Finset.univ.image (e.trans τ₁.toEmbedding) =
      Finset.univ.image (e.trans τ₂.toEmbedding))
    (hp : (embSetPermEquiv (Fin U) m (e.trans τ₁.toEmbedding)).2 =
      (embSetPermEquiv (Fin U) m (e.trans τ₂.toEmbedding)).2)
    {x : Fin U} (hx : x ∈ Finset.univ.image e) : τ₁ x = τ₂ x := by
  obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hx
  exact DFunLike.congr_fun ((embSetPermEquiv (Fin U) m).injective
    (Prod.ext (Subtype.ext (by rwa [embSetPermEquiv_fst, embSetPermEquiv_fst])) hp)) r

open Classical in
private theorem card_innerOrbit_filter_le {U V n t₀ m g : ℕ} [NeZero V] (ht₀ : t₀ + m ≤ n)
    (s : HardKeyValSeed U V n) {B₀ : Finset (Fin U)} (hB₀_c : B₀.card = m)
    (hB₀K₀ : Disjoint B₀ (s.activeKeys t₀ (Nat.le_of_add_right_le ht₀)))
    (hAB₀ : (s.insertedSet t₀ m ht₀ ∩ B₀).card = g) (obs : InnerObs m) (tgt : InnerTgt U V)
    (γ₀ : Equiv.Perm (Fin U) × (Fin U → Fin V)) :
    let f (γ : Equiv.Perm (Fin U) × (Fin U → Fin V)) :=
      (innerObs t₀ m ht₀ (actSeed8Equiv γ.1 γ.2 s, B₀.map γ.1.toEmbedding),
        innerTgt t₀ m ht₀ (actSeed8Equiv γ.1 γ.2 s, B₀.map γ.1.toEmbedding))
    f γ₀ = (obs, tgt) →
      (Finset.univ.filter fun γ => f γ = (obs, tgt)).card ≤
        (n - m).factorial * (m - g).factorial * (U - (n + 2 * m - g)).factorial *
          V ^ (U - (n + m)) := by
  intro f hγ₀
  set K₀ := s.activeKeys t₀ (Nat.le_of_add_right_le ht₀)
  set D₀ := Finset.univ.image (segDeletedKeys s.keys s.delPerm t₀ m ht₀)
  set A₀ := s.insertedSet t₀ m ht₀
  set F := Finset.univ.filter fun γ => f γ = (obs, tgt)
  let mkEnc : ↥F → Equiv.Perm ↥(K₀ \ D₀) × Equiv.Perm ↥(B₀ \ A₀) ×
      Equiv.Perm ↥(Finset.univ \ (K₀ ∪ (A₀ ∪ B₀))) × (↥(Finset.univ \ (K₀ ∪ B₀)) → Fin V)
    | ⟨⟨τ, δ⟩, hγ⟩ =>
      let ⟨hK, hD, hA, hB, _⟩ :=
        InnerTgt.ext_iff.mp (congrArg Prod.snd ((Finset.mem_filter.mp hγ).2.trans hγ₀.symm))
      let aux {S : Finset (Fin U)} (hS : S.map τ.toEmbedding = S.map γ₀.1.toEmbedding) (x) :
          γ₀.1.symm (τ x) ∈ S ↔ x ∈ S := by
        rw [← Finset.mem_map_equiv, ← hS, Finset.mem_map_equiv, Equiv.symm_apply_apply]
      let hK' := aux (S := K₀) (by simpa only [f, innerTgt, actSeed8Equiv_activeKeys] using hK)
      let hD' := aux (S := D₀) (by simpa only [f, innerTgt, actSeed8Equiv_deletedSet] using hD)
      let hA' := aux (S := A₀) (by simpa only [f, innerTgt, actSeed8Equiv_insertedSet] using hA)
      (Equiv.Perm.subtypePerm (τ.trans γ₀.1.symm) (by simp [hK', hD']),
       Equiv.Perm.subtypePerm (τ.trans γ₀.1.symm) (by simp [aux hB, hA']),
       Equiv.Perm.subtypePerm (τ.trans γ₀.1.symm) (by simp [hK', hA', aux hB]),
       fun u => δ (τ u.val))
  have hinj : Function.Injective mkEnc := fun ⟨⟨τ₁, δ₁⟩, h₁⟩ ⟨⟨τ₂, δ₂⟩, h₂⟩ heq => by
    obtain ⟨hkd, hba, hout, hδ⟩ := by simpa only [mkEnc, Prod.mk.injEq] using heq
    have h₁₂ := (Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm
    simp only [f, Prod.mk.injEq, InnerObs.ext_iff, InnerTgt.ext_iff, innerObs, innerTgt,
      HardKeyValSeed.insertedSet, actSeed8Equiv_segInserted, actSeed8Equiv_segDeleted,
      actSeed8Equiv_activeKeys] at h₁₂
    obtain ⟨⟨hi, hd⟩, _, hD, hA, _, hkv⟩ := h₁₂
    have hτ : τ₁ = τ₂ := Equiv.ext fun x => by
      by_cases hxD : x ∈ D₀
      · exact eq_on_emb_of_map_eq hD hd hxD
      by_cases hxA : x ∈ A₀
      · exact eq_on_emb_of_map_eq hA hi hxA
      refine γ₀.1.symm.injective ?_
      by_cases hxK : x ∈ K₀
      · exact congrArg Subtype.val (DFunLike.congr_fun hkd ⟨x, by simp [hxK, hxD]⟩)
      by_cases hxB : x ∈ B₀
      · exact congrArg Subtype.val (DFunLike.congr_fun hba ⟨x, by simp [hxB, hxA]⟩)
      exact congrArg Subtype.val (DFunLike.congr_fun hout ⟨x, by simp [hxK, hxA, hxB]⟩)
    subst hτ
    refine Subtype.ext (Prod.ext rfl (funext fun u => ?_))
    by_cases hx : τ₁.symm u ∈ s.activeKeys t₀ (Nat.le_of_add_right_le ht₀) ∪ B₀
    · exact add_left_cancel (by
        simpa only [← Finset.map_union, Finset.mem_map_equiv, hx, ↓reduceIte, actSeed8Equiv,
          Equiv.coe_fn_mk, Option.some.injEq] using congrFun hkv u)
    · simpa using congrFun hδ ⟨τ₁.symm u, by simpa [K₀] using hx⟩
  refine (Fintype.card_coe F ▸ Fintype.card_le_of_injective mkEnc hinj).trans_eq ?_
  simp only [Fintype.card_prod, Fintype.card_perm, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, mul_assoc]
  congr! 4 <;> finset_card [segDeletedKeys_subset_activeKeys s ht₀, card_activeKeys s _,
    card_deletedSet s ht₀, card_insertedSet s ht₀, hB₀_c, hAB₀, hB₀K₀.symm,
    Finset.disjoint_union_right.mpr ⟨(disjoint_insertedSet_activeKeys s ht₀).symm, hB₀K₀.symm⟩]

open Classical in
/-- Orbit-averaging conditional-entropy lower bound for `innerTgt` given `innerObs` after
conditioning an equivariant fixed-intersection pool slice on any positive-probability event `W`. -/
theorem logb_prob_add_logb_innerPool_le_conditionalEntropy {U V n t₀ m g P : ℕ}
    (hU : 2 * n ≤ U) (hV : 1 ≤ V) {ht₀ : t₀ + m ≤ n}
    (ctx : PoolCtx U V n t₀ m g P ht₀) (W : HardKeyValSeed U V n × Finset (Fin U) → Bool)
    (hW0 : ((innerPoolDist hU hV ctx.Fg ctx.hne).map W) true ≠ 0) :
    let μ := innerPoolDist hU hV ctx.Fg ctx.hne
    let p := PMF.conditionalSnd (μ.map fun sb => (W sb, sb)) true
    Real.logb 2 (((μ.map W) true).toReal) + Real.logb 2
        ((U.choose n * n.choose m * (U - n).choose m *
          (U - n - m).choose (m - g) * V ^ (n + m) : ℕ) : ℝ) ≤
      PMF.conditionalEntropy (p.map fun sb => (innerObs t₀ m ht₀ sb, innerTgt t₀ m ht₀ sb)) := by
  intro μ p
  let _ : NeZero V := ⟨by omega⟩
  let s₀ : HardKeyValSeed U V n := ⟨Fin.castLEEmb (by omega), fun _ => ⟨0, hV⟩, 1⟩
  obtain ⟨B₀, hB₀⟩ := ctx.hne s₀
  obtain ⟨hB₀_pow, hAB₀⟩ := Finset.mem_filter.mp (ctx.hFg s₀ ▸ hB₀)
  obtain ⟨hB₀_pool, hB₀_c⟩ := Finset.mem_powersetCard.mp hB₀_pow
  have hg : g ≤ m := hAB₀ ▸ (Finset.card_le_card Finset.inter_subset_right).trans_eq hB₀_c
  have hU_cov : n + (2 * m - g) ≤ U := by
    have := Finset.card_le_univ (ctx.pool s₀ ∪ s₀.activeKeys t₀ (Nat.le_of_add_right_le ht₀))
    have := Finset.card_le_card (Finset.union_subset (ctx.hA s₀) hB₀_pool)
    finset_card [ctx.hdisj s₀, ctx.hcard s₀, card_activeKeys s₀ _, card_insertedSet s₀ ht₀,
      hB₀_c, hAB₀]
  set f := fun sb => (innerObs t₀ m ht₀ sb, innerTgt t₀ m ht₀ sb)
  set M_nat :=
    U.choose n * n.choose m * (U - n).choose m * (U - n - m).choose (m - g) * V ^ (n + m)
  set M_all := m.factorial * m.factorial * M_nat
  have hM_nat : 0 < M_nat := by
    refine mul_pos (mul_pos (mul_pos (mul_pos ?_ ?_) ?_) ?_) (Nat.pow_pos hV) <;>
      exact Nat.choose_pos (by omega)
  have hM_all : 0 < M_all := by positivity
  have h1 := logb_prob_add_logb_le_conditionalEntropy_of_fiber_le μ W (fun _ => ()) f
    (Nat.cast_pos.mpr hM_all) hW0 fun () ⟨obs, tgt⟩ =>
      PMF.toReal_map_pair_le_div_nat_of_orbit_bound μ (fun _ => ()) f () (obs, tgt)
        (fun γ : Equiv.Perm (Fin U) × (Fin U → Fin V) =>
          (actSeed8Equiv γ.1 γ.2).prodCongr γ.1.finsetCongr) hM_all
        (fun γ ⟨s, B⟩ _ => toReal_innerPoolDist_actSeed8Equiv hU hV ctx γ.1 γ.2 s B)
        fun ⟨s, B₀⟩ hsupp ⟨γ₀, _, hγ₀⟩ => by
          simp only [true_and, Finset.filter_true, Finset.card_univ]
          obtain ⟨hB₀_pow, hAB₀⟩ :=
            Finset.mem_filter.mp (ctx.hFg s ▸ mem_support_innerPoolDist_iff.mp hsupp)
          obtain ⟨hB₀_pool, hB₀_c⟩ := Finset.mem_powersetCard.mp hB₀_pow
          refine (Nat.mul_le_mul_right M_all (card_innerOrbit_filter_le ht₀ s hB₀_c
            ((ctx.hdisj s).mono_left hB₀_pool) hAB₀ obs tgt γ₀ hγ₀)).trans_eq ?_
          rw [inner_orbit_card_mul_eq hU_cov (by omega) hg, Fintype.card_prod, Fintype.card_perm,
            Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  dsimp only at h1
  rw [show (p.map fun sb => ((), f sb)) = (p.map f).map ((), ·) by
      simp [_root_.PMF.map_comp, Function.comp_def], PMF.conditionalEntropy_map_const,
    show (M_all : ℝ) = ((m.factorial * m.factorial : ℕ) : ℝ) * (M_nat : ℝ) by simp [M_all],
    Real.logb_mul (by positivity) (Nat.cast_pos.mpr hM_nat).ne', ← card_innerObs] at h1
  rw [PMF.conditionalEntropy]
  linarith [PMF.entropy_le_log_card ((p.map f).map Prod.fst)]

end Cslib.DataStructure.Dictionary.CellProbe.InnerGame.Internal
