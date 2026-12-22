/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Pebbling.LiftedCNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
import CslibFrontier.Computability.Communication.Lifting.IndexBlock
import CslibFrontier.Foundations.Relation.TopologicalOrder
import CslibFrontier.Logics.Propositional.CNF.Eval
import CslibFrontier.Logics.Propositional.Resolution.Blocking

/-!
# Short Resolution refutations of index-lifted pebbling

The proof follows the digraph in topological order. At each vertex it derives
a family of clauses forcing its block to read true. Only the vertex and its
parents are queried in this local derivation. Previously derived clauses are
reused without charging for a copy of their derivations.

## Main result

* `Cslib.Pebbling.refutableInSize_lifted_pebblingCNF` gives a linear bound on the
  number of Resolution lines for fixed indegree and fixed pointer length.
-/

namespace Cslib.Pebbling

open Logic.PL Communication.Lifting Finset

variable {V : Type*} [Fintype V] {n k : ℕ} (G : Digraph V) (t : V) (e : V ≃ Fin n)
    (b : ℕ)

private def Forced (ls : List (Clause (liftedVar n b))) (v : V) : Prop :=
  ∀ σ, read b σ (e v) = false → ∃ c ∈ ls, Clause.Blocks c (block b (e v)) σ

private theorem force_vertex (hk : ∀ v, {u | G.Adj u v}.ncard ≤ k)
    (v : V) {ls : List (Clause (liftedVar n b))}
    (hp : (liftedCNF (pebblingCNF G t e) b).IsProof ls)
    (hprev : ∀ u, G.Adj u v → Forced e b ls u) :
    ∃ L, (liftedCNF (pebblingCNF G t e) b).IsProof L ∧ ls ⊆ L ∧
      L.length ≤ ls.length + 2 ^ ((k + 1) * (b + 2 ^ b) + 1) ∧ Forced e b L v := by
  classical
  let P := {u | G.Adj u v}.toFinset
  let T := P.biUnion fun u => block b (e u)
  have hP : #P ≤ k := by
    unfold P
    rw [Set.toFinset_card]
    simpa only [Set.ncard_ofPred, Nat.card_eq_fintype_card] using! hk v
  have ht : #T ≤ k * (b + 2 ^ b) := by
    refine card_biUnion_le.trans ?_
    simp only [card_block, sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hP
  have h (σ) (hσ : read b σ (e v) = false) :
      ∃ c, (c ∈ liftedCNF (pebblingCNF G t e) b ∨ c ∈ ls) ∧
        Clause.Blocks c (T ∪ block b (e v)) σ := by
    by_cases hall : ∀ u, G.Adj u v → read b σ (e u) = true
    · have he := (pebblingRule_eval G t e (some v) (read b σ)).mpr ⟨hσ, hall⟩
      obtain ⟨d, hd, hv, hs⟩ := local_falsified _
        ((mem_pebblingCNF G t e _).mpr ⟨some v, rfl⟩) σ he
      refine ⟨d, .inl hd, fun l hl => ⟨?_, (Clause.eval_eq_false_iff _ _).mp hv l hl⟩⟩
      obtain ⟨i, hi, hli⟩ := mem_biUnion.mp (hs l hl)
      simp only [pebblingRule, List.map_cons, List.mem_toFinset, List.mem_cons,
        List.map_map, List.mem_map, Function.comp_apply, mem_toList] at hi
      rcases hi with rfl | ⟨u, hu, rfl⟩
      · exact mem_union_right _ hli
      · exact mem_union_left _ (mem_biUnion.mpr ⟨u, hu, hli⟩)
    · push Not at hall
      obtain ⟨u, hu, hfalse⟩ := hall
      obtain ⟨c, hc, hblock⟩ := hprev u hu σ (Bool.eq_false_iff.mpr hfalse)
      refine ⟨c, .inr hc, fun l hl => ?_⟩
      obtain ⟨hm, he⟩ := hblock _ hl
      exact ⟨mem_union_left _ (mem_biUnion.mpr ⟨u, by simpa [P] using hu, hm⟩), he⟩
  obtain ⟨L, hL, hsub, hlen, hforce⟩ :=
    hp.block_all T (block b (e v)) (fun σ => read b σ (e v))
      (fun _ _ => read_eq_of_agree b (e v)) h
  refine ⟨L, hL, hsub, hlen.trans (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) ?_) _),
    hforce⟩
  rw [card_block, Nat.add_mul, one_mul]
  omega

/-- Every index-lifted pebbling CNF on an acyclic graph of indegree at most `k`
has a Resolution refutation with at most `2 ^ ((k+1) * (b+2^b) + 1)` lines per
original clause. The proof uses no weakening and no auxiliary variables. -/
public theorem refutableInSize_lifted_pebblingCNF (hw : WellFounded G.Adj)
    (hk : ∀ v, {u | G.Adj u v}.ncard ≤ k) (b : ℕ) :
    (liftedCNF (pebblingCNF G t e) b).RefutableInSize
      ((n + 1) * 2 ^ ((k + 1) * (b + 2 ^ b) + 1)) := by
  classical
  let φ := liftedCNF (pebblingCNF G t e) b
  let C := 2 ^ ((k + 1) * (b + 2 ^ b) + 1)
  have aux (U : Finset V) (ls : List (Clause (liftedVar n b)))
      (hp : φ.IsProof ls) (hd : ∀ v ∉ U, Forced e b ls v) :
      ∃ L, φ.IsProof L ∧ L.length ≤ ls.length + U.card * C ∧ ∀ v, Forced e b L v := by
    induction U using Finset.strongInductionOn generalizing ls with
    | _ U ih =>
      rcases U.eq_empty_or_nonempty with he | hne
      · exact ⟨ls, hp, by simp [he], fun v => hd v (by simp [he])⟩
      obtain ⟨v, hv, hmin⟩ :=
        Cslib.ForMathlib.Relation.Acyclic.exists_minimal_mem hw.transGen.irrefl hne
      obtain ⟨L, hL, hsub, hl, hforce⟩ := force_vertex G t e b hk v hp
        (fun u huv => hd u (fun hu => hmin u hu (.single huv)))
      obtain ⟨M, hM, hm, hall⟩ := ih (U.erase v) (erase_ssubset hv) L hL (by
        intro u h
        by_cases he : u = v
        · exact he.symm ▸ hforce
        · intro σ hσ
          obtain ⟨c, hc, hb⟩ := hd u (fun p => h (mem_erase.mpr ⟨he, p⟩)) σ hσ
          exact ⟨c, hsub hc, hb⟩)
      refine ⟨M, hM, ?_, hall⟩
      change L.length ≤ ls.length + C at hl
      rw [← card_erase_add_one hv, Nat.succ_mul]
      omega
  obtain ⟨L, hL, hl, hall⟩ := aux univ [] .nil (by simp)
  rw [card_univ, Fintype.card_congr e, Fintype.card_fin] at hl
  obtain ⟨M, hM, _, hm, c, hc, hb⟩ :=
    hL.block_pattern (block b (e t)) ∅ (fun _ => false) (by simp) (by
      intro σ _
      rw [union_empty]
      cases hσ : read b σ (e t) with
      | false =>
        obtain ⟨d, hd, hblock⟩ := hall t σ hσ
        exact ⟨d, .inr hd, hblock⟩
      | true =>
        have he := (pebblingRule_eval G t e none (read b σ)).mpr hσ
        obtain ⟨d, hd, hv, hs⟩ := local_falsified _
          ((mem_pebblingCNF G t e _).mpr ⟨none, rfl⟩) σ he
        refine ⟨d, .inl hd, fun l hl => ⟨?_, (Clause.eval_eq_false_iff _ _).mp hv l hl⟩⟩
        simpa [pebblingRule] using hs l hl)
  have hc' : c = [] :=
    List.eq_nil_iff_forall_not_mem.mpr fun _ h => notMem_empty _ (hb _ h).1
  refine ⟨M, hM, hc' ▸ hc, ?_⟩
  have hs : 2 ^ ((block b (e t)).card + 1) ≤ C := by
    unfold C
    rw [card_block]
    exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.le_mul_of_pos_left _ (by omega)))
  change M.length ≤ (n + 1) * C
  rw [Nat.succ_mul]
  simp only [List.length_nil, zero_add] at hl
  omega

end Cslib.Pebbling
