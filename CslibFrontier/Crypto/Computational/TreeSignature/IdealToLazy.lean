/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.TreeSignature.Reduction
import CslibFrontier.Crypto.Computational.TreeSignature.Handlers
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Iteration.Chain
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# Ideal-to-lazy coin hybrid for stateless tree signatures

Proves the first post-PRF game hop toward [BonehShoup2023], Section 14.6.3, Theorem 14.6, p. 600
(binary case `q = 2`): replacing the uniform random function supplying coins in `treeIdealGame`
with lazy node keys and edge signatures plus leaf-collision aborts (`lazyTreeGame`) loses at most
`(Q ^ 2 : ℝ≥0) / 2 ^ (depth n + 1)` across any `Q`-query adversary, whenever the coin-request
width `N n` covers all padded tree requests (`2 * depth n + 4 ≤ N n`) and seeded key/signature
coin budgets.

## Main results

* `Cslib.Crypto.TreeSignature.succProbability_treeIdealGame_le_lazy`: leaf-collision birthday
  bound between `treeIdealGame` and `lazyTreeGame`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 14.6.3, Theorem 14.6, p. 600.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace TreeSignature

private def treeBad {σ : Type} (s : TreeState σ) : Prop := s.log.bad = true

private noncomputable def unguardedTreeHandler {σ : Type} (depth : ℕ → ℕ) (n : ℕ)
    (body : TreeBody σ) (req : Unit × List Bool) : StateT (TreeState σ) PMF (List Bool) :=
  fun ⟨inner, ⟨queried, seenLeaves, bad⟩⟩ =>
    if req.2.length = n then
      (BitString.uniformList (depth n)).bind fun leaf =>
        let bad' := bad || seenLeaves.contains leaf
        let seen' := if bad' then seenLeaves else leaf :: seenLeaves
        (body leaf req.2 inner).map fun (sig, inner') =>
          (sig, ⟨inner', ⟨req.2 :: queried, seen', bad'⟩⟩)
    else PMF.pure ([], ⟨inner, ⟨req.2 :: queried, seenLeaves, bad⟩⟩)

private theorem identicalUntilBad_treeHandler {σ : Type} (depth : ℕ → ℕ) (n : ℕ)
    (body : TreeBody σ) :
    ProbOracleComp.IdenticalUntilBad
      (unguardedTreeHandler depth n body) (guardedTreeHandler depth n body) treeBad := by
  refine OracleComp.IdenticalUntilBad.probOracleComp ⟨?_, ?_, ?_⟩
  · rintro req ⟨_, ⟨_, seen, bad⟩⟩ hs a ⟨_, ⟨_, _, bad'⟩⟩ hs'
    simp only [unguardedTreeHandler, guardedTreeHandler,
      show bad = false from Bool.eq_false_iff.mpr hs, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> try rfl
    simp only [PMF.bind_apply]
    exact tsum_congr fun leaf => by
      cases seen.contains leaf <;> simp [PMF.map_apply, PMF.pure_apply,
        show bad' = false from Bool.eq_false_iff.mpr hs']
  all_goals
    rintro _ ⟨_, ⟨_, _, _⟩⟩ rfl _ hx
    first
      | simp only [unguardedTreeHandler, Bool.true_or, ↓reduceIte] at hx
      | simp only [guardedTreeHandler, ↓reduceIte] at hx
    split_ifs at hx <;> supp_cases hx <;> rfl

private theorem toOuterMeasure_bad_guardedTreeHandler_le {α σ : Type} (depth : ℕ → ℕ) (n Q : ℕ)
    (body : TreeBody σ) {prog : FunctionOracleComp Unit α} (hq : prog.IsQueryBounded Q) (inner : σ)
    (queried : List (List Bool)) :
    ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
        (guardedTreeHandler depth n body)) prog).run ⟨inner, ⟨queried, [], false⟩⟩).toOuterMeasure
        {x | treeBad x.2} ≤
      (((Q ^ 2 : ℝ≥0) / 2 ^ (depth n + 1) : ℝ≥0) : ℝ≥0∞) := by
  rw [← ProbOracleComp.runWith_eq_run_interpret]
  refine (ProbOracleComp.toOuterMeasure_bad_choose_two_le
    (fun s : TreeState σ => s.log.seenLeaves.length) ((1 : ℝ≥0∞) / 2 ^ depth n)
    (fun req ⟨_, ⟨_, seen, bad⟩⟩ hs => by
      simp only [guardedTreeHandler, show bad = false from Bool.eq_false_iff.mpr hs,
        Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · classical
        exact (Probability.PMF.toOuterMeasure_bind_le_add (BitString.uniformList (depth n)) _
          (seen.toFinset : Set (List Bool)) _ 0 fun leaf _ hnot => by simp_all [treeBad]).trans (by
          simpa only [add_zero] using (BitString.toOuterMeasure_uniformList_finset_le (depth n)
            seen.toFinset).trans (mul_le_mul_left (Nat.cast_le.mpr (List.toFinset_card_le seen)) _))
      · simp [PMF.toOuterMeasure_pure_apply, treeBad])
    (fun req ⟨_, ⟨_, seen, bad⟩⟩ hs x hx hxbad => by
      simp only [guardedTreeHandler, show bad = false from Bool.eq_false_iff.mpr hs,
        Bool.false_eq_true, ↓reduceIte] at hx
      split_ifs at hx
      · supp_cases hx with ⟨leaf, -, hx⟩
        rcases hx with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [treeBad] at hxbad ⊢
      · supp_cases hx
        exact Nat.le_succ _)
    hq (s := ⟨inner, ⟨queried, [], false⟩⟩) Bool.false_ne_true).trans ?_
  rw [List.length_nil, mul_zero, zero_add, mul_one_div, ENNReal.coe_div (by positivity),
    ENNReal.coe_pow, ENNReal.coe_pow, ENNReal.coe_natCast, ENNReal.coe_ofNat, pow_succ,
    ← ENNReal.mul_div_mul_right _ _ two_ne_zero ENNReal.ofNat_ne_top]
  exact ENNReal.div_le_div_right (by exact_mod_cast (Nat.choose_two_right Q ▸
    (Nat.div_mul_le_self ..).trans (pow_two Q ▸ Nat.mul_le_mul_left Q (Nat.sub_le Q 1)))) _

private abbrev CoinCache := List (List Bool × List Bool)

private noncomputable def lazyCoinRequest (M : ℕ) (x : List Bool) (L : ℕ) :
    StateT CoinCache PMF (List Bool) := fun cc =>
  (memoize (fun _ => BitString.uniformList M) (padRequest M x) cc).map
    fun out => (out.1.take L, out.2)

private noncomputable def lazyCoinHandler (M : ℕ) (r : Unit × List Bool) :
    StateT CoinCache PMF (List Bool) :=
  let req := coinRequestDecoder.decode r.2
  lazyCoinRequest M req.1 req.2

private theorem run_interpret_coinRequest (M : ℕ) (x : List Bool) (L : ℕ) (cc : CoinCache) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k)) (lazyCoinHandler M))
      (coinRequest x L)).run cc = lazyCoinRequest M x L cc := by
  rw [coinRequest, OracleComp.interpret_map, ProbOracleComp.interpret_query, StateT.run_map]
  dsimp only [StateT.run]
  simp only [lazyCoinHandler, coinRequestDecoder.decode_enc, lazyCoinRequest, pmf_norm,
    List.take_take, Nat.min_self]

private theorem eval_treeIdealGame_eq_lazyCoin (S : IndexedSignatureScheme) (T : S.Seeded)
    (depth N : ℕ → ℕ) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (treeIdealGame S T depth N adversary n) =
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k))
          (lazyCoinHandler (N n)))
        (simulateTreeGame S T depth adversary n)).run []).map Prod.fst := by
  let adapt (r : Unit × List Bool) :
      ProbOracleComp (fun _ : BitString (N n) => List Bool) (List Bool) :=
    List.take (coinRequestDecoder.decode r.2).2 <$>
      ProbOracleComp.query
        (BitString.ofList (N n) (padRequest (N n) (coinRequestDecoder.decode r.2).1))
  have hmem := RandomOracle.interpret_prob_eq_memoize_map (encBitString (N n)) List.ofFn
    (fun _ => PMF.uniformOfFintype (BitString (N n))) (fun _ => BitString.uniformList (N n))
    (fun _ => rfl) (OracleComp.interpret
      (OracleComp.sumHandler (fun k => ProbOracleComp.sample (ProbComp.unifFin k)) adapt)
      (simulateTreeGame S T depth adversary n))
  simp only [PMF.pi_uniformOfFintype, Probability.PMF.monad_bind_eq_bind, encBitString_apply,
    OracleComp.interpret_interpret, OracleComp.interpret_sumHandler,
    ProbOracleComp.interpret_sample, ProbComp.unifFin, OracleComp.interpret_query] at hmem
  rw [treeIdealGame, ProbComp.eval_bind, ProbComp.eval_uniform]
  refine (PMF.bind_congr_on_support _ _ _ fun table _ => ?_).trans
    (hmem.trans (congrArg (PMF.map Prod.fst) ?_))
  · rw [show tableCoins (N n) table = coinsOf (randomCoinOracle (N n) table) by
          funext _ _ _
          simp only [coinsOf, randomCoinOracle, coinRequestDecoder.decode_enc, tableCoins],
      ← evalDet_simulateTreeGame
        (fun _ _ => by
          simp only [randomCoinOracle, coinRequestDecoder.decode_enc, List.length_take_le])
        adversary n [], ← eval_interpret_eq_evalDet, ProbOracleComp.eval_interpret]
    exact congrArg (fun h => OracleComp.interpret h _) (funext fun
      | .inl _ => rfl
      | .inr r => by simp only [adapt, interp_norm, pmf_norm, randomCoinOracle,
          randomFunctionOracle, length_padRequest, ↓reduceIte])
  · congr 3
    funext r cc
    simp only [adapt, interp_norm, pmf_norm, BitString.ofFn_ofList (length_padRequest (N n) _),
      lazyCoinHandler, lazyCoinRequest]
    rfl

private noncomputable def coinSignBody (S : IndexedSignatureScheme) (T : S.Seeded)
    (depth : ℕ → ℕ) (M n : ℕ) : TreeBody CoinCache :=
  fun leaf msg cc =>
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k)) (lazyCoinHandler M))
      (do
        let ⟨node, (_, sk), certs⟩ ← certifyO S T depth n leaf
        let σ ← signAtO S T node sk (leaf.getLastD false).toNat msg
        return encodeSignature leaf certs σ)).run cc

/-- Combined state of the ideal-to-lazy coupling: lazy random-function coin table paired with the
lazy node-key and edge-signature caches. -/
private structure JointInner where
  coins : CoinCache
  caches : LazyCaches

private noncomputable def jointNodeKey (S : IndexedSignatureScheme) (T : S.Seeded) (M n : ℕ)
    (path : List Bool) (st : CoinCache × NodeKeyCache) :
    PMF ((List Bool × List Bool) × (CoinCache × NodeKeyCache)) :=
  (lazyCoinRequest M (keyInput path) (T.keyGenBudget n) st.1).map fun out =>
    let key := T.keyGenWith n out.1
    let nodes' := match st.2.lookup path with | some _ => st.2 | none => (path, key) :: st.2
    (key, (out.2, nodes'))

private noncomputable def jointSignAt (S : IndexedSignatureScheme) (T : S.Seeded) (M : ℕ)
    (path sk : List Bool) (b : Bool) (msg : List Bool) (st : CoinCache × EdgeSigCache) :
    PMF (List Bool × (CoinCache × EdgeSigCache)) :=
  (lazyCoinRequest M (signInput path b.toNat) (T.signBudget sk b.toNat msg) st.1).map fun out =>
    let σ := T.signWith sk b.toNat msg out.1
    let edges' := match st.2.lookup (path, b.toNat) with
      | some _ => st.2 | none => ((path, b.toNat), σ) :: st.2
    (σ, (out.2, edges'))

private noncomputable def jointCertifyStep (S : IndexedSignatureScheme) (T : S.Seeded) (M n : ℕ)
    (leaf : List Bool) (st : CoinCache × LazyCertState) : PMF (CoinCache × LazyCertState) := do
  let (cc, ⟨⟨node, (_, sk), certs⟩, ⟨nodes, edges⟩⟩) := st
  let bit := leaf.getD node.length false
  let childPath := node ++ [bit]
  let (child, (cc', nodes')) ← jointNodeKey S T M n childPath (cc, nodes)
  (jointSignAt S T M node sk bit child.1 (cc', edges)).map fun (σ, (cc'', edges')) =>
    (cc'', ⟨⟨childPath, child, certs ++ [(child.1, σ)]⟩, ⟨nodes', edges'⟩⟩)

private noncomputable def jointCertify (S : IndexedSignatureScheme) (T : S.Seeded)
    (depth : ℕ → ℕ) (M n : ℕ) (leaf : List Bool) (st : JointInner) :
    PMF (CoinCache × LazyCertState) := do
  let (root, (cc₀, nodes₀)) ← jointNodeKey S T M n [] (st.coins, st.caches.nodes)
  Nat.iterate (fun m => m.bind (jointCertifyStep S T M n leaf)) (depth n - 1)
    (PMF.pure (cc₀, ⟨⟨[], root, []⟩, ⟨nodes₀, st.caches.edges⟩⟩))

private noncomputable def jointCoinBody (S : IndexedSignatureScheme) (T : S.Seeded)
    (depth : ℕ → ℕ) (M n : ℕ) : TreeBody JointInner :=
  fun leaf msg st =>
    (jointCertify S T depth M n leaf st).bind fun
      (cc', ⟨⟨node, (_, sk), certs⟩, ⟨nodes', edges'⟩⟩) =>
        (jointSignAt S T M node sk (leaf.getLastD false) msg (cc', edges')).map
          fun (σ, (cc'', edges'')) => (encodeSignature leaf certs σ, ⟨cc'', ⟨nodes', edges''⟩⟩)

private theorem map_dropCaches_jointCoinBody (S : IndexedSignatureScheme) (T : S.Seeded)
    (depth : ℕ → ℕ) (M n : ℕ) (leaf msg : List Bool) (st : JointInner) :
    (jointCoinBody S T depth M n leaf msg st).map (fun (sig, st') => (sig, st'.coins)) =
      coinSignBody S T depth M n leaf msg st.coins := by
  apply PMF.RepInv.map_eq (inv := fun _ => True)
  simp only [jointCoinBody, coinSignBody, jointCertify, certifyO, jointNodeKey, nodeKeyO,
    jointSignAt, signAtO, OracleComp.run_interpret_bind, OracleComp.run_interpret_iterate_pmf,
    OracleComp.run_interpret_pure, OracleComp.interpret_map, StateT.run_map,
    run_interpret_coinRequest, pmf_norm]
  refine (PMF.RepInv.of_eq (PMF.map_id _)).bind fun _ _ _ =>
    (PMF.RepInv.iterate (rep := fun (p : CoinCache × LazyCertState) => (p.2.chain, p.1))
      (fun _ _ => True) rfl trivial fun _ _ _ _ => by
        simp only [jointCertifyStep, certifyStepO, jointNodeKey, nodeKeyO, jointSignAt, signAtO,
          OracleComp.run_interpret_bind, OracleComp.run_interpret_pure, OracleComp.interpret_map,
          StateT.run_map, run_interpret_coinRequest, pmf_norm]
        exact (PMF.RepInv.of_eq (PMF.map_id _)).bind fun _ _ _ =>
          PMF.RepInv.of_eq (by simp only [pmf_norm, PMF.map, id_eq])).bind
      fun _ _ _ => PMF.RepInv.of_eq (by simp only [pmf_norm, PMF.map])

/-- Coupling invariant linking the lazy random-function coin table `coins` to the lazy node-key and
edge-signature caches `caches` for depth-`d` binary tree signing. -/
private structure JointLazyInv (S : IndexedSignatureScheme) (T : S.Seeded) (M d n : ℕ)
    (root : List Bool × List Bool) (inner : JointInner) (seen : List (List Bool)) : Prop where
  root_lookup : inner.caches.nodes.lookup [] = some root
  nodes_eq_coin : ∀ p, p.length < d →
    inner.caches.nodes.lookup p =
      (inner.coins.lookup (padRequest M (keyInput p))).map
        (fun w => T.keyGenWith n (w.take (T.keyGenBudget n)))
  edges_spec : ∀ p (b : Bool), p.length < d →
    match inner.caches.edges.lookup (p, b.toNat) with
    | none => inner.coins.lookup (padRequest M (signInput p b.toNat)) = none
    | some σ =>
        (p.length = d - 1 → p ++ [b] ∈ seen) ∧
        (p.length + 1 < d →
          ∃ kp kc w, inner.caches.nodes.lookup p = some kp ∧
            inner.caches.nodes.lookup (p ++ [b]) = some kc ∧
            inner.coins.lookup (padRequest M (signInput p b.toNat)) = some w ∧
            σ = T.signWith kp.2 b.toNat kc.1 (w.take (T.signBudget kp.2 b.toNat kc.1)))

private theorem jointNodeKey_spec (S : IndexedSignatureScheme) (T : S.Seeded) {M d n : ℕ}
    (hwidth : 2 * d + 4 ≤ M) (hkgBudget : T.keyGenBudget n ≤ M)
    {root : List Bool × List Bool} {inner : JointInner} {seen : List (List Bool)}
    (hinv : JointLazyInv S T M d n root inner seen) {path : List Bool} (hpath : path.length < d) :
    PMF.RepInv (jointNodeKey S T M n path (inner.coins, inner.caches.nodes))
      (ProbComp.eval (memoize (fun _ => S.keyGen n) path inner.caches.nodes))
      (fun (k, (_, ns')) => (k, ns'))
      (fun (k, (cc', ns')) =>
        JointLazyInv S T M d n root ⟨cc', ⟨ns', inner.caches.edges⟩⟩ seen ∧
        ns'.lookup path = some k ∧ k ∈ (ProbComp.eval (S.keyGen n)).support ∧
        ∀ q v, inner.caches.nodes.lookup q = some v → ns'.lookup q = some v) := by
  obtain ⟨cc, ⟨nodes, edges⟩⟩ := inner
  have hrel := hinv.nodes_eq_coin path hpath
  simp only [jointNodeKey, lazyCoinRequest, memoize]
  cases hcc : cc.lookup (padRequest M (keyInput path)) with
  | some w =>
    rw [hcc, Option.map_some] at hrel
    simp only [hrel, pmf_norm]
    exact PMF.RepInv.pure rfl ⟨hinv, hrel, T.keyGenWith_mem_support n _, fun _ _ h => h⟩
  | none =>
    rw [hcc, Option.map_none] at hrel
    refine ⟨by simp only [hrel, bind_pure_comp, pmf_norm, T.eval_keyGen n _ le_rfl,
        ← BitString.uniformList_take hkgBudget, PMF.map], fun ⟨k, cc', ns'⟩ hm => ?_⟩
    supp_cases hm [hrel, pmf_norm] with ⟨w, -, rfl, rfl, rfl⟩
    have hstay {q v} (hq : nodes.lookup q = some v) :
        ((path, T.keyGenWith n (w.take (T.keyGenBudget n))) :: nodes).lookup q = some v :=
      (List.lookup_cons_of_ne fun h => Option.some_ne_none v ((h ▸ hq).symm.trans hrel)).trans hq
    refine ⟨⟨hstay hinv.root_lookup, fun p hp =>
        if hpeq : p = path then by simp [hpeq]
        else by simpa only [List.lookup_cons_of_ne hpeq, (List.lookup_cons_of_ne fun h =>
          hpeq (padRequest_keyInput_injective hwidth hp hpath h))] using hinv.nodes_eq_coin p hp,
        fun p b hp => ?_⟩,
      by simp, T.keyGenWith_mem_support n _, fun _ _ => hstay⟩
    have hec := hinv.edges_spec p b hp
    cases he : edges.lookup (p, b.toNat) <;> simp only [he, List.lookup_cons_of_ne
      (padRequest_keyInput_ne_signInput hwidth hpath hp (Bool.toNat_le b)).symm] at hec ⊢
    · exact hec
    · exact ⟨hec.1, fun hp' => let ⟨kp, kc, w', hkp, hkc, hw', hσ⟩ := hec.2 hp'
        ⟨kp, kc, w', hstay hkp, hstay hkc, hw', hσ⟩⟩

private theorem jointSignAt_none_spec (S : IndexedSignatureScheme) (T : S.Seeded)
    {M d n : ℕ} (hwidth : 2 * d + 4 ≤ M)
    {sk msg : List Bool} {b : Bool} (hbud : T.signBudget sk b.toNat msg ≤ M)
    {root : List Bool × List Bool} {cc : CoinCache} {ns : NodeKeyCache} {es : EdgeSigCache}
    {sl₀ sl₁ : List (List Bool)}
    (hinv : JointLazyInv S T M d n root ⟨cc, ⟨ns, es⟩⟩ sl₀)
    (hsub : ∀ l ∈ sl₀, l ∈ sl₁) {node : List Bool} (hnode_lt : node.length < d)
    (hes : es.lookup (node, b.toNat) = none)
    (hleaf : node.length = d - 1 → node ++ [b] ∈ sl₁)
    (hinternal : node.length + 1 < d →
      ∃ kp kc, ns.lookup node = some kp ∧ ns.lookup (node ++ [b]) = some kc ∧
        kp.2 = sk ∧ kc.1 = msg) :
    PMF.RepInv (jointSignAt S T M node sk b msg (cc, es))
      (ProbComp.eval (memoize (fun _ => S.sign sk b.toNat msg) (node, b.toNat) es))
      (fun (σ, (_, es')) => (σ, es'))
      (fun (_, (cc', es')) => JointLazyInv S T M d n root ⟨cc', ⟨ns, es'⟩⟩ sl₁) := by
  have hcc : cc.lookup (padRequest M (signInput node b.toNat)) = none := by
    simpa [hes] using hinv.edges_spec node b hnode_lt
  simp only [jointSignAt, lazyCoinRequest, memoize, hes, hcc, bind_pure_comp, pmf_norm]
  refine ⟨by simp only [T.eval_sign sk b.toNat msg _ le_rfl,
      ← BitString.uniformList_take hbud, pmf_norm, PMF.map], fun _ hm => ?_⟩
  obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
  refine ⟨hinv.root_lookup,
    fun p hp => by simp [hinv.nodes_eq_coin p hp,
      List.lookup_cons_of_ne
        (padRequest_keyInput_ne_signInput hwidth hp hnode_lt (Bool.toNat_le b))],
    fun p b' hp => ?_⟩
  by_cases hpb : p = node ∧ b' = b
  · rcases hpb with ⟨rfl, rfl⟩
    simpa only [List.lookup_cons_self] using ⟨hleaf, fun hp' =>
      let ⟨kp, kc, hkp, hkc, hsk, hmsg⟩ := hinternal hp'
      ⟨kp, kc, w, hkp, hkc, by simp, by simp [hsk, hmsg]⟩⟩
  · have hne : (p, b'.toNat) ≠ (node, b.toNat) := by cases b <;> cases b' <;> simp_all
    have hec := hinv.edges_spec p b' hp
    cases he : es.lookup (p, b'.toNat) <;> simp only [he, List.lookup_cons_of_ne hne,
      (List.lookup_cons_of_ne fun h => hne (Prod.ext_iff.mpr
        (padRequest_signInput_injective hwidth hp hnode_lt
          (Bool.toNat_le b') (Bool.toNat_le b) h)))]
      at hec ⊢
    · exact hec
    · exact ⟨fun hl => hsub _ (hec.1 hl), hec.2⟩

private theorem jointCertify_spec (S : IndexedSignatureScheme) (T : S.Seeded) (depth : ℕ → ℕ)
    {M n : ℕ} (hdepth_pos : 1 ≤ depth n) (hwidth : 2 * depth n + 4 ≤ M)
    (hkgBudget : T.keyGenBudget n ≤ M)
    (hsgBudget : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg → T.signBudget keys.2 u msg ≤ M)
    {root : List Bool × List Bool} {inner : JointInner} {seen : List (List Bool)}
    (hinv : JointLazyInv S T M (depth n) n root inner seen) {leaf : List Bool}
    (hleaf : leaf.length = depth n) :
    PMF.RepInv (jointCertify S T depth M n leaf inner)
      (ProbComp.eval (certifyLazy S depth n root leaf inner.caches)) Prod.snd
      (fun (cc', ⟨cert, caches'⟩) =>
        JointLazyInv S T M (depth n) n root ⟨cc', caches'⟩ seen ∧
        cert.node = leaf.take (depth n - 1) ∧ caches'.nodes.lookup cert.node = some cert.keyPair ∧
        cert.keyPair ∈ (ProbComp.eval (S.keyGen n)).support) := by
  obtain ⟨cc, ⟨nodes, edges⟩⟩ := inner
  obtain ⟨w₀, hcc₀, hkey₀⟩ := Option.map_eq_some_iff.mp
    (hinv.root_lookup ▸ hinv.nodes_eq_coin [] hdepth_pos).symm
  simp only [jointCertify, jointNodeKey, lazyCoinRequest, memoize, hcc₀, hinv.root_lookup, hkey₀,
    certifyLazy, ProbComp.eval_iterate, pmf_norm]
  apply PMF.RepInv.iterate (rep := Prod.snd) (fun m (out : CoinCache × LazyCertState) =>
    JointLazyInv S T M (depth n) n root ⟨out.1, out.2.caches⟩ seen ∧
    out.2.chain.node = leaf.take m ∧ out.2.caches.nodes.lookup out.2.chain.node =
      some out.2.chain.keyPair ∧
    out.2.chain.keyPair ∈ (ProbComp.eval (S.keyGen n)).support) rfl
    ⟨hinv, rfl, hinv.root_lookup, hkey₀ ▸ T.keyGenWith_mem_support n _⟩
  rintro m hm ⟨c, ⟨⟨node, ⟨pk, sk⟩, certs⟩, ⟨ns, es⟩⟩⟩ ⟨hinv_c, hnode_eq, hns_node, hkey_supp⟩
  dsimp only at hinv_c hnode_eq hns_node hkey_supp
  simp only [jointCertifyStep, certifyStepLazy, pmf_norm]
  exact (jointNodeKey_spec S T hwidth hkgBudget hinv_c (by grind)).bind
    fun ⟨child, c', ns'⟩ _ ⟨hinv_c', hns'_child, hchild_supp, hkeep⟩ =>
      (match hes : es.lookup (node, (leaf.getD node.length false).toNat) with
        | some σ₀ => by
          have hec := hinv_c'.edges_spec node (leaf.getD node.length false) (by grind)
          simp only [hes] at hec
          obtain ⟨kp', kc', w, hkp', hkc', hw, rfl⟩ := hec.2 (by grind)
          obtain ⟨rfl, rfl⟩ : kp' = (pk, sk) ∧ kc' = child :=
            ⟨Option.some.inj (hkp'.symm.trans (hkeep _ _ hns_node)),
             Option.some.inj (hkc'.symm.trans hns'_child)⟩
          simp only [jointSignAt, lazyCoinRequest, memoize, hes, hw, pmf_norm]
          exact PMF.RepInv.pure rfl hinv_c'
        | none =>
          jointSignAt_none_spec S T hwidth
            (hsgBudget (pk, sk) hkey_supp _ (Bool.toNat_le _) child.1
              (Or.inr ⟨child, hchild_supp, rfl⟩))
            hinv_c' (fun _ h => h) (by grind) hes (fun _ => by grind)
            fun _ => ⟨(pk, sk), child, hkeep _ _ hns_node, hns'_child, rfl, rfl⟩).map
        fun _ _ hinv'' => ⟨rfl, hinv'', by
          rw [hnode_eq, List.length_take_of_le (by omega), List.getD_eq_getElem _ _ (by omega),
            List.take_succ_eq_append_getElem (by omega)], hns'_child, hchild_supp⟩

private theorem jointCoinBody_step_lazy (S : IndexedSignatureScheme) (T : S.Seeded)
    (depth : ℕ → ℕ) {M n : ℕ} (hdepth_pos : 1 ≤ depth n) (hwidth : 2 * depth n + 4 ≤ M)
    (hkgBudget : T.keyGenBudget n ≤ M)
    (hsgBudget : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg → T.signBudget keys.2 u msg ≤ M)
    (root : List Bool × List Bool) (req : Unit × List Bool) (s : TreeState JointInner)
    (hinv : JointLazyInv S T M (depth n) n root s.inner s.log.seenLeaves) :
    PMF.RepInv (guardedTreeHandler depth n (jointCoinBody S T depth M n) req s)
      (ProbComp.eval (lazySignHandler S depth n root req ⟨s.inner.caches, s.log⟩))
      (fun (a, s') => (a, ⟨s'.inner.caches, s'.log⟩))
      (fun (_, s') => JointLazyInv S T M (depth n) n root s'.inner s'.log.seenLeaves) := by
  rw [eval_lazySignHandler_eq]
  refine guardedTreeHandler_map depth n JointInner.caches
    (fun s => JointLazyInv S T M (depth n) n root s.inner s.log.seenLeaves) req
    s.inner s.log.queried s.log.seenLeaves s.log.bad (fun _ => hinv)
    fun hmsg _ leaf hleaf_supp hseen => ?_
  have hleaf_len := BitString.length_of_mem_support_uniformList hleaf_supp
  exact (jointCertify_spec S T depth hdepth_pos hwidth hkgBudget hsgBudget hinv hleaf_len).bind
    fun ⟨cc', ⟨⟨node, ⟨pk, sk⟩, certs⟩, ⟨ns', es'⟩⟩⟩ _ ⟨hinv_c', hnode_eq, _, hkey_supp⟩ => by
      have hrecon : node ++ [leaf.getLastD false] = leaf := by
        simpa only [← hleaf_len, ← List.dropLast_eq_take, List.getLastD_eq_getLast?,
          List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (l := leaf) (by omega)),
          Option.getD_some, List.dropLast_append_getLast] using
            congrArg (· ++ [leaf.getLastD false]) hnode_eq
      exact (jointSignAt_none_spec S T hwidth
        (hsgBudget (pk, sk) hkey_supp _ (Bool.toNat_le _) req.2 (Or.inl hmsg))
        hinv_c' (fun _ h => List.mem_cons_of_mem _ h) (by grind)
        (Option.eq_none_iff_forall_ne_some.mpr fun _ hlk => by
          have hec := hinv_c'.edges_spec node (leaf.getLastD false) (by grind)
          simp only [hlk] at hec
          simp [hrecon ▸ hec.1 (by grind)] at hseen)
        (fun _ => by simpa only [hrecon] using List.mem_cons_self) fun _ => by grind).map
          fun _ _ hinv'' => ⟨rfl, hinv''⟩

private noncomputable def coinGameWith (S : IndexedSignatureScheme) (T : S.Seeded)
    (depth : ℕ → ℕ) (M n : ℕ) (adversary : Forger)
    (h : Unit × List Bool → StateT (TreeState CoinCache) PMF (List Bool)) (w₀ : List Bool) :
    PMF Bool :=
  let root := T.keyGenWith n (w₀.take (T.keyGenBudget n))
  let pk := encProd encUnary encBits (n, root.1)
  let init : TreeState CoinCache := ⟨[(padRequest M (keyInput []), w₀)], ⟨[], [], false⟩⟩
  ((OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifOracle k)) h)
    (adversary n pk)).run init).map fun (msig, ⟨_, log⟩) =>
      (msig.1.length == n) && !log.queried.contains msig.1 && verify S depth pk msig.1 msig.2

private theorem eval_treeIdealGame_eq_unguarded (S : IndexedSignatureScheme) (T : S.Seeded)
    (depth N : ℕ → ℕ) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (treeIdealGame S T depth N adversary n) =
      (BitString.uniformList (N n)).bind
        (coinGameWith S T depth (N n) n adversary
          (unguardedTreeHandler depth n (coinSignBody S T depth (N n) n))) := by
  rw [eval_treeIdealGame_eq_lazyCoin]
  simp only [simulateTreeGame, OracleComp.run_interpret_bind, OracleComp.run_interpret_pure,
    nodeKeyO, OracleComp.interpret_map, StateT.run_map, run_interpret_coinRequest,
    lazyCoinRequest, memoize, List.lookup_nil, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun w₀ _ => ?_
  set pk := encProd encUnary encBits (n, (T.keyGenWith n (w₀.take (T.keyGenBudget n))).1)
  rw [ProbOracleComp.run_interpret_run_interpret, ← ProbOracleComp.run_interpret_map_state
    (unguardedTreeHandler depth n (coinSignBody S T depth (N n) n)) _
    (fun s : TreeState CoinCache => (s.log.queried, s.inner))
    (fun req ⟨cc, ⟨queried, seen, bad⟩⟩ => by
      rw [show (signHandler S T depth n req).run queried = signHandler S T depth n req queried
        from rfl]
      simp only [unguardedTreeHandler, signHandler, signO]
      split_ifs <;> simp only [coinSignBody, bind_assoc, pure_bind, OracleComp.run_interpret_bind,
        ProbOracleComp.run_interpret_sample, OracleComp.run_interpret_pure,
        BitString.eval_sampleList, pmf_norm])
    (adversary n pk) ⟨[(padRequest (N n) (keyInput []), w₀)], ⟨[], [], false⟩⟩]
  simp only [coinGameWith, pmf_norm, PMF.map, Function.comp_def, pk]

private theorem eval_lazyTreeGame_eq_guarded (S : IndexedSignatureScheme) (T : S.Seeded)
    (depth : ℕ → ℕ) {M n : ℕ} (hdepth_pos : 1 ≤ depth n) (hwidth : 2 * depth n + 4 ≤ M)
    (hkgBudget : T.keyGenBudget n ≤ M)
    (hsgBudget : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg → T.signBudget keys.2 u msg ≤ M)
    (adversary : Forger) :
    ProbComp.eval (lazyTreeGame S depth adversary n) =
      (BitString.uniformList M).bind
        (coinGameWith S T depth M n adversary
          (guardedTreeHandler depth n (coinSignBody S T depth M n))) := by
  simp only [lazyTreeGame, ProbOracleComp.eval_run_interpret, pmf_norm,
    T.eval_keyGen n _ le_rfl, ← BitString.uniformList_take hkgBudget]
  refine PMF.bind_congr_on_support _ _ _ fun w₀ _ => ?_
  set root := T.keyGenWith n (w₀.take (T.keyGenBudget n))
  set pk := encProd encUnary encBits (n, root.1)
  set jInit : TreeState JointInner :=
    ⟨⟨[(padRequest M (keyInput []), w₀)], ⟨[([], root)], []⟩⟩, ⟨[], [], false⟩⟩
  have hjInv : JointLazyInv S T M (depth n) n root jInit.inner jInit.log.seenLeaves :=
    ⟨by simp [jInit], fun p hp =>
      if hp0 : p = [] then by simp [jInit, root, hp0]
      else by simp [jInit, List.lookup_cons_of_ne hp0, (List.lookup_cons_of_ne fun h =>
        hp0 (padRequest_keyInput_injective hwidth hp hdepth_pos h))],
     fun p b hp => List.lookup_cons_of_ne
       (padRequest_keyInput_ne_signInput (p := []) hwidth hdepth_pos hp (Bool.toNat_le b)).symm⟩
  have hstep := jointCoinBody_step_lazy S T depth hdepth_pos hwidth hkgBudget hsgBudget root
  dsimp only [coinGameWith]
  rw [← ProbOracleComp.run_interpret_map_state_of_invariant _
      (fun q s => ProbComp.eval (lazySignHandler S depth n root q s))
      (fun s => ⟨s.inner.caches, s.log⟩) _
      (fun q s hs a s' hm => (hstep q s hs).support_inv (a, s') hm)
      (fun q s hs => (hstep q s hs).map_eq) (adversary n pk) jInit hjInv,
    ← ProbOracleComp.run_interpret_map_state _
      (guardedTreeHandler depth n (coinSignBody S T depth M n)) (fun s => ⟨s.inner.coins, s.log⟩)
      (fun q ⟨inner, ⟨queried, seen, bad⟩⟩ => (guardedTreeHandler_map depth n
        (body₂ := coinSignBody S T depth M n) JointInner.coins (fun _ => True) q inner queried
        seen bad (fun _ => trivial)
        fun _ _ leaf _ _ =>
          .of_eq (map_dropCaches_jointCoinBody S T depth M n leaf q.2 inner)).map_eq)
      (adversary n pk) jInit]
  simp only [pmf_norm, PMF.map, Function.comp_def, pk, root]

/-- **From ideal coins to lazy tree signing**: when `N n` covers all padded tree request widths and
seeded key/signature coin budgets, replacing the uniform random function in `treeIdealGame` with
lazy node keys, lazy edge signatures, and leaf-collision aborts (`lazyTreeGame`) loses at most
`(Q ^ 2 : ℝ≥0) / 2 ^ (depth n + 1)` across any `Q`-query adversary. -/
theorem succProbability_treeIdealGame_le_lazy (S : IndexedSignatureScheme) (T : S.Seeded)
    (depth N : ℕ → ℕ) {n Q : ℕ} (hdepth_pos : 1 ≤ depth n) (hwidth : 2 * depth n + 4 ≤ N n)
    (hkgBudget : T.keyGenBudget n ≤ N n)
    (hsgBudget : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg → T.signBudget keys.2 u msg ≤ N n)
    (adversary : Forger)
    (hq : ∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
      (adversary n (encProd encUnary encBits (n, root.1))).IsQueryBounded Q) :
    Game.succProbability (ProbComp.eval (treeIdealGame S T depth N adversary n)) ≤
      Game.succProbability (ProbComp.eval (lazyTreeGame S depth adversary n)) +
        (Q ^ 2 : ℝ≥0) / 2 ^ (depth n + 1) := by
  suffices ProbComp.eval (treeIdealGame S T depth N adversary n) true ≤
      ProbComp.eval (lazyTreeGame S depth adversary n) true +
        (((Q ^ 2 : ℝ≥0) / 2 ^ (depth n + 1) : ℝ≥0) : ℝ≥0∞) by
    ennreal_to_nnreal [Game.succProbability] using this
  rw [eval_treeIdealGame_eq_unguarded,
    eval_lazyTreeGame_eq_guarded S T depth hdepth_pos hwidth hkgBudget hsgBudget adversary]
  refine Probability.PMF.bind_apply_le_add_const_on_support _ true fun w₀ _ => ?_
  have hiub := identicalUntilBad_treeHandler depth n (coinSignBody S T depth (N n) n)
  refine (OracleComp.IdenticalUntilBad.bind_apply_le hiub _ _ _ true).trans ?_
  rw [OracleComp.IdenticalUntilBad.bad_eq hiub]
  exact add_le_add le_rfl (toOuterMeasure_bad_guardedTreeHandler_le depth n Q _
    (hq _ (T.keyGenWith_mem_support n _)) _ [])

end TreeSignature

end Cslib.Crypto
