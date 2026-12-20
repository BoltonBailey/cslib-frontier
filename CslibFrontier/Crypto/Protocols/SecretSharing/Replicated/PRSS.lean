/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.PseudorandomFunction
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey
public import CslibFrontier.Crypto.Protocols.SecretSharing.Replicated
public import CslibFrontier.Foundations.Data.BitString.List.Operations

import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Certified Word-Level Non-Interactive PRSS and PRZS

This module formalizes computational non-interactive Pseudorandom Secret Sharing (PRSS) and
Pseudorandom Zero-Sharing (PRZS) (motivated by [CramerDamgardIshai2005]) over `n`-bit XOR shares
(`BitString.listXor`) and uniform `Cslib.Crypto.PseudorandomFunction` families, building on the
maximal-unqualified combinatorics and zero-sum uniformity in
`CslibFrontier.Crypto.Protocols.SecretSharing.Replicated` and the certified multi-key PRF hybrid
theorem `Cslib.Crypto.PseudorandomFunction.multiKey_constantCount`.

## Scope

Every computational reduction (`prssWordToMultiKey` and `przsWordToMultiKey`) is certified
oracle-PPT (`IsOraclePPT`) via stateless open oracle substitution
(`IsOraclePPT.isOraclePPTOn_simulate`), yielding both quantitative `|(hiddenShares A B)|`-hop PRF
bounds (tightening to `1` hop for maximally corrupted `(n, t)` threshold coalitions `|B| = t`) and
full asymptotic `Game.Indistinguishable` theorems against all oracle-PPT distinguishers. Because
the party set `Party` and access structure `A` are fixed parameters of the game, the number of keys
is constant in the security parameter `n`, matching the constant-key-count hypothesis of
`PseudorandomFunction.multiKey_constantCount`.

For PRZS with `n = t + 2` and a maximally corrupted coalition `|B| = t`
(`przsThresholdBoolWeights`), `przsThresholdIdealGame` is the ideal game: each answer is a
deterministic baseline computed with `family` from the corrupted keys `keysVis` plus the matching
entry of one uniform random zero-sum table `BitString n → zeroSumSubgroup B (BitString n)` sampled
independently of `family`. The baselines themselves XOR to zero and the table vanishes on `B`, so
corrupted shares are fixed by `keysVis` while honest shares are uniform subject to completing them
to a zero sum (`przsWord_threshold_indistinguishable`). The proof passes through a private hybrid
that replaces hidden-key PRF evaluations with independent uniform random tables.

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.visibleSet`,
  `Cslib.Crypto.Protocols.SecretSharing.hiddenSet`,
  `Cslib.Crypto.Protocols.SecretSharing.visibleKeysWord`: key-partition indexing and packing of a
  coalition's corrupted PRF keys via `Cslib.BitString.blocksEquiv`.
* `Cslib.Crypto.Protocols.SecretSharing.prssWordShare`,
  `Cslib.Crypto.Protocols.SecretSharing.prssWordSecret`,
  `Cslib.Crypto.Protocols.SecretSharing.prssWordRealGame`,
  `Cslib.Crypto.Protocols.SecretSharing.prssWordIdealGame`,
  `Cslib.Crypto.Protocols.SecretSharing.prssWordToMultiKey`: word-level PRSS shares, real/ideal
  security games, and certified multi-key PRF reduction.
* `Cslib.Crypto.Protocols.SecretSharing.PRZSWordAdversary`,
  `Cslib.Crypto.Protocols.SecretSharing.przsThresholdBoolWeights`,
  `Cslib.Crypto.Protocols.SecretSharing.przsWordShare`,
  `Cslib.Crypto.Protocols.SecretSharing.przsWordRealGame`,
  `Cslib.Crypto.Protocols.SecretSharing.przsThresholdIdealOracle`,
  `Cslib.Crypto.Protocols.SecretSharing.przsThresholdIdealGame`,
  `Cslib.Crypto.Protocols.SecretSharing.przsWordToMultiKey`: word-level PRZS shares over
  even-weight local Boolean masks, real and ideal threshold security games, and certified
  multi-key PRF reduction.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.prssWord_reconstruct`: exact non-interactive XOR
  reconstruction of `prssWordSecret` by every authorized coalition.
* `Cslib.Crypto.Protocols.SecretSharing.isOraclePPT_prssWordToMultiKey`: `prssWordToMultiKey` is
  oracle-PPT.
* `Cslib.Crypto.Protocols.SecretSharing.prssWord_advantage_le`,
  `Cslib.Crypto.Protocols.SecretSharing.prssWord_threshold_advantage_le_single`,
  `Cslib.Crypto.Protocols.SecretSharing.prssWord_indistinguishable`: quantitative, single-hop
  threshold, and asymptotic `Game.Indistinguishable` PRSS security from `PseudorandomFunction`.
* `Cslib.Crypto.Protocols.SecretSharing.przsWord_xor_sum_eq_zero`,
  `Cslib.Crypto.Protocols.SecretSharing.przsThresholdIdeal_xor_sum_eq_zero`: exact per-query
  zero-XOR identities in both real and ideal threshold PRZS worlds.
* `Cslib.Crypto.Protocols.SecretSharing.isOraclePPT_przsWordToMultiKey`: `przsWordToMultiKey` is
  oracle-PPT.
* `Cslib.Crypto.Protocols.SecretSharing.przsWord_threshold_advantage_le_single`,
  `Cslib.Crypto.Protocols.SecretSharing.przsWord_threshold_indistinguishable`: single-hop and
  asymptotic `Game.Indistinguishable` `(t + 2, t)` threshold PRZS security against ideal uniform
  zero-sum completions.

## References

* [R. Cramer, I. Damgård, and Y. Ishai, *Share Conversion, Pseudorandom Secret-Sharing and
  Applications to Secure Computation*][CramerDamgardIshai2005].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib Cslib.Crypto Cslib.Probability Cslib.Probability.PMF Turing.MultiTapeTM
open scoped NNReal

/-! ## Word-Level Bitwise XOR Algebra Bridges -/

section XorWords

private theorem listXor_eq_ofFn_sum_list {n : ℕ} (ws : List (List Bool)) :
    BitString.listXor n ws = List.ofFn (ws.map (BitString.ofList n)).sum := by
  simpa [List.ofFn_getElem, ← List.sum_ofFn, List.ofFn_getElem_eq_map] using
    BitString.listXor_eq_ofFn_sum n (fun i : Fin ws.length => ws[i.val])

private theorem ofList_listXor_eq_sum {n : ℕ} (ws : List (List Bool)) :
    BitString.ofList n (BitString.listXor n ws) = (ws.map (BitString.ofList n)).sum := by
  rw [listXor_eq_ofFn_sum_list, BitString.ofList_ofFn]

@[simp] private theorem listXor_nil (n : ℕ) :
    BitString.listXor n [] = List.replicate n false := by
  rw [listXor_eq_ofFn_sum_list]
  exact List.ofFn_const n false

private theorem listXor_cons_pair {n : ℕ} (w : List Bool) (ws : List (List Bool)) :
    BitString.listXor n [w, BitString.listXor n ws] = BitString.listXor n (w :: ws) := by
  rw [BitString.listXor_pair, ofList_listXor_eq_sum, listXor_eq_ofFn_sum_list,
    List.map_cons, List.sum_cons]

private theorem listXor_filter_ofFn {α : Type*} {m : ℕ} (n : ℕ)
    (f : Fin m → α) (p : α → Bool) (g : α → List Bool) :
    BitString.listXor n (((List.ofFn f).filter p).map g) =
      List.ofFn (∑ i : Fin m, if p (f i) then BitString.ofList n (g (f i)) else 0) := by
  have haux (l : List α) :
      ((l.filter p).map (BitString.ofList n ∘ g)).sum =
        (l.map fun a => if p a then BitString.ofList n (g a) else 0).sum := by
    induction l with
    | nil => simp
    | cons a l ih => cases h : p a <;> simp [h, ih]
  rw [listXor_eq_ofFn_sum_list, List.map_map, haux, ← List.ofFn_comp', List.sum_ofFn]

private theorem zmod2_sum_const_even {α : Type*} [Fintype α] {n : ℕ} (p : α → Bool)
    (x : BitString n)
    (heven : ((Finset.univ : Finset α).filter fun a => p a = true).card % 2 = 0) :
    (∑ a : α, if p a then x else 0) = 0 := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero heven
  rw [← Finset.sum_filter, Finset.sum_const, hk, mul_comm, mul_smul, two_smul,
    BitString.add_self, smul_zero]

end XorWords

/-! ## Constant-List Operational Helpers and Efficiency -/

section OperationalHelpers

private def xorVisiblePrf (family : List Bool → List Bool → List Bool) (n : ℕ)
    (keysVis query : List Bool) : List ℕ → List Bool
  | [] => List.replicate n false
  | idx :: idxs =>
      BitString.listXor n
        [(prfOracle family n (keyBlock n idx keysVis) query).take n,
          xorVisiblePrf family n keysVis query idxs]

private def xorQueryChannels {t : ℕ} (n : ℕ) (query : List Bool) :
    List (Fin t) → FunctionOracleComp (Fin t) (List Bool)
  | [] => pure (List.replicate n false)
  | j :: js => do
      let reply ← List.take n <$> ProbOracleComp.query (j, query)
      let rest ← xorQueryChannels n query js
      pure (BitString.listXor n [reply, rest])

private theorem xorVisiblePrf_eq_listXor (family : List Bool → List Bool → List Bool) (n : ℕ)
    (keysVis query : List Bool) (idxs : List ℕ) :
    xorVisiblePrf family n keysVis query idxs =
      BitString.listXor n (idxs.map fun idx =>
        (prfOracle family n (keyBlock n idx keysVis) query).take n) := by
  induction idxs <;> simp [xorVisiblePrf, listXor_cons_pair, *]

private theorem interpret_xorQueryChannels {t : ℕ} (O : Fin t × List Bool → List Bool)
    (n : ℕ) (query : List Bool) (chans : List (Fin t)) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun req => PMF.pure (O req))
        (xorQueryChannels n query chans) =
      PMF.pure (BitString.listXor n (chans.map fun j => (O (j, query)).take n)) := by
  induction chans <;>
    simp [xorQueryChannels, OracleComp.interpret_bind, OracleComp.interpret_map,
      ProbOracleComp.interpret_query, PMF.monad_map_eq_map, PMF.monad_bind_eq_bind,
      PMF.pure_map, PMF.pure_bind, listXor_cons_pair, *]

@[fun_prop]
private theorem computableInPolyTime_xorVisiblePrf
    {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {keysVis query : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hkeys : ComputableInPolyTime keysVis enc encBits)
    (hq : ComputableInPolyTime query enc encBits)
    (idxs : List ℕ) :
    ComputableInPolyTime (fun a => xorVisiblePrf family (n a) (keysVis a) (query a) idxs)
      enc encBits := by
  induction idxs with
  | nil => realize_ppt [xorVisiblePrf]
  | cons _ _ _ => realize_ppt [xorVisiblePrf, prfOracle, keyBlock]

@[fun_prop]
private theorem isOraclePPTOn_xorQueryChannels {t : ℕ} {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {query : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hquery : ComputableInPolyTime query enc encBits)
    (chans : List (Fin t)) :
    IsOraclePPTOn enc encBits (fun a => xorQueryChannels (n a) (query a) chans) := by
  induction chans <;> realize_ppt [xorQueryChannels]

private theorem isOraclePPTOn_xorBranch {Op : Type} {t : ℕ}
    {opEnc : Op ↪ List Bool} {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (idxs : List ℕ) (chans : List (Fin t)) :
    IsOraclePPTOn (encStatelessHandlerCall (encProd (encProd encUnary encBits) encBits) opEnc)
      encBits
      (fun pair : ((ℕ × List Bool) × List Bool) × (Op × List Bool) =>
        if pair.2.2.length = pair.1.1.1 then do
          let hidXor ← xorQueryChannels pair.1.1.1 pair.2.2 chans
          pure (BitString.listXor pair.1.1.1
            [xorVisiblePrf family pair.1.1.1 pair.1.2 pair.2.2 idxs, hidXor])
        else pure []) := by
  realize_ppt

private theorem isOraclePPT_sampleSimulate {Op : Type} [DecidableEq Op]
    {opEnc : Op ↪ List Bool} {tVis tHid : ℕ}
    {handler : ℕ → List Bool → Op × List Bool → FunctionOracleComp (Fin tHid) (List Bool)}
    (hhandler : IsOraclePPTOn
      (encStatelessHandlerCall (encProd (encProd encUnary encBits) encBits) opEnc) encBits
      (fun pair : ((ℕ × List Bool) × List Bool) × (Op × List Bool) =>
        handler pair.1.1.1 pair.1.2 pair.2))
    {adversary : ℕ → List Bool → FunctionOracleComp Op Bool}
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (fun n _ => do
      let keysVis ← ProbOracleComp.sample (BitString.sampleList (tVis * n))
      ProbOracleComp.simulate (handler n keysVis) (adversary n keysVis)) := by
  realize_oracle_ppt

end OperationalHelpers

/-! ## Key-Partition Packing and Uniform Bit-String Equivalences -/

section KeyPacking

private theorem take_prfOracle_keyBlock_blocksEquiv
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {m n : ℕ} (ks : Fin m → BitString n) (i : Fin m) {query : List Bool} (hq : query.length = n) :
    (prfOracle family n (keyBlock n i (List.ofFn (BitString.blocksEquiv.symm ks))) query).take n =
      prfOracle family n (List.ofFn (ks i)) query := by
  rw [keyBlock, ← BitString.listBlock, BitString.listBlock_ofFn,
    BitString.block_blocksEquiv_symm, prfOracle, ite_eq_left hq]
  exact List.take_of_length_le
    ((hlength _ _ (hq.trans List.length_ofFn.symm)).trans List.length_ofFn).le

private theorem uniformList_eq_map_blocksEquiv (m n : ℕ) :
    BitString.uniformList (m * n) =
      (PMF.uniformOfFintype (Fin m → BitString n)).map
        (fun ks => List.ofFn (BitString.blocksEquiv.symm ks)) := by
  rw [BitString.uniformList]
  relabel_uniform (BitString.blocksEquiv (α := Bool) (m := m) (k := n)) with w
  simp

variable {Party : Type} [Fintype Party] [DecidableEq Party]

/-- The `k`-th maximal unqualified set visible to coalition `B`. -/
@[expose] noncomputable def visibleSet (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) (k : Fin (visibleShares A B).card) : maxUnqual A :=
  let T := (visibleShares A B).equivFin.symm k
  ⟨T.val, ((mem_visibleShares A B T.val).mp T.property).1⟩

/-- The `j`-th maximal unqualified set hidden from coalition `B`. -/
@[expose] noncomputable def hiddenSet (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) (j : Fin (hiddenShares A B).card) : maxUnqual A :=
  let T := (hiddenShares A B).equivFin.symm j
  ⟨T.val, ((mem_hiddenShares A B T.val).mp T.property).1⟩

/-- Pack coalition `B`'s corrupted PRF keys into a single `|(visibleShares A B)| * n`-bit word
using `Cslib.BitString.blocksEquiv`. -/
@[expose] noncomputable def visibleKeysWord (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) (n : ℕ)
    (keys : maxUnqual A → BitString n) : List Bool :=
  List.ofFn (BitString.blocksEquiv.symm fun k : Fin (visibleShares A B).card =>
    keys (visibleSet A B k))

private noncomputable def combineWordKeys (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) {n : ℕ}
    (keysVis : Fin (visibleShares A B).card → BitString n)
    (keysHid : Fin (hiddenShares A B).card → BitString n) :
    maxUnqual A → BitString n :=
  fun T =>
    if h : B ⊆ T.val then
      keysHid
        ((hiddenShares A B).equivFin ⟨T.val, (mem_hiddenShares A B T.val).mpr ⟨T.property, h⟩⟩)
    else
      keysVis
        ((visibleShares A B).equivFin ⟨T.val, (mem_visibleShares A B T.val).mpr ⟨T.property, h⟩⟩)

private theorem combineWordKeys_visible (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) {n : ℕ} (keysVis : Fin (visibleShares A B).card → BitString n)
    (keysHid : Fin (hiddenShares A B).card → BitString n) (k : Fin (visibleShares A B).card) :
    combineWordKeys A B keysVis keysHid (visibleSet A B k) = keysVis k := by
  simp [combineWordKeys, visibleSet,
    ((mem_visibleShares A B _).mp ((visibleShares A B).equivFin.symm k).property).2]

private theorem combineWordKeys_hidden (A : AccessStructure Party) [DecidablePred A.authorized]
    (B : Finset Party) {n : ℕ} (keysVis : Fin (visibleShares A B).card → BitString n)
    (keysHid : Fin (hiddenShares A B).card → BitString n) (j : Fin (hiddenShares A B).card) :
    combineWordKeys A B keysVis keysHid (hiddenSet A B j) = keysHid j := by
  simp [combineWordKeys, hiddenSet,
    ((mem_hiddenShares A B _).mp ((hiddenShares A B).equivFin.symm j).property).2]

private noncomputable def wordKeysSplitEquiv (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) (n : ℕ) :
    ((Fin (hiddenShares A B).card → BitString n) × (Fin (visibleShares A B).card → BitString n)) ≃
      (maxUnqual A → BitString n) where
  toFun p := combineWordKeys A B p.2 p.1
  invFun keys := (fun j => keys (hiddenSet A B j), fun k => keys (visibleSet A B k))
  left_inv p := by
    rcases p with ⟨keysHid, keysVis⟩
    refine Prod.ext (funext fun j => combineWordKeys_hidden A B keysVis keysHid j)
      (funext fun k => combineWordKeys_visible A B keysVis keysHid k)
  right_inv keys := by
    funext T
    by_cases h : B ⊆ T.val
    · simp only [combineWordKeys, h, ↓reduceDIte, hiddenSet, Equiv.symm_apply_apply]
    · simp only [combineWordKeys, h, ↓reduceDIte, visibleSet, Equiv.symm_apply_apply]

private theorem uniformOfFintype_wordKeys_eq_bind (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) (n : ℕ) {β : Type}
    (f : (maxUnqual A → BitString n) → PMF β) :
    (PMF.uniformOfFintype (maxUnqual A → BitString n)).bind f =
      (PMF.uniformOfFintype (Fin (hiddenShares A B).card → BitString n)).bind fun keysHid =>
        (PMF.uniformOfFintype (Fin (visibleShares A B).card → BitString n)).bind fun keysVis =>
          f (combineWordKeys A B keysVis keysHid) := by
  relabel_uniform (wordKeysSplitEquiv A B n).symm with keys
  exact congrArg f ((wordKeysSplitEquiv A B n).right_inv keys).symm

private noncomputable def activeVisIndices (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) (pred : maxUnqual A → Bool) : List ℕ :=
  ((List.finRange (visibleShares A B).card).filter fun k => pred (visibleSet A B k)).map Fin.val

private noncomputable def activeHidChannels (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party) (pred : maxUnqual A → Bool) :
    List (Fin (hiddenShares A B).card) :=
  (List.finRange (hiddenShares A B).card).filter fun j => pred (hiddenSet A B j)

private theorem eval_selectedWordRealGame_eq_prfMultiRealGame {Op : Type}
    {family : List Bool → List Bool → List Bool} {n : ℕ}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (pred : Op → maxUnqual A → Bool)
    (adversary : ℕ → List Bool → FunctionOracleComp Op Bool) :
    ProbComp.eval (do
        let keys ← ProbComp.uniform (maxUnqual A → BitString n)
        (adversary n (visibleKeysWord A B n keys)).run fun req =>
          pure (if req.2.length = n then
            BitString.listXor n (((List.ofFn (maxUnqual A).equivFin.symm).filter
              fun T => pred req.1 T).map fun T =>
                prfOracle family n (List.ofFn (keys T)) req.2)
          else [])) =
      ProbComp.eval (prfMultiRealGame family (hiddenShares A B).card (fun m _ => do
        let keysVis ← ProbOracleComp.sample (BitString.sampleList ((visibleShares A B).card * m))
        ProbOracleComp.simulate (fun req : Op × List Bool =>
          if req.2.length = m then do
            let hidXor ← xorQueryChannels m req.2 (activeHidChannels A B (pred req.1))
            pure (BitString.listXor m
              [xorVisiblePrf family m keysVis req.2 (activeVisIndices A B (pred req.1)), hidXor])
          else pure []) (adversary m keysVis)) n) := by
  simp only [prfMultiRealGame, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_simulate, ProbComp.eval_bind, ProbComp.eval_uniform,
    BitString.eval_sampleList, ProbOracleComp.eval_run, ProbComp.eval_pure,
    uniformOfFintype_wordKeys_eq_bind A B n, uniformList_eq_map_blocksEquiv, PMF.bind_map,
    visibleKeysWord, combineWordKeys_visible]
  congr 1 with keysHid : 1
  congr 1 with keysVis : 1
  congr 2
  funext ⟨op, query⟩
  by_cases hq : query.length = n
  · simp only [hq, ↓reduceIte, OracleComp.interpret_bind, interpret_xorQueryChannels,
      OracleComp.interpret_pure, PMF.monad_bind_eq_bind, PMF.pure_bind, xorVisiblePrf_eq_listXor,
      activeVisIndices, activeHidChannels, List.map_map, Function.comp_def,
      take_prfOracle_keyBlock_blocksEquiv hlength _ _ hq, BitString.listXor_pair,
      ← List.ofFn_id, listXor_filter_ofFn, BitString.ofList_ofFn, id_eq,
      ← combineWordKeys_visible A B keysVis keysHid, ← combineWordKeys_hidden A B keysVis keysHid]
    congr 2
    let g (T : Finset Party) : BitString n :=
      if h : T ∈ maxUnqual A then
        if pred op ⟨T, h⟩ then
          BitString.ofList n (prfOracle family n
            (List.ofFn (combineWordKeys A B keysVis keysHid ⟨T, h⟩)) query)
        else 0
      else 0
    have hg (T : maxUnqual A) :
        (if pred op T then
          BitString.ofList n (prfOracle family n
            (List.ofFn (combineWordKeys A B keysVis keysHid T)) query)
        else 0) = g T.val := by
      simp only [g, T.property, ↓reduceDIte]
    simp only [hg]
    change (∑ i, g ((maxUnqual A).equivFin.symm i).val) =
      (∑ k, g ((visibleShares A B).equivFin.symm k).val) +
        (∑ j, g ((hiddenShares A B).equivFin.symm j).val)
    rw [Equiv.sum_comp (maxUnqual A).equivFin.symm (fun T : maxUnqual A => g T.val),
      Equiv.sum_comp (visibleShares A B).equivFin.symm (fun T : visibleShares A B => g T.val),
      Equiv.sum_comp (hiddenShares A B).equivFin.symm (fun T : hiddenShares A B => g T.val),
      Finset.sum_coe_sort (maxUnqual A) g, Finset.sum_coe_sort (visibleShares A B) g,
      Finset.sum_coe_sort (hiddenShares A B) g, ← visibleShares_union_hiddenShares A B,
      Finset.sum_union (disjoint_visibleShares_hiddenShares A B)]
  · simp [hq]

end KeyPacking

/-! ## Word-Level Non-Interactive PRSS -/

section WordPRSS

variable {Party : Type} [Fintype Party] [DecidableEq Party]

/-- Word-level PRSS share of party `i` at identifier `query`: for each `T ∈ maxUnqualNotMem A i`,
evaluates `prfOracle family n (List.ofFn (keys T)) query`. -/
@[expose] def prssWordShare (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (n : ℕ)
    (keys : maxUnqual A → BitString n) (query : List Bool) (i : Party) :
    ReplicatedShare A (List Bool) i :=
  replicatedShareOfAdditive A
    (fun T => prfOracle family n (List.ofFn (keys T)) query) i

/-- Word-level PRSS secret at identifier `query`: XOR (`BitString.listXor`) of `prfOracle`
evaluations across all `T ∈ maxUnqual A` (or `[]` on malformed queries `query.length ≠ n`). -/
@[expose] noncomputable def prssWordSecret (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (n : ℕ)
    (keys : maxUnqual A → BitString n) (query : List Bool) : List Bool :=
  if query.length = n then
    BitString.listXor n (List.ofFn fun idx : Fin (maxUnqual A).card =>
      prfOracle family n (List.ofFn (keys ((maxUnqual A).equivFin.symm idx))) query)
  else []

/-- Exact non-interactive XOR reconstruction of `prssWordSecret` by any authorized coalition `s`:
for every `T ∈ maxUnqual A`, `s` reads `T`'s share from a member `i ∈ s \ T` and XORs all
recovered words. -/
theorem prssWord_reconstruct (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (n : ℕ)
    (keys : maxUnqual A → BitString n) (query : List Bool) {s : Finset Party}
    (hs : A.authorized s) :
    (if query.length = n then
      BitString.listXor n (List.ofFn fun idx : Fin (maxUnqual A).card =>
        let T := (maxUnqual A).equivFin.symm idx
        let hex := exists_not_mem_of_authorized A hs T.val T.property
        let i : Party := Classical.choose hex
        have hi : i ∈ s ∧ i ∉ T.val := Classical.choose_spec hex
        prssWordShare family A n keys query i
          ⟨T.val, (mem_maxUnqualNotMem A i T.val).mpr ⟨T.property, hi.2⟩⟩)
    else []) = prssWordSecret family A n keys query := by
  simp [prssWordShare, replicatedShareOfAdditive, prssWordSecret]

/-- Real word-level PRSS experiment against coalition `B`: sample independent uniform `n`-bit keys
for all `T ∈ maxUnqual A`, hand `B`'s visible keys to `adversary`, and answer each query with
`prssWordSecret`. -/
@[expose] noncomputable def prssWordRealGame (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (adversary : OracleDistinguisher) (n : ℕ) : ProbComp Bool := do
  let keys ← ProbComp.uniform (maxUnqual A → BitString n)
  (adversary n (visibleKeysWord A B n keys)).run fun req =>
    pure (prssWordSecret family A n keys req.2)

/-- Ideal word-level PRSS experiment against coalition `B`: sample `B`'s visible keys and an
independent uniform random function `table : BitString n → BitString n`, answering each query with
`randomFunctionOracle n table`. -/
@[expose] noncomputable def prssWordIdealGame (A : AccessStructure Party)
    [DecidablePred A.authorized] (B : Finset Party)
    (adversary : OracleDistinguisher) (n : ℕ) : ProbComp Bool := do
  let keysVis ← BitString.sampleList ((visibleShares A B).card * n)
  let table ← ProbComp.uniform (BitString n → BitString n)
  (adversary n keysVis).run fun req =>
    pure (randomFunctionOracle n table req.2)

/-- Certified multi-key PRF reduction for word-level PRSS against coalition `B`: samples `B`'s
visible keys locally and simulates each secret query by XORing the visible PRF evaluations with
queries to all `|(hiddenShares A B)|` external PRF channels. -/
noncomputable def prssWordToMultiKey (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (adversary : OracleDistinguisher) :
    MultiKeyDistinguisher (hiddenShares A B).card := fun n _ => do
  let keysVis ← ProbOracleComp.sample (BitString.sampleList ((visibleShares A B).card * n))
  ProbOracleComp.simulate
    (fun req : Unit × List Bool =>
      if req.2.length = n then do
        let hidXor ← xorQueryChannels n req.2 (activeHidChannels A B fun _ => true)
        pure (BitString.listXor n
          [xorVisiblePrf family n keysVis req.2 (activeVisIndices A B fun _ => true), hidXor])
      else pure [])
    (adversary n keysVis)

/-- `prssWordToMultiKey` is oracle-PPT whenever `family` is polynomial-time and `adversary` is
oracle-PPT. -/
theorem isOraclePPT_prssWordToMultiKey {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (prssWordToMultiKey family A B adversary) :=
  isOraclePPT_sampleSimulate (Op := Unit) (opEnc := encFinEnum Unit)
    (tVis := (visibleShares A B).card) (tHid := (hiddenShares A B).card)
    (isOraclePPTOn_xorBranch (Op := Unit) (opEnc := encFinEnum Unit) hfamily
      (activeVisIndices A B fun _ => true) (activeHidChannels A B fun _ => true))
    hadversary

private theorem eval_prssWordRealGame_eq_prfMultiRealGame
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prssWordRealGame family A B adversary n) =
      ProbComp.eval (prfMultiRealGame family (hiddenShares A B).card
        (prssWordToMultiKey family A B adversary) n) := by
  unfold prssWordRealGame prssWordSecret prssWordToMultiKey
  simpa only [List.filter_true, List.map_ofFn, Function.comp_def] using
    eval_selectedWordRealGame_eq_prfMultiRealGame (Op := Unit) (n := n)
      hlength A B (fun _ _ => true) adversary

private theorem eval_prssWordIdealGame_eq_prfMultiIdealGame
    (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] {B : Finset Party}
    (hB : ¬ A.authorized B) (adversary : OracleDistinguisher) (n : ℕ) :
    ProbComp.eval (prssWordIdealGame A B adversary n) =
      ProbComp.eval (prfMultiIdealGame (hiddenShares A B).card
        (prssWordToMultiKey family A B adversary) n) := by
  have : Nonempty (Fin (hiddenShares A B).card) :=
    ⟨⟨0, Finset.card_pos.mpr (hiddenShares_nonempty A hB)⟩⟩
  simp only [prssWordIdealGame, prfMultiIdealGame, prssWordToMultiKey, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_simulate, ProbComp.eval_bind,
    ProbComp.eval_uniform, BitString.eval_sampleList, ProbOracleComp.eval_run, ProbComp.eval_pure]
  conv_rhs => rw [PMF.bind_comm]
  congr 1 with keysVis : 1
  let shift (b : BitString n) := BitString.ofList n
    (xorVisiblePrf family n keysVis (List.ofFn b) (activeVisIndices A B fun _ => true))
  rw [← uniformOfFintype_map_add_left shift,
    ← uniformOfFintype_map_sum (ι := Fin (hiddenShares A B).card) Finset.univ Finset.univ_nonempty,
    PMF.bind_map, PMF.bind_map]
  congr 1 with tables : 1
  dsimp only [Function.comp_apply]
  congr 2
  funext ⟨_, query⟩
  by_cases hq : query.length = n
  · simp [hq, randomFunctionOracle, interpret_xorQueryChannels, BitString.listXor_pair,
      ofList_listXor_eq_sum, activeHidChannels, ← List.ofFn_eq_map, List.map_ofFn, List.sum_ofFn,
      shift, BitString.ofFn_ofList hq, Function.comp_def, BitString.ofList_ofFn, Finset.sum_apply,
      List.take_of_length_le List.length_ofFn.le]
  · simp [randomFunctionOracle, hq]

/-- **Quantitative word-level PRSS security**: against any unauthorized coalition `B`, the
distinguishing advantage between `prssWordRealGame` and `prssWordIdealGame` is bounded by the sum
of `|(hiddenShares A B)|` single-key PRF advantages of the certified reduction
`prfMultiReduction family _ j (prssWordToMultiKey family A B adversary)`. -/
theorem prssWord_advantage_le {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (A : AccessStructure Party) [DecidablePred A.authorized] {B : Finset Party}
    (hB : ¬ A.authorized B) (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage (ProbComp.eval (prssWordRealGame family A B adversary n))
        (ProbComp.eval (prssWordIdealGame A B adversary n)) ≤
      ∑ j ∈ Finset.range (hiddenShares A B).card,
        Game.advantage
          (ProbComp.eval (prfRealGame id family
            (prfMultiReduction family (hiddenShares A B).card j
              (prssWordToMultiKey family A B adversary)) n))
          (ProbComp.eval (prfIdealGame id id
            (prfMultiReduction family (hiddenShares A B).card j
              (prssWordToMultiKey family A B adversary)) n)) := by
  rw [eval_prssWordRealGame_eq_prfMultiRealGame hlength A B adversary n,
    eval_prssWordIdealGame_eq_prfMultiIdealGame family A hB adversary n]
  exact advantage_prfMultiRealGame_prfMultiIdealGame_le hlength
    (prssWordToMultiKey family A B adversary) n

/-- **Single-hop threshold word-level PRSS bound**: for `(nParty, t)` threshold sharing and a
maximally corrupted coalition `|B| = t`, PRSS security reduces to a single PRF advantage (`1`
hop). -/
theorem prssWord_threshold_advantage_le_single {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {nParty t : ℕ} {B : Finset (Fin nParty)} (hcard : B.card = t)
    (adversary : OracleDistinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (prssWordRealGame family
          (AccessStructure.threshold (Fin nParty) (t + 1)) B adversary n))
        (ProbComp.eval (prssWordIdealGame
          (AccessStructure.threshold (Fin nParty) (t + 1)) B adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family
          (prfMultiReduction family
            (hiddenShares (AccessStructure.threshold (Fin nParty) (t + 1)) B).card 0
            (prssWordToMultiKey family
              (AccessStructure.threshold (Fin nParty) (t + 1)) B adversary)) n))
        (ProbComp.eval (prfIdealGame id id
          (prfMultiReduction family
            (hiddenShares (AccessStructure.threshold (Fin nParty) (t + 1)) B).card 0
            (prssWordToMultiKey family
              (AccessStructure.threshold (Fin nParty) (t + 1)) B adversary)) n)) := by
  simpa [hiddenShares_threshold_card_eq_one hcard] using
    prssWord_advantage_le hlength (AccessStructure.threshold (Fin nParty) (t + 1)) (B := B)
      (by simp [hcard]) adversary n

/-- **Asymptotic word-level PRSS security**: when `family` is a `PseudorandomFunction`, real
word-level PRSS is computationally indistinguishable from an ideal independent uniform secret
function against all oracle-PPT distinguishers corrupting any unauthorized coalition `B`. -/
theorem prssWord_indistinguishable {family : List Bool → List Bool → List Bool}
    (hfamily : PseudorandomFunction family)
    (A : AccessStructure Party) [DecidablePred A.authorized] {B : Finset Party}
    (hB : ¬ A.authorized B) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (prssWordRealGame family A B adversary n))
      (fun adversary n => ProbComp.eval (prssWordIdealGame A B adversary n))
      (IsOraclePPT encBool) := by
  intro adversary hadversary
  simpa only [eval_prssWordRealGame_eq_prfMultiRealGame hfamily.length_eq A B adversary,
      eval_prssWordIdealGame_eq_prfMultiIdealGame family A hB adversary] using
    hfamily.multiKey_constantCount (hiddenShares A B).card
      (prssWordToMultiKey family A B adversary)
      (isOraclePPT_prssWordToMultiKey hfamily.polyTime A B hadversary)

end WordPRSS

/-! ## Word-Level Non-Interactive PRZS -/

section WordPRZS

variable {Party : Type} [Fintype Party] [DecidableEq Party]

/-- Adaptive word-level PRZS distinguisher: given the unary security parameter and `B`'s corrupted
visible keys, it queries `(i, x) : Party × List Bool` to receive party `i`'s `n`-bit PRZS share at
identifier `x` and outputs a bit. -/
abbrev PRZSWordAdversary (Party : Type) := ℕ → List Bool → FunctionOracleComp Party Bool

/-- Canonical nonzero Boolean weights for `(t + 2, t)` threshold XOR-PRZS: assigns `true` to the
two parties outside `T`, and `false` on `T`. -/
@[expose] def przsThresholdBoolWeights {t : ℕ}
    (T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1))) (i : Fin (t + 2)) : Bool :=
  decide (i = przsThresholdP1 T ∨ i = przsThresholdP2 T)

/-- `przsThresholdBoolWeights` is `false` on every party in `T`. -/
theorem przsThresholdBoolWeights_eq_false_of_mem {t : ℕ}
    (T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1))) {i : Fin (t + 2)}
    (hi : i ∈ T.val) :
    przsThresholdBoolWeights T i = false := by
  simp [przsThresholdBoolWeights,
    show i ≠ przsThresholdP1 T from fun h => przsThresholdP1_not_mem T (h ▸ hi),
    show i ≠ przsThresholdP2 T from fun h => przsThresholdP2_not_mem T (h ▸ hi)]

/-- `przsThresholdBoolWeights` activates an even number (`2`) of parties for every `T`. -/
theorem przsThresholdBoolWeights_card_even {t : ℕ}
    (T : maxUnqual (AccessStructure.threshold (Fin (t + 2)) (t + 1))) :
    ((Finset.univ : Finset (Fin (t + 2))).filter
      fun i => przsThresholdBoolWeights T i = true).card % 2 = 0 := by
  have hset : ((Finset.univ : Finset (Fin (t + 2))).filter
      fun i => przsThresholdBoolWeights T i = true) =
      {przsThresholdP1 T, przsThresholdP2 T} := by
    ext i
    simp [przsThresholdBoolWeights]
  rw [hset, Finset.card_pair (przsThresholdP2_ne_P1 T).symm]

/-- Word-level non-interactive PRZS share of party `i` at identifier `query`: XOR
(`BitString.listXor`) of `prfOracle` evaluations over all `T ∈ maxUnqual A` with `c T i = true`
(or `[]` when `query.length ≠ n`). When `∀ T i, i ∈ T.val → c T i = false`, every active `T` lies
in `maxUnqualNotMem A i`, so party `i` computes its share locally without interaction. -/
@[expose] noncomputable def przsWordShare (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (c : maxUnqual A → Party → Bool) (n : ℕ) (keys : maxUnqual A → BitString n)
    (i : Party) (query : List Bool) : List Bool :=
  if query.length = n then
    BitString.listXor n (((List.ofFn (maxUnqual A).equivFin.symm).filter fun T => c T i).map
      fun T => prfOracle family n (List.ofFn (keys T)) query)
  else []

/-- **Exact zero-XOR identity for real word-level PRZS**: whenever `c T` activates an even number
of parties for each `T ∈ maxUnqual A`, XORing `przsWordShare` across all parties yields the all-zero
word `List.replicate n false` for every valid `n`-bit identifier `query`. -/
theorem przsWord_xor_sum_eq_zero {family : List Bool → List Bool → List Bool}
    (A : AccessStructure Party) [DecidablePred A.authorized]
    (c : maxUnqual A → Party → Bool)
    (hc_even : ∀ T : maxUnqual A,
      ((Finset.univ : Finset Party).filter fun i => c T i = true).card % 2 = 0)
    (n : ℕ) (keys : maxUnqual A → BitString n) {query : List Bool} (hq : query.length = n) :
    BitString.listXor n ((List.ofFn (Fintype.equivFin Party).symm).map fun i =>
        przsWordShare family A c n keys i query) =
      List.replicate n false := by
  rw [← List.ofFn_comp', BitString.listXor_eq_ofFn_sum,
    Equiv.sum_comp (Fintype.equivFin Party).symm
      (fun i => BitString.ofList n (przsWordShare family A c n keys i query))]
  simp only [przsWordShare, hq, ↓reduceIte, listXor_filter_ofFn, BitString.ofList_ofFn]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun k _ => zmod2_sum_const_even _ _ (hc_even _)]
  exact List.ofFn_const n false

/-- Hybrid word-level PRZS oracle: combines `B`'s visible PRF evaluations with independent uniform
random tables on the hidden sets. -/
private noncomputable def przsWordHiddenRandomOracle
    (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool) (n : ℕ) (keysVis : List Bool)
    (tables : Fin (hiddenShares A B).card → BitString n → BitString n)
    (i : Party) (query : List Bool) : List Bool :=
  if query.length = n then
    BitString.listXor n
      [xorVisiblePrf family n keysVis query (activeVisIndices A B (fun T => c T i)),
        BitString.listXor n ((activeHidChannels A B (fun T => c T i)).map
          fun j => randomFunctionOracle n (tables j) query)]
  else []

/-- Intermediate hybrid game in which hidden PRF evaluations are replaced by independent uniform
random tables. -/
private noncomputable def przsWordHiddenRandomGame (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool) (adversary : PRZSWordAdversary Party)
    (n : ℕ) : ProbComp Bool := do
  let keysVis ← BitString.sampleList ((visibleShares A B).card * n)
  let tables ← ProbComp.uniform (Fin (hiddenShares A B).card → BitString n → BitString n)
  (adversary n keysVis).run fun req =>
    pure (przsWordHiddenRandomOracle family A B c n keysVis tables req.1 req.2)

/-- Ideal PRZS oracle for `(t + 2, t)` threshold sharing against a maximally corrupted coalition
`|B| = t`: party `i`'s answer is a deterministic baseline computed with `family` from the corrupted
keys `keysVis`, XORed with entry `i` of the zero-sum table `table`, which the ideal game samples
uniformly and independently of `family`. Since `table` vanishes on `B`, corrupted parties' answers
are fixed by `keysVis`. -/
@[expose] noncomputable def przsThresholdIdealOracle
    (family : List Bool → List Bool → List Bool)
    {t : ℕ} (B : Finset (Fin (t + 2))) (n : ℕ) (keysVis : List Bool)
    (table : BitString n → zeroSumSubgroup B (BitString n))
    (i : Fin (t + 2)) (query : List Bool) : List Bool :=
  if query.length = n then
    let A := AccessStructure.threshold (Fin (t + 2)) (t + 1)
    let vis : List Bool := BitString.listXor n
      (((List.finRange (visibleShares A B).card).filter fun k =>
          przsThresholdBoolWeights (visibleSet A B k) i).map fun k =>
        (prfOracle family n (keyBlock n k.val keysVis) query).take n)
    BitString.listXor n [vis, List.ofFn ((table (BitString.ofList n query)).val i)]
  else []

/-- **Exact zero-XOR identity for ideal `(t + 2, t)` threshold PRZS**: XORing
`przsThresholdIdealOracle` across all `t + 2` parties yields `List.replicate n false` for every
valid `n`-bit identifier `query`. -/
theorem przsThresholdIdeal_xor_sum_eq_zero
    (family : List Bool → List Bool → List Bool)
    {t : ℕ} (B : Finset (Fin (t + 2))) (n : ℕ) (keysVis : List Bool)
    (table : BitString n → zeroSumSubgroup B (BitString n))
    {query : List Bool} (hq : query.length = n) :
    BitString.listXor n ((List.ofFn (Fintype.equivFin (Fin (t + 2))).symm).map fun i =>
        przsThresholdIdealOracle family B n keysVis table i query) =
      List.replicate n false := by
  rw [← List.ofFn_comp', BitString.listXor_eq_ofFn_sum,
    Equiv.sum_comp (Fintype.equivFin (Fin (t + 2))).symm
      (fun i => BitString.ofList n (przsThresholdIdealOracle family B n keysVis table i query))]
  simp only [przsThresholdIdealOracle, hq, ↓reduceIte, BitString.listXor_pair, ← List.ofFn_id,
    listXor_filter_ofFn, BitString.ofList_ofFn, id_eq, Finset.sum_add_distrib,
    (table (BitString.ofList n query)).property.2, add_zero]
  rw [Finset.sum_comm, Finset.sum_eq_zero fun k _ =>
    zmod2_sum_const_even _ _ (przsThresholdBoolWeights_card_even _)]
  exact List.ofFn_const n false

/-- Ideal `(t + 2, t)` threshold PRZS game against maximally corrupted coalition `B` (`|B| = t`):
samples `B`'s corrupted keys `keysVis` and an independent uniform zero-sum completion table
`table : BitString n → zeroSumSubgroup B (BitString n)`. -/
@[expose] noncomputable def przsThresholdIdealGame
    (family : List Bool → List Bool → List Bool)
    {t : ℕ} (B : Finset (Fin (t + 2)))
    (adversary : PRZSWordAdversary (Fin (t + 2))) (n : ℕ) : ProbComp Bool := do
  let A := AccessStructure.threshold (Fin (t + 2)) (t + 1)
  let keysVis ← BitString.sampleList ((visibleShares A B).card * n)
  let table ← ProbComp.uniform (BitString n → zeroSumSubgroup B (BitString n))
  (adversary n keysVis).run fun req =>
    pure (przsThresholdIdealOracle family B n keysVis table req.1 req.2)

/-- Real word-level PRZS experiment against coalition `B`. -/
@[expose] noncomputable def przsWordRealGame (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool) (adversary : PRZSWordAdversary Party)
    (n : ℕ) : ProbComp Bool := do
  let keys ← ProbComp.uniform (maxUnqual A → BitString n)
  (adversary n (visibleKeysWord A B n keys)).run fun req =>
    pure (przsWordShare family A c n keys req.1 req.2)

/-- Certified multi-key PRF reduction for word-level PRZS against coalition `B`: samples `B`'s
visible keys locally and simulates each share query `(i, x)` by XORing party `i`'s active visible
PRF evaluations with queries to party `i`'s active hidden PRF channels. -/
noncomputable def przsWordToMultiKey (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool) (adversary : PRZSWordAdversary Party) :
    MultiKeyDistinguisher (hiddenShares A B).card := fun n _ => do
  let keysVis ← ProbOracleComp.sample (BitString.sampleList ((visibleShares A B).card * n))
  ProbOracleComp.simulate
    (fun req : Party × List Bool =>
      if req.2.length = n then do
        let hidXor ← xorQueryChannels n req.2 (activeHidChannels A B fun T => c T req.1)
        pure (BitString.listXor n
          [xorVisiblePrf family n keysVis req.2 (activeVisIndices A B fun T => c T req.1), hidXor])
      else pure [])
    (adversary n keysVis)

/-- `przsWordToMultiKey` is oracle-PPT whenever `family` is polynomial-time and `adversary` is
oracle-PPT. -/
theorem isOraclePPT_przsWordToMultiKey {family : List Bool → List Bool → List Bool}
    (hfamily : ComputableInPolyTime (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool)
    {adversary : PRZSWordAdversary Party} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (przsWordToMultiKey family A B c adversary) :=
  isOraclePPT_sampleSimulate (Op := Party) (opEnc := encFinite Party)
    (tVis := (visibleShares A B).card) (tHid := (hiddenShares A B).card)
    (IsOraclePPTOn.finite_cases (tagEncoding := encFinite Party) (tag := fun p => p.2.1)
      (by realize_ppt) fun i =>
        isOraclePPTOn_xorBranch (Op := Party) (opEnc := encFinite Party) hfamily
          (activeVisIndices A B fun T => c T i) (activeHidChannels A B fun T => c T i))
    hadversary

private theorem eval_przsWordRealGame_eq_prfMultiRealGame
    {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool) (adversary : PRZSWordAdversary Party) (n : ℕ) :
    ProbComp.eval (przsWordRealGame family A B c adversary n) =
      ProbComp.eval (prfMultiRealGame family (hiddenShares A B).card
        (przsWordToMultiKey family A B c adversary) n) :=
  eval_selectedWordRealGame_eq_prfMultiRealGame (Op := Party) hlength A B (fun i T => c T i)
    adversary

private theorem eval_przsWordHiddenRandomGame_eq_prfMultiIdealGame
    (family : List Bool → List Bool → List Bool)
    (A : AccessStructure Party) [DecidablePred A.authorized] (B : Finset Party)
    (c : maxUnqual A → Party → Bool) (adversary : PRZSWordAdversary Party) (n : ℕ) :
    ProbComp.eval (przsWordHiddenRandomGame family A B c adversary n) =
      ProbComp.eval (prfMultiIdealGame (hiddenShares A B).card
        (przsWordToMultiKey family A B c adversary) n) := by
  simp only [przsWordHiddenRandomGame, prfMultiIdealGame, przsWordToMultiKey,
    ProbOracleComp.run_bind, ProbOracleComp.run_sample, ProbOracleComp.run_simulate,
    ProbComp.eval_bind, ProbComp.eval_uniform, BitString.eval_sampleList,
    ProbOracleComp.eval_run, ProbComp.eval_pure]
  pmf_swap with tables keysVis
  congr 2
  funext ⟨i, query⟩
  by_cases hq : query.length = n
  · simp [hq, przsWordHiddenRandomOracle, interpret_xorQueryChannels, randomFunctionOracle,
      List.take_of_length_le List.length_ofFn.le]
  · simp [przsWordHiddenRandomOracle, hq]

private theorem eval_przsThresholdIdealGame_eq_hiddenRandom
    (family : List Bool → List Bool → List Bool)
    {t : ℕ} {B : Finset (Fin (t + 2))} (hcard : B.card = t)
    (adversary : PRZSWordAdversary (Fin (t + 2))) (n : ℕ) :
    ProbComp.eval (przsThresholdIdealGame family B adversary n) =
      ProbComp.eval (przsWordHiddenRandomGame family
        (AccessStructure.threshold (Fin (t + 2)) (t + 1)) B
        przsThresholdBoolWeights adversary n) := by
  let A := AccessStructure.threshold (Fin (t + 2)) (t + 1)
  have hcard1 : (hiddenShares A B).card = 1 := hiddenShares_threshold_card_eq_one hcard
  let j0 : Fin (hiddenShares A B).card :=
    (hiddenShares A B).equivFin
      ⟨B, (mem_hiddenShares A B B).mpr ⟨mem_maxUnqual_threshold hcard, Finset.Subset.rfl⟩⟩
  have hfr : List.finRange (hiddenShares A B).card = [j0] := by
    refine List.ext_getElem (by simp [hcard1]) fun k hk _ => Fin.ext ?_
    simp only [List.length_finRange, hcard1] at hk
    have := j0.isLt
    omega
  have hhidden : hiddenSet A B j0 = ⟨B, mem_maxUnqual_threshold hcard⟩ :=
    Subtype.ext (by simp [hiddenSet, j0])
  dsimp only [A] at hfr hhidden
  simp only [przsThresholdIdealGame, przsWordHiddenRandomGame, ProbComp.eval_bind,
    ProbComp.eval_uniform, BitString.eval_sampleList, ProbOracleComp.eval_run]
  refine congrArg (PMF.bind _) (funext fun keysVis => ?_)
  rw [← przsThreshold_ideal_tables_eq_uniformZeroSum (D := BitString n) (G := BitString n) hcard,
    ← uniformOfFintype_map_addHom (Pi.evalAddMonoidHom _ j0) fun f => ⟨fun _ => f, rfl⟩,
    PMF.map_comp, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun tables => ?_)
  dsimp only [Function.comp_apply]
  refine congrArg (fun f => OracleComp.interpret
    (OracleComp.sumHandler ProbComp.unifOracle f) (adversary n keysVis))
    (funext fun ⟨i, query⟩ => ?_)
  by_cases hq : query.length = n
  · simp only [przsThresholdIdealOracle, przsWordHiddenRandomOracle, hq, ↓reduceIte,
      activeHidChannels, hfr, List.filter_cons, List.filter_nil, hhidden,
      xorVisiblePrf_eq_listXor, activeVisIndices, Pi.evalAddMonoidHom_apply]
    by_cases h1 : i = przsThresholdP1 ⟨B, mem_maxUnqual_threshold hcard⟩ <;>
    by_cases h2 : i = przsThresholdP2 ⟨B, mem_maxUnqual_threshold hcard⟩ <;>
      simp [przsThresholdWeights, przsThresholdBoolWeights, h1, h2, randomFunctionOracle, hq,
        listXor_eq_ofFn_sum_list, BitString.ofList_ofFn, Function.comp_def,
        (eq_neg_of_add_eq_zero_right (BitString.add_self _)).symm]
  · simp [przsThresholdIdealOracle, przsWordHiddenRandomOracle, hq]

/-- **Single-hop threshold word-level PRZS bound**: for `(t + 2, t)` threshold sharing and any
maximally corrupted coalition `|B| = t`, distinguishing real PRZS from the ideal zero-sum completion
game `przsThresholdIdealGame` reduces to a single PRF advantage (`1` hop). -/
theorem przsWord_threshold_advantage_le_single {family : List Bool → List Bool → List Bool}
    (hlength : ∀ key query, query.length = key.length → (family key query).length = key.length)
    {t : ℕ} {B : Finset (Fin (t + 2))} (hcard : B.card = t)
    (adversary : PRZSWordAdversary (Fin (t + 2))) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (przsWordRealGame family
          (AccessStructure.threshold (Fin (t + 2)) (t + 1)) B
          przsThresholdBoolWeights adversary n))
        (ProbComp.eval (przsThresholdIdealGame family B adversary n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGame id family
          (prfMultiReduction family
            (hiddenShares (AccessStructure.threshold (Fin (t + 2)) (t + 1)) B).card 0
            (przsWordToMultiKey family
              (AccessStructure.threshold (Fin (t + 2)) (t + 1)) B
              przsThresholdBoolWeights adversary)) n))
        (ProbComp.eval (prfIdealGame id id
          (prfMultiReduction family
            (hiddenShares (AccessStructure.threshold (Fin (t + 2)) (t + 1)) B).card 0
            (przsWordToMultiKey family
              (AccessStructure.threshold (Fin (t + 2)) (t + 1)) B
              przsThresholdBoolWeights adversary)) n)) := by
  rw [eval_przsThresholdIdealGame_eq_hiddenRandom family hcard adversary n,
    eval_przsWordRealGame_eq_prfMultiRealGame hlength _ B przsThresholdBoolWeights adversary n,
    eval_przsWordHiddenRandomGame_eq_prfMultiIdealGame
      family _ B przsThresholdBoolWeights adversary n]
  simpa [hiddenShares_threshold_card_eq_one hcard] using
    advantage_prfMultiRealGame_prfMultiIdealGame_le hlength
      (przsWordToMultiKey family _ B przsThresholdBoolWeights adversary) n

/-- **Asymptotic word-level `(t + 2, t)` threshold PRZS security**: when `family` is a
`PseudorandomFunction`, real `(t + 2, t)` threshold PRZS is computationally indistinguishable from
`przsThresholdIdealGame` (independent uniform zero-sum completions outside corrupted coalition `B`
with `|B| = t`) against all oracle-PPT distinguishers. -/
theorem przsWord_threshold_indistinguishable {family : List Bool → List Bool → List Bool}
    (hfamily : PseudorandomFunction family)
    {t : ℕ} {B : Finset (Fin (t + 2))} (hcard : B.card = t) :
    Game.Indistinguishable
      (fun adversary n =>
        ProbComp.eval (przsWordRealGame family
          (AccessStructure.threshold (Fin (t + 2)) (t + 1)) B
          przsThresholdBoolWeights adversary n))
      (fun adversary n => ProbComp.eval (przsThresholdIdealGame family B adversary n))
      (IsOraclePPT encBool) := by
  intro adversary hadversary
  simpa only [eval_przsThresholdIdealGame_eq_hiddenRandom family hcard adversary,
      eval_przsWordRealGame_eq_prfMultiRealGame hfamily.length_eq _ B
        przsThresholdBoolWeights adversary,
      eval_przsWordHiddenRandomGame_eq_prfMultiIdealGame family _ B
        przsThresholdBoolWeights adversary] using
    hfamily.multiKey_constantCount _
      (przsWordToMultiKey family _ B przsThresholdBoolWeights adversary)
      (isOraclePPT_przsWordToMultiKey hfamily.polyTime _ B przsThresholdBoolWeights hadversary)

end WordPRZS

end Cslib.Crypto.Protocols.SecretSharing
