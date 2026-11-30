/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.TreeSignature.Reduction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Repeat
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# Efficiency of the planted-node tree-signature reduction

Proves that `TreeSignature.indexedForger` is uniformly strict oracle PPT whenever `depth`,
`slotBound`, and `sigCap` are computable in polynomial time (in unary) and the underlying tree
forger `adversary` is strict oracle PPT. Isolating the polynomial-time machine and growth
certificates here allows them to elaborate in parallel with the probabilistic coupling hops in
`TreeSignature.IdealToLazy` and `TreeSignature.LazyToIndexed`.

## Main results

* `Cslib.Crypto.TreeSignature.isOraclePPT_indexedForger`: uniform strict oracle-PPT certificate
  for `indexedForger`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 14.6.3, Theorem 14.6, p. 600.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM

namespace TreeSignature

attribute [local fun_prop]
  ComputableInPolyTime.bool_and'
  ComputableInPolyTime.unary_dyadicSize
  IsPPTOn.replicate

@[local fun_prop]
private theorem getLastD_fp {α : Type} {encA : α ↪ List Bool} {l : α → List Bool} (d : Bool)
    (hl : ComputableInPolyTime l encA encBits) :
    ComputableInPolyTime (fun a => (l a).getLastD d) encA encBool := by
  simp only [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, ← List.getD_eq_getElem?_getD]
  fun_prop

@[local fun_prop]
private theorem encodeSignature_funProp {α : Type} {encA : α ↪ List Bool}
    {leaf : α → List Bool} {certs : α → List (List Bool × List Bool)} {last : α → List Bool}
    (hl : ComputableInPolyTime leaf encA encBits)
    (hc : ComputableInPolyTime certs encA (encList (encPair encBits encBits)))
    (hs : ComputableInPolyTime last encA encBits) :
    ComputableInPolyTime (fun a => encodeSignature (leaf a) (certs a) (last a)) encA encBits := by
  unfold encodeSignature; fun_prop

@[local fun_prop]
private theorem signatureDecoder_funProp {α : Type} {encA : α ↪ List Bool} {s : α → List Bool}
    (hs : ComputableInPolyTime s encA encBits) :
    ComputableInPolyTime (fun a => signatureDecoder.decode (s a)) encA
      (encPair encBits (encPair (encList (encPair encBits encBits)) encBits)) :=
  signatureDecoder.computableInPolyTime.comp hs

/-- The visited node-to-slot cache, encoded as a list of entries; each entry is a node path in
binary followed by its slot in unary, the path framed. -/
private abbrev encNodeCache : NodeSlotCache ↪ List Bool :=
  encList (encPair encBits encUnary)

/-- The edge-signature cache, encoded as a list of entries; each entry is an edge (a node path in
binary followed by the edge bit in unary, the path framed), framed, followed by its signature in
binary. -/
private abbrev encEdgeCache : EdgeSigCache ↪ List Bool :=
  encList (encPair (encPair encBits encUnary) encBits)

/-- A list of pairs of words, such as the pre-sampled node key pairs or a certificate chain;
each pair is its first word in binary, framed, followed by its second word in binary. -/
private abbrev encKeys : List (List Bool × List Bool) ↪ List Bool :=
  encList (encPair encBits encBits)

/-- Multi-tape encoding of `TreeLog`: queried messages (framed), sampled leaves (framed), and the
leaf-collision abort flag, each list holding its words in binary. Matches
`encPair (encList encBits) (encPair (encList encBits) encBool)`. -/
private enc_structure encTreeLog : TreeLog where
  queried : (encList encBits),
  seenLeaves : (encList encBits),
  bad : encBool

private example (l : TreeLog) :
    encTreeLog l =
      encPair (encList encBits) (encPair (encList encBits) encBool)
        (l.queried, l.seenLeaves, l.bad) := rfl

/-- Multi-tape encoding of `PlantedCaches`: visited node-to-slot cache (framed) followed by the
edge-signature cache. -/
private enc_structure encPlantedCaches : PlantedCaches where
  visited : encNodeCache,
  edges : encEdgeCache

/-- The state of `plantedTreeHandler`, encoded as a nested pair: the visited node cache (framed)
and the edge-signature cache, framed together, followed by `encTreeLog` (the queried messages,
sampled leaves, and abort flag). -/
private enc_structure encPlantedState : TreeState PlantedCaches where
  inner : encPlantedCaches,
  log : encTreeLog

private example (s : PlantedState) :
    encPlantedState s =
      encPair (encPair encNodeCache encEdgeCache) encTreeLog
        ((s.inner.visited, s.inner.edges), s.log) := rfl

/-- Multi-tape encoding of `SlotCertState`: node path in binary (framed), slot index in unary
(framed), and certificate list (`encKeys`). -/
private enc_structure encSlotCert : SlotCertState where
  node : encBits,
  slot : encUnary,
  certificates : encKeys

/-- The chain state of `certifyPlanted`, encoded as a nested pair: the node path in binary
(framed), the slot in unary (framed) and the certificates (key/signature word pairs, `encKeys`),
framed together, followed by the visited node cache (framed) and the edge-signature cache. -/
private enc_structure encPlantedCert : PlantedCertState where
  chain : encSlotCert,
  caches : encPlantedCaches

private example (s : PlantedCertState) :
    encPlantedCert s =
      encPair (encPair encBits (encPair encUnary encKeys)) (encPair encNodeCache encEdgeCache)
        ((s.chain.node, s.chain.slot, s.chain.certificates),
          (s.caches.visited, s.caches.edges)) := rfl

private theorem length_fst_getD_keys_le (keys : List (List Bool × List Bool)) (idx : ℕ) :
    (keys.getD idx ([], [])).1.length ≤ (encKeys keys).length := by
  by_cases h : idx < keys.length
  · exact (length_le_encPair_left encBits encBits _).trans
      (length_le_encList_of_mem (encPair encBits encBits) (List.getD_mem _ h))
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h)]
    exact Nat.zero_le _

/-- Parameter and verification key input to `indexedForger`. -/
private structure ForgerInput where
  parameter : ℕ
  vk : List Bool

private enc_structure encForgerInput : ForgerInput where
  parameter : encUnary,
  vk : encBits

/-- `ForgerInput` paired with the sampled target slot index. -/
private structure ForgerTarget where
  input : ForgerInput
  target : ℕ

private enc_structure encForgerTarget : ForgerTarget where
  input : encForgerInput,
  target : encUnary

/-- Caller context for `plantedTreeHandler`: `((parameter, vk), target)` paired with `keys`. -/
private structure ForgerCaller where
  ctx : ForgerTarget
  keys : List (List Bool × List Bool)

private enc_structure encForgerCaller : ForgerCaller where
  ctx : encForgerTarget,
  keys : encKeys

@[local fun_prop]
private theorem isPPTOn_plantNodeKeys (S : IndexedSignatureScheme) {slotBound : ℕ → ℕ}
    (hslot : ComputableInPolyTime slotBound encUnary encUnary) :
    IsPPTOn encForgerTarget encKeys
      (fun c : ForgerTarget =>
        plantNodeKeys S slotBound c.input.parameter c.target c.input.vk) := by
  have _ := S.keyGen_ppt
  dsimp only [plantNodeKeys]
  fun_prop

@[local fun_prop]
private theorem isOraclePPTOn_visitNodeM {γ : Type} {enc : γ ↪ List Bool}
    {cap : γ → ℕ} {path : γ → List Bool} {visited : γ → NodeSlotCache}
    (hcap : ComputableInPolyTime cap enc encUnary)
    (hpath : ComputableInPolyTime path enc encBits)
    (hvisited : ComputableInPolyTime visited enc encNodeCache) :
    IsOraclePPTOn enc (encPair encUnary encNodeCache)
      (fun a => visitNodeM (cap a) (path a) (visited a)) :=
  IsOraclePPTOn.memoize (compute := fun a _ => pure (min (visited a).length (cap a)))
    (ComputableInPolyTime.isOraclePPTOn (by fun_prop)) hpath hvisited

@[local fun_prop]
private theorem isOraclePPTOn_signEdgeM (S : IndexedSignatureScheme) {γ : Type}
    {enc : γ ↪ List Bool} {keys : γ → List (List Bool × List Bool)}
    {target sigCap idx u : γ → ℕ} {path msg : γ → List Bool} {edges : γ → EdgeSigCache}
    (hkeys : ComputableInPolyTime keys enc encKeys)
    (htarget : ComputableInPolyTime target enc encUnary)
    (hsigCap : ComputableInPolyTime sigCap enc encUnary)
    (hpath : ComputableInPolyTime path enc encBits)
    (hidx : ComputableInPolyTime idx enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary)
    (hmsg : ComputableInPolyTime msg enc encBits)
    (hedges : ComputableInPolyTime edges enc encEdgeCache) :
    IsOraclePPTOn enc (encPair encBits encEdgeCache)
      (fun a => signEdgeM S (keys a) (target a) (sigCap a) (path a) (idx a) (u a) (msg a)
        (edges a)) := by
  have _ := S.sign_ppt
  unfold signEdgeM signEdgeRaw
  exact IsOraclePPTOn.memoize
    (compute := fun a _ =>
      if idx a = target a then
        List.take (sigCap a) <$> ProbOracleComp.query ((), encPair encUnary encBits (u a, msg a))
      else
        List.take (sigCap a) <$>
          ProbOracleComp.sample (S.sign ((keys a).getD (idx a) ([], [])).2 (u a) (msg a)))
    (IsOraclePPTOn.ite (by fun_prop)
      (IsOraclePPTOn.query_take () (by fun_prop) hsigCap)
      (((S.sign_ppt.preprocess
        (prepare := fun a => (((keys a).getD (idx a) ([], [])).2, u a, msg a))
        (by fun_prop)).isOraclePPTOn (Operation := Unit)).map_with (by fun_prop)))
    (hpath.prod hu) hedges

private theorem length_le_of_mem_support_signEdgeRaw (S : IndexedSignatureScheme)
    (keys : List (List Bool × List Bool)) (target sigCap idx u : ℕ) (msg : List Bool)
    {σ : List Bool} (hσ : σ ∈ OracleComp.support (signEdgeRaw S keys target sigCap idx u msg)) :
    σ.length ≤ sigCap := by
  unfold signEdgeRaw at hσ
  split_ifs at hσ <;>
    (obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hσ; exact List.length_take_le _ _)

/-- Step parameters for `certifyStepPlanted`. -/
private structure StepPlantedArgs where
  keys : List (List Bool × List Bool)
  target : ℕ
  sigCap : ℕ
  leaf : List Bool

private enc_structure encStepPlantedArgs : StepPlantedArgs where
  keys : encKeys,
  target : encUnary,
  sigCap : encUnary,
  leaf : encBits

/-- Input to `certifyStepPlanted`. -/
private structure StepPlantedIn where
  args : StepPlantedArgs
  state : PlantedCertState

private enc_structure encStepPlantedIn : StepPlantedIn where
  args : encStepPlantedArgs,
  state : encPlantedCert

/-- Intermediate result after `visitNodeM` inside `certifyStepPlanted`. -/
private structure VisitResult where
  childSlot : ℕ
  visited : NodeSlotCache

private enc_structure encVisitResult : VisitResult where
  childSlot : encUnary,
  visited : encNodeCache

/-- State after `visitNodeM` inside `certifyStepPlanted`. -/
private structure StepPlantedMid where
  base : StepPlantedIn
  visit : VisitResult

private enc_structure encStepPlantedMid : StepPlantedMid where
  base : encStepPlantedIn,
  visit : encVisitResult

/-- Result of `signEdgeM` inside `certifyStepPlanted`. -/
private structure SignEdgeResult where
  sig : List Bool
  edges : EdgeSigCache

private enc_structure encSignEdgeResult : SignEdgeResult where
  sig : encBits,
  edges : encEdgeCache

private theorem isOraclePPTOn_certifyStepPlanted (S : IndexedSignatureScheme) :
    IsOraclePPTOn encStepPlantedIn encPlantedCert
      (fun q : StepPlantedIn =>
        certifyStepPlanted S q.args.keys q.args.target q.args.sigCap q.args.leaf q.state) := by
  have hbit : ComputableInPolyTime
      (fun q : StepPlantedIn => q.args.leaf.getD q.state.chain.node.length false)
      encStepPlantedIn encBool :=
    .bitsGetDWithInput (by fun_prop) (by fun_prop) false
  have hpath : ComputableInPolyTime
      (fun q : StepPlantedIn =>
        q.state.chain.node ++ [q.args.leaf.getD q.state.chain.node.length false])
      encStepPlantedIn encBits :=
    .bitsAppend (by fun_prop) (.bitsCons hbit (.const []))
  have hchildPk : ComputableInPolyTime
      (fun r : StepPlantedMid => (r.base.args.keys.getD r.visit.childSlot ([], [])).1)
      encStepPlantedMid encBits :=
    (ComputableInPolyTime.listGetDWithInput (by fun_prop) (by fun_prop) ([], [])).fst'
  have hvisit : IsOraclePPTOn encStepPlantedIn encVisitResult
      (fun q => (fun p => (⟨p.1, p.2⟩ : VisitResult)) <$>
        visitNodeM q.args.keys.length
          (q.state.chain.node ++ [q.args.leaf.getD q.state.chain.node.length false])
          q.state.caches.visited) :=
    (isOraclePPTOn_visitNodeM (enc := encStepPlantedIn) (cap := fun q => q.args.keys.length)
      (path := fun q => q.state.chain.node ++ [q.args.leaf.getD q.state.chain.node.length false])
      (visited := fun q => q.state.caches.visited) (by fun_prop) hpath (by fun_prop)).map_with
      (f := fun _ p => (⟨p.1, p.2⟩ : VisitResult)) (by fun_prop)
  have hsign : IsOraclePPTOn encStepPlantedMid encSignEdgeResult
      (fun r => (fun p => (⟨p.1, p.2⟩ : SignEdgeResult)) <$>
        signEdgeM S r.base.args.keys r.base.args.target r.base.args.sigCap
          r.base.state.chain.node r.base.state.chain.slot
          (r.base.args.leaf.getD r.base.state.chain.node.length false).toNat
          (r.base.args.keys.getD r.visit.childSlot ([], [])).1 r.base.state.caches.edges) :=
    (isOraclePPTOn_signEdgeM S (enc := encStepPlantedMid)
      (keys := fun r => r.base.args.keys) (target := fun r => r.base.args.target)
      (sigCap := fun r => r.base.args.sigCap) (path := fun r => r.base.state.chain.node)
      (idx := fun r => r.base.state.chain.slot)
      (u := fun r => (r.base.args.leaf.getD r.base.state.chain.node.length false).toNat)
      (msg := fun r => (r.base.args.keys.getD r.visit.childSlot ([], [])).1)
      (edges := fun r => r.base.state.caches.edges)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      ((by fun_prop : ComputableInPolyTime Bool.toNat encBool encUnary).comp
        (hbit.comp (by fun_prop))) hchildPk (by fun_prop)).map_with
      (f := fun _ p => (⟨p.1, p.2⟩ : SignEdgeResult)) (by fun_prop)
  have hpost : ComputableInPolyTime
      (fun s : StepPlantedMid × SignEdgeResult =>
        (⟨⟨s.1.base.state.chain.node ++
            [s.1.base.args.leaf.getD s.1.base.state.chain.node.length false],
          s.1.visit.childSlot,
          s.1.base.state.chain.certificates ++
            [((s.1.base.args.keys.getD s.1.visit.childSlot ([], [])).1, s.2.sig)]⟩,
          ⟨s.1.visit.visited, s.2.edges⟩⟩ : PlantedCertState))
      (encPair encStepPlantedMid encSignEdgeResult) encPlantedCert :=
    encPlantedCert_mk_polyTime
      (encSlotCert_mk_polyTime
        (hpath.comp (by fun_prop))
        (by fun_prop)
        (.listAppend' (by fun_prop)
          (.cons' ((hchildPk.comp (.fst encStepPlantedMid _)).prod (by fun_prop)) (.const []))))
      (by fun_prop)
  have hmid := (hsign.map_with
      (f := fun (mid : StepPlantedMid) (res : SignEdgeResult) =>
        (⟨⟨mid.base.state.chain.node ++
            [mid.base.args.leaf.getD mid.base.state.chain.node.length false],
          mid.visit.childSlot,
          mid.base.state.chain.certificates ++
            [((mid.base.args.keys.getD mid.visit.childSlot ([], [])).1, res.sig)]⟩,
          ⟨mid.visit.visited, res.edges⟩⟩ : PlantedCertState))
      hpost).preprocess
    (input := encPair encStepPlantedIn encVisitResult)
    (prepare := fun p : StepPlantedIn × VisitResult => (⟨p.1, p.2⟩ : StepPlantedMid))
    (by fun_prop)
  dsimp only at hmid
  refine (hvisit.bind_with
    (second := fun (q : StepPlantedIn) (v : VisitResult) =>
      (fun res : SignEdgeResult =>
        (⟨⟨q.state.chain.node ++ [q.args.leaf.getD q.state.chain.node.length false],
          v.childSlot,
          q.state.chain.certificates ++ [((q.args.keys.getD v.childSlot ([], [])).1, res.sig)]⟩,
          ⟨v.visited, res.edges⟩⟩ : PlantedCertState)) <$>
      (fun p => (⟨p.1, p.2⟩ : SignEdgeResult)) <$>
        signEdgeM S q.args.keys q.args.target q.args.sigCap q.state.chain.node q.state.chain.slot
          (q.args.leaf.getD q.state.chain.node.length false).toNat
          (q.args.keys.getD v.childSlot ([], [])).1 q.state.caches.edges)
    hmid).congr fun q _ _ _ => ?_
  simp only [certifyStepPlanted, map_eq_pure_bind, bind_assoc, pure_bind]

/-- Input to `certifyPlanted`. -/
private structure CertLoopIn where
  keys : List (List Bool × List Bool)
  target : ℕ
  sigCap : ℕ
  parameter : ℕ
  leaf : List Bool
  caches : PlantedCaches

private enc_structure encCertLoopIn : CertLoopIn where
  keys : encKeys,
  target : encUnary,
  sigCap : encUnary,
  parameter : encUnary,
  leaf : encBits,
  caches : encPlantedCaches

/-- Size invariant tracked across the `depth n - 1` iterations of `certifyPlanted`. -/
private structure PlantedLoopInv (Mv Me : ℕ) (a : CertLoopIn) (i : ℕ)
    (state : PlantedCertState) : Prop where
  node_len : state.chain.node.length = i
  idx_le : state.chain.slot ≤ Mv
  certs_len : state.chain.certificates.length = i
  certs_bound : ∀ c ∈ state.chain.certificates,
    c.1.length ≤ (encKeys a.keys).length ∧ c.2.length ≤ Me
  visited_le : ∀ e ∈ state.caches.visited, e.2 ≤ Mv
  edges_le : ∀ e ∈ state.caches.edges, e.2.length ≤ Me
  visited_enc_le : (encNodeCache state.caches.visited).length ≤
    (encNodeCache a.caches.visited).length + i * (4 * (i + 1) + 2 * Mv + 3)
  edges_enc_le : (encEdgeCache state.caches.edges).length ≤
    (encEdgeCache a.caches.edges).length + i * (8 * i + 2 * Me + 11)

private theorem plantedLoopInv_step (S : IndexedSignatureScheme) {Mv Me : ℕ} (a : CertLoopIn)
    (hMv : a.keys.length ≤ Mv) (hMe : a.sigCap ≤ Me) (i : ℕ) (state : PlantedCertState)
    (hinv : PlantedLoopInv Mv Me a i state) (next : PlantedCertState)
    (hnext : next ∈ OracleComp.support
      (certifyStepPlanted S a.keys a.target a.sigCap a.leaf state)) :
    PlantedLoopInv Mv Me a (i + 1) next := by
  rcases a with ⟨keys, target, sigCap, n, leaf, ⟨visited₀, edges₀⟩⟩
  rcases state with ⟨⟨node, idx, certs⟩, ⟨visited, edges⟩⟩
  supp_cases hnext [certifyStepPlanted, OracleComp.support] with
    ⟨⟨childIdx, visited'⟩, hvisStep, ⟨σ, edges'⟩, hedgStep, rfl⟩
  have hvBound := ProbOracleComp.memoize_call_size_le encBits encUnary
    (fun _ => pure (min visited.length keys.length))
    (node ++ [leaf.getD node.length false]) visited Mv
    (fun e he => by simpa only [encUnary_apply, List.length_replicate] using hinv.visited_le e he)
    (fun val hval => by
      simpa only [OracleComp.eq_of_mem_supportWith_pure hval, encUnary_apply,
        List.length_replicate] using (Nat.min_le_right _ _).trans hMv)
    hvisStep
  have heBound := ProbOracleComp.memoize_call_size_le (encPair encBits encUnary) encBits
    (fun _ => signEdgeRaw S keys target sigCap idx
      (leaf.getD node.length false).toNat (keys.getD childIdx ([], [])).1)
    (node, (leaf.getD node.length false).toNat) edges Me hinv.edges_le
    (fun _ hval =>
      (length_le_of_mem_support_signEdgeRaw S keys target sigCap idx _ _ hval).trans hMe)
    hedgStep
  obtain ⟨hvVal, hvCache, hvEnc⟩ := hvBound
  obtain ⟨heVal, heCache, heEnc⟩ := heBound
  simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate,
    List.length_append, List.length_singleton, hinv.node_len]
    at hvVal hvCache hvEnc heVal heCache heEnc
  refine ⟨by simp [hinv.node_len], hvVal, by simp [hinv.certs_len],
    fun c hc => (List.mem_append.mp hc).elim (hinv.certs_bound c) fun h =>
      List.mem_singleton.mp h ▸ ⟨length_fst_getD_keys_le keys childIdx, heVal⟩,
    hvCache, heCache, ?_, ?_⟩
  · linarith only [hinv.visited_enc_le, hvEnc]
  · linarith only [hinv.edges_enc_le, heEnc, Bool.toNat_le (leaf.getD i false)]

private theorem plantedLoopInv_enc_bounds {Mv Me d i : ℕ} {a : CertLoopIn}
    {state : PlantedCertState} (hi : i ≤ d)
    (hinv : PlantedLoopInv Mv Me a i state) :
    (encKeys state.chain.certificates).length ≤
      d * (2 * (2 * (encKeys a.keys).length + 1 + Me) + 1) ∧
    (encNodeCache state.caches.visited).length ≤
      (encNodeCache a.caches.visited).length + d * (4 * (d + 1) + 2 * Mv + 3) ∧
    (encEdgeCache state.caches.edges).length ≤
      (encEdgeCache a.caches.edges).length + d * (8 * d + 2 * Me + 11) := by
  refine ⟨le_trans (length_encList_le (encPair encBits encBits) _ fun c hc => by
      obtain ⟨h1, h2⟩ := hinv.certs_bound c hc
      enc_len) (Nat.mul_le_mul_right _ (hinv.certs_len ▸ hi)),
    hinv.visited_enc_le.trans (by gcongr),
    hinv.edges_enc_le.trans (by gcongr)⟩

/-- Component size bounds read off `encCertLoopIn`. -/
private structure CertLoopBounds (a : CertLoopIn) : Prop where
  keys_len : a.keys.length ≤ (encCertLoopIn a).length
  encKeys_len : (encKeys a.keys).length ≤ (encCertLoopIn a).length
  sigCap_le : a.sigCap ≤ (encCertLoopIn a).length
  param_le : a.parameter ≤ (encCertLoopIn a).length
  visited_len : (encNodeCache a.caches.visited).length ≤ (encCertLoopIn a).length
  edges_len : (encEdgeCache a.caches.edges).length ≤ (encCertLoopIn a).length

private theorem certLoopBounds (a : CertLoopIn) : CertLoopBounds a := by
  rcases a with ⟨keys, target, sigCap, n, leaf, ⟨visited, edges⟩⟩
  have hk := length_le_length_encList (encPair encBits encBits) keys
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    enc_len [encCertLoopIn_apply, encPlantedCaches_apply, encKeys]

private theorem isOraclePPTOn_certifyPlanted (S : IndexedSignatureScheme) {depth : ℕ → ℕ}
    (hdepth : ComputableInPolyTime depth encUnary encUnary) :
    IsOraclePPTOn encCertLoopIn encPlantedCert
      (fun a : CertLoopIn =>
        certifyPlanted S depth a.keys a.target a.sigCap a.parameter a.leaf a.caches) := by
  obtain ⟨cd, dd, hdd⟩ := hdepth.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate] at hdd
  let bound (L : ℕ) : ℕ :=
    let d := cd * (L + 1) ^ dd
    let certB := d * (2 * (3 * L + 1) + 1)
    2 * (2 * d + 1 + (2 * L + 1 + certB)) + 1 +
      (2 * (L + d * (4 * (d + 1) + 2 * L + 3)) + 1 + (L + d * (8 * d + 2 * L + 11)))
  refine (IsOraclePPTOn.iterateWith_spec (input := encCertLoopIn) (stateEncoding := encPlantedCert)
    (count := fun a : CertLoopIn => depth a.parameter - 1)
    (initial := fun a => (⟨⟨[], 0, []⟩, a.caches⟩ : PlantedCertState))
    (step := fun (a : CertLoopIn) state =>
      certifyStepPlanted S a.keys a.target a.sigCap a.leaf state)
    (by fun_prop) (by fun_prop)
    ((isOraclePPTOn_certifyStepPlanted S).preprocess
      (prepare := fun pair : CertLoopIn × PlantedCertState =>
        (⟨⟨pair.1.keys, pair.1.target, pair.1.sigCap, pair.1.leaf⟩, pair.2⟩ : StepPlantedIn))
      (by fun_prop))
    (fun a i state => PlantedLoopInv (encCertLoopIn a).length (encCertLoopIn a).length a i state)
    (fun a => ⟨rfl, Nat.zero_le _, rfl, List.forall_mem_nil _,
      fun e he => by
        simpa only [encUnary_apply, List.length_replicate] using
          ((length_le_encPair_right encBits encUnary e).trans
            (length_le_encList_of_mem (encPair encBits encUnary) he)).trans
            (certLoopBounds a).visited_len,
      fun e he =>
        ((length_le_encPair_right (encPair encBits encUnary) encBits e).trans
          (length_le_encList_of_mem (encPair (encPair encBits encUnary) encBits) he)).trans
          (certLoopBounds a).edges_len,
      by simp, by simp⟩)
    (fun a i state _ hinv next hnext =>
      plantedLoopInv_step S a (certLoopBounds a).keys_len (certLoopBounds a).sigCap_le i state hinv
        next hnext)
    (size := fun a => bound (encCertLoopIn a).length)
    (PolyBounded.of_polynomiallyBounded _ (by dsimp only [bound]; fun_prop))
    (fun (a : CertLoopIn) i ⟨⟨node, idx, certs⟩, ⟨visited, edges⟩⟩ hi hinv => by
      have hb := certLoopBounds a
      have hKE := hb.encKeys_len
      have hpar := hb.param_le
      have hVE := hb.visited_len
      have hEE := hb.edges_len
      have hi' : i ≤ cd * ((encCertLoopIn a).length + 1) ^ dd :=
        (hi.trans (Nat.sub_le _ _)).trans ((hdd a.parameter).trans (by gcongr))
      obtain ⟨hcB, hvB, heB⟩ := plantedLoopInv_enc_bounds hi' hinv
      have hnode := hinv.node_len ▸ hi'
      have hidx : idx ≤ (encCertLoopIn a).length := hinv.idx_le
      have hcB' := hcB.trans
        (Nat.mul_le_mul_left _ (by omega : _ ≤ 2 * (3 * (encCertLoopIn a).length + 1) + 1))
      dsimp only [bound] at hcB' hvB heB hnode ⊢
      enc_len [encPlantedCert_apply, encSlotCert_apply, encPlantedCaches_apply])).1

/-- Signing-oracle request paired with `PlantedState`. -/
private structure ReqAndState where
  request : Unit × List Bool
  state : PlantedState

private enc_structure encReqAndState : ReqAndState where
  request : (encPair (encFinEnum Unit) encBits),
  state : encPlantedState

/-- Full input bundle for `plantedTreeHandler`. -/
private structure HandlerCall where
  caller : ForgerCaller
  call : ReqAndState

private enc_structure encHandlerCall : HandlerCall where
  caller : encForgerCaller,
  call : encReqAndState

/-- `HandlerCall` paired with the sampled leaf. -/
private structure HandlerLeaf where
  base : HandlerCall
  leaf : List Bool

private enc_structure encHandlerLeaf : HandlerLeaf where
  base : encHandlerCall,
  leaf : encBits

private theorem isOraclePPTOn_plantedTreeHandler (S : IndexedSignatureScheme)
    {depth sigCap : ℕ → ℕ}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hsigCap : ComputableInPolyTime sigCap encUnary encUnary) :
    IsOraclePPTOn
      (encPair encForgerCaller (encPair (encPair (encFinEnum Unit) encBits) encPlantedState))
      (encPair encBits encPlantedState)
      (fun pair : ForgerCaller × ((Unit × List Bool) × PlantedState) =>
        plantedTreeHandler S depth pair.1.keys pair.1.ctx.target
          (sigCap pair.1.ctx.input.parameter) pair.1.ctx.input.parameter
          pair.2.1 pair.2.2) := by
  have hcert := (isOraclePPTOn_certifyPlanted S hdepth).preprocess (input := encHandlerLeaf)
    (prepare := fun q : HandlerLeaf =>
      (⟨q.base.caller.keys, q.base.caller.ctx.target,
        sigCap q.base.caller.ctx.input.parameter, q.base.caller.ctx.input.parameter,
        q.leaf, q.base.call.state.inner⟩ : CertLoopIn)) (by fun_prop)
  have hsignLast := isOraclePPTOn_signEdgeM S (enc := encPair encHandlerLeaf encPlantedCert)
    (keys := fun r => r.1.base.caller.keys)
    (target := fun r => r.1.base.caller.ctx.target)
    (sigCap := fun r => sigCap r.1.base.caller.ctx.input.parameter)
    (path := fun r => r.2.chain.node)
    (idx := fun r => r.2.chain.slot)
    (u := fun r => (r.1.leaf.getLastD false).toNat)
    (msg := fun r => r.1.base.call.request.2)
    (edges := fun r => r.2.caches.edges)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hleafBody : IsOraclePPTOn encHandlerLeaf (encPair encBits encPlantedState)
      (fun q : HandlerLeaf =>
        if q.base.call.state.log.seenLeaves.contains q.leaf then
          pure ([], ⟨q.base.call.state.inner,
            ⟨q.base.call.request.2 :: q.base.call.state.log.queried,
              q.base.call.state.log.seenLeaves, true⟩⟩)
        else do
          let cert ← certifyPlanted S depth q.base.caller.keys q.base.caller.ctx.target
            (sigCap q.base.caller.ctx.input.parameter) q.base.caller.ctx.input.parameter
            q.leaf q.base.call.state.inner
          let (σ, edges'') ← signEdgeM S q.base.caller.keys q.base.caller.ctx.target
            (sigCap q.base.caller.ctx.input.parameter) cert.chain.node cert.chain.slot
            (q.leaf.getLastD false).toNat q.base.call.request.2 cert.caches.edges
          return (encodeSignature q.leaf cert.chain.certificates σ,
            ⟨⟨cert.caches.visited, edges''⟩,
              ⟨q.base.call.request.2 :: q.base.call.state.log.queried,
                q.leaf :: q.base.call.state.log.seenLeaves, false⟩⟩)) :=
    IsOraclePPTOn.cond (by fun_prop) (ComputableInPolyTime.isOraclePPTOn (by fun_prop))
      (hcert.bind_with (hsignLast.bind_with (ComputableInPolyTime.isOraclePPTOn (by fun_prop))))
  have hmain : IsOraclePPTOn encHandlerCall (encPair encBits encPlantedState)
      (fun h : HandlerCall =>
        plantedTreeHandler S depth h.caller.keys h.caller.ctx.target
          (sigCap h.caller.ctx.input.parameter) h.caller.ctx.input.parameter
          h.call.request h.call.state) := by
    unfold plantedTreeHandler
    exact IsOraclePPTOn.ite
      (condition := fun h : HandlerCall => h.call.request.2.length = h.caller.ctx.input.parameter)
      (by fun_prop)
      (IsOraclePPTOn.cond
        (condition := fun h : HandlerCall => h.call.state.log.bad)
        (by fun_prop)
        (ComputableInPolyTime.isOraclePPTOn (by fun_prop))
        (((by fun_prop : ComputableInPolyTime (fun h : HandlerCall =>
            depth h.caller.ctx.input.parameter) encHandlerCall encUnary).sampleList).isOraclePPTOn
          |>.bind_with (hleafBody.preprocess
            (input := encPair encHandlerCall encBits)
            (prepare := fun p : HandlerCall × List Bool => (⟨p.1, p.2⟩ : HandlerLeaf))
            (by fun_prop))))
      (ComputableInPolyTime.isOraclePPTOn (by fun_prop))
  exact hmain.preprocess
    (input := encPair encForgerCaller (encPair (encPair (encFinEnum Unit) encBits) encPlantedState))
    (prepare := fun pair : ForgerCaller × ((Unit × List Bool) × PlantedState) =>
      (⟨pair.1, ⟨pair.2.1, pair.2.2⟩⟩ : HandlerCall))
    (by fun_prop)

private def plantedStateGrowth (depth sigCap : ℕ → ℕ) (c : ForgerCaller)
    (w : List Bool) : ℕ :=
  let d := depth c.ctx.input.parameter
  4 * (d * (4 * (d + 1) + 2 * c.keys.length + 3)) +
    2 * ((d + 1) * (8 * d + 2 * sigCap c.ctx.input.parameter + 11)) +
    2 * (2 * w.length + 2) + 2 * (2 * d + 2)

private theorem plantedState_length_eq (state : PlantedState) :
    (encPlantedState state).length =
      4 * (encNodeCache state.inner.visited).length +
      2 * (encEdgeCache state.inner.edges).length +
      2 * (encList encBits state.log.queried).length +
      2 * (encList encBits state.log.seenLeaves).length + 6 := by
  rcases state with ⟨⟨v, e⟩, ⟨q, sl, b⟩⟩
  enc_len [encPlantedState_apply, encPlantedCaches_apply, encTreeLog_apply, List.length_singleton]

private theorem plantedTreeHandler_preserve (S : IndexedSignatureScheme) (depth sigCap : ℕ → ℕ)
    (c : ForgerCaller) (request : Unit × List Bool) (state : PlantedState)
    (hinv : (∀ e ∈ state.inner.visited, e.2 ≤ c.keys.length) ∧
      (∀ e ∈ state.inner.edges, e.2.length ≤ sigCap c.ctx.input.parameter))
    (result : List Bool × PlantedState)
    (hresult : result ∈ OracleComp.support
      (plantedTreeHandler S depth c.keys c.ctx.target (sigCap c.ctx.input.parameter)
        c.ctx.input.parameter request state)) :
    ((∀ e ∈ result.2.inner.visited, e.2 ≤ c.keys.length) ∧
      (∀ e ∈ result.2.inner.edges, e.2.length ≤ sigCap c.ctx.input.parameter)) ∧
    (encPlantedState result.2).length ≤
      (encPlantedState state).length + plantedStateGrowth depth sigCap c request.2 := by
  rcases state with ⟨⟨visited, edges⟩, ⟨queried, seenLeaves, bad⟩⟩
  obtain ⟨hvis, hedg⟩ := hinv
  have hqCons : (encList encBits (request.2 :: queried)).length ≤
      (encList encBits queried).length + (2 * request.2.length + 2) := by
    simp only [encList_cons, List.length_append, length_frame, encBits_apply]; omega
  have hpure (b' : Bool) :
      ((∀ e ∈ visited, e.2 ≤ c.keys.length) ∧
        (∀ e ∈ edges, e.2.length ≤ sigCap c.ctx.input.parameter)) ∧
      (encPlantedState ⟨⟨visited, edges⟩, ⟨request.2 :: queried, seenLeaves, b'⟩⟩).length ≤
        (encPlantedState ⟨⟨visited, edges⟩, ⟨queried, seenLeaves, bad⟩⟩).length +
          plantedStateGrowth depth sigCap c request.2 :=
    ⟨⟨hvis, hedg⟩, by simp only [plantedState_length_eq, plantedStateGrowth]; omega⟩
  unfold plantedTreeHandler at hresult
  dsimp only at hresult
  split_ifs at hresult with hmsg hbad
  · rw [OracleComp.eq_of_mem_supportWith_pure hresult]; exact hpure true
  · obtain ⟨leaf, hleaf, hrest⟩ := OracleComp.mem_supportWith_bind_iff.mp hresult
    have hleafLen := BitString.length_of_mem_support_uniformList <| by
      rwa [← BitString.eval_sampleList, ← ProbOracleComp.support_sample]
    split_ifs at hrest with hcoll
    · rw [OracleComp.eq_of_mem_supportWith_pure hrest]; exact hpure true
    · supp_cases hrest with
        ⟨⟨⟨node, idx, certs⟩, ⟨visited', edges'⟩⟩, hcert, ⟨σ, edges''⟩, hsig, rfl⟩
      let loopIn : CertLoopIn :=
        ⟨c.keys, c.ctx.target, sigCap c.ctx.input.parameter, c.ctx.input.parameter,
          leaf, ⟨visited, edges⟩⟩
      have hloop := OracleComp.iterate_invariant
        (PlantedLoopInv c.keys.length (sigCap c.ctx.input.parameter) loopIn)
        ⟨rfl, Nat.zero_le _, rfl, by simp, hvis, hedg, by simp [loopIn], by simp [loopIn]⟩
        (fun i st _ hi => plantedLoopInv_step S loopIn le_rfl le_rfl i st hi) _ hcert
      obtain ⟨-, hvB, heB⟩ :=
        plantedLoopInv_enc_bounds (Nat.sub_le (depth c.ctx.input.parameter) 1) hloop
      have heLast := ProbOracleComp.memoize_call_size_le (encPair encBits encUnary) encBits
        (fun _ => signEdgeRaw S c.keys c.ctx.target (sigCap c.ctx.input.parameter) idx
          (leaf.getLastD false).toNat request.2)
        (node, (leaf.getLastD false).toNat) edges' (sigCap c.ctx.input.parameter) hloop.edges_le
        (fun _ hval =>
          length_le_of_mem_support_signEdgeRaw S c.keys c.ctx.target
            (sigCap c.ctx.input.parameter) idx _ _ hval)
        hsig
      obtain ⟨_, heLastCache, heLastEnc⟩ := heLast
      simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate,
        hloop.node_len] at heLastEnc
      have hslCons : (encList encBits (leaf :: seenLeaves)).length ≤
          (encList encBits seenLeaves).length + (2 * depth c.ctx.input.parameter + 2) := by
        simp only [encList_cons, List.length_append, length_frame, encBits_apply, hleafLen]; omega
      refine ⟨⟨hloop.visited_le, heLastCache⟩, ?_⟩
      rw [plantedState_length_eq, plantedState_length_eq]
      dsimp only [plantedStateGrowth, loopIn, encNodeCache, encEdgeCache] at hvB heB heLastEnc ⊢
      linarith only [hvB, heB, heLastEnc, Bool.toNat_le (leaf.getLastD false), hslCons, hqCons,
        Nat.sub_le (depth c.ctx.input.parameter) 1]
  · rw [OracleComp.eq_of_mem_supportWith_pure hresult]; exact hpure bad

/-- Input bundle for `extractForgery`. -/
private structure ExtractIn where
  depthVal : ℕ
  target : ℕ
  visited : NodeSlotCache
  msg : List Bool
  sig : List Bool

private enc_structure encExtractIn : ExtractIn where
  depthVal : encUnary,
  target : encUnary,
  visited : encNodeCache,
  msg : encBits,
  sig : encBits

/-- Decoded signature fields bundled with `ExtractIn` and target path length. -/
private structure ExtractMid where
  base : ExtractIn
  leaf : List Bool
  certs : List (List Bool × List Bool)
  lastSig : List Bool
  pathLen : ℕ

private enc_structure encExtractMid : ExtractMid where
  base : encExtractIn,
  leaf : encBits,
  certs : encKeys,
  lastSig : encBits,
  pathLen : encUnary

private theorem computableInPolyTime_extractForgery :
    ComputableInPolyTime
      (fun q : ExtractIn =>
        extractForgery q.depthVal q.target q.visited q.msg q.sig)
      encExtractIn (encPair encUnary (encPair encBits encBits)) := by
  have hdec := signatureDecoder.computableInPolyTime.comp
    (by fun_prop : ComputableInPolyTime ExtractIn.sig encExtractIn encBits)
  have hmid : ComputableInPolyTime
      (fun q : ExtractIn =>
        let decoded := signatureDecoder.decode q.sig
        (⟨q, decoded.1, decoded.2.1, decoded.2.2,
          ((q.visited.filter fun e => e.2 == q.target).headD ([], 0)).1.length⟩ : ExtractMid))
      encExtractIn encExtractMid :=
    encExtractMid_mk_polyTime ComputableInPolyTime.id'
      hdec.fst' hdec.snd'.fst' hdec.snd'.snd' (by fun_prop)
  have hbit := (by fun_prop : ComputableInPolyTime Bool.toNat encBool encUnary).comp
    (.bitsGetDWithInput (encIn := encExtractMid) (list := ExtractMid.leaf)
      (index := ExtractMid.pathLen) (by fun_prop) (by fun_prop) false)
  have hentry := ComputableInPolyTime.listGetDWithInput (encIn := encExtractMid)
    (list := ExtractMid.certs) (index := ExtractMid.pathLen) (by fun_prop) (by fun_prop) ([], [])
  have hstep : ComputableInPolyTime
      (fun t : ExtractMid => if t.pathLen + 1 < t.base.depthVal then
        ((t.leaf.getD t.pathLen false).toNat, t.certs.getD t.pathLen ([], []))
        else ((t.leaf.getD t.pathLen false).toNat, t.base.msg, t.lastSig))
      encExtractMid (encPair encUnary (encPair encBits encBits)) :=
    .ite_decide (by fun_prop) (hbit.prod hentry) (hbit.prod (by fun_prop))
  exact (hstep.comp hmid).of_enc_eq fun _ => by simp only [Function.comp_apply, extractForgery]

/-- Output of running `adversary` against `plantedTreeHandler`. -/
private structure ForgerRunOut where
  caller : ForgerCaller
  msg : List Bool
  sig : List Bool
  state : PlantedState

private enc_structure encForgerRunOut : ForgerRunOut where
  caller : encForgerCaller,
  msg : encBits,
  sig : encBits,
  state : encPlantedState

/-- The planted-node reduction `indexedForger` is uniformly strict oracle PPT whenever `depth`,
`slotBound`, and `sigCap` are polynomial-time in unary and `adversary` is strict oracle PPT. -/
theorem isOraclePPT_indexedForger (S : IndexedSignatureScheme) {depth slotBound sigCap : ℕ → ℕ}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hslot : ComputableInPolyTime slotBound encUnary encUnary)
    (hsigCap : ComputableInPolyTime sigCap encUnary encUnary)
    {adversary : Forger} (hA : IsOraclePPT (encPair encBits encBits) adversary) :
    IsOraclePPT (encPair encUnary (encPair encBits encBits))
      (indexedForger S depth slotBound sigCap adversary) := by
  have hgrowthP : ComputableInPolyTime (fun p : ForgerCaller × List Bool =>
      plantedStateGrowth depth sigCap p.1 p.2) (encPair encForgerCaller encBits) encUnary := by
    dsimp only [plantedStateGrowth]
    fun_prop
  have hgrowth : PolyBounded (fun p => (encPair encForgerCaller encBits p).length)
      (fun p => plantedStateGrowth depth sigCap p.1 p.2) := by
    simpa only [encUnary_apply, List.length_replicate] using hgrowthP.polyBounded_length
  have hrun := hA.run_interpret_preprocess_open_of_bounded_growth (External := Unit)
    (operationEncoding := encFinEnum Unit)
    (handler := fun c : ForgerCaller =>
      plantedTreeHandler S depth c.keys c.ctx.target (sigCap c.ctx.input.parameter)
        c.ctx.input.parameter)
    (prepare := fun c : ForgerCaller =>
      (c.ctx.input.parameter,
        encPair encUnary encBits (c.ctx.input.parameter, (c.keys.getD 0 ([], [])).1)))
    (initial := fun _ => initPlantedState)
    (growth := plantedStateGrowth depth sigCap)
    (by fun_prop) (isOraclePPTOn_plantedTreeHandler S hdepth hsigCap)
    (.const initPlantedState)
    (fun c state => (∀ e ∈ state.inner.visited, e.2 ≤ c.keys.length) ∧
      (∀ e ∈ state.inner.edges, e.2.length ≤ sigCap c.ctx.input.parameter))
    (fun _ => ⟨fun _ h => List.mem_singleton.mp h ▸ Nat.zero_le _, List.forall_mem_nil _⟩)
    hgrowth (plantedTreeHandler_preserve S depth sigCap)
  have hextractRun : ComputableInPolyTime
      (fun out : ForgerRunOut =>
        extractForgery (depth out.caller.ctx.input.parameter) out.caller.ctx.target
          out.state.inner.visited out.msg out.sig)
      encForgerRunOut (encPair encUnary (encPair encBits encBits)) :=
    computableInPolyTime_extractForgery.comp
      (by fun_prop : ComputableInPolyTime
        (fun out : ForgerRunOut =>
          (⟨depth out.caller.ctx.input.parameter, out.caller.ctx.target,
            out.state.inner.visited, out.msg, out.sig⟩ : ExtractIn))
        encForgerRunOut encExtractIn)
  have hextract : ComputableInPolyTime
      (fun pair : ForgerCaller × ((List Bool × List Bool) × PlantedState) =>
        extractForgery (depth pair.1.ctx.input.parameter) pair.1.ctx.target
          pair.2.2.inner.visited pair.2.1.1 pair.2.1.2)
      (encPair encForgerCaller (encPair (encPair encBits encBits) encPlantedState))
      (encPair encUnary (encPair encBits encBits)) :=
    hextractRun.comp
      (encForgerRunOut_mk_polyTime (.fst _ _)
        ((ComputableInPolyTime.snd _ _).fst'.fst')
        ((ComputableInPolyTime.snd _ _).fst'.snd')
        ((ComputableInPolyTime.snd _ _).snd'))
  have hplant := ((isPPTOn_plantNodeKeys S hslot).isOraclePPTOn (Operation := Unit)).preprocess
    (input := encPair encForgerInput encUnary)
    (prepare := fun p : ForgerInput × ℕ => (⟨p.1, p.2⟩ : ForgerTarget))
    (by fun_prop)
  dsimp only at hplant
  have hrunExt := (hrun.bind_with
      (second := fun (c : ForgerCaller) (out : (List Bool × List Bool) × PlantedState) =>
        pure (extractForgery (depth c.ctx.input.parameter) c.ctx.target
          out.2.inner.visited out.1.1 out.1.2))
      hextract.isOraclePPTOn).preprocess
    (input := encPair (encPair encForgerInput encUnary) encKeys)
    (prepare := fun p : (ForgerInput × ℕ) × List (List Bool × List Bool) =>
      (⟨⟨p.1.1, p.1.2⟩, p.2⟩ : ForgerCaller))
    (by fun_prop)
  dsimp only at hrunExt
  have hsample := (isPPTOn_sampleDyadicIndex
    (by fun_prop : ComputableInPolyTime (fun inp : ForgerInput => slotBound inp.parameter)
      encForgerInput encUnary)).isOraclePPTOn (Operation := Unit)
  have hmain : IsOraclePPTOn encForgerInput (encPair encUnary (encPair encBits encBits))
      (fun inp : ForgerInput =>
        indexedForger S depth slotBound sigCap adversary inp.parameter inp.vk) := by
    unfold indexedForger indexedForgerAt
    exact hsample.bind_with
      (second := fun (inp : ForgerInput) (target : ℕ) => do
        let keys ← ProbOracleComp.sample (plantNodeKeys S slotBound inp.parameter target inp.vk)
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
            (plantedTreeHandler S depth keys target (sigCap inp.parameter) inp.parameter))
          (adversary inp.parameter
            (encPair encUnary encBits (inp.parameter, (keys.getD 0 ([], [])).1)))).run
          initPlantedState
        pure (extractForgery (depth inp.parameter) target out.2.inner.visited out.1.1 out.1.2))
      (hplant.bind_with
        (second := fun (p : ForgerInput × ℕ) (keys : List (List Bool × List Bool)) => do
          let out ← (OracleComp.interpret
            (OracleComp.sumHandler
              (fun j => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin j)))
              (plantedTreeHandler S depth keys p.2 (sigCap p.1.parameter) p.1.parameter))
            (adversary p.1.parameter
              (encPair encUnary encBits (p.1.parameter, (keys.getD 0 ([], [])).1)))).run
            initPlantedState
          pure (extractForgery (depth p.1.parameter) p.2 out.2.inner.visited out.1.1 out.1.2))
        hrunExt)
  refine IsOraclePPTOn.isOraclePPT (hmain.preprocess
    (input := encPair encUnary encBits)
    (prepare := fun p : ℕ × List Bool => (⟨p.1, p.2⟩ : ForgerInput))
    (by fun_prop))

end TreeSignature

end Cslib.Crypto
