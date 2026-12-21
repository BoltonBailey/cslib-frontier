/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.TreeSignature.Reduction
import CslibFrontier.Crypto.Computational.TreeSignature.Handlers
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Iteration.Chain
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformEval
import CslibFrontier.Tactic.SuppCases
import Mathlib.Data.List.GetD

/-!
# Lazy-tree to indexed-forgery reduction for stateless tree signatures

Proves the second post-PRF game hop toward [BonehShoup2023], Section 14.6.3, Theorem 14.6, p. 600
(binary case `q = 2`): pre-sampling `dyadicSize (slotBound n)` node key pairs and planting the
indexed challenge verification key at a uniform dyadic slot `target` simulates `lazyTreeGame`
exactly whenever `Q * depth n ≤ slotBound n` and every edge signature fits in `sigCap n` bits. Any
valid tree forgery on a fresh `n`-bit message yields an indexed forgery at the deepest visited node
along the forged path (`extractForgery`).

## Main results

* `Cslib.Crypto.TreeSignature.succProbability_lazyTreeGame_le`: plug-and-pray bound reducing
  `lazyTreeGame` to `S.indexedEufCmaGame` via `indexedForger`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023],
  Section 14.6.3, Theorem 14.6, p. 600.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

namespace TreeSignature

/-- Full log entry recorded on every fresh edge signature in the pre-sampled tree experiment. -/
private structure SignedEdge where
  path : List Bool
  slot : ℕ
  index : ℕ
  msg : List Bool

private abbrev AllSignedLog := List SignedEdge

/-- Inner state of the pre-sampled tree handler parameterized by its signature-log carrier `α`. -/
private structure PresampledInnerOf (α : Type) where
  visited : NodeSlotCache
  edges : EdgeSigCache
  allSigned : α

/-- Inner state of the pre-sampled tree handler: `(visited, edges, allSigned)`. -/
private abbrev PresampledInner := PresampledInnerOf AllSignedLog

/-- State of the pre-sampled tree signing handler. -/
private abbrev PresampledState := TreeState PresampledInner

private def initPresampledState : PresampledState :=
  ⟨⟨[([], 0)], [], []⟩, ⟨[], [], false⟩⟩

/-- Extract the indexed signing oracle log `(u, msg)` at slot `target` from `allSigned`. -/
private def signedLogOf (target : ℕ) (allSigned : AllSignedLog) : List (ℕ × List Bool) :=
  (allSigned.filter fun e => e.slot == target).map fun e => (e.index, e.msg)

/-- Pure counterpart of `visitNodeM`. -/
private def visitNodePure (cap : ℕ) (path : List Bool) (visited : NodeSlotCache) :
    ℕ × NodeSlotCache :=
  match visited.lookup path with
  | some idx => (idx, visited)
  | none => let idx := min visited.length cap; (idx, (path, idx) :: visited)

private theorem run_interpret_visitNodeM {External : Type}
    (oracle : Unit × List Bool → StateT External PMF (List Bool))
    (cap : ℕ) (path : List Bool) (visited : NodeSlotCache) (ext : External) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j)) oracle)
      (visitNodeM cap path visited)).run ext =
      PMF.pure (visitNodePure cap path visited, ext) := by
  simp only [visitNodeM, visitNodePure, memoize]
  cases visited.lookup path <;>
    simp only [pure_bind, OracleComp.run_interpret_pure, Probability.PMF.monad_pure_eq_pure]

private theorem filter_headD_of_mem_unique (visited : NodeSlotCache) {p : List Bool}
    {idx : ℕ} (hmem : (p, idx) ∈ visited)
    (huniq : ∀ e₁ ∈ visited, ∀ e₂ ∈ visited, e₁.2 = e₂.2 → e₁ = e₂) :
    ((visited.filter fun e => e.2 == idx).headD ([], 0)).1 = p := by
  have hin : (p, idx) ∈ visited.filter fun e => e.2 == idx :=
    List.mem_filter.mpr ⟨hmem, beq_self_eq_true idx⟩
  cases hflt : visited.filter fun e => e.2 == idx with
  | nil => simp [hflt] at hin
  | cons hd _ =>
    obtain ⟨hhd_vis, hhd_eq⟩ := List.mem_filter.mp (hflt ▸ List.mem_cons_self)
    rw [List.headD_cons, huniq hd hhd_vis (p, idx) hmem (beq_iff_eq.mp hhd_eq)]

private theorem slot_bound_lt_dyadicSize {Q d B : ℕ} (hd : 1 ≤ d) (hB : Q * d ≤ B) :
    1 + Q * (d - 1) < dyadicSize B := by
  rcases Nat.eq_zero_or_pos Q with rfl | hQ
  · have := two_le_dyadicSize B; omega
  · have := Nat.mul_sub_left_distrib Q d 1
    have : Q ≤ Q * d := Nat.le_mul_of_pos_right Q hd
    have := lt_dyadicSize B
    omega

private theorem fst_getD_splice (front back : List (List Bool × List Bool))
    (x : List Bool × List Bool) (idx : ℕ) :
    ((front ++ (x.1, []) :: back).getD idx ([], [])).1 =
      ((front ++ x :: back).getD idx ([], [])).1 := by
  by_cases h : idx = front.length
  · subst h; simp only [List.getD_append_cons_length]
  · rw [List.getD_append_cons_of_ne front back (x.1, []) x ([], []) h]

/-- Local edge-signing step on pre-sampled `keys`, truncating fresh signatures to `sigCap` bits and
updating the ghost log via `push`. -/
private noncomputable def localSignEdgeOf {α : Type} (push : SignedEdge → α → α)
    (S : IndexedSignatureScheme) (keys : List (List Bool × List Bool)) (sigCap : ℕ)
    (path : List Bool) (idx u : ℕ) (msg : List Bool) (ea : EdgeSigCache × α) :
    PMF (List Bool × (EdgeSigCache × α)) :=
  match ea.1.lookup (path, u) with
  | some σ => PMF.pure (σ, ea)
  | none =>
    (ProbComp.eval (S.sign (keys.getD idx ([], [])).2 u msg)).map fun raw =>
      let σ := raw.take sigCap
      (σ, (((path, u), σ) :: ea.1, push ⟨path, idx, u, msg⟩ ea.2))

private noncomputable abbrev localSignEdge := @localSignEdgeOf AllSignedLog List.cons

private theorem mem_support_localSignEdge {S : IndexedSignatureScheme}
    {keys : List (List Bool × List Bool)} {sigCap : ℕ} {path : List Bool} {idx u : ℕ}
    {msg : List Bool} {edges : EdgeSigCache} {allSigned : AllSignedLog}
    {σ : List Bool} {edges' : EdgeSigCache} {allSigned' : AllSignedLog}
    (hm : (σ, edges', allSigned') ∈
      (localSignEdge S keys sigCap path idx u msg (edges, allSigned)).support) :
    (edges' = edges ∧ allSigned' = allSigned) ∨
      (edges' = ((path, u), σ) :: edges ∧ allSigned' = ⟨path, idx, u, msg⟩ :: allSigned) := by
  simp only [localSignEdge, localSignEdgeOf] at hm
  cases hlk : edges.lookup (path, u) <;> rw [hlk] at hm <;> supp_cases hm
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

private structure LocalCertStateOf (α : Type) where
  chain : SlotCertState
  inner : PresampledInnerOf α

private abbrev LocalCertState := LocalCertStateOf AllSignedLog

private noncomputable def localCertifyStepOf {α : Type} (push : SignedEdge → α → α)
    (S : IndexedSignatureScheme) (keys : List (List Bool × List Bool)) (sigCap : ℕ)
    (leaf : List Bool) (state : LocalCertStateOf α) : PMF (LocalCertStateOf α) :=
  let ⟨⟨node, idx, certs⟩, ⟨visited, edges, allSigned⟩⟩ := state
  let bit := leaf.getD node.length false
  let childPath := node ++ [bit]
  let (childIdx, visited') := visitNodePure keys.length childPath visited
  let childPk := (keys.getD childIdx ([], [])).1
  (localSignEdgeOf push S keys sigCap node idx bit.toNat childPk (edges, allSigned)).map
    fun (σ, (edges', allSigned')) =>
      ⟨⟨childPath, childIdx, certs ++ [(childPk, σ)]⟩, ⟨visited', edges', allSigned'⟩⟩

private noncomputable abbrev localCertifyStep := @localCertifyStepOf AllSignedLog List.cons

private noncomputable def localCertifyOf {α : Type} (push : SignedEdge → α → α)
    (S : IndexedSignatureScheme) (depth : ℕ → ℕ) (keys : List (List Bool × List Bool))
    (sigCap n : ℕ) (leaf : List Bool) (caches : PresampledInnerOf α) :
    PMF (LocalCertStateOf α) :=
  Nat.iterate (fun d => d.bind (localCertifyStepOf push S keys sigCap leaf)) (depth n - 1)
    (PMF.pure ⟨⟨[], 0, []⟩, caches⟩)

private noncomputable abbrev localCertify := @localCertifyOf AllSignedLog List.cons

private noncomputable def localSignBodyOf {α : Type} (push : SignedEdge → α → α)
    (S : IndexedSignatureScheme) (depth : ℕ → ℕ) (keys : List (List Bool × List Bool))
    (sigCap n : ℕ) : TreeBody (PresampledInnerOf α) :=
  fun leaf msg caches =>
    (localCertifyOf push S depth keys sigCap n leaf caches).bind fun
      ⟨⟨node, idx, certs⟩, ⟨visited', edges', allSigned'⟩⟩ =>
        (localSignEdgeOf push S keys sigCap node idx (leaf.getLastD false).toNat msg
          (edges', allSigned')).map fun (σ, (edges'', allSigned'')) =>
            (encodeSignature leaf certs σ, ⟨visited', edges'', allSigned''⟩)

private noncomputable abbrev localSignBody := @localSignBodyOf AllSignedLog List.cons

private noncomputable def localTreeHandlerOf {α : Type} (push : SignedEdge → α → α)
    (S : IndexedSignatureScheme) (depth : ℕ → ℕ) (keys : List (List Bool × List Bool))
    (sigCap n : ℕ) : Unit × List Bool → StateT (TreeState (PresampledInnerOf α)) PMF (List Bool) :=
  guardedTreeHandler depth n (localSignBodyOf push S depth keys sigCap n)

private noncomputable abbrev localTreeHandler := @localTreeHandlerOf AllSignedLog List.cons

/-- Outcome of `presampledExp`: pre-sampled node keys, candidate forgery `(msg, sig)`, and final
handler state. -/
private structure PresampledOut where
  keys : List (List Bool × List Bool)
  forgery : List Bool × List Bool
  state : PresampledState

/-- Pre-sampled tree experiment: sample `dyadicSize (slotBound n)` key pairs of `S`, then run
`adversary` against `localTreeHandler`. -/
private noncomputable def presampledExp (S : IndexedSignatureScheme)
    (depth slotBound sigCap : ℕ → ℕ) (adversary : Forger) (n : ℕ) :
    PMF PresampledOut := do
  let keys ← ProbComp.eval (OracleComp.replicate (dyadicSize (slotBound n)) (S.keyGen n))
  let pk := encProd encUnary encBits (n, (keys.getD 0 ([], [])).1)
  ((OracleComp.interpret
    (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
      (localTreeHandler S depth keys (sigCap n) n))
    (adversary n pk)).run initPresampledState).map fun (msig, st) => ⟨keys, msig, st⟩

/-- Whether `indexedForgerAt` at `target` wins on a pre-sampled outcome. -/
private def plantedWin (S : IndexedSignatureScheme) (depth : ℕ → ℕ) (n target : ℕ)
    (out : PresampledOut) : Bool :=
  let ⟨keys, (msg, sig), ⟨⟨visited, _, allSigned⟩, _⟩⟩ := out
  let (u, m, σ) := extractForgery (depth n) target visited msg sig
  !(signedLogOf target allSigned).contains (u, m) &&
    S.verify (keys.getD target ([], [])).1 u m σ

/-- Whether `adversary` wins `lazyTreeGame` on a pre-sampled outcome. -/
private def treeWinOfPresampled (S : IndexedSignatureScheme) (depth : ℕ → ℕ) (n : ℕ)
    (out : PresampledOut) : Bool :=
  let ⟨keys, (msg, sig), ⟨_, log⟩⟩ := out
  let pk := encProd encUnary encBits (n, (keys.getD 0 ([], [])).1)
  (msg.length == n) && !log.queried.contains msg && verify S depth pk msg sig

/-! ### Simulation of `plantedTreeHandler` + `indexedSigningOracle` by `localTreeHandler` -/

/-- Output invariant of `visitNodePure` parameterized by a path predicate `P`. -/
private structure VisitNodePureSpec (P : List Bool → Prop) (K : ℕ) (path : List Bool)
    (visited : NodeSlotCache) (idx : ℕ) (visited' : NodeSlotCache) : Prop where
  mem_new : (path, idx) ∈ visited'
  mono : ∀ e ∈ visited, e ∈ visited'
  length_le : visited'.length ≤ visited.length + 1
  slots_ok : ∀ e ∈ visited', P e.1 ∧ (e.2 < K → e.2 < visited'.length)
  unique : ∀ e₁ ∈ visited', ∀ e₂ ∈ visited', e₁.2 < K → e₁.2 = e₂.2 → e₁ = e₂
  mem_or_new : ∀ e ∈ visited', e ∈ visited ∨ e = (path, min visited.length K)

private theorem visitNodePure_inv {P : List Bool → Prop} {K : ℕ} {visited : NodeSlotCache}
    (path : List Bool) (hp : P path)
    (hlt : ∀ e ∈ visited, P e.1 ∧ (e.2 < K → e.2 < visited.length))
    (huniq : ∀ e₁ ∈ visited, ∀ e₂ ∈ visited, e₁.2 < K → e₁.2 = e₂.2 → e₁ = e₂) :
    let vp := visitNodePure K path visited
    VisitNodePureSpec P K path visited vp.1 vp.2 := by
  simp only [visitNodePure]
  cases hlk : visited.lookup path with
  | some _ =>
    exact ⟨List.mem_of_lookup_eq_some hlk, fun _ h => h, Nat.le_succ _, hlt, huniq, fun _ => Or.inl⟩
  | none =>
    refine ⟨List.mem_cons_self, fun _ => List.mem_cons_of_mem _, le_rfl, fun e he =>
      (List.mem_cons.mp he).elim
        (by rintro rfl; exact ⟨hp, fun _ => Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩)
        (fun ht => ⟨(hlt e ht).1, fun hK => Nat.lt_succ_of_lt ((hlt e ht).2 hK)⟩),
      fun e₁ he₁ e₂ he₂ he₁K heq => ?_, fun _ h => (List.mem_cons.mp h).symm⟩
    rcases List.mem_cons.mp he₁ with rfl | ht₁ <;> rcases List.mem_cons.mp he₂ with rfl | ht₂
    · rfl
    · have := (hlt e₂ ht₂).2 (heq ▸ he₁K)
      dsimp only at he₁K heq; omega
    · have := (hlt e₁ ht₁).2 he₁K
      dsimp only at heq; omega
    · exact huniq e₁ ht₁ e₂ ht₂ he₁K heq

private def allSignedInv (d : ℕ) (keys : List (List Bool × List Bool))
    (visited : NodeSlotCache) (edges : EdgeSigCache) (queried : List (List Bool))
    (allSigned : AllSignedLog) : Prop :=
  ∀ p idx u m, ⟨p, idx, u, m⟩ ∈ allSigned →
    (p, idx) ∈ visited ∧ edges.lookup (p, u) ≠ none ∧
    ((p.length + 1 < d ∧ ∃ (b : Bool) (childIdx : ℕ),
        b.toNat = u ∧ (p ++ [b], childIdx) ∈ visited ∧ m = (keys.getD childIdx ([], [])).1) ∨
      (p.length + 1 = d ∧ m ∈ queried))

private theorem allSignedInv_mono {d : ℕ} {keys : List (List Bool × List Bool)}
    {v₁ v₂ : NodeSlotCache} {e : EdgeSigCache} {q₁ q₂ : List (List Bool)} {a : AllSignedLog}
    (hv : ∀ x ∈ v₁, x ∈ v₂) (hq : ∀ m ∈ q₁, m ∈ q₂) (h : allSignedInv d keys v₁ e q₁ a) :
    allSignedInv d keys v₂ e q₂ a := fun p idx u m hm =>
  let ⟨hp, he, hd⟩ := h p idx u m hm
  ⟨hv _ hp, he, hd.imp (fun ⟨hl, b, c, hb, hc, hm⟩ => ⟨hl, b, c, hb, hv _ hc, hm⟩)
    (fun ⟨hl, hm⟩ => ⟨hl, hq _ hm⟩)⟩

private theorem allSignedInv_localSignEdge {S : IndexedSignatureScheme}
    {d : ℕ} {keys : List (List Bool × List Bool)} {sigCap : ℕ}
    {node msg : List Bool} {idx u : ℕ} {e : EdgeSigCache} {a : AllSignedLog}
    {v : NodeSlotCache} {q : List (List Bool)} {σ : List Bool} {e' : EdgeSigCache}
    {a' : AllSignedLog}
    (hm : (σ, (e', a')) ∈ (localSignEdge S keys sigCap node idx u msg (e, a)).support)
    (hinv : allSignedInv d keys v e q a)
    (hnew : (node, idx) ∈ v ∧
      ((node.length + 1 < d ∧ ∃ (b : Bool) (childIdx : ℕ), b.toNat = u ∧
          (node ++ [b], childIdx) ∈ v ∧ msg = (keys.getD childIdx ([], [])).1) ∨
        (node.length + 1 = d ∧ msg ∈ q))) :
    allSignedInv d keys v e' q a' := by
  rcases mem_support_localSignEdge hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hinv
  · intro p i₀ u' m hm'
    rcases List.mem_cons.mp hm' with hhead | ht
    · cases hhead
      exact ⟨hnew.1, by simp, hnew.2⟩
    · obtain ⟨hpv, hpl, hd⟩ := hinv p i₀ u' m ht
      refine ⟨hpv, ?_, hd⟩
      rw [List.lookup_cons]
      cases (p, u') == (node, u) <;> simp [hpl]

/-- Query-budgeted inner invariant tying visited paths, slot allocations, and signed edge logs. -/
private structure PresampledInnerInv (d : ℕ) (keys : List (List Bool × List Bool))
    (queried : List (List Bool)) (budget : ℕ) (inner : PresampledInner) : Prop where
  root_mem : ([], 0) ∈ inner.visited
  cap_ok : inner.visited.length + budget ≤ keys.length
  visited_ok : ∀ e ∈ inner.visited, e.1.length < d ∧ e.2 < inner.visited.length
  visited_unique : ∀ e₁ ∈ inner.visited, ∀ e₂ ∈ inner.visited, e₁.2 = e₂.2 → e₁ = e₂
  allSigned_ok : allSignedInv d keys inner.visited inner.edges queried inner.allSigned

private theorem PresampledInnerInv.mono {d : ℕ} {keys : List (List Bool × List Bool)}
    {q₁ q₂ : List (List Bool)} {b₁ b₂ : ℕ} {inner : PresampledInner}
    (h : PresampledInnerInv d keys q₁ b₁ inner) (hq : ∀ m ∈ q₁, m ∈ q₂) (hb : b₂ ≤ b₁) :
    PresampledInnerInv d keys q₂ b₂ inner :=
  ⟨h.root_mem, le_trans (Nat.add_le_add_left hb _) h.cap_ok, h.visited_ok, h.visited_unique,
    allSignedInv_mono (fun _ h => h) hq h.allSigned_ok⟩

private theorem localSignEdge_planted_spec (S : IndexedSignatureScheme)
    {d n sigCap : ℕ} (hcap : 2 ≤ S.capacity n)
    {front back : List (List Bool × List Bool)} {x : List Bool × List Bool}
    {visited : NodeSlotCache} {edges : EdgeSigCache} {queried : List (List Bool)}
    {allSigned : AllSignedLog}
    (huniq : ∀ e₁ ∈ visited, ∀ e₂ ∈ visited, e₁.2 = e₂.2 → e₁ = e₂)
    (hall : allSignedInv d (front ++ x :: back) visited edges queried allSigned)
    {path msg : List Bool} {idx u : ℕ} (hu : u ≤ 1)
    (hnew : (path, idx) ∈ visited ∧
      ((path.length + 1 < d ∧ ∃ (b : Bool) (childIdx : ℕ), b.toNat = u ∧
          (path ++ [b], childIdx) ∈ visited ∧
          msg = ((front ++ x :: back).getD childIdx ([], [])).1) ∨
        (path.length + 1 = d ∧ msg ∈ queried))) :
    PMF.RepInv (localSignEdge S (front ++ x :: back) sigCap path idx u msg (edges, allSigned))
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
          (fun q s => ProbComp.eval (S.indexedSigningOracle n x.2 q s)))
        (signEdgeM S (front ++ (x.1, []) :: back) front.length sigCap path idx u msg edges)).run
        (signedLogOf front.length allSigned))
      (fun (σ, (edges', allSigned')) => ((σ, edges'), signedLogOf front.length allSigned'))
      (fun (_, (edges', allSigned')) =>
        allSignedInv d (front ++ x :: back) visited edges' queried allSigned') := by
  refine ⟨?_, fun _ hm => allSignedInv_localSignEdge hm hall hnew⟩
  simp only [localSignEdge, localSignEdgeOf, signEdgeM, memoize]
  cases hes : edges.lookup (path, u) with
  | some _ => simp only [interp_norm, pmf_norm]
  | none =>
    simp only [signEdgeRaw]
    by_cases hidx : idx = front.length
    · subst hidx
      have hnotMem : u ∉ (signedLogOf front.length allSigned).map Prod.fst := by
        simp only [signedLogOf, List.mem_map, List.mem_filter, beq_iff_eq]
        rintro ⟨_, ⟨⟨p₀, _, u₀, m₀⟩, ⟨hm_all, rfl⟩, rfl⟩, rfl⟩
        obtain ⟨hp₀_vis, hp₀_lk, _⟩ := hall p₀ front.length u₀ m₀ hm_all
        exact hp₀_lk ((congrArg (fun p => edges.lookup (p, u₀))
          (Prod.mk.inj (huniq _ hp₀_vis _ hnew.1 rfl)).1).trans hes)
      simp only [↓reduceIte, List.getD_append_cons_length, interp_norm,
        IndexedSignatureScheme.indexedSigningOracle,
        IndexedSignatureScheme.requestDecoder.decode_enc, pmf_norm]
      dsimp only [StateT.run]
      simp only [show u < S.capacity n by omega, hnotMem, not_false_eq_true, and_self, ↓reduceIte,
        show signedLogOf front.length (⟨path, front.length, u, msg⟩ :: allSigned) =
          (u, msg) :: signedLogOf front.length allSigned by simp [signedLogOf], pmf_norm, PMF.map]
    · rw [List.getD_append_cons_of_ne front back (x.1, []) x ([], []) hidx]
      simp only [hidx, ↓reduceIte, interp_norm, signedLogOf, List.filter_cons,
        beq_false_of_ne hidx, Bool.false_eq_true, pmf_norm, PMF.map]

private theorem localCertify_planted_spec (S : IndexedSignatureScheme) (depth : ℕ → ℕ)
    {n sigCap rem : ℕ} (hcap : 2 ≤ S.capacity n)
    {front back : List (List Bool × List Bool)} {x : List Bool × List Bool}
    (leaf : List Bool) {caches : PresampledInner} {queried : List (List Bool)}
    (hinv : PresampledInnerInv (depth n) (front ++ x :: back) queried
      (rem + (depth n - 1)) caches) :
    let keys := front ++ x :: back
    let keys' := front ++ (x.1, []) :: back
    PMF.RepInv (localCertify S depth keys sigCap n leaf caches)
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
          (fun q s => ProbComp.eval (S.indexedSigningOracle n x.2 q s)))
        (certifyPlanted S depth keys' front.length sigCap n leaf
          ⟨caches.visited, caches.edges⟩)).run
        (signedLogOf front.length caches.allSigned))
      (fun ⟨c, ⟨v, e, a⟩⟩ => (⟨c, ⟨v, e⟩⟩, signedLogOf front.length a))
      (fun ⟨c, inner'⟩ => c.node.length = depth n - 1 ∧ (c.node, c.slot) ∈ inner'.visited ∧
        PresampledInnerInv (depth n) keys queried rem inner') := by
  intro keys keys'
  dsimp only [localCertify, localCertifyOf, certifyPlanted]
  rw [OracleComp.run_interpret_iterate_pmf, show rem = rem + (depth n - 1 - (depth n - 1)) by omega]
  refine PMF.RepInv.iterate (fun k (cs : LocalCertState) => cs.chain.node.length = k ∧
      (cs.chain.node, cs.chain.slot) ∈ cs.inner.visited ∧
      PresampledInnerInv (depth n) keys queried (rem + (depth n - 1 - k)) cs.inner)
    rfl ⟨rfl, hinv.root_mem, by simpa only [Nat.sub_zero] using hinv⟩
    fun k hk ⟨⟨node, idx, certs⟩, ⟨v, e, a⟩⟩ ⟨hnLen, hnode_v, hinv_k⟩ => ?_
  dsimp only at hnLen hnode_v hinv_k
  set bit := leaf.getD node.length false
  have hvp := visitNodePure_inv (P := fun p => p.length < depth n) (K := keys.length)
    (node ++ [bit]) (by simp [hnLen]; omega)
    (fun ent he => ⟨(hinv_k.visited_ok ent he).1, fun _ => (hinv_k.visited_ok ent he).2⟩)
    (fun e₁ he₁ e₂ he₂ _ heq => hinv_k.visited_unique e₁ he₁ e₂ he₂ heq)
  have hcap_k : v.length + (rem + (depth n - 1 - k)) ≤ keys.length := hinv_k.cap_ok
  set vp := visitNodePure keys.length (node ++ [bit]) v
  have hltK (ent) (he : ent ∈ vp.2) : ent.2 < keys.length :=
    (hvp.mem_or_new ent he).elim
      (fun h => lt_of_lt_of_le (hinv_k.visited_ok ent h).2 (by dsimp only; omega))
      (fun h => h ▸ lt_of_le_of_lt (Nat.min_le_left _ _) (by dsimp only; omega))
  dsimp only [localCertifyStep, localCertifyStepOf, certifyStepPlanted]
  simp only [show keys'.length = keys.length by simp [keys, keys'], interp_norm,
    run_interpret_visitNodeM, pmf_norm]
  rw [fst_getD_splice front back x vp.1]
  exact (localSignEdge_planted_spec S (sigCap := sigCap) hcap
    (fun e₁ he₁ e₂ he₂ heq => hvp.unique e₁ he₁ e₂ he₂ (hltK e₁ he₁) heq)
    (allSignedInv_mono hvp.mono (fun _ h => h) hinv_k.allSigned_ok) (Bool.toNat_le bit)
    ⟨hvp.mono _ hnode_v, Or.inl ⟨by omega, bit, vp.1, rfl, hvp.mem_new, rfl⟩⟩).map
    fun _ _ hedg => ⟨rfl, by simp [hnLen], hvp.mem_new, hvp.mono _ hinv_k.root_mem,
      by have hvpLen := hvp.length_le
         dsimp only [vp, bit] at hvpLen ⊢; omega,
      fun ent he => ⟨(hvp.slots_ok ent he).1, (hvp.slots_ok ent he).2 (hltK ent he)⟩,
      fun e₁ he₁ e₂ he₂ heq => hvp.unique e₁ he₁ e₂ he₂ (hltK e₁ he₁) heq, hedg⟩

private theorem localTreeHandler_planted_step (S : IndexedSignatureScheme) (depth : ℕ → ℕ)
    {n sigCap : ℕ} (hd : 1 ≤ depth n) (hcap : 2 ≤ S.capacity n)
    {front back : List (List Bool × List Bool)} {x : List Bool × List Bool}
    (req : Unit × List Bool) {rem : ℕ} (st : PresampledState)
    (hinv : PresampledInnerInv (depth n) (front ++ x :: back) st.log.queried
      ((rem + 1) * (depth n - 1)) st.inner) :
    PMF.RepInv (localTreeHandler S depth (front ++ x :: back) sigCap n req st)
      (((OracleComp.interpret
        (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
          (fun q s => ProbComp.eval (S.indexedSigningOracle n x.2 q s)))
        (plantedTreeHandler S depth (front ++ (x.1, []) :: back) front.length sigCap n req
          ⟨⟨st.inner.visited, st.inner.edges⟩, st.log⟩)).run
          (signedLogOf front.length st.inner.allSigned)).map
        fun ((ans, ps'), sg') => (ans, ps', sg'))
      (fun (ans, ⟨⟨v, e, a⟩, log⟩) => (ans, ⟨⟨v, e⟩, log⟩, signedLogOf front.length a))
      (fun (_, st') => PresampledInnerInv (depth n) (front ++ x :: back) st'.log.queried
        (rem * (depth n - 1)) st'.inner) := by
  obtain ⟨inner, ⟨queried, seen, bad⟩⟩ := st
  have hqInv := hinv.mono (fun _ => List.mem_cons_of_mem req.2) (by rw [Nat.succ_mul])
  have hremInv := hqInv.mono (fun _ h => h) (Nat.le_add_right _ _)
  simp only [localTreeHandler, localTreeHandlerOf, guardedTreeHandler, plantedTreeHandler]
  split_ifs with hmsg hbad <;> simp only [interp_norm, BitString.eval_sampleList, pmf_norm]
  · exact .pure rfl hremInv
  · refine (PMF.RepInv.of_eq (PMF.map_id _)).bind fun leaf _ _ => ?_
    dsimp only [id, localSignBody, localSignBodyOf]
    split_ifs <;> simp only [interp_norm, pmf_norm]
    · exact .pure rfl hremInv
    · exact (localCertify_planted_spec S depth hcap leaf hqInv).bind
        fun ⟨⟨node, idx, _⟩, _⟩ _ ⟨hn, hv, hi⟩ =>
          (localSignEdge_planted_spec S hcap hi.visited_unique hi.allSigned_ok (Bool.toNat_le _)
            ⟨hv, Or.inr ⟨by omega, List.mem_cons_self⟩⟩).map
            fun _ _ he => ⟨rfl, { hi with allSigned_ok := he }⟩
  · exact .pure rfl hremInv

/-- The index of an extracted forgery is a bit, so it lies below every capacity of at least `2`. -/
private theorem extractForgery_fst_lt (d target : ℕ) (visited : NodeSlotCache)
    (msg sig : List Bool) {cap : ℕ} (hcap : 2 ≤ cap) :
    let (u, _, _) := extractForgery d target visited msg sig
    decide (u < cap) = true := by
  unfold extractForgery
  rcases signatureDecoder.decode sig with ⟨leaf, certs, last⟩
  dsimp only
  split_ifs <;> exact decide_eq_true ((Bool.toNat_le _).trans_lt (by omega))

private theorem init_presampledInnerInv {d Q : ℕ} {keys : List (List Bool × List Bool)}
    (hd : 1 ≤ d) (hbound : 1 + Q * (d - 1) ≤ keys.length) :
    PresampledInnerInv d keys [] (Q * (d - 1)) initPresampledState.inner :=
  ⟨List.mem_singleton.mpr rfl, by simpa [initPresampledState] using hbound,
    fun e he => by
      rw [List.mem_singleton.mp he]
      exact ⟨by simp; omega, by simp [initPresampledState]⟩,
    fun e₁ he₁ e₂ he₂ _ => by rw [List.mem_singleton.mp he₁, List.mem_singleton.mp he₂],
    fun _ _ _ _ h => by cases h⟩

private theorem map_plantedWin_presampledExp (S : IndexedSignatureScheme)
    (depth slotBound sigCap : ℕ → ℕ) {n Q : ℕ} (hcap : 2 ≤ S.capacity n)
    (hd : 1 ≤ depth n) (hslot : Q * depth n ≤ slotBound n)
    (adversary : Forger)
    (hq : ∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
      (adversary n (encProd encUnary encBits (n, root.1))).IsQueryBounded Q)
    {target : ℕ} (htarget : target < dyadicSize (slotBound n)) :
    (presampledExp S depth slotBound sigCap adversary n).map (plantedWin S depth n target) =
      ProbComp.eval
        (S.indexedEufCmaGame (indexedForgerAt S depth slotBound sigCap adversary target) n) := by
  set K := dyadicSize (slotBound n) with hK_def
  simp only [presampledExp, IndexedSignatureScheme.indexedEufCmaGame, indexedForgerAt,
    plantNodeKeys, ← hK_def, Nat.min_eq_left (show target ≤ K - 1 by omega)]
  conv_lhs =>
    rw [show K = target + ((K - target - 1) + 1) by omega, ← ProbComp.eval_replicate_splice]
  simp only [ProbOracleComp.eval_run_interpret, interp_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun x hx =>
    PMF.bind_congr_on_support _ _ _ fun front hfront =>
    PMF.bind_congr_on_support _ _ _ fun back hback => ?_
  obtain ⟨rfl, hfs⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hfront
  obtain ⟨hbLen, _⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hback
  set keys := front ++ x :: back
  set keys' := front ++ (x.1, []) :: back
  set pk := encProd encUnary encBits (n, (keys.getD 0 ([], [])).1)
  have hsim := (ProbOracleComp.IsQueryBounded.run_interpret_bind_comm_of_invariant
    (localTreeHandler S depth keys (sigCap n) n)
    (fun (_ : Unit) q (st : PlantedState × List (ℕ × List Bool)) =>
      ((OracleComp.interpret (OracleComp.sumHandler (fun j => StateT.lift (ProbComp.unifOracle j))
          (fun q s => ProbComp.eval (S.indexedSigningOracle n x.2 q s)))
        (plantedTreeHandler S depth keys' front.length (sigCap n) n q st.1)).run st.2).map
        fun ((a, b), c) => (a, b, c))
    (fun _ => PMF.pure ()) (fun ⟨⟨v, e, a⟩, log⟩ => (⟨⟨v, e⟩, log⟩, signedLogOf front.length a))
    (fun rem st => PresampledInnerInv (depth n) keys st.log.queried (rem * (depth n - 1)) st.inner)
    (fun r _ h => h.mono (fun _ h => h) (Nat.mul_le_mul_right _ (Nat.le_succ r)))
    (fun _ q st hst => let hr := localTreeHandler_planted_step S depth hd hcap q st hst
      ⟨by simpa only [PMF.pure_bind, PMF.map, pmf_norm] using congrArg (PMF.map ((), ·)) hr.map_eq,
        fun _ _ hm => hr.support_inv _ hm⟩)
    (hq (keys.getD 0 ([], []))
      (by rcases front with _ | ⟨y, _⟩ <;> [exact hx; exact hfs y List.mem_cons_self]))
    (s := initPresampledState) (init_presampledInnerInv (keys := keys) (Q := Q) hd (by
      have := slot_bound_lt_dyadicSize hd hslot
      simp only [keys, List.length_append, List.length_cons, hbLen]; omega))).1
  rw [fst_getD_splice front back x 0]
  have hwin := congrArg (PMF.map fun ((msig, ps), sg) =>
    let (u, m, σ) := extractForgery (depth n) front.length ps.inner.visited msig.1 msig.2
    decide (u < S.capacity n) && !sg.contains (u, m) && S.verify x.1 u m σ)
    ((congrArg (PMF.map fun (_, a, b, c) => ((a, b), c)) hsim).trans <| by
      simp only [PMF.pure_bind, PMF.map_comp, Function.comp_def]
      exact (ProbOracleComp.run_interpret_run_interpret
        (plantedTreeHandler S depth keys' front.length (sigCap n) n)
        (fun q s => ProbComp.eval (S.indexedSigningOracle n x.2 q s))
        (adversary n pk) initPlantedState []).symm)
  simpa only [pmf_norm, PMF.map, plantedWin, keys, pk, List.getD_append_cons_length,
    extractForgery_fst_lt _ _ _ _ _ hcap, Bool.true_and] using hwin

/-! ### Equivalence between `lazyTreeGame` and `presampledExp` -/

private def usedKeysOf (nodes : NodeKeyCache) : List (List Bool × List Bool) :=
  (nodes.map Prod.snd).reverse

private def visitedOf : NodeKeyCache → NodeSlotCache
  | [] => []
  | (p, _) :: tl => (p, tl.length) :: visitedOf tl

private theorem visitedOf_length (nodes : NodeKeyCache) :
    (visitedOf nodes).length = nodes.length := by
  induction nodes with
  | nil => rfl
  | cons _ _ ih => simp [visitedOf, ih]

private theorem visitedOf_lookup (nodes : NodeKeyCache) (p : List Bool) :
    (nodes.lookup p = none → (visitedOf nodes).lookup p = none) ∧
    ∀ k, nodes.lookup p = some k →
      ∃ idx < nodes.length, (visitedOf nodes).lookup p = some idx ∧
        (usedKeysOf nodes).getD idx ([], []) = k := by
  induction nodes with
  | nil => exact ⟨fun _ => rfl, fun _ h => by cases h⟩
  | cons hd tl ih =>
    rcases hd with ⟨q, v⟩
    simp only [visitedOf, usedKeysOf, List.map_cons, List.reverse_cons, List.lookup_cons]
    cases p == q
    · exact ⟨ih.1, fun k hk =>
        let ⟨idx, hlt, hlk, hget⟩ := ih.2 k hk
        ⟨idx, Nat.lt_succ_of_lt hlt, hlk, by
          rw [List.getD_append _ _ _ _ (by simpa [usedKeysOf] using hlt)]; exact hget⟩⟩
    · exact ⟨fun h => (by cases h), fun k hk => by
        cases Option.some.inj hk
        exact ⟨tl.length, Nat.lt_succ_self _, rfl, by
          simpa only [List.length_reverse, List.length_map] using
            List.getD_append_cons_length (tl.map Prod.snd).reverse [] v ([], [])⟩⟩

private noncomputable def expandKeys (S : IndexedSignatureScheme) (n K : ℕ)
    (uk : List (List Bool × List Bool)) : PMF (List (List Bool × List Bool)) :=
  (ProbComp.eval (OracleComp.replicate (K - uk.length) (S.keyGen n))).map (uk ++ ·)

private theorem expandKeys_getD_of_lookup {S : IndexedSignatureScheme} {n K : ℕ}
    {nodes : NodeKeyCache} {p : List Bool} {k : List Bool × List Bool}
    (hlk : nodes.lookup p = some k) {keys : List (List Bool × List Bool)}
    (hkeys : keys ∈ (expandKeys S n K (usedKeysOf nodes)).support) :
    keys.getD (((visitedOf nodes).lookup p).getD 0) ([], []) = k := by
  obtain ⟨idx, hlt, hvlk, hget⟩ := (visitedOf_lookup nodes p).2 k hlk
  supp_cases hkeys [expandKeys] with ⟨_, -, rfl⟩
  rw [hvlk, Option.getD_some, List.getD_append _ _ _ _ (by simpa [usedKeysOf] using hlt), hget]

private theorem localTreeHandler_dropLog (S : IndexedSignatureScheme) (depth : ℕ → ℕ)
    (keys : List (List Bool × List Bool)) (sigCap n : ℕ) (req : Unit × List Bool)
    (st : PresampledState) :
    (localTreeHandler S depth keys sigCap n req st).map
        (fun (a, ⟨⟨v, e, _⟩, log⟩) =>
          (a, (⟨⟨v, e, ()⟩, log⟩ : TreeState (PresampledInnerOf Unit)))) =
      localTreeHandlerOf (fun _ _ => ()) S depth keys sigCap n req
        ⟨⟨st.inner.visited, st.inner.edges, ()⟩, st.log⟩ := by
  refine (guardedTreeHandler_map depth n
    (fun x : PresampledInner => (⟨x.visited, x.edges, ()⟩ : PresampledInnerOf Unit))
    (fun _ => True) req st.inner st.log.queried st.log.seenLeaves st.log.bad (fun _ => trivial)
    fun _ _ leaf _ _ => ?_).map_eq
  have hedge (p i u m e a) : PMF.RepInv (localSignEdgeOf List.cons S keys sigCap p i u m (e, a))
      (localSignEdgeOf (fun _ _ => ()) S keys sigCap p i u m (e, ()))
      (fun x => (x.1, x.2.1, ())) (fun _ => True) :=
    ⟨by simp only [localSignEdgeOf]; cases e.lookup (p, u) <;> simp [pmf_norm], fun _ _ => trivial⟩
  exact (PMF.RepInv.iterate (fun _ (_ : LocalCertState) => True) rfl trivial
    (fun _ _ ⟨⟨p, i, _⟩, ⟨_, e, a⟩⟩ _ => (hedge p i _ _ e a).map fun _ _ _ => ⟨rfl, trivial⟩) :
      PMF.RepInv (localCertify S depth keys sigCap n leaf st.inner)
        (localCertifyOf (fun _ _ => ()) S depth keys sigCap n leaf ⟨_, _, ()⟩)
        (fun ⟨c, ⟨v, e, _⟩⟩ => ⟨c, ⟨v, e, ()⟩⟩) (fun _ => True)).bind
    fun ⟨⟨p, i, _⟩, ⟨_, e, a⟩⟩ _ _ => (hedge p i _ _ e a).map fun _ _ _ => ⟨rfl, trivial⟩

private theorem lazySignEdge_expandKeys (S : IndexedSignatureScheme) {sigCap n K : ℕ}
    (hsigCap : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg → ∀ σ ∈ (ProbComp.eval (S.sign keys.2 u msg)).support, σ.length ≤ sigCap)
    {nodes : NodeKeyCache} {path msg : List Bool} {key : List Bool × List Bool}
    (hnode : nodes.lookup path = some key)
    (hk : key ∈ (ProbComp.eval (S.keyGen n)).support) {u : ℕ} (hu : u ≤ 1)
    (hmsg : TreeMsg S n msg) (msgOf : List (List Bool × List Bool) → List Bool)
    (hmsgOf : ∀ keys ∈ (expandKeys S n K (usedKeysOf nodes)).support, msgOf keys = msg)
    (edges : EdgeSigCache) :
    PMF.HiddenCoupling
      (ProbComp.eval (memoize (fun _ => S.sign key.2 u msg) (path, u) edges))
      (expandKeys S n K (usedKeysOf nodes)) (fun _ => expandKeys S n K (usedKeysOf nodes))
      (fun (σ, e') => (σ, (e', ())))
      (fun keys => localSignEdgeOf (fun _ _ => ()) S keys sigCap path
        (((visitedOf nodes).lookup path).getD 0) u (msgOf keys) (edges, ()))
      (fun _ => True) := by
  refine ⟨?_, fun _ _ => trivial⟩
  simp only [PMF.map, Function.comp_def]
  rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  simp only [memoize, localSignEdgeOf, hmsgOf keys hkeys, expandKeys_getD_of_lookup hnode hkeys]
  cases edges.lookup (path, u) with
  | some _ => simp only [pmf_norm]
  | none =>
    simp only [bind_pure_comp, pmf_norm, PMF.map]
    exact PMF.bind_congr_on_support _ _ _ fun raw hraw => by
      simp only [List.take_of_length_le (hsigCap _ hk u hu msg hmsg raw hraw)]

private theorem lazyMemoizeKey_expandKeys (S : IndexedSignatureScheme) (n K : ℕ)
    {nodes : NodeKeyCache} (hlt : nodes.length < K) (path : List Bool) :
    PMF.HiddenCoupling (ProbComp.eval (memoize (fun _ => S.keyGen n) path nodes))
      (expandKeys S n K (usedKeysOf nodes))
      (fun (_, nodes') => expandKeys S n K (usedKeysOf nodes'))
      (fun (_, nodes') => (((visitedOf nodes').lookup path).getD 0, visitedOf nodes'))
      (fun keys => PMF.pure (visitNodePure keys.length path (visitedOf nodes)))
      (fun (child, nodes') =>
        (nodes' = nodes ∧ nodes.lookup path = some child) ∨
        (nodes.lookup path = none ∧ child ∈ (ProbComp.eval (S.keyGen n)).support ∧
          nodes' = (path, child) :: nodes)) := by
  simp only [memoize, visitNodePure]
  cases hlk : nodes.lookup path with
  | some child =>
    obtain ⟨_, _, hvlk, _⟩ := (visitedOf_lookup nodes path).2 child hlk
    exact ⟨by simp only [hvlk, Option.getD_some, PMF.map, pmf_norm],
      fun _ hm => by supp_cases hm; exact Or.inl ⟨rfl, rfl⟩⟩
  | none =>
    set m := K - nodes.length - 1
    refine ⟨?_, fun _ hm => by supp_cases hm with ⟨c, hc, rfl, rfl⟩; exact Or.inr ⟨rfl, hc, rfl⟩⟩
    simp only [(visitedOf_lookup nodes path).1 hlk, visitedOf_length, bind_pure_comp, PMF.map,
      expandKeys, show (usedKeysOf nodes).length = nodes.length by simp [usedKeysOf],
      show K - nodes.length = m + 1 by omega, OracleComp.replicate_succ, pmf_norm]
    exact PMF.bind_congr_on_support _ _ _ fun child _ => by
      simp [usedKeysOf, visitedOf, show K - (nodes.length + 1) = m by omega, pmf_norm]

/-- Query-budgeted invariant for directly coupling `lazySignHandler` to `localTreeHandlerOf`. -/
private structure LazyExpandInv (S : IndexedSignatureScheme) (n K : ℕ)
    (root : List Bool × List Bool) (budget : ℕ) (nodes : NodeKeyCache) : Prop where
  root_lookup : nodes.lookup [] = some root
  root_slot : (visitedOf nodes).lookup [] = some 0
  keys_supp : ∀ e ∈ nodes, e.2 ∈ (ProbComp.eval (S.keyGen n)).support
  cap_ok : nodes.length + budget ≤ K

private theorem LazyExpandInv.step {S : IndexedSignatureScheme} {n K b₁ b₂ : ℕ}
    {root : List Bool × List Bool} {node : List Bool} {key child : List Bool × List Bool}
    {bit : Bool} {nodes nodes' : NodeKeyCache}
    (hinv : LazyExpandInv S n K root b₁ nodes) (hnode : nodes.lookup node = some key)
    (hstep : (nodes' = nodes ∧ nodes.lookup (node ++ [bit]) = some child) ∨
      (nodes.lookup (node ++ [bit]) = none ∧ child ∈ (ProbComp.eval (S.keyGen n)).support ∧
        nodes' = (node ++ [bit], child) :: nodes))
    (hb : b₂ + 1 ≤ b₁) :
    nodes'.lookup (node ++ [bit]) = some child ∧ nodes'.lookup node = some key ∧
    (visitedOf nodes').lookup node = (visitedOf nodes).lookup node ∧
    LazyExpandInv S n K root b₂ nodes' := by
  have hcap := hinv.cap_ok
  rcases hstep with ⟨rfl, hlk⟩ | ⟨_, hchild, rfl⟩
  · exact ⟨hlk, hnode, rfl, { hinv with cap_ok := by omega }⟩
  · have hneN : node ≠ node ++ [bit] := fun h => by
      have := congrArg List.length h
      simp at this
    have hne0 : [] ≠ node ++ [bit] :=
      (List.append_ne_nil_of_right_ne_nil node (List.cons_ne_nil bit [])).symm
    exact ⟨by simp, by simp [List.lookup_cons_of_ne hneN, hnode],
      by simp [visitedOf, List.lookup_cons_of_ne hneN],
      ⟨by simp [List.lookup_cons_of_ne hne0, hinv.root_lookup],
        by simp only [visitedOf, List.lookup_cons_of_ne hne0, hinv.root_slot],
        fun e he => (List.mem_cons.mp he).elim (fun h => h ▸ hchild) (hinv.keys_supp e),
        by simp only [List.length_cons]; omega⟩⟩

private theorem eval_lazyTreeGame_eq_presampled (S : IndexedSignatureScheme)
    (depth slotBound sigCap : ℕ → ℕ) {n Q : ℕ} (hdepth_pos : 1 ≤ depth n)
    (hslot : Q * depth n ≤ slotBound n)
    (hsigCap : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg → ∀ σ ∈ (ProbComp.eval (S.sign keys.2 u msg)).support, σ.length ≤ sigCap n)
    (adversary : Forger)
    (hq : ∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
      (adversary n (encProd encUnary encBits (n, root.1))).IsQueryBounded Q) :
    ProbComp.eval (lazyTreeGame S depth adversary n) =
      (presampledExp S depth slotBound sigCap adversary n).map
        (treeWinOfPresampled S depth n) := by
  set K := dyadicSize (slotBound n) with hK_def
  set d := depth n - 1
  let expand (c : LazyCaches) := expandKeys S n K (usedKeysOf c.nodes)
  let proj (c : LazyCaches) : PresampledInnerOf Unit := ⟨visitedOf c.nodes, c.edges, ()⟩
  have hrep : ProbComp.eval (OracleComp.replicate K (S.keyGen n)) =
      (ProbComp.eval (S.keyGen n)).bind fun root => expandKeys S n K [root] := by
    have hK2 := two_le_dyadicSize (slotBound n)
    conv_lhs => rw [show K = (K - 1) + 1 by omega, OracleComp.replicate_succ]
    simp only [expandKeys, List.length_singleton, List.singleton_append, pmf_norm]
  simp only [lazyTreeGame, presampledExp, ← hK_def, ProbOracleComp.eval_run_interpret,
    hrep, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun root hroot => ?_
  set pk := encProd encUnary encBits (n, root.1)
  have hwk {r ns} (h : LazyExpandInv S n K root ((r + 1) * d) ns) :
      LazyExpandInv S n K root (r * d) ns :=
    { h with cap_ok := (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ r)) _)
        h.cap_ok) }
  have hexp := (ProbOracleComp.IsQueryBounded.run_interpret_bind_comm_of_invariant
    (fun q s => ProbComp.eval (lazySignHandler S depth n root q s))
    (fun keys => localTreeHandlerOf (fun _ _ => ()) S depth keys (sigCap n) n)
    (fun st => expand st.inner) (fun st => ⟨proj st.inner, st.log⟩)
    (fun rem st => LazyExpandInv S n K root (rem * d) st.inner.nodes) (fun _ _ => hwk)
    (fun r req ⟨⟨ns, ed⟩, ⟨qu, se, bd⟩⟩ hinv =>
      let hc := (eval_lazySignHandler_eq S depth n root req ⟨⟨ns, ed⟩, ⟨qu, se, bd⟩⟩).symm ▸
        guardedTreeHandler_bind_comm depth n
          (body₂ := fun keys => localSignBodyOf (fun _ _ => ()) S depth keys (sigCap n) n)
          expand proj (fun s => LazyExpandInv S n K root (r * d) s.inner.nodes)
          req ⟨ns, ed⟩ qu se bd (fun _ => hwk hinv)
          fun hmsg _ leaf _ _ => by
            have hiter :
                PMF.HiddenCoupling (ProbComp.eval (certifyLazy S depth n root leaf ⟨ns, ed⟩))
                (expand ⟨ns, ed⟩) (fun x => expand x.caches)
                (fun ⟨⟨nd, _, cs⟩, c⟩ => ⟨⟨nd, ((visitedOf c.nodes).lookup nd).getD 0, cs⟩, proj c⟩)
                (fun keys => localCertifyOf (fun _ _ => ()) S depth keys (sigCap n) n leaf
                  (proj ⟨ns, ed⟩))
                (fun st => st.caches.nodes.lookup st.chain.node = some st.chain.keyPair ∧
                  LazyExpandInv S n K root (r * d) st.caches.nodes) := by
              dsimp only [certifyLazy, localCertifyOf, expand, proj]
              rw [ProbComp.eval_iterate, show r * d = r * d + (d - d) by omega]
              refine PMF.HiddenCoupling.iterate
                (fun m (st : LazyCertState) =>
                  st.caches.nodes.lookup st.chain.node = some st.chain.keyPair ∧
                  LazyExpandInv S n K root (r * d + (d - m)) st.caches.nodes)
                rfl (fun _ _ => by simp only [hinv.root_slot, Option.getD_some])
                ⟨hinv.root_lookup,
                  { hinv with cap_ok := by simpa [Nat.succ_mul] using hinv.cap_ok }⟩
                fun m hm ⟨⟨node, key, certs⟩, ⟨nodes_m, edges_m⟩⟩ ⟨hnode_lk, hinv_m⟩ => ?_
              dsimp only [certifyStepLazy, localCertifyStepOf] at hnode_lk hinv_m ⊢
              simp only [pmf_norm]
              set bit := leaf.getD node.length false
              have hcap_m := hinv_m.cap_ok
              refine PMF.HiddenCoupling.bind_pure
                (f₂ := fun keys (vp : ℕ × NodeSlotCache) =>
                  (localSignEdgeOf (fun _ _ => ()) S keys (sigCap n) node
                    (((visitedOf nodes_m).lookup node).getD 0) bit.toNat (keys.getD vp.1 ([], [])).1
                    (edges_m, ())).map fun x => (⟨⟨node ++ [bit], vp.1,
                      certs ++ [((keys.getD vp.1 ([], [])).1, x.1)]⟩,
                      ⟨vp.2, x.2.1, ()⟩⟩ : LocalCertStateOf Unit))
                (lazyMemoizeKey_expandKeys S n K (nodes := nodes_m) (by omega) (node ++ [bit]))
                fun ⟨child, nodes'⟩ _ hstep => ?_
              obtain ⟨hc_lk, hnode_lk', hslot_eq, hinv'⟩ :=
                hinv_m.step hnode_lk hstep (b₂ := r * d + (d - (m + 1))) (by omega)
              rw [← hslot_eq]
              exact (lazySignEdge_expandKeys S hsigCap hnode_lk'
                (hinv_m.keys_supp _ (List.mem_of_lookup_eq_some hnode_lk)) (Bool.toNat_le bit)
                (Or.inr ⟨child, hinv'.keys_supp _ (List.mem_of_lookup_eq_some hc_lk), rfl⟩)
                (fun keys =>
                  (keys.getD (((visitedOf nodes').lookup (node ++ [bit])).getD 0) ([], [])).1)
                (fun _ hk => congrArg Prod.fst (expandKeys_getD_of_lookup hc_lk hk)) edges_m).map
                fun _ _ _ => ⟨rfl, fun _ hk => by simp only [expandKeys_getD_of_lookup hc_lk hk],
                  hc_lk, hinv'⟩
            exact hiter.bind fun ⟨⟨node, key, certs⟩, ⟨ns', ed'⟩⟩ _ ⟨hnode_lk, hinv'⟩ =>
              (lazySignEdge_expandKeys S hsigCap hnode_lk
                (hinv'.keys_supp _ (List.mem_of_lookup_eq_some hnode_lk))
                (Bool.toNat_le _) (Or.inl hmsg) (fun _ => req.2) (fun _ _ => rfl) ed').map
                fun _ _ _ => ⟨rfl, fun _ _ => rfl, hinv'⟩
      ⟨hc.bind_eq, fun _ _ => hc.support_inv _⟩)
    (hq root hroot) (s := ⟨⟨[([], root)], []⟩, ⟨[], [], false⟩⟩)
    ⟨rfl, rfl, fun e he => List.mem_singleton.mp he ▸ hroot,
      by simpa using (slot_bound_lt_dyadicSize hdepth_pos hslot).le⟩).1
  let win (msig : List Bool × List Bool) (lg : TreeLog) :=
    (msig.1.length == n) && !lg.queried.contains msig.1 && verify S depth pk msig.1 msig.2
  have hmain := congrArg
    (PMF.map fun (_, msig, (st : TreeState (PresampledInnerOf Unit))) => win msig st.log) hexp
  simp only [expand, proj, pmf_norm, PMF.map, PMF.bind_const, usedKeysOf, visitedOf, List.map_cons,
    List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.length_nil] at hmain
  refine hmain.trans (PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_)
  supp_cases hkeys [expandKeys] with ⟨rest, -, rfl⟩
  simpa only [treeWinOfPresampled, win, pk, pmf_norm, PMF.map, initPresampledState,
    List.singleton_append, List.getD_cons_zero] using
    (congrArg (PMF.map fun (msig, (st : TreeState (PresampledInnerOf Unit))) => win msig st.log)
      (ProbOracleComp.run_interpret_map_state (localTreeHandler S depth (root :: rest) (sigCap n) n)
        (localTreeHandlerOf (fun _ _ => ()) S depth (root :: rest) (sigCap n) n)
        (fun ⟨⟨v, e, _⟩, lg⟩ => ⟨⟨v, e, ()⟩, lg⟩)
        (localTreeHandler_dropLog S depth (root :: rest) (sigCap n) n)
        (adversary n pk) initPresampledState)).symm

/-! ### Forgery extraction and final reduction -/

private def chainPk (pk₀ : List Bool) (certs : List (List Bool × List Bool)) (j : ℕ) :
    List Bool :=
  if j = 0 then pk₀ else (certs.getD (j - 1) ([], [])).1

private theorem foldl_verifyStep_spec (S : IndexedSignatureScheme) (acc : Bool) (pk₀ : List Bool)
    (bits : List Bool) (certs : List (List Bool × List Bool)) (hlen : bits.length = certs.length) :
    ((bits.zip certs).foldl (verifyStep S) (acc, pk₀)).2 = chainPk pk₀ certs bits.length ∧
    (((bits.zip certs).foldl (verifyStep S) (acc, pk₀)).1 = true ↔
      acc = true ∧ ∀ j < bits.length,
        S.verify (chainPk pk₀ certs j) (bits.getD j false).toNat
          (certs.getD j ([], [])).1 (certs.getD j ([], [])).2 = true) := by
  induction bits generalizing acc pk₀ certs with
  | nil => rcases certs with _ | _ <;> simp [chainPk] at hlen ⊢
  | cons b bs ih =>
    rcases certs with _ | ⟨⟨cpk, csig⟩, cs⟩
    · cases hlen
    · have hcpk (j) : chainPk pk₀ ((cpk, csig) :: cs) (j + 1) = chainPk cpk cs j := by
        cases j <;> rfl
      obtain ⟨hpk, hok⟩ := ih (acc && S.verify pk₀ b.toNat cpk csig) cpk cs (Nat.succ.inj hlen)
      simp only [List.zip_cons_cons, List.foldl_cons, verifyStep, List.length_cons, hcpk, hpk, hok,
        Bool.and_eq_true, Nat.forall_lt_succ_left, List.getD_cons_zero, List.getD_cons_succ,
        and_assoc]
      simp only [chainPk, ↓reduceIte, true_and]

private theorem win_implies_any_plantedWin (S : IndexedSignatureScheme) (depth : ℕ → ℕ)
    {n K : ℕ} (hd : 1 ≤ depth n)
    {out : PresampledOut}
    (hkeysLen : out.keys.length = K)
    (hinv : PresampledInnerInv (depth n) out.keys out.state.log.queried 0 out.state.inner)
    (hwin : treeWinOfPresampled S depth n out = true) :
    ((List.range K).any fun j => plantedWin S depth n j out) = true := by
  classical
  obtain ⟨keys, ⟨msgStar, sigStar⟩, ⟨⟨visited, edges, allSigned⟩, ⟨queried, _, _⟩⟩⟩ := out
  simp only [treeWinOfPresampled, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, List.contains_iff_mem, beq_iff_eq] at hwin
  rcases hdec : signatureDecoder.decode sigStar with ⟨leaf, certs, last⟩
  obtain ⟨⟨_, hfresh⟩, hver⟩ := hwin
  simp only [verify, keyDecoder.decode_enc, hdec, Bool.and_eq_true, beq_iff_eq] at hver
  obtain ⟨⟨⟨hleafLen, hcertsLen⟩, hchainOk⟩, hlastOk⟩ := hver
  set pk₀ := (keys.getD 0 ([], [])).1
  obtain ⟨hchainPk, hchainAll⟩ := foldl_verifyStep_spec S true pk₀ leaf.dropLast certs
    (by rw [List.length_dropLast, hleafLen]; omega)
  rw [hchainPk, List.length_dropLast, hleafLen, List.getLastD_eq_getLast?,
    List.getLast?_eq_getElem?, hleafLen, ← List.getD_eq_getElem?_getD] at hlastOk
  let P (j : ℕ) : Prop :=
    ∃ idx, (leaf.take j, idx) ∈ visited ∧ (keys.getD idx ([], [])).1 = chainPk pk₀ certs j
  set jStar := Nat.findGreatest P (depth n - 1)
  have hjLe : jStar ≤ depth n - 1 := Nat.findGreatest_le (depth n - 1)
  obtain ⟨target, hmemT, hpkT⟩ : P jStar :=
    Nat.findGreatest_spec (Nat.zero_le _) ⟨0, hinv.root_mem, rfl⟩
  have hpathLen : (leaf.take jStar).length = jStar := by rw [List.length_take, hleafLen]; omega
  have hlogMem {u₀ m₀} (hm : (u₀, m₀) ∈ signedLogOf target allSigned) :
      ((leaf.take jStar).length + 1 < depth n ∧ ∃ (b : Bool) (cIdx : ℕ), b.toNat = u₀ ∧
        (leaf.take jStar ++ [b], cIdx) ∈ visited ∧ m₀ = (keys.getD cIdx ([], [])).1) ∨
      ((leaf.take jStar).length + 1 = depth n ∧ m₀ ∈ queried) := by
    simp only [signedLogOf, List.mem_map, List.mem_filter, beq_iff_eq] at hm
    obtain ⟨⟨p, idx, u', m'⟩, ⟨hm_all, hidxEq⟩, hpe⟩ := hm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpe
    obtain ⟨hp_vis, _, hdisj⟩ := hinv.allSigned_ok p idx u' m' hm_all
    exact (Prod.mk.inj (hinv.visited_unique _ hp_vis _ hmemT (by simpa using hidxEq))).1 ▸ hdisj
  rw [List.any_eq_true]
  refine ⟨target, List.mem_range.mpr (by
    have h1 := (hinv.visited_ok _ hmemT).2
    have h2 := hinv.cap_ok
    dsimp only at h1 h2 hkeysLen; omega), ?_⟩
  simp only [plantedWin, extractForgery, hdec, Bool.and_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, ne_eq, List.contains_iff_mem,
    filter_headD_of_mem_unique visited hmemT hinv.visited_unique, hpathLen]
  split_ifs with hjLt
  · rcases hgetJ : certs.getD jStar ([], []) with ⟨cPk, cSig⟩
    refine ⟨fun hm => (hlogMem hm).elim (fun ⟨_, b, cIdx, hbu, hcVis, hcmEq⟩ => ?_)
      (fun _ => by omega), by
      rw [hpkT]
      simpa only [hgetJ, List.dropLast_eq_take, hleafLen, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (show jStar < depth n - 1 by omega)] using
        (hchainAll.mp hchainOk).2 jStar (by rw [List.length_dropLast, hleafLen]; omega)⟩
    obtain rfl : b = leaf.getD jStar false :=
      (Bool.ofNat_toNat b).symm.trans (hbu ▸ Bool.ofNat_toNat _)
    rw [List.getD_eq_getElem _ _ (by omega), ← List.take_succ_eq_append_getElem (by omega)] at hcVis
    exact Nat.findGreatest_is_greatest (lt_add_one jStar) (by omega) ⟨cIdx, hcVis, by
      simp only [chainPk, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, hgetJ] at hcmEq ⊢
      exact hcmEq.symm⟩
  · exact ⟨fun hm => (hlogMem hm).elim (fun _ => by omega) (fun ⟨_, hmq⟩ => hfresh hmq),
      by rwa [hpkT, show jStar = depth n - 1 by omega]⟩

/-- **From lazy tree signing to indexed forgery**: when `Q * depth n ≤ slotBound n` and `sigCap n`
bounds all supported edge signature lengths, the forging probability in `lazyTreeGame` is at most
`dyadicSize (slotBound n)` times `indexedForger`'s forging probability against `S`. -/
theorem succProbability_lazyTreeGame_le (S : IndexedSignatureScheme)
    (depth slotBound sigCap : ℕ → ℕ) {n Q : ℕ}
    (hcap : 2 ≤ S.capacity n) (hdepth_pos : 1 ≤ depth n)
    (hslot : Q * depth n ≤ slotBound n)
    (hsigCap : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ u ≤ 1, ∀ msg,
      TreeMsg S n msg →
      ∀ σ ∈ (ProbComp.eval (S.sign keys.2 u msg)).support, σ.length ≤ sigCap n)
    (adversary : Forger)
    (hq : ∀ root ∈ (ProbComp.eval (S.keyGen n)).support,
      (adversary n (encProd encUnary encBits (n, root.1))).IsQueryBounded Q) :
    Game.succProbability (ProbComp.eval (lazyTreeGame S depth adversary n)) ≤
      dyadicSize (slotBound n) * Game.succProbability
        (ProbComp.eval
          (S.indexedEufCmaGame (indexedForger S depth slotBound sigCap adversary) n)) := by
  set K := dyadicSize (slotBound n)
  set X := presampledExp S depth slotBound sigCap adversary n
  have hsum : ProbComp.eval (lazyTreeGame S depth adversary n) true ≤
      ((K : ℕ) : ℝ≥0∞) * ProbComp.eval
        (S.indexedEufCmaGame (indexedForger S depth slotBound sigCap adversary) n) true := by
    rw [eval_lazyTreeGame_eq_presampled S depth slotBound sigCap
        hdepth_pos hslot hsigCap adversary hq,
      show ((K : ℕ) : ℝ≥0∞) * _ = ∑ i ∈ Finset.range K, ProbComp.eval
        (S.indexedEufCmaGame (indexedForgerAt S depth slotBound sigCap adversary i) n) true by
          simp only [IndexedSignatureScheme.indexedEufCmaGame, indexedForger,
            ProbOracleComp.eval_run_interpret, interp_norm,
            ProbComp.eval_sampleDyadicIndex, pmf_norm]
          rw [PMF.bind_comm, ← Fin.sum_univ_eq_sum_range]
          simpa only [Fintype.card_fin] using
            PMF.card_mul_uniformOfFintype_bind_apply (α := Fin K) _ true]
    refine (PMF.map_true_mono X
      (F := fun out => (List.range K).any fun j => plantedWin S depth n j out)
      fun out hout hw => ?_).trans ((PMF.map_any_range_true_le_sum X K (plantedWin S depth n)).trans
      (Finset.sum_le_sum fun i hi => by
        rw [map_plantedWin_presampledExp S depth slotBound sigCap hcap hdepth_pos hslot adversary hq
          (Finset.mem_range.mp hi)]))
    supp_cases hout [X, presampledExp] with ⟨keys, hkeys, ⟨msig, st⟩, hrun, rfl⟩
    obtain ⟨hkLen, hkSupp⟩ := (ProbComp.mem_support_replicate_iff _ _ _).mp hkeys
    rcases keys with _ | ⟨k0, ks⟩
    · have := two_le_dyadicSize (slotBound n)
      simp at hkLen; omega
    · exact win_implies_any_plantedWin S depth hdepth_pos hkLen (by
        simpa only [Nat.zero_mul] using ProbOracleComp.IsQueryBounded.run_interpret_invariant
          (localTreeHandler S depth (k0 :: ks) (sigCap n) n)
          (fun rem st =>
            PresampledInnerInv (depth n) (k0 :: ks) st.log.queried (rem * (depth n - 1)) st.inner)
          (fun r _ h => h.mono (fun _ h => h) (Nat.mul_le_mul_right _ (Nat.le_succ r)))
          (fun _ req _ hs ans st' hm => (localTreeHandler_planted_step S depth hdepth_pos hcap
            (front := []) (x := k0) (back := ks) req _ hs).support_inv (ans, st') hm)
          (hq _ (hkSupp k0 List.mem_cons_self))
          (init_presampledInnerInv hdepth_pos
            (hkLen ▸ (slot_bound_lt_dyadicSize hdepth_pos hslot).le))
          msig st hrun) hw
  simpa only [ENNReal.toNNReal_mul, ENNReal.toNNReal_natCast] using
    ENNReal.toNNReal_mono (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _)) hsum

end TreeSignature

end Cslib.Crypto
