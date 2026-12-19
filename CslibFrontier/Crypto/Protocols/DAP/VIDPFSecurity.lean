/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Protocols.DAP.Games
public import CslibFrontier.Crypto.Protocols.DAP.VIDPF
public import CslibFrontier.Init
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Mastic VIDPF Tree-Consistency and Malformed-Input Robustness Reductions

Concrete and uniform strict-PPT L3 security reductions for Mastic VIDPF (`draft-mouris-cfrg-mastic`,
background context; locator not verified; tracking issue `#18410`):

1. **VIDPF Tree-Consistency from Standard CRHF (`CollisionResistant`):**
   - `vidpfProofHashCollisionRed` extracts a colliding pair of encoded per-node proof lists for
     `hProof` whenever a well-formed VIDPF submission passes `H_proof` tag equality (`tag₀ = tag₁`)
     while disagreeing on at least one per-node proof `π₀(q) ≠ π₁(q)`.
   - `vidpfNodeHashCollisionRed` scans `sub.queries` for the first query where both servers share
     equal control bits (`ctrl₀ = ctrl₁`) yet derive distinct pads (`outPad₀ ≠ outPad₁ ∨ proofPad₀ ≠
     proofPad₁`), extracting a direct collision in `hNode` via fixed-length XOR cancellation.
   - Both reductions carry direct uniform strict-PPT efficiency certificates
     (`isPPT_vidpfProofHashCollisionRed`, `isPPT_vidpfNodeHashCollisionRed`), yielding the concrete
     bound (`vidpf_treeConsistency_succProbability_le`) and the asymptotic theorem
     (`vidpf_treeConsistency_negligible_of_crhf`) assuming only standard `CollisionResistant hProof`
     and `CollisionResistant hNode`.
2. **Mastic (`VIDPF + FLP`) Malformed-Input Robustness (`mastic_robustness_le`):**
   - Composes Mastic's deterministic `H_proof` tag agreement check with `VDAF.FLP` soundness
     (`Cslib.Crypto.Protocols.VDAF.FLP.succProbability_verifyGame_le`) to prove
     `(masticVDAF ...).IsRobust (masticValidReport flp) flp.soundnessError`: honest aggregators
     disagree with probability `0`, and any submission whose reconstructed weight violates
     `flp.circuit.Valid` is accepted with probability at most `flp.soundnessError`
     (`(2 * numMul) / (|F| - numMul)`).

## Scope

This module proves the CRHF tree-consistency reduction for word-level VIDPF submissions and the
single-report non-adaptive robustness of `masticVDAF`; single-server PRG privacy for VIDPF lives in
`DAP.VIDPFPrivacy`, and end-to-end DAP confidentiality and anti-replay batch privacy live in
`DAP.Security`.

## Main definitions

* `Cslib.Crypto.Protocols.DAP.vidpfProofHashCollisionRed`,
  `Cslib.Crypto.Protocols.DAP.vidpfNodeHashCollisionRed`: explicit CRHF collision extractors.
* `Cslib.Crypto.Protocols.DAP.masticValidReport`: Mastic report validity predicate requiring the
  VIDPF-derived level-`0` weight `vidpfRootWeightShare false k₀ + vidpfRootWeightShare true k₁` to
  satisfy `flp.circuit.Valid`.

## Main results

* `Cslib.Crypto.Protocols.DAP.isPPT_vidpfProofHashCollisionRed`,
  `Cslib.Crypto.Protocols.DAP.isPPT_vidpfNodeHashCollisionRed`: uniform strict-PPT certificates
  for both CRHF reductions.
* `Cslib.Crypto.Protocols.DAP.vidpf_treeConsistency_succProbability_le`,
  `Cslib.Crypto.Protocols.DAP.vidpf_treeConsistency_negligible_of_crhf`: concrete and asymptotic
  VIDPF tree-consistency reductions from standard `CollisionResistant`.
* `Cslib.Crypto.Protocols.DAP.mastic_robustness_le`: Mastic (`VIDPF + FLP`) malformed-input
  robustness (`VDAF.IsRobust`).

## References

* D. Mouris, C. Patton, N. G. Tsoutsos, *Mastic: Private Weighted Heavy-Hitters and
  Attribute-Based Metrics* (`draft-mouris-cfrg-mastic`, background context; locator not verified).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 8.1 (collision-resistant hash families).
-/

public section

namespace Cslib.Crypto.Protocols.DAP

open Cslib Cslib.Crypto Cslib.Crypto.Protocols Cslib.Crypto.Protocols.HPKE
open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.VDAF Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### 1. Explicit CRHF Collision Reductions for VIDPF Tree Consistency -/

/-- Explicit CRHF reduction extracting a colliding pair of encoded per-node proof lists for
`hProof` from a VIDPF tree-consistency adversary `A`. -/
noncomputable def vidpfProofHashCollisionRed
    (gen : List Bool → List Bool) (hNode : List Bool → List Bool → List Bool) (κ : ℕ → ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission) : CollisionFinder :=
  fun n kProof => do
    let kNode ← BitString.sampleList n
    let sub ← A n kProof kNode
    let p₀ := encList encBits
      (vidpfWordNodeProofList gen hNode kNode (κ n) false sub.seed₀ sub.levels sub.queries)
    let p₁ := encList encBits
      (vidpfWordNodeProofList gen hNode kNode (κ n) true sub.seed₁ sub.levels sub.queries)
    pure (p₀, p₁)

/-- Predicate identifying a query where both servers share equal control bits (`ctrl₀ = ctrl₁`) yet
derive distinct `(outPad, proofPad)` values. -/
private def isNodePadDivergent (gen : List Bool → List Bool) (κ : ℕ)
    (sub : VIDPFWordSubmission) (q : VIDPFWordQuery) : Bool :=
  let st₀ := vidpfWordEvalNode gen κ false sub.seed₀ sub.levels q
  let st₁ := vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q
  st₀.ctrl == st₁.ctrl &&
    (vidpfWordOutPad gen κ st₀.seed != vidpfWordOutPad gen κ st₁.seed ||
      vidpfWordProofPad gen κ st₀.seed != vidpfWordProofPad gen κ st₁.seed)

/-- Deterministic extractor scanning `sub.queries` for the first query satisfying
`isNodePadDivergent`, returning the two framed `H_node` inputs `(in₀, in₁)`. -/
private def findNodeHashCollisionPair (gen : List Bool → List Bool) (κ : ℕ)
    (sub : VIDPFWordSubmission) : List Bool × List Bool :=
  match sub.queries.find? (isNodePadDivergent gen κ sub) with
  | none => ([], [])
  | some q =>
    let st₀ := vidpfWordEvalNode gen κ false sub.seed₀ sub.levels q
    let st₁ := vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q
    let pref := q.path.take q.depth
    (encTripleBits (pref, vidpfWordOutPad gen κ st₀.seed, vidpfWordProofPad gen κ st₀.seed),
     encTripleBits (pref, vidpfWordOutPad gen κ st₁.seed, vidpfWordProofPad gen κ st₁.seed))

/-- Explicit CRHF reduction extracting a colliding pair of framed `H_node` inputs from a VIDPF
tree-consistency adversary `A`. -/
noncomputable def vidpfNodeHashCollisionRed
    (gen : List Bool → List Bool) (κ : ℕ → ℕ)
    (A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission) : CollisionFinder :=
  fun n kNode => do
    let kProof ← BitString.sampleList n
    let sub ← A n kProof kNode
    pure (findNodeHashCollisionPair gen (κ n) sub)

/-! ### 2. Strict-PPT Efficiency Certificates for Both CRHF Reductions -/

private theorem length_vidpfWordStep_seed_le (gen : List Bool → List Bool) (κ : ℕ)
    (st : VIDPFWordNode) (cw : VIDPFWordLevelCW) (dir : Bool) :
    (vidpfWordStep gen κ st cw dir).seed.length ≤ κ := by
  dsimp only [vidpfWordStep]
  cases dir <;> cases st.ctrl <;> simp

private theorem vidpfWordStep_polyTime {gen : List Bool → List Bool}
    (hgen : ComputableInPolyTime gen encBits encBits) :
    ComputableInPolyTime
      (fun p : (ℕ × VIDPFWordNode) × (VIDPFWordLevelCW × Bool) =>
        vidpfWordStep gen p.1.1 p.1.2 p.2.1 p.2.2)
      (encProd (encProd encUnary encVIDPFWordNode) (encProd encVIDPFWordLevelCW encBool))
      encVIDPFWordNode := by
  realize_ppt [vidpfWordStep]

private theorem vidpfWordEvalNode_polyTime {gen : List Bool → List Bool}
    (hgen : ComputableInPolyTime gen encBits encBits) (b : Bool) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool × List VIDPFWordLevelCW) × VIDPFWordQuery =>
        vidpfWordEvalNode gen x.1.1 b x.1.2.1 x.1.2.2 x.2)
      (encProd (encProd encUnary (encProd encBits (encList encVIDPFWordLevelCW)))
        encVIDPFWordQuery)
      encVIDPFWordNode := by
  let encIn := encProd (encProd encUnary (encProd encBits (encList encVIDPFWordLevelCW)))
    encVIDPFWordQuery
  have hstep := vidpfWordStep_polyTime hgen
  unfold vidpfWordEvalNode
  exact ComputableInPolyTime.foldlWith_of_bounded_growth
    (encP := encUnary)
    (encL := encList (encProd encVIDPFWordLevelCW encBool))
    (encB := encVIDPFWordNode)
    (encA := encProd encVIDPFWordLevelCW encBool)
    (encIn := encIn)
    (par := fun x => x.1.1)
    (list := fun x => (x.1.2.2.take x.2.depth).zip x.2.path)
    (init := fun x => ⟨x.1.2.1, b⟩)
    (step := fun κ st p => vidpfWordStep gen κ st p.1 p.2)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) hstep
    (growth := fun x => 2 * x.1.1 + 2)
    (by
      simpa only [encUnary_apply, List.length_replicate] using
        (by realize_ppt : ComputableInPolyTime (fun x : (ℕ × List Bool × List VIDPFWordLevelCW) ×
          VIDPFWordQuery => 2 * x.1.1 + 2) encIn encUnary).polyBounded_length)
    (fun x st p _ => by
      have hlen := length_vidpfWordStep_seed_le gen x.1.1 st p.1 p.2
      simp only [encVIDPFWordNode_apply, length_encProd, encBits_apply]
      have hb1 : ∀ u : Bool, (encBool u).length = 1 := fun u => by cases u <;> rfl
      simp only [hb1]
      omega)

private theorem vidpfWordNodeProof_polyTime {gen : List Bool → List Bool}
    {hNode : List Bool → List Bool → List Bool}
    (hgen : ComputableInPolyTime gen encBits encBits)
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool => hNode p.1 p.2)
      (encProd encBits encBits) encBits) (b : Bool) :
    ComputableInPolyTime
      (fun x : ((ℕ × List Bool) × (List Bool × List VIDPFWordLevelCW)) × VIDPFWordQuery =>
        vidpfWordNodeProof gen hNode x.1.1.2 x.1.1.1 b x.1.2.1 x.1.2.2 x.2)
      (encProd (encProd (encProd encUnary encBits)
          (encProd encBits (encList encVIDPFWordLevelCW)))
        encVIDPFWordQuery)
      encBits := by
  have _ := vidpfWordEvalNode_polyTime hgen b
  realize_ppt [vidpfWordNodeProof, vidpfWordOutPad, vidpfWordProofPad, defaultVIDPFWordLevelCW,
    encTripleBits]

private theorem vidpfWordNodeProofList_polyTime {gen : List Bool → List Bool}
    {hNode : List Bool → List Bool → List Bool}
    (hgen : ComputableInPolyTime gen encBits encBits)
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool => hNode p.1 p.2)
      (encProd encBits encBits) encBits) (b : Bool) :
    ComputableInPolyTime
      (fun x : (ℕ × List Bool) × VIDPFWordSubmission =>
        vidpfWordNodeProofList gen hNode x.1.2 x.1.1 b
          (if b then x.2.seed₁ else x.2.seed₀) x.2.levels x.2.queries)
      (encProd (encProd encUnary encBits) encVIDPFWordSubmission)
      (encList encBits) := by
  have _ := vidpfWordNodeProof_polyTime hgen hHNode b
  realize_ppt [vidpfWordNodeProofList]

/-- Framed bit-string encoding of a VIDPF tree-consistency adversary's input
`(n, kProof, kNode)`. -/
abbrev encVIDPFAdvInput : (ℕ × List Bool × List Bool) ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

/-- **Strict-PPT certificate for `vidpfProofHashCollisionRed`**: whenever `gen`, `hNode`, and `κ`
are polynomial-time and `A` is uniform strict PPT, `vidpfProofHashCollisionRed` is a uniform strict
PPT `CollisionFinder`. -/
@[program_certificate]
theorem isPPT_vidpfProofHashCollisionRed
    {gen : List Bool → List Bool} {hNode : List Bool → List Bool → List Bool} {κ : ℕ → ℕ}
    {A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission}
    (hgen : ComputableInPolyTime gen encBits encBits)
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool => hNode p.1 p.2)
      (encProd encBits encBits) encBits)
    (hκ : ComputableInPolyTime κ encUnary encUnary)
    (hA : IsPPTOn encVIDPFAdvInput encVIDPFWordSubmission
      (fun p => A p.1 p.2.1 p.2.2)) :
    IsPPT (encProd encBits encBits) (vidpfProofHashCollisionRed gen hNode κ A) := by
  have h0 := vidpfWordNodeProofList_polyTime hgen hHNode false
  have h1 := vidpfWordNodeProofList_polyTime hgen hHNode true
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  unfold vidpfProofHashCollisionRed
  realize_ppt

/-- **Strict-PPT certificate for `vidpfNodeHashCollisionRed`**: whenever `gen` and `κ` are
polynomial-time and `A` is uniform strict PPT, `vidpfNodeHashCollisionRed` is a uniform strict PPT
`CollisionFinder`. -/
@[program_certificate]
theorem isPPT_vidpfNodeHashCollisionRed
    {gen : List Bool → List Bool} {κ : ℕ → ℕ}
    {A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission}
    (hgen : ComputableInPolyTime gen encBits encBits)
    (hκ : ComputableInPolyTime κ encUnary encUnary)
    (hA : IsPPTOn encVIDPFAdvInput encVIDPFWordSubmission
      (fun p => A p.1 p.2.1 p.2.2)) :
    IsPPT (encProd encBits encBits) (vidpfNodeHashCollisionRed gen κ A) := by
  have _ := vidpfWordEvalNode_polyTime hgen false
  have _ := vidpfWordEvalNode_polyTime hgen true
  have hfind : ComputableInPolyTime
      (fun x : ℕ × VIDPFWordSubmission => findNodeHashCollisionPair gen x.1 x.2)
      (encProd encUnary encVIDPFWordSubmission) (encProd encBits encBits) := by
    realize_ppt [findNodeHashCollisionPair, isNodePadDivergent, vidpfWordOutPad,
      vidpfWordProofPad, encTripleBits]
  unfold vidpfNodeHashCollisionRed
  realize_ppt

/-! ### 3. Concrete and Asymptotic CRHF Tree-Consistency Reduction Theorems -/

private theorem zipWith_xor_eq_of_eq_length {a b c : List Bool}
    (ha : a.length = c.length) (hb : b.length = c.length)
    (h : List.zipWith xor a c = List.zipWith xor b c) : a = b := by
  have h1 := congrArg (fun l => List.zipWith xor l c) h
  simpa only [BitString.zipWith_xor_self_right a c ha,
    BitString.zipWith_xor_self_right b c hb] using h1

private theorem vidpfWordTreeInconsistent_implies_collision
    (gen : List Bool → List Bool) (hNode hProof : List Bool → List Bool → List Bool)
    {κ ν n : ℕ} (kNode kProof : List Bool) (hNodeLen : ∀ m, (hNode kNode m).length = ν)
    (sub : VIDPFWordSubmission)
    (hinc : vidpfWordTreeInconsistent gen hNode hProof ν kNode kProof κ sub = true) :
    isCollision hProof (fun _ _ => true) n kProof
        (encList encBits (vidpfWordNodeProofList gen hNode kNode κ false sub.seed₀
          sub.levels sub.queries))
        (encList encBits (vidpfWordNodeProofList gen hNode kNode κ true sub.seed₁
          sub.levels sub.queries)) = true ∨
      isCollision hNode (fun _ _ => true) n kNode
        (findNodeHashCollisionPair gen κ sub).1
        (findNodeHashCollisionPair gen κ sub).2 = true := by
  simp only [vidpfWordTreeInconsistent, vidpfWordSubmissionWellFormed, Bool.and_eq_true,
    beq_iff_eq, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hinc
  obtain ⟨⟨⟨hwfCW, hwfQ⟩, htagEq⟩, q0, hq0Mem, hq0Inc⟩ := hinc
  by_cases hproofDiff :
      vidpfWordNodeProofList gen hNode kNode κ false sub.seed₀ sub.levels sub.queries ≠
        vidpfWordNodeProofList gen hNode kNode κ true sub.seed₁ sub.levels sub.queries
  · left
    rw [isCollision_eq_true_iff]
    exact ⟨rfl, rfl, fun heq => hproofDiff ((encList encBits).injective heq), htagEq⟩
  · right
    push Not at hproofDiff
    have hpiEq := List.map_eq_map_iff.mp hproofDiff
    have hdiv0 : isNodePadDivergent gen κ sub q0 = true := by
      simp only [vidpfWordQueryInconsistent, Bool.or_eq_true, bne_iff_ne] at hq0Inc
      simpa only [isNodePadDivergent, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
        bne_iff_ne] using hq0Inc.resolve_left (not_not.mpr (hpiEq q0 hq0Mem))
    obtain ⟨q, hfind⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr ⟨q0, hq0Mem, hdiv0⟩)
    have hqMem := List.mem_of_find?_eq_some hfind
    have hqDiv := List.find?_some hfind
    simp only [isNodePadDivergent, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true,
      bne_iff_ne] at hqDiv
    obtain ⟨hctrlEq, hpadDiff⟩ := hqDiv
    have hpi := hpiEq q hqMem
    simp only [vidpfWordNodeProof, hctrlEq] at hpi
    have hlt : q.depth - 1 < sub.levels.length :=
      Nat.sub_lt_left_of_lt_add (hwfQ q hqMem).1
        (Nat.add_comm sub.levels.length 1 ▸ Nat.lt_succ_of_le (hwfQ q hqMem).2)
    have hcwLen : (sub.levels.getD (q.depth - 1) defaultVIDPFWordLevelCW).proofCW.length = ν := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hwfCW _ (List.getElem_mem hlt)
    set in0 := encTripleBits (q.path.take q.depth,
      vidpfWordOutPad gen κ (vidpfWordEvalNode gen κ false sub.seed₀ sub.levels q).seed,
      vidpfWordProofPad gen κ (vidpfWordEvalNode gen κ false sub.seed₀ sub.levels q).seed)
    set in1 := encTripleBits (q.path.take q.depth,
      vidpfWordOutPad gen κ (vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q).seed,
      vidpfWordProofPad gen κ (vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q).seed)
    have hhashEq : hNode kNode in0 = hNode kNode in1 := by
      cases hct : (vidpfWordEvalNode gen κ true sub.seed₁ sub.levels q).ctrl
      · simpa only [hct, Bool.false_eq_true, ↓reduceIte] using hpi
      · simp only [hct, ↓reduceIte] at hpi
        exact zipWith_xor_eq_of_eq_length ((hNodeLen _).trans hcwLen.symm)
          ((hNodeLen _).trans hcwLen.symm) hpi
    have hinNe : in0 ≠ in1 := fun heq =>
      let hpair := encTripleBits.injective heq
      hpadDiff.elim (fun h1 => h1 (congrArg (fun x => x.2.1) hpair))
        (fun h2 => h2 (congrArg (fun x => x.2.2) hpair))
    simp only [findNodeHashCollisionPair, hfind, isCollision_eq_true_iff]
    exact ⟨trivial, trivial, hinNe, hhashEq⟩

/-- **Concrete CRHF reduction bound for VIDPF tree consistency:** for every adversary `A` and
security parameter `n`, whenever `hNode` has digest length `ν n` on `n`-bit keys, the probability
that `A` breaks VIDPF tree consistency is bounded by the sum of the collision-finding probabilities
of `vidpfProofHashCollisionRed` (against `hProof`) and `vidpfNodeHashCollisionRed` (against
`hNode`). -/
theorem vidpf_treeConsistency_succProbability_le
    (gen : List Bool → List Bool) (hNode hProof : List Bool → List Bool → List Bool)
    (κ ν : ℕ → ℕ) (A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission) (n : ℕ)
    (hNodeLen : ∀ k m, k.length = n → (hNode k m).length = ν n) :
    Game.succProbability (vidpfTreeConsistencyGame gen hNode hProof κ ν A n) ≤
      Game.succProbability (ProbComp.eval (collisionGame hProof (fun _ _ => true)
        (vidpfProofHashCollisionRed gen hNode κ A) n)) +
      Game.succProbability (ProbComp.eval (collisionGame hNode (fun _ _ => true)
        (vidpfNodeHashCollisionRed gen κ A) n)) := by
  let μ : PMF (List Bool × List Bool × VIDPFWordSubmission) :=
    ProbComp.eval do
      let kProof ← BitString.sampleList n
      let kNode ← BitString.sampleList n
      let sub ← A n kProof kNode
      pure (kProof, kNode, sub)
  let eInc (t : List Bool × List Bool × VIDPFWordSubmission) : Bool :=
    vidpfWordTreeInconsistent gen hNode hProof (ν n) t.2.1 t.1 (κ n) t.2.2
  let eProof (t : List Bool × List Bool × VIDPFWordSubmission) : Bool :=
    let f b sd := encList encBits
      (vidpfWordNodeProofList gen hNode t.2.1 (κ n) b sd t.2.2.levels t.2.2.queries)
    isCollision hProof (fun _ _ => true) n t.1 (f false t.2.2.seed₀) (f true t.2.2.seed₁)
  let eNode (t : List Bool × List Bool × VIDPFWordSubmission) : Bool :=
    let p := findNodeHashCollisionPair gen (κ n) t.2.2
    isCollision hNode (fun _ _ => true) n t.2.1 p.1 p.2
  have hG0 : vidpfTreeConsistencyGame gen hNode hProof κ ν A n =
      μ.bind (fun t => PMF.pure (eInc t)) := by
    simp only [vidpfTreeConsistencyGame, μ, eInc, pmf_norm, PMF.bind_bind, PMF.pure_bind]
  have hG1 : ProbComp.eval (collisionGame hProof (fun _ _ => true)
      (vidpfProofHashCollisionRed gen hNode κ A) n) = μ.bind (fun t => PMF.pure (eProof t)) := by
    simp only [collisionGame, vidpfProofHashCollisionRed, μ, eProof, pmf_norm, PMF.bind_bind,
      PMF.pure_bind]
  have hG2 : ProbComp.eval (collisionGame hNode (fun _ _ => true)
      (vidpfNodeHashCollisionRed gen κ A) n) = μ.bind (fun t => PMF.pure (eNode t)) := by
    simp only [collisionGame, vidpfNodeHashCollisionRed, μ, eNode, pmf_norm, PMF.bind_bind,
      PMF.pure_bind]
    rw [PMF.bind_comm]
  have henn : (μ.bind (fun t => PMF.pure (eInc t))) true ≤
      (μ.bind (fun t => PMF.pure (eProof t))) true +
      (μ.bind (fun t => PMF.pure (eNode t))) true := by
    simp only [PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun t => ?_
    by_cases hμ0 : μ t = 0
    · simp [hμ0]
    · have hkLen : t.2.1.length = n := by
        have hsupp := (PMF.mem_support_iff μ t).mpr hμ0
        supp_cases hsupp [μ] with ⟨_, _, kNode, hkNode, _, _, rfl⟩
        exact BitString.length_of_mem_support_uniformList (BitString.eval_sampleList n ▸ hkNode)
      rw [← mul_add]
      gcongr
      cases h : eInc t
      · simp
      · exact (vidpfWordTreeInconsistent_implies_collision (n := n) gen hNode hProof t.2.1 t.1
          (fun m => hNodeLen t.2.1 m hkLen) t.2.2 h).elim
          (fun hp => by simp [eProof, hp]) (fun hn => by simp [eNode, hn])
  rw [hG0, hG1, hG2, ← NNReal.coe_le_coe, NNReal.coe_add]
  simp only [Game.coe_succProbability]
  ennreal_to_real using henn

/-- **Asymptotic VIDPF Tree-Consistency Theorem (from standard `CollisionResistant`):**
if `hProof` and `hNode` are collision-resistant hash families (`CollisionResistant`), `gen`,
`hNode`, and `κ` are computable in polynomial time, and `hNode` has digest length `ν n` on `n`-bit
keys, then every uniform strict-PPT adversary `A` has negligible probability of producing a
tree-inconsistent Mastic VIDPF submission that passes `H_proof` verification. -/
theorem vidpf_treeConsistency_negligible_of_crhf
    {gen : List Bool → List Bool} {hNode hProof : List Bool → List Bool → List Bool}
    {κ ν : ℕ → ℕ} (hCRProof : CollisionResistant hProof) (hCRNode : CollisionResistant hNode)
    (hgen : ComputableInPolyTime gen encBits encBits)
    (hHNode : ComputableInPolyTime (fun p : List Bool × List Bool => hNode p.1 p.2)
      (encProd encBits encBits) encBits)
    (hκ : ComputableInPolyTime κ encUnary encUnary)
    (hNodeLen : ∀ n k m, k.length = n → (hNode k m).length = ν n)
    (A : ℕ → List Bool → List Bool → ProbComp VIDPFWordSubmission)
    (hA : IsPPTOn encVIDPFAdvInput encVIDPFWordSubmission
      (fun p => A p.1 p.2.1 p.2.2)) :
    Negligible (fun n =>
      Game.succProbability (vidpfTreeConsistencyGame gen hNode hProof κ ν A n)) := by
  have hneg1 := hCRProof.negligible (vidpfProofHashCollisionRed gen hNode κ A)
    (isPPT_vidpfProofHashCollisionRed hgen hHNode hκ hA)
  have hneg2 := hCRNode.negligible (vidpfNodeHashCollisionRed gen κ A)
    (isPPT_vidpfNodeHashCollisionRed hgen hκ hA)
  negligible using fun n =>
    vidpf_treeConsistency_succProbability_le gen hNode hProof κ ν A n (hNodeLen n)

/-! ### 4. Mastic (`VIDPF + FLP`) Single-Report Malformed-Input Robustness -/

section MasticRobustness

variable {F Tag : Type} [Field F] [Fintype F] [DecidableEq F] [DecidableEq Tag]
variable {κ n inputLen numMul ν : ℕ}

/-- Mastic report validity predicate: the level-`0` weight vector reconstructed directly from the
submitted VIDPF keys (`vidpfRootWeightShare false k₀ + vidpfRootWeightShare true k₁`, binding both
`pubShare` and both servers' `vidpfSeed`s) satisfies the FLP validity circuit. -/
@[expose] def masticValidReport (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (flp : FLP F inputLen numMul)
    (_aggParam : List (VIDPFQuery (n + 1)))
    (pubShare : MasticPublicShare F κ (n + 1) inputLen ν)
    (inShares : Fin 2 → MasticInputShare F κ numMul) : Prop :=
  let k₀ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨(inShares 0).vidpfSeed, pubShare.vidpfPub⟩
  let k₁ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨(inShares 1).vidpfSeed, pubShare.vidpfPub⟩
  flp.circuit.Valid (vidpfRootWeightShare prg convert false k₀ +
    vidpfRootWeightShare prg convert true k₁)

/-- **Mastic (`VIDPF + FLP`) Malformed-Input Robustness (`VDAF.IsRobust`):**
against any malicious client submitting arbitrary malformed `(pubShare, inShares)`:
1. Honest aggregators never disagree (`disagreementGame` has success probability `0`).
2. Whenever the VIDPF-derived level-`0` weight vector `vidpfRootWeightShare false k₀ +
   vidpfRootWeightShare true k₁` violates `flp.circuit.Valid`, the probability over uniform
   `r ←$ flp.Challenge` that either honest aggregator accepts is at most `flp.soundnessError`
   (`(2 * numMul) / (|F| - numMul)`). -/
theorem mastic_robustness_le
    (prg : VIDPFPRG κ) (convert : BitString κ → (Fin inputLen → F))
    (nodeHash : VIDPFNodeHash κ ν) (proofHash : List (BitString ν) → Tag)
    (flp : FLP F inputLen numMul) :
    (masticVDAF (n := n) prg convert nodeHash proofHash flp).IsRobust
      (masticValidReport prg convert flp) flp.soundnessError where
  disagreement_le := by
    intro queries _ pub inShares
    have hconst : ∀ r : flp.Challenge,
        (!((masticVDAF prg convert nodeHash proofHash flp).runPrep r queries () pub
          inShares).consistent) = false := by
      intro r
      have hrun := mastic_runPrep_eq prg convert nodeHash proofHash flp r queries pub inShares
      simp only [VDAF.PrepTranscript.consistent, VDAF.PrepTranscript.allAccepted,
        VDAF.PrepTranscript.anyAccepted, hrun]
      split_ifs <;> simp
    have hgame : (masticVDAF prg convert nodeHash proofHash flp).disagreementGame queries () pub
        inShares = PMF.pure false := by
      simp only [VDAF.disagreementGame, pmf_norm, hconst, PMF.bind_const]
    simp only [hgame, Game.succProbability_pure_false, zero_le]
  invalidAccept_le := by
    intro queries _ pub inShares hinvalid
    let k₀ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨(inShares 0).vidpfSeed, pub.vidpfPub⟩
    let k₁ : VIDPFKey κ (n + 1) (Fin inputLen → F) ν := ⟨(inShares 1).vidpfSeed, pub.vidpfPub⟩
    let w := vidpfRootWeightShare prg convert false k₀ + vidpfRootWeightShare prg convert true k₁
    let π := (inShares 0).flpProofShare + (inShares 1).flpProofShare
    have hpoint : ∀ r : flp.Challenge,
        ((masticVDAF prg convert nodeHash proofHash flp).runPrep r queries () pub
          inShares).anyAccepted =
          (vidpfVerify prg nodeHash proofHash k₀ k₁ queries &&
            flp.decide r.val (flp.query r.val w π)) := by
      intro r
      have hrun := mastic_runPrep_eq prg convert nodeHash proofHash flp r queries pub inShares
      simp only [VDAF.PrepTranscript.anyAccepted, hrun]
      dsimp only [k₀, k₁, w, π]
      split_ifs with h
      · simp [h]
      · simp [Bool.eq_false_iff.mpr h]
    cases htag : vidpfVerify prg nodeHash proofHash k₀ k₁ queries
    · have hgame : (masticVDAF prg convert nodeHash proofHash flp).invalidAcceptGame queries () pub
          inShares = PMF.pure false := by
        simp only [VDAF.invalidAcceptGame, pmf_norm, hpoint, htag, Bool.false_and, PMF.bind_const]
      simp only [hgame, Game.succProbability_pure_false, zero_le]
    · have hgame : (masticVDAF prg convert nodeHash proofHash flp).invalidAcceptGame queries () pub
          inShares = flp.verifyGame w π := by
        simp only [VDAF.invalidAcceptGame, FLP.verifyGame, pmf_norm, hpoint, htag, Bool.true_and]
        rfl
      rw [hgame]
      exact flp.succProbability_verifyGame_le hinvalid π

end MasticRobustness

/-! ### 5. Inline Non-Vacuity Witnesses -/

/-- Non-vacuity witness for `vidpf_treeConsistency_negligible_of_crhf`: a polynomial-time hash
family whose digest length `ν n = n` genuinely grows with key length `k.length = n` satisfies
`hHNode` and `hNodeLen` simultaneously. -/
private example {hProof : List Bool → List Bool → List Bool}
    (hCRProof : CollisionResistant hProof)
    (hCRNode : CollisionResistant fun k m =>
      List.zipWith xor k (m.take k.length ++ List.replicate (k.length - m.length) false)) :
    Negligible (fun n => Game.succProbability
      (vidpfTreeConsistencyGame (fun w => w ++ w ++ w ++ w ++ [false, false])
        (fun k m =>
          List.zipWith xor k (m.take k.length ++ List.replicate (k.length - m.length) false))
        hProof (fun n => n) (fun n => n)
        (fun _ _ _ => pure ⟨[], [], [], []⟩) n)) :=
  vidpf_treeConsistency_negligible_of_crhf hCRProof hCRNode
    (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (fun n k m hk => by simp [hk]; omega)
    (fun _ _ _ => pure ⟨[], [], [], []⟩) (by realize_ppt)

/-- Non-vacuity witness for bound `masticVDAF`, `mastic_correct`, and `mastic_robustness_le` on
a prime field `ZMod 17` (`numMul = 1`, soundness error `2 / 16 = 1 / 8 < 1`). -/
private example [Fact (Nat.Prime 17)] (prg : VIDPFPRG 2) (convert : BitString 2 → (Fin 1 → ZMod 17))
    (nodeHash : VIDPFNodeHash 2 2) (proofHash : List (BitString 2) → BitString 2)
    (flp : FLP (ZMod 17) 1 1) :
    (masticVDAF (n := 1) prg convert nodeHash proofHash flp).IsCorrect
      (fun _ m => flp.circuit.Valid m.weight) masticAggFn ∧
    (masticVDAF (n := 1) prg convert nodeHash proofHash flp).IsRobust
      (masticValidReport prg convert flp) flp.soundnessError :=
  ⟨mastic_correct prg convert nodeHash proofHash flp,
   mastic_robustness_le prg convert nodeHash proofHash flp⟩

end Cslib.Crypto.Protocols.DAP
