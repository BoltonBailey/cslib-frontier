/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.Plookup.FiatShamir.BadCache
import CslibFrontier.Foundations.Data.List.SortedAssoc

/-!
# Non-Interactive Plookup over KZG: Good-Cache Extractor Soundness

Original formalization proving that every random-oracle cache avoiding `BadCache` and yielding a
verifying cheating Fiat–Shamir proof either contains two disagreeing polynomial representations for
the same commitment word (producing a KZG transcript break via `conflictBreak_sound`) or contradicts
`GoodCacheState` preservation across the cache history (`not_badCache_contradiction`).

## Scope

* Connects the word-level algebraic cache (`FSCacheWord`, `CacheRepsValid`, `BadCache`, `repCache`
  from `Plookup.FiatShamir.BadCache`) and the transcript-binding break builders
  (`findDisagreeingRep`, `buildConflictBreak`, `buildHonestBreak` from
  `Plookup.FiatShamir.Reduction`) to `IsEncodedPlookupKZGTranscriptBreak` and
  `plookupAggPoly_eval_eq_of_not_break` (`Plookup.AGM`).
* `not_badCache_contradiction` requires only the minimal field-size guard `2 * spec.d n + 2 < q`
  (matching `aggModTensor_slice_ne_zero` in `Plookup.FiatShamir.PolyBounds`) and
  `spec.tSrs n + 1 ≤ q` (matching `eq_of_pairConflictPoint_none` in `Plookup.FiatShamir.BadCache`).
* No primary-source section/page locators or `register_result` entry are claimed; background
  references motivate an original formalization.

## Main results

* `Cslib.Crypto.Protocols.Plookup.conflictBreak_sound`: disagreeing algebraic representations for
  the same commitment word yield a valid `IsEncodedPlookupKZGTranscriptBreak`.
* `Cslib.Crypto.Protocols.Plookup.not_badCache_contradiction`: a good consistent cache with no
  representation disagreement cannot admit a verifying cheating proof without a transcript break.

## References

Background references motivating Fiat–Shamir KZG-Plookup (primary-source text was not inspected for
theorem or section locators; this formalization is original):

* [A. Gabizon and Z. J. Williamson, *plookup: A simplified polynomial protocol for lookup
  tables*][GabizonWilliamson2020], IACR ePrint 2020/315.
* [A. Fiat and A. Shamir, *How to Prove Yourself: Practical Solutions to Identification and
  Signature Problems*][FiatShamir1986], CRYPTO 1986.
-/

namespace Cslib.Crypto.Protocols.Plookup

open Polynomial Probability RandomOracle Turing.MultiTapeTM Cslib.Crypto Protocols.KZG
open scoped BigOperators

section SoundnessInROM

private theorem validRep_of_mem_allFSCommitPairs (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (powers : List (List Bool)) {algPrf : PlookupFSAlgProof} {c : FSCacheWord}
    (hrep : IsValidPlookupAlgCommits P desc tSrs powers
      algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃)
    (hc : CacheRepsValid P desc tSrs powers c) {p : List Bool × List ℕ}
    (hp : p ∈ allFSCommitPairs algPrf c) :
    IsValidKZGAlgebraicRep P desc tSrs powers p.1 p.2 := by
  rcases List.mem_append.mp hp with hp1 | hp2
  · exact (isValidPlookupAlgCommits_spec P desc tSrs powers [] algPrf hrep).1 p hp1
  · obtain ⟨⟨k, aq, r⟩, hmem, hpair⟩ := List.mem_flatMap.mp hp2
    exact (isValidAlgQueryWord_spec P desc tSrs powers (hc.2 k aq r hmem).2.1).1 p hpair

/-- Two valid degree-`≤ tSrs` representations of the same commitment word that disagree on an
evaluation point in `[0, tSrs + 1)` produce a valid `IsEncodedPlookupKZGTranscriptBreak`. -/
public theorem conflictBreak_sound (P : PairingGroupFamily) (desc : P.G₀.Desc)
    (tSrs : ℕ) (τ : ZMod (P.G₀.order desc)) (algPrf : PlookupFSAlgProof) (c₄ : FSCacheWord)
    (hrep : IsValidPlookupAlgCommits P desc tSrs (P.G₀.powerTable desc tSrs τ)
      algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃)
    (hc : CacheRepsValid P desc tSrs (P.G₀.powerTable desc tSrs τ) c₄)
    {p₁ p₂ : List Bool × List ℕ}
    (hfind : findDisagreeingRep (P.G₀.order desc) (P.G₀.powerTable desc tSrs τ).length algPrf c₄ =
      some (p₁, p₂)) :
    let x := (pairConflictPoint (P.G₀.order desc) (P.G₀.powerTable desc tSrs τ).length p₁ p₂).getD 0
    IsEncodedPlookupKZGTranscriptBreak P desc tSrs τ
      (buildConflictBreak P desc (P.G₀.powerTable desc tSrs τ) p₁.1 p₁.2 p₂.2 x) := by
  intro x
  let q := P.G₀.order desc
  let powers := P.G₀.powerTable desc tSrs τ
  have hqPrime : Fact q.Prime := ⟨P.G₀.prime_order desc⟩
  have his := List.find?_some hfind
  dsimp only at his
  obtain ⟨a, ha1, ha2⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some hfind)
  obtain ⟨b, hb1, hb2⟩ := List.mem_map.mp ha2
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb2
  have hvalid1 := validRep_of_mem_allFSCommitPairs P desc tSrs powers hrep hc ha1
  have hvalid2 := validRep_of_mem_allFSCommitPairs P desc tSrs powers hrep hc hb1
  cases hpc : pairConflictPoint (P.G₀.order desc) (tSrs + 1) a b with
  | none => simp [hpc] at his
  | some k =>
      have hk : x = k := by simp [x, P.G₀.length_powerTable, hpc]
      have hcommEq : a.1 = b.1 := by
        by_contra hne
        simp [pairConflictPoint, hne] at hpc
      have hneq : evalModWord q a.2 k ≠ evalModWord q b.2 k := by
        simp only [pairConflictPoint, hcommEq, beq_self_eq_true, ↓reduceIte] at hpc
        exact decide_eq_true_eq.mp (List.find?_some
          (p := fun x => decide (evalModWord q a.2 x ≠ evalModWord q b.2 x)) hpc)
      obtain ⟨s1k1, s1k2, _⟩ := boundedKZGOpenSlot_valid P desc tSrs τ a.1 hvalid1 k
      obtain ⟨s101, _, _⟩ := boundedKZGOpenSlot_valid P desc tSrs τ a.1 hvalid1 0
      obtain ⟨s2k1, s2k2, _⟩ :=
        boundedKZGOpenSlot_valid P desc tSrs τ a.1 (hcommEq ▸ hvalid2) k
      obtain ⟨s201, _, _⟩ :=
        boundedKZGOpenSlot_valid P desc tSrs τ a.1 (hcommEq ▸ hvalid2) 0
      have hzs : ((0 * k : ℕ) : ZMod q) = (0 : ℕ) := by simp
      refine ⟨?_, ?_, Or.inl fun heq => hneq ?_⟩
      · simp only [IsValidEncodedPlookupOpenings, buildConflictBreak, hk, hzs]
        exact ⟨s1k1, s1k1, s101, s1k1, s101, s1k1, s101, s1k1, s101, s1k1⟩
      · simp only [IsValidEncodedPlookupOpenings, buildConflictBreak, hk, hzs]
        exact ⟨s2k1, s2k1, s201, s2k1, s201, s2k1, s201, s2k1, s201, s2k1⟩
      · have hz : ((evalModWord q a.2 k : ℕ) : ZMod q) = ((evalModWord q b.2 k : ℕ) : ZMod q) := by
          rw [evalModWord, evalModWord,
            (PairingGroupFamily.polyDivLinear_negModNat_spec (q := q) k a.2).2,
            (PairingGroupFamily.polyDivLinear_negModNat_spec (q := q) k b.2).2, ← s1k2, ← s2k2]
          simpa [buildConflictBreak, hk] using heq
        have hlt : ∀ cs, evalModWord q cs k < q := fun cs =>
          BonehBoyenSig.polyDivLinear_rem_lt (m := PrimeOrderGroupFamily.negModNat q k)
            hqPrime.out.pos cs
        simpa only [ZMod.val_natCast_of_lt (hlt a.2), ZMod.val_natCast_of_lt (hlt b.2)] using
          congrArg ZMod.val hz

private theorem sameFH1H2_trans_symm {q : ℕ} {a b c : PlookupFSAlgQuery}
    (h1 : sameFH1H2 q a c) (h2 : sameFH1H2 q b c) : sameFH1H2 q a b :=
  ⟨h1.1.trans h2.1.symm, h1.2.1.trans h2.2.1.symm, h1.2.2.trans h2.2.2.symm⟩

private theorem fsAggModOf_eq {q d : ℕ} [Fact (Nat.Prime q)] {ω : ZMod q} {tP : (ZMod q)[X]}
    {a b : PlookupFSAlgQuery} (h : sameFH1H2Z q a b) :
    fsAggModOf d ω tP a = fsAggModOf d ω tP b := by
  simp only [fsAggModOf, h.1.1, h.1.2.1, h.1.2.2, h.2]

private theorem fsAggSubOf_eq {q d : ℕ} [Fact (Nat.Prime q)] {ω : ZMod q} {tP : (ZMod q)[X]}
    {a b : PlookupFSAlgQuery} (h : sameFH1H2Z q a b) (hq : algPolyQ (q := q) a = algPolyQ b) :
    fsAggSubOf d ω tP a = fsAggSubOf d ω tP b := by
  simp only [fsAggSubOf, h.1.1, h.1.2.1, h.1.2.2, h.2, hq]

private theorem sliceVBGPoly_cons_of_ne {q : ℕ} {k : PlookupFSQuery}
    {v : PlookupFSAlgQuery × ℕ} {tl : FSCacheWord} {p f h1 h2 z : List Bool}
    (hB : .beta p f h1 h2 ≠ k) (hG : .gamma p f h1 h2 ≠ k) (hV : .v p f h1 h2 z ≠ k)
    (T : Tensor4 (ZMod q)[X]) :
    sliceVBGPoly ((k, v) :: tl) p f h1 h2 z T = sliceVBGPoly tl p f h1 h2 z T := by
  simp only [sliceVBGPoly, sliceBGPoly, lookup_repCache,
    List.lookup_cons_of_ne hB, List.lookup_cons_of_ne hG, List.lookup_cons_of_ne hV]

private theorem modTensor_sliceVBGPoly {q : ℕ} [Fact (Nat.Prime q)] {V : (ZMod q)[X]}
    (hV : V.Monic) (c : FSCacheWord) (p f h1 h2 z : List Bool) (T : Tensor4 (ZMod q)[X]) :
    modTensor V (sliceVBGPoly c p f h1 h2 z T) =
      sliceVBGPoly c p f h1 h2 z (modTensor V T) := by
  dsimp only [sliceVBGPoly, sliceBGPoly]
  cases (repCache q c).lookup (.v p f h1 h2 z) <;>
    cases (repCache q c).lookup (.beta p f h1 h2) <;>
    cases (repCache q c).lookup (.gamma p f h1 h2) <;>
    simp [modTensor_sliceV hV, modTensor_sliceB hV, modTensor_sliceG hV]

private theorem evalTensor_sliceVBGPoly {q : ℕ} (c : FSCacheWord) (p f h1 h2 z : List Bool)
    (ζ : ZMod q) (T : Tensor4 (ZMod q)[X]) :
    evalTensor ζ (sliceVBGPoly c p f h1 h2 z T) =
      match (repCache q c).lookup (.v p f h1 h2 z) with
      | some v => sliceV v (sliceBGScalar c p f h1 h2 (evalTensor ζ T))
      | none => sliceBGScalar c p f h1 h2 (evalTensor ζ T) := by
  dsimp only [sliceVBGPoly, sliceBGPoly, sliceBGScalar]
  cases (repCache q c).lookup (.v p f h1 h2 z) <;>
    cases (repCache q c).lookup (.beta p f h1 h2) <;>
    cases (repCache q c).lookup (.gamma p f h1 h2) <;>
    simp [evalTensor_sliceV, evalTensor_sliceB, evalTensor_sliceG]

private theorem sliceVBGPoly_of_v_some {q : ℕ} {tl : FSCacheWord} {p f h1 h2 z : List Bool}
    {aqV : PlookupFSAlgQuery} {rV : ℕ} (hV : tl.lookup (.v p f h1 h2 z) = some (aqV, rV))
    (T : Tensor4 (ZMod q)[X]) :
    sliceVBGPoly tl p f h1 h2 z T =
      sliceBGPoly tl p f h1 h2 (sliceV (C (rV : ZMod q)) T) := by
  simp only [sliceVBGPoly, sliceBGPoly, lookup_repCache, hV, Option.map_some]
  cases tl.lookup (.beta p f h1 h2) <;> cases tl.lookup (.gamma p f h1 h2) <;>
    simp [sliceV_sliceB_comm, sliceV_sliceG_comm]

private theorem sliceVBGPoly_cons_beta {q : ℕ} {tl : FSCacheWord} {p f h1 h2 z : List Bool}
    {aq : PlookupFSAlgQuery} {r : ℕ} (hnone : tl.lookup (.beta p f h1 h2) = none)
    (T : Tensor4 (ZMod q)[X]) :
    sliceVBGPoly ((.beta p f h1 h2, (aq, r)) :: tl) p f h1 h2 z T =
      sliceB (C (r : ZMod q)) (sliceVBGPoly tl p f h1 h2 z T) := by
  simp only [sliceVBGPoly, sliceBGPoly, lookup_repCache, List.lookup_cons_self,
    List.lookup_cons_of_ne (by simp : PlookupFSQuery.gamma p f h1 h2 ≠ .beta p f h1 h2),
    List.lookup_cons_of_ne (by simp : PlookupFSQuery.v p f h1 h2 z ≠ .beta p f h1 h2),
    hnone, Option.map_none, Option.map_some]
  cases tl.lookup (.v p f h1 h2 z) <;> simp [sliceV_sliceB_comm]

private theorem sliceVBGPoly_cons_gamma {q : ℕ} {tl : FSCacheWord} {p f h1 h2 z : List Bool}
    {aq : PlookupFSAlgQuery} {r : ℕ} (hnone : tl.lookup (.gamma p f h1 h2) = none)
    (T : Tensor4 (ZMod q)[X]) :
    sliceVBGPoly ((.gamma p f h1 h2, (aq, r)) :: tl) p f h1 h2 z T =
      sliceG (C (r : ZMod q)) (sliceVBGPoly tl p f h1 h2 z T) := by
  simp only [sliceVBGPoly, sliceBGPoly, lookup_repCache, List.lookup_cons_self,
    List.lookup_cons_of_ne (by simp : PlookupFSQuery.beta p f h1 h2 ≠ .gamma p f h1 h2),
    List.lookup_cons_of_ne (by simp : PlookupFSQuery.v p f h1 h2 z ≠ .gamma p f h1 h2),
    hnone, Option.map_none, Option.map_some]
  cases tl.lookup (.v p f h1 h2 z) <;> cases tl.lookup (.beta p f h1 h2) <;>
    simp [sliceB_sliceG_comm, sliceV_sliceG_comm]

private theorem sliceVBGPoly_cons_v {q : ℕ} {tl : FSCacheWord} {p f h1 h2 z : List Bool}
    {aq : PlookupFSAlgQuery} {r : ℕ} (hnone : tl.lookup (.v p f h1 h2 z) = none)
    (T : Tensor4 (ZMod q)[X]) :
    sliceVBGPoly ((.v p f h1 h2 z, (aq, r)) :: tl) p f h1 h2 z T =
      sliceV (C (r : ZMod q)) (sliceVBGPoly tl p f h1 h2 z T) := by
  simp only [sliceVBGPoly, sliceBGPoly, lookup_repCache, List.lookup_cons_self,
    List.lookup_cons_of_ne (by simp : PlookupFSQuery.beta p f h1 h2 ≠ .v p f h1 h2 z),
    List.lookup_cons_of_ne (by simp : PlookupFSQuery.gamma p f h1 h2 ≠ .v p f h1 h2 z),
    hnone, Option.map_none, Option.map_some]

private def plookupEvalEq {q d : ℕ} (ω : ZMod q) (t : Fin (d + 2) → ZMod q)
    (aq : PlookupFSAlgQuery) (β γ : ZMod q) : Prop :=
  plookupEvalLHS (fun i : Fin (d + 1) => (algPolyF aq).eval (ω ^ i.val)) t β γ =
    plookupEvalRHS (plookupGlueS (fun k : Fin (d + 2) => (algPolyH1 aq).eval (ω ^ k.val))
      (fun k : Fin (d + 2) => (algPolyH2 aq).eval (ω ^ k.val))) β γ

private theorem plookupEvalEq_congr {q d : ℕ} {ω : ZMod q} {t : Fin (d + 2) → ZMod q}
    {a b : PlookupFSAlgQuery} {β γ : ZMod q} (h : sameFH1H2 q a b) :
    plookupEvalEq ω t a β γ ↔ plookupEvalEq ω t b β γ := by
  simp only [plookupEvalEq, h.1, h.2.1, h.2.2]

private def CacheAgrees (q : ℕ) (p f h1 h2 z qc : List Bool) (aq₀ : PlookupFSAlgQuery)
    (c : FSCacheWord) : Prop :=
  ∀ k aq r, (k, (aq, r)) ∈ c →
    (k = .beta p f h1 h2 ∨ k = .gamma p f h1 h2 → sameFH1H2 q aq aq₀) ∧
    (k = .v p f h1 h2 z → sameFH1H2Z q aq aq₀) ∧
    (k = .zeta p f h1 h2 z qc → sameFH1H2Z q aq aq₀ ∧ algPolyQ (q := q) aq = algPolyQ aq₀)

private structure GoodCacheState {q : ℕ} [Fact (Nat.Prime q)] (d : ℕ) (ω : ZMod q)
    (t : Fin (d + 2) → ZMod q) (tP : (ZMod q)[X]) (p f h1 h2 z qc : List Bool)
    (aq₀ : PlookupFSAlgQuery) (c : FSCacheWord) : Prop where
  diffB : ∀ aq r, c.lookup (.beta p f h1 h2) = some (aq, r) →
    (badDiffBG ω t aq₀).map (evalRingHom (r : ZMod q)) ≠ 0
  diffG : ∀ aq r, c.lookup (.gamma p f h1 h2) = some (aq, r) →
    (badDiffBG ω t aq₀).eval₂ (RingHom.id _) (C (r : ZMod q)) ≠ 0
  diffBG_eval : ∀ aqB rB aqG rG, c.lookup (.beta p f h1 h2) = some (aqB, rB) →
    c.lookup (.gamma p f h1 h2) = some (aqG, rG) →
    ¬ plookupEvalEq ω t aq₀ (rB : ZMod q) (rG : ZMod q)
  nonzeroV : ∀ aqV rV, c.lookup (.v p f h1 h2 z) = some (aqV, rV) →
    sliceVBGPoly c p f h1 h2 z (fsAggModOf d ω tP aq₀) ≠ 0
  nonzeroS : ∀ aqZ rZ, c.lookup (.zeta p f h1 h2 z qc) = some (aqZ, rZ) →
    evalTensor (rZ : ZMod q) (sliceVBGPoly c p f h1 h2 z (fsAggSubOf d ω tP aq₀)) ≠ 0

section GoodCacheInduction

variable {q tSrs d : ℕ} [Fact (Nat.Prime q)] {ω : ZMod q} {t : Fin (d + 2) → ZMod q}
  {tP : (ZMod q)[X]} {p f h1 h2 z qc : List Bool} {aq₀ : PlookupFSAlgQuery} {tl : FSCacheWord}

private theorem GoodCacheState.cons_of_ne_bg
    (hih : GoodCacheState d ω t tP p f h1 h2 z qc aq₀ tl)
    {k : PlookupFSQuery} {val : PlookupFSAlgQuery × ℕ}
    (hB : .beta p f h1 h2 ≠ k) (hG : .gamma p f h1 h2 ≠ k)
    (hV : ∀ aqV rV, ((k, val) :: tl).lookup (.v p f h1 h2 z) = some (aqV, rV) →
      sliceVBGPoly ((k, val) :: tl) p f h1 h2 z (fsAggModOf d ω tP aq₀) ≠ 0)
    (hS : ∀ aqZ (rZ : ℕ), ((k, val) :: tl).lookup (.zeta p f h1 h2 z qc) = some (aqZ, rZ) →
      evalTensor (rZ : ZMod q)
        (sliceVBGPoly ((k, val) :: tl) p f h1 h2 z (fsAggSubOf d ω tP aq₀)) ≠ 0) :
    GoodCacheState d ω t tP p f h1 h2 z qc aq₀ ((k, val) :: tl) where
  diffB _ _ h := hih.diffB _ _ (List.lookup_cons_of_ne hB ▸ h)
  diffG _ _ h := hih.diffG _ _ (List.lookup_cons_of_ne hG ▸ h)
  diffBG_eval _ _ _ _ h1' h2' :=
    hih.diffBG_eval _ _ _ _ (List.lookup_cons_of_ne hB ▸ h1') (List.lookup_cons_of_ne hG ▸ h2')
  nonzeroV := hV
  nonzeroS := hS

private theorem GoodCacheState.cons_of_ne
    (hih : GoodCacheState d ω t tP p f h1 h2 z qc aq₀ tl)
    {k : PlookupFSQuery} {val : PlookupFSAlgQuery × ℕ}
    (hB : .beta p f h1 h2 ≠ k) (hG : .gamma p f h1 h2 ≠ k)
    (hV : .v p f h1 h2 z ≠ k) (hZ : .zeta p f h1 h2 z qc ≠ k) :
    GoodCacheState d ω t tP p f h1 h2 z qc aq₀ ((k, val) :: tl) := by
  refine hih.cons_of_ne_bg hB hG (fun _ _ h => ?_) (fun _ _ h => ?_) <;>
    rw [sliceVBGPoly_cons_of_ne hB hG hV]
  · exact hih.nonzeroV _ _ (List.lookup_cons_of_ne hV ▸ h)
  · exact hih.nonzeroS _ _ (List.lookup_cons_of_ne hZ ▸ h)

private theorem GoodCacheState.sliceBG_ne_zero
    (hih : GoodCacheState d ω t tP p f h1 h2 z qc aq₀ tl)
    (hqt : 2 * d + 2 < q) (hω : IsPrimitiveRoot ω (d + 2))
    (htP : (fun k : Fin (d + 2) => tP.eval (ω ^ k.val)) = t)
    (hviol : hasBadF d ω t aq₀) :
    sliceBGPoly tl p f h1 h2 (fsAggModOf d ω tP aq₀) ≠ 0 := by
  have hagg := aggModTensor_slice_ne_zero (fP := algPolyF aq₀) (tP := tP)
    (h₁P := algPolyH1 aq₀) (h₂P := algPolyH2 aq₀) (zP := algPolyZ aq₀)
    (by simpa [ZMod.card] using hqt) hω (by simpa only [hasBadF, htP] using hviol)
  rw [htP] at hagg
  simp only [sliceBGPoly, fsAggModOf, lookup_repCache]
  cases hB : tl.lookup (.beta p f h1 h2) with
  | none =>
      cases hG : tl.lookup (.gamma p f h1 h2) with
      | none => exact hagg.1
      | some pG => exact hagg.2.2.1 _ (hih.diffG pG.1 pG.2 hG)
  | some pB =>
      cases hG : tl.lookup (.gamma p f h1 h2) with
      | none => exact hagg.2.1 _ (hih.diffB pB.1 pB.2 hB)
      | some pG => exact hagg.2.2.2 _ _ (hih.diffBG_eval pB.1 pB.2 pG.1 pG.2 hB hG)

private theorem GoodCacheState.round1_step
    (hih : GoodCacheState d ω t tP p f h1 h2 z qc aq₀ tl)
    (hagree : CacheAgrees q p f h1 h2 z qc aq₀ tl) (hviol : hasBadF d ω t aq₀)
    {kSelf kOther : PlookupFSQuery} {aq : PlookupFSAlgQuery} {r : ℕ}
    (hsame : sameFH1H2 q aq aq₀)
    (hVne : .v p f h1 h2 z ≠ kSelf) (hZne : .zeta p f h1 h2 z qc ≠ kSelf)
    {evalSelf evalOther : (ZMod q)[X][X] → ZMod q → (ZMod q)[X]}
    {pairEq : PlookupFSAlgQuery → ZMod q → Prop}
    {slP : Tensor4 (ZMod q)[X] → Tensor4 (ZMod q)[X]}
    {slS : Tensor4 (ZMod q) → Tensor4 (ZMod q)}
    {badEntry : PlookupFSQuery × (PlookupFSAlgQuery × ℕ) → Prop}
    (hihO : ∀ aqO rO, tl.lookup kOther = some (aqO, rO) →
      evalOther (badDiffBG ω t aq₀) (rO : ZMod q) ≠ 0)
    (hpair : ∀ x, pairEq aq₀ x → pairEq aq x)
    (hcons : ∀ T : Tensor4 (ZMod q)[X],
      sliceVBGPoly ((kSelf, (aq, r)) :: tl) p f h1 h2 z T = slP (sliceVBGPoly tl p f h1 h2 z T))
    (heval : ∀ (ζ : ZMod q) (T : Tensor4 (ZMod q)[X]), evalTensor ζ (slP T) = slS (evalTensor ζ T))
    (hbadV : ∀ aqV (rV : ℕ), sameFH1H2 q aq aqV →
      let T1 := sliceBGPoly tl p f h1 h2 (sliceV (C (rV : ZMod q)) (fsAggModOf d ω tP aqV))
      T1 ≠ 0 → slP T1 = 0 → badEntry (.v p f h1 h2 z, (aqV, rV)))
    (hbadZ : ∀ aqZ (rZ : ℕ), sameFH1H2 q aq aqZ →
      let T2 := match (repCache q tl).lookup (.v p f h1 h2 z) with
        | some v => sliceV v (sliceBGScalar tl p f h1 h2
            (evalTensor (rZ : ZMod q) (fsAggSubOf d ω tP aqZ)))
        | none => sliceBGScalar tl p f h1 h2 (evalTensor (rZ : ZMod q) (fsAggSubOf d ω tP aqZ))
      T2 ≠ 0 → slS T2 = 0 → badEntry (.zeta p f h1 h2 z qc, (aqZ, rZ)))
    (hnobad : ¬ ((hasBadF d ω t aq ∧ badDiffBG ω t aq ≠ 0 ∧
          evalSelf (badDiffBG ω t aq) (r : ZMod q) = 0) ∨
        (hasBadF d ω t aq ∧ match tl.lookup kOther with
          | some (_, rO) => evalOther (badDiffBG ω t aq) (rO : ZMod q) ≠ 0 ∧
              pairEq aq (rO : ZMod q)
          | none => False) ∨
        ∃ e ∈ tl, badEntry e)) :
    evalSelf (badDiffBG ω t aq₀) (r : ZMod q) ≠ 0 ∧
      (∀ aqO rO, tl.lookup kOther = some (aqO, rO) → ¬ pairEq aq₀ (rO : ZMod q)) ∧
      (∀ aqV rV, ((kSelf, (aq, r)) :: tl).lookup (.v p f h1 h2 z) = some (aqV, rV) →
        sliceVBGPoly ((kSelf, (aq, r)) :: tl) p f h1 h2 z (fsAggModOf d ω tP aq₀) ≠ 0) ∧
      (∀ aqZ rZ, ((kSelf, (aq, r)) :: tl).lookup (.zeta p f h1 h2 z qc) = some (aqZ, rZ) →
        evalTensor (rZ : ZMod q)
          (sliceVBGPoly ((kSelf, (aq, r)) :: tl) p f h1 h2 z (fsAggSubOf d ω tP aq₀)) ≠ 0) := by
  have hbadF : hasBadF d ω t aq := by rwa [hasBadF, hsame.1]
  have hD : badDiffBG ω t aq = badDiffBG ω t aq₀ := by
    simp only [badDiffBG, hsame.1, hsame.2.1, hsame.2.2]
  refine ⟨fun h0 => hnobad (Or.inl ⟨hbadF, hD ▸ diffBG_ne_zero hviol _ _, hD ▸ h0⟩),
    fun aqO rO hO heq => hnobad (Or.inr (Or.inl ⟨hbadF, by
      rw [hO]
      exact ⟨hD ▸ hihO aqO rO hO, hpair _ heq⟩⟩)), ?_, ?_⟩
  · intro aqV rV hV h0
    rw [List.lookup_cons_of_ne hVne] at hV
    have hmV := List.mem_of_lookup_eq_some hV
    have hsV := (hagree _ _ _ hmV).2.1 rfl
    have hmod := fsAggModOf_eq (d := d) (ω := ω) (tP := tP) hsV
    have hT1 := sliceVBGPoly_of_v_some hV (fsAggModOf d ω tP aq₀)
    rw [hcons] at h0
    exact hnobad (Or.inr (Or.inr ⟨_, hmV, hbadV aqV rV (sameFH1H2_trans_symm hsame hsV.1)
      (by simpa only [hmod, ← hT1] using hih.nonzeroV aqV rV hV)
      (by simpa only [hmod, ← hT1] using h0)⟩))
  · intro aqZ rZ hZ h0
    rw [List.lookup_cons_of_ne hZne] at hZ
    have hmZ := List.mem_of_lookup_eq_some hZ
    obtain ⟨hsZ, hqZ⟩ := (hagree _ _ _ hmZ).2.2 rfl
    have hsub := fsAggSubOf_eq (d := d) (ω := ω) (tP := tP) hsZ hqZ
    have hT2 := evalTensor_sliceVBGPoly tl p f h1 h2 z (rZ : ZMod q) (fsAggSubOf d ω tP aq₀)
    rw [hcons, heval] at h0
    exact hnobad (Or.inr (Or.inr ⟨_, hmZ, hbadZ aqZ rZ (sameFH1H2_trans_symm hsame hsZ.1)
      (by simpa only [hsub, ← hT2] using hih.nonzeroS aqZ rZ hZ)
      (by simpa only [hsub, ← hT2] using h0)⟩))

private theorem GoodCacheState.cons_beta
    (hih : GoodCacheState d ω t tP p f h1 h2 z qc aq₀ tl)
    (hagree : CacheAgrees q p f h1 h2 z qc aq₀ tl) (hviol : hasBadF d ω t aq₀)
    {cF cH1 cH2 : List ℕ} {r : ℕ}
    (hnone : tl.lookup (.beta p f h1 h2) = none)
    (hsame : sameFH1H2 q (.beta p f h1 h2 cF cH1 cH2) aq₀)
    (hnobad : ¬ BadInsertion tSrs d ω t tP tl (.beta p f h1 h2 cF cH1 cH2) (r : ZMod q)) :
    GoodCacheState d ω t tP p f h1 h2 z qc aq₀
      ((.beta p f h1 h2, (.beta p f h1 h2 cF cH1 cH2, r)) :: tl) := by
  have hrB : (repCache q tl).lookup (.beta p f h1 h2) = none := by simp [lookup_repCache, hnone]
  obtain ⟨h1', h2', h3', h4'⟩ := hih.round1_step hagree hviol hsame (by simp) (by simp)
    (evalSelf := fun D x => D.map (evalRingHom x))
    (evalOther := fun D x => D.eval₂ (RingHom.id _) (C x))
    (pairEq := fun a x => plookupEvalEq ω t a (r : ZMod q) x)
    hih.diffG (fun _ h => (plookupEvalEq_congr hsame).mpr h)
    (sliceVBGPoly_cons_beta hnone) (fun ζ T => evalTensor_sliceB ζ _ T)
    (fun _ _ hs hne h0 => ⟨rfl, rfl, rfl, rfl, hs,
      by simpa only [sliceBGPoly, hrB] using hne, by simpa only [sliceBGPoly, hrB] using h0⟩)
    (fun _ _ hs hne h0 => ⟨rfl, rfl, rfl, rfl, hs, by
      simp only [sliceBGScalar, hrB] at hne h0 ⊢
      generalize (repCache q tl).lookup (.v p f h1 h2 z) = o at hne h0 ⊢
      cases o <;> exact ⟨hne, h0⟩⟩)
    hnobad
  have hGne : PlookupFSQuery.gamma p f h1 h2 ≠ .beta p f h1 h2 := by simp
  refine ⟨fun _ _ hB => ?_, fun _ _ hG => hih.diffG _ _ (List.lookup_cons_of_ne hGne ▸ hG),
    fun _ _ _ _ hB hG => ?_, h3', h4'⟩ <;>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (List.lookup_cons_self.symm.trans hB))
  · exact h1'
  · exact h2' _ _ (List.lookup_cons_of_ne hGne ▸ hG)

private theorem GoodCacheState.cons_gamma
    (hih : GoodCacheState d ω t tP p f h1 h2 z qc aq₀ tl)
    (hagree : CacheAgrees q p f h1 h2 z qc aq₀ tl) (hviol : hasBadF d ω t aq₀)
    {cF cH1 cH2 : List ℕ} {r : ℕ}
    (hnone : tl.lookup (.gamma p f h1 h2) = none)
    (hsame : sameFH1H2 q (.gamma p f h1 h2 cF cH1 cH2) aq₀)
    (hnobad : ¬ BadInsertion tSrs d ω t tP tl (.gamma p f h1 h2 cF cH1 cH2) (r : ZMod q)) :
    GoodCacheState d ω t tP p f h1 h2 z qc aq₀
      ((.gamma p f h1 h2, (.gamma p f h1 h2 cF cH1 cH2, r)) :: tl) := by
  have hrG : (repCache q tl).lookup (.gamma p f h1 h2) = none := by simp [lookup_repCache, hnone]
  obtain ⟨h1', h2', h3', h4'⟩ := hih.round1_step hagree hviol hsame (by simp) (by simp)
    (evalSelf := fun D x => D.eval₂ (RingHom.id _) (C x))
    (evalOther := fun D x => D.map (evalRingHom x))
    (pairEq := fun a x => plookupEvalEq ω t a x (r : ZMod q))
    hih.diffB (fun _ h => (plookupEvalEq_congr hsame).mpr h)
    (sliceVBGPoly_cons_gamma hnone) (fun ζ T => evalTensor_sliceG ζ _ T)
    (fun _ _ hs hne h0 => ⟨rfl, rfl, rfl, rfl, hs,
      by simpa only [sliceBGPoly, hrG] using hne, by simpa only [sliceBGPoly, hrG] using h0⟩)
    (fun _ _ hs hne h0 => ⟨rfl, rfl, rfl, rfl, hs, by
      simp only [sliceBGScalar, hrG] at hne h0 ⊢
      generalize (repCache q tl).lookup (.v p f h1 h2 z) = o at hne h0 ⊢
      cases o <;> exact ⟨hne, h0⟩⟩)
    hnobad
  have hBne : PlookupFSQuery.beta p f h1 h2 ≠ .gamma p f h1 h2 := by simp
  refine ⟨fun _ _ hB => hih.diffB _ _ (List.lookup_cons_of_ne hBne ▸ hB), fun _ _ hG => ?_,
    fun _ _ _ _ hB hG => ?_, h3', h4'⟩ <;>
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (List.lookup_cons_self.symm.trans hG))
  · exact h1'
  · exact h2' _ _ (List.lookup_cons_of_ne hBne ▸ hB)

private theorem GoodCacheState.cons_v
    (hih : GoodCacheState d ω t tP p f h1 h2 z qc aq₀ tl)
    (hagree : CacheAgrees q p f h1 h2 z qc aq₀ tl)
    (hBG : sliceBGPoly tl p f h1 h2 (fsAggModOf d ω tP aq₀) ≠ 0)
    {cF cH1 cH2 cZ : List ℕ} {r : ℕ}
    (hnone : tl.lookup (.v p f h1 h2 z) = none)
    (hsame : sameFH1H2Z q (.v p f h1 h2 z cF cH1 cH2 cZ) aq₀)
    (hnobad : ¬ BadInsertion tSrs d ω t tP tl (.v p f h1 h2 z cF cH1 cH2 cZ) (r : ZMod q)) :
    GoodCacheState d ω t tP p f h1 h2 z qc aq₀
      ((.v p f h1 h2 z, (.v p f h1 h2 z cF cH1 cH2 cZ, r)) :: tl) := by
  have hrV : (repCache q tl).lookup (.v p f h1 h2 z) = none := by simp [lookup_repCache, hnone]
  have hZne : PlookupFSQuery.zeta p f h1 h2 z qc ≠ .v p f h1 h2 z := by simp
  refine hih.cons_of_ne_bg (by simp) (by simp) (fun _ _ _ h0 => ?_) (fun aqZ rZ hZ h0 => ?_)
  · have hmod := fsAggModOf_eq (d := d) (ω := ω) (tP := tP) hsame
    rw [sliceVBGPoly_cons_v hnone] at h0
    exact hnobad (Or.inl ⟨hmod ▸ hBG, by simpa only [sliceVBGPoly, hrV, hmod] using h0⟩)
  · rw [List.lookup_cons_of_ne hZne] at hZ
    have hmZ := List.mem_of_lookup_eq_some hZ
    obtain ⟨hsZ, hqZ⟩ := (hagree _ _ _ hmZ).2.2 rfl
    have hsub := fsAggSubOf_eq (d := d) (ω := ω) (tP := tP) hsZ hqZ
    have hT1 := evalTensor_sliceVBGPoly tl p f h1 h2 z (rZ : ZMod q) (fsAggSubOf d ω tP aq₀)
    simp only [hrV] at hT1
    rw [sliceVBGPoly_cons_v hnone, evalTensor_sliceV] at h0
    exact hnobad (Or.inr ⟨_, hmZ, rfl, rfl, rfl, rfl, rfl,
      ⟨sameFH1H2_trans_symm hsame.1 hsZ.1, hsame.2.trans hsZ.2.symm⟩,
      by simpa only [hsub, ← hT1] using hih.nonzeroS aqZ rZ hZ,
      by simpa only [hsub, ← hT1] using h0⟩)

private theorem GoodCacheState.cons_zeta
    (hih : GoodCacheState d ω t tP p f h1 h2 z qc aq₀ tl)
    (hdle : d + 1 ≤ tSrs) (hBG : sliceBGPoly tl p f h1 h2 (fsAggModOf d ω tP aq₀) ≠ 0)
    {cF cH1 cH2 cZ cQ : List ℕ} {r : ℕ}
    (hdeg : algDegLE tSrs (.zeta p f h1 h2 z qc cF cH1 cH2 cZ cQ))
    (hsame : sameFH1H2Z q (.zeta p f h1 h2 z qc cF cH1 cH2 cZ cQ) aq₀)
    (hq : algPolyQ (q := q) (.zeta p f h1 h2 z qc cF cH1 cH2 cZ cQ) = algPolyQ aq₀)
    (hnobad : ¬ BadInsertion tSrs d ω t tP tl
      (.zeta p f h1 h2 z qc cF cH1 cH2 cZ cQ) (r : ZMod q)) :
    GoodCacheState d ω t tP p f h1 h2 z qc aq₀
      ((.zeta p f h1 h2 z qc, (.zeta p f h1 h2 z qc cF cH1 cH2 cZ cQ, r)) :: tl) := by
  have hBne : PlookupFSQuery.beta p f h1 h2 ≠ .zeta p f h1 h2 z qc := by simp
  have hGne : PlookupFSQuery.gamma p f h1 h2 ≠ .zeta p f h1 h2 z qc := by simp
  have hVne : PlookupFSQuery.v p f h1 h2 z ≠ .zeta p f h1 h2 z qc := by simp
  have hcons := sliceVBGPoly_cons_of_ne (q := q) (tl := tl)
    (v := (.zeta p f h1 h2 z qc cF cH1 cH2 cZ cQ, r)) hBne hGne hVne
  refine hih.cons_of_ne_bg hBne hGne (fun _ _ h => ?_) (fun _ rZ hZ h0 => ?_)
  · rw [hcons]
    exact hih.nonzeroV _ _ (List.lookup_cons_of_ne hVne ▸ h)
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj (List.lookup_cons_self.symm.trans hZ))
  have hVBG : sliceVBGPoly tl p f h1 h2 z (fsAggModOf d ω tP aq₀) ≠ 0 := by
    cases hV : tl.lookup (.v p f h1 h2 z) with
    | none => simpa only [sliceVBGPoly, lookup_repCache, hV, Option.map_none] using hBG
    | some pV => exact hih.nonzeroV pV.1 pV.2 hV
  have hmon : (X ^ (d + 2) - (1 : (ZMod q)[X])).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : ZMod q) (n := d + 2) (by omega)
  have hsub := fsAggSubOf_eq (d := d) (ω := ω) (tP := tP) hsame hq
  rw [hcons] at h0
  refine hnobad ⟨hdeg, hdle, ?_, hsub ▸ h0⟩
  rwa [hsub, modTensor_sliceVBGPoly hmon, fsAggSubOf, modTensor_aggSubTensor]

attribute [local simp] PlookupFSAlgQuery.toFSQuery in
private theorem goodCache_nonzero_at
    (hqt : 2 * d + 2 < q) (hdle : d + 1 ≤ tSrs) (hω : IsPrimitiveRoot ω (d + 2))
    (htP : (fun k : Fin (d + 2) => tP.eval (ω ^ k.val)) = t) (hviol : hasBadF d ω t aq₀)
    {c : FSCacheWord} (hnod : (c.map Prod.fst).Nodup)
    (hkey : ∀ k aq r, (k, (aq, r)) ∈ c → k = aq.toFSQuery ∧ algDegLE tSrs aq)
    (hagree : CacheAgrees q p f h1 h2 z qc aq₀ c)
    (hgood : ¬ BadCache tSrs d ω t tP c) :
    GoodCacheState d ω t tP p f h1 h2 z qc aq₀ c := by
  induction c with
  | nil => exact ⟨by simp, by simp, by simp, by simp, by simp⟩
  | cons e tl ih =>
      rcases e with ⟨k, aq, r⟩
      obtain ⟨hna, htlNod⟩ := List.nodup_cons.mp hnod
      obtain ⟨rfl, hdeg⟩ := hkey k aq r List.mem_cons_self
      have hagreeTl : CacheAgrees q p f h1 h2 z qc aq₀ tl :=
        fun k' aq' r' hm => hagree k' aq' r' (List.mem_cons_of_mem _ hm)
      have hih := ih htlNod (fun k' aq' r' hm => hkey k' aq' r' (List.mem_cons_of_mem _ hm))
        hagreeTl (fun h => hgood (Or.inr h))
      have hnone : tl.lookup aq.toFSQuery = none :=
        List.lookup_eq_none_of_forall_ne fun x hx h => hna (List.mem_map.mpr ⟨x, hx, h⟩)
      have hnobad : ¬ BadInsertion tSrs d ω t tP tl aq (r : ZMod q) := fun h => hgood (Or.inl h)
      have hself := hagree _ _ _ List.mem_cons_self
      cases aq with
      | beta p' f' h1' h2' _ _ _ =>
          by_cases h : PlookupFSQuery.beta p f h1 h2 = .beta p' f' h1' h2'
          · cases h
            exact hih.cons_beta hagreeTl hviol hnone (hself.1 (Or.inl rfl)) hnobad
          · exact hih.cons_of_ne h (by simp) (by simp) (by simp)
      | gamma p' f' h1' h2' _ _ _ =>
          by_cases h : PlookupFSQuery.gamma p f h1 h2 = .gamma p' f' h1' h2'
          · cases h
            exact hih.cons_gamma hagreeTl hviol hnone (hself.1 (Or.inr rfl)) hnobad
          · exact hih.cons_of_ne (by simp) h (by simp) (by simp)
      | v p' f' h1' h2' z' _ _ _ _ =>
          by_cases h : PlookupFSQuery.v p f h1 h2 z = .v p' f' h1' h2' z'
          · cases h
            exact hih.cons_v hagreeTl (hih.sliceBG_ne_zero hqt hω htP hviol) hnone
              (hself.2.1 rfl) hnobad
          · exact hih.cons_of_ne (by simp) (by simp) h (by simp)
      | zeta p' f' h1' h2' z' qc' _ _ _ _ _ =>
          by_cases h : PlookupFSQuery.zeta p f h1 h2 z qc = .zeta p' f' h1' h2' z' qc'
          · cases h
            exact hih.cons_zeta hdle (hih.sliceBG_ne_zero hqt hω htP hviol) hdeg
              (hself.2.2 rfl).1 (hself.2.2 rfl).2 hnobad
          · exact hih.cons_of_ne (by simp) (by simp) (by simp) h

end GoodCacheInduction

private theorem poly_eq_of_mem_commitPairs {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {tSrs : ℕ} {powers : List (List Bool)} {algPrf : PlookupFSAlgProof} {c : FSCacheWord}
    (hle : tSrs + 1 ≤ P.G₀.order desc)
    (hrep : IsValidPlookupAlgCommits P desc tSrs powers
      algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃)
    (hc : CacheRepsValid P desc tSrs powers c)
    (hnone : findDisagreeingRep (P.G₀.order desc) (tSrs + 1) algPrf c = none)
    {k : PlookupFSQuery} {aq : PlookupFSAlgQuery} {r : ℕ} (hm : (k, (aq, r)) ∈ c)
    {comm : List Bool} {cs₁ cs₂ : List ℕ}
    (h₁ : (comm, cs₁) ∈ aq.commitPairs) (h₂ : (comm, cs₂) ∈ algPrf.commitPairs) :
    ofNatCoeffList (P.G₀.order desc) cs₁ = ofNatCoeffList (P.G₀.order desc) cs₂ := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  have hp₁ : (comm, cs₁) ∈ allFSCommitPairs algPrf c :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨(k, aq, r), hm, h₁⟩)
  have hp₂ : (comm, cs₂) ∈ allFSCommitPairs algPrf c := List.mem_append_left _ h₂
  have hfn := List.find?_eq_none.mp hnone ((comm, cs₁), (comm, cs₂))
    (List.mem_flatMap.mpr ⟨_, hp₁, List.mem_map.mpr ⟨_, hp₂, rfl⟩⟩)
  exact eq_of_pairConflictPoint_none hle comm
    (validRep_of_mem_allFSCommitPairs P desc tSrs powers hrep hc hp₁).1
    (validRep_of_mem_allFSCommitPairs P desc tSrs powers hrep hc hp₂).1
    (Option.not_isSome_iff_eq_none.mp (by simpa using hfn))

private theorem cacheAgrees_of_findDisagreeingRep_none {P : PairingGroupFamily} {desc : P.G₀.Desc}
    {tSrs : ℕ} {powers : List (List Bool)} {algPrf : PlookupFSAlgProof} {c : FSCacheWord}
    (pubBytes : List Bool) (hle : tSrs + 1 ≤ P.G₀.order desc)
    (hrep : IsValidPlookupAlgCommits P desc tSrs powers
      algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃)
    (hc : CacheRepsValid P desc tSrs powers c)
    (hnone : findDisagreeingRep (P.G₀.order desc) (tSrs + 1) algPrf c = none) :
    CacheAgrees (P.G₀.order desc) pubBytes algPrf.proof.commF algPrf.proof.commH₁
      algPrf.proof.commH₂ algPrf.proof.commZ algPrf.proof.commQ
      (algPrf.toChallengeAlgQueries pubBytes).2.2.2 c := by
  intro k aq r hm
  have hpair : ∀ comm {cs₁ cs₂}, (comm, cs₁) ∈ aq.commitPairs →
      (comm, cs₂) ∈ algPrf.commitPairs →
      ofNatCoeffList (P.G₀.order desc) cs₁ = ofNatCoeffList (P.G₀.order desc) cs₂ :=
    fun _ _ _ => poly_eq_of_mem_commitPairs hle hrep hc hnone hm
  have hF := @hpair algPrf.proof.commF
  have hH1 := @hpair algPrf.proof.commH₁
  have hH2 := @hpair algPrf.proof.commH₂
  have hZ := @hpair algPrf.proof.commZ
  have hQ := @hpair algPrf.proof.commQ
  rw [(hc.2 k aq r hm).1]
  refine ⟨?_, ?_, ?_⟩
  · rintro (h | h) <;> cases aq <;> cases h <;>
      refine ⟨hF ?_ ?_, hH1 ?_ ?_, hH2 ?_ ?_⟩ <;>
      simp [PlookupFSAlgQuery.commitPairs, PlookupFSAlgProof.commitPairs]
  · intro h
    cases aq <;> cases h
    refine ⟨⟨hF ?_ ?_, hH1 ?_ ?_, hH2 ?_ ?_⟩, hZ ?_ ?_⟩ <;>
      simp [PlookupFSAlgQuery.commitPairs, PlookupFSAlgProof.commitPairs]
  · intro h
    cases aq <;> cases h
    refine ⟨⟨⟨hF ?_ ?_, hH1 ?_ ?_, hH2 ?_ ?_⟩, hZ ?_ ?_⟩, hQ ?_ ?_⟩ <;>
      simp [PlookupFSAlgQuery.commitPairs, PlookupFSAlgProof.commitPairs]

private theorem evalTensor_slice_eq_zero {F : Type*} [CommRing F] {v β γ ζ : F}
    {T : Tensor4 F[X]}
    (h0 : evalTensor ζ (sliceV (C v) (sliceB (C β) (sliceG (C γ) T))) 0 0 0 = 0) :
    evalTensor ζ (sliceV (C v) (sliceB (C β) (sliceG (C γ) T))) = 0 := by
  ext i a b
  by_cases hi : i = 0 <;> by_cases ha : a = 0 <;> by_cases hb : b = 0
  · subst hi ha hb
    exact h0
  all_goals simp [evalTensor, sliceV, sliceB, sliceG, sliceVec, Fin.val_eq_zero_iff, *]

/-- A good, valid, conflict-free random-oracle cache containing all four transcript queries cannot
yield a verifying cheating proof without triggering `buildHonestBreak`. -/
public theorem not_badCache_contradiction (P : PairingGroupFamily) (spec : PlookupKZGSpec P)
    (n : ℕ) (desc : P.G₀.Desc) (hdesc : desc ∈ (spec.setup n).support)
    (τ : ZMod (P.G₀.order desc))
    (hqt : 2 * spec.d n + 2 < P.G₀.order desc) (hle : spec.tSrs n + 1 ≤ P.G₀.order desc)
    (algPrf : PlookupFSAlgProof) (c₄ : FSCacheWord)
    (hrep : IsValidPlookupAlgCommits P desc (spec.tSrs n)
      (P.G₀.powerTable desc (spec.tSrs n) τ) algPrf.toCommit₁ algPrf.toCommit₂ algPrf.toCommit₃)
    (hc : CacheRepsValid P desc (spec.tSrs n) (P.G₀.powerTable desc (spec.tSrs n) τ) c₄)
    (hgood : ¬ BadCache (spec.tSrs n) (spec.d n) (spec.ω n desc : ZMod (P.G₀.order desc))
      (plookupTableVec spec n desc)
      (plookupInterp (spec.d n) (spec.ω n desc : ZMod (P.G₀.order desc))
        (plookupTableVec spec n desc)) c₄)
    (hfind : findDisagreeingRep (P.G₀.order desc)
      (P.G₀.powerTable desc (spec.tSrs n) τ).length algPrf c₄ = none)
    (hkeys : let pubBytes := (encPlookupKZGPublicInput P) (fsPubInput P spec n
        ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩)
      let (kβ, kγ, kv, kζ) := plookupFSChallengeQueries pubBytes algPrf.proof
      (∃ p, c₄.lookup kβ = some p) ∧ (∃ p, c₄.lookup kγ = some p) ∧
        (∃ p, c₄.lookup kv = some p) ∧ (∃ p, c₄.lookup kζ = some p))
    (hver : plookupFSVerify P (tSrs := spec.tSrs n) τ (spec.d n) (spec.ω n desc)
      (plookupTableVec spec n desc)
      ((encPlookupKZGPublicInput P) (fsPubInput P spec n
        ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩))
      algPrf.proof (fun k => ((repCache (P.G₀.order desc) c₄).lookup k).getD 0))
    (hviol : ∃ i : Fin (spec.d n + 1),
      (ofNatCoeffList (P.G₀.order desc) algPrf.coeffsF).eval
        ((spec.ω n desc : ZMod (P.G₀.order desc)) ^ (i : ℕ)) ∉
          Set.range (plookupTableVec spec n desc))
    (hnobrk : ¬ IsEncodedPlookupKZGTranscriptBreak P desc (spec.tSrs n) τ
      (buildHonestBreak P spec n
        ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩
        algPrf c₄)) : False := by
  have : Fact (P.G₀.order desc).Prime := ⟨P.G₀.prime_order desc⟩
  let pubBytes := (encPlookupKZGPublicInput P) (fsPubInput P spec n
    ⟨desc, P.G₀.powerTable desc (spec.tSrs n) τ, P.G₁.encode desc (τ • P.G₁.generator desc)⟩)
  dsimp only [plookupFSChallengeQueries] at hkeys
  obtain ⟨⟨⟨aqB, rB⟩, hlB⟩, ⟨⟨aqG, rG⟩, hlG⟩, ⟨⟨aqV, rV⟩, hlV⟩, ⟨⟨aqZ, rZ⟩, hlZ⟩⟩ := hkeys
  rw [P.G₀.length_powerTable] at hfind
  have hω := spec.isPrimitiveRoot_ω n desc hdesc
  have hgc := goodCache_nonzero_at hqt (spec.d_le_tSrs n) hω
    (funext fun k => eval_plookupInterp hω (plookupTableVec spec n desc) k)
    (aq₀ := (algPrf.toChallengeAlgQueries pubBytes).2.2.2) hviol hc.1
    (fun k aq r hm => ⟨(hc.2 k aq r hm).1,
      (isValidAlgQueryWord_spec P desc (spec.tSrs n) _ (hc.2 k aq r hm).2.1).2⟩)
    (cacheAgrees_of_findDisagreeingRep_none pubBytes hle hrep hc hfind) hgood
  have hro : ∀ {k aq r}, c₄.lookup k = some (aq, r) →
      ((repCache (P.G₀.order desc) c₄).lookup k).getD 0 = (r : ZMod (P.G₀.order desc)) :=
    fun h => by simp [lookup_repCache, h]
  have hrZ : ((rZ : ZMod (P.G₀.order desc))).val = rZ :=
    ZMod.val_natCast_of_lt (hc.2 _ _ _ (List.mem_of_lookup_eq_some hlZ)).2.2
  have heval := plookupAggPoly_eval_eq_of_not_break hdesc τ hrep (β := (rB : ZMod _))
    (γ := (rG : ZMod _)) (v := (rV : ZMod _)) (ζ := (rZ : ZMod _)) (op := algPrf.proof.opens)
    (by simpa only [plookupFSChallengeQueries, PlookupFSProof.toCommitments, hro hlZ,
      PlookupFSAlgProof.toCommit₁, PlookupFSAlgProof.toCommit₂, PlookupFSAlgProof.toCommit₃]
      using hver.1)
    (by simpa only [plookupFSChallengeQueries, hro hlB, hro hlG, hro hlV, hro hlZ] using hver.2)
    (by simpa only [buildHonestBreak, plookupFSChallengeQueries, hlZ, hrZ] using hnobrk)
  have hnzS := hgc.nonzeroS aqZ rZ hlZ
  simp only [pubBytes, sliceVBGPoly, sliceBGPoly, lookup_repCache, hlB, hlG, hlV,
    Option.map_some] at hnzS
  exact hnzS (evalTensor_slice_eq_zero
    ((evalTensor_slice_aggSubTensor ..).symm.trans (sub_eq_zero.mpr heval)))

end SoundnessInROM

end Cslib.Crypto.Protocols.Plookup
