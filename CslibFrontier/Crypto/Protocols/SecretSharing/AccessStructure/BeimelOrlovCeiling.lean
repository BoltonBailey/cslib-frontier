/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.InformationBounds
public import CslibFrontier.Probability.KinserSubspaceInequality
import CslibFrontier.Probability.IngletonConeFour
import CslibFrontier.Tactic.LinarithCast

/-!
# Beimel–Orlov Linear Ceiling for 4-Variable Non-Shannon Bounds and Kinser `I_5`

Motivated by the $O(n)$ non-Shannon secret-sharing ceiling of [BeimelOrlov2011] (whose broader
$5$-variable and $>5$-variable non-Shannon information-inequality barriers, e.g. over
`AlmostEntropicCone 5`, are not formalized here, and whose paywalled article text was not
inspected locally), this module constructs an explicit diagonal-inclusive pair-sum polymatroid
with share ratio at most `3 * n + 1` (`≤ 4 * n`) that simultaneously defeats every $4$-variable
information inequality and extends to Kinser's $5$-variable subspace-rank inequality $I_5$
(`kinserExpr`, [Kinser2011]):

1. **Diagonal-inclusive pair-sum polymatroid (`pairsLE`, `pairSumVecLE`, `boVecLE`):**
   Adding the diagonal self-pair bits `pairBit i i` to `pairSumVec` from
   `CslibFrontier/Crypto/Protocols/SecretSharing/AccessStructure/InformationBounds.lean` yields
   `pairSumVecLE n ∈ SubspaceRankCone (n + 1)` and, for every `c ≥ 1` and monotone access
   structure `Γ : AccessStructure (Fin n)` with `¬ Γ.authorized ∅`, a secret-sharing polymatroid
   `boVecLE c Γ`; furthermore, for every `c > 0`, `n ≥ 1`, and monotone `Γ` (even when
   `¬ Γ.authorized Finset.univ`), `shareRatio ≤ c * n + 1` and `1 / (c * n + 1) ≤ infoRate`.
2. **Finite clique-cover verification for `kinserExpr` (`I_5`) and Ingleton:**
   A poset-pruned bitmask tree-search and kernel-checked `decide` engine certifies that for
   `c = 3` and *every* monotone `Γ : AccessStructure (Fin n)`:
   - `boVec3_kinserExpr_five_nonneg`: every `5`-subset `biUnion` pullback of `boVecLE 3 Γ`
     satisfies Kinser's $5$-subspace inequality `kinserExpr (by decide : 4 ≤ 5)`
     ([Kinser2011], Theorem 1, eq. (2), p. 2), using a $12$-quad weight-$1$ cover on patterns of
     deficit $\ge -3$ together with a $4$-pair weight-$2$ cover on the unique `-4` deficit pattern.
   - `boVec3_ingleton_nonneg`, `boVec3_pullback4_mem_subspaceRankCone`: by specializing `kinserExpr`
     to `![A, B, C, D, D]`, `boVecLE 3 Γ` satisfies Ingleton's inequality on every four subsets,
     putting every `4`-subset `biUnion` pullback into `SubspaceRankCone 4 = IngletonCone 4`
     ([HammerRomashchenkoShenVereshchagin2000], via `subspaceRankCone_four_eq_ingletonCone`) and
     hence into `AlmostEntropicCone 4`.
3. **Master ceiling (`beimel_orlov_linear_ceiling`):**
   No combination of Shannon inequalities, valid $4$-variable linear information inequalities on
   `AlmostEntropicCone 4` (including Ingleton [Ingleton1971], Zhang–Yeung [ZhangYeung1998], and
   Matúš's infinite families [Matus2007]), and Kinser's $5$-subspace inequality `kinserExpr` can
   establish a secret-sharing share-ratio lower bound exceeding `3 * n + 1` (`≤ 4 * n`) for any
   `n`-party monotone access structure with `¬ Γ.authorized ∅` ([Csirmaz1997], [BeimelOrlov2011]).

## Main definitions

* `Cslib.Crypto.Protocols.SecretSharing.pairsLE`,
  `Cslib.Crypto.Protocols.SecretSharing.pairSumVecLE`: diagonal-inclusive participant pairs
  and pair-sum subspace-rank vector.
* `Cslib.Crypto.Protocols.SecretSharing.boVecLE`: diagonal-inclusive Beimel–Orlov polymatroid
  family `c • pairSumVecLE n + deltaAccessVec Γ`.

## Main results

* `Cslib.Crypto.Protocols.SecretSharing.boVecLE_isSecretSharingPolymatroid`,
  `Cslib.Crypto.Protocols.SecretSharing.boVecLE_shareRatio_le`: secret-sharing realizability and
  `c * n + 1` share-ratio upper bound (`c > 0`, without requiring `Γ.authorized Finset.univ`).
* `Cslib.Crypto.Protocols.SecretSharing.boVec3_ingleton_nonneg`,
  `Cslib.Crypto.Protocols.SecretSharing.boVec3_pullback4_mem_subspaceRankCone`: Ingleton
  nonnegativity and `SubspaceRankCone 4` membership for every `4`-subset pullback of `boVecLE 3 Γ`.
* `Cslib.Crypto.Protocols.SecretSharing.boVec3_kinserExpr_five_nonneg`: every `5`-subset
  pullback of `boVecLE 3 Γ` obeys `kinserExpr (by decide : 4 ≤ 5)`.
* `Cslib.Crypto.Protocols.SecretSharing.beimel_orlov_linear_ceiling`: universal `3 * n + 1`
  polymatroid ceiling against all `4`-variable non-Shannon inequalities and Kinser's $I_5$.

## Implementation notes

* **Diagonal-inclusive pair sum:** `pairSumVecLE n S = pairSumVec n S + diagSum n S`, where
  `diagSum n S = ∑ i : Fin n, pairBit i i S` adds each participant's singleton indicator so that
  `boVecLE_shareRatio_le` holds for all `c > 0` and `n ≥ 1` without assuming `Γ.authorized univ`.
* **Kernel-checked finite cover engine:** `BOSpec`, `BOStep`, `BOQuad`, `checkTree`, and
  `checkAvailMs` encode a poset-pruned bitmask search over the indicator values of
  `deltaAccessVec Γ` on the 14 unions appearing in `I_5`. `boI5_certified` checks the 14-step tree
  and 13 cover quads via `decide`, and `boVec3_specExpr_nonneg` lifts the finite certificate to
  arbitrary `n` and monotone `Γ` through element membership bitmasks `varMemMask`.
* **Ingleton via `I_5`:** `boVec3_ingleton_nonneg` specializes `boVec3_kinserExpr_five_nonneg` at
  `![A, B, C, D, D]`, avoiding a separate Ingleton cover search.

## References

* [A. Beimel, I. Orlov, *Secret Sharing and Non-Shannon Information
  Inequalities*][BeimelOrlov2011] (background motivation; metadata verified via Crossref; paywalled
  article text not inspected locally).
* [R. Kinser, *New inequalities for subspace arrangements*][Kinser2011], Theorem 1, eq. (2), p. 2.
* [A. W. Ingleton, *Representation of matroids*][Ingleton1971].
* [Z. Zhang, R. W. Yeung, *On characterization of entropy function via information
  inequalities*][ZhangYeung1998].
* [F. Matúš, *Infinitely many information inequalities*][Matus2007].
-/

public section

namespace Cslib.Crypto.Protocols.SecretSharing

open Cslib.Probability.PMF

/-! ### Section 1: Diagonal-Inclusive Pair-Sum Polymatroids (`boVecLE`) -/

section DiagonalPairSum

/-- Ordered participant pairs `(i, j) ∈ Fin n × Fin n` with `i ≤ j` (including the diagonal). -/
@[expose] def pairsLE (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n => p.1 ≤ p.2

/-- Diagonal-inclusive pair-sum polymatroid `S ↦ ∑_{i ≤ j} pairBit i j S` on `Fin (n + 1)`. -/
@[expose] def pairSumVecLE (n : ℕ) : Finset (Fin (n + 1)) → ℝ :=
  fun S => ∑ p ∈ pairsLE n, pairBit p.1 p.2 S

/-- `pairSumVecLE n` lies in `SubspaceRankCone (n + 1)`. -/
theorem pairSumVecLE_mem_subspaceRankCone (n : ℕ) :
    pairSumVecLE n ∈ SubspaceRankCone (n + 1) :=
  subspaceRankCone_sum_mem (pairsLE n) fun p _ => pairBit_mem_subspaceRankCone p.1 p.2

/-- Diagonal participant indicator sum `S ↦ ∑ i, pairBit i i S`. -/
private def diagSum (n : ℕ) (S : Finset (Fin (n + 1))) : ℝ :=
  ∑ i : Fin n, pairBit i i S

private theorem pairSumVecLE_eq_add_diag (n : ℕ) (S : Finset (Fin (n + 1))) :
    pairSumVecLE n S = pairSumVec n S + diagSum n S := by
  have hpart : pairsLE n = pairsLT n ∪ Finset.univ.image fun i : Fin n => (i, i) := by
    ext ⟨i, j⟩
    simp [pairsLE, pairsLT, le_iff_lt_or_eq]
  rw [pairSumVecLE, pairSumVec, diagSum, hpart,
    Finset.sum_union (Finset.disjoint_left.mpr fun ⟨_, _⟩ h => by simp_all [pairsLT, ne_of_lt]),
    Finset.sum_image fun _ _ _ _ h => (Prod.mk.inj h).1]

private theorem diagSum_secret (n : ℕ) : diagSum n {secretIdx n} = 0 :=
  Finset.sum_eq_zero fun i _ => by simp [pairBit, castSucc_ne_secretIdx]

private theorem diagSum_union_secret (n : ℕ) (S : Finset (Fin (n + 1))) :
    diagSum n (S ∪ {secretIdx n}) = diagSum n S :=
  Finset.sum_congr rfl fun i _ => by simp [pairBit, castSucc_ne_secretIdx]

/-- Diagonal-inclusive Beimel–Orlov polymatroid `c • pairSumVecLE n + deltaAccessVec Γ`,
achieving share ratio at most `c * n + 1` for every `c > 0` (`n ≥ 1`). -/
@[expose] noncomputable def boVecLE {n : ℕ} (c : ℝ) (Γ : AccessStructure (Fin n)) :
    Finset (Fin (n + 1)) → ℝ :=
  fun S => c * pairSumVecLE n S + deltaAccessVec Γ S

private theorem boVecLE_secret {n : ℕ} (c : ℝ) (Γ : AccessStructure (Fin n)) :
    boVecLE c Γ {secretIdx n} = 1 := by
  simp [boVecLE, deltaAccessVec, pairSumVecLE_eq_add_diag, pairSumVec_secret, diagSum_secret]

/-- For every `c ≥ 1` and every `Γ` with `¬ Γ.authorized ∅`, `boVecLE c Γ` is a secret-sharing
polymatroid realizing `Γ`. -/
theorem boVecLE_isSecretSharingPolymatroid {n : ℕ} {c : ℝ} (hc : 1 ≤ c)
    {Γ : AccessStructure (Fin n)} (hempty : ¬ Γ.authorized ∅) :
    IsSecretSharingPolymatroid Γ (boVecLE c Γ) := by
  have hss0 := boVec_isSecretSharingPolymatroid hc hempty
  have hdp : IsPolymatroid (diagSum n) := (subspaceRankCone_subset_ingletonCone (n + 1)
    (subspaceRankCone_sum_mem Finset.univ fun i _ => pairBit_mem_subspaceRankCone i i)).1
  have hsplit (S) : boVecLE c Γ S = boVec c Γ S + c * diagSum n S := by
    simp only [boVecLE, boVec, pairSumVecLE_eq_add_diag]
    ring
  exact ⟨⟨by simp [hsplit, hss0.isPolymatroid.empty_eq, hdp.empty_eq],
      fun {S T} hST => by nlinarith [hsplit S, hsplit T, hss0.isPolymatroid.mono hST, hdp.mono hST],
      fun S T => by nlinarith [hsplit (S ∪ T), hsplit (S ∩ T), hsplit S, hsplit T,
        hss0.isPolymatroid.submod S T, hdp.submod S T]⟩,
    boVecLE_secret c Γ ▸ zero_lt_one,
    fun X hX => by simp only [hsplit, diagSum_union_secret, hss0.reconstruct X hX],
    fun X hX => by
      simp only [hsplit, diagSum_union_secret, diagSum_secret, hss0.secrecy X hX]
      ring⟩

/-- Explicit linear share-ratio upper bound `c * n + 1` and reciprocal information-rate lower
bound `1 / (c * n + 1)` for `boVecLE c Γ` whenever `c > 0` and `n ≥ 1`. -/
theorem boVecLE_shareRatio_le {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c)
    (Γ : AccessStructure (Fin n)) :
    shareRatio hn (boVecLE c Γ) ≤ c * (n : ℝ) + 1 ∧
      (1 : ℝ) / (c * (n : ℝ) + 1) ≤ infoRate hn (boVecLE c Γ) := by
  have hsing (i : Fin n) : boVecLE c Γ {i.castSucc} = c * n + deltaAccessVec Γ {i.castSucc} := by
    rw [boVecLE, pairSumVecLE_eq_add_diag, pairSumVec_singleton,
      show diagSum n {i.castSucc} = 1 by simp [diagSum, pairBit, Fin.castSucc_inj],
      Nat.cast_sub hn, Nat.cast_one]
    ring
  have hsr_eq : shareRatio hn (boVecLE c Γ) = maxShare hn (boVecLE c Γ) := by
    simp [shareRatio, boVecLE_secret]
  have hsr : shareRatio hn (boVecLE c Γ) ≤ c * (n : ℝ) + 1 :=
    hsr_eq.trans_le <| (maxShare_le_iff hn _).mpr fun i => by
      linarith [hsing i, (deltaAccessVec_bounds Γ {i.castSucc}).2]
  have hsr_pos : 0 < shareRatio hn (boVecLE c Γ) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    nlinarith [hsr_eq, single_le_maxShare hn (boVecLE c Γ) ⟨0, hn⟩, hsing ⟨0, hn⟩,
      (deltaAccessVec_bounds Γ {(⟨0, hn⟩ : Fin n).castSucc}).1]
  rw [infoRate_eq_inv_shareRatio, one_div]
  exact ⟨hsr, (inv_le_inv₀ (by positivity) hsr_pos).mpr hsr⟩

end DiagonalPairSum

/-! ### Section 2: Unified Finite Cover Engine (`BOSpec` / `checkTree` / `BOQuad`) -/

section CliqueCoverEngine

private structure BOSpec where
  nVars : ℕ
  negSets : List ℕ
  posSets : List ℕ

private def BOSpec.origSets (s : BOSpec) : List ℕ := s.negSets ++ s.posSets

private structure BOStep where
  origIdx : ℕ
  origBit : ℕ
  setMask : ℕ
  weight : ℤ
  subMask : ℕ

private structure BOQuad where
  p1 : ℕ × ℕ
  p2 : ℕ × ℕ
  p3 : ℕ × ℕ
  p4 : ℕ × ℕ
  req : ℕ := 1

private def boBit (bits idx : ℕ) : Bool := (bits &&& (1 <<< idx)) != 0

private def specPairBit (m1 m2 s : ℕ) : ℤ :=
  if (s &&& m1) != 0 || (s &&& m2) != 0 then 1 else 0

private def specPairInt (spec : BOSpec) (m1 m2 : ℕ) : ℤ :=
  (spec.posSets.map fun s => specPairBit m1 m2 s).sum -
    (spec.negSets.map fun s => specPairBit m1 m2 s).sum

private def specValInt (spec : BOSpec) (bits : ℕ) : ℤ :=
  ((List.range spec.origSets.length).map fun i =>
    if bits.testBit i then if i < spec.negSets.length then (-1 : ℤ) else 1 else 0).sum

private def boMono (orig : List ℕ) (bits : ℕ) : Bool :=
  (List.range orig.length).all fun i =>
    (List.range orig.length).all fun j =>
      !((orig.getD i 0 &&& orig.getD j 0) == orig.getD i 0 && bits.testBit i && !bits.testBit j)

private def boMsConsistent (orig : List ℕ) (bits ms : ℕ) : Bool :=
  (List.range orig.length).all fun i => !((orig.getD i 0 &&& ms) != 0 && !bits.testBit i)

private def boValidSteps (spec : BOSpec) (steps : List BOStep) : Bool :=
  let orig := spec.origSets
  let n := orig.length
  let idxs := steps.map (·.origIdx)
  idxs.dedup == idxs &&
  (List.range n).all (idxs.contains ·) &&
  steps.all fun s =>
    s.origIdx < n &&
    s.origBit == 1 <<< s.origIdx &&
    s.setMask == orig.getD s.origIdx 0 &&
    s.weight == (if s.origIdx < spec.negSets.length then -1 else 1) &&
    (List.range n).all fun r =>
      !boBit s.subMask r || (orig.getD r 0 &&& s.setMask) == orig.getD r 0

private def boTupleHolds (orig : List ℕ) (bits ms : ℕ) (q : BOQuad) : Bool :=
  let okPair (p : ℕ × ℕ) : Bool :=
    boBit bits p.1 && ((orig.getD p.1 0 &&& ms) == 0) && !boBit bits p.2
  okPair q.p1 && okPair q.p2 && okPair q.p3 && okPair q.p4

private def boQuadsValid (nSets : ℕ) (quads : List BOQuad) : Bool :=
  quads.all fun q =>
    (q.p1.1 < nSets && q.p1.2 < nSets) &&
    (q.p2.1 < nSets && q.p2.2 < nSets) &&
    (q.p3.1 < nSets && q.p3.2 < nSets) &&
    (q.p4.1 < nSets && q.p4.2 < nSets) &&
    (q.req == 1 || q.req == 2)

private def checkAvailMs (orig : List ℕ) (quads : List BOQuad) (bits need zeroUnion : ℕ) :
    ℕ → ℕ → Bool
  | 0, accMs => quads.any fun q => need ≤ q.req && boTupleHolds orig bits accMs q
  | k + 1, accMs =>
    let b := 1 <<< k
    if (zeroUnion &&& b) == 0 then
      checkAvailMs orig quads bits need zeroUnion k accMs &&
        checkAvailMs orig quads bits need zeroUnion k (accMs ||| b)
    else checkAvailMs orig quads bits need zeroUnion k accMs

private def checkTree (orig : List ℕ) (quads : List BOQuad) (nVars : ℕ) :
    List BOStep → ℕ → ℕ → ℤ → Bool
  | [], origBits, zeroUnion, val =>
    if val < 0 then
      if val < -6 then false else
      let need := if val < -3 then 2 else 1
      checkAvailMs orig quads origBits need zeroUnion nVars 0
    else true
  | s :: rest, origBits, zeroUnion, val =>
    let ok0 :=
      if (origBits &&& s.subMask) != 0 then true
      else checkTree orig quads nVars rest origBits (zeroUnion ||| s.setMask) val
    let ok1 :=
      checkTree orig quads nVars rest (origBits ||| s.origBit) zeroUnion (val + s.weight)
    ok0 && ok1

private def normPairNat (a b : ℕ) : ℕ × ℕ := if a ≤ b then (a, b) else (b, a)

private def uniqPairs4 (a b c d : ℕ) : List (ℕ × ℕ) :=
  ([a, b, c, d].flatMap fun x => [a, b, c, d].map fun y => normPairNat x y).dedup

private def boQuadCands (spec : BOSpec) (p : ℕ × ℕ) : List ℕ :=
  (List.range (1 <<< spec.nVars)).filter fun m =>
    (spec.origSets.getD p.1 0 &&& m) != 0 && (spec.origSets.getD p.2 0 &&& m) == 0

private def boQuadsPos (spec : BOSpec) (quads : List BOQuad) : Bool :=
  quads.all fun q =>
    if q.req == 1 then
      (boQuadCands spec q.p1).all fun m1 => (boQuadCands spec q.p2).all fun m2 =>
        if 0 < specPairInt spec m1 m2 then true
        else (boQuadCands spec q.p3).all fun m3 =>
          if 0 < specPairInt spec m1 m3 || 0 < specPairInt spec m2 m3 then true
          else (boQuadCands spec q.p4).all fun m4 =>
            0 < specPairInt spec m1 m4 || 0 < specPairInt spec m2 m4 || 0 < specPairInt spec m3 m4
    else
      (boQuadCands spec q.p1).all fun m1 => (boQuadCands spec q.p2).all fun m2 =>
        (boQuadCands spec q.p3).all fun m3 => (boQuadCands spec q.p4).all fun m4 =>
          2 ≤ ((uniqPairs4 m1 m2 m3 m4).map fun p => specPairInt spec p.1 p.2).sum

private def boPairsNonneg (spec : BOSpec) : Bool :=
  let N := 1 <<< spec.nVars
  (List.range N).all fun m1 => (List.range N).all fun m2 => 0 ≤ specPairInt spec m1 m2

private def boSpecCertified (spec : BOSpec) (steps : List BOStep) (quads : List BOQuad) : Bool :=
  boValidSteps spec steps &&
  boQuadsValid spec.origSets.length quads &&
  boPairsNonneg spec &&
  boQuadsPos spec quads &&
  checkTree spec.origSets quads spec.nVars steps 0 0 0

private def boI5Spec : BOSpec := ⟨5, [3, 21, 4, 8, 14, 16, 26], [5, 17, 6, 10, 12, 18, 24]⟩

private def boI5Steps : List BOStep :=
  [ { origIdx := 2, origBit := 4, setMask := 4, weight := -1, subMask := 0 }
  , { origIdx := 3, origBit := 8, setMask := 8, weight := -1, subMask := 0 }
  , { origIdx := 5, origBit := 32, setMask := 16, weight := -1, subMask := 0 }
  , { origIdx := 0, origBit := 1, setMask := 3, weight := -1, subMask := 0 }
  , { origIdx := 7, origBit := 128, setMask := 5, weight := 1, subMask := 4 }
  , { origIdx := 8, origBit := 256, setMask := 17, weight := 1, subMask := 32 }
  , { origIdx := 9, origBit := 512, setMask := 6, weight := 1, subMask := 4 }
  , { origIdx := 10, origBit := 1024, setMask := 10, weight := 1, subMask := 8 }
  , { origIdx := 11, origBit := 2048, setMask := 12, weight := 1, subMask := 12 }
  , { origIdx := 12, origBit := 4096, setMask := 18, weight := 1, subMask := 32 }
  , { origIdx := 13, origBit := 8192, setMask := 24, weight := 1, subMask := 40 }
  , { origIdx := 1, origBit := 2, setMask := 21, weight := -1, subMask := 420 }
  , { origIdx := 4, origBit := 16, setMask := 14, weight := -1, subMask := 3596 }
  , { origIdx := 6, origBit := 64, setMask := 26, weight := -1, subMask := 13352 }
  ]

private def boI5Quads : List BOQuad :=
  [ { p1 := (4, 9), p2 := (4, 10), p3 := (4, 11), p4 := (4, 9), req := 1 }
  , { p1 := (4, 10), p2 := (4, 11), p3 := (6, 10), p4 := (4, 10), req := 1 }
  , { p1 := (4, 9), p2 := (4, 11), p3 := (4, 12), p4 := (4, 13), req := 1 }
  , { p1 := (1, 11), p2 := (1, 13), p3 := (4, 11), p4 := (1, 11), req := 1 }
  , { p1 := (4, 10), p2 := (6, 10), p3 := (6, 13), p4 := (4, 10), req := 1 }
  , { p1 := (0, 7), p2 := (0, 9), p3 := (0, 7), p4 := (0, 7), req := 1 }
  , { p1 := (6, 10), p2 := (6, 12), p3 := (6, 13), p4 := (6, 10), req := 1 }
  , { p1 := (1, 7), p2 := (1, 8), p3 := (1, 9), p4 := (1, 12), req := 1 }
  , { p1 := (0, 8), p2 := (0, 12), p3 := (0, 8), p4 := (0, 8), req := 1 }
  , { p1 := (1, 7), p2 := (1, 8), p3 := (1, 11), p4 := (1, 13), req := 1 }
  , { p1 := (0, 10), p2 := (6, 13), p3 := (0, 10), p4 := (0, 10), req := 1 }
  , { p1 := (0, 10), p2 := (4, 11), p3 := (0, 10), p4 := (0, 10), req := 1 }
  , { p1 := (0, 9), p2 := (1, 7), p3 := (4, 10), p4 := (4, 11), req := 2 }
  ]

private theorem boI5_certified : boSpecCertified boI5Spec boI5Steps boI5Quads = true := by decide

end CliqueCoverEngine

/-! ### Section 3: Soundness of the Cover Engine and Bitmask Correspondence -/

section CoverSoundness

private theorem boBit_eq_testBit (bits idx : ℕ) : boBit bits idx = bits.testBit idx := by
  apply Bool.eq_iff_iff.mpr
  rw [boBit, bne_iff_ne, ne_eq]
  refine ⟨fun h => by_contra fun hf => h (Nat.eq_of_testBit_eq fun r => ?_), fun ht h0 => by
    simpa [Nat.testBit_and, Nat.one_shiftLeft, ht] using congrArg (·.testBit idx) h0⟩
  simp only [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hr : idx = r <;> simp_all

private theorem checkAvailMs_sound (orig : List ℕ) (quads : List BOQuad)
    (bits need zeroUnion ms : ℕ) (hzu : (zeroUnion &&& ms) = 0) :
    ∀ k accMs : ℕ,
      (∀ r, accMs.testBit r = (decide (k ≤ r) && ms.testBit r)) →
      checkAvailMs orig quads bits need zeroUnion k accMs = true →
      ∃ q ∈ quads, need ≤ q.req ∧ boTupleHolds orig bits ms q = true := by
  intro k
  induction k with
  | zero =>
      intro accMs hacc hchk
      have heq : accMs = ms := Nat.eq_of_testBit_eq fun r => by simpa using hacc r
      simpa [heq, checkAvailMs, List.any_eq_true, Bool.and_eq_true] using hchk
  | succ k ih =>
      intro accMs hacc hchk
      dsimp only [checkAvailMs] at hchk
      by_cases hmk : ms.testBit k = true
      · have hzuk : (zeroUnion &&& (1 <<< k)) = 0 := Nat.eq_of_testBit_eq fun r => by
          have hz := congrArg (·.testBit k) hzu
          simp only [Nat.testBit_and, Nat.zero_testBit, hmk, Bool.and_true] at hz
          simp only [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow, Nat.zero_testBit]
          by_cases hr : k = r <;> simp_all
        simp only [hzuk, BEq.refl, ↓reduceIte, Bool.and_eq_true] at hchk
        refine ih (accMs ||| (1 <<< k)) (fun r => ?_) hchk.2
        simp only [Nat.testBit_or, hacc, Nat.one_shiftLeft, Nat.testBit_two_pow]
        grind
      · refine ih accMs (fun r => ?_) (by split_ifs at hchk <;> simp_all)
        grind

private theorem checkTree_sound (spec : BOSpec) (steps : List BOStep) (quads : List BOQuad)
    (hvalid : boValidSteps spec steps = true)
    (htree : checkTree spec.origSets quads spec.nVars steps 0 0 0 = true)
    (bits ms : ℕ) (hbits_lt : bits < 2 ^ spec.origSets.length) (hms_lt : ms < 2 ^ spec.nVars)
    (hmono : boMono spec.origSets bits = true) (hms : boMsConsistent spec.origSets bits ms = true)
    (hneg : specValInt spec bits < 0) :
    -6 ≤ specValInt spec bits ∧
      ∃ q ∈ quads, (if specValInt spec bits < -3 then 2 else 1) ≤ q.req ∧
        boTupleHolds spec.origSets bits ms q = true := by
  have hlt_bit {x k r : ℕ} (hx : x < 2 ^ k) (hr : k ≤ r) : x.testBit r = false :=
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hr))
  simp only [boValidSteps, boBit_eq_testBit, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range, List.contains_iff_mem, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true'] at hvalid
  obtain ⟨⟨hdedup, hcov⟩, hsteps⟩ := hvalid
  have hval0 : (steps.map fun s => if bits.testBit s.origIdx then s.weight else 0).sum =
      specValInt spec bits := by
    have hperm : List.Perm (List.range spec.origSets.length) (steps.map (·.origIdx)) :=
      (List.perm_ext_iff_of_nodup List.nodup_range (List.dedup_eq_self.mp hdedup)).mpr fun x =>
        ⟨fun hx => hcov x (List.mem_range.mp hx),
          fun hx => (List.mem_map.mp hx).elim fun s hs =>
            hs.2 ▸ List.mem_range.mpr (hsteps s hs.1).1.1.1.1⟩
    rw [specValInt, (hperm.map _).sum_eq, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun s hs => by simp [(hsteps s hs).1.2])
  suffices ∀ (rem : List BOStep) (origBits zeroUnion : ℕ) (val : ℤ),
      (∀ s ∈ rem, s ∈ steps) → (rem.map (·.origIdx)).Nodup →
      checkTree spec.origSets quads spec.nVars rem origBits zeroUnion val = true →
      (∀ r, origBits.testBit r = (bits.testBit r && !(rem.any fun s => s.origIdx == r))) →
      (zeroUnion &&& ms) = 0 →
      val + (rem.map fun s => if bits.testBit s.origIdx then s.weight else 0).sum =
        specValInt spec bits → _ by
    refine this steps 0 0 0 (fun _ h => h) (List.dedup_eq_self.mp hdedup) htree (fun r => ?_)
      (by simp) (by simpa using hval0)
    by_cases hr : r < spec.origSets.length
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (hcov r hr)
      simpa [Bool.and_eq_false_imp, List.any_eq_true] using fun _ => ⟨s, hs, rfl⟩
    · simp [hlt_bit hbits_lt (Nat.le_of_not_lt hr)]
  intro rem origBits zeroUnion val
  induction rem generalizing origBits zeroUnion val with
  | nil =>
      intro _ _ hchk hob hzu hval
      rw [show origBits = bits from Nat.eq_of_testBit_eq fun r => by simpa using hob r,
        show val = specValInt spec bits by simpa using hval] at hchk
      simp only [checkTree, hneg, ↓reduceIte] at hchk
      have h6 : ¬specValInt spec bits < -6 := fun h => by simp [h] at hchk
      exact ⟨by omega, checkAvailMs_sound _ _ _ _ _ _ hzu spec.nVars 0
        (fun r => by simpa [Bool.and_eq_false_imp] using hlt_bit hms_lt (r := r))
        (by simpa [h6] using hchk)⟩
  | cons s rest ih =>
      intro hmem hnd hchk hob hzu hval
      obtain ⟨⟨⟨⟨hs_idx, hs_bit⟩, hs_mask⟩, _⟩, hs_sub⟩ := hsteps s (hmem s List.mem_cons_self)
      rw [List.map_cons, List.nodup_cons] at hnd
      have hnot_rest : (rest.any fun t => t.origIdx == s.origIdx) = false :=
        List.any_eq_false.mpr fun t ht h => hnd.1 (List.mem_map.mpr ⟨t, ht, beq_iff_eq.mp h⟩)
      simp only [checkTree, Bool.and_eq_true, List.map_cons, List.sum_cons] at hchk hval
      by_cases hb : bits.testBit s.origIdx = true
      · refine ih (origBits ||| s.origBit) zeroUnion (val + s.weight)
          (fun t ht => hmem t (.tail _ ht)) hnd.2 hchk.2 (fun r => ?_) hzu (by grind)
        rw [Nat.testBit_or, hs_bit, Nat.one_shiftLeft, Nat.testBit_two_pow, hob r, List.any_cons]
        grind
      · have hpr : (origBits &&& s.subMask) = 0 := Nat.eq_of_testBit_eq fun r => by
          by_cases hr : r < spec.origSets.length
          · have hc := List.all_eq_true.mp (List.all_eq_true.mp hmono r (List.mem_range.mpr hr))
              s.origIdx (List.mem_range.mpr hs_idx)
            have hsub := hs_sub r hr
            simp only [Nat.testBit_and, Nat.zero_testBit, hob r, ← hs_mask] at hc ⊢
            grind
          · simp [hob r, hlt_bit hbits_lt (Nat.le_of_not_lt hr)]
        refine ih origBits (zeroUnion ||| s.setMask) val (fun t ht => hmem t (.tail _ ht))
          hnd.2 (by simpa [hpr] using hchk.1) (fun r => ?_)
          (by simp [Nat.and_or_distrib_right, hzu, show (s.setMask &&& ms) = 0 by
            simpa [hs_mask, hb] using
              List.all_eq_true.mp hms s.origIdx (List.mem_range.mpr hs_idx)])
          (by grind)
        rw [hob r, List.any_cons]
        grind

end CoverSoundness

/-! ### Section 4: Set Masks, Pair Sums, and Nonnegativity for Any Certified Spec -/

section SpecPullbackNonneg

/-- Bitmask recording which sets `vars r` contain `x`. -/
private def varMemMask {m k : ℕ} (vars : Fin k → Finset (Fin m)) (x : Fin m) : ℕ :=
  Nat.ofBits fun r => decide (x ∈ vars r)

private def evalMaskUnion {m k : ℕ} (vars : Fin k → Finset (Fin m)) (mask : ℕ) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin k)).biUnion fun r => if mask.testBit r.val then vars r else ∅

private theorem mem_evalMaskUnion_iff {m k : ℕ} (vars : Fin k → Finset (Fin m))
    (mask : ℕ) (x : Fin m) :
    x ∈ evalMaskUnion vars mask ↔ (mask &&& varMemMask vars x) ≠ 0 := by
  simp only [evalMaskUnion, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨r, hr⟩ h0 => ?_,
    fun hnz => by_contra fun hmem => hnz (Nat.eq_of_testBit_eq fun r => ?_)⟩
  · have := congrArg (·.testBit r.val) h0
    simp only [varMemMask, Nat.testBit_and, Nat.testBit_ofBits, Nat.zero_testBit, r.isLt,
      ↓reduceDIte] at this
    split_ifs at hr <;> simp_all
  · simp only [Nat.testBit_and, Nat.zero_testBit, varMemMask, Nat.testBit_ofBits]
    split_ifs with hr
    · have := not_exists.mp hmem ⟨r, hr⟩
      split_ifs at this <;> simp_all
    · exact Bool.and_false _

private def specExpr {m : ℕ} (spec : BOSpec) (vars : Fin spec.nVars → Finset (Fin m))
    (h : Finset (Fin m) → ℝ) : ℝ :=
  (spec.posSets.map fun mask => h (evalMaskUnion vars mask)).sum -
  (spec.negSets.map fun mask => h (evalMaskUnion vars mask)).sum

variable {n : ℕ}

private theorem specExpr_boVec3 (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) :
    specExpr spec vars (boVecLE 3 Γ) =
      3 * ∑ p ∈ pairsLE n, specExpr spec vars (pairBit p.1 p.2) +
        specExpr spec vars (deltaAccessVec Γ) := by
  have hlin (l : List ℕ) : (l.map fun m => boVecLE 3 Γ (evalMaskUnion vars m)).sum =
      3 * (∑ p ∈ pairsLE n, (l.map fun m => pairBit p.1 p.2 (evalMaskUnion vars m)).sum) +
        (l.map fun m => deltaAccessVec Γ (evalMaskUnion vars m)).sum := by
    induction l with
    | nil => simp
    | cons a ls ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, boVecLE, pairSumVecLE]
        ring
  simp only [specExpr, hlin, Finset.sum_sub_distrib]
  ring

private theorem specExpr_pairBit (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (i j : Fin n) :
    specExpr spec vars (pairBit i j) =
      (specPairInt spec (varMemMask vars i.castSucc) (varMemMask vars j.castSucc) : ℝ) := by
  have hmap (l : List ℕ) : (l.map fun m => pairBit i j (evalMaskUnion vars m)).sum =
      ((l.map fun s =>
        specPairBit (varMemMask vars i.castSucc) (varMemMask vars j.castSucc) s).sum : ℝ) := by
    rw [Int.cast_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
    simp only [Function.comp_apply, pairBit, specPairBit, mem_evalMaskUnion_iff, Bool.or_eq_true,
      bne_iff_ne]
    split_ifs <;> simp_all
  simp only [specExpr, specPairInt, hmap, Int.cast_sub]

open Classical in
private noncomputable def boVarsBits (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) : ℕ :=
  Nat.ofBits fun idx : Fin spec.origSets.length =>
    decide (secretIdx n ∈ evalMaskUnion vars spec.origSets[idx.val] ∨
      Γ.authorized (projPart (evalMaskUnion vars spec.origSets[idx.val])))

open Classical in
private theorem boVarsBits_test (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n))
    {idx : ℕ} (hidx : idx < spec.origSets.length) :
    (boVarsBits spec vars Γ).testBit idx =
      decide (secretIdx n ∈ evalMaskUnion vars (spec.origSets.getD idx 0) ∨
        Γ.authorized (projPart (evalMaskUnion vars (spec.origSets.getD idx 0)))) := by
  rw [boVarsBits, Nat.testBit_ofBits_lt _ idx hidx]
  simp [List.getElem?_eq_getElem hidx]

open Classical in
private theorem specExpr_deltaAccessVec (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) :
    specExpr spec vars (deltaAccessVec Γ) = (specValInt spec (boVarsBits spec vars Γ) : ℝ) := by
  have hrange (l : List ℕ) (f : ℕ → ℝ) :
      ((List.range l.length).map fun i => f (l.getD i 0)) = l.map f :=
    List.ext_getElem (by simp) fun i hi _ => by
      simp [List.getElem?_eq_getElem (by simpa using hi)]
  have hsub (l : List ℕ) (off : ℕ) (s : ℝ)
      (hl : ∀ t < l.length, spec.origSets.getD (off + t) 0 = l.getD t 0)
      (hb : off + l.length ≤ spec.origSets.length)
      (hs : ∀ t < l.length,
        ((if off + t < spec.negSets.length then (-1 : ℤ) else 1 : ℤ) : ℝ) = s) :
      s * (l.map fun m => deltaAccessVec Γ (evalMaskUnion vars m)).sum =
        ((List.range l.length).map fun t =>
          ((if (boVarsBits spec vars Γ).testBit (off + t) then
            if off + t < spec.negSets.length then (-1 : ℤ) else 1 else 0 : ℤ) : ℝ)).sum := by
    rw [← hrange l, ← List.sum_map_mul_left]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    rw [List.mem_range] at ht
    rw [boVarsBits_test spec vars Γ (by omega), hl t ht, deltaAccessVec, ← hs t ht]
    split_ifs <;> simp_all
  simp only [specValInt, BOSpec.origSets, List.length_append, List.range_add, List.map_append,
    List.sum_append, Int.cast_add, Int.cast_list_sum, List.map_map, Function.comp_def]
  have hneg := hsub spec.negSets 0 (-1)
    (fun t ht => by simp [BOSpec.origSets, List.getElem?_append_left ht])
    (by simp [BOSpec.origSets]) (fun t ht => by simp [ht])
  have hpos := hsub spec.posSets spec.negSets.length 1
    (fun t _ => by simp [BOSpec.origSets, List.getElem?_append_right (Nat.le_add_right _ t)])
    (by simp [BOSpec.origSets])
    (fun t _ => by simp [show ¬ spec.negSets.length + t < spec.negSets.length by omega])
  simp only [Nat.zero_add] at hneg
  rw [← hneg, ← hpos, specExpr]
  ring

open Classical in
private theorem boMono_boVarsBits (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) :
    boMono spec.origSets (boVarsBits spec vars Γ) = true := by
  simp only [boMono, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_imp, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_false']
  rintro i hi j hj ⟨hsubm, hbi⟩
  rw [boVarsBits_test spec vars Γ hi, decide_eq_true_eq] at hbi
  rw [boVarsBits_test spec vars Γ hj, decide_eq_true_eq]
  have hsubS : evalMaskUnion vars (spec.origSets.getD i 0) ⊆
      evalMaskUnion vars (spec.origSets.getD j 0) := fun x hx =>
    (mem_evalMaskUnion_iff vars _ x).mpr fun hz =>
      (mem_evalMaskUnion_iff vars _ x).mp hx (by rw [← hsubm, Nat.and_assoc, hz, Nat.and_zero])
  exact hbi.imp (hsubS ·) (Γ.mono (projPart_mono hsubS))

open Classical in
private theorem boMsConsistent_boVarsBits (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) :
    boMsConsistent spec.origSets (boVarsBits spec vars Γ)
      (varMemMask vars (secretIdx n)) = true := by
  simp only [boMsConsistent, List.all_eq_true, List.mem_range, Bool.not_eq_true',
    Bool.and_eq_false_imp, bne_iff_ne, Bool.not_eq_false']
  intro i hi hne
  rw [boVarsBits_test spec vars Γ hi, decide_eq_true_eq]
  exact Or.inl ((mem_evalMaskUnion_iff vars _ _).mpr hne)

private theorem specPairInt_nonneg_of_boPairsNonneg {spec : BOSpec}
    (hnonneg : boPairsNonneg spec = true) (vars : Fin spec.nVars → Finset (Fin (n + 1)))
    (a b : Fin n) :
    0 ≤ specPairInt spec (varMemMask vars a.castSucc) (varMemMask vars b.castSucc) := by
  simp only [boPairsNonneg, List.all_eq_true, List.mem_range, decide_eq_true_eq,
    Nat.shiftLeft_eq, one_mul] at hnonneg
  exact hnonneg _ (Nat.ofBits_lt_two_pow _) _ (Nat.ofBits_lt_two_pow _)

private theorem sum_uniqPairs4_le_pairsLE (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1)))
    (hnonneg : boPairsNonneg spec = true) (i1 i2 i3 i4 : Fin n) :
    (((uniqPairs4 (varMemMask vars i1.castSucc) (varMemMask vars i2.castSucc)
        (varMemMask vars i3.castSucc) (varMemMask vars i4.castSucc)).map
      fun p => specPairInt spec p.1 p.2).sum : ℝ) ≤
      ∑ p ∈ pairsLE n, specExpr spec vars (pairBit p.1 p.2) := by
  let m (a : Fin n) := varMemMask vars a.castSucc
  let fMap (p : Fin n × Fin n) := normPairNat (m p.1) (m p.2)
  have hpair_eq (p : Fin n × Fin n) :
      specPairInt spec (fMap p).1 (fMap p).2 = specPairInt spec (m p.1) (m p.2) := by
    dsimp only [fMap, normPairNat]
    split_ifs <;> simp only [specPairInt, specPairBit, Bool.or_comm]
  have hu_sub : (uniqPairs4 (m i1) (m i2) (m i3) (m i4)).toFinset ⊆ (pairsLE n).image fMap := by
    intro q hq
    have hml : [m i1, m i2, m i3, m i4] = ([i1, i2, i3, i4] : List (Fin n)).map m := rfl
    simp only [uniqPairs4, hml, List.mem_toFinset, List.mem_dedup, List.mem_flatMap,
      List.mem_map] at hq
    rcases hq with ⟨_, ⟨a, _, rfl⟩, _, ⟨b, _, rfl⟩, rfl⟩
    refine Finset.mem_image.mpr ⟨if a ≤ b then (a, b) else (b, a), ?_, ?_⟩
    · simp only [pairsLE, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with h <;> simp [h, le_of_not_ge]
    · dsimp only [fMap, normPairNat]
      split_ifs <;> grind
  have hnn_img : ∀ q ∈ (pairsLE n).image fMap, 0 ≤ specPairInt spec q.1 q.2 := fun _ hq => by
    rcases Finset.mem_image.mp hq with ⟨p, _, rfl⟩
    exact hpair_eq p ▸ specPairInt_nonneg_of_boPairsNonneg hnonneg vars p.1 p.2
  have hle_int : ((uniqPairs4 (m i1) (m i2) (m i3) (m i4)).map
      fun p => specPairInt spec p.1 p.2).sum ≤
      ∑ p ∈ pairsLE n, specPairInt spec (m p.1) (m p.2) :=
    (List.sum_toFinset _ (List.nodup_dedup _)).symm.trans_le <|
      (Finset.sum_le_sum_of_subset_of_nonneg hu_sub fun q hq _ => hnn_img q hq).trans <|
        (Finset.sum_image_le_of_nonneg hnn_img).trans_eq <|
          Finset.sum_congr rfl fun p _ => hpair_eq p
  simpa only [specExpr_pairBit, ← Int.cast_sum] using (Int.cast_le (R := ℝ)).mpr hle_int

open Classical in
private theorem boPair_witness (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n))
    {p : ℕ × ℕ} (hp : p.1 < spec.origSets.length ∧ p.2 < spec.origSets.length)
    (hok : ((boVarsBits spec vars Γ).testBit p.1 = true ∧
      (spec.origSets.getD p.1 0 &&& varMemMask vars (secretIdx n)) = 0) ∧
      (boVarsBits spec vars Γ).testBit p.2 = false) :
    ∃ i : Fin n, varMemMask vars i.castSucc ∈ boQuadCands spec p := by
  have h1 := decide_eq_true_eq.mp (boVarsBits_test spec vars Γ hp.1 ▸ hok.1.1)
  have h3 := decide_eq_false_iff_not.mp (boVarsBits_test spec vars Γ hp.2 ▸ hok.2)
  have ha1 := h1.resolve_left fun hs => (mem_evalMaskUnion_iff vars _ _).mp hs hok.1.2
  obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp fun hs => h3 (Or.inr (Γ.mono hs ha1))
  refine ⟨i, ?_⟩
  simp only [boQuadCands, List.mem_filter, List.mem_range, Nat.shiftLeft_eq, one_mul,
    Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  exact ⟨Nat.ofBits_lt_two_pow _, (mem_evalMaskUnion_iff vars _ _).mp ((mem_projPart _ i).mp hi1),
    not_ne_iff.mp fun hnz =>
      hi2 ((mem_projPart _ i).mpr ((mem_evalMaskUnion_iff vars _ _).mpr hnz))⟩

private theorem pairSumLE_ge_one_of_pos_int (spec : BOSpec)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (hnonneg : boPairsNonneg spec = true)
    (a b : Fin n)
    (hpos : 0 < specPairInt spec (varMemMask vars a.castSucc) (varMemMask vars b.castSucc)) :
    (1 : ℝ) ≤ ∑ p ∈ pairsLE n, specExpr spec vars (pairBit p.1 p.2) := by
  wlog hab : a ≤ b generalizing a b
  · exact this b a (by simpa only [specPairInt, specPairBit, Bool.or_comm] using hpos)
      (le_of_not_ge hab)
  have hge : (1 : ℝ) ≤ specExpr spec vars (pairBit a b) := by
    rw [specExpr_pairBit]
    exact_mod_cast (by omega : (1 : ℤ) ≤ _)
  exact hge.trans <|
    Finset.single_le_sum (f := fun q : Fin n × Fin n => specExpr spec vars (pairBit q.1 q.2))
    (fun q _ => by
      rw [specExpr_pairBit]
      exact_mod_cast specPairInt_nonneg_of_boPairsNonneg hnonneg vars q.1 q.2)
    (show (a, b) ∈ pairsLE n by simp [pairsLE, hab])

open Classical in
private theorem boQuad_witness_pairSumLE (spec : BOSpec) (quads : List BOQuad)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n))
    (hquads : boQuadsValid spec.origSets.length quads = true)
    (hnonneg : boPairsNonneg spec = true) (hpos : boQuadsPos spec quads = true)
    {q : BOQuad} (hq_mem : q ∈ quads)
    (hq_holds : boTupleHolds spec.origSets (boVarsBits spec vars Γ)
      (varMemMask vars (secretIdx n)) q = true) :
    (q.req : ℝ) ≤ ∑ p ∈ pairsLE n, specExpr spec vars (pairBit p.1 p.2) := by
  have hqv := List.all_eq_true.mp hquads q hq_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hqv
  obtain ⟨⟨⟨⟨hp1, hp2⟩, hp3⟩, hp4⟩, hreq⟩ := hqv
  simp only [boTupleHolds, boBit_eq_testBit, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hq_holds
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hq_holds
  obtain ⟨i1, hi1⟩ := boPair_witness spec vars Γ hp1 h1
  obtain ⟨i2, hi2⟩ := boPair_witness spec vars Γ hp2 h2
  obtain ⟨i3, hi3⟩ := boPair_witness spec vars Γ hp3 h3
  obtain ⟨i4, hi4⟩ := boPair_witness spec vars Γ hp4 h4
  have hqp := List.all_eq_true.mp hpos q hq_mem
  rcases hreq with hreq1 | hreq2
  · simp only [hreq1, Nat.cast_one]
    simp only [hreq1, BEq.refl, ↓reduceIte, List.all_eq_true] at hqp
    have hge := pairSumLE_ge_one_of_pos_int spec vars hnonneg
    have h12 := hqp _ hi1 _ hi2
    split_ifs at h12 with hp12
    · exact hge i1 i2 hp12
    · have h123 := List.all_eq_true.mp h12 _ hi3
      split_ifs at h123 with hp3
      · rcases (by simpa only [Bool.or_eq_true, decide_eq_true_eq] using hp3) with h | h <;>
          exact hge _ _ h
      · rcases (by simpa only [Bool.or_eq_true, decide_eq_true_eq] using
            List.all_eq_true.mp h123 _ hi4) with (h | h) | h <;> exact hge _ _ h
  · simp only [hreq2, Nat.cast_ofNat]
    simp only [hreq2, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
      decide_eq_true_eq] at hqp
    exact (show (2 : ℝ) ≤ _ by exact_mod_cast hqp _ hi1 _ hi2 _ hi3 _ hi4).trans
      (sum_uniqPairs4_le_pairsLE spec vars hnonneg i1 i2 i3 i4)

open Classical in
private theorem boVec3_specExpr_nonneg (spec : BOSpec) (steps : List BOStep)
    (quads : List BOQuad) (hcert : boSpecCertified spec steps quads = true)
    (vars : Fin spec.nVars → Finset (Fin (n + 1))) (Γ : AccessStructure (Fin n)) :
    0 ≤ specExpr spec vars (boVecLE 3 Γ) := by
  simp only [boSpecCertified, Bool.and_eq_true] at hcert
  rcases hcert with ⟨⟨⟨⟨hvalid, hqv⟩, hnn⟩, hqp⟩, htree⟩
  rw [specExpr_boVec3, specExpr_deltaAccessVec]
  have hW_nn : 0 ≤ ∑ p ∈ pairsLE n, specExpr spec vars (pairBit p.1 p.2) :=
    Finset.sum_nonneg fun p _ => by
      rw [specExpr_pairBit]
      exact_mod_cast specPairInt_nonneg_of_boPairsNonneg hnn vars p.1 p.2
  by_cases hneg : specValInt spec (boVarsBits spec vars Γ) < 0
  · obtain ⟨hge6, q, hq_mem, hreq, hq_holds⟩ := checkTree_sound spec steps quads hvalid htree
      (boVarsBits spec vars Γ) (varMemMask vars (secretIdx n))
      (Nat.ofBits_lt_two_pow _) (Nat.ofBits_lt_two_pow _) (boMono_boVarsBits spec vars Γ)
      (boMsConsistent_boVarsBits spec vars Γ) hneg
    have hW_req := boQuad_witness_pairSumLE spec quads vars Γ hqv hnn hqp hq_mem hq_holds
    split_ifs at hreq <;> cast_linarith
  · cast_linarith [show (0 : ℤ) ≤ specValInt spec (boVarsBits spec vars Γ) by omega]

end SpecPullbackNonneg

/-!
### Section 5: Public Bridges (`Ingleton`, `AlmostEntropicCone 4`, `Kinser I_5`, and Master Ceiling)
-/

section PublicBridges

private theorem evalMaskUnion_eq_biUnion {m k : ℕ} (vars : Fin k → Finset (Fin m)) (mask : ℕ) :
    evalMaskUnion vars mask =
      ((Finset.univ : Finset (Fin k)).filter fun r => mask.testBit r.val).biUnion vars := by
  ext x
  simp only [evalMaskUnion, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
  exact exists_congr fun r => by split_ifs with hb <;> simp [hb]

private theorem evalMaskUnion_eq_of_decide {m : ℕ} (f : Fin 5 → Finset (Fin m))
    (mask : ℕ) (S : Finset (Fin 5))
    (h : (Finset.univ.filter fun r : Fin 5 => mask.testBit r.val) = S := by decide) :
    evalMaskUnion f mask = S.biUnion f := by
  rw [evalMaskUnion_eq_biUnion, h]

private theorem kinserExpr_five_eq (h : Finset (Fin 5) → ℝ) :
    kinserExpr (by decide : 4 ≤ 5) h =
      h {0, 2} + h {0, 4} + h {1, 2} + ((h {1, 3} + h {2, 3}) + (h {1, 4} + h {3, 4})) -
      (h {0, 1} + h {0, 2, 4} + h {2} + ((h {3} + h {1, 2, 3}) + (h {4} + h {1, 3, 4}))) := by
  dsimp only [kinserExpr]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

private theorem specExpr_boI5_eq_kinserExpr {m : ℕ} (f : Fin 5 → Finset (Fin m))
    (h : Finset (Fin m) → ℝ) :
    specExpr boI5Spec f h = kinserExpr (by decide : 4 ≤ 5) (fun S => h (S.biUnion f)) := by
  rw [kinserExpr_five_eq]
  simp only [specExpr, boI5Spec, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [evalMaskUnion_eq_of_decide f 3 {0, 1}, evalMaskUnion_eq_of_decide f 21 {0, 2, 4},
    evalMaskUnion_eq_of_decide f 4 {2}, evalMaskUnion_eq_of_decide f 8 {3},
    evalMaskUnion_eq_of_decide f 14 {1, 2, 3}, evalMaskUnion_eq_of_decide f 16 {4},
    evalMaskUnion_eq_of_decide f 26 {1, 3, 4}, evalMaskUnion_eq_of_decide f 5 {0, 2},
    evalMaskUnion_eq_of_decide f 17 {0, 4}, evalMaskUnion_eq_of_decide f 6 {1, 2},
    evalMaskUnion_eq_of_decide f 10 {1, 3}, evalMaskUnion_eq_of_decide f 12 {2, 3},
    evalMaskUnion_eq_of_decide f 18 {1, 4}, evalMaskUnion_eq_of_decide f 24 {3, 4}]
  ring

variable {n : ℕ}

/-- Every `5`-subset `biUnion` pullback of `boVecLE 3 Γ` satisfies Kinser's $5$-subspace rank
inequality `0 ≤ kinserExpr (by decide : 4 ≤ 5)` ([Kinser2011], Theorem 1, eq. (2), p. 2). -/
theorem boVec3_kinserExpr_five_nonneg (Γ : AccessStructure (Fin n))
    (f : Fin 5 → Finset (Fin (n + 1))) :
    0 ≤ kinserExpr (by decide : 4 ≤ 5) (fun S => boVecLE 3 Γ (S.biUnion f)) := by
  rw [← specExpr_boI5_eq_kinserExpr f (boVecLE 3 Γ)]
  exact boVec3_specExpr_nonneg boI5Spec boI5Steps boI5Quads boI5_certified f Γ

/-- For every `n`, every monotone `Γ : AccessStructure (Fin n)`, and every four subsets
`A B C D ⊆ Fin (n + 1)`, `boVecLE 3 Γ` satisfies Ingleton's inequality `0 ≤ ingletonExpr`
(obtained by specializing `boVec3_kinserExpr_five_nonneg` at `![A, B, C, D, D]`). -/
theorem boVec3_ingleton_nonneg (Γ : AccessStructure (Fin n))
    (A B C D : Finset (Fin (n + 1))) :
    0 ≤ ingletonExpr (boVecLE 3 Γ) C D A B := by
  convert boVec3_kinserExpr_five_nonneg Γ ![A, B, C, D, D] using 1
  rw [kinserExpr_five_eq]
  simp only [ingletonExpr, vecCondMutualInfo, vecMutualInfo, Finset.biUnion_insert,
    Finset.singleton_biUnion, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Finset.union_self, Finset.union_assoc]
  rw [Finset.union_comm C A, Finset.union_comm D A, Finset.union_comm C B,
    Finset.union_comm D B, Finset.union_left_comm C A D, Finset.union_left_comm C B D]
  ring

/-- Every `4`-subset `biUnion` pullback of `boVecLE 3 Γ` lies in `SubspaceRankCone 4` whenever
`¬ Γ.authorized ∅` (via `subspaceRankCone_four_eq_ingletonCone`). -/
theorem boVec3_pullback4_mem_subspaceRankCone {Γ : AccessStructure (Fin n)}
    (hempty : ¬ Γ.authorized ∅) (f : Fin 4 → Finset (Fin (n + 1))) :
    (fun S : Finset (Fin 4) => boVecLE 3 Γ (S.biUnion f)) ∈ SubspaceRankCone 4 := by
  rw [subspaceRankCone_four_eq_ingletonCone]
  refine ⟨(boVecLE_isSecretSharingPolymatroid (by norm_num) hempty).isPolymatroid.comp_biUnion f,
    fun A B C D => ?_⟩
  simpa only [ingletonExpr, vecCondMutualInfo, vecMutualInfo, Finset.union_biUnion] using
    boVec3_ingleton_nonneg Γ (A.biUnion f) (B.biUnion f) (C.biUnion f) (D.biUnion f)

/-- **Universal Linear Ceiling against `4`-Variable Non-Shannon Inequalities and `Kinser_5`:**
For every `n ≥ 1` and every monotone access structure `Γ : AccessStructure (Fin n)` with
`¬ Γ.authorized ∅`, `h := boVecLE 3 Γ` realizes `Γ` with linear share ratio
`shareRatio hn h ≤ 3 * n + 1` (`1 / (3 * n + 1) ≤ infoRate hn h`, note `3 * n + 1 ≤ 4 * n` for
all `n ≥ 1`), such that:
1. every `4`-subset `biUnion` pullback lies in `SubspaceRankCone 4 ⊆ AlmostEntropicCone 4`, hence
   obeys every linear inequality valid on `AlmostEntropicCone 4` as well as Ingleton
   ([Ingleton1971]), Zhang–Yeung ([ZhangYeung1998]), and Matúš's infinite families ([Matus2007]);
2. every `5`-subset `biUnion` pullback obeys Kinser's $5$-subspace rank inequality `kinserExpr`
   ([Kinser2011]).
See [BeimelOrlov2011] and [Csirmaz1997] for the surrounding $O(n)$ non-Shannon barrier context. -/
theorem beimel_orlov_linear_ceiling (hn : 0 < n) {Γ : AccessStructure (Fin n)}
    (hempty : ¬ Γ.authorized ∅) :
    ∃ h : Finset (Fin (n + 1)) → ℝ,
      IsSecretSharingPolymatroid Γ h ∧
      shareRatio hn h ≤ 3 * (n : ℝ) + 1 ∧
      (1 : ℝ) / (3 * (n : ℝ) + 1) ≤ infoRate hn h ∧
      (∀ f : Fin 4 → Finset (Fin (n + 1)),
        (fun S : Finset (Fin 4) => h (S.biUnion f)) ∈ SubspaceRankCone 4 ∧
          (fun S : Finset (Fin 4) => h (S.biUnion f)) ∈ AlmostEntropicCone 4) ∧
      (∀ (c : Finset (Fin 4) → ℝ),
        (∀ g ∈ AlmostEntropicCone 4, 0 ≤ ∑ S : Finset (Fin 4), c S * g S) →
        ∀ f : Fin 4 → Finset (Fin (n + 1)),
          0 ≤ ∑ S : Finset (Fin 4), c S * h (S.biUnion f)) ∧
      (∀ A B C D : Finset (Fin (n + 1)),
        0 ≤ ingletonExpr h C D A B ∧
        0 ≤ zhangYeungExpr h A B C D ∧
        ∀ s : ℕ, 0 ≤ matusFirstExpr s h A B C D ∧ 0 ≤ matusSecondExpr s h A B C D) ∧
      (∀ f : Fin 5 → Finset (Fin (n + 1)),
        0 ≤ kinserExpr (by decide : 4 ≤ 5) (fun S => h (S.biUnion f))) := by
  have hsr := boVecLE_shareRatio_le hn (by norm_num : (0 : ℝ) < 3) Γ
  have h4 := boVec3_pullback4_mem_subspaceRankCone hempty
  refine ⟨boVecLE 3 Γ, boVecLE_isSecretSharingPolymatroid (by norm_num) hempty, hsr.1, hsr.2,
    fun f => ⟨h4 f, subspaceRankCone_subset_almostEntropic (h4 f)⟩,
    fun _ hc f => hc _ (subspaceRankCone_subset_almostEntropic (h4 f)),
    fun A B C D => ?_, boVec3_kinserExpr_five_nonneg Γ⟩
  have hf := subspaceRankCone_subset_almostEntropic (h4 ![A, B, C, D])
  refine ⟨boVec3_ingleton_nonneg Γ A B C D,
    by simpa only [zhangYeungExpr, ingletonExpr, vecCondMutualInfo, vecMutualInfo,
      Finset.union_biUnion, Finset.singleton_biUnion, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] using zhangYeung_ineq_almostEntropic hf {0} {1} {2} {3},
    fun s =>
      ⟨by simpa only [matusFirstExpr, ingletonExpr, vecCondMutualInfo, vecMutualInfo,
          Finset.union_biUnion, Finset.singleton_biUnion, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] using matusFirst_ineq_almostEntropic s hf {0} {1} {2} {3},
       by simpa only [matusSecondExpr, ingletonExpr, vecCondMutualInfo, vecMutualInfo,
          Finset.union_biUnion, Finset.singleton_biUnion, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val] using matusSecond_ineq_almostEntropic s hf {0} {1} {2} {3}⟩⟩

end PublicBridges

end Cslib.Crypto.Protocols.SecretSharing
