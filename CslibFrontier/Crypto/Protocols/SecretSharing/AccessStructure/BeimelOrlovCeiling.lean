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
  have hsplit : boVecLE c Γ = boVec c Γ + c • diagSum n := funext fun S => by
    simp only [boVecLE, boVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pairSumVecLE_eq_add_diag]
    ring
  refine ⟨hsplit ▸ hss0.isPolymatroid.add (hdp.smul (by linarith)),
    boVecLE_secret c Γ ▸ zero_lt_one,
    fun X hX => by simp only [hsplit, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      diagSum_union_secret, hss0.reconstruct X hX],
    fun X hX => by
      simp only [hsplit, Pi.add_apply, Pi.smul_apply, smul_eq_mul, diagSum_union_secret,
        diagSum_secret, hss0.secrecy X hX]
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
    nlinarith [hsr_eq, single_le_maxShare hn (boVecLE c Γ) ⟨0, hn⟩, hsing ⟨0, hn⟩,
      (deltaAccessVec_bounds Γ {(⟨0, hn⟩ : Fin n).castSucc}).1, (Nat.cast_pos.mpr hn : (0 : ℝ) < n)]
  exact ⟨hsr, by simpa [infoRate_eq_inv_shareRatio, one_div] using
    (inv_le_inv₀ (by positivity) hsr_pos).mpr hsr⟩

end DiagonalPairSum

/-! ### Section 2: Finite Clique-Cover Engine for Kinser `I_5` -/

section CliqueCoverEngine

private def boI5Mask : ℕ → ℕ
  | 0 => 26 | 1 => 14 | 2 => 21 | 3 => 24 | 4 => 18 | 5 => 12 | 6 => 10
  | 7 => 6  | 8 => 17 | 9 => 5  | 10 => 3 | 11 => 16 | 12 => 8 | 13 => 4 | _ => 0

private def boI5W : ℕ → ℤ
  | 3 | 4 | 5 | 6 | 7 | 8 | 9 => 1
  | 0 | 1 | 2 | 10 | 11 | 12 | 13 => -1
  | _ => 0

private def boI5Sub : ℕ → ℕ
  | 0 => 6232 | 1 => 12512 | 2 => 11008 | 3 => 6144 | 4 => 2048 | 5 => 12288
  | 6 => 4096 | 7 => 8192  | 8 => 2048  | 9 => 8192 | _ => 0

private def boI5Quads : List (ℕ × List (Fin 14 × Fin 14)) :=
  [ (1, [(1, 7), (1, 6), (1, 5)])
  , (1, [(1, 6), (1, 5), (0, 6)])
  , (1, [(1, 7), (1, 5), (1, 4), (1, 3)])
  , (1, [(2, 5), (2, 3), (1, 5)])
  , (1, [(1, 6), (0, 6), (0, 3)])
  , (1, [(10, 9), (10, 7)])
  , (1, [(0, 6), (0, 4), (0, 3)])
  , (1, [(2, 9), (2, 8), (2, 7), (2, 4)])
  , (1, [(10, 8), (10, 4)])
  , (1, [(2, 9), (2, 8), (2, 5), (2, 3)])
  , (1, [(10, 6), (0, 3)])
  , (1, [(10, 6), (1, 5)])
  , (2, [(10, 7), (2, 9), (1, 6), (1, 5)]) ]

private def specPairBit (m1 m2 s : ℕ) : ℤ :=
  if (s &&& m1) != 0 || (s &&& m2) != 0 then 1 else 0

private def specPairInt (m1 m2 : ℕ) : ℤ :=
  ((List.range 14).map fun k => boI5W k * specPairBit m1 m2 (boI5Mask k)).sum

private def specValInt (bits : ℕ) : ℤ :=
  ((List.range 14).map fun k => if bits.testBit k then boI5W k else 0).sum

private def boTupleHolds (bits ms : ℕ) (ps : List (Fin 14 × Fin 14)) : Bool :=
  ps.all fun p => bits.testBit p.1.val && ((boI5Mask p.1.val &&& ms) == 0) && !bits.testBit p.2.val

private def checkAvailMs (bits need zeroUnion : ℕ) : ℕ → ℕ → Bool
  | 0, accMs => boI5Quads.any fun q => need ≤ q.1 && boTupleHolds bits accMs q.2
  | k + 1, accMs =>
    ((zeroUnion &&& (1 <<< k)) != 0 ||
        checkAvailMs bits need zeroUnion k (accMs ||| (1 <<< k))) &&
      checkAvailMs bits need zeroUnion k accMs

private def checkTree : ℕ → ℕ → ℕ → ℤ → Bool
  | 0, origBits, zeroUnion, val =>
    if val < 0 then
      decide (-6 ≤ val) && checkAvailMs origBits (if val < -3 then 2 else 1) zeroUnion 5 0
    else true
  | k + 1, origBits, zeroUnion, val =>
    ((origBits &&& boI5Sub k) != 0 || checkTree k origBits (zeroUnion ||| boI5Mask k) val) &&
      checkTree k (origBits ||| (1 <<< k)) zeroUnion (val + boI5W k)

private def normPairNat (a b : ℕ) : ℕ × ℕ := if a ≤ b then (a, b) else (b, a)

private def boQuadCands (p : Fin 14 × Fin 14) : List ℕ :=
  (List.range 32).filter fun m =>
    (boI5Mask p.1.val &&& m) != 0 && (boI5Mask p.2.val &&& m) == 0

private def checkQuadCands (req : ℕ) : List (Fin 14 × Fin 14) → List ℕ → Bool
  | [], ms => req == 2 && ms.any fun x => ms.any fun y => 0 < specPairInt x y &&
      ms.any fun u => ms.any fun v => normPairNat u v != normPairNat x y && 0 < specPairInt u v
  | p :: rest, ms => (boQuadCands p).all fun m =>
      (req == 1 && (m :: ms).any fun m' => 0 < specPairInt m' m) ||
        checkQuadCands req rest (m :: ms)

private theorem boI5_sub_valid :
    ∀ k r : Fin 14, (boI5Sub k.val).testBit r.val = true →
      (boI5Mask r.val &&& boI5Mask k.val) = boI5Mask r.val := by decide

private theorem boI5_pairs_nonneg :
    ∀ m1 m2 : Fin (2 ^ 5), 0 ≤ specPairInt m1.val m2.val := by decide

private theorem boI5_quads_pos :
    boI5Quads.all (fun q => checkQuadCands q.1 q.2 []) = true := by decide

private theorem boI5_tree : checkTree 14 0 0 0 = true := by decide

end CliqueCoverEngine

/-! ### Section 3: Soundness of the Cover Engine and Bitmask Correspondence -/

section CoverSoundness

private theorem shift_step_eq (x k : ℕ) :
    (if x.testBit k then (x >>> (k + 1) <<< (k + 1)) ||| (1 <<< k) else x >>> (k + 1) <<< (k + 1)) =
      x >>> k <<< k :=
  Nat.eq_of_testBit_eq fun r => by split_ifs <;> grind [Nat.one_shiftLeft]

private theorem checkAvailMs_sound (bits need zeroUnion ms : ℕ) (hms_lt : ms < 2 ^ 5)
    (hzu : (zeroUnion &&& ms) = 0) (hchk : checkAvailMs bits need zeroUnion 5 0 = true) :
    ∃ q ∈ boI5Quads, need ≤ q.1 ∧ boTupleHolds bits ms q.2 = true := by
  suffices ∀ k : ℕ, checkAvailMs bits need zeroUnion k (ms >>> k <<< k) = true → _ from
    this 5 (by rwa [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hms_lt, Nat.zero_shiftLeft])
  intro k
  induction k with
  | zero => simp [checkAvailMs, List.any_eq_true, Bool.and_eq_true]
  | succ k ih =>
    intro h
    simp only [checkAvailMs, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne] at h
    by_cases hmk : ms.testBit k = true
    · exact ih ((by simpa [hmk] using shift_step_eq ms k) ▸ h.1.resolve_left (not_not.mpr <|
        Nat.eq_of_testBit_eq fun r => by
          have := congrArg (·.testBit k) hzu
          grind [Nat.one_shiftLeft]))
    · exact ih ((by simpa [hmk] using shift_step_eq ms k) ▸ h.2)

private theorem checkTree_sound (bits ms : ℕ) (hbits_lt : bits < 2 ^ 14) (hms_lt : ms < 2 ^ 5)
    (hmono : ∀ i j : Fin 14, (boI5Mask i.val &&& boI5Mask j.val) = boI5Mask i.val →
      bits.testBit i.val = true → bits.testBit j.val = true)
    (hms : ∀ i : Fin 14, (boI5Mask i.val &&& ms) ≠ 0 → bits.testBit i.val = true)
    (hneg : specValInt bits < 0) :
    -6 ≤ specValInt bits ∧
      ∃ q ∈ boI5Quads, (if specValInt bits < -3 then 2 else 1) ≤ q.1 ∧
        boTupleHolds bits ms q.2 = true := by
  suffices ∀ (k : ℕ) (hk : k ≤ 14) (zeroUnion : ℕ) (val : ℤ),
      checkTree k (bits >>> k <<< k) zeroUnion val = true → (zeroUnion &&& ms) = 0 →
      val + ((List.range k).map fun r => if bits.testBit r then boI5W r else 0).sum =
        specValInt bits → _ by
    have h0 : bits >>> 14 <<< 14 = 0 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hbits_lt, Nat.zero_shiftLeft]
    exact this 14 le_rfl 0 0 (h0.symm ▸ boI5_tree) (by simp) (by simp [specValInt])
  intro k
  induction k with
  | zero =>
    intro _ zeroUnion val hchk hzu hval
    rw [show val = specValInt bits by simpa using hval] at hchk
    simp only [Nat.shiftRight_zero, Nat.shiftLeft_zero, checkTree, hneg, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq] at hchk
    exact ⟨hchk.1, checkAvailMs_sound bits _ zeroUnion ms hms_lt hzu hchk.2⟩
  | succ k ih =>
    intro hk zeroUnion val hchk hzu hval
    simp only [checkTree, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, List.range_succ,
      List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hchk hval
    by_cases hb : bits.testBit k = true
    · simp only [hb, ↓reduceIte] at hval
      exact ih (by omega) zeroUnion (val + boI5W k)
        ((by simpa [hb] using shift_step_eq bits k) ▸ hchk.2) hzu (by omega)
    · have hpr : ((bits >>> (k + 1) <<< (k + 1)) &&& boI5Sub k) = 0 :=
        Nat.eq_of_testBit_eq fun r => (Nat.zero_testBit r).symm ▸ Bool.eq_false_iff.mpr fun h => by
          simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
            Bool.and_eq_true, decide_eq_true_eq] at h
          rw [Nat.add_sub_of_le h.1.1] at h
          have hr : r < 14 := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
            ((Nat.ge_two_pow_of_testBit h.1.2).trans_lt hbits_lt)
          exact hb (hmono ⟨r, hr⟩ ⟨k, by omega⟩ (boI5_sub_valid ⟨k, by omega⟩ ⟨r, hr⟩ h.2) h.1.2)
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at hval
      exact ih (by omega) (zeroUnion ||| boI5Mask k) val
        ((by simpa [hb] using shift_step_eq bits k) ▸ hchk.1.resolve_left (not_not.mpr hpr))
        (by simp [Nat.and_or_distrib_right, hzu, not_ne_iff.mp fun h => hb (hms ⟨k, by omega⟩ h)])
        (by omega)

end CoverSoundness

/-! ### Section 4: Set Masks, Pair Sums, and Nonnegativity for `I_5` -/

section SpecPullbackNonneg

/-- Bitmask recording which sets `vars r` contain `x`. -/
private def varMemMask {m : ℕ} (vars : Fin 5 → Finset (Fin m)) (x : Fin m) : ℕ :=
  Nat.ofBits fun r => decide (x ∈ vars r)

private def evalMaskUnion {m : ℕ} (vars : Fin 5 → Finset (Fin m)) (mask : ℕ) : Finset (Fin m) :=
  ((Finset.univ : Finset (Fin 5)).filter fun r => mask.testBit r.val).biUnion vars

private theorem mem_evalMaskUnion_iff {m : ℕ} (vars : Fin 5 → Finset (Fin m))
    (mask : ℕ) (x : Fin m) :
    x ∈ evalMaskUnion vars mask ↔ (mask &&& varMemMask vars x) ≠ 0 := by
  have hne (k : ℕ) : k ≠ 0 ↔ ∃ r, k.testBit r = true := by
    rw [ne_eq, ← not_forall_not]
    exact not_congr
      ⟨fun h r => by simp [h], fun h => Nat.eq_of_testBit_eq fun r => by simpa using h r⟩
  rw [hne]
  simp only [evalMaskUnion, varMemMask, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
    true_and, Nat.testBit_and, Nat.testBit_ofBits, Bool.and_eq_true]
  exact ⟨fun ⟨r, h1, h2⟩ => ⟨r.val, h1, by simp [r.isLt, h2]⟩,
    fun ⟨r, h1, h2⟩ => by
      split_ifs at h2 with hr
      exact ⟨⟨r, hr⟩, h1, decide_eq_true_eq.mp h2⟩⟩

private def specExpr {m : ℕ} (vars : Fin 5 → Finset (Fin m)) (h : Finset (Fin m) → ℝ) : ℝ :=
  ∑ k : Fin 14, (boI5W k.val : ℝ) * h (evalMaskUnion vars (boI5Mask k.val))

private theorem fin_sum_eq_range (k : ℕ) (f : ℕ → ℤ) :
    ∑ i : Fin k, (f i.val : ℝ) = (((List.range k).map f).sum : ℝ) := by
  rw [Int.cast_list_sum, List.map_map, ← Fin.sum_ofFn]
  exact congrArg List.sum (List.ext_getElem (by simp) (by simp))

variable {n : ℕ}

private theorem specExpr_boVec3 (vars : Fin 5 → Finset (Fin (n + 1)))
    (Γ : AccessStructure (Fin n)) :
    specExpr vars (boVecLE 3 Γ) =
      3 * ∑ p ∈ pairsLE n, specExpr vars (pairBit p.1 p.2) + specExpr vars (deltaAccessVec Γ) := by
  simp only [specExpr, boVecLE, pairSumVecLE, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

private theorem specExpr_pairBit (vars : Fin 5 → Finset (Fin (n + 1))) (i j : Fin n) :
    specExpr vars (pairBit i j) =
      (specPairInt (varMemMask vars i.castSucc) (varMemMask vars j.castSucc) : ℝ) := by
  rw [specExpr, specPairInt, ← fin_sum_eq_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Int.cast_mul, pairBit, specPairBit, mem_evalMaskUnion_iff, Bool.or_eq_true, bne_iff_ne]
  split_ifs <;> simp_all

open Classical in
private noncomputable def boVarsBits (vars : Fin 5 → Finset (Fin (n + 1)))
    (Γ : AccessStructure (Fin n)) : ℕ :=
  Nat.ofBits fun idx : Fin 14 =>
    decide (secretIdx n ∈ evalMaskUnion vars (boI5Mask idx.val) ∨
      Γ.authorized (projPart (evalMaskUnion vars (boI5Mask idx.val))))

open Classical in
private theorem specExpr_deltaAccessVec (vars : Fin 5 → Finset (Fin (n + 1)))
    (Γ : AccessStructure (Fin n)) :
    specExpr vars (deltaAccessVec Γ) = (specValInt (boVarsBits vars Γ) : ℝ) := by
  rw [specExpr, specValInt, ← fin_sum_eq_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [boVarsBits, Nat.testBit_ofBits_lt _ k.val k.isLt, deltaAccessVec]
  split_ifs <;> simp_all

private theorem specPairInt_comm (a b : ℕ) : specPairInt a b = specPairInt b a := by
  simp only [specPairInt, specPairBit, Bool.or_comm]

private theorem normPairNat_comm (a b : ℕ) : normPairNat a b = normPairNat b a := by
  unfold normPairNat
  split_ifs <;> grind

private theorem specExpr_pairBit_nonneg (vars : Fin 5 → Finset (Fin (n + 1))) (a b : Fin n) :
    0 ≤ specExpr vars (pairBit a b) := by
  rw [specExpr_pairBit]
  exact_mod_cast boI5_pairs_nonneg ⟨varMemMask vars a.castSucc, Nat.ofBits_lt_two_pow _⟩
    ⟨varMemMask vars b.castSucc, Nat.ofBits_lt_two_pow _⟩

private theorem pos_pair_witness (vars : Fin 5 → Finset (Fin (n + 1))) (a b : Fin n)
    (hpos : 0 < specPairInt (varMemMask vars a.castSucc) (varMemMask vars b.castSucc)) :
    ∃ p ∈ pairsLE n, (1 : ℝ) ≤ specExpr vars (pairBit p.1 p.2) ∧
      normPairNat (varMemMask vars p.1.castSucc) (varMemMask vars p.2.castSucc) =
        normPairNat (varMemMask vars a.castSucc) (varMemMask vars b.castSucc) :=
  (le_total a b).elim
    (fun h => ⟨(a, b), by simp [pairsLE, h],
      specExpr_pairBit vars a b ▸ by exact_mod_cast Int.add_one_le_iff.mpr hpos, rfl⟩)
    (fun h => ⟨(b, a), by simp [pairsLE, h],
      specExpr_pairBit vars b a ▸ specPairInt_comm _ _ ▸
        by exact_mod_cast Int.add_one_le_iff.mpr hpos, normPairNat_comm _ _⟩)

private theorem one_pos_pair_le_sum (vars : Fin 5 → Finset (Fin (n + 1))) (a b : Fin n)
    (hpos : 0 < specPairInt (varMemMask vars a.castSucc) (varMemMask vars b.castSucc)) :
    ((1 : ℕ) : ℝ) ≤ ∑ p ∈ pairsLE n, specExpr vars (pairBit p.1 p.2) := by
  obtain ⟨q, hq, hge, _⟩ := pos_pair_witness vars a b hpos
  exact (Nat.cast_one (R := ℝ) ▸ hge).trans <|
    Finset.single_le_sum (f := fun r : Fin n × Fin n => specExpr vars (pairBit r.1 r.2))
      (fun r _ => specExpr_pairBit_nonneg vars r.1 r.2) hq

private theorem two_pos_pairs_le_sum (vars : Fin 5 → Finset (Fin (n + 1))) (req : ℕ)
    (js : List (Fin n))
    (hchk : checkQuadCands req [] (js.map fun a => varMemMask vars a.castSucc) = true) :
    (req : ℝ) ≤ ∑ p ∈ pairsLE n, specExpr vars (pairBit p.1 p.2) := by
  simp only [checkQuadCands, Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_map,
    bne_iff_ne, decide_eq_true_eq] at hchk
  obtain ⟨rfl, _, ⟨x, _, rfl⟩, _, ⟨y, _, rfl⟩, h1, _, ⟨u, _, rfl⟩, _, ⟨v, _, rfl⟩, hn, h2⟩ := hchk
  obtain ⟨p1, hp1, hge1, hn1⟩ := pos_pair_witness vars x y h1
  obtain ⟨p2, hp2, hge2, hn2⟩ := pos_pair_witness vars u v h2
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (s := {p1, p2}) (t := pairsLE n)
    (Finset.insert_subset hp1 (Finset.singleton_subset_iff.mpr hp2))
    fun p _ _ => specExpr_pairBit_nonneg vars p.1 p.2
  rw [Finset.sum_pair (fun h : p1 = p2 => hn (hn2.symm.trans (h ▸ hn1)))] at hsum
  linarith [show ((2 : ℕ) : ℝ) = 2 from Nat.cast_ofNat]

open Classical in
private theorem boTupleStep_witness (vars : Fin 5 → Finset (Fin (n + 1)))
    (Γ : AccessStructure (Fin n)) (p : Fin 14 × Fin 14)
    (h1 : (boVarsBits vars Γ).testBit p.1.val = true)
    (h0 : (boI5Mask p.1.val &&& varMemMask vars (secretIdx n)) = 0)
    (h2 : (boVarsBits vars Γ).testBit p.2.val = false) :
    ∃ i : Fin n, varMemMask vars i.castSucc ∈ boQuadCands p := by
  simp only [boVarsBits, Nat.testBit_ofBits_lt _ p.1.val p.1.isLt,
    Nat.testBit_ofBits_lt _ p.2.val p.2.isLt, decide_eq_true_eq,
    decide_eq_false_iff_not] at h1 h2
  obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp fun hs =>
    h2 <| Or.inr <| Γ.mono hs (h1.resolve_left fun h => (mem_evalMaskUnion_iff vars _ _).mp h h0)
  refine ⟨i, ?_⟩
  simp only [boQuadCands, List.mem_filter, List.mem_range, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  exact ⟨Nat.ofBits_lt_two_pow _,
    (mem_evalMaskUnion_iff vars _ _).mp ((mem_projPart _ i).mp hi1),
    not_ne_iff.mp fun h => hi2 ((mem_projPart _ i).mpr ((mem_evalMaskUnion_iff vars _ _).mpr h))⟩

open Classical in
private theorem checkQuadCands_sound (vars : Fin 5 → Finset (Fin (n + 1)))
    (Γ : AccessStructure (Fin n)) (req : ℕ) :
    ∀ (ps : List (Fin 14 × Fin 14)) (js : List (Fin n)),
      boTupleHolds (boVarsBits vars Γ) (varMemMask vars (secretIdx n)) ps = true →
      checkQuadCands req ps (js.map fun a => varMemMask vars a.castSucc) = true →
      (req : ℝ) ≤ ∑ p ∈ pairsLE n, specExpr vars (pairBit p.1 p.2)
  | [], js, _, hchk => two_pos_pairs_le_sum vars req js hchk
  | p :: rest, js, hholds, hchk => by
    simp only [boTupleHolds, List.all_cons, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at hholds
    obtain ⟨i, hi⟩ := boTupleStep_witness vars Γ p hholds.1.1.1 hholds.1.1.2 hholds.1.2
    rcases Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp hchk _ hi) with hshort | hrec
    · simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true, List.mem_cons, List.mem_map,
        decide_eq_true_eq] at hshort
      obtain ⟨rfl, _, rfl | ⟨j, _, rfl⟩, hpos⟩ := hshort
      · exact one_pos_pair_le_sum vars i i hpos
      · exact one_pos_pair_le_sum vars j i hpos
    · exact checkQuadCands_sound vars Γ req rest (i :: js) hholds.2 hrec

end SpecPullbackNonneg

/-!
### Section 5: Public Bridges (`Ingleton`, `AlmostEntropicCone 4`, `Kinser I_5`, and Master Ceiling)
-/

section PublicBridges

private theorem kinserExpr_five_eq (h : Finset (Fin 5) → ℝ) :
    kinserExpr (by decide : 4 ≤ 5) h =
      h {0, 2} + h {0, 4} + h {1, 2} + ((h {1, 3} + h {2, 3}) + (h {1, 4} + h {3, 4})) -
      (h {0, 1} + h {0, 2, 4} + h {2} + ((h {3} + h {1, 2, 3}) + (h {4} + h {1, 3, 4}))) := by
  dsimp only [kinserExpr]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  rfl

private theorem specExpr_boI5_eq_kinserExpr {m : ℕ} (f : Fin 5 → Finset (Fin m))
    (h : Finset (Fin m) → ℝ) :
    specExpr f h = kinserExpr (by decide : 4 ≤ 5) (fun S => h (S.biUnion f)) := by
  have heval (mask : ℕ) (S : Finset (Fin 5))
      (hm : (Finset.univ.filter fun r : Fin 5 => mask.testBit r.val) = S := by decide) :
      evalMaskUnion f mask = S.biUnion f := congrArg (·.biUnion f) hm
  rw [kinserExpr_five_eq, specExpr, ← Fin.sum_ofFn,
    show (List.ofFn fun k : Fin 14 => (boI5W k.val : ℝ) * h (evalMaskUnion f (boI5Mask k.val))) =
      ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13] : List ℕ).map
        (fun k => (boI5W k : ℝ) * h (evalMaskUnion f (boI5Mask k))) from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, boI5W, boI5Mask,
    Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, add_zero]
  rw [heval 3 {0, 1}, heval 21 {0, 2, 4}, heval 4 {2}, heval 8 {3}, heval 14 {1, 2, 3},
    heval 16 {4}, heval 26 {1, 3, 4}, heval 5 {0, 2}, heval 17 {0, 4}, heval 6 {1, 2},
    heval 10 {1, 3}, heval 12 {2, 3}, heval 18 {1, 4}, heval 24 {3, 4}]
  ring

variable {n : ℕ}

/-- Every `5`-subset `biUnion` pullback of `boVecLE 3 Γ` satisfies Kinser's $5$-subspace rank
inequality `0 ≤ kinserExpr (by decide : 4 ≤ 5)` ([Kinser2011], Theorem 1, eq. (2), p. 2). -/
theorem boVec3_kinserExpr_five_nonneg (Γ : AccessStructure (Fin n))
    (f : Fin 5 → Finset (Fin (n + 1))) :
    0 ≤ kinserExpr (by decide : 4 ≤ 5) (fun S => boVecLE 3 Γ (S.biUnion f)) := by
  classical
  rw [← specExpr_boI5_eq_kinserExpr f (boVecLE 3 Γ), specExpr_boVec3, specExpr_deltaAccessVec]
  by_cases hneg : specValInt (boVarsBits f Γ) < 0
  · have hmono (i j : Fin 14) (hsub : (boI5Mask i.val &&& boI5Mask j.val) = boI5Mask i.val)
        (hbi : (boVarsBits f Γ).testBit i.val = true) : (boVarsBits f Γ).testBit j.val = true := by
      have hsubS : evalMaskUnion f (boI5Mask i.val) ⊆ evalMaskUnion f (boI5Mask j.val) :=
        fun x hx => (mem_evalMaskUnion_iff f _ x).mpr fun hz =>
          (mem_evalMaskUnion_iff f _ x).mp hx (by rw [← hsub, Nat.and_assoc, hz, Nat.and_zero])
      simp only [boVarsBits, Nat.testBit_ofBits_lt _ _ (Fin.isLt _), decide_eq_true_eq] at hbi ⊢
      exact hbi.imp (hsubS ·) (Γ.mono (projPart_mono hsubS))
    have hms (i : Fin 14) (hne : (boI5Mask i.val &&& varMemMask f (secretIdx n)) ≠ 0) :
        (boVarsBits f Γ).testBit i.val = true := by
      simp only [boVarsBits, Nat.testBit_ofBits_lt _ i.val i.isLt, decide_eq_true_eq]
      exact Or.inl ((mem_evalMaskUnion_iff f _ _).mpr hne)
    obtain ⟨hge6, q, hq_mem, hreq, hq_holds⟩ := checkTree_sound (boVarsBits f Γ)
      (varMemMask f (secretIdx n)) (Nat.ofBits_lt_two_pow _) (Nat.ofBits_lt_two_pow _)
      hmono hms hneg
    have hW_req := checkQuadCands_sound f Γ q.1 q.2 [] hq_holds
      (List.all_eq_true.mp boI5_quads_pos q hq_mem)
    split_ifs at hreq <;> cast_linarith
  · cast_linarith [Finset.sum_nonneg (s := pairsLE n) fun p _ => specExpr_pairBit_nonneg f p.1 p.2,
      show (0 : ℤ) ≤ specValInt (boVarsBits f Γ) by omega]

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
  have hzy := zhangYeung_ineq_almostEntropic hf {0} {1} {2} {3}
  have hm1 s := matusFirst_ineq_almostEntropic s hf {0} {1} {2} {3}
  have hm2 s := matusSecond_ineq_almostEntropic s hf {0} {1} {2} {3}
  simp only [zhangYeungExpr, matusFirstExpr, matusSecondExpr, ingletonExpr, vecCondMutualInfo,
    vecMutualInfo, Finset.union_biUnion, Finset.singleton_biUnion, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at hzy hm1 hm2
  exact ⟨boVec3_ingleton_nonneg Γ A B C D, hzy, fun s => ⟨hm1 s, hm2 s⟩⟩

end PublicBridges

end Cslib.Crypto.Protocols.SecretSharing
