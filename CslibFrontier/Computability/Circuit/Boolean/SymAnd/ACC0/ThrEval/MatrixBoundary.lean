/-
Copyright (c) 2026 Olivia Daniels, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SymAnd.ACC0.ThrEval.BetaScan
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.RectMatMul
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.List.OfFn
import CslibFrontier.Foundations.Data.List.SumIndicator
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Data.Nat.Radix
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# Stages 2–3 and brute-force fallback: bulk matrix product, boundary pass, and exact correctness

Pure executable pipelines and exact correctness proofs for Stage 2 (bulk `(0, 1)` matrices `P`,
`Q` multiplied via `Turing.MultiTapeTM.rectMatMul`), Stage 3 (boundary-bucket candidate pass and
radix-histogram correction), full fast assembly (`fastEval`), and the brute-force streaming
fallback (`bruteEval`).

## Main definitions

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.matPOf`, `.matQOf`, `.matMulInputOf`, `.bulkCountsOf`:
  Stage 2 rectangular matrix multiplication bulk counts.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.bndCandsOf`, `.bndHitsOf`, `.boundaryCountsOf`,
  `.fastEval`: Stage 3 boundary correction and full fast evaluator.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.bruteEval`: streaming brute-force fallback evaluator.

## Main results

* `Cslib.Circuits.Boolean.SymAnd.ThrEval.buildP_spec`, `.buildQ_spec`: exact entry specifications
  of `matPOf` and `matQOf`.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.fastEval_eq_countList`: exact agreement of `fastEval`
  with `SymAndThrInstance.countList` on valid instances.
* `Cslib.Circuits.Boolean.SymAnd.ThrEval.bruteEval_eq_countList`: unconditional exact agreement of
  `bruteEval` with `SymAndThrInstance.countList`.
-/

public section

namespace Cslib.Circuits.Boolean.SymAnd.ThrEval

open Finset Cslib.BitString Cslib.Circuits.Boolean Turing.MultiTapeTM

/-! #### Stage 2: Bulk rectangular matrix multiplication (`P`, `Q`, `rectMatMul`) -/

/-- Assemble the flat `dIn × N₁` `{0, 1}` matrix `Q` by checking `checkTupleGe`. -/
@[expose] def buildQ (p : EvalParams) (colMeta : List (ℕ × ℕ)) (betaVecs : List (List ℕ)) :
    List ℤ :=
  let idxs := List.range (p.dIn * p.N₁)
  let cmFor := idxs.map fun idx => colMeta.getD (idx / p.N₁) (0, 0)
  let bvFor := (List.zipWith (fun cm idx => cm.1 * p.N₂ + idx % p.N₁) cmFor idxs).map fun i =>
    betaVecs.getD i []
  List.zipWith (fun ((_, σ), idx) βs =>
    if idx % p.N₁ < p.N₂ && checkTupleGe p.B σ βs then (1 : ℤ) else 0)
    (List.zipWith Prod.mk cmFor idxs) bvFor

/-- Restrict the `N₁ × N₁` product `P * Q` to columns `b < N₂` as natural counts. -/
@[expose] def buildBulkCounts (p : EvalParams) (bulkMat : List ℤ) : List ℕ :=
  ((List.zipWith Prod.mk bulkMat (List.range (p.N₁ * p.N₁))).filter
    fun q => decide (q.2 % p.N₁ < p.N₂)).map fun q => q.1.toNat

/-- Flat `N₁ × dIn` bulk left matrix `P` for `x`, assembled via `gatherByKey`. -/
@[expose] def matPOf (x : SymAndThrInstance) : List ℤ :=
  let p := evalParamsOf x
  let offs := gateOffsetsFrom p.B 0 0 x.gates
  let idxs := List.range (p.N₁ * p.M)
  let offFor := idxs.map fun idx => offs.getD (idx % p.M) (0, 0)
  let entries := List.zipWith (fun idx (bktVec, (_, off)) =>
      ((idx / p.M) * p.dIn + off + Nat.ofDigits p.B bktVec, (1 : ℤ)))
    idxs (List.zipWith Prod.mk (bktVecTableOf x) offFor)
  gatherByKey (p.N₁ * p.dIn).size (0 : ℤ) entries (List.range (p.N₁ * p.dIn))

/-- Flat `dIn × N₁` bulk right matrix `Q` for `x`. -/
@[expose] def matQOf (x : SymAndThrInstance) : List ℤ :=
  let p := evalParamsOf x
  buildQ p (buildColMeta p.dIn (gateOffsetsFrom p.B 0 0 x.gates)) (betaVecTableOf x)

/-- Pack `(N₁, dIn, matPOf x, matQOf x)` as a `RectMatMulInput`. -/
@[expose] def matMulInputOf (x : SymAndThrInstance) : RectMatMulInput :=
  ⟨(evalParamsOf x).N₁, (evalParamsOf x).dIn, matPOf x, matQOf x⟩

/-- Length-`2 ^ x.n` list of bulk satisfied-AND counts computed via `rectMatMul`. -/
@[expose] def bulkCountsOf (x : SymAndThrInstance) : List ℕ :=
  buildBulkCounts (evalParamsOf x) (rectMatMul (matMulInputOf x))

private def bktAlphaVec (x : SymAndThrInstance) (a j : ℕ) : List ℕ :=
  (List.range (x.gates.getD j []).length).map fun r =>
    bktOfA (evalParamsOf x) (ltfMetaFrom 0 x.gates) (gateLtfOff x.gates j + r) a

private theorem bktAlphaVec_lt (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {a j : ℕ} (ha : a < (evalParamsOf x).N₁) (hj : j < x.gates.length) :
    Nat.ofDigits (evalParamsOf x).B (bktAlphaVec x a j) <
      (evalParamsOf x).B ^ x.gates[j].length := by
  have hmlen : (ltfMetaFrom 0 x.gates).length = (evalParamsOf x).lTot :=
    (length_ltfMetaFrom 0 x.gates).trans (evalParams_lTot x).symm
  have hlen : (bktAlphaVec x a j).length = x.gates[j].length := by simp [bktAlphaVec, hj]
  rw [← hlen]
  refine Nat.ofDigits_lt_base_pow_length_of_pos _ fun u hu => ?_
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
  obtain ⟨ht, _⟩ := ltfMetaFrom_fwd x.gates 0 j hj r (by simpa [hj] using List.mem_range.mp hr)
  exact Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸
    lt_of_lt_of_le (posOfA_lt x hvalid (hmlen ▸ ht) ha) (evalParams_N1_le_B_mul_bucketSz x))

private def buildPKeyOf (x : SymAndThrInstance) (idx : ℕ) : ℕ :=
  let p := evalParamsOf x
  (idx / p.M) * p.dIn + colOff p.B x.gates (idx % p.M) +
    Nat.ofDigits p.B (bktAlphaVec x (idx / p.M) (idx % p.M))

private theorem buildP_key_iff (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {a j σ : ℕ} (_ha : a < (evalParamsOf x).N₁) (hj : j < x.gates.length)
    (hσ : σ < (evalParamsOf x).B ^ x.gates[j].length) (idx : ℕ)
    (hidx : idx < (evalParamsOf x).N₁ * (evalParamsOf x).M) :
    buildPKeyOf x idx = a * (evalParamsOf x).dIn + (colOff (evalParamsOf x).B x.gates j + σ) ↔
    idx = a * (evalParamsOf x).M + j ∧ Nat.ofDigits (evalParamsOf x).B (bktAlphaVec x a j) = σ := by
  let p := evalParamsOf x
  have hjm : j < p.M := (evalParams_M x).symm ▸ hj
  have ha' : idx / p.M < p.N₁ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hj' : idx % p.M < x.gates.length := (evalParams_M x) ▸ Nat.mod_lt idx (Nat.zero_lt_of_lt hjm)
  dsimp only [buildPKeyOf]
  rw [Nat.add_assoc]
  refine ⟨fun heq => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨ha_eq, hd_eq⟩ := Nat.mul_add_inj_right
      (colOff_add_lt_innerDim (evalParams_B_pos x) x.gates hj' (bktAlphaVec_lt x hvalid ha' hj'))
      (colOff_add_lt_innerDim (evalParams_B_pos x) x.gates hj hσ) heq
    dsimp only [p] at *
    have hj_eq : idx % (evalParamsOf x).M = j := le_antisymm
      (Nat.not_lt.mp fun h => by
        have := colOff_succ (evalParamsOf x).B x.gates hj
        have := colOff_mono (evalParamsOf x).B x.gates
          (show j + 1 ≤ idx % (evalParamsOf x).M by omega)
        omega)
      (Nat.not_lt.mp fun h => by
        have := colOff_succ (evalParamsOf x).B x.gates hj'
        have := colOff_mono (evalParamsOf x).B x.gates
          (show idx % (evalParamsOf x).M + 1 ≤ j by omega)
        have := bktAlphaVec_lt x hvalid ha' hj'
        omega)
    exact ⟨by rw [← Nat.div_add_mod' idx (evalParamsOf x).M, ha_eq, hj_eq],
      by rw [ha_eq, hj_eq] at hd_eq; omega⟩
  · subst h1
    rw [Nat.mul_add_div_of_lt _ hjm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjm, h2]

private theorem buildP_eq_find (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let p := evalParamsOf x
    (((List.range (p.N₁ * p.M)).map fun idx => (buildPKeyOf x idx, (1 : ℤ))).map Prod.fst).Nodup ∧
    matPOf x = (List.range (p.N₁ * p.dIn)).map fun q =>
      (((List.range (p.N₁ * p.M)).map fun idx => (buildPKeyOf x idx, (1 : ℤ))).find?
        fun e => e.1 == q).elim 0 Prod.snd := by
  intro p
  have hdiv {i} (hi : i < p.N₁ * p.M) : i / p.M < p.N₁ ∧ i % p.M < x.gates.length :=
    ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]),
      (evalParams_M x) ▸ Nat.mod_lt i (Nat.pos_of_ne_zero fun h0 => by simp [h0] at hi)⟩
  have hnodup :
      (((List.range (p.N₁ * p.M)).map fun idx => (buildPKeyOf x idx, (1 : ℤ))).map
        Prod.fst).Nodup := by
    rw [List.map_map, List.nodup_map_iff_inj_on List.nodup_range]
    intro i₁ hi₁ i₂ hi₂ heq
    obtain ⟨ha₂, hj₂⟩ := hdiv (List.mem_range.mp hi₂)
    have h := (buildP_key_iff x hvalid ha₂ hj₂ (bktAlphaVec_lt x hvalid ha₂ hj₂) i₁
      (List.mem_range.mp hi₁)).mp
      (by simpa only [Function.comp_apply, buildPKeyOf, Nat.add_assoc] using heq)
    rw [h.1, Nat.div_add_mod']
  have hent_eq : List.zipWith (fun idx (bktVec, (_, off)) =>
        ((idx / p.M) * p.dIn + off + Nat.ofDigits p.B bktVec, (1 : ℤ)))
      (List.range (p.N₁ * p.M))
      (List.zipWith Prod.mk (bktVecTableOf x)
        ((List.range (p.N₁ * p.M)).map fun idx =>
          (gateOffsetsFrom p.B 0 0 x.gates).getD (idx % p.M) (0, 0))) =
      (List.range (p.N₁ * p.M)).map fun idx => (buildPKeyOf x idx, (1 : ℤ)) := by
    have hbktv' : bktVecTableOf x = (List.range (p.N₁ * p.M)).map fun g =>
        bktAlphaVec x (g / p.M) (g % p.M) := buildBktVecTable_spec x hvalid
    refine List.ext_getElem (by simp [hbktv']) fun idx _ h2 => ?_
    have hjm := (hdiv (by simpa using h2)).2
    simp [hbktv', gateOffsetsFrom_spec, hjm, buildPKeyOf, p]
  refine ⟨hnodup, ?_⟩
  dsimp only [matPOf]
  rw [hent_eq]
  refine gatherByKey_eq _ _ _ _ hnodup (fun e he => ?_)
    (fun q hq => lt_of_lt_of_le (List.mem_range.mp hq) (Nat.lt_size_self _).le)
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp he
  obtain ⟨ha, hj⟩ := hdiv (List.mem_range.mp hidx)
  have hd : colOff p.B x.gates (idx % p.M) +
      Nat.ofDigits p.B (bktAlphaVec x (idx / p.M) (idx % p.M)) < p.dIn :=
    colOff_add_lt_innerDim (evalParams_B_pos x) x.gates hj (bktAlphaVec_lt x hvalid ha hj)
  exact lt_of_lt_of_le (show buildPKeyOf x idx < p.N₁ * p.dIn by
    dsimp only [buildPKeyOf, p] at ha hd ⊢; nlinarith) (Nat.lt_size_self _).le

theorem buildP_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    (matPOf x).length = p.N₁ * p.dIn ∧
    ∀ a (_ha : a < p.N₁) j (hj : j < x.gates.length) σ (_hσ : σ < p.B ^ x.gates[j].length),
      let d := colOff p.B x.gates j + σ
      let αvec := (List.range x.gates[j].length).map fun r =>
        bktOfA p ltfs (gateLtfOff x.gates j + r) a
      (matPOf x).getD (a * p.dIn + d) 0 = if Nat.ofDigits p.B αvec = σ then 1 else 0 := by
  intro p ltfs
  obtain ⟨hnodup, hP_eq⟩ := buildP_eq_find x hvalid
  refine ⟨by rw [hP_eq]; simp [p], fun a ha j hj σ hσ => ?_⟩
  intro d αvec
  have hd_lt : d < p.dIn := colOff_add_lt_innerDim (evalParams_B_pos x) x.gates hj hσ
  have hq_lt : a * p.dIn + d < p.N₁ * p.dIn := by nlinarith
  have hidx_lt : a * p.M + j < p.N₁ * p.M := by rw [evalParams_M x]; nlinarith
  have hα_eq : bktAlphaVec x a j = αvec := by
    simp only [bktAlphaVec, αvec, List.getD_eq_getElem _ _ hj, p, ltfs]
  rw [hP_eq, List.getD_eq_getElem _ _ (by simp [p, hq_lt]), List.getElem_map, List.getElem_range]
  by_cases hmatch : Nat.ofDigits p.B αvec = σ
  · have hmem : (a * p.dIn + d, (1 : ℤ)) ∈
        (List.range (p.N₁ * p.M)).map fun idx => (buildPKeyOf x idx, (1 : ℤ)) :=
      List.mem_map.mpr ⟨a * p.M + j, List.mem_range.mpr hidx_lt, by
        rw [(buildP_key_iff x hvalid ha hj hσ _ hidx_lt).mpr ⟨rfl, hα_eq ▸ hmatch⟩]⟩
    have hfind := List.find?_eq_some_of_nodup_map (f := Prod.fst) hnodup hmem
    simp only [beq_eq_decide] at hfind ⊢
    simp [hfind, hmatch]
  · rw [List.find?_eq_none.mpr fun e he => by
      obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp he
      simp only [beq_iff_eq]
      exact fun h => hmatch (hα_eq ▸
        ((buildP_key_iff x hvalid ha hj hσ idx (List.mem_range.mp hidx)).mp h).2)]
    simp [hmatch]

private theorem colMeta_getD_eq {B : ℕ} (hB : 0 < B) (gates : List (List IntLTFCode))
    {j σ : ℕ} (hj : j < gates.length) (hσ : σ < B ^ gates[j].length) :
    (buildColMeta (innerDim B gates) (gateOffsetsFrom B 0 0 gates)).getD
        (colOff B gates j + σ) (0, 0) = (j, σ) := by
  rw [buildColMeta_spec hB gates]
  induction gates generalizing j with
  | nil => simp at hj
  | cons g rest ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    cases j with
    | zero =>
      rw [show colOff B (g :: rest) 0 = 0 by simp [colOff], zero_add,
        List.getD_append _ _ _ _ (by simpa using hσ),
        List.getD_eq_getElem _ _ (by simpa using hσ)]
      simp
    | succ j =>
      rw [show colOff B (g :: rest) (j + 1) = B ^ g.length + colOff B rest j by simp [colOff],
        Nat.add_assoc, List.getD_append_right _ _ _ _ (by simp)]
      simp only [List.length_map, List.length_range, List.getD_cons_zero, Nat.add_sub_cancel_left]
      have htail : ((List.range rest.length).flatMap fun i =>
          (List.range (B ^ ((g :: rest).getD (i + 1) []).length)).map (i + 1, ·)) =
          ((List.range rest.length).flatMap fun i =>
            (List.range (B ^ (rest.getD i []).length)).map (i, ·)).map fun p => (p.1 + 1, p.2) := by
        rw [List.map_flatMap]
        exact List.flatMap_congr fun i _ => by simp [List.map_map, Function.comp_def]
      have hlen : ((List.range rest.length).flatMap fun i =>
          (List.range (B ^ (rest.getD i []).length)).map (i, ·)).length = innerDim B rest := by
        simpa [List.length_flatMap] using
          (congrArg List.length (range_innerDim_eq_flatMap B rest)).symm
      have hd_lt := colOff_add_lt_innerDim hB rest (Nat.lt_of_succ_lt_succ hj) hσ
      rw [htail, List.getD_eq_getElem _ _ (by rw [List.length_map, hlen]; exact hd_lt),
        List.getElem_map, ← List.getD_eq_getElem _ _ (hlen.symm ▸ hd_lt),
        ih (Nat.lt_of_succ_lt_succ hj) hσ]

theorem buildQ_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    (matQOf x).length = p.dIn * p.N₁ ∧
    ∀ j (hj : j < x.gates.length) σ (_hσ : σ < p.B ^ x.gates[j].length) b (_hb : b < p.N₂),
      let d := colOff p.B x.gates j + σ
      let βvec := (List.range x.gates[j].length).map fun r =>
        betaSpec p ltfs (gateLtfOff x.gates j + r) b
      (matQOf x).getD (d * p.N₁ + b) 0 = if checkTupleGe p.B σ βvec then 1 else 0 := by
  intro p ltfs
  refine ⟨by simp [matQOf, buildQ, p], fun j hj σ hσ b hb => ?_⟩
  intro d βvec
  have hd_lt : d < p.dIn := colOff_add_lt_innerDim (evalParams_B_pos x) x.gates hj hσ
  have hb1 : b < p.N₁ := lt_of_lt_of_le hb (evalParams_N2_le_N1 x)
  have hidx_lt : d * p.N₁ + b < p.dIn * p.N₁ := by nlinarith
  have hbv : (betaVecTableOf x).getD (j * p.N₂ + b) [] = βvec := by
    rw [buildBetaVecTable_spec x hvalid,
      List.getD_eq_getElem _ _
        (by simp only [List.length_map, List.length_range, evalParams_M x]; nlinarith),
      List.getElem_map, List.getElem_range, Nat.mul_add_div_of_lt _ hb,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb, List.getD_eq_getElem _ _ hj]
  dsimp only [matQOf, buildQ, p] at hb hb1 hidx_lt hbv ⊢
  rw [List.getD_eq_getElem _ _ (by simp [hidx_lt])]
  simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
  rw [Nat.mul_add_div_of_lt _ hb1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb1,
    show (buildColMeta (evalParamsOf x).dIn
        (gateOffsetsFrom (evalParamsOf x).B 0 0 x.gates)).getD d (0, 0) =
      (j, σ) from colMeta_getD_eq (evalParams_B_pos x) x.gates hj hσ, hbv]
  simp only [hb, decide_true, Bool.true_and]

private theorem bulkCountsOf_eq_map (x : SymAndThrInstance) :
    bulkCountsOf x = (List.range ((evalParamsOf x).N₁ * (evalParamsOf x).N₂)).map fun k =>
      ((rectMatMul (matMulInputOf x)).getD
        ((k / (evalParamsOf x).N₂) * (evalParamsOf x).N₁ + k % (evalParamsOf x).N₂) 0).toNat := by
  let p := evalParamsOf x
  let inp := matMulInputOf x
  have hN2_le : p.N₂ ≤ p.N₁ := evalParams_N2_le_N1 x
  have hrm_len : (rectMatMul inp).length = p.N₁ * p.N₁ := length_rectMatMul inp
  let f1 (a b : ℕ) : ℤ × ℕ := ((rectMatMul inp).getD (a * p.N₁ + b) 0, a * p.N₁ + b)
  let f2 (a b : ℕ) : ℕ := ((rectMatMul inp).getD (a * p.N₁ + b) 0).toNat
  have hzip : List.zipWith Prod.mk (rectMatMul inp) (List.range (p.N₁ * p.N₁)) =
      (List.range (p.N₁ * p.N₁)).map fun idx => f1 (idx / p.N₁) (idx % p.N₁) :=
    List.ext_getElem (by simp [hrm_len]) fun idx _ h2 => by
      have hi : idx < (rectMatMul inp).length := hrm_len.symm ▸ by simpa using h2
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range, f1, Nat.div_add_mod',
        List.getD_eq_getElem (rectMatMul inp) 0 hi]
  change (((List.zipWith Prod.mk (rectMatMul inp) (List.range (p.N₁ * p.N₁))).filter
    fun q => decide (q.2 % p.N₁ < p.N₂)).map fun q => q.1.toNat) =
    (List.range (p.N₁ * p.N₂)).map fun k => f2 (k / p.N₂) (k % p.N₂)
  rw [hzip, map_range_mul_eq_flatMap p.N₁ p.N₁ f1, map_range_mul_eq_flatMap p.N₁ p.N₂ f2,
    List.filter_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun a _ => ?_
  rw [List.filter_map, List.map_map]
  have hfilt : (List.range p.N₁).filter (fun b => decide ((a * p.N₁ + b) % p.N₁ < p.N₂)) =
      List.range p.N₂ := by
    conv_lhs => arg 2; rw [show p.N₁ = p.N₂ + (p.N₁ - p.N₂) by omega]
    rw [List.range_add, List.filter_append,
      List.filter_eq_self.mpr fun b hb => by
        have := List.mem_range.mp hb
        simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : b < p.N₁), this],
      List.filter_eq_nil_iff.mpr fun b hb => by
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hb
        have := List.mem_range.mp hd
        simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega : p.N₂ + d < p.N₁)],
      List.append_nil]
  simp only [Function.comp_def, f1, f2, hfilt]

private theorem matPQ_gate_sum_eq (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {a b j : ℕ} (ha : a < (evalParamsOf x).N₁) (hb : b < (evalParamsOf x).N₂)
    (hj : j < x.gates.length) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    let inp := matMulInputOf x
    (((List.range (p.B ^ (x.gates.getD j []).length)).map (colOff p.B x.gates j + ·)).map
      fun d => inp.A.getD (a * p.dIn + d) 0 * inp.B.getD (d * p.N₁ + b) 0).sum =
    ↑((decide (∀ r : Fin x.gates[j].length,
      betaSpec p ltfs (gateLtfOff x.gates j + r.val) b ≤
        bktOfA p ltfs (gateLtfOff x.gates j + r.val) a)).toNat) := by
  intro p ltfs inp
  have hmlen : ltfs.length = p.lTot :=
    (length_ltfMetaFrom 0 x.gates).trans (evalParams_lTot x).symm
  obtain ⟨_, hP⟩ := buildP_spec x hvalid
  obtain ⟨_, hQ⟩ := buildQ_spec x hvalid
  rw [List.getD_eq_getElem _ _ hj, List.map_map]
  set αvec := (List.range x.gates[j].length).map fun r => bktOfA p ltfs (gateLtfOff x.gates j + r) a
  set βvec := (List.range x.gates[j].length).map fun r =>
    betaSpec p ltfs (gateLtfOff x.gates j + r) b
  have hα_lt : ∀ d ∈ αvec, d < p.B := fun d hd => by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hd
    obtain ⟨ht, _⟩ := ltfMetaFrom_fwd x.gates 0 j hj r (List.mem_range.mp hr)
    exact Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸
      lt_of_lt_of_le (posOfA_lt x hvalid (hmlen ▸ ht) ha) (evalParams_N1_le_B_mul_bucketSz x))
  rw [List.map_congr_left (g := fun σ => if σ = Nat.ofDigits p.B αvec then
      (if checkTupleGe p.B (Nat.ofDigits p.B αvec) βvec then (1 : ℤ) else 0) else 0) fun σ hσ => by
      dsimp only [Function.comp_apply, inp, matMulInputOf, p, ltfs]
      rw [hP a ha j hj σ (List.mem_range.mp hσ), hQ j hj σ (List.mem_range.mp hσ) b hb]
      by_cases heq : σ = Nat.ofDigits p.B αvec
      · simp [αvec, βvec, p, ltfs, heq]
      · simp [αvec, p, ltfs, heq, Ne.symm heq],
    List.sum_map_range_ite_eq,
    ite_eq_left (by simpa [αvec] using Nat.ofDigits_lt_base_pow_length_of_pos _ hα_lt),
    show checkTupleGe p.B (Nat.ofDigits p.B αvec) βvec =
      decide (∀ r : Fin x.gates[j].length,
        betaSpec p ltfs (gateLtfOff x.gates j + r.val) b ≤
          bktOfA p ltfs (gateLtfOff x.gates j + r.val) a) from Bool.eq_iff_iff.mpr <| by
      rw [checkTupleGe_ofDigits_iff (evalParams_B_pos x) (by simp [αvec, βvec]) hα_lt,
        decide_eq_true_eq]
      exact ⟨fun h r => by simpa [αvec, βvec] using h r.val (by simp [αvec]),
        fun h r hr => by simpa [αvec, βvec] using h ⟨r, by simpa [αvec] using hr⟩⟩]
  split_ifs with h <;> simp [h]

private theorem buildBulkCounts_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    (bulkCountsOf x).length = 2 ^ x.n ∧
    ∀ a (_ha : a < p.N₁) b (_hb : b < p.N₂),
      ∃ hk : a * p.N₂ + b < (bulkCountsOf x).length,
        (bulkCountsOf x)[a * p.N₂ + b]'hk =
          ∑ j : Fin x.gates.length,
            (decide (∀ r : Fin x.gates[j.val].length,
              betaSpec p ltfs (gateLtfOff x.gates j.val + r.val) b ≤
                bktOfA p ltfs (gateLtfOff x.gates j.val + r.val) a)).toNat := by
  intro p ltfs
  let inp := matMulInputOf x
  have hbulk_eq := bulkCountsOf_eq_map x
  refine ⟨by rw [hbulk_eq, List.length_map, List.length_range, evalParams_N1_mul_N2 x],
    fun a ha b hb => ?_⟩
  have hk : a * p.N₂ + b < (bulkCountsOf x).length := by
    rw [hbulk_eq, List.length_map, List.length_range]
    nlinarith
  refine ⟨hk, ?_⟩
  have hrm_get : (rectMatMul inp).getD (a * p.N₁ + b) 0 =
      ((List.range p.dIn).map fun d =>
        inp.A.getD (a * p.dIn + d) 0 * inp.B.getD (d * p.N₁ + b) 0).sum := by
    rw [List.getD_eq_getElem?_getD,
      show (rectMatMul inp)[a * p.N₁ + b]? = (rectMatMul inp)[(⟨a, ha⟩ : Fin inp.N).val * inp.N +
        (⟨b, lt_of_lt_of_le hb (evalParams_N2_le_N1 x)⟩ : Fin inp.N).val]? from rfl,
      rectMatMul_eq_mul inp ⟨a, ha⟩ ⟨b, lt_of_lt_of_le hb (evalParams_N2_le_N1 x)⟩,
      Option.getD_some]
    exact (List.sum_map_range p.dIn fun d =>
      inp.A.getD (a * p.dIn + d) 0 * inp.B.getD (d * p.N₁ + b) 0).symm
  have hlist_sum : ((List.range p.dIn).map fun d =>
      inp.A.getD (a * p.dIn + d) 0 * inp.B.getD (d * p.N₁ + b) 0).sum =
      ↑(∑ j : Fin x.gates.length,
        (decide (∀ r : Fin x.gates[j.val].length,
          betaSpec p ltfs (gateLtfOff x.gates j.val + r.val) b ≤
            bktOfA p ltfs (gateLtfOff x.gates j.val + r.val) a)).toNat) := by
    rw [show List.range p.dIn = (List.range x.gates.length).flatMap fun j =>
        (List.range (p.B ^ (x.gates.getD j []).length)).map (colOff p.B x.gates j + ·) from
        range_innerDim_eq_flatMap p.B x.gates,
      List.sum_map_flatMap, List.sum_map_range, Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => matPQ_gate_sum_eq x hvalid ha hb j.isLt
  rw [List.getElem_of_eq hbulk_eq hk]
  dsimp only [p, ltfs, inp] at hb hrm_get hlist_sum ⊢
  simp only [List.getElem_map, List.getElem_range, Nat.mul_add_div_of_lt _ hb,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hb, hrm_get, hlist_sum, Int.toNat_natCast]

/-! #### Stage 3: Boundary candidate pass, histogram counting, and full assembly -/

/-- Check whether `betaVec[r] ≤ bktVec[r]` for all `r < r₀`. -/
@[expose] def checkPrefixGe (r₀ : ℕ) (bktVec betaVec : List ℕ) : Bool :=
  ((bktVec.zip betaVec).take r₀).all fun q => decide (q.2 ≤ q.1)

private theorem checkPrefixGe_eq_true_iff {k r₀ : ℕ} {bktVec betaVec : List ℕ}
    (h1 : bktVec.length = k) (h2 : betaVec.length = k) (hr₀ : r₀ ≤ k) :
    checkPrefixGe r₀ bktVec betaVec = true ↔
      ∀ r (hr : r < r₀), betaVec[r]'(by omega) ≤ bktVec[r]'(by omega) := by
  have hlen : ((bktVec.zip betaVec).take r₀).length = r₀ := by simp [h1, h2, hr₀]
  simp only [checkPrefixGe, List.all_eq_true, decide_eq_true_eq, List.forall_mem_iff_getElem,
    hlen, List.getElem_take, List.getElem_zip]

/-- Pre-gathered boundary candidate tuple ready for single-pass filtering. -/
structure BndCand where
  /-- Whether the boundary bucket `β - 1` exists and the candidate position is `< N₁`. -/
  active : Bool
  /-- First constituent LTF index hitting its boundary bucket. -/
  r₀ : ℕ
  /-- Candidate upper-half assignment index. -/
  a : ℕ
  /-- Candidate lower-half assignment index. -/
  b : ℕ
  /-- Bucket-index vector for all constituent LTFs of the candidate's gate at `a`. -/
  bktVec : List ℕ
  /-- Critical-bucket vector for all constituent LTFs of the candidate's gate at `b`. -/
  betaVec : List ℕ
  /-- List of constituent LTF codes of the candidate's gate. -/
  gate : List IntLTFCode
  deriving DecidableEq

/-- Mixed binary/unary structure encoding of `BndCand`. -/
enc_structure encBndCand : BndCand where
  active : encBool, r₀ : encUnary, a : encNat, b : encNat,
  bktVec : (encList encNat), betaVec : (encList encNat), gate : (encList encIntLTFCode)

/-- Pre-gather all `lTot * N₂ * bucketSz` boundary candidate records. -/
@[expose] def buildBndCands (x : SymAndThrInstance) (p : EvalParams) (ltfs : List LtfEntry)
    (sortedABkt : List (AItem × ℕ)) (betaTable : List ℕ)
    (bktVecs betaVecs : List (List ℕ)) : List BndCand :=
  let idxs := List.range (p.lTot * p.N₂ * p.bucketSz)
  let tList := idxs.map fun idx => (idx / p.bucketSz) / p.N₂
  let tbList := idxs.map fun idx => idx / p.bucketSz
  let eList := tList.map fun t => ltfs.getD t defaultLtfEntry
  let βList := tbList.map fun tb => betaTable.getD tb 0
  let posInfo := List.zipWith (fun idx β =>
      let t := (idx / p.bucketSz) / p.N₂
      let off := idx % p.bucketSz
      let pos := (β - 1) * p.bucketSz + off
      (decide (0 < β ∧ pos < p.N₁), t * p.N₁ + pos)) idxs βList
  let aList := (posInfo.map Prod.snd).map fun i => (sortedABkt.getD i (defaultAItem, 0)).1.a
  let bktFor := (List.zipWith (fun a e => a * p.M + e.j) aList eList).map fun i => bktVecs.getD i []
  let betaFor := (List.zipWith (fun e idx => e.j * p.N₂ + (idx / p.bucketSz) % p.N₂) eList idxs).map
    fun i => betaVecs.getD i []
  let gateFor := (eList.map LtfEntry.j).map fun j => x.gates.getD j []
  List.zipWith (fun ((act, b), (e, a)) ((bktVec, betaVec), gate) =>
      (⟨act, e.r, a, b, bktVec, betaVec, gate⟩ : BndCand))
    (List.zipWith Prod.mk
      (List.zipWith (fun pi idx => (pi.1, (idx / p.bucketSz) % p.N₂)) posInfo idxs)
      (List.zipWith Prod.mk eList aList))
    (List.zipWith Prod.mk (List.zipWith Prod.mk bktFor betaFor) gateFor)

/-- Emit `(lowBits n (a * N₂ + b), false)` iff a boundary candidate satisfies its gate. -/
@[expose] def evalBndCand (p : EvalParams) (c : BndCand) : List (List Bool × Bool) :=
  if c.active && checkPrefixGe c.r₀ c.bktVec c.betaVec &&
      c.gate.all (fun L => decide (evalHalfLo p.n₂ L c.b ≤ evalHalfHi p.n₂ L c.a)) then
    [(lowBits p.n (c.a * p.N₂ + c.b), false)]
  else []

/-- Histogram-count boundary hits across all `2 ^ n` inputs via `radixSortLSB`. -/
@[expose] def buildBoundaryCounts (p : EvalParams) (bndHits : List (List Bool × Bool)) : List ℕ :=
  countEmitted 0 (radixSortLSB p.n (bndHits ++ (allMasks p.n).map (·, true)))

/-- Pre-gathered boundary candidate list for `x`. -/
@[expose] def bndCandsOf (x : SymAndThrInstance) : List BndCand :=
  buildBndCands x (evalParamsOf x) (ltfMetaFrom 0 x.gates) (sortedABktOf x) (betaTableOf x)
    (bktVecTableOf x) (betaVecTableOf x)

/-- Filtered boundary hit keys emitted by `evalBndCand` on `bndCandsOf x`. -/
@[expose] def bndHitsOf (x : SymAndThrInstance) : List (List Bool × Bool) :=
  (bndCandsOf x).flatMap (evalBndCand (evalParamsOf x))

/-- Length-`2 ^ x.n` list of boundary-bucket satisfied-AND counts for `x`. -/
@[expose] def boundaryCountsOf (x : SymAndThrInstance) : List ℕ :=
  buildBoundaryCounts (evalParamsOf x) (bndHitsOf x)

/-- Pointwise sum of `bulkCountsOf x` and `boundaryCountsOf x`. -/
@[expose] def fastEval (x : SymAndThrInstance) : List ℕ :=
  List.zipWith (· + ·) (bulkCountsOf x) (boundaryCountsOf x)

theorem buildBndCands_getElem (x : SymAndThrInstance) (p : EvalParams)
    (ltfs : List LtfEntry) (sb : List (AItem × ℕ)) (bt : List ℕ) (bktv betav : List (List ℕ)) :
    let cands := buildBndCands x p ltfs sb bt bktv betav
    cands.length = p.lTot * p.N₂ * p.bucketSz ∧
    ∀ idx (_ : idx < p.lTot * p.N₂ * p.bucketSz),
      let tb := idx / p.bucketSz; let t := tb / p.N₂; let b := tb % p.N₂
      let off := idx % p.bucketSz
      let e := ltfs.getD t defaultLtfEntry
      let β := bt.getD tb 0
      let pos := (β - 1) * p.bucketSz + off
      let a := (sb.getD (t * p.N₁ + pos) (defaultAItem, 0)).1.a
      cands.getD idx ⟨false, 0, 0, 0, [], [], []⟩ =
        ⟨decide (0 < β ∧ pos < p.N₁), e.r, a, b,
          bktv.getD (a * p.M + e.j) [], betav.getD (e.j * p.N₂ + b) [], x.gates.getD e.j []⟩ := by
  intro cands
  have hlen : cands.length = p.lTot * p.N₂ * p.bucketSz := by simp [cands, buildBndCands]
  refine ⟨hlen, fun idx hidx => ?_⟩
  rw [List.getD_eq_getElem _ _ (hlen.symm ▸ hidx)]
  simp only [cands, buildBndCands, List.getElem_zipWith, List.getElem_map, List.getElem_range]

private def bndSpecEmit (x : SymAndThrInstance) (t b off : ℕ) : List (List Bool × Bool) :=
  let p := evalParamsOf x
  let ltfs := ltfMetaFrom 0 x.gates
  let e := ltfs.getD t defaultLtfEntry
  let β := betaSpec p ltfs t b
  let pos := (β - 1) * p.bucketSz + off
  if 0 < β ∧ pos < p.N₁ then
    let a := ((groupSortedA p ltfs t).getD pos defaultAItem).a
    let bktVec := (List.range (x.gates.getD e.j []).length).map fun r =>
      bktOfA p ltfs (gateLtfOff x.gates e.j + r) a
    let betaVec := (List.range (x.gates.getD e.j []).length).map fun r =>
      betaSpec p ltfs (gateLtfOff x.gates e.j + r) b
    if checkPrefixGe e.r bktVec betaVec &&
        (x.gates.getD e.j []).all (fun L => decide (evalHalfLo p.n₂ L b ≤ evalHalfHi p.n₂ L a))
    then [(lowBits p.n (a * p.N₂ + b), false)] else []
  else []

private theorem buildBndHits_entry_eq (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {idx : ℕ} (hidx : idx < (evalParamsOf x).lTot * (evalParamsOf x).N₂ *
      (evalParamsOf x).bucketSz) :
    let p := evalParamsOf x
    evalBndCand p ((bndCandsOf x).getD idx ⟨false, 0, 0, 0, [], [], []⟩) =
      bndSpecEmit x ((idx / p.bucketSz) / p.N₂) ((idx / p.bucketSz) % p.N₂) (idx % p.bucketSz) := by
  intro p
  rw [bndCandsOf, (buildBndCands_getElem x p (ltfMetaFrom 0 x.gates) (sortedABktOf x)
    (betaTableOf x) (bktVecTableOf x) (betaVecTableOf x)).2 idx hidx]
  dsimp only [evalBndCand, bndSpecEmit, p]
  set p := evalParamsOf x
  set ltfs := ltfMetaFrom 0 x.gates
  set tb := idx / p.bucketSz
  set t := tb / p.N₂
  set b := tb % p.N₂
  have htb : tb < p.lTot * p.N₂ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have ht : t < p.lTot := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hb : b < p.N₂ := Nat.mod_lt _ (evalParams_N2_pos x)
  have hβ_gd : (betaTableOf x).getD tb 0 = betaSpec p ltfs t b := by
    rw [buildBetaTable_spec x hvalid,
      List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; exact htb),
      List.getElem_map, List.getElem_range]
  simp only [hβ_gd]
  set pos := (betaSpec p ltfs t b - 1) * p.bucketSz + idx % p.bucketSz
  set a := ((groupSortedA p ltfs t).getD pos defaultAItem).a
  set e := ltfs.getD t defaultLtfEntry
  by_cases hact : 0 < betaSpec p ltfs t b ∧ pos < p.N₁
  · have ha_eq : ((sortedABktOf x).getD (t * p.N₁ + pos) (defaultAItem, 0)).1.a = a :=
      congrArg (fun r => r.1.a) (sortedABkt_getElem x hvalid ht hact.2)
    have ha_lt : a < p.N₁ := by
      have hpos : pos < (groupSortedA p ltfs t).length :=
        (groupSortedA_spec x hvalid ht).1.symm ▸ hact.2
      rw [show a = ((groupSortedA p ltfs t)[pos]'hpos).a from
        congrArg AItem.a (List.getD_eq_getElem _ _ hpos)]
      exact ((groupSortedA_spec x hvalid ht).2.2.1 _ (List.getElem_mem _)).2.2.2.1
    have hjm : e.j < p.M := by
      have htm : t < ltfs.length :=
        ((length_ltfMetaFrom 0 x.gates).trans (evalParams_lTot x).symm).symm ▸ ht
      obtain ⟨_, hj, _, _, _⟩ := ltfMetaFrom_rev x.gates 0 t htm
      dsimp only [e, ltfs, p]
      rw [List.getD_eq_getElem _ _ htm, evalParams_M x]
      simpa only [Nat.sub_zero] using hj
    rw [decide_eq_true hact, ite_eq_left hact, Bool.true_and, ha_eq]
    dsimp only [p, ltfs] at hjm ha_lt hb ⊢
    rw [buildBktVecTable_spec x hvalid, buildBetaVecTable_spec x hvalid,
      List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; nlinarith),
      List.getD_eq_getElem _ _ (by simp only [List.length_map, List.length_range]; nlinarith)]
    simp only [List.getElem_map, List.getElem_range, Nat.mul_add_div_of_lt _ hjm,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hjm, Nat.mul_add_div_of_lt _ hb,
      Nat.mod_eq_of_lt hb]
  · rw [decide_eq_false hact, ite_eq_right hact, Bool.false_and, Bool.false_and]
    rfl

private theorem buildBndHits_eq (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    bndHitsOf x = (List.range ((evalParamsOf x).lTot * (evalParamsOf x).N₂ *
        (evalParamsOf x).bucketSz)).flatMap fun idx =>
      bndSpecEmit x ((idx / (evalParamsOf x).bucketSz) / (evalParamsOf x).N₂)
        ((idx / (evalParamsOf x).bucketSz) % (evalParamsOf x).N₂)
        (idx % (evalParamsOf x).bucketSz) := by
  have hcm : bndCandsOf x = (List.range ((evalParamsOf x).lTot * (evalParamsOf x).N₂ *
      (evalParamsOf x).bucketSz)).map fun idx =>
        (bndCandsOf x).getD idx ⟨false, 0, 0, 0, [], [], []⟩ :=
    List.ext_getElem (by
        rw [List.length_map, List.length_range, bndCandsOf, (buildBndCands_getElem ..).1])
      fun i hi _ => by simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ _ hi]
  rw [bndHitsOf, hcm, List.flatMap_map]
  exact List.flatMap_congr fun idx hidx => buildBndHits_entry_eq x hvalid (List.mem_range.mp hidx)

private theorem bndSpecEmit_filter_length (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {a b t b' off : ℕ} (ha : a < (evalParamsOf x).N₁) (hb : b < (evalParamsOf x).N₂)
    (ht : t < (evalParamsOf x).lTot) (hb' : b' < (evalParamsOf x).N₂)
    (hoff : off < (evalParamsOf x).bucketSz) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    let e := ltfs.getD t defaultLtfEntry
    ((bndSpecEmit x t b' off).filter fun q => evalBits p.n q.1 == a * p.N₂ + b).length =
    if off = posOfA p ltfs t a % p.bucketSz then
      if b' = b then
        (decide ((∀ r (_hr : r < e.r), betaSpec p ltfs (gateLtfOff x.gates e.j + r) b ≤
            bktOfA p ltfs (gateLtfOff x.gates e.j + r) a) ∧
          bktOfA p ltfs t a + 1 = betaSpec p ltfs t b ∧
          (∀ L ∈ x.gates.getD e.j [], evalHalfLo p.n₂ L b ≤ evalHalfHi p.n₂ L a))).toNat
      else 0
    else 0 := by
  intro p ltfs e
  let β := betaSpec p ltfs t b'
  let pos := (β - 1) * p.bucketSz + off
  let a' := ((groupSortedA p ltfs t).getD pos defaultAItem).a
  let cond := checkPrefixGe e.r
      ((List.range (x.gates.getD e.j []).length).map fun r =>
        bktOfA p ltfs (gateLtfOff x.gates e.j + r) a')
      ((List.range (x.gates.getD e.j []).length).map fun r =>
        betaSpec p ltfs (gateLtfOff x.gates e.j + r) b') &&
    (x.gates.getD e.j []).all fun L => decide (evalHalfLo p.n₂ L b' ≤ evalHalfHi p.n₂ L a')
  have hflt {P : Prop} [Decidable P] {c : Bool} {v : List Bool × Bool}
      {f : List Bool × Bool → Bool} :
      ((if P then if c = true then [v] else [] else []).filter f).length =
        (decide (P ∧ c = true ∧ f v = true)).toNat := by
    split_ifs with h1 h2
    · rw [List.filter_cons, List.filter_nil]
      split_ifs with h3 <;> simp [h1, h2, h3]
    · simp [h1, h2]
    · simp [h1]
  have hite {P₁ P₂ P₃ : Prop} [Decidable P₁] [Decidable P₂] [Decidable P₃] :
      (if P₁ then if P₂ then (decide P₃).toNat else 0 else 0) = (decide (P₁ ∧ P₂ ∧ P₃)).toNat := by
    split_ifs <;> simp_all
  dsimp only [bndSpecEmit]
  rw [hflt, hite]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
  have hgl := (groupSortedA_spec x hvalid ht).1
  have hmul_lt {u v : ℕ} (hu : u < p.N₁) (hv : v < p.N₂) : u * p.N₂ + v < 2 ^ p.n := by
    change u * p.N₂ + v < 2 ^ x.n
    rw [← evalParams_N1_mul_N2 x]
    nlinarith
  have hchk : cond = true ↔
      (∀ r (_hr : r < e.r), betaSpec p ltfs (gateLtfOff x.gates e.j + r) b' ≤
        bktOfA p ltfs (gateLtfOff x.gates e.j + r) a') ∧
      (∀ L ∈ x.gates.getD e.j [], evalHalfLo p.n₂ L b' ≤ evalHalfHi p.n₂ L a') := by
    have htm : t < ltfs.length :=
      ((length_ltfMetaFrom 0 x.gates).trans (evalParams_lTot x).symm).symm ▸ ht
    obtain ⟨_, hgj, hgr, _, _⟩ := ltfMetaFrom_rev x.gates 0 t htm
    have he_r : e.r < (x.gates.getD e.j []).length := by
      simp only [Nat.sub_zero] at hgj hgr
      dsimp only [e, ltfs]
      rw [List.getD_eq_getElem _ _ htm, List.getD_eq_getElem _ _ hgj]
      exact hgr
    dsimp only [cond]
    rw [Bool.and_eq_true, checkPrefixGe_eq_true_iff (by simp) (by simp) he_r.le, List.all_eq_true]
    simp only [decide_eq_true_eq, List.getElem_map, List.getElem_range]
  refine ⟨fun ⟨hact, hcond, hkm⟩ => ?_, fun ⟨ho, hb_eq, hpre, hβ_eq, hall⟩ => ?_⟩
  · have ha'_lt : a' < p.N₁ := by
      rw [show a' = ((groupSortedA p ltfs t)[pos]'(hgl.symm ▸ hact.2)).a from
        congrArg AItem.a (List.getD_eq_getElem _ _ (hgl.symm ▸ hact.2))]
      exact ((groupSortedA_spec x hvalid ht).2.2.1 _ (List.getElem_mem _)).2.2.2.1
    rw [evalBits_lowBits p.n _ (hmul_lt ha'_lt hb'), beq_iff_eq] at hkm
    obtain ⟨ha_eq, hb_eq⟩ := Nat.mul_add_inj_right hb' hb hkm
    have hpos_eq : pos = posOfA p ltfs t a :=
      (posOfA_spec x hvalid ht ha).2 pos (hgl.symm ▸ hact.2)
        (by rw [← List.getD_eq_getElem _ _ (hgl.symm ▸ hact.2)]; exact ha_eq)
    have hq : pos / p.bucketSz = β - 1 := Nat.mul_add_div_of_lt _ hoff
    obtain ⟨hpre, hall⟩ := hchk.mp hcond
    rw [ha_eq, hb_eq] at hpre hall
    refine ⟨by rw [← hpos_eq, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hoff], hb_eq, hpre,
      ?_, hall⟩
    dsimp only [bktOfA, β, p, ltfs] at hact hq ⊢
    rw [← hpos_eq, hq, ← hb_eq]
    omega
  · have hpos_eq : pos = posOfA p ltfs t a := by
      dsimp only [pos, β]
      rw [hb_eq, ← hβ_eq, Nat.add_sub_cancel, ho]
      exact Nat.div_add_mod' (posOfA p ltfs t a) p.bucketSz
    have hact : 0 < β ∧ pos < p.N₁ :=
      ⟨by rw [show β = betaSpec p ltfs t b from hb_eq ▸ rfl]; omega,
        hpos_eq ▸ posOfA_lt x hvalid ht ha⟩
    have ha_eq : a' = a := by
      dsimp only [a']
      rw [List.getD_eq_getElem _ _ (hgl.symm ▸ hact.2)]
      simpa only [hpos_eq] using (posOfA_spec x hvalid ht ha).1
    refine ⟨hact, hchk.mpr ⟨ha_eq ▸ hb_eq ▸ hpre, ha_eq ▸ hb_eq ▸ hall⟩, ?_⟩
    change (evalBits p.n (lowBits p.n (a' * p.N₂ + b')) == a * p.N₂ + b) = true
    rw [ha_eq, hb_eq, evalBits_lowBits p.n _ (hmul_lt ha hb), beq_self_eq_true]

private theorem fin_ltf_sum_eq_sigma_gates (x : SymAndThrInstance) (a b : ℕ) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    (∑ t : Fin p.lTot,
      let e := ltfs.getD t.val defaultLtfEntry
      (decide (
        (∀ r (_hr : r < e.r), betaSpec p ltfs (gateLtfOff x.gates e.j + r) b ≤
          bktOfA p ltfs (gateLtfOff x.gates e.j + r) a) ∧
        bktOfA p ltfs t.val a + 1 = betaSpec p ltfs t.val b ∧
        (∀ L ∈ x.gates.getD e.j [], evalHalfLo p.n₂ L b ≤ evalHalfHi p.n₂ L a))).toNat) =
    ∑ j : Fin x.gates.length, ∑ r₀ : Fin x.gates[j.val].length,
      (decide (
        (∀ r < r₀, betaSpec p ltfs (gateLtfOff x.gates j.val + r.val) b ≤
          bktOfA p ltfs (gateLtfOff x.gates j.val + r.val) a) ∧
        bktOfA p ltfs (gateLtfOff x.gates j.val + r₀.val) a + 1 =
          betaSpec p ltfs (gateLtfOff x.gates j.val + r₀.val) b ∧
        (∀ r : Fin x.gates[j.val].length,
          evalHalfLo p.n₂ x.gates[j.val][r.val] b ≤
            evalHalfHi p.n₂ x.gates[j.val][r.val] a))).toNat := by
  intro p ltfs
  have hmlen : ltfs.length = p.lTot :=
    (length_ltfMetaFrom 0 x.gates).trans (evalParams_lTot x).symm
  let F : Fin p.lTot → ℕ := fun t =>
    let e := ltfs.getD t.val defaultLtfEntry
    (decide (
      (∀ r (_hr : r < e.r), betaSpec p ltfs (gateLtfOff x.gates e.j + r) b ≤
        bktOfA p ltfs (gateLtfOff x.gates e.j + r) a) ∧
      bktOfA p ltfs t.val a + 1 = betaSpec p ltfs t.val b ∧
      (∀ L ∈ x.gates.getD e.j [], evalHalfLo p.n₂ L b ≤ evalHalfHi p.n₂ L a))).toNat
  let G : (Σ j : Fin x.gates.length, Fin x.gates[j.val].length) → ℕ := fun s =>
    (decide (
      (∀ r < s.2, betaSpec p ltfs (gateLtfOff x.gates s.1.val + r.val) b ≤
        bktOfA p ltfs (gateLtfOff x.gates s.1.val + r.val) a) ∧
      bktOfA p ltfs (gateLtfOff x.gates s.1.val + s.2.val) a + 1 =
        betaSpec p ltfs (gateLtfOff x.gates s.1.val + s.2.val) b ∧
      (∀ r : Fin x.gates[s.1.val].length,
        evalHalfLo p.n₂ x.gates[s.1.val][r.val] b ≤
          evalHalfHi p.n₂ x.gates[s.1.val][r.val] a))).toNat
  change (∑ t : Fin p.lTot, F t) =
    ∑ j : Fin x.gates.length, ∑ r₀ : Fin x.gates[j.val].length, G ⟨j, r₀⟩
  rw [Finset.sum_sigma' Finset.univ
    (fun j : Fin x.gates.length => (Finset.univ : Finset (Fin x.gates[j.val].length)))
    (fun j r₀ => G ⟨j, r₀⟩)]
  have hbij (F' : Fin p.lTot → ℕ)
      (G' : (Σ j : Fin x.gates.length, Fin x.gates[j.val].length) → ℕ)
      (hfg : ∀ (t : Fin p.lTot) (htm : t.val < ltfs.length)
        (hj : (ltfs[t.val]'htm).j < x.gates.length)
        (hr : (ltfs[t.val]'htm).r < x.gates[(ltfs[t.val]'htm).j].length),
        F' t = G' ⟨⟨(ltfs[t.val]'htm).j, hj⟩, ⟨(ltfs[t.val]'htm).r, hr⟩⟩) :
      (∑ t : Fin p.lTot, F' t) =
        ∑ s ∈ Finset.univ.sigma (fun j : Fin x.gates.length =>
          (Finset.univ : Finset (Fin x.gates[j.val].length))), G' s :=
    Finset.sum_bij
      (fun (t : Fin p.lTot) _ =>
        let h := ltfMetaFrom_rev x.gates 0 t.val (hmlen.symm ▸ t.isLt)
        (⟨⟨(ltfs[t.val]'(hmlen.symm ▸ t.isLt)).j, by simpa using h.2.1⟩,
          ⟨(ltfs[t.val]'(hmlen.symm ▸ t.isLt)).r, by simpa using h.2.2.1⟩⟩ :
          Σ j : Fin x.gates.length, Fin x.gates[j.val].length))
      (fun _ _ => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
      (fun t₁ _ t₂ _ heq => by
        have h1 := ltfMetaFrom_rev x.gates 0 t₁.val (hmlen.symm ▸ t₁.isLt)
        have h2 := ltfMetaFrom_rev x.gates 0 t₂.val (hmlen.symm ▸ t₂.isLt)
        dsimp only [ltfs] at heq
        have hj_eq : ((ltfMetaFrom 0 x.gates)[t₁.val]'(hmlen.symm ▸ t₁.isLt)).j =
            ((ltfMetaFrom 0 x.gates)[t₂.val]'(hmlen.symm ▸ t₂.isLt)).j :=
          congrArg (fun s => s.1.val) heq
        have hr_eq : ((ltfMetaFrom 0 x.gates)[t₁.val]'(hmlen.symm ▸ t₁.isLt)).r =
            ((ltfMetaFrom 0 x.gates)[t₂.val]'(hmlen.symm ▸ t₂.isLt)).r :=
          congrArg (fun s => s.2.val) heq
        exact Fin.ext (by
          simp only [Nat.sub_zero] at h1 h2
          rw [h1.2.2.2.2, h2.2.2.2.2, hj_eq, hr_eq]))
      (fun ⟨j, r₀⟩ _ => by
        obtain ⟨ht, hget⟩ := ltfMetaFrom_fwd x.gates 0 j.val j.isLt r₀.val r₀.isLt
        exact ⟨⟨gateLtfOff x.gates j.val + r₀.val, hmlen ▸ ht⟩, Finset.mem_univ _,
          Sigma.ext (Fin.ext (by simp [ltfs, hget]))
            ((Fin.heq_ext_iff (by simp [ltfs, hget])).mpr (by simp [ltfs, hget]))⟩)
      (fun t _ => hfg t (hmlen.symm ▸ t.isLt) _ _)
  refine hbij F G fun t htm hj hr => ?_
  obtain ⟨_, _, _, _, ht_eq⟩ := ltfMetaFrom_rev x.gates 0 t.val htm
  simp only [Nat.sub_zero] at ht_eq
  dsimp only [F, G]
  rw [List.getD_eq_getElem _ _ htm, List.getD_eq_getElem _ _ hj]
  refine congrArg Bool.toNat (decide_eq_decide.mpr ?_)
  simp only [List.forall_mem_iff_getElem]
  exact ⟨fun ⟨h1, h2, h3⟩ =>
      ⟨fun r hlt => h1 r.val hlt, by rwa [← ht_eq], fun r => h3 r.val r.isLt⟩,
    fun ⟨h1, h2, h3⟩ =>
      ⟨fun r hlt => h1 ⟨r, lt_trans hlt hr⟩ hlt, by rwa [ht_eq],
        fun r hr' => h3 ⟨r, hr'⟩⟩⟩

private theorem buildBoundaryCounts_spec (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    let p := evalParamsOf x
    let ltfs := ltfMetaFrom 0 x.gates
    (boundaryCountsOf x).length = 2 ^ x.n ∧
    ∀ a (_ha : a < p.N₁) b (_hb : b < p.N₂),
      ∃ hk : a * p.N₂ + b < (boundaryCountsOf x).length,
        (boundaryCountsOf x)[a * p.N₂ + b]'hk =
          ∑ j : Fin x.gates.length, ∑ r₀ : Fin x.gates[j.val].length,
            (decide (
              (∀ r < r₀, betaSpec p ltfs (gateLtfOff x.gates j.val + r.val) b ≤
                bktOfA p ltfs (gateLtfOff x.gates j.val + r.val) a) ∧
              bktOfA p ltfs (gateLtfOff x.gates j.val + r₀.val) a + 1 =
                betaSpec p ltfs (gateLtfOff x.gates j.val + r₀.val) b ∧
              (∀ r : Fin x.gates[j.val].length,
                evalHalfLo p.n₂ x.gates[j.val][r.val] b ≤
                  evalHalfHi p.n₂ x.gates[j.val][r.val] a))).toNat := by
  intro p ltfs
  have hhits := buildBndHits_eq x hvalid
  have hbnd_eq : boundaryCountsOf x = (List.range (2 ^ x.n)).map fun k =>
      ((bndHitsOf x).filter fun q => evalBits p.n q.1 == k).length :=
    countEmitted_radixSortLSB_hits p.n (bndHitsOf x) fun q hq => by
      obtain ⟨_, _, hq2⟩ := List.mem_flatMap.mp (hhits ▸ hq)
      dsimp only [bndSpecEmit] at hq2
      split_ifs at hq2 <;> simp_all
  refine ⟨by rw [hbnd_eq]; simp, fun a ha b hb => ?_⟩
  have hk_bnd : a * p.N₂ + b < (boundaryCountsOf x).length := by
    rw [hbnd_eq, List.length_map, List.length_range, ← evalParams_N1_mul_N2 x]
    nlinarith
  refine ⟨hk_bnd, ?_⟩
  rw [List.getElem_of_eq hbnd_eq hk_bnd, List.getElem_map, List.getElem_range,
    ← fin_ltf_sum_eq_sigma_gates, hhits, List.filter_flatMap, List.length_flatMap,
    map_range_mul_eq_flatMap (p.lTot * p.N₂) p.bucketSz (fun tb off =>
      ((bndSpecEmit x (tb / p.N₂) (tb % p.N₂) off).filter
        fun q => evalBits p.n q.1 == a * p.N₂ + b).length),
    ← List.map_id (l := List.flatMap _ _), List.sum_map_flatMap]
  simp only [List.map_id]
  rw [map_range_mul_eq_flatMap p.lTot p.N₂ (fun t b' => ((List.range p.bucketSz).map fun off =>
      ((bndSpecEmit x t b' off).filter fun q => evalBits p.n q.1 == a * p.N₂ + b).length).sum),
    ← List.map_id (l := List.flatMap _ _), List.sum_map_flatMap,
    List.map_congr_left (g := fun t => let e := ltfs.getD t defaultLtfEntry;
      (decide ((∀ r (_hr : r < e.r), betaSpec p ltfs (gateLtfOff x.gates e.j + r) b ≤
          bktOfA p ltfs (gateLtfOff x.gates e.j + r) a) ∧
        bktOfA p ltfs t a + 1 = betaSpec p ltfs t b ∧
        (∀ L ∈ x.gates.getD e.j [],
          evalHalfLo p.n₂ L b ≤ evalHalfHi p.n₂ L a))).toNat) fun t ht => by
      simp only [List.map_id]
      rw [List.map_congr_left fun b' hb' => by
        rw [List.map_congr_left fun off hoff => bndSpecEmit_filter_length x hvalid ha hb
            (List.mem_range.mp ht) (List.mem_range.mp hb') (List.mem_range.mp hoff),
          List.sum_map_range_ite_eq, ite_eq_left (Nat.mod_lt _ (evalParams_bucketSz_pos x))],
        List.sum_map_range_ite_eq, ite_eq_left hb],
    List.sum_map_range]

private theorem countP_gates_eq_fin_sum (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n)
    {k : ℕ} (hk : k < 2 ^ x.n) :
    let p := evalParamsOf x
    x.gates.countP (fun g => g.all fun L =>
      evalIntLTFCode x.n L ((BitString.equivFin x.n).symm ⟨k, hk⟩)) =
    ∑ j : Fin x.gates.length,
      (decide (∀ r : Fin x.gates[j.val].length,
        evalHalfLo p.n₂ x.gates[j.val][r.val] (k % p.N₂) ≤
          evalHalfHi p.n₂ x.gates[j.val][r.val] (k / p.N₂))).toNat := by
  intro p
  rw [List.countP_eq_length_filter, List.length_filter_eq_sum,
    ← List.sum_range_getD_eq_sum_map x.gates [], ← Fin.sum_univ_eq_sum_range]
  have ha_pow : k / p.N₂ < 2 ^ ((x.n + 1) / 2) := Nat.div_lt_of_lt_mul <| by
    rw [Nat.mul_comm]
    change k < p.N₁ * p.N₂
    rw [evalParams_N1_mul_N2 x]
    exact hk
  have hb_pow : k % p.N₂ < 2 ^ (x.n / 2) := Nat.mod_lt k (evalParams_N2_pos x)
  have hkeq' : (⟨(k / p.N₂) * 2 ^ (x.n / 2) + k % p.N₂, by
      change (k / p.N₂) * p.N₂ + k % p.N₂ < 2 ^ x.n
      rw [Nat.div_add_mod']
      exact hk⟩ : Fin (2 ^ x.n)) =
      ⟨k, hk⟩ := Fin.ext (Nat.div_add_mod' k p.N₂)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [List.getD_eq_getElem _ _ j.isLt,
    show (x.gates[j.val].all fun L =>
        evalIntLTFCode x.n L ((BitString.equivFin x.n).symm ⟨k, hk⟩)) =
      decide (∀ r : Fin x.gates[j.val].length,
        evalHalfLo p.n₂ x.gates[j.val][r.val] (k % p.N₂) ≤
          evalHalfHi p.n₂ x.gates[j.val][r.val] (k / p.N₂)) from Bool.eq_iff_iff.mpr <| by
      rw [List.all_eq_true, decide_eq_true_eq, List.forall_mem_iff_getElem]
      exact ⟨fun hall r => (evalIntLTFCode_split_iff
          (hvalid _ (List.getElem_mem j.isLt) _ (List.getElem_mem r.isLt)) ha_pow hb_pow).mp
          (hkeq'.symm ▸ hall r.val r.isLt),
        fun hall r hr => hkeq' ▸ (evalIntLTFCode_split_iff
          (hvalid _ (List.getElem_mem j.isLt) _ (List.getElem_mem hr)) ha_pow hb_pow).mpr
          (hall ⟨r, hr⟩)⟩]
  split_ifs with h <;> simp [h]

theorem fastEval_eq_countList (x : SymAndThrInstance)
    (hvalid : ∀ g ∈ x.gates, ∀ L ∈ g, L.weights.length ≤ x.n) :
    fastEval x = x.countList := by
  let p := evalParamsOf x
  let ltfs := ltfMetaFrom 0 x.gates
  have hmlen : ltfs.length = p.lTot := (length_ltfMetaFrom 0 x.gates).trans (evalParams_lTot x).symm
  obtain ⟨hbulk_len, hbulk_get⟩ := buildBulkCounts_spec x hvalid
  obtain ⟨hbnd_len, hbnd_get⟩ := buildBoundaryCounts_spec x hvalid
  have hlen : (fastEval x).length = 2 ^ x.n := by simp [fastEval, hbulk_len, hbnd_len]
  refine List.ext_getElem (by rw [hlen, x.length_countList]) fun k hk1 hk2 => ?_
  have hk_lt : k < 2 ^ x.n := hlen ▸ hk1
  have ha : k / p.N₂ < p.N₁ :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, evalParams_N1_mul_N2 x]; exact hk_lt)
  have hb : k % p.N₂ < p.N₂ := Nat.mod_lt k (evalParams_N2_pos x)
  obtain ⟨_, hbg⟩ := hbulk_get (k / p.N₂) ha (k % p.N₂) hb
  obtain ⟨_, hbndg⟩ := hbnd_get (k / p.N₂) ha (k % p.N₂) hb
  simp only [p, Nat.div_add_mod'] at hbg hbndg
  rw [x.getElem_countList k hk2, SymAndThrInstance.count,
    show (fastEval x)[k]'hk1 = (bulkCountsOf x)[k]'(hbulk_len.symm ▸ hk_lt) +
      (boundaryCountsOf x)[k]'(hbnd_len.symm ▸ hk_lt) by simp [fastEval],
    hbg, hbndg, ← Finset.sum_add_distrib, countP_gates_eq_fin_sum x hvalid hk_lt]
  refine Finset.sum_congr rfl fun j _ => (and_indicator_eq_bulk_add_boundary
    (fun r : Fin x.gates[j.val].length =>
      evalHalfLo p.n₂ x.gates[j.val][r.val] (k % p.N₂) ≤
        evalHalfHi p.n₂ x.gates[j.val][r.val] (k / p.N₂))
    (fun r : Fin x.gates[j.val].length =>
      betaSpec p ltfs (gateLtfOff x.gates j.val + r.val) (k % p.N₂) ≤
        bktOfA p ltfs (gateLtfOff x.gates j.val + r.val) (k / p.N₂))
    (fun r : Fin x.gates[j.val].length =>
      bktOfA p ltfs (gateLtfOff x.gates j.val + r.val) (k / p.N₂) + 1 =
        betaSpec p ltfs (gateLtfOff x.gates j.val + r.val) (k % p.N₂))
    (fun r hA => by
      obtain ⟨ht, hget⟩ := ltfMetaFrom_fwd x.gates 0 j.val j.isLt r.val r.isLt
      have hbp := (betaSpec_props x hvalid (hmlen ▸ ht) ha (b := k % p.N₂)).2.1 hA
      rwa [List.getD_eq_getElem _ _ ht, hget, Nat.zero_add] at hbp)
    (fun r hT => by
      obtain ⟨ht, hget⟩ := ltfMetaFrom_fwd x.gates 0 j.val j.isLt r.val r.isLt
      have hlt_imp := (betaSpec_props x hvalid (hmlen ▸ ht) ha (b := k % p.N₂)).2.2
      rw [List.getD_eq_getElem _ _ ht, hget, Nat.zero_add] at hlt_imp
      dsimp only [p, ltfs] at hT hlt_imp ⊢
      by_contra hnot
      obtain ⟨h1, h2⟩ := not_or.mp hnot
      exact absurd (hlt_imp (by omega)) (by omega))
    (fun _ ⟨_, _⟩ => by omega)).symm

/-- Verified agreement of `fastEval` with `countList` on the concrete 2-gate `AND_2 ∘ THR` witness.
-/
private example :
    fastEval ⟨3,
      [[⟨[2, -1, 3], 2⟩, ⟨[-2, 2, -1], -1⟩],
       [⟨[1, 1, -2], 0⟩, ⟨[-1, 3, 1], 1⟩]]⟩ = [0, 0, 1, 1, 1, 0, 1, 2] := by
  rw [fastEval_eq_countList _ (by decide)]
  decide

/-! #### Brute-force streaming fallback (`bruteEval`) -/

/-- Bit-list evaluation of an `IntLTFCode` used by the brute-force fallback. -/
@[expose] def evalIntLTFCodeBits (bs : List Bool) (L : IntLTFCode) : Bool :=
  decide (L.threshold ≤ ((L.weights.zip bs).map fun p => if p.2 then p.1 else 0).sum)

/-- Direct streaming all-input evaluator used outside Williams's matrix-multiplication regime. -/
@[expose] def bruteEval (x : SymAndThrInstance) : List ℕ :=
  (allMasks x.n).map fun bs => x.gates.countP fun g => g.all (evalIntLTFCodeBits bs)

private theorem evalIntLTFCodeBits_lowBits {n k : ℕ} (hk : k < 2 ^ n) (L : IntLTFCode) :
    evalIntLTFCodeBits (lowBits n k) L =
      evalIntLTFCode n L ((BitString.equivFin n).symm ⟨k, hk⟩) := by
  dsimp only [evalIntLTFCodeBits, evalIntLTFCode]
  suffices h : ((L.weights.zip (lowBits n k)).map fun p => if p.2 then p.1 else 0).sum =
      ∑ i : Fin n, if ((BitString.equivFin n).symm ⟨k, hk⟩) i then L.weights.getD i.val 0 else 0 by
    rw [h]
  conv_rhs =>
    simp only [BitString.equivFin_symm_apply]
    rw [Fin.sum_univ_eq_sum_range (fun i => if k.testBit i then L.weights.getD i 0 else 0)]
  rw [← List.sum_range_getD_eq_sum_map (L.weights.zip (lowBits n k)) (0, false), List.length_zip,
    length_lowBits,
    ← Finset.union_sdiff_of_subset (Finset.range_mono (Nat.min_le_right L.weights.length n)),
    Finset.sum_union Finset.disjoint_sdiff]
  conv_rhs =>
    rw [Finset.sum_eq_zero
      (s := Finset.range n \ Finset.range (min L.weights.length n)) fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hi
      simp only [Finset.mem_range] at h1 h2
      rw [List.getD_eq_default L.weights 0 (n := i) (by omega), ite_self], add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 : i < L.weights.length := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.min_le_left _ _)
  have h2 : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) (Nat.min_le_right _ _)
  have hlb : (lowBits n k)[i]'(by rw [length_lowBits]; exact h2) = k.testBit i := by
    simpa [testBit_evalBits, h2,
      List.getD_eq_getElem (lowBits n k) false (by rw [length_lowBits]; exact h2)] using
      congrArg (·.testBit i) (evalBits_lowBits n k hk)
  rw [List.getD_eq_getElem (L.weights.zip (lowBits n k)) (0, false)
      (by simp [length_lowBits, h1, h2]),
    List.getD_eq_getElem L.weights 0 h1]
  simp [hlb]

theorem bruteEval_eq_countList (x : SymAndThrInstance) :
    bruteEval x = x.countList := by
  dsimp only [bruteEval, SymAndThrInstance.countList]
  rw [allMasks_eq, List.map_map]
  refine List.ext_getElem (by simp) fun k hk1 hk2 => ?_
  have hk : k < 2 ^ x.n := by simpa using hk1
  simp only [Function.comp_apply, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    SymAndThrInstance.count]
  refine List.countP_congr fun g _ => ?_
  simp only [List.all_eq_true, evalIntLTFCodeBits_lowBits hk]

end Cslib.Circuits.Boolean.SymAnd.ThrEval
