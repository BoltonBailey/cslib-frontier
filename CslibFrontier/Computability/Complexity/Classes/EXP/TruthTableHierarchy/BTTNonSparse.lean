/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.Defs
public import CslibFrontier.Computability.Complexity.Classes.Sparse
import CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.BTTCombinatorics
import CslibFrontier.Computability.Complexity.Classes.EXP.TruthTableHierarchy.Simulation
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Foundations.Data.BitString.Enumeration
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Buhrman–Homer (1992) / Watanabe (1987) `≤ᵖ_{btt}` non-sparseness of `E` and `EXP`

Constructs a single language `bttDiagLang ∈ E` that does not `≤ᵖ_{btt}`-reduce to any sparse
oracle (decidable or undecidable), under any encoding.

## Main results

* `Cslib.Complexity.exists_mem_E_forall_sparse_not_polyTimeBTTReducible`:
  there exists `D ∈ E` that does not `≤ᵖ_{btt}`-reduce to any sparse set.
* `Cslib.Complexity.PolyTimeBTTHard.not_mem_SPARSE_of_E`:
  no sparse problem is `≤ᵖ_{btt}`-hard for `E`.
* `Cslib.Complexity.PolyTimeBTTHard.not_mem_SPARSE_of_EXP`:
  no sparse problem is `≤ᵖ_{btt}`-hard for `EXP`.

## References

* [H. Buhrman, S. Homer, *Superpolynomial Circuits, Almost Sparse Oracles and the Exponential
  Hierarchy*][BuhrmanHomer1992]
* [O. Watanabe, *A comparison of polynomial time completeness notions*][Watanabe1987]
-/

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal Cslib.BitString

public section

namespace Cslib.Complexity

open TruthTableHierarchy
open scoped TruthTableHierarchy

/-! ### Diagonal language construction and polynomial-time decider -/

private def bttPayload (w : List Bool) : List Bool :=
  dropDelimited (dropDelimited (dropDelimited (dropDelimited w)))

private def bttPayloadLen (p : List Bool × ℕ) : ℕ :=
  let x := bttPayload p.1
  if Ladner.capPow 2 x.length (p.2 + 1) ≤ p.2 then x.length else 0

@[fun_prop]
private theorem computableInPolyTime_bttPayloadLen :
    ComputableInPolyTime bttPayloadLen (encProd encBits encUnary) encUnary := by
  polytime [bttPayloadLen, bttPayload]

private theorem two_pow_bttPayloadLen_le (p : List Bool × ℕ) : 2 ^ bttPayloadLen p ≤ p.2 + 1 := by
  unfold bttPayloadLen
  dsimp only
  split_ifs with hc
  · simp only [Ladner.capPow] at hc
    omega
  · simp

@[fun_prop]
private theorem computableInPolyTime_bttEnumList :
    ComputableInPolyTime (fun p => enumList (bttPayloadLen p))
      (encProd encBits encUnary) (encList encBits) :=
  ComputableInPolyTime.bitsEnumList_of_polyBounded computableInPolyTime_bttPayloadLen
    (PolyBounded.of_forall_le 1 1 fun p => by
      have h := two_pow_bttPayloadLen_le p
      enc_len [one_mul, pow_one])

private def bttWords (p : List Bool × ℕ) : List (List Bool) :=
  let pref := p.1.take (p.1.length - (bttPayload p.1).length)
  (enumList (bttPayloadLen p)).map fun u => pref ++ u

@[fun_prop]
private theorem computableInPolyTime_bttWords :
    ComputableInPolyTime bttWords (encProd encBits encUnary) (encList encBits) := by
  polytime [bttWords, bttPayload]

private noncomputable def bttParamOf (p : List Bool × ℕ) : BTTParam :=
  let k := (undelimit p.1).length
  let d_d := decodeDesc (undelimit (dropDelimited (dropDelimited (dropDelimited p.1))))
  let s := max 1 (Ladner.capPow 2 (bttPayloadLen p / (2 * (k + 1))) p.2)
  { decDesc := d_d, budget := p.2, sparseBound := s, words := bttWords p }

private noncomputable def bttInitEntry (p : List Bool × ℕ) (idx : ℕ) : BTTEntry :=
  let w := p.1
  let N := p.2
  let k := (undelimit w).length
  let d_r := decodeDesc (undelimit (dropDelimited w))
  let d_q := decodeDesc (undelimit (dropDelimited (dropDelimited w)))
  let wi := (bttWords p)[idx]?.getD []
  let ri := min (universal (d_r, wi.map eBit, N)).1.length k
  { id := idx, pairs := (simQueries d_q ri wi N).map (·, none) }

/-- Private input record `(word, budget, idx)` for `computableInPolyTime_bttInitEntry`, eliminating
nested projection chains inside the query-generation loop. -/
private structure BTTInitIn where
  /-- Encoded diagonalization word `w`. -/
  word : List Bool
  /-- Unary step/time budget `N`. -/
  budget : ℕ
  /-- Entry index within the current `bttWords` block. -/
  idx : ℕ

/-- Private flattened right-nested `encProd` encoding of `BTTInitIn` (`word` via `encBits`,
`budget` in unary `encUnary`, `idx` in unary `encUnary`); purely private helper layout (no public
encoded words change). -/
private enc_structure encBTTInitIn : BTTInitIn where
  word : encBits,
  budget : encUnary,
  idx : encUnary

private theorem computableInPolyTime_bttInitEntry :
    ComputableInPolyTime (fun q : BTTInitIn => bttInitEntry (q.word, q.budget) q.idx)
      encBTTInitIn encBTTEntry := by
  have hri : ComputableInPolyTime
      (fun q : BTTInitIn =>
        min (universal (decodeDesc (undelimit (dropDelimited q.word)),
          ((bttWords (q.word, q.budget))[q.idx]?.getD []).map eBit, q.budget)).1.length
          (undelimit q.word).length)
      encBTTInitIn encUnary :=
    ComputableInPolyTime.unary_min' (by polytime) (by polytime)
  exact encBTTEntry_mk_polyTime (by polytime)
    (ComputableInPolyTime.mapWithInput
      (computableInPolyTime_simQueries (by polytime) hri (by polytime) (by polytime)) (by polytime))

private noncomputable def bttInitState (p : List Bool × ℕ) : BTTState :=
  let initBucket := (List.range (bttWords p).length).map (bttInitEntry p)
  { buckets := if initBucket.isEmpty then [] else [initBucket], assigned := [] }

private theorem bttInitState_spec {p : List Bool × ℕ} (h : 0 < (bttWords p).length) :
    bttInitState p =
      { buckets := [(List.range (bttWords p).length).map (bttInitEntry p)], assigned := [] } ∧
    allIds (bttInitState p) = List.range (bttWords p).length := by
  have heq : bttInitState p =
      { buckets := [(List.range (bttWords p).length).map (bttInitEntry p)], assigned := [] } := by
    unfold bttInitState
    have hne : ((List.range (bttWords p).length).map (bttInitEntry p)).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_length_pos (by simpa using h))
    simp [hne]
  exact ⟨heq, by simp [heq, allIds, bttInitEntry, List.map_map, Function.comp_def]⟩

private theorem computableInPolyTime_bttInitState :
    ComputableInPolyTime bttInitState (encProd encBits encUnary) encBTTState := by
  have _ : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ => bttInitEntry q.1 q.2)
      (encProd (encProd encBits encUnary) encUnary) encBTTEntry :=
    computableInPolyTime_bttInitEntry.comp (by
      polytime : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ =>
        let (p, idx) := q
        (⟨p.1, p.2, idx⟩ : BTTInitIn)) (encProd (encProd encBits encUnary) encUnary) encBTTInitIn)
  polytime [bttInitState]

private noncomputable def bttDiagRun (p : List Bool × ℕ) : List (ℕ × Bool) :=
  ((diagStep (bttParamOf p))^[((undelimit p.1).length + 1)] (bttInitState p)).assigned

private noncomputable def bttDiagTest (p : List Bool × ℕ) : Bool :=
  let idx := (enumList (bttPayloadLen p)).idxOf (bttPayload p.1)
  ((bttDiagRun p).find? fun a => decide (a.1 = idx)).elim false Prod.snd

private theorem stateBounded_bttInitState (p : List Bool × ℕ) :
    let M := (encProd encBits encUnary p).length + 1
    StateBounded M M (bttInitState p) := by
  intro M
  have hpM : p.1.length + p.2 + 1 ≤ M := by enc_len [M]
  have hkM : (undelimit p.1).length ≤ M := (length_undelimit_le p.1).trans (by omega)
  have h2L : (bttWords p).length ≤ M := by
    simp only [bttWords, List.length_map, length_enumList]
    have := two_pow_bttPayloadLen_le p
    omega
  unfold bttInitState
  dsimp only
  split_ifs with hE
  · exact ⟨by simp, by simp, by simp, by simp⟩
  · refine ⟨by simpa using h2L,
      fun B hB =>
        List.mem_singleton.mp hB ▸ List.isEmpty_eq_false_iff.mp (Bool.eq_false_iff.mpr hE),
      fun B hB e he => ?_, by simp⟩
    obtain rfl := List.mem_singleton.mp hB
    obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp he
    refine ⟨(List.mem_range.mp hidx).le.trans h2L,
      by simpa only [bttInitEntry, List.length_map, length_simQueries] using
        (min_le_right _ _).trans hkM,
      fun q hq => ?_⟩
    obtain ⟨_, hq', rfl⟩ := List.mem_map.mp hq
    exact (length_le_of_mem_simQueries hq').trans (by omega)

private theorem computableInPolyTime_bttDiagRun :
    ComputableInPolyTime bttDiagRun (encProd encBits encUnary)
      (encList (encProd encUnary encBool)) := by
  let polyB (n : ℕ) : ℕ :=
    let M := n + 1
    2 * (M * (2 * (M * (2 * (2 * M + 1 + M * (4 * M + 16)) + 1)) + 1)) + 1 +
      M * (2 * (2 * M + 3) + 1)
  refine encBTTState_assigned_polyTime (ComputableInPolyTime.iterateWith
    (par := bttParamOf) (count := fun p => (undelimit p.1).length + 1) (init := bttInitState)
    (step := diagStep)
    (encBTTParam_mk_polyTime (by polytime) (by polytime) (by polytime)
      computableInPolyTime_bttWords)
    (by fun_prop) computableInPolyTime_bttInitState computableInPolyTime_diagStep
    (bound := fun p => polyB (encProd encBits encUnary p).length)
    (PolyBounded.of_polynomiallyBounded _ (by
      dsimp [polyB]
      fun_prop))
    fun p i _ => ?_)
  have hind : ∀ j,
      StateBounded ((encProd encBits encUnary p).length + 1)
        ((encProd encBits encUnary p).length + 1)
        ((diagStep (bttParamOf p))^[j] (bttInitState p)) := fun j => by
    induction j with
    | zero => exact stateBounded_bttInitState p
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact diagStep_preserves_stateBounded _ ih
  exact length_encBTTState_le (hind i)

private theorem computableInPolyTime_bttDiagTest :
    ComputableInPolyTime bttDiagTest (encProd encBits encUnary) encBool := by
  have hidx : ComputableInPolyTime
      (fun p : List Bool × ℕ => (enumList (bttPayloadLen p)).idxOf (bttPayload p.1))
      (encProd encBits encUnary) encUnary := by
    convert ComputableInPolyTime.idxOfWithInput computableInPolyTime_bttEnumList
      (by polytime [bttPayload] : ComputableInPolyTime (fun p : List Bool × ℕ => bttPayload p.1)
        (encProd encBits encUnary) encBits) using 1
    funext p
    simp only [List.idxOf, List.findIdx]
    congr 1
    funext a
    rw [Bool.eq_iff_iff, @beq_iff_eq _ List.instBEq _, @beq_iff_eq _ instBEqOfDecidableEq _]
  have _ := computableInPolyTime_bttDiagRun
  have _ := hidx.comp
    (ComputableInPolyTime.fst (encProd encBits encUnary) (encProd encUnary encBool))
  polytime [bttDiagTest]

private noncomputable def bttDiagLang : Set (List Bool) :=
  {w | bttDiagTest (w, 2 ^ w.length) = true}

/-! ### Block invariance and diagonalization contradiction -/

private def bttPref (k : ℕ) (d_r d_q d_d : Desc) : List Bool :=
  delimit (encUnary k) ++ (delimit (eDesc d_r) ++ (delimit (eDesc d_q) ++ delimit (eDesc d_d)))

private def bttAnchor (k L : ℕ) (d_r d_q d_d : Desc) : List Bool × ℕ :=
  let w₀ := bttPref k d_r d_q d_d ++ List.replicate L false
  (w₀, 2 ^ w₀.length)

private theorem bttPref_decode (k : ℕ) (d_r d_q d_d : Desc) (x : List Bool) :
    let w := bttPref k d_r d_q d_d ++ x
    (undelimit w).length = k ∧
    decodeDesc (undelimit (dropDelimited w)) = d_r ∧
    decodeDesc (undelimit (dropDelimited (dropDelimited w))) = d_q ∧
    decodeDesc (undelimit (dropDelimited (dropDelimited (dropDelimited w)))) = d_d ∧
    bttPayload w = x ∧
    w.take (w.length - x.length) = bttPref k d_r d_q d_d := by
  refine ⟨by simp only [bttPref, List.append_assoc, undelimit_delimit_append, encUnary_apply,
      List.length_replicate], ?_, ?_, ?_,
    by simp only [bttPayload, bttPref, List.append_assoc, dropDelimited_delimit_append],
    by
      simp only [List.length_append, Nat.add_sub_cancel]
      exact List.take_left' rfl⟩
  all_goals
    simp only [bttPref, List.append_assoc, dropDelimited_delimit_append,
      decodeDesc_undelimit_delimit_append]

private structure BTTSimHyp (S : Set (List Bool)) (k L Qmax : ℕ) (d_r d_q d_d : Desc)
    (r : List Bool → ℕ) (q : List Bool × ℕ → List Bool)
    (d : List Bool × List Bool → Bool) : Prop where
  hrk : ∀ w, r w ≤ k
  hQmax : Qmax ≤ 2 ^ ((bttPref k d_r d_q d_d).length + L)
  hthresh : bttThresh k (max 1 (Ladner.capPow 2 (L / (2 * (k + 1)))
    (2 ^ ((bttPref k d_r d_q d_d).length + L)))) ≤ 2 ^ L
  hS_bound : ∀ (T : Finset (List Bool)), (∀ z ∈ T, z ∈ S ∧ z.length ≤ Qmax) →
    T.card ≤ max 1 (Ladner.capPow 2 (L / (2 * (k + 1)))
      (2 ^ ((bttPref k d_r d_q d_d).length + L)))
  hrun_r : ∀ w : List Bool, w.length = (bttPref k d_r d_q d_d).length + L →
    universal (d_r, w.map eBit, 2 ^ ((bttPref k d_r d_q d_d).length + L)) =
      ((encUnary (r w)).map eBit, true)
  hrun_q : ∀ w : List Bool, w.length = (bttPref k d_r d_q d_d).length + L → ∀ j ≤ k,
    universal (d_q, (encProd encBits encUnary (w, j)).map eBit,
        2 ^ ((bttPref k d_r d_q d_d).length + L)) = ((q (w, j)).map eBit, true) ∧
      (q (w, j)).length ≤ Qmax
  hrun_d : ∀ w : List Bool, w.length = (bttPref k d_r d_q d_d).length + L →
    ∀ ans : List Bool, ans.length ≤ k →
      universal (d_d, (encProd encBits encBits (w, ans)).map eBit,
          2 ^ ((bttPref k d_r d_q d_d).length + L)) = ([eBit (d (w, ans))], true)

private theorem bttBlock_basic {k L : ℕ} {d_r d_q d_d : Desc} {y : List Bool} (hy : y.length = L) :
    let wy := bttPref k d_r d_q d_d ++ y
    bttPayloadLen (wy, 2 ^ wy.length) = L ∧
    bttWords (wy, 2 ^ wy.length) = (enumList L).map (bttPref k d_r d_q d_d ++ ·) ∧
    wy.length = (bttPref k d_r d_q d_d).length + L := by
  intro wy
  obtain ⟨_, _, _, _, hdec_y, hdec_pref⟩ := bttPref_decode k d_r d_q d_d y
  have hwy : wy.length = (bttPref k d_r d_q d_d).length + L := by simp [wy, hy]
  have hcap : Ladner.capPow 2 L (2 ^ wy.length + 1) ≤ 2 ^ wy.length :=
    (min_le_left _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hplen : bttPayloadLen (wy, 2 ^ wy.length) = L := by
    simp only [bttPayloadLen, wy, hdec_y, hy, hcap, ↓reduceIte]
  exact ⟨hplen, by simp only [bttWords, wy, hdec_y, hdec_pref, hplen], hwy⟩

private theorem bttBlock_eq_on_member {k L : ℕ} {d_r d_q d_d : Desc} {x : List Bool}
    (hx : x.length = L) :
    let w := bttPref k d_r d_q d_d ++ x
    let p₀ := bttAnchor k L d_r d_q d_d
    bttPayloadLen (w, 2 ^ w.length) = L ∧
    bttParamOf (w, 2 ^ w.length) = bttParamOf p₀ ∧
    bttInitState (w, 2 ^ w.length) = bttInitState p₀ := by
  obtain ⟨hplen, hwords, hwlen⟩ := bttBlock_basic (k := k) (d_r := d_r) (d_q := d_q) (d_d := d_d) hx
  obtain ⟨hplen0, hwords0, hwlen0⟩ := bttBlock_basic (k := k) (d_r := d_r) (d_q := d_q) (d_d := d_d)
    (List.length_replicate (n := L) (a := false))
  obtain ⟨hk, hdr, hdq, hdd, _, _⟩ := bttPref_decode k d_r d_q d_d x
  obtain ⟨hk0, hdr0, hdq0, hdd0, _, _⟩ := bttPref_decode k d_r d_q d_d (List.replicate L false)
  refine ⟨hplen, by
      unfold bttParamOf bttAnchor
      dsimp only
      rw [hk, hk0, hdd, hdd0, hplen, hplen0, hwords, hwords0, hwlen, hwlen0],
    by
      have hbucket : (List.range (bttWords (bttPref k d_r d_q d_d ++ x,
            2 ^ (bttPref k d_r d_q d_d ++ x).length)).length).map
          (bttInitEntry (bttPref k d_r d_q d_d ++ x, 2 ^ (bttPref k d_r d_q d_d ++ x).length)) =
        (List.range (bttWords (bttAnchor k L d_r d_q d_d)).length).map
          (bttInitEntry (bttAnchor k L d_r d_q d_d)) := by
        unfold bttAnchor
        dsimp only
        rw [hwords, hwords0]
        refine List.map_congr_left fun i _ => ?_
        unfold bttInitEntry
        dsimp only
        rw [hk, hk0, hdr, hdr0, hdq, hdq0, hwords, hwords0, hwlen, hwlen0]
      simp only [bttInitState, hbucket]⟩

private theorem bttAnchor_spec (k L : ℕ) (d_r d_q d_d : Desc) :
    let pref := bttPref k d_r d_q d_d
    let p₀ := bttAnchor k L d_r d_q d_d
    p₀.2 = 2 ^ (pref.length + L) ∧
    (bttWords p₀).length = 2 ^ L ∧
    (bttParamOf p₀).decDesc = d_d ∧
    (bttParamOf p₀).sparseBound =
      max 1 (Ladner.capPow 2 (L / (2 * (k + 1))) (2 ^ (pref.length + L))) ∧
    ∀ idx < 2 ^ L, (bttWords p₀)[idx]?.getD [] = pref ++ (enumList L)[idx]?.getD [] := by
  obtain ⟨hk0, _, _, hdd0, _, _⟩ := bttPref_decode k d_r d_q d_d (List.replicate L false)
  obtain ⟨hplen0, hwords0, hw₀⟩ := bttBlock_basic (k := k) (d_r := d_r) (d_q := d_q) (d_d := d_d)
    (List.length_replicate (n := L) (a := false))
  refine ⟨by simp [bttAnchor, hw₀], by
      unfold bttAnchor
      dsimp only
      rw [hwords0]
      simp,
    hdd0, by
      unfold bttParamOf bttAnchor
      dsimp only
      rw [hk0, hplen0, hw₀],
    fun idx hidx => by
      have hidx' : idx < (enumList L).length := by simpa using hidx
      unfold bttAnchor
      dsimp only
      rw [hwords0, List.getElem?_map, List.getElem?_eq_getElem hidx']
      rfl⟩

private theorem bttInit_goodBucket {S : Set (List Bool)} {k L Qmax : ℕ}
    {d_r d_q d_d : Desc} {r : List Bool → ℕ} {q : List Bool × ℕ → List Bool}
    {d : List Bool × List Bool → Bool} (H : BTTSimHyp S k L Qmax d_r d_q d_d r q d) :
    let p₀ := bttAnchor k L d_r d_q d_d
    GoodBucket S (bttParamOf p₀) Qmax
      (fun idx =>
        let wi := bttPref k d_r d_q d_d ++ (enumList L)[idx]?.getD []
        (List.range (r wi)).map fun j => q (wi, j))
      k ((List.range (bttWords p₀).length).map (bttInitEntry p₀)) := by
  set pref := bttPref k d_r d_q d_d
  set p₀ := bttAnchor k L d_r d_q d_d
  obtain ⟨hk0, hdr0, hdq0, _, _, _⟩ := bttPref_decode k d_r d_q d_d (List.replicate L false)
  obtain ⟨hp2, hwords_len, _, hpar_sb, hwi_at⟩ := bttAnchor_spec k L d_r d_q d_d
  refine ⟨by
      rw [List.length_map, List.length_range, hwords_len, hpar_sb]
      exact H.hthresh,
    fun e he => ?_⟩
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp he
  have hidx_lt : idx < 2 ^ L := hwords_len ▸ List.mem_range.mp hidx
  have hidx_xs : idx < (enumList L).length := by simpa using hidx_lt
  set wi := pref ++ (enumList L)[idx]?.getD []
  have hwi_eq : (bttWords p₀)[idx]?.getD [] = wi := hwi_at idx hidx_lt
  have hwi_len : wi.length = pref.length + L := by
    simp only [wi, List.getElem?_eq_getElem hidx_xs, Option.getD_some, List.length_append,
      mem_enumList.mp (List.getElem_mem hidx_xs)]
  have hr_eq : min (universal (d_r, wi.map eBit, p₀.2)).1.length k = r wi :=
    min_universal_unary_length (hp2.symm ▸ H.hrun_r wi hwi_len) (H.hrk wi)
  have hsim_qs : simQueries d_q (r wi) wi p₀.2 = (List.range (r wi)).map fun j => q (wi, j) :=
    simQueries_eq_map_range fun j hj => by
      obtain ⟨hsim, hql⟩ := H.hrun_q wi hwi_len j (hj.le.trans (H.hrk wi))
      exact ⟨hp2.symm ▸ hsim, hql.trans (hp2.symm ▸ H.hQmax)⟩
  unfold bttInitEntry
  dsimp only
  rw [show (undelimit p₀.1).length = k from hk0,
    show decodeDesc (undelimit (dropDelimited p₀.1)) = d_r from hdr0,
    show decodeDesc (undelimit (dropDelimited (dropDelimited p₀.1))) = d_q from hdq0,
    hwi_eq, hr_eq, hsim_qs]
  refine ⟨by simp [List.map_map, Function.comp_def, wi],
    ⟨fun p hp c hc => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
        simp at hc,
      fun p hp => by
        obtain ⟨_, hq', rfl⟩ := List.mem_map.mp hp
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq'
        exact (H.hrun_q wi hwi_len j ((List.mem_range.mp hj).le.trans (H.hrk wi))).2⟩,
    by
      simp only [freeQueries, List.length_map]
      exact (List.length_filter_le _ _).trans (by simp [H.hrk])⟩

private theorem bttDiag_run_contradiction {S : Set (List Bool)} {k L Qmax : ℕ}
    {d_r d_q d_d : Desc} {r : List Bool → ℕ} {q : List Bool × ℕ → List Bool}
    {d : List Bool × List Bool → Bool} (H : BTTSimHyp S k L Qmax d_r d_q d_d r q d)
    (hiff : ∀ w, w ∈ bttDiagLang ↔ d (w, truthTableAnswers (q ⁻¹' S) r w) = true) :
    False := by
  classical
  set pref := bttPref k d_r d_q d_d
  set p₀ := bttAnchor k L d_r d_q d_d
  set par := bttParamOf p₀
  set initSt := bttInitState p₀
  obtain ⟨hp2, hwords_len, hpar_dec, hpar_sb, hwi_at⟩ := bttAnchor_spec k L d_r d_q d_d
  obtain ⟨hinit_eq_st, hall0⟩ := bttInitState_spec (p := p₀) (hwords_len.symm ▸ Nat.two_pow_pos L)
  have hiter := diagStep_iterate_witness (initSt := initSt)
    (hpar_sb.symm ▸ le_max_left _ _) (hpar_sb.symm ▸ H.hS_bound)
    (.inr ⟨(List.range (bttWords p₀).length).map (bttInitEntry p₀), by
      dsimp only [initSt]
      rw [hinit_eq_st]
      exact List.mem_singleton_self _, bttInit_goodBucket H⟩) k le_rfl
  obtain ⟨⟨idx, val⟩, hmem_final, e, he_id, he_fst, he_agree, he_free, hval⟩ :=
    diagStep_zero_kills (Nat.sub_self k ▸ hiter)
  rw [← Function.iterate_succ_apply' (diagStep par) k initSt] at hmem_final
  obtain ⟨hnodup_all, hsub_all⟩ := diagStep_iterate_allIds_props par
    (hall0.symm ▸ List.nodup_range) (fun _ ha => hall0 ▸ ha) (k + 1)
  have hidx_lt : idx < 2 ^ L := hwords_len ▸ List.mem_range.mp
    (hsub_all (List.mem_append_right _ (List.mem_map.mpr ⟨(idx, val), hmem_final, rfl⟩)))
  have hidx_xs : idx < (enumList L).length := by simpa using hidx_lt
  set x := (enumList L)[idx]
  set w := pref ++ x
  have hx_len : x.length = L := mem_enumList.mp (List.getElem_mem hidx_xs)
  have hw_len : w.length = pref.length + L := by simp [w, hx_len]
  have hw_get : bttPref k d_r d_q d_d ++ (enumList L)[idx]?.getD [] = w := by
    simp [w, x, pref, List.getElem?_eq_getElem hidx_xs]
  obtain ⟨hdec_k, _, _, _, hdec_x, _⟩ := bttPref_decode k d_r d_q d_d x
  obtain ⟨hplen_eq, hpar_eq, hinit_eq⟩ := bttBlock_eq_on_member (k := k) (d_r := d_r)
    (d_q := d_q) (d_d := d_d) hx_len
  have hdiag_val : bttDiagTest (w, 2 ^ w.length) = val := by
    have hidxOf_x : (enumList L).idxOf x = idx :=
      (List.Nodup.getElem_inj_iff (BitString.nodup_enumList L)).mp
        (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (List.getElem_mem hidx_xs)))
    unfold bttDiagTest bttDiagRun
    dsimp only
    rw [hdec_x, hplen_eq, hidxOf_x, hdec_k, hpar_eq, hinit_eq,
      List.find?_eq_some_of_nodup_map (List.nodup_append.mp hnodup_all).2.1 hmem_final]
    rfl
  have hans_eq : (e.pairs.map fun p => p.2.getD false) = truthTableAnswers (q ⁻¹' S) r w := by
    rw [map_getD_eq_decide_mem he_agree he_free, truthTableAnswers_eq_map_range,
      show (e.pairs.map fun p => decide (p.1 ∈ S)) =
        (e.pairs.map Prod.fst).map (fun z => decide (z ∈ S)) by
          rw [List.map_map]
          rfl, he_fst]
    simp only [hw_get, List.map_map]
    rfl
  have hd_sim := hp2.symm ▸ H.hrun_d w hw_len (truthTableAnswers (q ⁻¹' S) r w)
    (length_truthTableAnswers (q ⁻¹' S) r w ▸ H.hrk w)
  have heval : evalZero par e = d (w, truthTableAnswers (q ⁻¹' S) r w) := by
    unfold evalZero
    dsimp only
    rw [hpar_dec, show par.words = bttWords p₀ from rfl, show par.budget = p₀.2 from rfl,
      he_id, (hwi_at idx hidx_lt).trans hw_get, hans_eq, hd_sim, decide_eBit_eq_true]
  exact diag_contradiction (hdiag_val.trans (hval.trans (congrArg (!·) heval))) (hiff w)

/-- Every sparse bitstring set fails to be a `≤ᵖ_{btt}` target for `bttDiagLang`. -/
private theorem not_polyTimeBTTReducible_bttDiagLang_of_sparse {S : Set (List Bool)}
    (hS : S ∈ SPARSE encBits) : ¬ PolyTimeBTTReducible encBits encBits bttDiagLang S := by
  classical
  rintro ⟨k, r, q, d, ⟨hr, hq, hd, hrk⟩, hiff⟩
  obtain ⟨d_r, cr, er, hrun_r⟩ := exists_desc_of_computableInPolyTime hr
  obtain ⟨d_q, cq_t, eq_t, hrun_q⟩ := exists_desc_of_computableInPolyTime hq
  obtain ⟨d_d, cd, ed, hrun_d⟩ := exists_desc_of_computableInPolyTime hd
  obtain ⟨cS, dS, hScard⟩ := exists_card_le_of_mem_SPARSE hS
  obtain ⟨cq, dq, hqlen⟩ := hq.polyBounded_length.exists_le
  let L0 := (bttPref k d_r d_q d_d).length
  set qdiv := 2 * (k + 1)
  obtain ⟨M1, hM1⟩ := Filter.eventually_atTop.mp (by fun_prop : PolynomiallyBounded fun n =>
    max (cr * (n + 1) ^ er)
      (max (cq_t * (2 * n + 1 + k + 1) ^ eq_t)
        (max (cd * (2 * n + 1 + k + 1) ^ ed)
          (cq * (2 * n + 1 + k + 1) ^ dq)))).eventually_lt_two_pow
  obtain ⟨M2, hM2⟩ := Filter.eventually_atTop.mp (by fun_prop : PolynomiallyBounded fun m =>
    cS * (cq * (2 * (L0 + qdiv * m + qdiv) + 1 + k + 1) ^ dq + 1) ^ dS).eventually_lt_two_pow
  set L := max M1 (max (qdiv * M2) (2 * ((2 * (k + 1)) ^ k + 1)))
  set Qmax := cq * (2 * ((bttPref k d_r d_q d_d).length + L) + 1 + k + 1) ^ dq
  have hTM := (hM1 ((bttPref k d_r d_q d_d).length + L) (by omega)).le
  have hs_eq : max 1 (Ladner.capPow 2 (L / qdiv) (2 ^ (L0 + L))) = 2 ^ (L / qdiv) := by
    have hleN : 2 ^ (L / qdiv) ≤ 2 ^ (L0 + L) :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.div_le_self L qdiv).trans (Nat.le_add_left L L0))
    simp only [Ladner.capPow, min_eq_left hleN, max_eq_right Nat.one_le_two_pow]
  refine bttDiag_run_contradiction (S := S) (L := L) (Qmax := Qmax)
    ⟨hrk, by omega, hs_eq ▸ bttThresh_le_two_pow_of_le (by omega),
      fun T hT => hs_eq ▸ by
        have hqpos : 0 < qdiv := by omega
        have hL_M2 : M2 ≤ L / qdiv := (Nat.le_div_iff_mul_le hqpos).mpr (by
          rw [mul_comm]
          omega)
        have hLle : L ≤ qdiv * (L / qdiv) + qdiv := by
          have := Nat.div_add_mod L qdiv
          have := Nat.mod_lt L hqpos
          omega
        have h2 : cS * (Qmax + 1) ^ dS ≤
            cS * (cq * (2 * (L0 + qdiv * (L / qdiv) + qdiv) + 1 + k + 1) ^ dq + 1) ^ dS :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) 1) _)
        exact (hScard _ T (fun z hz => by simpa [encBits_apply] using hT z hz)).trans
          (h2.trans (hM2 (L / qdiv) hL_M2).le),
      fun w hw => hrun_r w _ (by
        simp only [encBits_apply, hw]
        omega),
      fun w hw j hj => sim_tt_query_bound hw hrun_q hqlen (by omega) le_rfl hj,
      fun w hw ans hans => sim_tt_decider_bound hw hans hrun_d (by omega)⟩
    hiff

/-- **Buhrman–Homer (1992) / Watanabe (1987) unconditional `≤ᵖ_{btt}` non-sparseness of `E`**
[Watanabe][Watanabe1987], [Buhrman and Homer][BuhrmanHomer1992]: there exists a single language
`D ∈ E encBits` that does not `≤ᵖ_{btt}`-reduce to any sparse problem (decidable or undecidable),
under any encoding. -/
theorem exists_mem_E_forall_sparse_not_polyTimeBTTReducible :
    ∃ D ∈ E encBits, ∀ {β : Type} (encB : β ↪ List Bool) (S : Set β),
      S ∈ SPARSE encB → ¬ PolyTimeBTTReducible encBits encB D S := by
  refine ⟨bttDiagLang, setOf_mem_E_of_computableInPolyTime_pad computableInPolyTime_bttDiagTest,
    fun {β} encB S hS hred => ?_⟩
  obtain ⟨k, r, q, d, ⟨hr, hq, hd, hrk⟩, hiff⟩ := hred
  refine not_polyTimeBTTReducible_bttDiagLang_of_sparse (image_mem_SPARSE_encBits_iff.mpr hS)
    ⟨k, r, fun p => encB (q p), d, ⟨hr, hq.encoding_comp, hd, hrk⟩, fun w => ?_⟩
  rw [show (fun p => encB (q p)) = encB ∘ q from rfl, Set.preimage_comp,
    Set.preimage_image_eq _ encB.injective]
  exact hiff w

/-- **No sparse problem is `≤ᵖ_{btt}`-hard for `E`** [Watanabe][Watanabe1987],
[Buhrman and Homer][BuhrmanHomer1992]. -/
theorem PolyTimeBTTHard.not_mem_SPARSE_of_E {β : Type} {encB : β ↪ List Bool} {S : Set β}
    (hS : PolyTimeBTTHard @E encB S) : S ∉ SPARSE encB := by
  obtain ⟨D, hDE, hnot⟩ := exists_mem_E_forall_sparse_not_polyTimeBTTReducible
  exact fun hSp => hnot encB S hSp (hS encBits D hDE)

/-- **No sparse problem is `≤ᵖ_{btt}`-hard for `EXP`** [Watanabe][Watanabe1987],
[Buhrman and Homer][BuhrmanHomer1992]. -/
theorem PolyTimeBTTHard.not_mem_SPARSE_of_EXP {β : Type} {encB : β ↪ List Bool} {S : Set β}
    (hS : PolyTimeBTTHard @EXP encB S) : S ∉ SPARSE encB := by
  obtain ⟨D, hDE, hnot⟩ := exists_mem_E_forall_sparse_not_polyTimeBTTReducible
  exact fun hSp => hnot encB S hSp (hS encBits D (E_subset_EXP hDE))

end Cslib.Complexity
