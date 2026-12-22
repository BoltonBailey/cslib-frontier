/-
Copyright (c) 2026 vvauted, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DecisionTree.PrecompEnv
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DecisionTree.PrecompEval
import CslibFrontier.Algorithms.WordRAM.MinimumSpanningForest.DecisionTree.PrecompKruskal
import CslibFrontier.Computability.WordRAM.Realization.ArrayOps
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg

/-!
# Per-Mask Optimal Decision-Tree Search (`dtBuildAndSearchProg`)

Implements and verifies the per-mask decision-tree search routines consumed by
`DecisionTree.PrecompSearch` ([PettieRamachandran2002], Section 4.1 and Section 5.1):
enumerating all `e ^ e` base-`e` permutation answers via in-memory Kruskal (`dtPermAnsStep`),
searching candidate depth-`d` skeletons (`dtSearchSkelStep`), incrementing depth from `0` until
the minimum separating depth `optDepth` is found (`dtTryDepthStep`), and combining these into
`dtBuildAndSearchProg`.

## Main definitions

* `DTBuildSearchArgs`: word-encoded argument bundle for per-mask optimal decision-tree search.
* `dtBuildAndSearchProg`, `dtBuildAndSearchProgSafe`: per-mask permutation-table construction and
  iterative-deepening search driver with its safety precondition.

## Main results

* `dtBuildAndSearchProg_spec`, `realizes_dtBuildAndSearchProg`: framed specification and
  `work = 0` Word-RAM realization for per-mask optimal decision-tree construction (`e ≥ 2`).

## References

* [Seth Pettie and Vijaya Ramachandran, *An Optimal Minimum Spanning Tree Algorithm*,
  Journal of the ACM 49(1), pp. 16–34, 2002][PettieRamachandran2002]
-/

public section

namespace Cslib.Algorithms.WordRAM.MinimumSpanningForest

open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.Query.MinimumSpanningForest

/-! ## Section 1: Search Structures, Compatibility Predicate, and While Wrapper -/

private structure DTDecodePermEnv where
  powEArr : ℕ
  rankArr : ℕ
  orderArr : ℕ
  seenArr : ℕ
  e : ℕ
  code : ℕ
  deriving DecidableEq

private word_enc_structure dtDecodePermEnvWords : DTDecodePermEnv where
  powEArr : wordWords, rankArr : wordWords, orderArr : wordWords,
  seenArr : wordWords, e : wordWords, code : wordWords

private instance : WordEncoding DTDecodePermEnv := ⟨6, dtDecodePermEnvWords⟩

private structure DTSkelState where
  skelCode : ℕ
  found : ℕ
  cont : ℕ
  deriving DecidableEq

private word_enc_structure dtSkelStateWords : DTSkelState where
  skelCode : wordWords, found : wordWords, cont : wordWords

private instance : WordEncoding DTSkelState := ⟨3, dtSkelStateWords⟩

private structure DTDepthEnv where
  env : DTPrecompEnv
  mask : ℕ
  e : ℕ
  numPairs : ℕ
  permAns : ℕ
  powE : ℕ
  deriving DecidableEq

private word_enc_structure dtDepthEnvWords : DTDepthEnv where
  env : dtPrecompEnvWords, mask : wordWords, e : wordWords,
  numPairs : wordWords, permAns : wordWords, powE : wordWords

private instance : WordEncoding DTDepthEnv := ⟨25, dtDepthEnvWords⟩

private structure DTDepthState where
  d : ℕ
  found : ℕ
  deriving DecidableEq

private word_enc_structure dtDepthStateWords : DTDepthState where
  d : wordWords, found : wordWords

private instance : WordEncoding DTDepthState := ⟨2, dtDepthStateWords⟩

/-- Argument bundle for `dtBuildAndSearchProg`. -/
structure DTBuildSearchArgs where
  /-- Global precomputation workspace environment. -/
  env : DTPrecompEnv
  /-- Canonical graph bitmask under inspection. -/
  mask : ℕ
  /-- Edge count `e` of the graph mask (`2 ≤ e`). -/
  e : ℕ
  deriving DecidableEq

/-- Twenty-two-word encoding of `DTBuildSearchArgs`. -/
word_enc_structure dtBuildSearchArgsWords : DTBuildSearchArgs where
  env : dtPrecompEnvWords, mask : wordWords, e : wordWords

instance : WordEncoding DTBuildSearchArgs := ⟨22, dtBuildSearchArgsWords⟩

private def dtSkelCompat {r0 e : ℕ} (he2 : 2 ≤ e) (mask : ℕ)
    (he_eq : e = (maskEdgePairs r0 mask).length) (sc d : ℕ) : Prop :=
  ∀ p q : Equiv.Perm (Fin e), walkSkelNode e he2 sc d 1 p = walkSkelNode e he2 sc d 1 q →
    let σ : Fin e ≃ Fin (maskEdgePairs r0 mask).length := (Fin.castOrderIso he_eq).toEquiv
    Cslib.Multigraph.msf (endsOfMask r0 mask) (σ.symm.trans (p.trans σ)) Finset.univ =
      Cslib.Multigraph.msf (endsOfMask r0 mask) (σ.symm.trans (q.trans σ)) Finset.univ

private theorem dtMaskOfFinset_msf_cast {r0 e₁ e₂ : ℕ} (he : e₁ = e₂)
    (ends₁ : Fin e₁ → Sym2 (Fin r0)) (ends₂ : Fin e₂ → Sym2 (Fin r0))
    (hends : ∀ i : Fin e₁, ends₁ i = ends₂ ((Fin.castOrderIso he).toEquiv i))
    (p : Equiv.Perm (Fin e₁)) :
    let σ := (Fin.castOrderIso he).toEquiv
    maskOfFinset (Cslib.Multigraph.msf ends₁ p Finset.univ) =
      maskOfFinset (Cslib.Multigraph.msf ends₂ (σ.symm.trans (p.trans σ)) Finset.univ) := by
  subst he
  have hσ : (Fin.castOrderIso rfl).toEquiv = Equiv.refl (Fin e₁) := by
    ext x
    rfl
  have he_eq : ends₁ = ends₂ := funext fun i => by simpa [hσ] using hends i
  subst he_eq
  have hp : (Equiv.refl (Fin e₁)).symm.trans (p.trans (Equiv.refl (Fin e₁))) = p := by
    ext x
    rfl
  dsimp only
  rw [hσ, hp]

private theorem boundedWhile_framedTriple_spec {δ σ : Type}
    (guard : δ → σ → Prop) [∀ d a, Decidable (guard d a)]
    (body : δ × σ → Memory.Prog σ) (safe : ℕ → δ × σ → Memory.State → Prop)
    {w : ℕ} {d : δ} {B : ℕ} {I : σ → Memory.State → Prop} {rank : σ → Memory.State → ℕ}
    {S : Set ℕ} (hzero : ∀ a s, I a s → rank a s = 0 → ¬guard d a)
    (hstep : ∀ a s, I a s → guard d a → safe w (d, a) s ∧
      Memory.FramedTriple w s (body (d, a)) B S fun a' s' => I a' s' ∧ rank a' s' < rank a s)
    {fuel : ℕ} {a : σ} {s : Memory.State} (hi : I a s) (hr : rank a s ≤ fuel) :
    whileSafe guard body safe w d fuel a s ∧
    Memory.FramedTriple w s (boundedWhile guard body d fuel a) (B * rank a s) S
      fun a' s' => ¬guard d a' ∧ I a' s' := by
  obtain ⟨hs, hv, hg, hi', hmod, hc⟩ := boundedWhile_spec guard body safe w d B I rank S hzero
    (fun a s hi hg => let ⟨hs', ht'⟩ := hstep a s hi hg
      ⟨hs', framedTriple_iff_realization.mp ht'⟩) fuel a s hi hr
  exact ⟨hs, framedTriple_iff_realization.mpr ⟨hv, hc, hmod, hg, hi'⟩⟩

private theorem dtExistsGoodSkel {r0 mask e d : ℕ} (he2 : 2 ≤ e)
    (he_eq : e = (maskEdgePairs r0 mask).length) (hopt : optDepth (endsOfMask r0 mask) ≤ d) :
    ∃ sc < (e.choose 2) ^ (2 ^ d - 1), dtSkelCompat he2 mask he_eq sc d := by
  subst he_eq
  obtain ⟨sc, hsc, hcompat⟩ := exists_skelCode_of_complete_correct he2 (endsOfMask r0 mask) hopt
  refine ⟨sc, hsc, fun p q heq => ?_⟩
  have hσ : (Fin.castOrderIso rfl).toEquiv =
      Equiv.refl (Fin (maskEdgePairs r0 mask).length) := by
    ext x
    rfl
  simpa only [hσ, Equiv.refl_symm, Equiv.refl_trans, Equiv.trans_refl] using hcompat p q heq

/-! ## Section 2: Exhaustive Candidate Skeleton Search (`dtSearchSkelStep`) -/

private def dtSearchSkelStep (x : DTSkelEnv × DTSkelState) : Memory.Prog DTSkelState := do
  let _ ← Memory.read x.1.env.bufA.tableBase
  let ok ← dtTestSkelProg
    (⟨x.1.env, x.1.e, x.1.d, x.1.pow2d, x.1.numPairs, x.1.permAns, x.2.skelCode⟩, x.1.powE)
  if ok = 1 then
    dtWriteFoundEntry (x.1, x.2.skelCode)
    pure ⟨x.2.skelCode, 1, 0⟩
  else if x.2.skelCode + 1 < x.1.numSkels then pure ⟨x.2.skelCode + 1, 0, 1⟩
  else pure ⟨x.2.skelCode, 0, 0⟩

private def dtSearchSkelStepSafe (w : ℕ) (x : DTSkelEnv × DTSkelState)
    (s : Memory.State) : Prop :=
  let tArgs : DTCheckPermEnv × ℕ :=
    (⟨x.1.env, x.1.e, x.1.d, x.1.pow2d, x.1.numPairs, x.1.permAns, x.2.skelCode⟩, x.1.powE)
  let ok := (Memory.spec 0).clientResult s (dtTestSkelProg tArgs)
  let s1 := (Memory.spec 0).clientState s (dtTestSkelProg tArgs)
  Fits w 2 ∧ Fits w (x.2.skelCode + 1) ∧ x.1.env.bufA.tableBase < s.frontier ∧
  dtTestSkelProgSafe w tArgs s ∧
  (ok = 1 → dtWriteFoundEntrySafe w (x.1, x.2.skelCode) s1)

private theorem realizes_dtSearchSkelStep : Realizes .exact
    dtSearchSkelStep (appendWords dtSkelEnvWords dtSkelStateWords)
    dtSkelStateWords dtSearchSkelStepSafe (fun _ _ => 0) := by
  unfold dtSearchSkelStep
  realize [realizes_dtTestSkelProg, realizes_dtWriteFoundEntry]
  all_goals
    obtain ⟨h2, hsc, htb, htest, hwr⟩ := h
    first | exact htest | exact hwr hc | omega | fits

private def SearchSkelInv (w mask e d permAns : ℕ) (env : DTPrecompEnv)
    (he2 : 2 ≤ e) (he_eq : e = (maskEdgePairs env.r0 mask).length)
    (s : Memory.State) (st : DTSkelState) (t : Memory.State) : Prop :=
  (st.found = 0 ∨ st.found = 1) ∧ Memory.WellFormed w t ∧
  (st.cont ≠ 0 → st.found = 0 ∧ st.skelCode < (e.choose 2) ^ (2 ^ d - 1) ∧
    t.frontier = s.frontier ∧
    (∀ k ≤ 2 ^ d - 1, t.mem (env.bufC.powSkelArr + k) = (e.choose 2) ^ k) ∧
    DTMaskIn env he_eq permAns (by omega) t ∧
    (∀ sc < st.skelCode, ¬dtSkelCompat he2 mask he_eq sc d)) ∧
  (st.cont = 0 →
    (st.found = 0 → t.frontier = s.frontier ∧ d < optDepth (endsOfMask env.r0 mask)) ∧
    (st.found = 1 → t.frontier = s.frontier + (2 + e + 2 * (2 ^ d - 1) + 2 ^ d) ∧
      DTMaskEntryValid env.r0 env.bufA.tableBase mask d t ∧
      s.frontier ≤ t.mem (env.bufA.tableBase + mask)))

private theorem dtSearchSkel_spec {w baseFront mask e d permAns : ℕ}
    {env : DTPrecompEnv} {s : Memory.State}
    (h2 : Fits w 2) (hwf : Memory.WellFormed w s) (hlay : DTEnvLayout env baseFront)
    (hbf : baseFront ≤ permAns) (hpa_lt : permAns + e ^ e ≤ s.frontier) (he2 : 2 ≤ e)
    (he_le : e ≤ env.maxE) (he_eq : e = (maskEdgePairs env.r0 mask).length) (hd_le : d ≤ env.maxD)
    (hmask : mask < env.numMasks) (hfit_ee : Fits w (e ^ e + 1))
    (hfit_ns : Fits w ((e.choose 2) ^ (2 ^ d - 1) + 1))
    (hfit_fr : Fits w (s.frontier + (2 + e + 2 * (2 ^ d - 1) + 2 ^ d)))
    (hpows : ∀ k ≤ 2 ^ d - 1, s.mem (env.bufC.powSkelArr + k) = (e.choose 2) ^ k)
    (hm_in : DTMaskIn env he_eq permAns (by omega) s) :
    let numSkels := (e.choose 2) ^ (2 ^ d - 1)
    let sEnv : DTSkelEnv := ⟨env, mask, e, d, 2 ^ d, e.choose 2, permAns, e ^ e, numSkels⟩
    let S := {env.bufA.tableBase + mask} ∪ Set.Ico env.bufB.leafSeen (env.bufB.leafSeen + 2 ^ d) ∪
      Set.Ico env.bufB.leafAns (env.bufB.leafAns + 2 ^ d) ∪ {a | s.frontier ≤ a}
    whileSafe (fun (_ : DTSkelEnv) (st : DTSkelState) => st.cont ≠ 0)
      dtSearchSkelStep dtSearchSkelStepSafe w sEnv numSkels ⟨0, 0, 1⟩ s ∧
    Memory.FramedTriple w s (boundedWhile (fun (_ : DTSkelEnv) (st : DTSkelState) => st.cont ≠ 0)
      dtSearchSkelStep sEnv numSkels ⟨0, 0, 1⟩)
      (numSkels * (5 + 2 * e + 9 * 2 ^ d + e ^ e * (4 + 5 * d))) S
      fun res s' => (res.found = 0 ∨ res.found = 1) ∧ Memory.WellFormed w s' ∧
        (res.found = 0 → s'.frontier = s.frontier ∧ d < optDepth (endsOfMask env.r0 mask)) ∧
        (res.found = 1 → s'.frontier = s.frontier + (2 + e + 2 * (2 ^ d - 1) + 2 ^ d) ∧
          DTMaskEntryValid env.r0 env.bufA.tableBase mask d s' ∧
          s.frontier ≤ s'.mem (env.bufA.tableBase + mask)) := by
  intro numSkels sEnv S
  have hnp_le : e.choose 2 ≤ env.maxD := hlay.2.2.2.1 ▸ Nat.choose_le_choose 2 he_le
  have h2d_le : 2 ^ d ≤ 2 ^ env.maxD := by wram_omega
  have h2d_pos := Nat.two_pow_pos d
  let rank (st : DTSkelState) (_ : Memory.State) : ℕ :=
    if st.cont = 0 then 0 else numSkels - st.skelCode
  obtain ⟨hsafe, htri⟩ := boundedWhile_framedTriple_spec (d := sEnv) (a := ⟨0, 0, 1⟩)
    (B := 5 + 2 * e + 9 * 2 ^ d + e ^ e * (4 + 5 * d)) (S := S) (rank := rank)
    (I := SearchSkelInv w mask e d permAns env he2 he_eq s)
    (fun (_ : DTSkelEnv) (st : DTSkelState) => st.cont ≠ 0)
    dtSearchSkelStep dtSearchSkelStepSafe
    (fun st _ hi hr hc => by grind [(hi.2.2.1 hc).2.1])
    (fun st t ⟨_, hwt, hrun, _⟩ hc => by
      obtain ⟨_, hsc_lt, htfr, hpows_t, hmin_t, hnone⟩ := hrun hc
      obtain ⟨hts_safe, hts_tri⟩ := dtTestSkelProg_spec (skelCode := st.skelCode)
        h2 hwt hlay hbf (by omega) he2 he_le he_eq hd_le hfit_ee hpows_t hmin_t
      obtain ⟨ok1, s1, hok_eq, hs1_eq, hts_eq, hts_mod, _, hts_fr, hts_wf, hts_llt, hts_good,
        hts_comp⟩ := hts_tri.exists_eq
      have hp1 : ∀ k ≤ 2 ^ d - 1, s1.mem (env.bufC.powSkelArr + k) = (e.choose 2) ^ k := fun k hk =>
        (hts_mod.mem_eq_of_not_mem (by grind) (by grind)).trans (hpows_t k hk)
      have hm1 : DTMaskIn env he_eq permAns (by omega) s1 := dtMaskIn_of_modifies hmin_t hts_mod
        (by grind) (by grind) (by grind) (by grind) (by omega) fun a ha => by grind
      have hsc_fit : Fits w (st.skelCode + 1) := by fits [hfit_ns]
      have htb_lt : env.bufA.tableBase < t.frontier := by grind
      by_cases hok1 : ok1 = 1
      · obtain ⟨hwr_safe, hwr_tri⟩ := dtWriteFoundEntry_spec (permAns := permAns) (powE := e ^ e)
          (numSkels := numSkels) (skelCode := st.skelCode) h2 hts_wf hlay
          (by grind) he2 he_le he_eq hd_le hmask (hts_fr.symm ▸ htfr.symm ▸ hfit_fr)
          (fun k hk => hp1 k hk.le) hm1.2.1 hm1.2.2.1 hts_llt (hts_good hok1)
        obtain ⟨_, s2, -, -, hwr_eq, -, hs2_fr, hs2_wf, hs2_val, hs2_ptr⟩ := hwr_tri.exists_eq
        refine ⟨⟨h2, hsc_fit, by grind, hts_safe, fun _ => hs1_eq ▸ hwr_safe⟩, ?_⟩
        clear hts_tri hwr_tri
        dsimp only [dtSearchSkelStep, sEnv]
        framed_triple [hok1]
        · exact ⟨⟨.inr rfl, hs2_wf, fun hc' => absurd rfl hc', fun _ =>
              ⟨fun h0 => absurd h0 Nat.one_ne_zero, fun _ =>
                ⟨by grind, hs2_val, by grind⟩⟩⟩, by grind⟩
      · have hbad : ¬dtSkelCompat he2 mask he_eq st.skelCode d := fun h => hok1 (hts_comp h)
        refine ⟨⟨h2, hsc_fit, by grind, hts_safe, fun h => absurd (hok_eq ▸ h) hok1⟩, ?_⟩
        clear hts_tri
        dsimp only [dtSearchSkelStep, sEnv]
        framed_triple [hok1]
        · exact ⟨⟨.inl rfl, hts_wf, fun _ => ⟨rfl, ‹_›, hts_fr.trans htfr, hp1, hm1,
              fun sc hsc => if heq : sc = st.skelCode then heq ▸ hbad
                else hnone sc (by grind)⟩,
            fun hc' => absurd hc' Nat.one_ne_zero⟩, by grind⟩
        · have hlt_opt : d < optDepth (endsOfMask env.r0 mask) := by
            by_contra hge
            obtain ⟨sc, _, hcompat⟩ := dtExistsGoodSkel he2 he_eq (Nat.le_of_not_lt hge)
            exact if heq : sc = st.skelCode then hbad (heq ▸ hcompat)
              else hnone sc (by omega) hcompat
          exact ⟨⟨.inl rfl, hts_wf, fun hc' => absurd rfl hc', fun _ =>
              ⟨fun _ => ⟨hts_fr.trans htfr, hlt_opt⟩, fun h1 => absurd h1 Nat.zero_ne_one⟩⟩,
            by grind⟩)
    ⟨.inl rfl, hwf, fun _ => ⟨rfl, Nat.pow_pos (Nat.choose_pos he2), rfl, hpows, hm_in,
        fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun hc => absurd hc Nat.one_ne_zero⟩
    (fuel := numSkels) (by grind)
  exact ⟨hsafe, (htri.weaken (fun a ha => by grind)
    fun _ _ ⟨hnc, h01, hwf', _, hdone⟩ _ => ⟨h01, hwf', hdone (by omega)⟩).mono
    (by grind) fun _ _ => id⟩

/-! ## Section 3: Permutation-Answer Table Construction (`dtPermAnsStep`) -/

private def dtDecodePermStep : DTDecodePermEnv × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (dEnv, (k, acc)) => do
    let pw ← Memory.read (dEnv.powEArr + k)
    let d := (dEnv.code / pw) % dEnv.e
    let s ← Memory.read (dEnv.seenArr + d)
    Memory.write (dEnv.rankArr + k) d
    Memory.write (dEnv.orderArr + d) k
    Memory.write (dEnv.seenArr + d) 1
    if s = 1 then pure (k + 1, 0) else pure (k + 1, acc)

private def dtDecodePermStepSafe (w : ℕ) : DTDecodePermEnv × (ℕ × ℕ) → Memory.State → Prop
  | (dEnv, (k, acc)), s =>
    Fits w 2 ∧ 1 ≤ dEnv.e ∧ Fits w (k + 1) ∧ s.mem (dEnv.powEArr + k) ≠ 0 ∧
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (dtDecodePermStep (dEnv, (k, acc))))

private theorem realizes_dtDecodePermStep : Realizes .exact
    dtDecodePermStep (appendWords dtDecodePermEnvWords WordEncoding.encode)
    WordEncoding.encode dtDecodePermStepSafe (fun _ _ => 0) := by
  unfold dtDecodePermStep
  realize with hv'
  all_goals
    rcases d with ⟨dEnv, k, acc⟩
    try dsimp only at ⊢
    obtain ⟨h2, he, hidx, hnz, _⟩ := h
    rcases hv' with ⟨h1', h2', ⟨h3', _⟩, ⟨h4', _⟩, ⟨h5', _⟩, _⟩
    dsimp only [StateTransitionSpec.stepFn, Memory.step_read, Memory.step_write,
      Memory.valid] at h1' h2' h3' h4' h5'
    first | exact hnz | omega | fits [hmem.frontier_fits]

private theorem dtDecodePerm_loop_spec {w e powEArr rankArr orderArr seenArr code : ℕ}
    {s : Memory.State} (h2 : Fits w 2) (hwf : Memory.WellFormed w s)
    (he1 : 1 ≤ e) (he_fit : Fits w (e + 1))
    (hpe : powEArr + (e + 1) ≤ s.frontier) (hra : rankArr + e ≤ s.frontier)
    (hoa : orderArr + e ≤ s.frontier) (hsa : seenArr + e ≤ s.frontier)
    (hp_r : powEArr + (e + 1) ≤ rankArr ∨ rankArr + e ≤ powEArr)
    (hp_o : powEArr + (e + 1) ≤ orderArr ∨ orderArr + e ≤ powEArr)
    (hp_s : powEArr + (e + 1) ≤ seenArr ∨ seenArr + e ≤ powEArr)
    (hr_o : rankArr + e ≤ orderArr ∨ orderArr + e ≤ rankArr)
    (hr_s : rankArr + e ≤ seenArr ∨ seenArr + e ≤ rankArr)
    (ho_s : orderArr + e ≤ seenArr ∨ seenArr + e ≤ orderArr)
    (hpow : ∀ k ≤ e, s.mem (powEArr + k) = e ^ k)
    (hseen0 : ∀ d < e, s.mem (seenArr + d) = 0) :
    let env : DTDecodePermEnv := ⟨powEArr, rankArr, orderArr, seenArr, e, code⟩
    let S := Set.Ico rankArr (rankArr + e) ∪ Set.Ico orderArr (orderArr + e) ∪
      Set.Ico seenArr (seenArr + e)
    iterationSafe dtDecodePermStep dtDecodePermStepSafe w env e (0, 1) s ∧
    Memory.FramedTriple w s (iterate dtDecodePermStep env e (0, 1)) (6 * e) S fun res s' =>
      s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧
      (res.2 ≠ 0 ↔ CodeIsPerm e code) ∧
      (∀ hcp : CodeIsPerm e code, ∀ rk (hrk : rk < e),
        s'.mem (orderArr + rk) = ((permOfCode he1 code hcp).symm ⟨rk, hrk⟩).val) := by
  intro env S
  let dig (k : ℕ) := (code / e ^ k) % e
  let prefOk (k : ℕ) := ∀ j₁ < k, ∀ j₂ < k, j₁ ≠ j₂ → dig j₁ ≠ dig j₂
  let inv (k : ℕ) (st : ℕ × ℕ) (t : Memory.State) : Prop := st.1 = k ∧ t.frontier = s.frontier ∧
    Memory.WellFormed w t ∧ (∀ d < e, t.mem (seenArr + d) = 1 ↔ ∃ j < k, dig j = d) ∧
    (∀ d < e, t.mem (seenArr + d) = 0 ∨ t.mem (seenArr + d) = 1) ∧
    (st.2 ≠ 0 ↔ prefOk k) ∧ (prefOk k → ∀ j < k, t.mem (orderArr + dig j) = j)
  have hstep : ∀ k < e, ∀ st t, inv k st t → Memory.Modifies S s t →
      dtDecodePermStepSafe w (env, st) t ∧
      Memory.FramedTriple w t (dtDecodePermStep (env, st)) 5 S (inv (k + 1)) := by
    intro k hk ⟨sidx, sacc⟩ t ⟨hidx, htfr, hwt, hseen_iff, hseen_01, hacc_iff, hord_k⟩ htmod
    dsimp only at hidx
    subst sidx
    have hpow_k : t.mem (powEArr + k) = e ^ k :=
      (htmod.mem_eq_of_not_mem (by omega) (by grind)).trans (hpow k hk.le)
    have hdk_lt : dig k < e := Nat.mod_lt _ he1
    have htri_raw : Memory.FramedTriple w t (dtDecodePermStep (env, (k, sacc))) 5 S fun a' t' =>
        a' = (if t.mem (seenArr + dig k) = 1 then (k + 1, 0) else (k + 1, sacc)) ∧
        t'.frontier = s.frontier ∧
        t'.mem = Function.update (Function.update (Function.update t.mem (rankArr + k) (dig k))
          (orderArr + dig k) k) (seenArr + dig k) 1 := by
      dsimp only [dtDecodePermStep, env]
      dsimp only [dig] at hdk_lt
      have : Fits w (code / e ^ k % e) := by fits
      have : Fits w k := by fits
      framed_triple [hpow_k] <;> exact ⟨by grind, htfr, rfl⟩
    refine ((htri_raw.wellFormed hwt).mono le_rfl
      fun a' t' ⟨⟨hres, ht'fr, ht'mem⟩, hwf'⟩ => ?_).safe_and fun hv =>
      ⟨h2, he1, by fits, hpow_k ▸ Nat.ne_of_gt (Nat.pow_pos he1), hv⟩
    have hmem_s {d} (hd : d < e) : t'.mem (seenArr + d) =
        if d = dig k then 1 else t.mem (seenArr + d) := by
      rw [ht'mem]
      split_ifs <;> update_simp
    refine ⟨by grind, ht'fr, hwf', fun d hd => if hdd : d = dig k then
        ⟨fun _ => ⟨k, by omega, hdd.symm⟩, fun _ => by grind [hmem_s hd]⟩
      else by
        rw [hmem_s hd, ite_eq_right hdd, hseen_iff d hd]
        exact ⟨fun ⟨j, hj, h⟩ => ⟨j, by omega, h⟩, fun ⟨j, hj, h⟩ => ⟨j, by grind, h⟩⟩,
      fun d hd => by grind [hmem_s hd, hseen_01 d hd], ?_, fun hok j hj => ?_⟩
    · by_cases hseen1 : t.mem (seenArr + dig k) = 1
      · obtain ⟨j, hj, hjd⟩ := (hseen_iff (dig k) hdk_lt).mp hseen1
        simp only [hres, hseen1, ↓reduceIte, ne_eq, not_true_eq_false, false_iff]
        exact fun hok => hok j (by omega) k (by omega) (by omega) hjd
      · simp only [hres, hseen1, ↓reduceIte, hacc_iff]
        have hno : ∀ j < k, dig j ≠ dig k :=
          fun j hj h => hseen1 ((hseen_iff _ hdk_lt).mpr ⟨j, hj, h⟩)
        exact ⟨fun hp j₁ hj₁ j₂ hj₂ hne => by grind,
          fun hp _ hj₁ _ hj₂ => hp _ (by omega) _ (by omega)⟩
    · rw [ht'mem]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjk | rfl
      · have hne : dig j ≠ dig k := hok j (by omega) k (by omega) (by omega)
        have hdj_lt : dig j < e := Nat.mod_lt _ he1
        update_simp
        exact hord_k (fun _ hj₁ _ hj₂ => hok _ (by omega) _ (by omega)) j hjk
      · update_simp
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate (a₀ := (0, 1)) (Q := inv e) inv
    ⟨rfl, rfl, hwf, fun d hd => ⟨fun h => by grind, fun ⟨_, hj, _⟩ => by omega⟩,
      fun d hd => .inl (hseen0 d hd), by simp [prefOk], fun _ _ hj => by omega⟩
    hstep fun _ _ h _ => h
  exact ⟨hsafe, hloop.mono (by omega) fun _ _ ⟨_, hfr, hwf', _, _, hacc, hord⟩ =>
    ⟨hfr, hwf', hacc, fun hcp rk hrk => by
      have hdig : dig ((permOfCode he1 code hcp).symm ⟨rk, hrk⟩).val = rk := by
        grind [(permOfCode he1 code hcp).apply_symm_apply ⟨rk, hrk⟩]
      simpa only [hdig] using hord hcp _ ((permOfCode he1 code hcp).symm ⟨rk, hrk⟩).isLt⟩⟩

private def dtPermAnsStep : (DTPrecompEnv × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((env, e, permAns), k) => do
    let _ ← Memory.read env.bufC.powEArr
    let _ ← fillConstProg env.bufC.seenArr 0 e
    let ok ← iterate dtDecodePermStep
      ⟨env.bufC.powEArr, env.bufB.rankArr, env.bufB.orderArr,
        env.bufC.seenArr, e, k⟩ e (0, 1)
    if ok.2 = 0 then
      Memory.write (permAns + k) 0
      pure (k + 1)
    else
      let m ← dtKruskalMaskProg ⟨env.r0, e, env.bufA.edgeU, env.bufA.edgeV,
        env.bufB.orderArr, env.bufC.compArr⟩
      Memory.write (permAns + k) (m + 1)
      pure (k + 1)

private def dtPermAnsStepSafe (w : ℕ) : (DTPrecompEnv × ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((env, e, permAns), k), s =>
    let s1 := (Memory.spec 0).clientState s (fillConstProg env.bufC.seenArr 0 e)
    let dec := iterate dtDecodePermStep
      ⟨env.bufC.powEArr, env.bufB.rankArr, env.bufB.orderArr, env.bufC.seenArr, e, k⟩ e (0, 1)
    let ok := (Memory.spec 0).clientResult s1 dec
    let s2 := (Memory.spec 0).clientState s1 dec
    let kArgs : DTKruskalProgArgs := ⟨env.r0, e, env.bufA.edgeU, env.bufA.edgeV,
      env.bufB.orderArr, env.bufC.compArr⟩
    let m := (Memory.spec 0).clientResult s2 (dtKruskalMaskProg kArgs)
    Fits w 2 ∧ Fits w (k + 1) ∧ Fits w (permAns + k) ∧
    env.bufC.powEArr < s.frontier ∧ env.bufC.seenArr + e ≤ s.frontier ∧
    permAns + k < s2.frontier ∧
    iterationSafe dtDecodePermStep dtDecodePermStepSafe w
      ⟨env.bufC.powEArr, env.bufB.rankArr, env.bufB.orderArr, env.bufC.seenArr, e, k⟩ e (0, 1) s1 ∧
    (ok.2 ≠ 0 → dtKruskalMaskProgSafe w kArgs s2 ∧ Fits w (m + 1) ∧
      permAns + k < ((Memory.spec 0).clientState s2 (dtKruskalMaskProg kArgs)).frontier)

private theorem realizes_dtPermAnsStep : Realizes .exact
    dtPermAnsStep (appendWords (appendWords dtPrecompEnvWords
      (appendWords wordWords wordWords)) WordEncoding.encode)
    WordEncoding.encode dtPermAnsStepSafe (fun _ _ => 0) := by
  unfold dtPermAnsStep
  realize [realizes_fillConstProg, realizes_dtDecodePermStep, realizes_dtKruskalMaskProg]
  all_goals
    obtain ⟨h2, hidx, hpa, hpe, hsa, hps2, hdec, hbr⟩ := h
    first
    | exact hsa | exact iterationSafe_imp hdec (fun _ => rfl) (fun _ _ hs => hs)
    | exact (hbr hc).1 | exact (hbr hc).2.1 | fits

private def PermAnsInv (w mask e permAns : ℕ) (env : DTPrecompEnv)
    (he2 : 2 ≤ e) (he_eq : e = (maskEdgePairs env.r0 mask).length)
    (s : Memory.State) (k st : ℕ) (t : Memory.State) : Prop :=
  (st = k ∧ t.frontier = s.frontier ∧
    ∀ code < k, ∀ (_ : code < e ^ e),
      (t.mem (permAns + code) = 0 ↔ ¬CodeIsPerm e code) ∧ ∀ hcp : CodeIsPerm e code,
        let σ := (Fin.castOrderIso he_eq).toEquiv
        let p' := σ.symm.trans ((permOfCode (by omega : 1 ≤ e) code hcp).trans σ)
        t.mem (permAns + code) =
          maskOfFinset (Cslib.Multigraph.msf (endsOfMask env.r0 mask) p' Finset.univ) + 1) ∧
  Memory.WellFormed w t

private theorem PermAnsInv.write_entry {w baseFront mask e permAns k val : ℕ}
    {env : DTPrecompEnv} {he2 : 2 ≤ e} {he_eq : e = (maskEdgePairs env.r0 mask).length}
    {s t u : Memory.State} (hlay : DTEnvLayout env baseFront) (hbf : baseFront ≤ permAns)
    (hpa_lt : permAns + e ^ e ≤ s.frontier) (hk : k < e ^ e)
    (hinv : PermAnsInv w mask e permAns env he2 he_eq s k k t)
    (hu_fr : u.frontier = s.frontier) (hu_wf : Memory.WellFormed w u)
    (hu_mod : Memory.Modifies
      (Set.Ico env.bufB.rankArr (env.bufB.rankArr + env.maxE) ∪
        Set.Ico env.bufB.orderArr (env.bufB.orderArr + env.maxE) ∪
        Set.Ico env.bufC.seenArr (env.bufC.seenArr + env.maxE) ∪
        Set.Ico env.bufC.compArr (env.bufC.compArr + env.r0)) t u)
    (hval_fit : Fits w val)
    (hk_val : (val = 0 ↔ ¬CodeIsPerm e k) ∧ ∀ hcp : CodeIsPerm e k,
      let σ := (Fin.castOrderIso he_eq).toEquiv
      val = maskOfFinset (Cslib.Multigraph.msf (endsOfMask env.r0 mask)
        (σ.symm.trans ((permOfCode (by omega : 1 ≤ e) k hcp).trans σ)) Finset.univ) + 1) :
    PermAnsInv w mask e permAns env he2 he_eq s (k + 1) (k + 1)
      ⟨Function.update u.mem (permAns + k) val, u.frontier⟩ := by
  obtain ⟨⟨-, htfr, hprev⟩, -⟩ := hinv
  refine ⟨⟨rfl, hu_fr, fun code _ hc2 => if hck : code < k then by
      update_simp
      simpa only [hu_mod.mem_eq_of_not_mem (a := permAns + code) (by omega) (by grind)] using
        hprev code hck hc2
    else by
      obtain rfl : code = k := by omega
      update_simp
      exact hk_val⟩,
    hu_wf.frontier_fits, fun a => by
      by_cases ha : a = permAns + k
      · subst ha
        update_simp
        exact hval_fit
      · update_simp
        exact hu_wf.mem_fits a⟩

private theorem dtPermAns_loop_spec {w baseFront mask e permAns : ℕ}
    {env : DTPrecompEnv} {s : Memory.State}
    (h2 : Fits w 2) (hwf : Memory.WellFormed w s)
    (hlay : DTEnvLayout env baseFront) (hbf : baseFront ≤ permAns)
    (he2 : 2 ≤ e) (he_le : e ≤ env.maxE) (he_eq : e = (maskEdgePairs env.r0 mask).length)
    (hpa_lt : permAns + e ^ e ≤ s.frontier) (hfit_ee : Fits w (e ^ e + 1))
    (hpow : ∀ j ≤ e, s.mem (env.bufC.powEArr + j) = e ^ j)
    (hends : ∀ j (hj : j < (maskEdgePairs env.r0 mask).length),
      s.mem (env.bufA.edgeU + j) = (maskEdgePairs env.r0 mask)[j].1.val ∧
      s.mem (env.bufA.edgeV + j) = (maskEdgePairs env.r0 mask)[j].2.val) :
    let S := Set.Ico env.bufB.rankArr (env.bufB.rankArr + env.maxE) ∪
      Set.Ico env.bufB.orderArr (env.bufB.orderArr + env.maxE) ∪
      Set.Ico env.bufC.seenArr (env.bufC.seenArr + env.maxE) ∪
      Set.Ico env.bufC.compArr (env.bufC.compArr + env.r0) ∪ Set.Ico permAns (permAns + e ^ e)
    iterationSafe dtPermAnsStep dtPermAnsStepSafe w (env, e, permAns) (e ^ e) 0 s ∧
    Memory.FramedTriple w s (iterate dtPermAnsStep (env, e, permAns) (e ^ e) 0)
      (e ^ e * (2 + 7 * e + env.r0 + e * (5 + 2 * env.r0))) S fun res s' =>
      res = e ^ e ∧ s'.frontier = s.frontier ∧ Memory.WellFormed w s' ∧ ∀ code < e ^ e,
        (s'.mem (permAns + code) = 0 ↔ ¬CodeIsPerm e code) ∧ ∀ hcp : CodeIsPerm e code,
          let σ := (Fin.castOrderIso he_eq).toEquiv
          let p' := σ.symm.trans ((permOfCode (by omega : 1 ≤ e) code hcp).trans σ)
          s'.mem (permAns + code) =
            maskOfFinset (Cslib.Multigraph.msf (endsOfMask env.r0 mask) p' Finset.univ) + 1 := by
  intro S
  have he_le_ee := (dtPow_le_self_bounds he2).1
  have h2e_le_ee := Nat.pow_le_pow_left he2 e
  have hfit_e1 : Fits w (e + 1) := by fits
  let S_work := Set.Ico env.bufB.rankArr (env.bufB.rankArr + env.maxE) ∪
    Set.Ico env.bufB.orderArr (env.bufB.orderArr + env.maxE) ∪ Set.Ico env.bufC.seenArr
      (env.bufC.seenArr + env.maxE) ∪ Set.Ico env.bufC.compArr (env.bufC.compArr + env.r0)
  have hfc_sub_w : Set.Ico env.bufC.seenArr (env.bufC.seenArr + e) ⊆ S_work := fun _ ha => by grind
  have hdec_sub_w : (Set.Ico env.bufB.rankArr (env.bufB.rankArr + e) ∪
      Set.Ico env.bufB.orderArr (env.bufB.orderArr + e) ∪
      Set.Ico env.bufC.seenArr (env.bufC.seenArr + e)) ⊆ S_work := fun a ha => by grind
  have hkr_sub_w : Set.Ico env.bufC.compArr (env.bufC.compArr + env.r0) ⊆ S_work := fun _ => .inr
  let kArgs : DTKruskalProgArgs :=
    ⟨env.r0, e, env.bufA.edgeU, env.bufA.edgeV, env.bufB.orderArr, env.bufC.compArr⟩
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate (body := dtPermAnsStep)
    (safe := dtPermAnsStepSafe) (d := (env, e, permAns)) (n := e ^ e) (a₀ := 0)
    (c := 2 + 7 * e + env.r0 + e * (5 + 2 * env.r0)) (S := S)
    (PermAnsInv w mask e permAns env he2 he_eq s)
    ⟨⟨rfl, rfl, fun _ hc => absurd hc (Nat.not_lt_zero _)⟩, hwf⟩
    (fun k hk st t hinv htmod => by
      have ⟨⟨hidx, htfr, _⟩, hwt⟩ := hinv
      subst st
      obtain ⟨_, s1, -, hs1_def, hfc_eq, hfc_mod, hfc_fr, hfc_wf, hfc_arr⟩ :=
        (fillConstProg_spec (base := env.bufC.seenArr) (val := 0) (count := e)
          hwt (by fits) (by fits) (by grind)).exists_eq
      have hpow_s1 : ∀ j ≤ e, s1.mem (env.bufC.powEArr + j) = e ^ j := fun j hj =>
        ((htmod.trans (hfc_mod.mono (hfc_sub_w.trans Set.subset_union_left))).mem_eq_of_not_mem
          (by grind) (by grind)).trans (hpow j hj)
      obtain ⟨hdec_safe, hdec_tri⟩ := dtDecodePerm_loop_spec
        (powEArr := env.bufC.powEArr) (rankArr := env.bufB.rankArr) (orderArr := env.bufB.orderArr)
        (seenArr := env.bufC.seenArr) (code := k) h2 hfc_wf (by omega) hfit_e1
        (by grind) (by grind) (by grind) (by grind) (.inr (by grind)) (.inr (by grind))
        (.inr (by grind)) (.inl (by grind)) (.inl (by grind)) (.inl (by grind)) hpow_s1 hfc_arr
      obtain ⟨ok, s2, hok_def, hs2_def, hdec_eq, hdec_mod, hdec_fr, hdec_wf, hdec_acc, hdec_ord⟩ :=
        hdec_tri.exists_eq
      have hs2_fr : s2.frontier = s.frontier := hdec_fr.trans (hfc_fr.trans htfr)
      have hts2_mod : Memory.Modifies S_work t s2 :=
        (hfc_mod.mono hfc_sub_w).trans (hdec_mod.mono hdec_sub_w)
      have hpe_lt : env.bufC.powEArr < t.frontier := by grind
      by_cases hok0 : ok.2 = 0
      · have hncp : ¬CodeIsPerm e k := fun h => absurd hok0 (hdec_acc.mpr h)
        refine ⟨⟨h2, by fits, by fits, hpe_lt, by grind, hs1_def ▸ hs2_def ▸ by omega,
            hs1_def ▸ hdec_safe, fun hnz => absurd (hs1_def ▸ hok_def ▸ hok0) hnz⟩, ?_⟩
        clear hdec_tri
        dsimp only [dtPermAnsStep]
        framed_triple [hok0]
        exact PermAnsInv.write_entry (val := 0) hlay hbf hpa_lt hk hinv hs2_fr hdec_wf hts2_mod
          (by fits) ⟨⟨fun _ => hncp, fun _ => rfl⟩, fun hcp => absurd hcp hncp⟩
      · have hcp : CodeIsPerm e k := hdec_acc.mp hok0
        let σ : Fin e ≃ Fin (maskEdgePairs env.r0 mask).length := (Fin.castOrderIso he_eq).toEquiv
        let ends : Fin e → Sym2 (Fin env.r0) := fun i => endsOfMask env.r0 mask (σ i)
        let p := permOfCode (by omega : 1 ≤ e) k hcp
        have hmod_s2 := htmod.trans (hts2_mod.mono Set.subset_union_left)
        have hnotS {a} (ha : a < env.bufB.rankArr) : a ∉ S := by
          simp only [S, Set.mem_union, Set.mem_Ico]
          grind
        have hend_s2 {i} (hi : i < e) := And.intro
          ((hmod_s2.mem_eq_of_not_mem (a := env.bufA.edgeU + i) (by grind)
            (hnotS (by grind))).trans (hends i (he_eq ▸ hi)).1)
          ((hmod_s2.mem_eq_of_not_mem (a := env.bufA.edgeV + i) (by grind)
            (hnotS (by grind))).trans (hends i (he_eq ▸ hi)).2)
        have hkr_safe : dtKruskalMaskProgSafe w kArgs s2 := (dtKruskalMaskProgSafe_iff _ _ _).mpr
          ⟨h2, hwf.frontier_fits.of_le (by grind), hfit_e1,
            hfit_ee.of_le (h2e_le_ee.trans (Nat.le_succ _)), by grind, by grind, by grind,
            by grind, .inr (by grind), .inr (by grind), .inr (by grind),
            fun rk hrk => (hdec_ord hcp rk hrk).trans_lt (p.symm ⟨rk, hrk⟩).isLt,
            fun i hi => ⟨(hend_s2 hi).1.symm ▸ (maskEdgePairs env.r0 mask)[i].1.isLt,
              (hend_s2 hi).2.symm ▸ (maskEdgePairs env.r0 mask)[i].2.isLt⟩⟩
        obtain ⟨m, s3, hm_def, hs3_def, hkr_eq, hs3_mod, hm_eq, hs3_fr, hs3_wf⟩ :=
          (dtKruskalMaskProg_spec hdec_wf hkr_safe p (hdec_ord hcp) ends fun i =>
            ⟨(maskEdgePairs env.r0 mask)[(σ i).val].1, (maskEdgePairs env.r0 mask)[(σ i).val].2,
              rfl, (hend_s2 i.isLt).1, (hend_s2 i.isLt).2⟩).exists_eq
        have hfit_m1 : Fits w (m + 1) :=
          hm_eq ▸ by fits [maskOfFinset_lt (Cslib.Multigraph.msf ends p Finset.univ), h2e_le_ee]
        refine ⟨⟨h2, by fits, by fits, by grind, by grind, hs1_def ▸ hs2_def ▸ by omega,
            hs1_def ▸ hdec_safe, fun _ => hs1_def ▸ hs2_def ▸ ⟨hkr_safe, hm_def ▸ hfit_m1,
              hs3_def ▸ by grind⟩⟩, ?_⟩
        clear hdec_tri
        dsimp only [dtPermAnsStep, kArgs] at hkr_eq ⊢
        framed_triple [hok0]
        exact PermAnsInv.write_entry (val := m + 1) hlay hbf hpa_lt hk hinv (hs3_fr.trans hs2_fr)
          hs3_wf (hts2_mod.trans (hs3_mod.mono hkr_sub_w)) hfit_m1
          ⟨⟨fun h => by omega, fun h => absurd hcp h⟩, fun hcp' => by
            rw [show permOfCode (by omega : 1 ≤ e) k hcp' = p from Equiv.ext fun _ => Fin.ext rfl,
              hm_eq, dtMaskOfFinset_msf_cast he_eq ends (endsOfMask env.r0 mask) (fun _ => rfl) p]⟩)
    fun _ _ h _ => h
  exact ⟨hsafe, hloop.mono (Nat.mul_comm _ _).le fun _ _ hpost =>
    ⟨hpost.1.1, hpost.1.2.1, hpost.2, fun code hc => hpost.1.2.2 code hc hc⟩⟩

/-! ## Section 4: Iterative Deepening and Per-Mask Driver (`dtBuildAndSearchProg`) -/

private def dtTryDepthStep (x : DTDepthEnv × DTDepthState) : Memory.Prog DTDepthState := do
  let pow2d := 1 <<< x.2.d
  let _ ← dtFillPowProg ⟨x.1.env.bufC.powSkelArr, x.1.numPairs, pow2d - 1⟩
  let numSkels ← Memory.read (x.1.env.bufC.powSkelArr + (pow2d - 1))
  let sr ← boundedWhile (fun (_ : DTSkelEnv) (st : DTSkelState) => st.cont ≠ 0)
    dtSearchSkelStep ⟨x.1.env, x.1.mask, x.1.e, x.2.d, pow2d, x.1.numPairs, x.1.permAns,
      x.1.powE, numSkels⟩ numSkels ⟨0, 0, 1⟩
  if sr.found = 1 then pure ⟨x.2.d, 1⟩ else pure ⟨x.2.d + 1, 0⟩

private def dtTryDepthWhile (d : DTDepthEnv × ℕ) : Memory.Prog DTDepthState :=
  boundedWhile (fun (_ : DTDepthEnv × ℕ) (st : DTDepthState) => st.found = d.2)
    (fun x => dtTryDepthStep (x.1.1, x.2)) d (d.1.env.maxD + 1) ⟨0, 0⟩

private def dtTryDepthStepSafe (w : ℕ) (x : DTDepthEnv × DTDepthState)
    (s : Memory.State) : Prop :=
  let pow2d := 1 <<< x.2.d
  let pArgs : DTPowArgs := ⟨x.1.env.bufC.powSkelArr, x.1.numPairs, pow2d - 1⟩
  let s1 := (Memory.spec 0).clientState s (dtFillPowProg pArgs)
  let sEnv : DTSkelEnv := ⟨x.1.env, x.1.mask, x.1.e, x.2.d, pow2d, x.1.numPairs, x.1.permAns,
    x.1.powE, s1.mem (x.1.env.bufC.powSkelArr + (pow2d - 1))⟩
  Fits w 2 ∧ Fits w pow2d ∧ 1 ≤ pow2d ∧ Fits w (x.2.d + 1) ∧
  Fits w (x.1.env.bufC.powSkelArr + (pow2d - 1)) ∧ dtFillPowProgSafe w pArgs s ∧
  x.1.env.bufC.powSkelArr + (pow2d - 1) < s1.frontier ∧
  whileSafe (fun (_ : DTSkelEnv) (st : DTSkelState) => st.cont ≠ 0)
    dtSearchSkelStep dtSearchSkelStepSafe w sEnv sEnv.numSkels ⟨0, 0, 1⟩ s1

set_option realize.tidy true in
private theorem realizes_dtTryDepthStep : Realizes .exact
    dtTryDepthStep (appendWords dtDepthEnvWords dtDepthStateWords)
    dtDepthStateWords dtTryDepthStepSafe (fun _ _ => 0) := by
  unfold dtTryDepthStep
  set_option realize.stageLoopEnv true in
  realize [realizes_dtFillPowProg, realizes_dtSearchSkelStep]
  all_goals
    obtain ⟨h2, hp2, h1p, hd1, hps, hpow, hlt, hw⟩ := h
    first | exact fun _ => hw | fits [hps, h2]

private theorem dtTryDepthStep_cost_pos (x : DTDepthEnv × DTDepthState) (s : Memory.State) :
    1 ≤ memoryCost (dtTryDepthStep x) s := by
  unfold dtTryDepthStep
  prog_cost

private theorem realizes_dtTryDepthWhile : Realizes .exact dtTryDepthWhile
    (appendWords dtDepthEnvWords wordWords) dtDepthStateWords
    (fun w (d : DTDepthEnv × ℕ) s =>
      whileSafe (fun (d' : DTDepthEnv × ℕ) (st : DTDepthState) => st.found = d'.2)
        (fun x => dtTryDepthStep (x.1.1, x.2)) (fun w x s => dtTryDepthStepSafe w (x.1.1, x.2) s)
        w d (d.1.env.maxD + 1) ⟨0, 0⟩ s)
    (fun _ _ => 0) := by
  have hstep : Realizes .exact (fun x : (DTDepthEnv × ℕ) × DTDepthState =>
      dtTryDepthStep (x.1.1, x.2))
      (appendWords (appendWords dtDepthEnvWords wordWords) dtDepthStateWords)
      dtDepthStateWords (fun w x s => dtTryDepthStepSafe w (x.1.1, x.2) s) (fun _ _ => 0) := by
    realize [realizes_dtTryDepthStep]
    exact h
  have hpos : ∀ (x : (DTDepthEnv × ℕ) × DTDepthState) (s : Memory.State),
      1 ≤ memoryCost (dtTryDepthStep (x.1.1, x.2)) s := fun x s => dtTryDepthStep_cost_pos _ s
  unfold dtTryDepthWhile
  realize [hstep]
  exact fun _ => whileSafe_imp
    (fun (d' : DTDepthEnv × ℕ) (st : DTDepthState) => st.found = d'.2)
    (fun (_ : DTDepthEnv × ℕ) (st : DTDepthState) => st.found = d.2)
    (fun _ => Iff.rfl) (fun _ => rfl) (fun _ _ _ hs => hs) h

private def TryDepthInv (w mask e : ℕ) (env : DTPrecompEnv) (s : Memory.State)
    (st : DTDepthState) (t : Memory.State) : Prop :=
  let optD := optDepth (endsOfMask env.r0 mask)
  let S := {env.bufA.tableBase + mask} ∪
    Set.Ico env.bufB.leafSeen (env.bufB.leafSeen + 2 ^ env.maxD) ∪
    Set.Ico env.bufB.leafAns (env.bufB.leafAns + 2 ^ env.maxD) ∪
    Set.Ico env.bufC.powSkelArr (env.bufC.powSkelArr + 2 ^ env.maxD) ∪ {a | s.frontier ≤ a}
  (st.found = 0 ∨ st.found = 1) ∧
  (st.found = 0 → st.d ≤ optD ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
    Memory.Modifies S s t) ∧
  (st.found = 1 → st.d = optD ∧ s.frontier ≤ t.frontier ∧
    t.frontier ≤ s.frontier + (2 + e + 2 * (2 ^ env.maxD - 1) + 2 ^ env.maxD) ∧
    Memory.WellFormed w t ∧ DTMaskEntryValid env.r0 env.bufA.tableBase mask optD t ∧
    s.frontier ≤ t.mem (env.bufA.tableBase + mask))

private theorem dtTryDepth_spec {w baseFront mask e permAns : ℕ}
    {env : DTPrecompEnv} {s : Memory.State}
    (h2 : Fits w 2) (hwf : Memory.WellFormed w s)
    (hlay : DTEnvLayout env baseFront) (hbf : baseFront ≤ permAns)
    (hpa_lt : permAns + e ^ e ≤ s.frontier)
    (he2 : 2 ≤ e) (he_le : e ≤ env.maxE) (he_eq : e = (maskEdgePairs env.r0 mask).length)
    (hmask : mask < env.numMasks) (hfit_ee : Fits w (e ^ e + 1))
    (hfit_ns : Fits w ((e.choose 2) ^ (2 ^ env.maxD - 1) + 1))
    (hfit_fr : Fits w (s.frontier + (2 + e + 2 * (2 ^ env.maxD - 1) + 2 ^ env.maxD)))
    (hm_in : DTMaskIn env he_eq permAns (by omega) s) :
    let dEnv : DTDepthEnv := ⟨env, mask, e, e.choose 2, permAns, e ^ e⟩
    let optD := optDepth (endsOfMask env.r0 mask)
    let maxNumSkels := (e.choose 2) ^ (2 ^ env.maxD - 1)
    let S := {env.bufA.tableBase + mask} ∪
      Set.Ico env.bufB.leafSeen (env.bufB.leafSeen + 2 ^ env.maxD) ∪
      Set.Ico env.bufB.leafAns (env.bufB.leafAns + 2 ^ env.maxD) ∪
      Set.Ico env.bufC.powSkelArr (env.bufC.powSkelArr + 2 ^ env.maxD) ∪ {a | s.frontier ≤ a}
    whileSafe (fun (_ : DTDepthEnv) (st : DTDepthState) => st.found = 0)
      dtTryDepthStep dtTryDepthStepSafe w dEnv (env.maxD + 1) ⟨0, 0⟩ s ∧
    Memory.FramedTriple w s (dtTryDepthWhile (dEnv, 0)) ((env.maxD + 1) * (2 * 2 ^ env.maxD + 1 +
        maxNumSkels * (5 + 2 * e + 9 * 2 ^ env.maxD + e ^ e * (4 + 5 * env.maxD)))) S
      fun res s' => res.found = 1 ∧ res.d = optD ∧ s.frontier ≤ s'.frontier ∧
        s'.frontier ≤ s.frontier + (2 + e + 2 * (2 ^ env.maxD - 1) + 2 ^ env.maxD) ∧
        Memory.WellFormed w s' ∧ DTMaskEntryValid env.r0 env.bufA.tableBase mask optD s' ∧
        s.frontier ≤ s'.mem (env.bufA.tableBase + mask) := by
  intro dEnv optD maxNumSkels S
  have hnp_pos : 1 ≤ e.choose 2 := Nat.choose_pos he2
  have hnp_le : e.choose 2 ≤ env.maxD := hlay.2.2.2.1 ▸ Nat.choose_le_choose 2 he_le
  have hopt_le : optD ≤ env.maxD :=
    (optDepth_le_pairs (endsOfMask env.r0 mask)).trans (he_eq ▸ hnp_le)
  let C_depth := 2 * 2 ^ env.maxD + 1 +
    maxNumSkels * (5 + 2 * e + 9 * 2 ^ env.maxD + e ^ e * (4 + 5 * env.maxD))
  let rank (st : DTDepthState) (_ : Memory.State) : ℕ :=
    if st.found = 1 then 0 else optD + 1 - st.d
  obtain ⟨hsafe, htri⟩ := boundedWhile_framedTriple_spec (d := dEnv) (a := ⟨0, 0⟩) (B := C_depth)
    (S := S) (rank := rank) (I := TryDepthInv w mask e env s)
    (fun (_ : DTDepthEnv) (st : DTDepthState) => st.found = 0)
    dtTryDepthStep dtTryDepthStepSafe
    (fun st _ hi hr hf0 => by grind [(hi.2.1 hf0).1])
    (fun st t ⟨_, hrun, _⟩ hf0 => by
      obtain ⟨hd_le_opt, htfr, hwt, htmod⟩ := hrun hf0
      have hd_le : st.d ≤ env.maxD := hd_le_opt.trans hopt_le
      have hpow2d : 1 <<< st.d = 2 ^ st.d := by simp [Nat.shiftLeft_eq]
      have h2d_pos : 1 ≤ 2 ^ st.d := Nat.one_le_two_pow
      have h2d_le : 2 ^ st.d ≤ 2 ^ env.maxD := by wram_omega
      have h2d_fit : Fits w (2 ^ st.d) :=
        by fits [hwf.frontier_fits, show 2 ^ env.maxD ≤ s.frontier by grind]
      have hns_le : (e.choose 2) ^ (2 ^ st.d - 1) ≤ maxNumSkels :=
        Nat.pow_le_pow_right hnp_pos (Nat.sub_le_sub_right h2d_le 1)
      have hps_fit : Fits w ((e.choose 2) ^ (2 ^ st.d - 1) + 1) := by fits [hns_le, hfit_ns]
      let pArgs : DTPowArgs := ⟨env.bufC.powSkelArr, e.choose 2, 2 ^ st.d - 1⟩
      have hfp_safe : dtFillPowProgSafe w pArgs t :=
        (dtFillPowProgSafe_iff _ _ _).mpr
          ⟨h2, by simpa [pArgs, Nat.sub_add_cancel h2d_pos] using h2d_fit, by omega,
            hps_fit.of_le (Nat.le_succ _), by grind⟩
      obtain ⟨_, s1, -, hs1_def, hfp_eq, hfp_mod, _, hfp_fr, hfp_wf, hfp_arr⟩ :=
        (dtFillPowProg_spec hwt hfp_safe).exists_eq
      dsimp only [pArgs] at hs1_def hfp_eq hfp_mod hfp_arr
      have hs1_fr : s1.frontier = s.frontier := hfp_fr.trans htfr
      have hfp_sub : Set.Ico env.bufC.powSkelArr (env.bufC.powSkelArr + (2 ^ st.d - 1) + 1) ⊆ S :=
        fun a ha => by grind
      have hm1 : DTMaskIn env he_eq permAns (by omega) s1 :=
        dtMaskIn_of_modifies hm_in (htmod.trans (hfp_mod.mono hfp_sub))
          (by grind) (by grind) (by grind) (by grind) (by omega) fun a ha => by grind
      obtain ⟨hsk_safe, hsk_tri⟩ := dtSearchSkel_spec (d := st.d) h2 hfp_wf hlay hbf
        (hs1_fr.symm ▸ hpa_lt) he2 he_le he_eq hd_le hmask hfit_ee hps_fit
        (hs1_fr.symm ▸ by fits [hfit_fr]) (fun k hk => hfp_arr k hk) hm1
      have hns_mul_le : (e.choose 2) ^ (2 ^ st.d - 1) *
          (5 + 2 * e + 9 * 2 ^ st.d + e ^ e * (4 + 5 * st.d)) ≤
          maxNumSkels * (5 + 2 * e + 9 * 2 ^ env.maxD + e ^ e * (4 + 5 * env.maxD)) :=
        Nat.mul_le_mul hns_le (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 9 h2d_le) _)
          (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left 5 hd_le) 4)))
      have hsk_num := hfp_arr (2 ^ st.d - 1) le_rfl
      refine ⟨by
          dsimp only [dtTryDepthStepSafe, dEnv] at hsk_num ⊢
          rw [hpow2d, hs1_def]
          exact ⟨h2, h2d_fit, Nat.two_pow_pos st.d, by fits [Nat.lt_two_pow_self (n := st.d)],
            by fits [show env.bufC.powSkelArr + (2 ^ st.d - 1) ≤ s.frontier by grind],
            hfp_safe, by grind, hsk_num.symm ▸ hsk_safe⟩,
        ?_⟩
      obtain ⟨sr, s2, -, -, hsk_eq, hs2_mod, hsr01, hs2_wf, hsr0, hsr1⟩ := hsk_tri.exists_eq
      clear hsk_tri
      have hps_lt : env.bufC.powSkelArr + (2 ^ st.d - 1) < s1.frontier := by grind
      dsimp only [dtTryDepthStep, dEnv]
      rw [hpow2d]
      by_cases h1 : sr.found = 1
      · framed_triple [hsk_num, h1]
        obtain ⟨hs2_fr, hval, hptr⟩ := hsr1 h1
        obtain ⟨T, hc, hcor, _⟩ := hval.2.2.2.1
        have hdeq : st.d = optDepth (endsOfMask env.r0 mask) := le_antisymm hd_le_opt
          ((exists_complete_correct_iff (he_eq ▸ he2) (endsOfMask env.r0 mask) st.d).mp
            ⟨T, hc, hcor⟩)
        exact ⟨⟨.inr rfl, fun h => absurd h Nat.one_ne_zero, fun _ =>
            ⟨hdeq, by grind, by grind, hs2_wf, hdeq ▸ hval, hs1_fr ▸ hptr⟩⟩, by grind⟩
      · framed_triple [hsk_num, h1]
        obtain ⟨hs2_fr, hlt_opt⟩ := hsr0 (hsr01.resolve_right h1)
        exact ⟨⟨.inl rfl, fun _ => ⟨hlt_opt, hs2_fr.trans hs1_fr, hs2_wf,
              htmod.trans ((hfp_mod.mono hfp_sub).trans (hs2_mod.mono fun a ha => by grind))⟩,
            fun h => absurd h Nat.zero_ne_one⟩, by grind⟩)
    ⟨.inl rfl, fun _ => ⟨Nat.zero_le _, rfl, hwf, Memory.Modifies.refl _ s⟩,
      fun h => absurd h Nat.zero_ne_one⟩
    (fuel := env.maxD + 1) (by grind)
  have heq_w : dtTryDepthWhile (dEnv, 0) = boundedWhile
      (fun (_ : DTDepthEnv) (st : DTDepthState) => st.found = 0) dtTryDepthStep dEnv
      (env.maxD + 1) ⟨0, 0⟩ := boundedWhile_congr (d := (dEnv, 0)) (d' := dEnv)
    (body := fun x => dtTryDepthStep (x.1.1, x.2)) (body' := dtTryDepthStep)
    (fun (_ : DTDepthEnv × ℕ) (st : DTDepthState) => st.found = 0)
    (fun (_ : DTDepthEnv) (st : DTDepthState) => st.found = 0)
    (fun _ => Iff.rfl) (fun _ => rfl) (env.maxD + 1) ⟨0, 0⟩
  exact ⟨hsafe, heq_w ▸ htri.mono
    (Nat.mul_comm _ _ ▸ Nat.mul_le_mul_right C_depth (by grind))
    fun res s' ⟨hstop, h01, _, hdone⟩ => ⟨h01.resolve_left hstop, hdone (h01.resolve_left hstop)⟩⟩

/-- Builds the `e ^ e` permutation MSF table, fills `allPairs e`, and runs iterative deepening
to find and write the optimal decision tree for graph mask `d.mask` (`e ≥ 2`). -/
def dtBuildAndSearchProg (d : DTBuildSearchArgs) : Memory.Prog Unit := do
  let powE ← Memory.read (d.env.bufC.powEArr + d.e)
  let permBlk ← Memory.allocBlockDirty powE
  let _ ← iterate dtPermAnsStep (d.env, d.e, permBlk.base) powE 0
  let _ ← dtFillAllPairsProg ⟨d.env.bufB.allPairA, d.env.bufB.allPairB, d.e⟩
  let _ ← dtTryDepthWhile (⟨d.env, d.mask, d.e, d.e * (d.e - 1) / 2, permBlk.base, powE⟩, 0)
  pure ()

/-- Word-RAM safety precondition for `dtBuildAndSearchProg`. -/
def dtBuildAndSearchProgSafe (w : ℕ) (d : DTBuildSearchArgs)
    (s : Memory.State) : Prop :=
  let powE := s.mem (d.env.bufC.powEArr + d.e)
  let s1 : Memory.State := ⟨s.mem, s.frontier + powE⟩
  let s2 := (Memory.spec 0).clientState s1 (iterate dtPermAnsStep (d.env, d.e, s.frontier) powE 0)
  let s3 := (Memory.spec 0).clientState s2
    (dtFillAllPairsProg ⟨d.env.bufB.allPairA, d.env.bufB.allPairB, d.e⟩)
  Fits w 2 ∧ d.env.bufC.powEArr + d.e < s.frontier ∧ Fits w (s.frontier + powE) ∧
  1 ≤ d.e ∧ Fits w (d.e * (d.e - 1)) ∧
  iterationSafe dtPermAnsStep dtPermAnsStepSafe w (d.env, d.e, s.frontier) powE 0 s1 ∧
  dtFillAllPairsProgSafe w ⟨d.env.bufB.allPairA, d.env.bufB.allPairB, d.e⟩ s2 ∧
  whileSafe (fun (_ : DTDepthEnv) (st : DTDepthState) => st.found = 0)
    dtTryDepthStep dtTryDepthStepSafe w
    ⟨d.env, d.mask, d.e, d.e * (d.e - 1) / 2, s.frontier, powE⟩ (d.env.maxD + 1) ⟨0, 0⟩ s3

/-- Uniform `Realizes .exact` certificate for `dtBuildAndSearchProg` with `work = 0`. -/
theorem realizes_dtBuildAndSearchProg : Realizes .exact
    dtBuildAndSearchProg dtBuildSearchArgsWords WordEncoding.encode
    dtBuildAndSearchProgSafe (fun _ _ => 0) := by
  unfold dtBuildAndSearchProg
  realize [realizes_allocBlockDirty, realizes_dtPermAnsStep, realizes_dtFillAllPairsProg,
    realizes_dtTryDepthWhile]
  all_goals
    repeat rw [Memory.clientState_allocBlockDirty] at *
    try simp only [Memory.clientResult_allocBlockDirty] at *
    obtain ⟨h2, hpe, hs1, he1, hmul, hit, hap, hw⟩ := h
    first
    | exact whileSafe_imp (fun (_ : DTDepthEnv) (st : DTDepthState) => st.found = 0)
        (fun d' st => st.found = d'.2)
        (d' := (⟨d.env, d.mask, d.e, d.e * (d.e - 1) / 2, s.frontier,
          s.mem (d.env.bufC.powEArr + d.e)⟩, 0))
        (body' := fun x => dtTryDepthStep (x.1.1, x.2))
        (safe' := fun w x s => dtTryDepthStepSafe w (x.1.1, x.2) s)
        (fun _ => Iff.rfl) (fun _ => rfl) (fun _ _ _ hs => hs) hw
    | exact iterationSafe_imp hit (fun _ => rfl) (fun _ _ hs => hs)
    | exact hap | omega | fits [hmul]

/-- Framed specification of `dtBuildAndSearchProg`, establishing `DTMaskEntryValid` at optimal
depth `optDepth (endsOfMask env.r0 mask)` for `2 ≤ e`. -/
theorem dtBuildAndSearchProg_spec {w baseFront mask e : ℕ}
    {env : DTPrecompEnv} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hlay : DTEnvLayout env baseFront)
    (hbf_lt : baseFront ≤ s.frontier) (he2 : 2 ≤ e)
    (he_eq : e = (maskEdgePairs env.r0 mask).length) (hmask : mask < env.numMasks)
    (hfit_ns : Fits w ((e.choose 2) ^ (2 ^ env.maxD - 1) + 1))
    (hfit_fr : Fits w (s.frontier + e ^ e + (2 + e + 2 * (2 ^ env.maxD - 1) + 2 ^ env.maxD)))
    (hpowe : ∀ j ≤ e, s.mem (env.bufC.powEArr + j) = e ^ j)
    (hends : ∀ j (hj : j < (maskEdgePairs env.r0 mask).length),
      s.mem (env.bufA.edgeU + j) = (maskEdgePairs env.r0 mask)[j].1.val ∧
      s.mem (env.bufA.edgeV + j) = (maskEdgePairs env.r0 mask)[j].2.val)
    (hmask_ep : ∀ j (hj : j < (maskEdgePairs env.r0 mask).length), s.mem (env.bufA.edgePair + j) =
      Nat.pairIdx (maskEdgePairs env.r0 mask)[j].1.val (maskEdgePairs env.r0 mask)[j].2.val) :
    let maxNumSkels := (e.choose 2) ^ (2 ^ env.maxD - 1)
    let S := {a | (env.bufB.allPairA ≤ a ∧ a < baseFront) ∨
      a = env.bufA.tableBase + mask ∨ s.frontier ≤ a}
    dtBuildAndSearchProgSafe w ⟨env, mask, e⟩ s ∧
    Memory.FramedTriple w s (dtBuildAndSearchProg ⟨env, mask, e⟩)
      (2 + e ^ e * (2 + 7 * e + env.r0 + e * (5 + 2 * env.r0)) + e * (1 + 2 * e) +
        (env.maxD + 1) * (2 * 2 ^ env.maxD + 1 +
          maxNumSkels * (5 + 2 * e + 9 * 2 ^ env.maxD + e ^ e * (4 + 5 * env.maxD)))) S
      fun _ s' =>
        s'.frontier ≤ s.frontier + e ^ e + (2 + e + 2 * (2 ^ env.maxD - 1) + 2 ^ env.maxD) ∧
        Memory.WellFormed w s' ∧
        DTMaskEntryValid env.r0 env.bufA.tableBase mask (optDepth (endsOfMask env.r0 mask)) s' ∧
        s.frontier ≤ s'.mem (env.bufA.tableBase + mask) ∧ s.frontier ≤ s'.frontier := by
  intro maxNumSkels S
  have h2d_pos := Nat.two_pow_pos env.maxD
  have h2 : Fits w 2 := hfit_fr.of_le (by omega)
  have hfit_ee : Fits w (e ^ e + 1) := hfit_fr.of_le (by omega)
  have he_le : e ≤ env.maxE := by grind
  obtain ⟨he_le_ee, hch_le_ee, hmul_ee⟩ := dtPow_le_self_bounds he2
  have hnp_le : e.choose 2 ≤ env.maxD := hlay.2.2.2.1 ▸ Nat.choose_le_choose 2 he_le
  have hfit_pa : Fits w (s.frontier + e ^ e) := by fits
  have hpe_eq : s.mem (env.bufC.powEArr + e) = e ^ e := hpowe e le_rfl
  let permAns := s.frontier
  obtain ⟨hpa_safe, hpa_tri⟩ := dtPermAns_loop_spec (s := ⟨s.mem, s.frontier + e ^ e⟩)
    (w := w) (baseFront := baseFront) (mask := mask) (e := e) (permAns := permAns)
    h2 ⟨hfit_pa, hwf.mem_fits⟩ hlay hbf_lt he2 he_le he_eq le_rfl hfit_ee hpowe hends
  obtain ⟨_, s2, -, hs2_def, hpa_eq, hpa_mod, -, hpa_fr, hpa_wf, hpa_arr⟩ := hpa_tri.exists_eq
  have hap_safe : dtFillAllPairsProgSafe w ⟨env.bufB.allPairA, env.bufB.allPairB, e⟩ s2 :=
    (dtFillAllPairsProgSafe_iff _ _ _).mpr
      ⟨h2, by fits, by fits, fun _ => by grind, by grind, by grind, .inl (by grind)⟩
  obtain ⟨_, s3, -, hs3_def, hap_eq, hap_mod, -, hap_fr, hap_wf, hap_arr⟩ :=
    (dtFillAllPairsProg_spec hpa_wf hap_safe).exists_eq
  dsimp only at hap_mod hap_fr hap_arr
  have hs3_fr : s3.frontier = s.frontier + e ^ e := hap_fr.trans hpa_fr
  have hpres (a : ℕ) (ha : a < s.frontier) (ha1 : a < env.bufB.allPairA ∨ env.bufC.powEArr ≤ a) :
      s3.mem a = s.mem a :=
    (hap_mod.mem_eq_of_not_mem (by grind) (by
      simp only [Set.mem_union, Set.mem_Ico]
      grind)).trans (hpa_mod.mem_eq_of_not_mem (by grind) (by
      simp only [Set.mem_union, Set.mem_Ico]
      grind))
  have hm_in : DTMaskIn env he_eq permAns (by omega) s3 :=
    ⟨fun j hj => (hpres _ (by grind) (.inr (by omega))).trans (hpowe j hj), hap_arr,
      fun j hj => (hpres _ (by grind) (.inl (by grind))).trans (hmask_ep j hj), fun code hc =>
        (hap_mod.mem_eq_of_not_mem (a := permAns + code) (by grind) (by grind)).symm ▸
          hpa_arr code hc⟩
  obtain ⟨htry_safe, htry_tri⟩ := dtTryDepth_spec h2 hap_wf hlay hbf_lt (by rw [hs3_fr]) he2 he_le
    he_eq hmask hfit_ee hfit_ns (hs3_fr.symm ▸ hfit_fr) hm_in
  refine ⟨by
      dsimp only [dtBuildAndSearchProgSafe]
      rw [hpe_eq]
      refine ⟨h2, by grind, hfit_pa, by omega, by fits, hpa_safe, hs2_def ▸ hap_safe, ?_⟩
      rw [hs2_def, hs3_def]
      simpa only [← Nat.choose_two_right] using htry_safe,
    ?_⟩
  have hpa_sub : (Set.Ico env.bufB.rankArr (env.bufB.rankArr + env.maxE) ∪
      Set.Ico env.bufB.orderArr (env.bufB.orderArr + env.maxE) ∪
      Set.Ico env.bufC.seenArr (env.bufC.seenArr + env.maxE) ∪
      Set.Ico env.bufC.compArr (env.bufC.compArr + env.r0) ∪
      Set.Ico permAns (permAns + e ^ e)) ⊆ S := fun a ha => by
    simp only [Set.mem_union, Set.mem_Ico] at ha
    grind
  have hap_sub : (Set.Ico env.bufB.allPairA (env.bufB.allPairA + e.choose 2) ∪
      Set.Ico env.bufB.allPairB (env.bufB.allPairB + e.choose 2)) ⊆ S := fun a ha => by
    simp only [Set.mem_union, Set.mem_Ico] at ha
    grind
  have htry_sub : ({env.bufA.tableBase + mask} ∪
      Set.Ico env.bufB.leafSeen (env.bufB.leafSeen + 2 ^ env.maxD) ∪
      Set.Ico env.bufB.leafAns (env.bufB.leafAns + 2 ^ env.maxD) ∪
      Set.Ico env.bufC.powSkelArr (env.bufC.powSkelArr + 2 ^ env.maxD) ∪
      {a | s3.frontier ≤ a}) ⊆ S := fun a ha => by
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ico, Set.mem_ofPred_eq] at ha
    grind
  obtain ⟨_, s', -, -, htry_eq, -, _, _, hs'_ge, hs'_le, hs'_wf, hs'_val, hs'_ptr⟩ :=
    htry_tri.exists_eq
  clear hpa_tri htry_tri
  have hch : e * (e - 1) / 2 = e.choose 2 := (Nat.choose_two_right e).symm
  have hpe_lt : env.bufC.powEArr + e < s.frontier := by grind
  dsimp only [dtBuildAndSearchProg, maxNumSkels]
  framed_triple [hpe_eq, hch]

end Cslib.Algorithms.WordRAM.MinimumSpanningForest

end
