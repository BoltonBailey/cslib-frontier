/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Quantum.QROM.BcsAugment
import Mathlib.Data.List.GetD

/-!
# BCS Augmented Verifier Readout and Exact Equivalence with `bcsVerify`

This module connects `Cslib.Crypto.QROM.bcsVerifyAugment` to `Cslib.Crypto.QROM.BcsVerifierReadout`
and `Cslib.Crypto.Protocols.BCS.bcsVerify`, proving exact Boolean agreement between the
pure-register verifier check `bcsVerifyFromAcc` and `bcsVerify`, unconditional oracle-readout
consistency `bcsVerifyAugment_hsupp`, and straight-line `iopVerify` acceptance on collision-free
compressed databases ([CMS2019]; [Zhandry2019]).

## Main definitions

* `Cslib.Crypto.QROM.bcsAugReadout`: `BcsVerifierReadout` instance for `bcsVerifyAugment`.

## Main results

* `Cslib.Crypto.QROM.bcsVerifyFromAcc_eq_bcsVerify`: exact Boolean agreement between
  `bcsVerifyFromAcc` and `Cslib.Crypto.Protocols.BCS.bcsVerify`.
* `Cslib.Crypto.QROM.bcsVerifyAugment_hsupp`: unconditional oracle-readout support consistency for
  `bcsVerifyAugment`.
* `Cslib.Crypto.QROM.bcsAug_opening_valid`: variable-depth (`dp ≤ d`) Merkle opening validity and
  `PathQueriedInTrace` from recorded active accumulator slots.
* `Cslib.Crypto.QROM.bcsAug_haccept_iop`: collision-free `iopVerify` acceptance on compressed
  Merkle traces.

## References

* [A. Chiesa, P. Manohar, N. Spooner, *Succinct Arguments in the Quantum Random Oracle
  Model*][CMS2019], TCC 2019 (`ePrint 2019/834`, locator not verified).
* [M. Zhandry, *How to Record Quantum Queries, and Applications to Quantum
  Indifferentiability*][Zhandry2019], CRYPTO 2019 (`ePrint 2018/276`, locator not verified).
-/

public section

namespace Cslib.Crypto.QROM

open Cslib Cslib.Quantum Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.BCS
open Turing.MultiTapeTM

section MerkleStep

/-- Sequential Merkle hash input at level `n` (`0 ≤ n ≤ path.length`) for `(leaf, idx, path)`
under deterministic hash function `hTree`. -/
@[expose] def merkleInputAt (hTree : List Bool → List Bool) (leaf : List Bool) (idx : ℕ)
    (path : List (List Bool)) : ℕ → List Bool
  | 0 => leaf
  | n + 1 =>
    let node := hTree (merkleInputAt hTree leaf idx path n)
    let sib := path.getD n []
    if (idx / 2 ^ n) % 2 = 0 then
      encProd encBits encBits (node, sib)
    else
      encProd encBits encBits (sib, node)

/-- Head of `merkleInputs` on `path.take t` equals `merkleInputAt ... t`, and every element of
`merkleInputs` on `path.take t` equals `merkleInputAt ... l` for some `l ≤ t`. -/
private theorem merkleInputs_take_eq_merkleInputAt (hTree : List Bool → List Bool)
    (leaf : List Bool) (idx : ℕ) (path : List (List Bool)) :
    ∀ t ≤ path.length,
      (merkleInputs (fun _ => hTree) [] leaf idx (path.take t)).headD [] =
        merkleInputAt hTree leaf idx path t ∧
      ∀ q ∈ merkleInputs (fun _ => hTree) [] leaf idx (path.take t),
        ∃ l ≤ t, q = merkleInputAt hTree leaf idx path l := by
  intro t ht
  induction t with
  | zero => simp [merkleInputs, merkleInputAt]
  | succ t ih =>
    obtain ⟨hhead, hmem⟩ := ih (Nat.le_of_succ_le ht)
    have hsnd := snd_foldl_merkleInputsStep (H := fun _ => hTree) (k := []) leaf idx (path.take t)
    rw [List.length_take_of_le (Nat.le_of_lt ht)] at hsnd
    rw [merkleInputs] at hhead
    rw [merkleInputs, List.take_succ_eq_append_getElem ht, List.foldl_concat]
    simp only [merkleInputsStep, hsnd, hhead, ← List.getD_eq_getElem path [] ht]
    refine ⟨rfl, fun q hq => (List.mem_cons.mp hq).elim (fun h => ⟨t + 1, le_rfl, h⟩) fun h => ?_⟩
    obtain ⟨l, hl, rfl⟩ := hmem q h
    exact ⟨l, Nat.le_succ_of_le hl, rfl⟩

/-- `merkleRootOfPath` equals `hTree (merkleInputAt ... d)` when `path.length = d`. -/
theorem merkleRootOfPath_eq_merkleInputAt (hTree : List Bool → List Bool) (leaf : List Bool)
    (idx : ℕ) {path : List (List Bool)} {d : ℕ} (hlen : path.length = d) :
    merkleRootOfPath (fun _ => hTree) [] leaf idx path =
      hTree (merkleInputAt hTree leaf idx path d) := by
  simpa only [merkleRootOfPath, ← hlen, List.take_length] using
    congrArg hTree (merkleInputs_take_eq_merkleInputAt hTree leaf idx path d hlen.ge).1

end MerkleStep

section BcsAugReadout

variable {r d σ K : ℕ} {Stmt Wit Sym Chal : Type}
variable {ι_MT ι_FS W : Type*}

/-- Accumulator slot-index bound `i * (d + 1) + lvl < K * (d + 1)`. -/
theorem bcsMtIdx_lt {i K lvl d : ℕ} (hiK : i < K) (hlvl : lvl < d + 1) :
    i * (d + 1) + lvl < K * (d + 1) :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlvl _)
    (Nat.succ_mul i (d + 1) ▸ Nat.mul_le_mul_right (d + 1) hiK)

private theorem bcsMtIdx_div (i : ℕ) {lvl d : ℕ} (hlvl : lvl < d + 1) :
    (i * (d + 1) + lvl) / (d + 1) = i := by
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.succ_pos d), Nat.div_eq_of_lt hlvl, add_zero]

private theorem bcsMtIdx_mod (i : ℕ) {lvl d : ℕ} (hlvl : lvl < d + 1) :
    (i * (d + 1) + lvl) % (d + 1) = lvl := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hlvl]

/-- Shared level-by-level correspondence between `bcsMtStepInput` / `mt_acc` and `merkleInputAt`
under any deterministic hash function `hTree` matching each active step output. -/
theorem bcsMtStepInput_eq_merkleInputAt
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
    (chals_acc : Fin r → Chal) (mt_acc : Fin (K * (d + 1)) → BitString σ)
    (hTree : List Bool → List Bool)
    {k_idx : ℕ} (hk : k_idx < K) {j : Fin r} {idx : Fin (2 ^ d)} {val : Sym}
    {path : List (List Bool)}
    (hget : ((iop.queries (stmt a) chals_acc).zip (prf a).openings)[k_idx]? =
      some ((j, idx), ⟨val, path⟩))
    (hstep : ∀ (lvl : ℕ) (hlvl : lvl < d + 1),
      List.ofFn (mt_acc ⟨k_idx * (d + 1) + lvl, bcsMtIdx_lt hk hlvl⟩) =
        hTree (bcsMtStepInput iop encSym stmt prf a chals_acc mt_acc
          ⟨k_idx * (d + 1) + lvl, bcsMtIdx_lt hk hlvl⟩)) :
    ∀ (lvl : ℕ) (hlvl : lvl < d + 1),
      bcsMtStepInput iop encSym stmt prf a chals_acc mt_acc
          ⟨k_idx * (d + 1) + lvl, bcsMtIdx_lt hk hlvl⟩ =
        merkleInputAt hTree (encSym val) idx.val path lvl ∧
      List.ofFn (mt_acc ⟨k_idx * (d + 1) + lvl, bcsMtIdx_lt hk hlvl⟩) =
        hTree (merkleInputAt hTree (encSym val) idx.val path lvl) := by
  intro lvl hlvl
  induction lvl with
  | zero =>
    refine ⟨?_, (hstep 0 hlvl).trans (congrArg hTree ?_)⟩ <;>
      simp only [bcsMtStepInput, bcsMtIdx_div k_idx hlvl, bcsMtIdx_mod k_idx hlvl, hget,
        merkleInputAt]
  | succ t ih =>
    have hprev : (⟨k_idx * (d + 1) + (t + 1) - 1, by have := bcsMtIdx_lt hk hlvl; omega⟩ :
        Fin (K * (d + 1))) = ⟨k_idx * (d + 1) + t, bcsMtIdx_lt hk (Nat.lt_of_succ_lt hlvl)⟩ :=
      Fin.ext rfl
    refine ⟨?_, (hstep (t + 1) hlvl).trans (congrArg hTree ?_)⟩ <;>
      simp only [bcsMtStepInput, bcsMtIdx_div k_idx hlvl, bcsMtIdx_mod k_idx hlvl, hget,
        hprev, (ih (Nat.lt_of_succ_lt hlvl)).2, merkleInputAt]

/-- **Exact Boolean Agreement**: on the accumulated `(bcsTrueChals, bcsTrueMt)` registers,
`bcsVerifyFromAcc` equals `Cslib.Crypto.Protocols.BCS.bcsVerify`. -/
theorem bcsVerifyFromAcc_eq_bcsVerify
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (H₁ : ι_MT → BitString σ) (H₂ : ι_FS → Chal)
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
    (hK : (iop.queries (stmt a) (bcsTrueChals stmt prf fsEnc H₂ a)).length ≤ K) :
    bcsVerifyFromAcc iop stmt prf a
        (bcsTrueChals stmt prf fsEnc H₂ a)
        (bcsTrueMt (K := K) iop encSym stmt prf mtEnc fsEnc H₁ H₂ a) =
      bcsVerify iop (fun _ b => List.ofFn (H₁ (mtEnc b))) [] encSym
        (chainedFS (H₂ ∘ fsEnc)) (stmt a) (prf a) := by
  unfold bcsVerifyFromAcc bcsVerify bcsTrueChals
  dsimp only
  congr 2
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  simp only [List.mem_finRange, true_implies, List.forall_mem_iff_getElem, Fin.forall_iff]
  refine forall₂_congr fun i hi => ?_
  set qs := iop.queries (stmt a) (bcsChallenge (chainedFS (H₂ ∘ fsEnc)) (stmt a) (prf a).roots)
  set pairs := qs.zip (prf a).openings
  have hiK : i < K := Nat.lt_of_lt_of_le hi ((List.length_zip ▸ Nat.min_le_left _ _).trans hK)
  rcases hpair : pairs[i] with ⟨⟨j, idx⟩, ⟨val, path⟩⟩
  have hdig := (bcsMtStepInput_eq_merkleInputAt (K := K) iop encSym stmt prf a _
    (bcsTrueMt iop encSym stmt prf mtEnc fsEnc H₁ H₂ a)
    (fun b => List.ofFn (H₁ (mtEnc b))) hiK (by rw [List.getElem?_eq_getElem hi, hpair])
    (fun lvl hlvl => by rw [bcsTrueMt_apply, bcsTrueChals]) d (Nat.lt_succ_self d)).2
  simp only [bcsMtIdx_lt hiK (Nat.lt_succ_self d), ↓reduceDIte, MerkleOpening.verify,
    merkleVerify, Bool.and_eq_true, beq_iff_eq]
  exact and_congr_right fun ⟨⟨hplen, _⟩, _⟩ => by
    rw [merkleRootOfPath_eq_merkleInputAt _ (encSym val) idx.val hplen, hdig]

/-- Unconditional oracle-readout consistency `hsupp` for `bcsVerifyAugment`. -/
theorem bcsVerifyAugment_hsupp
    [Fintype ι_MT] [DecidableEq ι_MT] [Fintype ι_FS] [DecidableEq ι_FS]
    [Fintype Chal] [AddCommGroup Chal] [Fintype W]
    (K : ℕ) (x₁₀ : ι_MT) (x₂₀ : ι_FS) (w₀ : W)
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (mtEnc : List Bool → ι_MT) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (A : TwoChannelQromAlg ι_MT (BitString σ) ι_FS Chal W) :
    ∀ H₁ H₂ e,
      ((bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A).runAt H₁ H₂
        (bcsVerifyAugment (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc A).sched.length).ofLp
        e ≠ 0 →
      (∀ j : Fin r, H₂ (bcsFsQuerySlot stmt prf fsEnc (bcsAugOrig e) (bcsAugChals e) j) =
        bcsAugChals e j) ∧
      (∀ m : Fin (K * (d + 1)),
        H₁ (mtEnc (bcsMtStepInput iop encSym stmt prf (bcsAugOrig e)
          (bcsAugChals e) (bcsAugMt e) m)) = bcsAugMt e m) := by
  intro H₁ H₂ e hnz
  rw [bcsVerifyAugment_runAt_eq] at hnz
  obtain ⟨a, rfl⟩ : ∃ a, bcsFinalEmbed (K := K) x₁₀ x₂₀ w₀ iop encSym stmt prf mtEnc fsEnc
      H₁ H₂ a = e :=
    Classical.byContradiction fun hno => hnz (pushState_apply_of_not_mem _ (not_exists.mp hno))
  exact ⟨fun j => bcsChallenge_chainedFS_eq (H₂ ∘ fsEnc) (stmt a) (prf a).roots j,
    fun m => (bcsTrueMt_apply iop encSym stmt prf mtEnc fsEnc H₁ H₂ a m).symm⟩

/-- Variable-depth (`dp ≤ d`) Merkle opening validity and trace membership from recorded active
accumulator slots of `bcsVerifyAugment`. -/
theorem bcsAug_opening_valid [Fintype ι_MT]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal) (encSym : Sym → List Bool)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (hmt_leaf : ∀ val : Sym, toBits (mtEnc (encSym val)) = encSym val)
    {dp : ℕ}
    (hmt_node : dp ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
    (chals_acc : Fin r → Chal) (mt_acc : Fin (K * (d + 1)) → BitString σ)
    (D_MT : OracleDB ι_MT (BitString σ))
    (hmt : ∀ m : Fin (K * (d + 1)), bcsMtStepActive iop stmt prf a chals_acc m →
      D_MT (mtEnc (bcsMtStepInput iop encSym stmt prf a chals_acc mt_acc m)) = some (mt_acc m))
    {i : ℕ} (hiK : i < K) (hdp : dp ≤ d) {j : Fin r} {pos : Fin (2 ^ d)} {val : Sym}
    {path : List (List Bool)}
    (hget : ((iop.queries (stmt a) chals_acc).zip (prf a).openings)[i]? =
      some ((j, pos), ⟨val, path⟩))
    (hpos : pos.val < 2 ^ dp) (hplen : path.length = dp)
    (hpath_len : ∀ s ∈ path, s.length = ((prf a).roots j).length)
    (hrt_eq : List.ofFn (mt_acc ⟨i * (d + 1) + dp, bcsMtIdx_lt hiK (Nat.lt_succ_of_le hdp)⟩) =
      (prf a).roots j) :
    let hLoc : List Bool → List Bool := fun b =>
      match D_MT (mtEnc b) with | some y => List.ofFn y | none => []
    merkleVerify (fun _ => hLoc) [] dp ((prf a).roots j) pos.val (encSym val) path = true ∧
      PathQueriedInTrace (fun _ => hLoc) [] (dbToTrace toBits D_MT) pos.val (encSym val) path := by
  intro hLoc
  have hDm (lvl : ℕ) (hlvl : lvl < d + 1) := hmt ⟨i * (d + 1) + lvl, bcsMtIdx_lt hiK hlvl⟩
    (by simpa only [bcsMtStepActive, bcsMtIdx_div i hlvl] using
      (List.getElem?_eq_some_iff.mp hget).1)
  have hlevels := bcsMtStepInput_eq_merkleInputAt iop encSym stmt prf a chals_acc mt_acc hLoc
    hiK hget (fun lvl hlvl => by simp only [hLoc, hDm lvl hlvl])
  refine ⟨by
      simp only [merkleVerify, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      exact ⟨⟨⟨hplen, decide_eq_true hpos⟩, hpath_len⟩, by
        rw [merkleRootOfPath_eq_merkleInputAt hLoc (encSym val) pos.val hplen,
          ← (hlevels dp (Nat.lt_succ_of_le hdp)).2, hrt_eq]⟩,
    fun q hq => ?_⟩
  obtain ⟨l, hl, rfl⟩ := (merkleInputs_take_eq_merkleInputAt hLoc (encSym val) pos.val path dp
    hplen.ge).2 q (by rwa [List.take_of_length_le hplen.le])
  have hl' : l < d + 1 := Nat.lt_succ_of_le (hl.trans hdp)
  refine (mem_dbToTrace_iff toBits D_MT _).mpr ⟨_, _, (hlevels l hl').1 ▸ hDm l hl',
    Prod.ext ?_ (hlevels l hl').2⟩
  cases l with
  | zero => exact hmt_leaf val
  | succ t =>
    have hnode : (hLoc (merkleInputAt hLoc (encSym val) pos.val path t)).length = σ := by
      rw [← (hlevels t (Nat.lt_of_succ_lt hl')).2, List.length_ofFn]
    have hsib : (path.getD t []).length = σ := by
      rw [List.getD_eq_getElem path [] (by omega), hpath_len _ (List.getElem_mem _),
        ← hrt_eq, List.length_ofFn]
    simp only [merkleInputAt]
    split_ifs <;> exact hmt_node (by omega) _ _ (by assumption) (by assumption)

/-- If `bcsVerifyFromAcc` accepts, the compressed Merkle trace is collision-free, and every active
verifier Merkle query is recorded in `D_MT`, then `iopVerify` accepts `bcsExtractOracles`. -/
theorem bcsAug_haccept_iop [Fintype ι_MT]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (decSym : List Bool → Sym)
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (hmt_leaf : ∀ val : Sym, toBits (mtEnc (encSym val)) = encSym val)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (a : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W)
    (chals_acc : Fin r → Chal) (mt_acc : Fin (K * (d + 1)) → BitString σ)
    (hK : (iop.queries (stmt a) chals_acc).length ≤ K)
    (D_MT : OracleDB ι_MT (BitString σ))
    (hacc : bcsVerifyFromAcc iop stmt prf a chals_acc mt_acc = true)
    (hfree : TraceCollisionFree (dbToTrace toBits D_MT))
    (hmt : ∀ m : Fin (K * (d + 1)), bcsMtStepActive iop stmt prf a chals_acc m →
      D_MT (mtEnc (bcsMtStepInput iop encSym stmt prf a chals_acc mt_acc m)) = some (mt_acc m)) :
    iopVerify iop (stmt a) chals_acc
      (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d (prf a).roots) = true := by
  simp only [bcsVerifyFromAcc, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hacc
  obtain ⟨⟨hlen_eq, hall⟩, hdec_iop⟩ := hacc
  rw [iopVerify, show iopAnswers iop (stmt a) chals_acc
        (bcsExtractOracles decSym defaultSym (dbToTrace toBits D_MT) d (prf a).roots) =
      (prf a).openings.map MerkleOpening.leaf from
    List.ext_getElem (by simpa only [iopAnswers, List.length_map] using hlen_eq.symm)
      fun i hi₁ hi₂ => by
        simp only [iopAnswers, List.length_map] at hi₁ hi₂
        have hi_p : i < ((iop.queries (stmt a) chals_acc).zip (prf a).openings).length := by
          simp [hi₁, hlen_eq]
        rcases hq : (iop.queries (stmt a) chals_acc)[i]'hi₁ with ⟨j, idx⟩
        rcases hop : (prf a).openings[i]'hi₂ with ⟨val, path⟩
        have hpair : ((iop.queries (stmt a) chals_acc).zip (prf a).openings)[i]'hi_p =
            ((j, idx), ⟨val, path⟩) := by simp [hq, hop]
        have hitem := hall ⟨i, hi_p⟩ (List.mem_finRange _)
        simp only [Fin.getElem_fin, hpair, bcsMtIdx_lt (Nat.lt_of_lt_of_le hi₁ hK)
          (Nat.lt_succ_self d), ↓reduceDIte, beq_iff_eq] at hitem
        obtain ⟨hver, hpath_in⟩ := bcsAug_opening_valid iop encSym stmt prf toBits mtEnc
          hmt_leaf hmt_node a chals_acc mt_acc D_MT hmt (Nat.lt_of_lt_of_le hi₁ hK) le_rfl
          (by rw [List.getElem?_eq_getElem hi_p, hpair]) idx.isLt hitem.1.1.1 hitem.1.2 hitem.2
        simpa only [iopAnswers, List.getElem_map, bcsExtractOracles, hq, hop] using
          bcsExtractTable_eq_of_merkleVerify hdec defaultSym hfree hpath_in hver]
  exact hdec_iop

/-- `BcsVerifierReadout` instance for `bcsVerifyAugment`. -/
@[expose] def bcsAugReadout [Fintype ι_MT]
    (iop : PublicCoinIOP r d Stmt Wit Sym Chal)
    (encSym : Sym → List Bool) (decSym : List Bool → Sym)
    (hdec : Function.LeftInverse decSym encSym) (defaultSym : Sym)
    (stmt : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → Stmt)
    (prf : TwoAdvReg ι_MT (BitString σ) ι_FS Chal W → BCSProof r Sym)
    (toBits : ι_MT → List Bool) (mtEnc : List Bool → ι_MT)
    (fsDecode : ι_FS → BCSFSQuery Stmt Chal) (fsEnc : BCSFSQuery Stmt Chal → ι_FS)
    (hfs_inv : ∀ a (j : Fin r) (chals : Fin r → Chal),
      fsDecode (fsEnc (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j))) =
        (stmt a, rootPrefix (prf a).roots j, List.ofFn (prefixChallenges chals j)))
    (hmt_leaf : ∀ val : Sym, toBits (mtEnc (encSym val)) = encSym val)
    (hmt_node : d ≠ 0 → ∀ l₁ l₂ : List Bool, l₁.length = σ → l₂.length = σ →
      toBits (mtEnc (encProd encBits encBits (l₁, l₂))) = encProd encBits encBits (l₁, l₂))
    (hK : ∀ a chals, (iop.queries (stmt a) chals).length ≤ K) :
    BcsVerifierReadout r d σ (K * (d + 1)) Stmt Wit Sym Chal ι_MT ι_FS
      (BcsAugWork r d σ K ι_MT ι_FS Chal W) iop decSym defaultSym toBits fsDecode where
  stmt e := stmt (bcsAugOrig e)
  prf e := prf (bcsAugOrig e)
  chals := bcsAugChals
  fsSlot e j := bcsFsQuerySlot stmt prf fsEnc (bcsAugOrig e) (bcsAugChals e) j
  mtActive e m := bcsMtStepActive iop stmt prf (bcsAugOrig e) (bcsAugChals e) m
  mtSlot e m := mtEnc (bcsMtStepInput iop encSym stmt prf (bcsAugOrig e)
    (bcsAugChals e) (bcsAugMt e) m)
  mtVal := bcsAugMt
  accept e := bcsVerifyFromAcc iop stmt prf (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) = true
  hfs_decode e j := hfs_inv (bcsAugOrig e) j (bcsAugChals e)
  haccept_iop e D_MT hacc hfree hmt :=
    bcsAug_haccept_iop iop encSym decSym hdec defaultSym stmt prf toBits mtEnc hmt_leaf hmt_node
      (bcsAugOrig e) (bcsAugChals e) (bcsAugMt e) (hK _ _) D_MT hacc hfree hmt

end BcsAugReadout

end Cslib.Crypto.QROM
