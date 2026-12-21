/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Random
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Dictionary.DynamicMatching
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
import CslibFrontier.Computability.WordRAM.Realization.RandomLoop
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Tactic.RealizeRand
import CslibFrontier.Tactic.StrideOmega.Facts
import CslibFrontier.Tactic.UniformRelabel

/-!
# Fisher–Yates Uniform Matching-Scheme Sampler over a Bitstream on the Word RAM

Intermediate Word-RAM realization building block toward `#5349` ([LiLiangYuZhou2024], Section 5.2,
`arXiv:2310.20536v1`, PDF pp. 27–28 / printed pp. 26–27). Over `Bitstream` (`readBitsAtGenProg`,
`writeBitsAtGenProg`), this module compiles an inside-out Fisher–Yates sampler (`sampleSchemeLoop`)
drawing `U'` independent uniform permutations on `Fin (U' + n')` into a bitstream in
`O(U' * (U' + n'))` operations and `U' * (U' + n')` `rand` calls, certified as a parameter-free
(`¬ReadsWidth`) randomized Word-RAM program via `RealizesRand .exact`
(`realizesRand_sampleSchemeLoopGen`) targeting `DynamicMatching.schemePMF U' n'`
(`sampleScheme_law`, `sampleScheme_eq_schemePMF`).

The bitstream permutation slice predicate, `noncomputable` specification extractors, and inside-out
Fisher–Yates realization are original formalization infrastructure adapting the scheme-sampling
step of [LiLiangYuZhou2024, Section 5.2] to the Word RAM. `extractPerm` and `extractScheme` are
`noncomputable` pure specification extractors, not executable Word-RAM routines; lookup tables,
leaf minimaps, and outer dictionary layers remain for downstream steps toward `#5349`.

## Main definitions

* `IsPermSlice`, `extractPerm`, `extractScheme`: permutation slice predicate and pure
  `noncomputable` extractors targeting `DynamicMatching.Scheme`.
* `FySchemeEnv`, `encFySchemeEnv`, `sampleSchemeLoop`, `SampleSchemeLoopPre`: register environment,
  sampling loop, and safety domain.

## Main results

* `extractPerm_of_isPermSlice`, `extractPerm_congr`: specification and congruence for `extractPerm`.
* `sampleSchemeLoop_zero`, `sampleSchemeLoop_support`: zero-fuel equation and pathwise
  `DemonicValid`, return offset, frontier/well-formedness preservation, outside-block and
  disjoint-bit-interval framing, and `IsPermSlice` support.
* `realizesRand_sampleSchemeLoopGen`: parameter-free `RealizesRand .exact` certificate.
* `sampleScheme_law`, `sampleScheme_eq_schemePMF`: product-uniform law and `schemePMF` equality.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler

open Cslib.WordRAM Cslib.WordRAM.Realization Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream Cslib.Probability

private local instance (priority := high) {α : Type*} : Nonempty (Equiv.Perm α) := ⟨1⟩

private theorem slot_lt {base a b s total : ℕ} (hab : a < b) (hs : 0 < s)
    (hbd : base + b * s ≤ total) : base + a * s < total :=
  (Nat.add_lt_add_left ((Nat.lt_add_of_pos_right hs).trans_le
    (Cslib.Tactic.StrideOmega.mul_add_le_of_lt hab)) base).trans_le hbd

private theorem add_succ_mul (o j L : ℕ) : o + (j + 1) * L = o + L + j * L := by
  rw [Nat.succ_mul, Nat.add_comm (j * L), Nat.add_assoc]

private def fyStepEquiv (m : ℕ) :
    Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) :=
  (Equiv.prodCongr finSuccEquivLast (Equiv.inv _)).trans
    (Equiv.Perm.decomposeOption.symm.trans
      ((Equiv.permCongr finSuccEquivLast.symm).trans (Equiv.inv _)))

private theorem fyStepEquiv_apply {m : ℕ} (c : Fin (m + 1)) (σ : Equiv.Perm (Fin m))
    (x : Fin (m + 1)) :
    fyStepEquiv m (c, σ) x =
      finSuccEquivLast.symm
        (σ.optionCongr (Equiv.swap none (finSuccEquivLast c) (finSuccEquivLast x))) := by
  simp only [fyStepEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    Equiv.inv_apply, Equiv.Perm.decomposeOption_symm_apply, Equiv.Perm.inv_def, Equiv.Perm.mul_def,
    Equiv.permCongr_def, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.optionCongr_symm,
    Equiv.symm_swap]

/-- Memory slice predicate: `m` consecutive `elemBits`-bit entries at `(base, bitOff)` store
`(σ k).val` for `k : Fin m`. -/
@[expose] def IsPermSlice (base bitOff elemBits w m : ℕ) (σ : Equiv.Perm (Fin m)) (mem : ℕ → ℕ) :
    Prop :=
  ∀ k : Fin m, readBitsAt base (bitOff + k.val * elemBits) elemBits w mem = (σ k).val

/-- Total `noncomputable` specification extractor recovering `σ` at `(base, bitOff)` whenever
`IsPermSlice` holds, and returning `1` otherwise. -/
@[expose]
noncomputable def extractPerm (base bitOff elemBits w m : ℕ) (mem : ℕ → ℕ) : Equiv.Perm (Fin m) :=
  open Classical in
  if h : ∃ σ : Equiv.Perm (Fin m), IsPermSlice base bitOff elemBits w m σ mem then
    Classical.choose h
  else 1

/-- If `mem` satisfies `IsPermSlice` for `σ`, then `extractPerm` recovers `σ`. -/
theorem extractPerm_of_isPermSlice {base bitOff elemBits w m : ℕ} {mem : ℕ → ℕ}
    {σ : Equiv.Perm (Fin m)} (hσ : IsPermSlice base bitOff elemBits w m σ mem) :
    extractPerm base bitOff elemBits w m mem = σ := by
  have hex : ∃ σ' : Equiv.Perm (Fin m), IsPermSlice base bitOff elemBits w m σ' mem := ⟨σ, hσ⟩
  rw [extractPerm, dite_eq_left hex]
  exact Equiv.ext fun k => Fin.ext ((Classical.choose_spec hex k).symm.trans (hσ k))

/-- `extractPerm` depends only on the `m` `elemBits`-bit entries starting at `(base, bitOff)`. -/
theorem extractPerm_congr {base bitOff elemBits w m : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (heq : ∀ k : Fin m,
      readBitsAt base (bitOff + k.val * elemBits) elemBits w mem₁ =
        readBitsAt base (bitOff + k.val * elemBits) elemBits w mem₂) :
    extractPerm base bitOff elemBits w m mem₁ = extractPerm base bitOff elemBits w m mem₂ :=
  congrArg (fun P : Equiv.Perm (Fin m) → Prop =>
      open Classical in if h : ∃ σ, P σ then Classical.choose h else 1)
    (funext fun _ => propext (forall_congr' fun k => by rw [heq k]))

/-- Total `noncomputable` `DynamicMatching.Scheme U' n'` specification extractor from `U'`
consecutive permutations of length `U' + n'` starting at `(base, schemeBitOff)`. -/
@[expose] noncomputable def extractScheme (base schemeBitOff elemBits w U' n' : ℕ) (mem : ℕ → ℕ) :
    DynamicMatching.Scheme U' n' :=
  fun a : Fin U' =>
    extractPerm base (schemeBitOff + a.val * ((U' + n') * elemBits)) elemBits w (U' + n') mem

/-- Runtime environment for sampling `U'` independent permutations of length `permLen = U' + n'`
into a unified bitstream. -/
structure FySchemeEnv where
  /-- Machine word width `w`. -/
  w : ℕ
  /-- Base word address of the unified bitstream. -/
  streamBase : ℕ
  /-- Length `U' + n'` of each permutation. -/
  permLen : ℕ
  /-- Bit width per permutation entry (`0 < elemBits ≤ w`). -/
  elemBits : ℕ
  deriving DecidableEq

/-- Faithful 4-word register encoding of `FySchemeEnv`: word 0 = `w`, word 1 = `streamBase`,
word 2 = `permLen`, word 3 = `elemBits`. -/
word_enc_structure encFySchemeEnv : FySchemeEnv where
  w : wordWords, streamBase : wordWords, permLen : wordWords, elemBits : wordWords
instance : WordEncoding FySchemeEnv := ⟨4, encFySchemeEnv⟩

private def StreamDomain (w : ℕ) (senv : FySchemeEnv) (endBit : ℕ) (s : Memory.State) : Prop :=
  ∃ totalBits, senv.w = w ∧ 0 < senv.elemBits ∧ senv.elemBits ≤ w ∧
    endBit ≤ totalBits ∧ Fits w totalBits ∧ senv.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem StreamDomain.swap_facts {w off i k : ℕ} {senv : FySchemeEnv} {s : Memory.State}
    (h : StreamDomain w senv (off + (i + 1) * senv.elemBits) s) (hk : k ≤ i) :
    Fits w (off + k * senv.elemBits) ∧ Fits w (i + 1) ∧
      ∀ {s' : Memory.State}, s'.frontier = s.frontier →
        BitAccessPre w ⟨senv.streamBase, off + k * senv.elemBits, senv.elemBits, senv.w⟩ s' :=
  let ⟨tb, hw, heb, hebw, hbd, hfit, hfr₀⟩ := h
  ⟨(slot_lt (Nat.lt_succ_of_le hk) heb hbd).trans hfit,
    ((Nat.le_mul_of_pos_right (i + 1) heb).trans ((Nat.le_add_left _ off).trans hbd)).trans_lt hfit,
    fun hfr => ⟨tb, hw, lt_of_lt_of_le heb hebw, hebw,
      slot_lt (Nat.lt_succ_of_le hk) heb hbd, hfr ▸ hfr₀⟩⟩

/-- Inner swap step of the inside-out Fisher–Yates loop at index `i` and sampled offset `j`. -/
@[expose] def fySwapDetProg : ((FySchemeEnv × ℕ) × ℕ) × ℕ → Memory.Prog ℕ
  | (((senv, permBitOff), i), j) => do
    let offI ← pure (permBitOff + i * senv.elemBits)
    if j < i then
      let offJ ← pure (permBitOff + j * senv.elemBits)
      let oldVal ← readBitsAtGenProg ⟨senv.streamBase, offJ, senv.elemBits, senv.w⟩
      writeBitsAtGenProg (⟨senv.streamBase, offI, senv.elemBits, senv.w⟩, oldVal)
      writeBitsAtGenProg (⟨senv.streamBase, offJ, senv.elemBits, senv.w⟩, i)
      pure (i + 1)
    else
      writeBitsAtGenProg (⟨senv.streamBase, offI, senv.elemBits, senv.w⟩, i)
      pure (i + 1)

private theorem realizes_fySwapDet :
    Realizes .exact fySwapDetProg WordEncoding.encode WordEncoding.encode
      (fun w (((senv, permBitOff), i), j) s =>
        j ≤ i ∧ StreamDomain w senv (permBitOff + (i + 1) * senv.elemBits) s)
      (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen]
  · exact (h.2.swap_facts le_rfl).1
  · exact (h.2.swap_facts h.1).1
  · exact (h.2.swap_facts h.1).2.2 rfl
  · exact (h.2.swap_facts le_rfl).2.2 (clientState_readBitsAtGenProg _ _ ▸ rfl)
  · exact (h.2.swap_facts h.1).2.2
      (by rw [clientState_readBitsAtGenProg, clientState_writeBitsAtGenProg])
  · exact (h.2.swap_facts le_rfl).2.1
  · exact (h.2.swap_facts le_rfl).2.2 rfl
  · exact (h.2.swap_facts le_rfl).2.1

private theorem memoryCost_fySwapDetProg_le (d : FySchemeEnv × ℕ) (i j : ℕ) (s : Memory.State) :
    memoryCost (fySwapDetProg ((d, i), j)) s ≤ 10 := by
  simp only [fySwapDetProg, pure_bind]
  split_ifs <;> simp [client_simps]

private def fySwapMem (senv : FySchemeEnv) (permBitOff i j w : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let offI := permBitOff + i * senv.elemBits
  if j < i then
    let offJ := permBitOff + j * senv.elemBits
    writeBitsAt senv.streamBase offJ senv.elemBits w
      (writeBitsAt senv.streamBase offI senv.elemBits w mem
        (readBitsAt senv.streamBase offJ senv.elemBits w mem)) i
  else writeBitsAt senv.streamBase offI senv.elemBits w mem i

private theorem fySwapMem_isPermSlice {w permBitOff i : ℕ} {senv : FySchemeEnv} {mem : ℕ → ℕ}
    {σ : Equiv.Perm (Fin i)} (hw : 0 < w) (hi_pow : i + 1 ≤ 2 ^ senv.elemBits)
    (hslice : IsPermSlice senv.streamBase permBitOff senv.elemBits w i σ mem) (c : Fin (i + 1)) :
    IsPermSlice senv.streamBase permBitOff senv.elemBits w (i + 1) (fyStepEquiv i (c, σ))
      (fySwapMem senv permBitOff i c.val w mem) := by
  intro k
  have hi_lt : i < 2 ^ senv.elemBits := Nat.lt_of_succ_le hi_pow
  have hwr {a b v : ℕ} {m : ℕ → ℕ} (hv : v < 2 ^ senv.elemBits) :
      readBitsAt senv.streamBase (permBitOff + a * senv.elemBits) senv.elemBits w
        (writeBitsAt senv.streamBase (permBitOff + b * senv.elemBits) senv.elemBits w m v) =
      if a = b then v
      else readBitsAt senv.streamBase (permBitOff + a * senv.elemBits) senv.elemBits w m := by
    split_ifs with h
    · exact h ▸ readBitsAt_writeBitsAt_self _ _ _ _ _ hv
    · exact readBitsAt_writeBitsAt_of_disjoint hw
        ((Nat.lt_or_gt_of_ne (Ne.symm h)).imp
          (fun h => Nat.add_assoc .. ▸
            Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt h) _)
          (fun h => Nat.add_assoc .. ▸
            Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt h) _)) _ _
  dsimp only [fySwapMem]
  rw [fyStepEquiv_apply]
  cases c using Fin.lastCases with
  | last =>
    rw [Fin.val_last, ite_eq_right (lt_irrefl i), hwr hi_lt]
    cases k using Fin.lastCases with
    | last => simp
    | cast k => simpa [k.isLt.ne] using hslice k
  | cast j =>
    rw [Fin.val_castSucc, ite_eq_left j.isLt, hslice j, hwr hi_lt, hwr ((σ j).isLt.trans hi_lt)]
    cases k using Fin.lastCases with
    | last => simp [j.isLt.ne']
    | cast k =>
      rcases eq_or_ne k j with rfl | hkj
      · simp
      · simp [Fin.val_ne_of_ne hkj, k.isLt.ne, hslice k,
          Equiv.swap_apply_of_ne_of_ne (Option.some_ne_none k) ((Option.some_injective _).ne hkj)]

private theorem fySwapMem_disjoint {w permBitOff i : ℕ} {senv : FySchemeEnv} {mem : ℕ → ℕ}
    (hw : 0 < w) (c : Fin (i + 1)) {pos k : ℕ}
    (hpos : pos + k ≤ permBitOff ∨ permBitOff + (i + 1) * senv.elemBits ≤ pos) :
    readBitsAt senv.streamBase pos k w (fySwapMem senv permBitOff i c.val w mem) =
      readBitsAt senv.streamBase pos k w mem := by
  have hwr {idx : ℕ} (hidx : idx < i + 1) (m : ℕ → ℕ) (v : ℕ) :=
    readBitsAt_writeBitsAt_of_disjoint (base := senv.streamBase) (bitPos' := pos) (k' := k) hw
      (hpos.elim (fun h => .inr (by omega)) fun h => .inl
        (((Nat.add_assoc permBitOff _ _).symm ▸
          Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := senv.elemBits) hidx)
            permBitOff).trans h)) m v
  dsimp only [fySwapMem]
  split_ifs
  · exact (hwr c.isLt _ _).trans (hwr (Nat.lt_succ_self i) _ _)
  · exact hwr (Nat.lt_succ_self i) _ _

private theorem fySwapMem_wf_and_frame {w totalBits permBitOff i : ℕ} {senv : FySchemeEnv}
    {s₀ : Memory.State} (heb : 0 < senv.elemBits) (hebw : senv.elemBits ≤ w)
    (hbd : permBitOff + (i + 1) * senv.elemBits ≤ totalBits)
    (hwf₀ : Memory.WellFormed w s₀) (c : Fin (i + 1)) :
    Memory.WellFormed w ⟨fySwapMem senv permBitOff i c.val w s₀.mem, s₀.frontier⟩ ∧
    (∀ a, ¬(senv.streamBase ≤ a ∧ a < senv.streamBase + packedWords totalBits 1 w) →
      fySwapMem senv permBitOff i c.val w s₀.mem a = s₀.mem a) := by
  have hw := lt_of_lt_of_le heb hebw
  have hI := slot_lt (Nat.lt_succ_self i) heb hbd
  have hJ := slot_lt c.isLt heb hbd
  dsimp only [fySwapMem]
  split_ifs
  · exact ⟨(hwf₀.writeBitsAt hebw _).writeBitsAt hebw _,
      fun a ha => (writeBitsAt_outside hw hJ _ _ ha).trans (writeBitsAt_outside hw hI _ _ ha)⟩
  · exact ⟨hwf₀.writeBitsAt hebw _, fun a ha => writeBitsAt_outside hw hI _ _ ha⟩

/-- Randomized single step of the Fisher–Yates permutation sampler at index `i`. -/
@[expose] def fyStepGenProg : (FySchemeEnv × ℕ) × ℕ → ProbOracleComp Memory.Op.Result ℕ
  | (d, i) =>
    (Fin.val <$> ProbOracleComp.sample (ProbComp.unifFin i)) >>= fun j =>
      OracleComp.liftRight (fySwapDetProg ((d, i), j))

private theorem realizesRand_fyStepGen :
    RealizesRand .exact fyStepGenProg WordEncoding.encode WordEncoding.encode
      (fun w ((senv, permBitOff), i) s =>
        StreamDomain w senv (permBitOff + (i + 1) * senv.elemBits) s)
      (fun _ _ => 12) (fun _ _ => 1) := by
  realize [realizes_fySwapDet]
  · exact fun _ hi => ⟨hi, h⟩
  · exact Finset.sup_le fun i _ => (memoryCost_fySwapDetProg_le _ _ i s).trans (by omega)

private theorem fyStep_run_eq {w permBitOff i : ℕ} {senv : FySchemeEnv} {s₀ : Memory.State}
    (hw_eq : senv.w = w) :
    ((Memory.spec w).toRandomized.withCoins.run (fyStepGenProg ((senv, permBitOff), i)) s₀) =
      (PMF.uniformOfFintype (Fin (i + 1))).map fun c : Fin (i + 1) =>
        (i + 1, (⟨fySwapMem senv permBitOff i c.val w s₀.mem, s₀.frontier⟩ : Memory.State)) := by
  subst hw_eq
  rw [fyStepGenProg, RandomizedSpec.run_bind, RandomizedSpec.run_map,
    RandomizedSpec.withCoins_run_sample, ProbComp.eval_unifFin, PMF.map_comp, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun c => ?_)
  dsimp only [Function.comp_apply]
  rw [RandomizedSpec.withCoins_run_liftRight, StateTransitionSpec.run_toRandomized,
    Cslib.DataStructure.eval, clientResult_width, clientState_width]
  simp only [fySwapDetProg, fySwapMem, pure_bind]
  split_ifs
  · simp only [client_simps, clientResult_readBitsAtGenProg, clientState_readBitsAtGenProg,
      clientState_writeBitsAtGenProg]
  · simp only [client_simps, clientState_writeBitsAtGenProg]

private theorem fyStep_demonicValid {w totalBits permBitOff i : ℕ} {senv : FySchemeEnv}
    {s₀ : Memory.State} (hw_eq : senv.w = w) (heb : 0 < senv.elemBits)
    (hebw : senv.elemBits ≤ w) (hbd : permBitOff + (i + 1) * senv.elemBits ≤ totalBits)
    (hwf₀ : Memory.WellFormed w s₀)
    (hfr₀ : senv.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) :
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀
      (fyStepGenProg ((senv, permBitOff), i)) := by
  subst hw_eq
  have hw := lt_of_lt_of_le heb hebw
  have hI {val} := (writeBitsAtGenProg_framedTriple_unit (val := val) hebw
    (slot_lt (Nat.lt_succ_self i) heb hbd) hwf₀ hfr₀).validHistory
  rw [fyStepGenProg, ← bind_pure_comp, bind_assoc]
  refine (Memory.spec senv.w).toRandomized.demonicValid_sample_bind fun c => ?_
  have hJ := slot_lt c.isLt heb hbd
  rw [pure_bind, RandomizedSpec.demonicValid_liftRight_iff,
    StateTransitionSpec.toRandomized_demonicValid_iff,
    (Memory.spec senv.w).demonicValid_iff_validHistory_runClient]
  simp only [fySwapDetProg, pure_bind]
  split_ifs
  · simp only [client_simps, clientState_width, clientState_readBitsAtGenProg,
      clientState_writeBitsAtGenProg]
    exact ⟨(readBitsAtGenProg_framedTriple (w := senv.w) rfl hw hJ hfr₀).validHistory,
      hI, (writeBitsAtGenProg_framedTriple_unit hebw hJ
        (hwf₀.writeBitsAt hebw _) hfr₀).validHistory, trivial⟩
  · simp only [client_simps, clientState_width, clientState_writeBitsAtGenProg]
    exact ⟨hI, trivial⟩

/-- Inner loop sampling one uniform permutation of `fuel` elements from index `curIdx`. -/
@[expose] def samplePermLoop (d : FySchemeEnv × ℕ) : ℕ → ℕ → ProbOracleComp Memory.Op.Result ℕ
  | 0, curIdx => pure curIdx
  | n + 1, curIdx => fyStepGenProg (d, curIdx) >>= samplePermLoop d n

private theorem samplePermLoop_succ_right (d : FySchemeEnv × ℕ) :
    ∀ (m a : ℕ), samplePermLoop d (m + 1) a =
      samplePermLoop d m a >>= fun b => fyStepGenProg (d, b)
  | 0, _ => (bind_pure _).trans (pure_bind _ _).symm
  | m + 1, _ => (congrArg _ (funext (samplePermLoop_succ_right d m))).trans (bind_assoc _ _ _).symm

private theorem samplePermLoop_support_pure {w permBitOff fuel idx₀ b : ℕ} {senv : FySchemeEnv}
    {s₀ s' : Memory.State} (hw_eq : senv.w = w) (hw : 0 < w)
    (hsup : (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
      (samplePermLoop (senv, permBitOff) fuel idx₀) s₀).support) :
    b = fuel + idx₀ ∧ s'.frontier = s₀.frontier ∧
    (∀ pos k, (pos + k ≤ permBitOff ∨ permBitOff + (fuel + idx₀) * senv.elemBits ≤ pos) →
      readBitsAt senv.streamBase pos k w s'.mem =
        readBitsAt senv.streamBase pos k w s₀.mem) ∧
    (∀ σ, fuel + idx₀ ≤ 2 ^ senv.elemBits →
      IsPermSlice senv.streamBase permBitOff senv.elemBits w idx₀ σ s₀.mem →
      IsPermSlice senv.streamBase permBitOff senv.elemBits w (fuel + idx₀)
        (extractPerm senv.streamBase permBitOff senv.elemBits w (fuel + idx₀) s'.mem)
        s'.mem) := by
  induction fuel generalizing idx₀ s₀ with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsup)
    rw [Nat.zero_add]
    exact ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ hσ => (extractPerm_of_isPermSlice hσ).symm ▸ hσ⟩
  | succ m ih =>
    rw [samplePermLoop, RandomizedSpec.run_bind, fyStep_run_eq hw_eq, PMF.bind_map,
      PMF.mem_support_bind_iff] at hsup
    obtain ⟨c, _, hs₂⟩ := hsup
    obtain ⟨hb_eq, hfr_eq, hbits₂, hsl₂⟩ := ih hs₂
    rw [Nat.succ_add]
    refine ⟨hb_eq, hfr_eq, fun pos k hpos => (hbits₂ pos k hpos).trans
      (fySwapMem_disjoint hw c (hpos.imp id fun hge =>
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) _).trans hge)),
      fun σ hpow hσ => hsl₂ (fyStepEquiv idx₀ (c, σ)) hpow
        (fySwapMem_isPermSlice hw (by omega) hσ c)⟩

private theorem samplePermLoop_valid_frame {w totalBits permBitOff fuel idx₀ : ℕ}
    {senv : FySchemeEnv} {s₀ : Memory.State} (hw_eq : senv.w = w) (heb : 0 < senv.elemBits)
    (hebw : senv.elemBits ≤ w) (hwf₀ : Memory.WellFormed w s₀)
    (hbd : permBitOff + (fuel + idx₀) * senv.elemBits ≤ totalBits)
    (hfr₀ : senv.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) :
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀
      (samplePermLoop (senv, permBitOff) fuel idx₀) ∧
    ∀ b s',
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (samplePermLoop (senv, permBitOff) fuel idx₀) s₀).support →
      Memory.WellFormed w s' ∧
      ∀ a, ¬(senv.streamBase ≤ a ∧ a < senv.streamBase + packedWords totalBits 1 w) →
        s'.mem a = s₀.mem a := by
  induction fuel generalizing idx₀ s₀ with
  | zero =>
    refine ⟨StateTransitionSpec.DemonicValid.pure _ _, fun b s' hsup => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsup)
    exact ⟨hwf₀, fun _ _ => rfl⟩
  | succ m ih =>
    rw [Nat.succ_add] at hbd
    have hbd1 : permBitOff + (idx₀ + 1) * senv.elemBits ≤ totalBits :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)) _).trans hbd
    refine ⟨StateTransitionSpec.DemonicValid.bind
      (fyStep_demonicValid hw_eq heb hebw hbd1 hwf₀ hfr₀) fun _ _ _ hrun₁ => ?_,
      fun b s' hsup => ?_⟩
    · obtain ⟨c, _, heq⟩ := (PMF.mem_support_map_iff ..).mp (fyStep_run_eq hw_eq ▸
        (Memory.spec w).toRandomized.withCoins.mem_support_run_of_clientRun hrun₁)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact (ih (fySwapMem_wf_and_frame heb hebw hbd1 hwf₀ c).1 hbd hfr₀).1
    · rw [samplePermLoop, RandomizedSpec.run_bind, fyStep_run_eq hw_eq, PMF.bind_map,
        PMF.mem_support_bind_iff] at hsup
      obtain ⟨c, _, hs₂⟩ := hsup
      obtain ⟨hwf₁, hout₁⟩ := fySwapMem_wf_and_frame heb hebw hbd1 hwf₀ c
      exact ((ih hwf₁ hbd hfr₀).2 b s' hs₂).imp id fun hout₂ a ha => (hout₂ a ha).trans (hout₁ a ha)

private theorem realizesRand_samplePermLoop :
    RealizesRand .exact (fun ((d, idx₀), fuel) => samplePermLoop d fuel idx₀)
      WordEncoding.encode WordEncoding.encode
      (fun w (((senv, permBitOff), idx₀), fuel) s =>
        StreamDomain w senv (permBitOff + (idx₀ + fuel) * senv.elemBits) s)
      (fun ((_, _), fuel) _ => fuel * 13) (fun ((_, _), fuel) _ => fuel) :=
  (RealizesRand.iterate WordEncoding.encode WordEncoding.encode (loop := samplePermLoop)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => 12) (fun _ _ => 1)
      realizesRand_fyStepGen).consequence fun _ _ _ _ _ hdom =>
    ⟨fun _ hj _ _ hsup =>
      let ⟨tb, hw_eq, heb, hebw, hbd, hfit, hfr₀⟩ := hdom
      let ⟨hb, hfr, _⟩ := samplePermLoop_support_pure hw_eq (lt_of_lt_of_le heb hebw) hsup
      ⟨⟨tb, hw_eq, heb, hebw,
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _).trans hbd, hfit,
          hfr.symm ▸ hfr₀⟩, le_rfl, le_rfl⟩,
     le_rfl, (Nat.mul_one _).le⟩

private theorem samplePerm_law {w permBitOff m : ℕ} {senv : FySchemeEnv}
    {s₀ : Memory.State} (hw_eq : senv.w = w) (hw : 0 < w)
    (hpow : m ≤ 2 ^ senv.elemBits) :
    (((Memory.spec w).toRandomized.withCoins.run (samplePermLoop (senv, permBitOff) m 0) s₀).map
      fun (_, s') => extractPerm senv.streamBase permBitOff senv.elemBits w m s'.mem) =
      PMF.uniformOfFintype (Equiv.Perm (Fin m)) := by
  induction m with
  | zero => exact Cslib.Probability.PMF.eq_of_subsingleton _ _
  | succ m ih =>
    rw [samplePermLoop_succ_right, RandomizedSpec.run_bind, PMF.map_bind]
    refine (PMF.bind_congr_on_support _ _
      ((fun σ => (PMF.uniformOfFintype (Fin (m + 1))).map fun c => fyStepEquiv m (c, σ)) ∘
        fun (_, s') => extractPerm senv.streamBase permBitOff senv.elemBits w m s'.mem)
      fun ⟨b_mid, s_mid⟩ hs1 => ?_).trans ?_
    · rw [← PMF.bind_map, ih (by omega)]
      relabel_uniform ((Equiv.prodComm _ _).trans (fyStepEquiv m))
    · obtain ⟨hb, _, _, hsl_m⟩ := samplePermLoop_support_pure hw_eq hw hs1
      rw [Nat.add_zero] at hb hsl_m
      subst hb
      dsimp only [Function.comp_apply]
      rw [fyStep_run_eq hw_eq, PMF.map_comp]
      exact PMF.map_congr_on_support _ _ _ fun c _ =>
        extractPerm_of_isPermSlice
          (fySwapMem_isPermSlice hw hpow (hsl_m 1 (by omega) fun k => Fin.elim0 k) c)

/-- One permutation-sampling iteration advancing the bitstream offset by one permutation block. -/
@[expose] def sampleSchemeStepGenProg : FySchemeEnv × ℕ → ProbOracleComp Memory.Op.Result ℕ
  | (senv, curOff) =>
    samplePermLoop (senv, curOff) senv.permLen 0 >>= fun _ =>
      pure (curOff + senv.permLen * senv.elemBits)

private theorem realizesRand_sampleSchemeStepGen :
    RealizesRand .exact sampleSchemeStepGenProg WordEncoding.encode WordEncoding.encode
      (fun w (senv, curOff) s => StreamDomain w senv (curOff + senv.permLen * senv.elemBits) s)
      (fun (senv, _) _ => senv.permLen * 13 + 3) (fun (senv, _) _ => senv.permLen) := by
  realize [realizesRand_samplePermLoop]
  · simpa only [Nat.zero_add] using h
  · obtain ⟨_, _, _, _, hbd, hfit_tb, _⟩ := h
    exact fun _ _ _ => hbd.trans_lt hfit_tb

/-- Runtime-bounded outer loop sampling `fuel` independent permutations starting at `curOff`. -/
@[expose] def sampleSchemeLoop (senv : FySchemeEnv) : ℕ → ℕ → ProbOracleComp Memory.Op.Result ℕ
  | 0, curOff => pure curOff
  | n + 1, curOff => sampleSchemeStepGenProg (senv, curOff) >>= sampleSchemeLoop senv n

/-- Sampling `0` permutations via `sampleSchemeLoop` returns `curOff` without modifying memory. -/
@[simp] theorem sampleSchemeLoop_zero (senv : FySchemeEnv) (curOff : ℕ) :
    sampleSchemeLoop senv 0 curOff = pure curOff := rfl

private theorem sampleSchemeLoop_succ (senv : FySchemeEnv) (m off₀ : ℕ) :
    sampleSchemeLoop senv (m + 1) off₀ =
      samplePermLoop (senv, off₀) senv.permLen 0 >>= fun _ =>
        sampleSchemeLoop senv m (off₀ + senv.permLen * senv.elemBits) := by
  simp only [sampleSchemeLoop, sampleSchemeStepGenProg, bind_assoc, pure_bind]

/-- Visible safety domain for `sampleSchemeLoop`. -/
@[expose] def SampleSchemeLoopPre (w : ℕ) : (FySchemeEnv × ℕ) × ℕ → Memory.State → Prop
  | ((senv, off₀), fuel), s =>
    ∃ totalBits, senv.w = w ∧ 0 < senv.elemBits ∧ senv.elemBits ≤ w ∧
      off₀ + fuel * (senv.permLen * senv.elemBits) ≤ totalBits ∧ Fits w totalBits ∧
      senv.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem sampleSchemeLoop_disjoint {w fuel off₀ b pos k : ℕ} {senv : FySchemeEnv}
    {s₀ s' : Memory.State} (hw_eq : senv.w = w) (hw : 0 < w)
    (hsup : (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
      (sampleSchemeLoop senv fuel off₀) s₀).support)
    (hpos : pos + k ≤ off₀ ∨ off₀ + fuel * (senv.permLen * senv.elemBits) ≤ pos) :
    readBitsAt senv.streamBase pos k w s'.mem =
      readBitsAt senv.streamBase pos k w s₀.mem := by
  induction fuel generalizing off₀ s₀ with
  | zero =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsup)
    rfl
  | succ m ih =>
    rw [add_succ_mul] at hpos
    rw [sampleSchemeLoop_succ, RandomizedSpec.run_bind, PMF.mem_support_bind_iff] at hsup
    obtain ⟨⟨_, s₁⟩, hsp, hs₂⟩ := hsup
    exact (ih hs₂ (hpos.imp (by omega) id)).trans
      ((samplePermLoop_support_pure hw_eq hw hsp).2.2.1 pos k
        (hpos.imp id fun h => (Nat.le_add_right _ _).trans h))

/-- Pathwise `DemonicValid`, return offset, frame preservation, and `IsPermSlice` support
invariant for `sampleSchemeLoop`. -/
theorem sampleSchemeLoop_support {w totalBits fuel off₀ : ℕ} {senv : FySchemeEnv}
    {s₀ : Memory.State} (hw_eq : senv.w = w) (heb : 0 < senv.elemBits)
    (hebw : senv.elemBits ≤ w) (hwf₀ : Memory.WellFormed w s₀)
    (hbd : off₀ + fuel * (senv.permLen * senv.elemBits) ≤ totalBits)
    (hfr₀ : senv.streamBase + packedWords totalBits 1 w ≤ s₀.frontier) :
    (Memory.spec w).toRandomized.withCoins.toSpec.DemonicValid s₀
      (sampleSchemeLoop senv fuel off₀) ∧
    ∀ b s',
      (b, s') ∈ ((Memory.spec w).toRandomized.withCoins.run
        (sampleSchemeLoop senv fuel off₀) s₀).support →
      b = off₀ + fuel * (senv.permLen * senv.elemBits) ∧
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      (∀ a, ¬(senv.streamBase ≤ a ∧ a < senv.streamBase + packedWords totalBits 1 w) →
        s'.mem a = s₀.mem a) ∧
      (∀ pos k, (pos + k ≤ off₀ ∨ off₀ + fuel * (senv.permLen * senv.elemBits) ≤ pos) →
        readBitsAt senv.streamBase pos k w s'.mem =
          readBitsAt senv.streamBase pos k w s₀.mem) ∧
      (senv.permLen ≤ 2 ^ senv.elemBits →
        ∀ idx : Fin fuel,
          IsPermSlice senv.streamBase (off₀ + idx.val * (senv.permLen * senv.elemBits))
            senv.elemBits w senv.permLen
            (extractPerm senv.streamBase (off₀ + idx.val * (senv.permLen * senv.elemBits))
              senv.elemBits w senv.permLen s'.mem) s'.mem) := by
  have hw := lt_of_lt_of_le heb hebw
  induction fuel generalizing off₀ s₀ with
  | zero =>
    refine ⟨StateTransitionSpec.DemonicValid.pure _ _, fun b s' hsup => ?_⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).mp hsup)
    exact ⟨by simp, rfl, hwf₀, fun _ _ => rfl, fun _ _ _ => rfl, fun _ k => Fin.elim0 k⟩
  | succ m ih =>
    rw [add_succ_mul] at hbd
    obtain ⟨hdv_p, hvf_p⟩ := samplePermLoop_valid_frame (idx₀ := 0) hw_eq heb hebw hwf₀
      ((Nat.le_add_right _ _).trans hbd) hfr₀
    rw [sampleSchemeLoop_succ]
    refine ⟨StateTransitionSpec.DemonicValid.bind hdv_p fun e s₁ _ hrun₁ => ?_,
      fun b s' hsup => ?_⟩
    · have hsp := (Memory.spec w).toRandomized.withCoins.mem_support_run_of_clientRun hrun₁
      exact (ih (hvf_p e s₁ hsp).1 hbd
        ((samplePermLoop_support_pure hw_eq hw hsp).2.1.symm ▸ hfr₀)).1
    · have hdisj := fun pos k =>
        sampleSchemeLoop_disjoint hw_eq hw (sampleSchemeLoop_succ .. ▸ hsup) (pos := pos) (k := k)
      rw [RandomizedSpec.run_bind, PMF.mem_support_bind_iff] at hsup
      obtain ⟨⟨e, s₁⟩, hsp, hs₂⟩ := hsup
      obtain ⟨_, hfr₁, _, hsl₁⟩ := samplePermLoop_support_pure hw_eq hw hsp
      obtain ⟨hwf₁, hout₁⟩ := hvf_p e s₁ hsp
      obtain ⟨hb_eq, hfr_eq, hwf', hout₂, hbits₂, hsl_rest⟩ :=
        (ih hwf₁ hbd (hfr₁.symm ▸ hfr₀)).2 b s' hs₂
      rw [Nat.add_zero] at hsl₁
      refine ⟨hb_eq.trans (add_succ_mul off₀ m _).symm, hfr_eq.trans hfr₁, hwf',
        fun a ha => (hout₂ a ha).trans (hout₁ a ha), hdisj, fun hpow => Fin.cases ?_ fun j => ?_⟩
      · have hslice_eq (k : Fin senv.permLen) := hbits₂ _ _ (Or.inl
          ((Nat.add_assoc off₀ _ _).symm ▸
            Nat.add_le_add_left
              (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := senv.elemBits) k.isLt) off₀))
        simp only [Fin.val_zero, zero_mul, add_zero]
        rw [extractPerm_congr hslice_eq]
        exact fun k => (hslice_eq k).trans (hsl₁ 1 hpow (fun j => Fin.elim0 j) k)
      · simpa only [Fin.val_succ, add_succ_mul off₀ j.val] using hsl_rest hpow j

/-- Uniform parameter-free `RealizesRand .exact` certificate for `sampleSchemeLoop`. -/
theorem realizesRand_sampleSchemeLoopGen :
    RealizesRand .exact (fun ((senv, off₀), fuel) => sampleSchemeLoop senv fuel off₀)
      WordEncoding.encode WordEncoding.encode
      SampleSchemeLoopPre
      (fun ((senv, _), fuel) _ => fuel * (senv.permLen * 13 + 4))
      (fun ((senv, _), fuel) _ => fuel * senv.permLen) :=
  (RealizesRand.iterate WordEncoding.encode WordEncoding.encode (loop := sampleSchemeLoop)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun ((senv, _), _) _ => senv.permLen * 13 + 3) (fun ((senv, _), _) _ => senv.permLen)
    realizesRand_sampleSchemeStepGen).consequence fun _ ⟨⟨senv, off₀⟩, _⟩ _ _ hwf₀
      ⟨tb, hw_eq, heb, hebw, hbd, hfit, hfr⟩ =>
    ⟨fun _ hj _ _ hsup =>
      let ⟨hb, hfr_eq, _⟩ := (sampleSchemeLoop_support hw_eq heb hebw hwf₀
        ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hj.le) _).trans hbd) hfr).2 _ _ hsup
      ⟨⟨tb, hw_eq, heb, hebw, hb ▸ ((Nat.add_assoc off₀ _ _).symm ▸
          Nat.add_le_add_left
            (Cslib.Tactic.StrideOmega.mul_add_le_of_lt (s := senv.permLen * senv.elemBits) hj)
            off₀).trans hbd,
        hfit, hfr_eq.symm ▸ hfr⟩,
        le_rfl, le_rfl⟩,
     le_rfl, le_rfl⟩

/-- Sampling `U'` permutations of length `senv.permLen` via `sampleSchemeLoop` induces the exact
product-uniform law `PMF.uniformOfFintype (Fin U' → Equiv.Perm (Fin senv.permLen))`. -/
theorem sampleScheme_law {w U' off₀ : ℕ} {senv : FySchemeEnv} {s₀ : Memory.State}
    (hw_eq : senv.w = w) (hw : 0 < w) (hpow : senv.permLen ≤ 2 ^ senv.elemBits) :
    (((Memory.spec w).toRandomized.withCoins.run (sampleSchemeLoop senv U' off₀) s₀).map
      fun (_, s') => fun a : Fin U' =>
        extractPerm senv.streamBase (off₀ + a.val * (senv.permLen * senv.elemBits))
          senv.elemBits w senv.permLen s'.mem) =
      PMF.uniformOfFintype (Fin U' → Equiv.Perm (Fin senv.permLen)) := by
  induction U' generalizing off₀ s₀ with
  | zero => exact Cslib.Probability.PMF.eq_of_subsingleton _ _
  | succ m ih =>
    rw [sampleSchemeLoop_succ, RandomizedSpec.run_bind, PMF.map_bind]
    refine (PMF.bind_congr_on_support _ _
      ((fun hd => (PMF.uniformOfFintype (Fin m → Equiv.Perm (Fin senv.permLen))).map
          (Fin.cons hd)) ∘
        fun (_, s₁) => extractPerm senv.streamBase off₀ senv.elemBits w senv.permLen s₁.mem)
      fun ⟨_, s₁⟩ _ => ?_).trans ?_
    · rw [← PMF.bind_map, samplePerm_law hw_eq hw hpow]
      relabel_uniform (Fin.consEquiv fun _ : Fin (m + 1) => Equiv.Perm (Fin senv.permLen))
    · dsimp only [Function.comp_apply]
      rw [← ih, PMF.map_comp]
      refine PMF.map_congr_on_support _ _ _ fun ⟨_, _⟩ hs2 => funext (Fin.cases ?_ fun j => ?_)
      · simpa only [Function.comp_apply, Fin.cons_zero, Fin.val_zero, zero_mul, add_zero] using
          extractPerm_congr fun k =>
            sampleSchemeLoop_disjoint hw_eq hw hs2 (Or.inl
              (Nat.add_assoc .. ▸
                Nat.add_le_add_left (Cslib.Tactic.StrideOmega.mul_add_le_of_lt k.isLt) _))
      · simp only [Function.comp_apply, Fin.cons_succ, Fin.val_succ, add_succ_mul off₀ j.val]

/-- Exact `DynamicMatching.schemePMF U' n'` uniformity when `senv.permLen = U' + n'`. -/
theorem sampleScheme_eq_schemePMF {w U' n' off₀ : ℕ} {senv : FySchemeEnv}
    {s₀ : Memory.State} (hw_eq : senv.w = w) (hw : 0 < w)
    (hplen : senv.permLen = U' + n') (hpow : U' + n' ≤ 2 ^ senv.elemBits) :
    (((Memory.spec w).toRandomized.withCoins.run (sampleSchemeLoop senv U' off₀) s₀).map
      fun (_, s') => extractScheme senv.streamBase off₀ senv.elemBits w U' n' s'.mem) =
      DynamicMatching.schemePMF U' n' := by
  rcases senv with ⟨_, _, _, _⟩
  subst hplen
  exact (sampleScheme_law hw_eq hw hpow).trans
    (DynamicMatching.schemePMF_eq_uniformOfFintype _ _).symm

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SchemeSampler

end
