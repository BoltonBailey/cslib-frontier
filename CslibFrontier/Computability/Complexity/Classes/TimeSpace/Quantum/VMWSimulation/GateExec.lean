/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Quantum.VMWSimulation.Compiler
import CslibFrontier.Foundations.Data.Nat.Bitwise.Projection
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UpdateSimp

/-!
# Branch-0 quantum gate-body execution for the VMW Word-RAM compiler

This module verifies that every compiled Branch-0 quantum gadget in `qopBranch0Code` (unitaries
`hadamard`, `not`, `cnot`, `toffoli`, mid-circuit `measure` and `reset`, and classically controlled
`condNot` and `condHadamard`) preserves the simulation invariant `SimInv0` across all branches in
its support and induces the exact single-step pair-of-paths transition kernel `pairStepPMF`.

## Main definitions

* `Cslib.Complexity.VMW.extractPairState`: decode the `PairState q` encoded in simulator Word-RAM
  data `d`.
* `Cslib.Complexity.VMW.PairStepExec`: bundled execution, invariant-preservation, and exact-law
  witness for a Branch-0 quantum block.

## Main results

* `Cslib.Complexity.VMW.extractPairState_of_simInv0`: `extractPairState` recovers `st` whenever
  `SimInv0 w q d_cl st d` holds.
* `Cslib.Complexity.VMW.exec_coinKill`: fair-coin abort gadget shared between Branch-0
  `condHadamard` and Branch-1 `branch1FlipCode`.
* `Cslib.Complexity.VMW.exec_qopBranch0Code`: exact single-step execution and law agreement for
  every well-formed `QuantumRegOp`.

## Implementation notes

* `PairStepExec` packages the three-part simulation witness (`ExecRandInW`, support invariant, and
  extracted `PMF` law) into a `Prop`-valued structure, avoiding repeated 3-conjunct existentials.
* `exec_loadPair` and `exec_loadPair_branchEq` take unbundled scratch-register range bounds so
  callers pass clean atomic arithmetic hypotheses.
-/

public section

namespace Cslib.Complexity.VMW

open Cslib.WordRAM Cslib.Quantum Cslib.Probability
open scoped ENNReal

variable {r : ℕ}

/-! ### Pair-state decoding and bundled gate-step witness -/

/-- Decode the `PairState q` stored in simulator registers and high memory blocks of `d`. -/
@[expose] noncomputable def extractPairState (w q : ℕ) (d : Data (r + 12)) : PairState q :=
  if d.regs (rAlive r) = 0 then .dead
  else
    .alive
      (fun j : Fin q => if j.val < 2 ^ (w - 2) then decide (d.mem (2 ^ (w - 1) + j.val) = 1)
        else false)
      (fun j : Fin q => if j.val < 2 ^ (w - 2) then
        decide (d.mem (2 ^ (w - 1) + 2 ^ (w - 2) + j.val) = 1) else false)
      (decide (d.regs (rSign r) = 1))

/-- `extractPairState` faithfully recovers `st` from any state satisfying `SimInv0`. -/
theorem extractPairState_of_simInv0 {w q : ℕ} {d_cl : Data r} {st : PairState q}
    {d : Data (r + 12)} (hinv : SimInv0 w q d_cl st d) :
    extractPairState w q d = st := by
  cases st with
  | dead => simp [extractPairState, hinv.pair_match]
  | alive x x' σ =>
    have hm := hinv.pair_match
    have hdec (b : Bool) : decide (b.toNat = 1) = b := by cases b <;> rfl
    simp only [extractPairState, hm.reg_alive, one_ne_zero, ↓reduceIte, PairState.alive.injEq,
      hm.reg_sign, hdec, and_true]
    refine ⟨funext fun j => ?_, funext fun j => ?_⟩
    · by_cases hj : j.val < 2 ^ (w - 2)
      · simp [hj, hm.mem_x j hj]
      · simp [hj, hm.high_x j (Nat.le_of_not_lt hj)]
    · by_cases hj : j.val < 2 ^ (w - 2)
      · simp [hj, hm.mem_x' j hj]
      · simp [hj, hm.high_x' j (Nat.le_of_not_lt hj)]

/-- Bundled execution, invariant-preservation, and pair-state distribution witness for a Branch-0
quantum gadget. -/
structure PairStepExec (w q : ℕ) (W : Finset ℕ) (code : Code .standard (r + 12))
    (d_cl : Data r) (d : Data (r + 12)) (target : PMF (PairState q))
    (m : ProbComp (Data (r + 12) × ℕ)) : Prop where
  /-- Loop-free randomized execution within the simulator write footprint. -/
  exec : ExecRandInW w (vmwWriteSet w q W) code d m
  /-- Every state in the support satisfies `SimInv0` for some pair state `st'`. -/
  support_inv : ∀ z ∈ m.support, ∃ st', SimInv0 w q d_cl st' z.1
  /-- Extracting the pair state from `m` yields the exact target distribution. -/
  law : ((fun z => extractPairState w q z.1) <$> m).eval = target

/-! ### Shared gate-body primitives -/

private theorem PairStepExec.of_map {w q : ℕ} {W : Finset ℕ} {c c' : Code .standard (r + 12)}
    {d_cl : Data r} {d d' : Data (r + 12)} {target target' : PMF (PairState q)}
    {m : ProbComp (Data (r + 12) × ℕ)} {f : ℕ → ℕ}
    (h : PairStepExec w q W c d_cl d target m)
    (hexec : ExecRandInW w (vmwWriteSet w q W) c' d' ((fun z => (z.1, f z.2)) <$> m))
    (htarget : target = target') :
    PairStepExec w q W c' d_cl d' target' ((fun z => (z.1, f z.2)) <$> m) :=
  ⟨hexec, fun z hz => by
    supp_cases hz with ⟨z₀, hz₀, rfl⟩
    exact h.support_inv z₀ hz₀,
   by simpa only [Functor.map_map, htarget] using h.law⟩

private theorem exec_pure_branch_step {w q k : ℕ} {W : Finset ℕ} {code : Code .standard (r + 12)}
    {d_cl : Data r} {d df : Data (r + 12)} {st' : PairState q} {target : PMF (PairState q)}
    (hexec : ExecRandInW w (vmwWriteSet w q W) code d (pure (df, k)))
    (hinvf : SimInv0 w q d_cl st' df) (htarget : target = PMF.pure st') :
    ∃ m, PairStepExec w q W code d_cl d target m :=
  ⟨pure (df, k), ⟨hexec, fun _ hz => by
    cases OracleComp.eq_of_mem_supportWith_pure hz
    exact ⟨st', hinvf⟩,
   by simp [map_pure, ProbComp.eval_pure, extractPairState_of_simInv0 hinvf, htarget]⟩⟩

private structure LoadPairPost (w q : ℕ) (W : Finset ℕ) (d_cl : Data r)
    (x x' : Fin q → Bool) (σ : Bool) (d : Data (r + 12)) (reg : Fin r) (idx : Fin q)
    (rA rB : Fin (r + 12)) (d' : Data (r + 12)) : Prop where
  cont : ∀ {tail : Code .standard (r + 12)} {m : ProbComp (Data (r + 12) × ℕ)},
    ExecRandInW w (vmwWriteSet w q W) tail d' m →
    ExecRandInW w (vmwWriteSet w q W)
      (.seq (.op (.bin .add (rTmp4 r) (rBase1 r) (regOrig reg)))
        (.seq (.op (.bin .add (rTmp5 r) (rBase2 r) (regOrig reg)))
          (.seq (.op (.load rA (rTmp4 r)))
            (.seq (.op (.load rB (rTmp5 r))) tail)))) d
      ((fun z => (z.1, 4 + z.2)) <$> m)
  inv : SimInv0 w q d_cl (.alive x x' σ) d'
  reg_tmp4 : d'.regs (rTmp4 r) = 2 ^ (w - 1) + idx.val
  reg_tmp5 : d'.regs (rTmp5 r) = 2 ^ (w - 1) + 2 ^ (w - 2) + idx.val
  reg_A : d'.regs rA = (x idx).toNat
  reg_B : d'.regs rB = (x' idx).toNat
  keep : ∀ k, k ≠ rTmp4 r → k ≠ rTmp5 r → k ≠ rA → k ≠ rB → d'.regs k = d.regs k

private theorem LoadPairPost.keep_reg {w q : ℕ} {W : Finset ℕ} {d_cl : Data r}
    {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)} {reg : Fin r} {idx : Fin q}
    {rA rB d' : _} (h : LoadPairPost w q W d_cl x x' σ d reg idx rA rB d') (k : Fin (r + 12))
    (h4 : k.val ≠ (rTmp4 r).val := by dsimp only [rTmp0, rTmp1, rTmp2, rTmp3, rTmp4, rTmp5]; omega)
    (h5 : k.val ≠ (rTmp5 r).val := by dsimp only [rTmp0, rTmp1, rTmp2, rTmp3, rTmp4, rTmp5]; omega)
    (hA : k.val ≠ rA.val := by dsimp only [rTmp0, rTmp1, rTmp2, rTmp3, rTmp4, rTmp5]; omega)
    (hB : k.val ≠ rB.val := by dsimp only [rTmp0, rTmp1, rTmp2, rTmp3, rTmp4, rTmp5]; omega) :
    d'.regs k = d.regs k :=
  h.keep k (reg_ne h4) (reg_ne h5) (reg_ne hA) (reg_ne hB)

/-- Execute `[add rTmp4 rBase1 reg, add rTmp5 rBase2 reg, load rA rTmp4, load rB rTmp5]`
followed by any continuation `tail` while preserving `SimInv0`. -/
private theorem exec_loadPair {w q : ℕ} (hw : 2 ≤ w) (W : Finset ℕ)
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    (reg : Fin r) {idx : Fin q} (hreg : d_cl.regs reg = idx.val)
    (hidx : idx.val < 2 ^ (w - 2)) (rA rB : Fin (r + 12))
    (hA_lo : r + 6 ≤ rA.val := by dsimp only [rTmp0, rTmp1, rTmp2, rTmp3]; omega)
    (hA_hi : rA.val < r + 10 := by dsimp only [rTmp0, rTmp1, rTmp2, rTmp3]; omega)
    (hB_lo : r + 6 ≤ rB.val := by dsimp only [rTmp0, rTmp1, rTmp2, rTmp3]; omega)
    (hB_hi : rB.val < r + 10 := by dsimp only [rTmp0, rTmp1, rTmp2, rTmp3]; omega)
    (hAB : rA.val ≠ rB.val := by dsimp only [rTmp0, rTmp1, rTmp2, rTmp3]; omega) :
    ∃ d', LoadPairPost w q W d_cl x x' σ d reg idx rA rB d' := by
  let a1 := 2 ^ (w - 1) + idx.val
  let a2 := 2 ^ (w - 1) + 2 ^ (w - 2) + idx.val
  let d1 := d.set (rTmp4 r) a1
  let d2 := d1.set (rTmp5 r) a2
  let d3 := d2.set rA (d.mem a1)
  let d4 := d3.set rB (d.mem a2)
  have hs1 : ExecRandInW w (vmwWriteSet w q W)
      (.op (.bin .add (rTmp4 r) (rBase1 r) (regOrig reg))) d (pure (d1, 1)) :=
    exec_bin (by simp [hinv.reg_base1, hinv.regs_orig, hreg, a1]) (fits_base1_add (by omega) hidx)
  have hs2 : ExecRandInW w (vmwWriteSet w q W)
      (.op (.bin .add (rTmp5 r) (rBase2 r) (regOrig reg))) d1 (pure (d2, 1)) :=
    exec_bin (by
      simp [d1, a2, set_regs_ne (rBase2 r) (rTmp4 r), set_regs_ne (regOrig reg) (rTmp4 r),
        hinv.reg_base2, hinv.regs_orig, hreg]) (fits_base2_add hw hidx)
  have hs3 : ExecRandInW w (vmwWriteSet w q W) (.op (.load rA (rTmp4 r))) d2 (pure (d3, 1)) :=
    .op (by update_simp [Op.eval, d3, d2, d1, rTmp4, rTmp5]) (by simp [Op.probes, Probe.writes])
  have hs4 : ExecRandInW w (vmwWriteSet w q W) (.op (.load rB (rTmp5 r))) d3 (pure (d4, 1)) :=
    .op (by update_simp [Op.eval, d4, d3, d2, d1, rTmp5]) (by simp [Op.probes, Probe.writes])
  have hm := hinv.pair_match
  refine ⟨d4, fun {tail m} htail => ?_,
    (((hinv.set_tmp (t := rTmp4 r) (by simp [rTmp4]) _).set_tmp
      (t := rTmp5 r) (by simp [rTmp5]) _).set_tmp hA_lo _).set_tmp hB_lo _,
    by update_simp [d4, d3, d2, d1, a1, rTmp4, rTmp5],
    by update_simp [d4, d3, d2, a2, rTmp5],
    by update_simp [d4, d3, a1] using hm.mem_x idx hidx,
    by update_simp [d4, a2] using hm.mem_x' idx hidx,
    fun k h1 h2 h3 h4 => by update_simp⟩
  have h := hs1.seq_pure (hs2.seq_pure (hs3.seq_pure (hs4.seq_pure htail)))
  simpa only [Functor.map_map, Function.comp_def,
    show ∀ n, 1 + (1 + (1 + (1 + n))) = 4 + n from fun _ => by omega] using h

private def phaseXorData (d : Data (r + 12)) (a b σ : Bool) : Data (r + 12) :=
  (d.set (rTmp4 r) (a && b).toNat).set (rSign r) (σ ^^ (a && b)).toNat

private theorem exec_phaseXor {w q : ℕ} (hw : 2 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    (rA rB : Fin (r + 12)) {a b : Bool} (hA : d.regs rA = a.toNat) (hB : d.regs rB = b.toNat) :
    (∀ {c : Code .standard (r + 12)} {df : Data (r + 12)} {k : ℕ},
      ExecRandInW w (vmwWriteSet w q W) c (phaseXorData d a b σ) (pure (df, k)) →
      ExecRandInW w (vmwWriteSet w q W)
        (Code.seq (.op (.bin .and (rTmp4 r) rA rB))
          (Code.seq (.op (.bin .xor (rSign r) (rSign r) (rTmp4 r))) c))
        d (pure (df, 2 + k))) ∧
    SimInv0 w q d_cl (.alive x x' (σ ^^ (a && b))) (phaseXorData d a b σ) := by
  have hs1 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin .and (rTmp4 r) rA rB)) d
      (pure (d.set (rTmp4 r) (a && b).toNat, 1)) :=
    exec_bin (by simp [hA, hB, Bool.toNat_and_toNat])
      ((fits_one (by omega)).of_le (Bool.toNat_le _))
  have hs2 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin .xor (rSign r) (rSign r) (rTmp4 r)))
      (d.set (rTmp4 r) (a && b).toNat) (pure (phaseXorData d a b σ, 1)) :=
    exec_bin (by
      simp only [BinOp.eval, set_regs_ne (rSign r) (rTmp4 r), Data.set_regs,
        Function.update_self, hinv.pair_match.reg_sign, bool_xor_toNat])
      ((fits_one (by omega)).of_le (Bool.toNat_le _))
  refine ⟨fun {c df k} hc => ?_, (hinv.set_tmp (t := rTmp4 r) (by simp [rTmp4]) _).set_sign⟩
  simpa only [show 1 + (1 + k) = 2 + k from by omega] using hs1.seq_pure_pure (hs2.seq_pure_pure hc)

private theorem exec_randBit_seq {w : ℕ} (hw : 1 ≤ w) {W : Finset ℕ}
    {d : Data (r + 12)} (h1 : d.regs (rOne r) = 1) (dst : Fin (r + 12))
    {c : Code .standard (r + 12)} {f : Bool → ProbComp (Data (r + 12) × ℕ)}
    (hf : ∀ b : Bool, ExecRandInW w W c (d.set dst b.toNat) (f b)) :
    ExecRandInW w W (Code.seq (.rand dst (rOne r)) c) d
      (ProbComp.unifFin 1 >>= fun k =>
        (fun z => (z.1, 1 + z.2)) <$> f (decide (k.val = 1))) := by
  have hr := ExecRandInW.rand (W := W) (dst := dst) (src := rOne r)
    (h1.symm ▸ fits_one (w := w) (by omega)) h1
  have hseq := ExecRandInW.seq hr (m₂ := fun d' => f (decide (d'.regs dst = 1))) fun z hz => by
    supp_cases hz with ⟨k, rfl⟩
    have hk : k.val = (decide (k.val = 1)).toNat := by
      have hlt : k.val < 2 := by simpa [h1] using k.isLt
      rcases show k.val = 0 ∨ k.val = 1 by omega with h | h <;> simp [h]
    simpa only [Data.set_regs, Function.update_self, ← hk] using hf (decide (k.val = 1))
  rw [h1] at hseq
  simpa only [bind_assoc, pure_bind, Data.set_regs, Function.update_self, map_eq_bind_pure_comp,
    Function.comp_def] using hseq

private theorem exec_hadamardBody {w q : ℕ} (hw : 2 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hb : d_cl.Bounded (w - 2)) (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    (t : Fin r) (ht : d_cl.regs t < q) :
    ∃ m, PairStepExec w q W (hadamardBody t) d_cl d
      (pairStepPMF q (.hadamard (d_cl.regs t)) (.alive x x' σ)) m := by
  let idx : Fin q := ⟨d_cl.regs t, ht⟩
  have hidx : idx.val < 2 ^ (w - 2) := hb.1 t
  obtain ⟨d4, hpost4⟩ := exec_loadPair hw W hinv t (idx := idx) rfl hidx (rTmp0 r) (rTmp1 r)
  -- Given fresh outcome bits `(b1, b2)` in `(rTmp2, rTmp3)`, execute phase updates and bit store.
  have htail : ∀ (b1 b2 : Bool),
      ∃ df, ExecRandInW w (vmwWriteSet w q W)
        (seqCodes r
          [ .op (.bin .and (rTmp4 r) (rTmp0 r) (rTmp2 r)),
            .op (.bin .xor (rSign r) (rSign r) (rTmp4 r)),
            .op (.bin .and (rTmp4 r) (rTmp1 r) (rTmp3 r)),
            .op (.bin .xor (rSign r) (rSign r) (rTmp4 r)),
            .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
            updateBitCode r ])
        ((d4.set (rTmp2 r) b1.toNat).set (rTmp3 r) b2.toNat) (pure (df, 11)) ∧
      SimInv0 w q d_cl
        (.alive (Function.update x idx b1) (Function.update x' idx b2)
          (σ ^^ (x idx && b1) ^^ (x' idx && b2))) df := by
    intro b1 b2
    let d5 := (d4.set (rTmp2 r) b1.toNat).set (rTmp3 r) b2.toNat
    have hinv5 : SimInv0 w q d_cl (.alive x x' σ) d5 :=
      (hpost4.inv.set_tmp (t := rTmp2 r) (by simp [rTmp2]) _).set_tmp
        (t := rTmp3 r) (by simp [rTmp3]) _
    obtain ⟨hp1, hinv7⟩ := exec_phaseXor hw (W := W) hinv5 (rTmp0 r) (rTmp2 r)
      (a := x idx) (b := b1)
      (by update_simp [d5, rTmp0, rTmp2, rTmp3] using hpost4.reg_A)
      (by update_simp [d5, rTmp2, rTmp3])
    obtain ⟨hp2, hinv9⟩ := exec_phaseXor hw (W := W) hinv7 (rTmp1 r) (rTmp3 r)
      (a := x' idx) (b := b2)
      (by update_simp [phaseXorData, d5, rTmp1, rTmp2, rTmp3, rTmp4, rSign] using hpost4.reg_B)
      (by update_simp [phaseXorData, d5, rTmp3, rTmp4, rSign])
    set d9 := phaseXorData (phaseXorData d5 (x idx) b1 σ) (x' idx) b2 (σ ^^ (x idx && b1))
    let d10 := d9.set (rTmp4 r) (2 ^ (w - 1) + idx.val)
    have hs5 : ExecRandInW w (vmwWriteSet w q W)
        (.op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t))) d9 (pure (d10, 1)) :=
      exec_bin (by simp [hinv9.reg_base1, hinv9.regs_orig t, idx]) (fits_base1_add (by omega) hidx)
    obtain ⟨df, hupd, hinvf⟩ := exec_updateBitCode hw
      (hinv9.set_tmp (t := rTmp4 r) (by simp [rTmp4]) _) hidx b1 b2
      (by update_simp [d10, d9, phaseXorData, d5, rTmp0, rTmp2, rTmp3, rTmp4, rSign]
            using hpost4.reg_A)
      (by update_simp [d10, d9, phaseXorData, d5, rTmp1, rTmp2, rTmp3, rTmp4, rSign]
            using hpost4.reg_B)
      (by update_simp [d10, d9, phaseXorData, d5, rTmp2, rTmp3, rTmp4, rSign])
      (by update_simp [d10, d9, phaseXorData, d5, rTmp3, rTmp4, rSign])
      (by update_simp [d10])
      (by update_simp [d10, d9, phaseXorData, d5, rTmp2, rTmp3, rTmp4, rTmp5, rSign]
            using hpost4.reg_tmp5)
    exact ⟨df, by simpa only [seqCodes] using hp1 (hp2 (hs5.seq_pure_pure hupd)), hinvf⟩
  choose df hdf hinvf using htail
  -- Prepend the two fair-coin draws and match the resulting law with `pairStepPMF q (.hadamard t)`.
  have hrand := exec_randBit_seq (by omega) hpost4.inv.reg_one (rTmp2 r) fun b1 =>
    exec_randBit_seq (by omega) (hpost4.inv.set_tmp (t := rTmp2 r) (by simp [rTmp2]) _).reg_one
      (rTmp3 r) fun b2 => hdf b1 b2
  refine ⟨_, ⟨by simpa only [hadamardBody, seqCodes, map_bind, map_pure] using hpost4.cont hrand,
    fun z hz => by
      supp_cases hz with ⟨k1, k2, rfl⟩
      exact ⟨_, hinvf _ _⟩, ?_⟩⟩
  simp only [map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, pairStepPMF, ht,
    ↓reduceDIte]
  rw [← fairCoin_bind_fairCoin (fun b1 b2 => PairState.alive (Function.update x idx b1)
    (Function.update x' idx b2) (σ ^^ (x idx && b1) ^^ (x' idx && b2)))]
  refine unifFin_one_bind_pmf _ _ ?_ ?_ <;>
    · rw [← PMF.bind_pure_comp]
      exact unifFin_one_bind_pmf _ _
        (by simp [extractPairState_of_simInv0 (hinvf _ _), idx])
        (by simp [extractPairState_of_simInv0 (hinvf _ _), idx])

private theorem exec_updateBitCode_afterSet23 {w q : ℕ} (hw : 2 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    {idx : Fin q} (hidx : idx.val < 2 ^ (w - 2)) (a' b' : Bool)
    (ht0 : d.regs (rTmp0 r) = (x idx).toNat) (ht1 : d.regs (rTmp1 r) = (x' idx).toNat)
    (ht4 : d.regs (rTmp4 r) = 2 ^ (w - 1) + idx.val)
    (ht5 : d.regs (rTmp5 r) = 2 ^ (w - 1) + 2 ^ (w - 2) + idx.val) :
    ∃ df, ExecRandInW w (vmwWriteSet w q W) (updateBitCode r)
        ((d.set (rTmp2 r) a'.toNat).set (rTmp3 r) b'.toNat) (pure (df, 6)) ∧
      SimInv0 w q d_cl (.alive (Function.update x idx a') (Function.update x' idx b') σ) df :=
  exec_updateBitCode hw
    ((hinv.set_tmp (t := rTmp2 r) (by simp [rTmp2]) _).set_tmp (t := rTmp3 r) (by simp [rTmp3]) _)
    hidx a' b'
    (by update_simp [rTmp0, rTmp2, rTmp3] using ht0)
    (by update_simp [rTmp1, rTmp2, rTmp3] using ht1)
    (by update_simp [rTmp2, rTmp3]) (by update_simp)
    (by update_simp [rTmp2, rTmp3, rTmp4] using ht4)
    (by update_simp [rTmp2, rTmp3, rTmp5] using ht5)

private theorem exec_set23_bin {w q : ℕ} (hw : 2 ≤ w) {W : Finset ℕ} {d : Data (r + 12)}
    (op : BinOp) (s1a s1b s2a s2b : Fin (r + 12)) (hs2a : s2a ≠ rTmp2 r) (hs2b : s2b ≠ rTmp2 r)
    {v1 v2 : Bool}
    (hv1 : op.eval (d.regs s1a) (d.regs s1b) = v1.toNat)
    (hv2 : op.eval (d.regs s2a) (d.regs s2b) = v2.toNat)
    {c : Code .standard (r + 12)} {df : Data (r + 12)} {k : ℕ}
    (hc : ExecRandInW w (vmwWriteSet w q W) c
      ((d.set (rTmp2 r) v1.toNat).set (rTmp3 r) v2.toNat) (pure (df, k))) :
    ExecRandInW w (vmwWriteSet w q W)
      (Code.seq (.op (.bin op (rTmp2 r) s1a s1b))
        (Code.seq (.op (.bin op (rTmp3 r) s2a s2b)) c))
      d (pure (df, 2 + k)) := by
  have hs1 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin op (rTmp2 r) s1a s1b))
      d (pure (d.set (rTmp2 r) v1.toNat, 1)) :=
    exec_bin hv1 ((fits_one (by omega)).of_le (Bool.toNat_le _))
  have hs2 : ExecRandInW w (vmwWriteSet w q W) (.op (.bin op (rTmp3 r) s2a s2b))
      (d.set (rTmp2 r) v1.toNat) (pure ((d.set (rTmp2 r) v1.toNat).set (rTmp3 r) v2.toNat, 1)) :=
    exec_bin (by simp only [Data.set_regs, Function.update_of_ne hs2a, Function.update_of_ne hs2b,
      hv2]) ((fits_one (by omega)).of_le (Bool.toNat_le _))
  simpa only [show 1 + (1 + k) = 2 + k from by omega] using hs1.seq_pure_pure (hs2.seq_pure_pure hc)

private theorem exec_xorUpdateTarget {w q : ℕ} (hw : 2 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    (t : Fin r) {idxT : Fin q} (hreg : d_cl.regs t = idxT.val)
    (hidx : idxT.val < 2 ^ (w - 2)) (a b : Bool)
    (ht2 : d.regs (rTmp2 r) = a.toNat) (ht3 : d.regs (rTmp3 r) = b.toNat) :
    ∃ df, ExecRandInW w (vmwWriteSet w q W)
        (seqCodes r
          [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig t)),
            .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig t)),
            .op (.load (rTmp0 r) (rTmp4 r)),
            .op (.load (rTmp1 r) (rTmp5 r)),
            .op (.bin .xor (rTmp2 r) (rTmp0 r) (rTmp2 r)),
            .op (.bin .xor (rTmp3 r) (rTmp1 r) (rTmp3 r)),
            updateBitCode r ]) d (pure (df, 12)) ∧
      SimInv0 w q d_cl
        (.alive (Function.update x idxT (x idxT ^^ a))
          (Function.update x' idxT (x' idxT ^^ b)) σ) df := by
  obtain ⟨d8, hpost8⟩ := exec_loadPair hw W hinv t (idx := idxT) hreg hidx (rTmp0 r) (rTmp1 r)
  have htc8 : d8.regs (rTmp2 r) = a.toNat := (hpost8.keep_reg (rTmp2 r)).trans ht2
  have htc8' : d8.regs (rTmp3 r) = b.toNat := (hpost8.keep_reg (rTmp3 r)).trans ht3
  obtain ⟨df, hupd, hinvf⟩ := exec_updateBitCode_afterSet23 hw hpost8.inv hidx
    (x idxT ^^ a) (x' idxT ^^ b) hpost8.reg_A hpost8.reg_B hpost8.reg_tmp4 hpost8.reg_tmp5
  have hbin := exec_set23_bin hw .xor (rTmp0 r) (rTmp2 r) (rTmp1 r) (rTmp3 r)
    (reg_ne (by simp [rTmp1, rTmp2])) (reg_ne (by simp [rTmp3, rTmp2]))
    (by simp [hpost8.reg_A, htc8, bool_xor_toNat])
    (by simp [hpost8.reg_B, htc8', bool_xor_toNat]) hupd
  exact ⟨df, by simpa only [seqCodes, map_pure] using hpost8.cont hbin, hinvf⟩

/-- Execute the fair-coin abort gadget that sets `rAlive := 0` with probability `1 / 2` and leaves
`rAlive` unchanged otherwise. -/
theorem exec_coinKill {w : ℕ} (hw : 1 ≤ w) {W : Finset ℕ} {d : Data (r + 12)}
    (h1 : d.regs (rOne r) = 1) :
    ExecRandInW w W
      (seqCodes r
        [ .rand (rTmp0 r) (rOne r),
          .branch (.eq (rTmp0 r) (rOne r)) (.op (.const (rAlive r) 0)) (noopCode r) ])
      d (ProbComp.unifFin 1 >>= fun k =>
        pure (if k.val = 1 then ((d.set (rTmp0 r) k.val).set (rAlive r) 0, 3)
              else (d.set (rTmp0 r) k.val, 4))) := by
  have hseq := exec_randBit_seq hw (W := W) h1 (rTmp0 r)
    (f := fun b => pure (if b then ((d.set (rTmp0 r) 1).set (rAlive r) 0, 2)
                         else (d.set (rTmp0 r) 0, 3))) fun b => by
    cases b
    · simpa [map_pure] using
        ExecRandInW.branch_neg (cond := .eq (rTmp0 r) (rOne r)) (pos := .op (.const (rAlive r) 0))
          (by simp [Cond.Holds, set_regs_ne (rOne r) (rTmp0 r), h1]) (exec_noop (d.set (rTmp0 r) 0))
    · simpa [map_pure] using
        ExecRandInW.branch_pos (cond := .eq (rTmp0 r) (rOne r)) (neg := noopCode r)
          (by simp [Cond.Holds, set_regs_ne (rOne r) (rTmp0 r), h1])
          (exec_const_zero (rAlive r) (d.set (rTmp0 r) 1))
  have hstep :
      (fun k : Fin 2 =>
        ((fun z : Data (r + 12) × ℕ => (z.1, 1 + z.2)) <$>
          (pure (if decide (k.val = 1) then ((d.set (rTmp0 r) 1).set (rAlive r) 0, 2)
                 else (d.set (rTmp0 r) 0, 3)) : ProbComp (Data (r + 12) × ℕ)))) =
      fun k : Fin 2 =>
        pure (if k.val = 1 then ((d.set (rTmp0 r) k.val).set (rAlive r) 0, 3)
              else (d.set (rTmp0 r) k.val, 4)) :=
    funext fun k => by fin_cases k <;> simp [map_pure]
  simpa only [seqCodes, hstep] using hseq

private theorem exec_loadPair_branchEq {w q : ℕ} (hw : 2 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    (reg : Fin r) {idx : Fin q} (hreg : d_cl.regs reg = idx.val)
    (hidx : idx.val < 2 ^ (w - 2)) (rA rB : Fin (r + 12))
    {pos : Code .standard (r + 12)} {target : PMF (PairState q)}
    (hpos : ∀ {d4}, SimInv0 w q d_cl (.alive x x' σ) d4 →
      d4.regs (rTmp4 r) = 2 ^ (w - 1) + idx.val →
      d4.regs (rTmp5 r) = 2 ^ (w - 1) + 2 ^ (w - 2) + idx.val →
      d4.regs rA = (x idx).toNat → d4.regs rB = (x' idx).toNat →
      x idx = x' idx →
      ∃ m, PairStepExec w q W pos d_cl d4 target m)
    (hdead : x idx ≠ x' idx → target = PMF.pure .dead)
    (hA_lo : r + 6 ≤ rA.val := by dsimp only [rTmp0, rTmp1, rTmp2, rTmp3]; omega)
    (hA_hi : rA.val < r + 10 := by dsimp only [rTmp0, rTmp1, rTmp2, rTmp3]; omega)
    (hB_lo : r + 6 ≤ rB.val := by dsimp only [rTmp0, rTmp1, rTmp2, rTmp3]; omega)
    (hB_hi : rB.val < r + 10 := by dsimp only [rTmp0, rTmp1, rTmp2, rTmp3]; omega)
    (hAB : rA.val ≠ rB.val := by dsimp only [rTmp0, rTmp1, rTmp2, rTmp3]; omega) :
    ∃ m, PairStepExec w q W
      (seqCodes r
        [ .op (.bin .add (rTmp4 r) (rBase1 r) (regOrig reg)),
          .op (.bin .add (rTmp5 r) (rBase2 r) (regOrig reg)),
          .op (.load rA (rTmp4 r)),
          .op (.load rB (rTmp5 r)),
          .branch (.eq rA rB) pos (.op (.const (rAlive r) 0)) ]) d_cl d target m := by
  obtain ⟨d4, hpost4⟩ :=
    exec_loadPair hw W hinv reg hreg hidx rA rB hA_lo hA_hi hB_lo hB_hi hAB
  by_cases heq : x idx = x' idx
  · obtain ⟨m, hstep⟩ := hpos hpost4.inv hpost4.reg_tmp4 hpost4.reg_tmp5
      hpost4.reg_A hpost4.reg_B heq
    exact ⟨_, hstep.of_map (f := fun n => 4 + (n + 1)) (by
      simpa only [seqCodes, Functor.map_map] using hpost4.cont
        (ExecRandInW.branch_pos (by simp [Cond.Holds, hpost4.reg_A, hpost4.reg_B, heq]) hstep.exec))
      rfl⟩
  · have hcond : ¬(Cond.eq rA rB).Holds d4 := by
      simp only [Cond.Holds, hpost4.reg_A, hpost4.reg_B]
      cases ha : x idx <;> cases hb' : x' idx <;> simp_all
    exact exec_pure_branch_step (by
      simpa only [seqCodes, map_pure] using hpost4.cont
        (ExecRandInW.branch_neg (pos := pos) hcond (exec_const_zero (rAlive r) d4)))
      hpost4.inv.set_dead (hdead heq)

/-! ### Per-gate execution and Branch-0 quantum dispatcher -/

private theorem exec_toffoliBody {w q : ℕ} (hw : 2 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hb : d_cl.Bounded (w - 2)) (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    (c₁ c₂ t : Fin r) (hc1 : d_cl.regs c₁ < q) (hc2 : d_cl.regs c₂ < q) (ht : d_cl.regs t < q) :
    ∃ m, PairStepExec w q W (toffoliBody c₁ c₂ t) d_cl d
      (pairStepPMF q (.toffoli (d_cl.regs c₁) (d_cl.regs c₂) (d_cl.regs t)) (.alive x x' σ)) m := by
  let idx1 : Fin q := ⟨d_cl.regs c₁, hc1⟩
  let idx2 : Fin q := ⟨d_cl.regs c₂, hc2⟩
  obtain ⟨d4, hpost4⟩ := exec_loadPair hw W hinv c₁ (idx := idx1) rfl (hb.1 c₁) (rTmp2 r) (rTmp3 r)
  obtain ⟨d8, hpost8⟩ :=
    exec_loadPair hw W hpost4.inv c₂ (idx := idx2) rfl (hb.1 c₂) (rTmp0 r) (rTmp1 r)
  have h1a8 : d8.regs (rTmp2 r) = (x idx1).toNat := (hpost8.keep_reg (rTmp2 r)).trans hpost4.reg_A
  have h1b8 : d8.regs (rTmp3 r) = (x' idx1).toNat := (hpost8.keep_reg (rTmp3 r)).trans hpost4.reg_B
  have hinv10 := (hpost8.inv.set_tmp (t := rTmp2 r) (by simp [rTmp2])
    (x idx1 && x idx2).toNat).set_tmp (t := rTmp3 r) (by simp [rTmp3]) (x' idx1 && x' idx2).toNat
  obtain ⟨df, hupd, hinvf⟩ := exec_xorUpdateTarget hw hinv10 t (idxT := ⟨d_cl.regs t, ht⟩)
    rfl (hb.1 t) (x idx1 && x idx2) (x' idx1 && x' idx2)
    (by update_simp [rTmp2, rTmp3]) (by update_simp)
  have hbin := exec_set23_bin hw .and (rTmp2 r) (rTmp0 r) (rTmp3 r) (rTmp1 r)
    (reg_ne (by simp [rTmp3, rTmp2])) (reg_ne (by simp [rTmp1, rTmp2]))
    (by simp [h1a8, hpost8.reg_A, Bool.toNat_and_toNat])
    (by simp [h1b8, hpost8.reg_B, Bool.toNat_and_toNat]) hupd
  exact exec_pure_branch_step
    (by simpa only [toffoliBody, seqCodes, map_pure] using hpost4.cont (hpost8.cont hbin))
    hinvf (by simp [pairStepPMF, hc1, hc2, ht, idx1, idx2])

private theorem exec_condHadamardBody {w q : ℕ} (hw : 2 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {x x' : Fin q → Bool} {σ : Bool} {d : Data (r + 12)}
    (hb : d_cl.Bounded (w - 2)) (hinv : SimInv0 w q d_cl (.alive x x' σ) d)
    (c t : Fin r) (hc : d_cl.regs c < q) (ht : d_cl.regs t < q) :
    ∃ m, PairStepExec w q W (condHadamardBody c t) d_cl d
      (pairStepPMF q (.condHadamard (d_cl.regs c) (d_cl.regs t)) (.alive x x' σ)) m := by
  let idxC : Fin q := ⟨d_cl.regs c, hc⟩
  exact exec_loadPair_branchEq hw hinv c (idx := idxC) rfl (hb.1 c) (rTmp2 r) (rTmp3 r)
    (fun {d4} hinv4 _ _ htc _ heq => by
      by_cases hxc : x idxC = true
      · obtain ⟨mH, hH⟩ := exec_hadamardBody hw hb hinv4 t ht
        exact ⟨_, hH.of_map (f := (· + 1))
          (ExecRandInW.branch_pos (by simp [Cond.Holds, htc, hxc, hinv4.reg_one]) hH.exec)
          (by simp [pairStepPMF, hc, ht, idxC, heq.symm, hxc])⟩
      · have hxc0 : x idxC = false := Bool.eq_false_iff.mpr hxc
        have hinv_k : ∀ k : ℕ, SimInv0 w q d_cl (.alive x x' σ) (d4.set (rTmp0 r) k) :=
          fun k => hinv4.set_tmp (t := rTmp0 r) (by simp [rTmp0]) k
        refine ⟨_, ⟨ExecRandInW.branch_neg (by simp [Cond.Holds, htc, hxc0, hinv4.reg_one])
            (exec_coinKill (w := w) (by omega) (W := vmwWriteSet w q W) hinv4.reg_one),
          fun z hz => by
            simp only [map_bind, map_pure] at hz
            supp_cases hz with ⟨k, rfl⟩
            by_cases hk : k.val = 1
            · exact ⟨.dead, by simpa only [hk, ↓reduceIte] using (hinv_k k.val).set_dead⟩
            · exact ⟨_, by simpa only [hk, ↓reduceIte] using hinv_k k.val⟩, ?_⟩⟩
        simp only [map_bind, map_pure, ProbComp.eval_bind, ProbComp.eval_pure, pairStepPMF, hc, ht,
          and_self, ↓reduceDIte, show x' ⟨d_cl.regs c, hc⟩ = x ⟨d_cl.regs c, hc⟩ from heq.symm,
          ↓reduceIte, show x ⟨d_cl.regs c, hc⟩ = false from hxc0, Bool.false_eq_true]
        rw [← PMF.bind_pure_comp]
        exact unifFin_one_bind_pmf _ _
          (by simp [extractPairState_of_simInv0 (hinv_k 0)])
          (by simp [extractPairState_of_simInv0 (hinv_k 1).set_dead]))
    (fun heq => by simp [pairStepPMF, hc, ht, idxC, heq])

/-- Every well-formed Branch-0 quantum operation block `qopBranch0Code qo` preserves `SimInv0`
across its support and matches `pairStepPMF q (qo.resolve d_cl) st`. -/
theorem exec_qopBranch0Code {w q : ℕ} (hw : 2 ≤ w) {W : Finset ℕ}
    {d_cl : Data r} {st : PairState q} {d : Data (r + 12)}
    (hb : d_cl.Bounded (w - 2)) (hinv : SimInv0 w q d_cl st d)
    (qo : QuantumRegOp r) (hwf : (qo.resolve d_cl).WellFormed q) :
    ∃ m, PairStepExec w q W (qopBranch0Code qo) d_cl d
      (pairStepPMF q (qo.resolve d_cl) st) m := by
  cases st with
  | dead =>
    have hnot : ¬(Cond.eq (rAlive r) (rOne r)).Holds d := by
      simp [Cond.Holds, hinv.pair_match, hinv.reg_one]
    exact exec_pure_branch_step
      (by cases qo <;> simpa only [qopBranch0Code, map_pure] using
        ExecRandInW.branch_neg (pos := _) hnot (exec_noop d))
      hinv (by simp [pairStepPMF])
  | alive x x' σ =>
    have hhold : (Cond.eq (rAlive r) (rOne r)).Holds d := by
      simp [Cond.Holds, hinv.pair_match.reg_alive, hinv.reg_one]
    suffices hbody :
        ∃ m, PairStepExec w q W
          (match qo with
           | .hadamard t => hadamardBody t | .not t => notBody t
           | .cnot c t => cnotBody c t | .toffoli c₁ c₂ t => toffoliBody c₁ c₂ t
           | .measure t => measureBody t | .reset t => resetBody t
           | .condNot c t => condNotBody c t | .condHadamard c t => condHadamardBody c t)
          d_cl d (pairStepPMF q (qo.resolve d_cl) (.alive x x' σ)) m by
      obtain ⟨m, hstep⟩ := hbody
      exact ⟨_, hstep.of_map (f := (· + 1))
        (by cases qo <;> exact ExecRandInW.branch_pos hhold hstep.exec) rfl⟩
    cases qo with
    | hadamard t => exact exec_hadamardBody hw hb hinv t hwf
    | not t =>
      let idx : Fin q := ⟨d_cl.regs t, hwf⟩
      obtain ⟨d4, hpost4⟩ := exec_loadPair hw W hinv t (idx := idx) rfl (hb.1 t) (rTmp0 r) (rTmp1 r)
      obtain ⟨df, hupd, hinvf⟩ := exec_updateBitCode_afterSet23 hw hpost4.inv (idx := idx) (hb.1 t)
        (!(x idx)) (!(x' idx)) hpost4.reg_A hpost4.reg_B hpost4.reg_tmp4 hpost4.reg_tmp5
      have hbin := exec_set23_bin hw .xor (rTmp0 r) (rOne r) (rTmp1 r) (rOne r)
        (reg_ne (by simp [rTmp1, rTmp2])) (reg_ne (by simp [rOne, rTmp2]))
        (by simp [hpost4.reg_A, hpost4.inv.reg_one, Bool.toNat_xor_one])
        (by simp [hpost4.reg_B, hpost4.inv.reg_one, Bool.toNat_xor_one]) hupd
      exact exec_pure_branch_step
        (by simpa only [notBody, seqCodes, map_pure] using hpost4.cont hbin)
        hinvf (by simp [pairStepPMF, QuantumRegOp.resolve, show d_cl.regs t < q from hwf, idx])
    | cnot c t =>
      obtain ⟨hc, ht, _⟩ := hwf
      obtain ⟨d4, hpost4⟩ :=
        exec_loadPair hw W hinv c (idx := ⟨d_cl.regs c, hc⟩) rfl (hb.1 c) (rTmp2 r) (rTmp3 r)
      obtain ⟨df, hupd, hinvf⟩ :=
        exec_xorUpdateTarget hw hpost4.inv t (idxT := ⟨d_cl.regs t, ht⟩) rfl (hb.1 t)
          _ _ hpost4.reg_A hpost4.reg_B
      exact exec_pure_branch_step
        (by simpa only [cnotBody, seqCodes, map_pure] using hpost4.cont hupd)
        hinvf (by simp [pairStepPMF, QuantumRegOp.resolve, hc, ht])
    | toffoli c₁ c₂ t =>
      obtain ⟨hc1, hc2, ht, _⟩ := hwf
      exact exec_toffoliBody hw hb hinv c₁ c₂ t hc1 hc2 ht
    | measure t =>
      have ht : d_cl.regs t < q := hwf
      exact exec_loadPair_branchEq hw hinv t (idx := ⟨d_cl.regs t, ht⟩) rfl (hb.1 t)
        (rTmp0 r) (rTmp1 r)
        (fun {d4} hinv4 _ _ _ _ heq => exec_pure_branch_step (exec_noop d4) hinv4
          (by simp [pairStepPMF, QuantumRegOp.resolve, ht, heq]))
        (fun heq => by simp [pairStepPMF, QuantumRegOp.resolve, ht, heq])
    | reset t =>
      have ht : d_cl.regs t < q := hwf
      exact exec_loadPair_branchEq hw hinv t (idx := ⟨d_cl.regs t, ht⟩) rfl (hb.1 t)
        (rTmp0 r) (rTmp1 r)
        (fun {d4} hinv4 ht4 ht5 ht0 ht1 heq => by
          obtain ⟨df, hupd, hinvf⟩ := exec_updateBitCode_afterSet23 hw hinv4
            (idx := ⟨d_cl.regs t, ht⟩) (hb.1 t) false false ht0 ht1 ht4 ht5
          exact exec_pure_branch_step
            (by simpa only [seqCodes] using
                (exec_const_zero (rTmp2 r) d4).seq_pure_pure
                  ((exec_const_zero (rTmp3 r) (d4.set (rTmp2 r) 0)).seq_pure_pure hupd))
            hinvf (by simp [pairStepPMF, QuantumRegOp.resolve, ht, heq]))
        (fun heq => by simp [pairStepPMF, QuantumRegOp.resolve, ht, heq])
    | condNot c t =>
      obtain ⟨hc, ht, _⟩ := hwf
      let idxC : Fin q := ⟨d_cl.regs c, hc⟩
      let idxT : Fin q := ⟨d_cl.regs t, ht⟩
      exact exec_loadPair_branchEq hw hinv c (idx := idxC) rfl (hb.1 c) (rTmp2 r) (rTmp3 r)
        (fun {d4} hinv4 _ _ htc htc' heq => by
          obtain ⟨df, hupd, hinvf⟩ :=
            exec_xorUpdateTarget hw hinv4 t (idxT := idxT) rfl (hb.1 t) (x idxC) (x' idxC) htc htc'
          refine exec_pure_branch_step hupd hinvf ?_
          cases hxc : x idxC <;>
            simp [pairStepPMF, QuantumRegOp.resolve, hc, ht, idxC, idxT, heq,
              heq.symm.trans hxc, Function.update_eq_self])
        (fun heq => by simp [pairStepPMF, QuantumRegOp.resolve, hc, ht, idxC, heq])
    | condHadamard c t =>
      obtain ⟨hc, ht, _⟩ := hwf
      exact exec_condHadamardBody hw hb hinv c t hc ht

end Cslib.Complexity.VMW
