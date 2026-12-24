/-
Copyright (c) 2026 Abdulrahman Diaa, Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.MPC.DCF.Concrete
import CslibFrontier.Crypto.Protocols.MPC.DPF.Concrete
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformImage
import CslibFrontier.Probability.StatisticalDistance.UniformMod
meta import CslibFrontier.Crypto.Protocols.MPC.DCF
meta import CslibFrontier.Crypto.Protocols.MPC.DPF.Tree
meta import Mathlib.Data.ZMod.Basic

/-!
# Tests for Distributed Point Functions (DPF), Distributed Comparison Functions (DCF), and DIF

Concrete evaluations and negative boundary witnesses for:
1. Full-domain `tableDPF` 2-server PIR and depth-3 BGI `treeDPF` over `ZMod 7` and `ZMod 2`.
2. Negative DPF witness: flipping a single CW control bit breaks off-path cancellation
   (`¬ brokenTreeDPF.Correct`).
3. DCF (`<` and `≤`) and DIF over `ZMod 7` and `ZMod 8` (top endpoint `b = 111`, empty `a > b`,
   singleton `a = b`, depth `d = 0`, and exact wire lengths `35` / `70`).
4. Concrete DPF/PIR exact boundaries, parameter regimes, and separations, plus positive and
   negative `hconv` witnesses for `treeDPF_privacy_eq` and `treeDPF_privacy_le`.
5. Concrete DCF/DIF polynomial-time bounds, non-CI / finite-control separations, and `< 1` regimes.
6. Executable `#guard` regression checks at depths `32` and `64` and `@[csimp]` agreement checks
   for `dpfEvalPrefix`, `dpfGenTail`, `dcfGenCWs`, `dcfEval`, and `decodeDCFKey`.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

namespace CslibFrontierTests.Crypto.MPCDPF

open Cslib Cslib.BitString Cslib.Crypto Cslib.Crypto.Protocols.MPC
open Cslib.Crypto.Protocols.MPC.DCF Probability

/-! ### 1. `tableDPF` 2-server PIR, depth-3 `treeDPF`, and broken-CW negative witness -/

private def toyPRG :
    PRG.Generator (BitString 4) ((BitString 4 × Bool) × (BitString 4 × Bool)) where
  toFun s :=
    ((![xor (s 0) (s 1), !(s 2), s 3, xor (s 0) true], xor (s 0) (s 3)),
     (![s 2, xor (s 1) (s 3), !(s 0), s 1], xor (s 1) (s 2)))

private def convZMod7 (s : BitString 4) : ZMod 7 := ((equivFin 4 s).val : ZMod 7)
private def seed0 : BitString 4 := ![true, false, true, false]
private def seed1 : BitString 4 := ![false, true, true, true]
private def targetAlpha : Fin 3 → Bool := ![true, false, true]

private def keysZMod7 : DPFTreeKey 4 3 (ZMod 7) × DPFTreeKey 4 3 (ZMod 7) :=
  treeDPFGenOfSeeds toyPRG convZMod7 seed0 seed1 targetAlpha 5

private def keysZMod2 : DPFTreeKey 4 3 (ZMod 2) × DPFTreeKey 4 3 (ZMod 2) :=
  treeDPFGenOfSeeds toyPRG (convBit0 3) seed0 seed1 targetAlpha 1

example :
    (let P := (tableDPF (Fin 4) (ZMod 7)).toPIRScheme (M := ZMod 7)
     let db4 : Fin 4 → ZMod 7 := ![3, 6, 1, 5]
     let k0 : Fin 4 → ZMod 7 := ![2, 5, 4, 1]
     P.reconstruct 2 () (fun b => P.answer b db4 (if b then fun x => pointFn 2 1 x - k0 x else k0))
       = db4 2) ∧
    (∀ x : Fin 3 → Bool,
      dpfLeafShare convZMod7 false
        (dpfEvalState toyPRG ⟨keysZMod7.1.initSeed, false⟩ keysZMod7.1.cws x) keysZMod7.1.cwOut +
      dpfLeafShare convZMod7 true
        (dpfEvalState toyPRG ⟨keysZMod7.2.initSeed, true⟩ keysZMod7.2.cws x) keysZMod7.2.cwOut =
        pointFn targetAlpha (5 : ZMod 7) x) ∧
    (∀ x : Fin 3 → Bool,
      dpfLeafShare (convBit0 3) false
        (dpfEvalState toyPRG ⟨keysZMod2.1.initSeed, false⟩ keysZMod2.1.cws x) keysZMod2.1.cwOut +
      dpfLeafShare (convBit0 3) true
        (dpfEvalState toyPRG ⟨keysZMod2.2.initSeed, true⟩ keysZMod2.2.cws x) keysZMod2.2.cwOut =
        pointFn targetAlpha (1 : ZMod 2) x) := by decide

private def flipLevel0CtrlL (k : DPFTreeKey 4 3 (ZMod 2)) : DPFTreeKey 4 3 (ZMod 2) :=
  { k with cws := fun i => if i = 0 then { k.cws 0 with ctrlL := !(k.cws 0).ctrlL } else k.cws i }

private noncomputable def brokenTreeDPF :
    TwoPartyDPF (Fin 3 → Bool) (ZMod 2) (DPFTreeKey 4 3 (ZMod 2)) where
  gen α β := do
    let s₀ ← ProbComp.uniform (BitString 4)
    let s₁ ← ProbComp.uniform (BitString 4)
    let (k₀, k₁) := treeDPFGenOfSeeds toyPRG (convBit0 3) s₀ s₁ α β
    pure (flipLevel0CtrlL k₀, flipLevel0CtrlL k₁)
  eval b k x := dpfLeafShare (convBit0 3) b (dpfEvalState toyPRG ⟨k.initSeed, b⟩ k.cws x) k.cwOut

example : ¬ brokenTreeDPF.Correct := by
  intro hcorr
  have hbad : ∃ xOff : Fin 3 → Bool,
      let k₀' := flipLevel0CtrlL keysZMod2.fst
      let k₁' := flipLevel0CtrlL keysZMod2.snd
      xOff ≠ targetAlpha ∧
        dpfLeafShare (convBit0 3) false
          (dpfEvalState toyPRG ⟨k₀'.initSeed, false⟩ k₀'.cws xOff) k₀'.cwOut +
        dpfLeafShare (convBit0 3) true
          (dpfEvalState toyPRG ⟨k₁'.initSeed, true⟩ k₁'.cws xOff) k₁'.cwOut ≠ 0 := by decide
  obtain ⟨xOff, hxne, hnonzero⟩ := hbad
  have hk : (flipLevel0CtrlL keysZMod2.fst, flipLevel0CtrlL keysZMod2.snd) ∈
      (ProbComp.eval (brokenTreeDPF.gen targetAlpha 1)).support := by
    simp only [brokenTreeDPF, ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff]
    exact ⟨seed0, PMF.mem_support_uniformOfFintype _,
      seed1, PMF.mem_support_uniformOfFintype _, rfl⟩
  have heval := hcorr targetAlpha 1 xOff _ _ hk
  rw [pointFn_of_ne 1 hxne] at heval
  exact hnonzero heval

/-! ### 2. DCF and DIF over `ZMod 7` and `ZMod 8` (wire lengths, top/empty/depth-0 boundaries) -/

private def toyDCFExp (m : ℕ) (s : List Bool) : List Bool :=
  let pref := (List.range m).map fun i => s.getD i false
  s ++ pref ++ [false] ++ s ++ pref ++ [false]

example :
    let α : BitString 3 := ![true, false, false]
    let xLt : BitString 3 := ![false, true, true]
    let xGt : BitString 3 := ![true, false, true]
    let conv : BitString 3 → ZMod 7 := fun s => ((equivFin 3 s).val : ZMod 7)
    let leaf : BitString 4 → ZMod 7 := fun s => ((equivFin 4 s).val : ZMod 7)
    (∃ k : DCFKey 4 3 (ZMod 7) × DCFKey 4 3 (ZMod 7),
      k ∈ (ProbComp.eval (dcfGen (toyDCFExp 3) 4 3 3 conv leaf α 2)).support ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 xLt + dcfEval (toyDCFExp 3) conv leaf k.2 xLt = 2 ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 α + dcfEval (toyDCFExp 3) conv leaf k.2 α = 0 ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 xGt + dcfEval (toyDCFExp 3) conv leaf k.2 xGt = 0) ∧
    (∃ k : DCFKey 4 3 (ZMod 7) × DCFKey 4 3 (ZMod 7),
      k ∈ (ProbComp.eval (dcfLeGen (toyDCFExp 3) 4 3 3 conv leaf α 2)).support ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 α + dcfEval (toyDCFExp 3) conv leaf k.2 α = 2) ∧
    (∃ k : DCFKey 4 0 (ZMod 7) × DCFKey 4 0 (ZMod 7),
      k ∈ (ProbComp.eval (dcfGenAux (toyDCFExp 3) 4 3 0 conv leaf Fin.elim0 1 4)).support ∧
      dcfEval (toyDCFExp 3) conv leaf k.1 Fin.elim0 +
        dcfEval (toyDCFExp 3) conv leaf k.2 Fin.elim0 = 4) := by
  intro α xLt xGt conv leaf
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (dcfGen (toyDCFExp 3) 4 3 3 conv leaf α 2)).support_nonempty
    have hc := dcfEval_add_eq_compFn (toyDCFExp 3) 4 3 3 conv leaf α 2 hk
    exact ⟨k, hk, by rw [hc]; decide, by rw [hc]; decide, by rw [hc]; decide⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (dcfLeGen (toyDCFExp 3) 4 3 3 conv leaf α 2)).support_nonempty
    have hc := dcfEval_add_eq_compLeFn (toyDCFExp 3) 4 3 3 conv leaf α 2 hk
    exact ⟨k, hk, by rw [hc]; decide⟩
  · obtain ⟨k, hk⟩ :=
      (ProbComp.eval (dcfGenAux (toyDCFExp 3) 4 3 0 conv leaf Fin.elim0 1 4)).support_nonempty
    have hc := dcfEval_add_eq_genCompFn (toyDCFExp 3) 4 3 0 conv leaf Fin.elim0 1 4 hk Fin.elim0
    exact ⟨k, hk, by simpa [genCompFn] using hc⟩

example :
    let a : BitString 3 := ![true, true, false]
    let bTop : BitString 3 := fun _ => true
    let bLow : BitString 3 := ![false, true, true]
    let conv : BitString 3 → ZMod (2 ^ 3) := fun s => wordToZModPow2 3 (List.ofFn s)
    let leaf : BitString 4 → ZMod (2 ^ 3) := fun s => wordToZModPow2 3 (List.ofFn s)
    (∃ k : DCFKey 4 3 (ZMod (2 ^ 3)) × DCFKey 4 3 (ZMod (2 ^ 3)),
      k ∈ (ProbComp.eval (dcfGenZMod (toyDCFExp 3) 4 3 3 a 3)).support ∧
      (encDCFKey 4 3 3 k.1).length = 35 ∧ decodeDCFKey 4 3 3 (encodeDCFKey 3 k.1) = k.1) ∧
    (∃ k : DIFKey 4 3 (ZMod (2 ^ 3)) × DIFKey 4 3 (ZMod (2 ^ 3)),
      k ∈ (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bTop 5)).support ∧
      (encDIFKey 4 3 3 k.1).length = 70 ∧
      difEval (toyDCFExp 3) conv leaf k.1 a + difEval (toyDCFExp 3) conv leaf k.2 a = 5 ∧
      difEval (toyDCFExp 3) conv leaf k.1 bTop + difEval (toyDCFExp 3) conv leaf k.2 bTop = 5 ∧
      difEval (toyDCFExp 3) conv leaf k.1 bLow + difEval (toyDCFExp 3) conv leaf k.2 bLow = 0) ∧
    (∃ k : DIFKey 4 3 (ZMod (2 ^ 3)) × DIFKey 4 3 (ZMod (2 ^ 3)),
      k ∈ (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bLow 5)).support ∧
      ∀ x, difEval (toyDCFExp 3) conv leaf k.1 x + difEval (toyDCFExp 3) conv leaf k.2 x = 0) := by
  intro a bTop bLow conv leaf
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (dcfGenZMod (toyDCFExp 3) 4 3 3 a 3)).support_nonempty
    exact ⟨k, hk, by simp [encDCFKey], decodeDCFKey_encodeDCFKey k.1⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bTop 5)).support_nonempty
    have hi := difEval_add_eq_intervalFn (toyDCFExp 3) 4 3 3 conv leaf a bTop 5
      (by rwa [← difGenZMod_eq])
    exact ⟨k, hk, by rw [encDIFKey_apply]; simp, by rw [hi]; decide, by rw [hi]; decide,
      by rw [hi]; decide⟩
  · obtain ⟨k, hk⟩ := (ProbComp.eval (difGenZMod (toyDCFExp 3) 4 3 3 a bLow 5)).support_nonempty
    have hi := difEval_add_eq_intervalFn (toyDCFExp 3) 4 3 3 conv leaf a bLow 5
      (by rwa [← difGenZMod_eq])
    exact ⟨k, hk, fun x => by rw [hi, intervalFn_of_gt (by decide)]⟩

section DPFConcreteSecurity

open Turing.MultiTapeTM
open scoped NNReal Cslib.Probability.PMF

/-! ### 3. Concrete DPF/PIR exact boundaries, parameter regimes, and separations -/

-- Positive `treeDPF_privacy_eq` witnesses (`Out = BitString 4` with `id` and `Out = ZMod 2` with
-- `convBit0 3`), plus negative/boundary witnesses showing `hconv` fails whenever `|Out| ∤ 2^κ` and
-- `treeDPF_privacy_le` bounds `ZMod 7` with exact conversion statistical distance `5 / 56`.
private theorem map_convBit0_uniform :
    (PMF.uniformOfFintype (BitString 4)).map (convBit0 3) = PMF.uniformOfFintype (ZMod 2) := by
  have hcomp : convBit0 3 =
      (fun b : Bool => if b then (1 : ZMod 2) else 0) ∘ (fun s : BitString 4 => s 0) := rfl
  rw [hcomp, ← PMF.map_comp, Probability.PMF.uniformOfFintype_pi_map_eval (0 : Fin 4)]
  let e : Bool ≃ ZMod 2 :=
    { toFun := fun b => if b then 1 else 0
      invFun := fun z => decide (z = 1)
      left_inv := by decide
      right_inv := by decide }
  exact PMF.uniformOfFintype_map_equiv e

example (D4 : DPFTreeKey 4 3 (BitString 4) → PMF Bool) (D2 : DPFTreeKey 4 3 (ZMod 2) → PMF Bool) :
    (Game.advantage ((ProbComp.eval (treeDPFKeyProg toyPRG id false targetAlpha seed0)).bind D4)
      ((ProbComp.eval (treeDPFSimKey 4 3 (BitString 4))).bind D4) : ℝ) =
      (3 : ℕ) * toyPRG.advantage (treeDPFReduction false toyPRG id targetAlpha seed0 D4) ∧
    (Game.advantage
      ((ProbComp.eval (treeDPFKeyProg toyPRG (convBit0 3) false targetAlpha 1)).bind D2)
      ((ProbComp.eval (treeDPFSimKey 4 3 (ZMod 2))).bind D2) : ℝ) =
      (3 : ℕ) * toyPRG.advantage (treeDPFReduction false toyPRG (convBit0 3) targetAlpha 1 D2) :=
  ⟨treeDPF_privacy_eq toyPRG id (PMF.map_id _) false targetAlpha seed0 D4,
   treeDPF_privacy_eq toyPRG (convBit0 3) map_convBit0_uniform false targetAlpha 1 D2⟩

example (D7 : DPFTreeKey 4 3 (ZMod 7) → PMF Bool) :
    (¬ ∃ convert : BitString 4 → ZMod 7,
      (PMF.uniformOfFintype (BitString 4)).map convert = PMF.uniformOfFintype (ZMod 7)) ∧
    (∀ κ : ℕ, ¬ ∃ convert : BitString κ → ZMod 7,
      (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype (ZMod 7)) ∧
    (¬ ∃ convert : BitString 0 → ZMod 2,
      (PMF.uniformOfFintype (BitString 0)).map convert = PMF.uniformOfFintype (ZMod 2)) ∧
    (¬ ∃ convert : BitString 4 → BitString 5,
      (PMF.uniformOfFintype (BitString 4)).map convert = PMF.uniformOfFintype (BitString 5)) ∧
    dist ((PMF.uniformOfFintype (BitString 4)).map convZMod7)
      (PMF.uniformOfFintype (ZMod 7)) = 5 / 56 ∧
    (Game.advantage ((ProbComp.eval (treeDPFKeyProg toyPRG convZMod7 false targetAlpha 5)).bind D7)
      ((ProbComp.eval (treeDPFSimKey 4 3 (ZMod 7))).bind D7) : ℝ) ≤
      (3 : ℕ) * toyPRG.advantage (treeDPFReduction false toyPRG convZMod7 targetAlpha 5 D7) +
        5 / 56 := by
  have hdist : dist ((PMF.uniformOfFintype (BitString 4)).map convZMod7)
      (PMF.uniformOfFintype (ZMod 7)) = 5 / 56 := by
    have hmap : (PMF.uniformOfFintype (BitString 4)).map convZMod7 =
        (PMF.uniformOfFintype (Fin (2 ^ 4))).map fun x => (x.val : ZMod 7) := by
      have hc : convZMod7 = (fun x : Fin (2 ^ 4) => (x.val : ZMod 7)) ∘ equivFin 4 := rfl
      rw [hc, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv (equivFin 4)]
    rw [hmap, Probability.PMF.dist_eq]
    simp_rw [Probability.PMF.toReal_map_natCast_apply (2 ^ 4) 7,
      PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, ZMod.card]
    change (∑ r : Fin 7,
      |((2 ^ 4 / 7 + if r.val < 2 ^ 4 % 7 then 1 else 0 : ℕ) : ℝ) / ((2 ^ 4 : ℕ) : ℝ) -
        ((7 : ℕ) : ℝ)⁻¹|) / 2 = 5 / 56
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, add_zero]
    norm_num
  have hZMod7 (κ : ℕ) : ¬ ∃ convert : BitString κ → ZMod 7,
      (PMF.uniformOfFintype (BitString κ)).map convert = PMF.uniformOfFintype (ZMod 7) := by
    rw [Probability.PMF.exists_map_uniformOfFintype_eq_iff, BitString.card, ZMod.card]
    intro hdvd
    have hcop : Nat.Coprime 7 (2 ^ κ) := (by decide : Nat.Coprime 7 2).pow_right κ
    have h1 : 7 ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using hdvd)
    omega
  refine ⟨hZMod7 4, hZMod7, ?_, ?_, hdist, ?_⟩
  · rw [Probability.PMF.exists_map_uniformOfFintype_eq_iff, BitString.card, ZMod.card]; decide
  · rw [Probability.PMF.exists_map_uniformOfFintype_eq_iff, BitString.card, BitString.card]
    decide
  · simpa only [hdist] using treeDPF_privacy_le toyPRG convZMod7 false targetAlpha 5 D7

example :
    (dyadicSize 4 : ℝ≥0) * (1 / 16) < 1 ∧
    2 * (dyadicSize 4 : ℝ≥0) * (1 / 32) < 1 ∧
    (3 / 4 : ℝ≥0) ≤ 1 - ((2 : ℝ≥0)⁻¹) ^ (1 * (0 + 2)) ∧
    (1 / 2 : ℝ≥0) ≤ 1 - ((2 : ℝ≥0)⁻¹) ^ 1 := by
  have hdy : dyadicSize 4 = 8 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hdy]; norm_num
  · rw [hdy]; norm_num
  · rw [one_mul, pow_two]
    exact le_tsub_of_add_le_left (by norm_num)
  · rw [pow_one]
    exact le_tsub_of_add_le_left (by norm_num)

example (b : Bool) (α₀ α₁ : ℕ → Fin 2) (β : ℕ → ZMod 3)
    (Within : ℕ → Unit → ((n : ℕ) → (Fin 2 → ZMod 3) → ProbComp Bool) → Prop)
    (WithinR : ℕ → Unit → ((n : ℕ) → (Fin 2 → ZMod 2) → ProbComp Bool) → Prop) :
    Game.IndistinguishableWithin
      (fun D n => (ProbComp.eval
        ((tableDPF (Fin 2) (ZMod 3)).gen (α₀ n) (β n) >>= fun p =>
          pure (if b then p.snd else p.fst))).bind
        fun k => ProbComp.eval (D n k))
      (fun D n => (ProbComp.eval (ProbComp.uniform (Fin 2 → ZMod 3))).bind
        fun k => ProbComp.eval (D n k))
      Within (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (fun D n => (ProbComp.eval
        (((tableDPF (Fin 2) (ZMod 2)).toPIRScheme (M := ZMod 2)).serverQuery b (α₀ n))).bind
        fun k => ProbComp.eval (D n k))
      (fun D n => (ProbComp.eval
        (((tableDPF (Fin 2) (ZMod 2)).toPIRScheme (M := ZMod 2)).serverQuery b (α₁ n))).bind
        fun k => ProbComp.eval (D n k))
      WithinR (fun _ _ => 0) :=
  ⟨tableDPF_indistinguishableWithin (X := fun _ => Fin 2) (G := fun _ => ZMod 3)
      b α₀ β Within,
   tableDPF_pir_indistinguishableWithin (X := fun _ => Fin 2) (R := fun _ => ZMod 2)
      (M := fun _ => ZMod 2) b α₀ α₁ WithinR⟩

example (b : Bool) (β : ℕ → List Bool) (hβ : ∀ κ, (β κ).length = κ)
    (Within : ℕ → Unit → Distinguisher → Prop) :
    Game.IndistinguishableWithin
      (fun D κ => distinguishingGame
        (ProbComp.eval (treeDPFKeyWord constZeroGenerator b (fun _ => []) β κ)) (D κ))
      (fun D κ => distinguishingGame (BitString.uniformList (κ + 0 * (κ + 2) + κ)) (D κ))
      Within (fun _ _ => 0) ∧
    Game.IndistinguishableWithin
      (fun D κ => distinguishingGame
        (ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b (fun _ => 0) (fun _ => []) κ))
        (D κ))
      (fun D κ => distinguishingGame (BitString.uniformList (κ + 1 + 0 * (κ + 3) + 1)) (D κ))
      Within (fun _ _ => 0) :=
  ⟨treeDPF_word_depth_zero_indistinguishableWithin constZeroGenerator b (fun _ => 0)
      (fun _ => []) β (fun _ => rfl) (fun _ => rfl) hβ Within,
   treeDPF_pir_depth_zero_indistinguishableWithin constZeroGenerator b (fun _ => 0)
      (fun _ => []) (fun _ => rfl) (fun _ => rfl) Within⟩

example (b : Bool) :
    ¬ Game.IndistinguishableWithin
        (fun (D : Distinguisher) m => distinguishingGame
          (ProbComp.eval (treeDPFKeyWord constZeroGenerator b
            (fun _ => [false]) (fun _ => []) m)) (D m))
        (fun (D : Distinguisher) m =>
          distinguishingGame (BitString.uniformList (m + 1 * (m + 2) + m)) (D m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (fun D m => distinguishingGame
          (ProbComp.eval (treeDPFKeyWord constZeroGenerator b
            (fun _ => [false]) (fun _ => []) m)) (D m))
        (fun D m => distinguishingGame (BitString.uniformList (m + 1 * (m + 2) + m)) (D m))
        (fun _ (_ : Unit) D => IsPPT encBool D) (fun _ _ => (1 / 4 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (fun D m => distinguishingGame
          (ProbComp.eval (treeDPFKeyWord constZeroGenerator b
            (fun _ => [false]) (fun _ => []) m)) (D m))
        (fun D m => distinguishingGame
          (ProbComp.eval (treeDPFKeyWord constZeroGenerator b
            (fun _ => [true]) (fun _ => []) m)) (D m))
        (fun _ (_ : Unit) D => IsPPT encBool D) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (fun (D : Distinguisher) m => distinguishingGame
          (ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b
            (fun _ => 1) (fun _ => [false]) m)) (D m))
        (fun (D : Distinguisher) m =>
          distinguishingGame (BitString.uniformList (m + 1 + 1 * (m + 3) + 1)) (D m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 4 : ℝ≥0)) ∧
    ¬ Game.IndistinguishableWithin
        (fun (D : Distinguisher) m => distinguishingGame
          (ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b
            (fun _ => 1) (fun _ => [false]) m)) (D m))
        (fun (D : Distinguisher) m => distinguishingGame
          (ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b
            (fun _ => 1) (fun _ => [true]) m)) (D m))
        (fun _ (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) ∧
    ¬ ComputationallyIndistinguishable
        (fun κ => ProbComp.eval (treeDPFKeyWord constZeroGenerator b
          (fun _ => [false]) (fun _ => []) κ))
        (fun κ => BitString.uniformList (κ + 1 * (κ + 2) + κ)) ∧
    ¬ ComputationallyIndistinguishable
        (fun κ => ProbComp.eval (treeDPFPirZMod2KeyWord constZeroGenerator b
          (fun _ => 1) (fun _ => [false]) κ))
        (fun κ => BitString.uniformList (κ + 1 + 1 * (κ + 3) + 1)) := by
  have hquarter : (1 / 4 : ℝ≥0) < 1 - ((2 : ℝ≥0)⁻¹) ^ (1 * (0 + 2)) := by
    rw [one_mul, pow_two]
    exact lt_tsub_iff_right.mpr (by norm_num)
  have hhalf_lt : (1 / 4 : ℝ≥0) < 1 - ((2 : ℝ≥0)⁻¹) ^ (1 : ℕ) := by
    rw [pow_one]
    exact lt_tsub_iff_right.mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact not_treeDPF_word_indistinguishableWithin_of_unbounded constZeroGenerator
      length_constZeroGenerator b (fun _ => 1) (fun _ => [false]) (fun _ => [])
      (Within := fun _ (_ : Unit) _ => True) (ε := fun _ _ => (1 / 4 : ℝ≥0)) 0 () rfl rfl
      trivial hquarter
  · exact not_treeDPF_word_indistinguishableWithin_zeroPRG b (depth := fun _ => 1)
      (α := fun _ => [false]) (β := fun _ => [])
      (Within := fun _ (_ : Unit) D => IsPPT encBool D) (ε := fun _ _ => (1 / 4 : ℝ≥0))
      1 () le_rfl rfl isPPT_zeroPRGSeedCWZeroDist hhalf_lt
  · exact not_treeDPF_word_targetPrivacy_zeroPRG b
      (α₀ := fun _ => [false]) (β₀ := fun _ => [])
      (α₁ := fun _ => [true]) (β₁ := fun _ => [])
      (Within := fun _ (_ : Unit) D => IsPPT encBool D) (ε := fun _ _ => (1 / 2 : ℝ≥0))
      1 () le_rfl rfl rfl isPPT_zeroPRGCtrlBitDist (by norm_num)
  · exact not_treeDPF_pir_indistinguishableWithin_zeroPRG b (depth := fun _ => 1)
      (α := fun _ => [false]) (Within := fun _ (_ : Unit) _ => True)
      (ε := fun _ _ => (1 / 4 : ℝ≥0)) 0 () le_rfl rfl trivial hhalf_lt
  · exact not_treeDPF_pir_queryPrivacy_zeroPRG b (depth := fun _ => 1)
      (α₀ := fun _ => [false]) (α₁ := fun _ => [true]) (Within := fun _ (_ : Unit) _ => True)
      (ε := fun _ _ => (1 / 2 : ℝ≥0)) 0 () le_rfl rfl rfl rfl rfl trivial (by norm_num)
  · exact not_computationallyIndistinguishable_treeDPF_zeroPRG b (depth := fun _ => 1)
      (β := fun _ => []) (fun _ => le_rfl) (fun _ => rfl)
  · exact not_computationallyIndistinguishable_treeDPF_pir_zeroPRG b (depth := fun _ => 1)
      (fun _ => le_rfl) (fun _ => rfl)

end DPFConcreteSecurity

section DCFConcreteSecurity

open Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal

/-! ### 4. Concrete DCF/DIF polynomial-time bounds, non-CI separations, and `< 1` regimes -/

-- Sharp `d = 0, lam = 0, m = 2` boundary (`advantage = 3 / 4`, refuting `0` under finite control).
example (G : List Bool → List Bool) :
    Game.advantage
      (dcfSingleKeyRealGame G 2 0 false Fin.elim0 0 1 (dcfDepthZeroDistinguisher 2 false 1) 0)
      (dcfSingleKeyIdealGame 2 0 false (dcfDepthZeroDistinguisher 2 false 1) 0) = 3 / 4 ∧
    (∃ B : ControlProfile, WithinDistinguisherControl 0 B (dcfDepthZeroDistinguisher 2 false 1) ∧
      ¬ Game.IndistinguishableWithin (dcfSingleKeyRealGame G 2 0 false Fin.elim0 0 1)
          (dcfSingleKeyIdealGame 2 0 false) WithinDistinguisherControl (fun _ _ => 0)) := by
  obtain ⟨B, _, hB⟩ :=
    exists_withinControlProfile_of_isPPTOn (isPPT_dcfDepthZeroDistinguisher 2 false 1)
  refine ⟨by rw [dcf_singleKey_depthZero_advantage_eq, ← NNReal.coe_inj,
    NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]; norm_num, B, hB 0, ?_⟩
  exact not_dcf_singleKey_indistinguishableWithin_depthZero G 2 false Fin.elim0 0 1 B (hB 0)
    (by rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
        norm_num)

-- Weak all-zero PRG `dcfZeroGen` at `d = 1, m = 2, lam = 3` (`advantage = 7 / 8`) and non-CI.
example :
    ComputableInPolyTime (dcfZeroGen 2) encBits encBits ∧
    Game.advantage
      (dcfSingleKeyRealGame (dcfZeroGen 2) 2 1 false ![true] 1 0 dcfZeroGenDistinguisher 3)
      (dcfSingleKeyIdealGame 2 1 false dcfZeroGenDistinguisher 3) = 7 / 8 ∧
    (∃ B : ControlProfile, WithinDistinguisherControl 3 B dcfZeroGenDistinguisher ∧
      ¬ Game.IndistinguishableWithin
          (dcfSingleKeyRealGame (dcfZeroGen 2) 2 1 false ![true] 1 0)
          (dcfSingleKeyIdealGame 2 1 false) WithinDistinguisherControl (fun _ _ => 1 / 2)) ∧
    ¬ ComputationallyIndistinguishable
        (fun lam => (ProbComp.eval (dcfGenAuxZMod (dcfZeroGen 2) lam 2 1 ![true] 1 0)).map
          fun p => encDCFKey lam 1 2 (if false then p.2 else p.1))
        (fun lam => ProbComp.eval (uniformDCFKeyWord 1 2 lam false)) := by
  obtain ⟨B, _, hB⟩ := exists_withinControlProfile_of_isPPTOn isPPT_dcfZeroGenDistinguisher
  refine ⟨computableInPolyTime_dcfZeroGen 2,
    by rw [dcf_singleKey_zeroGen_advantage_eq, ← NNReal.coe_inj,
      NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]; norm_num, ⟨B, hB 3, ?_⟩,
    not_dcf_singleKey_computationallyIndistinguishable_zeroGen 2 0 false ![true] 1 0⟩
  exact not_dcf_singleKey_indistinguishableWithin_zeroGen 2 0 false ![true] 1 0 3 B (hB 3)
    (by rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
        norm_num)

-- Unconditional statistical impossibility for every `G` at `d = 1, m = 1, lam = 0` (`≥ 15 / 16`).
example (G : List Bool → List Bool) :
    (15 / 16 : ℝ≥0) ≤ Game.advantage
      (dcfSingleKeyRealGame G 1 1 true ![false] 1 0
        (dcfSupportDistinguisher G 1 0 true ![false] 1 0) 0)
      (dcfSingleKeyIdealGame 1 1 true
        (dcfSupportDistinguisher G 1 0 true ![false] 1 0) 0) ∧
    ¬ Game.IndistinguishableWithin (dcfSingleKeyRealGame G 1 1 true ![false] 1 0)
        (dcfSingleKeyIdealGame 1 1 true) (fun _ (_ : Unit) _ => True) (fun _ _ => 1 / 2) := by
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (dcf_singleKey_statistical_advantage_ge G 1 0 true ![false] 1 0 0)
    rw [← NNReal.coe_le_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
    norm_num
  · exact not_dcf_singleKey_statisticallyIndistinguishableWithin G 1 0 true ![false] 1 0 0 ()
      trivial (by
        rw [← NNReal.coe_lt_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; norm_num)]
        norm_num)

-- Direct arithmetic regime check (`4 * 2 * (1 / 16) < 1`) and non-vacuous `< 1` regime for
-- `dif_keys_indistinguishableWithin` at `d = 2, m = 1` under negligible finite-control PRG error.
example {G : List Bool → List Bool} (hG : ComputableInPolyTime G encBits encBits)
    (b : Bool) (a₀ b₀ a₁ b₁ : BitString 2) (β₀ β₁ : ZMod (2 ^ 1))
    {εPRG : ℕ → ControlProfile → ℝ≥0}
    (hPRG : Game.IndistinguishableWithin
      (fun A n => ProbComp.eval (prgRealGame G A n))
      (fun A n => ProbComp.eval (prgIdealGame (fun n => 2 * n + 2 * 1 + 2) A n))
      WithinDistinguisherControl εPRG)
    (hneg : ∀ B' : ControlProfile, PolynomiallyBounded B'.profile → Negligible fun n => εPRG n B')
    (B : ControlProfile) (hB : PolynomiallyBounded B.profile) :
    ((4 * 2 : ℝ≥0) * (1 / 16) + (if (2 : ℕ) = 0 ∧ (5 : ℕ) < 1 then 1 else 0) < 1) ∧
    ∃ k s c p : ℕ, 1 ≤ c ∧ 1 ≤ p ∧
      Game.IndistinguishableWithin
        (difSingleKeyRealGame G 1 2 b a₀ b₀ β₀)
        (difSingleKeyRealGame G 1 2 b a₁ b₁ β₁)
        WithinDistinguisherControl
        (fun lam B' => (4 * 2 : ℝ≥0) * εPRG lam (samplePrepareControlProfile k s c p B') +
          if 2 = 0 ∧ lam < 1 then 1 else 0) ∧
      ∃ lam : ℕ, 1 ≤ lam ∧
        (4 * 2 : ℝ≥0) * εPRG lam (samplePrepareControlProfile k s c p B) +
          (if 2 = 0 ∧ lam < 1 then 1 else 0) < 1 := by
  obtain ⟨k, s, c, p, hc, hp, hconc⟩ :=
    dif_keys_indistinguishableWithin hG b a₀ b₀ a₁ b₁ β₀ β₁ hPRG
  refine ⟨by norm_num, k, s, c, p, hc, hp, ?_, ?_⟩
  · simpa only [Nat.cast_ofNat] using hconc
  · have hmul : Negligible fun lam =>
        (4 * 2 : ℝ≥0) * εPRG lam (samplePrepareControlProfile k s c p B) := by
      have hε := hneg (samplePrepareControlProfile k s c p B)
        (polynomiallyBounded_samplePrepareSteps hB)
      exact hε.const_mul (4 * 2 : ℝ≥0)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hmul 0).eventually_lt_const zero_lt_one)
    refine ⟨max N 1, le_max_right N 1, ?_⟩
    simpa only [Nat.cast_ofNat] using by
      have h0 : (if (2 : ℕ) = 0 ∧ max N 1 < 1 then (1 : ℝ≥0) else 0) = 0 :=
        ite_eq_right (by omega)
      rw [h0, add_zero]
      simpa [pow_zero, one_mul] using hN (max N 1) (le_max_left N 1)

end DCFConcreteSecurity

/-! ### 5. High-depth (`32`-bit and `64`-bit) executable `#guard` and `@[csimp]` checks -/

private def checkHighDepthDPF (n : ℕ) (hn : 0 < n) : Bool :=
  let α : Fin n → Bool := fun i => i.val % 2 == 1
  let xOffLast : Fin n → Bool := fun i => if i.val + 1 == n then !(α i) else α i
  let (k₀, k₁) := treeDPFGenOfSeeds toyPRG convZMod7 seed0 seed1 α (5 : ZMod 7)
  let onPath :=
    dpfLeafShare convZMod7 false (dpfEvalState toyPRG ⟨k₀.initSeed, false⟩ k₀.cws α) k₀.cwOut +
    dpfLeafShare convZMod7 true (dpfEvalState toyPRG ⟨k₁.initSeed, true⟩ k₁.cws α) k₁.cwOut
  let offPathLast :=
    dpfLeafShare convZMod7 false
      (dpfEvalState toyPRG ⟨k₀.initSeed, false⟩ k₀.cws xOffLast) k₀.cwOut +
    dpfLeafShare convZMod7 true
      (dpfEvalState toyPRG ⟨k₁.initSeed, true⟩ k₁.cws xOffLast) k₁.cwOut
  let (kb₀, kb₁) := treeDPFGenOfSeeds toyPRG id seed0 seed1 α seed1
  let encLen := (encodeDPFTreeKey kb₀).length
  let lastCW := k₀.cws ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  (onPath == (5 : ZMod 7)) && (offPathLast == (0 : ZMod 7)) &&
    (kb₀.cws ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ==
      kb₁.cws ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) &&
    (lastCW == k₁.cws ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩) &&
    (encLen == 4 + n * 6 + 4)

#guard checkHighDepthDPF 32 (by decide)
#guard checkHighDepthDPF 64 (by decide)

private def checkHighDepthDCFAndDIF (d : ℕ) (hd : 1 < d) : Bool :=
  let prg := toyDCFExp 8
  let conv : BitString 8 → ZMod (2 ^ 8) := fun s => wordToZModPow2 8 (List.ofFn s)
  let leaf : BitString 4 → ZMod (2 ^ 8) := fun s => wordToZModPow2 8 (List.ofFn s)
  -- Last bit of `α` is `true` (`xLt` flips it to `false`); bit `d - 2` of `α` is `false`
  -- (`xGt` flips it to `true`), forcing evaluation to reach the deepest tree levels.
  let α : BitString d := fun i =>
    if i.val + 1 == d then true else if i.val + 2 == d then false else i.val % 2 == 1
  let xLt : BitString d := fun i => if i.val + 1 == d then false else α i
  let xGt : BitString d := fun i => if i.val + 2 == d then true else α i
  let β : ZMod (2 ^ 8) := 173
  let (cws, cwOut) := dcfGenCWs prg 4 8 conv leaf β 0 d α ⟨seed0, false⟩ ⟨seed1, true⟩ 0
  let k₀ : DCFKey 4 d (ZMod (2 ^ 8)) := ⟨seed0, false, cws, cwOut⟩
  let k₁ : DCFKey 4 d (ZMod (2 ^ 8)) := ⟨seed1, true, cws, cwOut⟩
  let k₀Dec := decodeDCFKey 4 d 8 (encodeDCFKey 8 k₀)
  let k₁Dec := decodeDCFKey 4 d 8 (encodeDCFKey 8 k₁)
  let sumLt := dcfEval prg conv leaf k₀Dec xLt + dcfEval prg conv leaf k₁Dec xLt
  let sumEq := dcfEval prg conv leaf k₀Dec α + dcfEval prg conv leaf k₁Dec α
  let sumGt := dcfEval prg conv leaf k₀Dec xGt + dcfEval prg conv leaf k₁Dec xGt
  let (cwsHi, outHi) := dcfGenCWs prg 4 8 conv leaf β β d α ⟨seed1, false⟩ ⟨seed0, true⟩ 0
  let dk₀ : DIFKey 4 d (ZMod (2 ^ 8)) := ⟨⟨seed1, false, cwsHi, outHi⟩, k₀Dec⟩
  let dk₁ : DIFKey 4 d (ZMod (2 ^ 8)) := ⟨⟨seed0, true, cwsHi, outHi⟩, k₁Dec⟩
  let difAtAlpha := difEval prg conv leaf dk₀ α + difEval prg conv leaf dk₁ α
  let difAtLt := difEval prg conv leaf dk₀ xLt + difEval prg conv leaf dk₁ xLt
  let difAtGt := difEval prg conv leaf dk₀ xGt + difEval prg conv leaf dk₁ xGt
  have hlast : d - 1 < d := by omega
  (k₀Dec == k₀) && (k₁Dec == k₁) &&
    (k₀Dec.cws ⟨d - 1, hlast⟩ == k₀.cws ⟨d - 1, hlast⟩) &&
    (sumLt == β) && (sumEq == 0) && (sumGt == 0) &&
    (difAtAlpha == β) && (difAtLt == 0) && (difAtGt == 0)

#guard checkHighDepthDCFAndDIF 32 (by decide)
#guard checkHighDepthDCFAndDIF 64 (by decide)

example :
    dpfEvalPrefixImpl toyPRG ⟨seed0, false⟩ keysZMod7.1.cws targetAlpha 3 =
      dpfEvalPrefix toyPRG ⟨seed0, false⟩ keysZMod7.1.cws targetAlpha 3 ∧
    dpfGenTailImpl toyPRG convZMod7 ⟨seed0, false⟩ ⟨seed1, true⟩ targetAlpha (5 : ZMod 7) =
      dpfGenTail toyPRG convZMod7 ⟨seed0, false⟩ ⟨seed1, true⟩ targetAlpha (5 : ZMod 7) :=
  ⟨congrFun (congrFun (congrFun (congrFun (congrFun
      (congrFun dpfEvalPrefix_eq_dpfEvalPrefixImpl.symm 4) toyPRG) 3) ⟨seed0, false⟩)
      keysZMod7.1.cws) targetAlpha |> fun h => congrFun h 3,
   by rw [← dpfGenTail_eq_dpfGenTailImpl]⟩

example (conv : BitString 3 → ZMod (2 ^ 3)) (leaf : BitString 4 → ZMod (2 ^ 3))
    (α x : BitString 3) (k : DCFKey 4 3 (ZMod (2 ^ 3))) (w : List Bool) :
    dcfGenCWsImpl (toyDCFExp 3) 4 3 conv leaf 3 0 3 α ⟨seed0, false⟩ ⟨seed1, true⟩ 0 =
      dcfGenCWs (toyDCFExp 3) 4 3 conv leaf 3 0 3 α ⟨seed0, false⟩ ⟨seed1, true⟩ 0 ∧
    dcfEvalImpl (toyDCFExp 3) conv leaf k x = dcfEval (toyDCFExp 3) conv leaf k x ∧
    decodeDCFKeyImpl 4 3 3 w = decodeDCFKey 4 3 3 w := by
  rw [← dcfGenCWs_eq_dcfGenCWsImpl, ← dcfEval_eq_dcfEvalImpl, ← decodeDCFKey_eq_decodeDCFKeyImpl]
  exact ⟨rfl, rfl, rfl⟩

end CslibFrontierTests.Crypto.MPCDPF
