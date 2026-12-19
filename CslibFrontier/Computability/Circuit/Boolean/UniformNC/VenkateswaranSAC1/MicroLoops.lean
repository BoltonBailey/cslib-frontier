/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.VenkateswaranSAC1.Machine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Tactic.EncLen

/-!
# Deterministic micro-loop verifications for `sacEvalMachine`

Verifies every deterministic micro-loop of `sacEvalMachine` using the `DetRun` combinator from
`VenkateswaranSAC1.Machine`:

* `detRun_scanGatesLen` (phase 0): scan `gatesBits C` to reach the encoded output wire.
* `detRun_readOut` (phases 1–2): read the encoded output wire into `curWire`.
* `detRun_seekGate` (phase 4): advance across encoded gates `0, ..., k - 1` to `gateOff C k`.
* `detRun_readOp` (phase 5): scan the unary opcode of gate `k`.
* `detRun_readGateWire` / `detRun_readGateWire_mode1` (phases 6–7): read child wire `r` of gate `k`.
* `detRun_orSkipWire` (phase 10): skip child wire `r` of an `.or` gate.
* `detRun_pushDepth` / `detRun_pushWire` (phases 11–12): push MSB-first stack frames.
* `detRun_popFrame` (phases 13–14): pop one `(wire, depth)` obligation frame from the stack.
-/

namespace Cslib.Circuits.Boolean.VenkateswaranSAC1

open Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM
open scoped Cslib.Circuits.Boolean.VenkateswaranSAC1

/-- Generic 2-phase little-endian binary reader running `2 * (encNat w).length` deterministic
steps over the framed bits of `encNat w`. -/
private theorem detRun_readNat_bits {y : List Bool} {B w : ℕ}
    (mkEven mkOdd : ℕ → ℕ → ℕ → SacEvalState) (stk : List BitStackSym)
    (hbdEven : ∀ j acc p, j ≤ (encNat w).length → acc ≤ w → p ≤ 2 * (w + 1) →
      SacBounded B (mkEven (2 * j) acc p))
    (hbdOdd : ∀ j acc p, j < (encNat w).length → acc ≤ w → p ≤ 2 * (w + 1) →
      SacBounded B (mkOdd (2 * j + 1) acc p))
    (hliveEven : ∀ j acc p, j < (encNat w).length →
      sacEvalMachine.halted (mkEven (2 * j) acc p) = false)
    (hdetEven : ∀ j acc p, j < (encNat w).length →
      sacEvalMachine.branches (mkEven (2 * j) acc p) = false)
    (hliveOdd : ∀ j acc p, j < (encNat w).length →
      sacEvalMachine.halted (mkOdd (2 * j + 1) acc p) = false)
    (hdetOdd : ∀ j acc p, j < (encNat w).length →
      sacEvalMachine.branches (mkOdd (2 * j + 1) acc p) = false)
    (hstepEven : ∀ j acc p, j < (encNat w).length →
      sacEvalMachine.stepState y (mkEven (2 * j) acc p) stk false = mkOdd (2 * j + 1) acc p ∧
      (mkOdd (2 * j + 1) acc p).op = .stay)
    (hstepOdd : ∀ j (hj : j < (encNat w).length) acc p,
      let acc' := acc + if (encNat w)[j]'hj then p else 0
      sacEvalMachine.stepState y (mkOdd (2 * j + 1) acc p) stk false =
        mkEven (2 * (j + 1)) acc' (2 * p) ∧
      (mkEven (2 * (j + 1)) acc' (2 * p)).op = .stay) :
    DetRun y B (2 * (encNat w).length) (mkEven 0 0 1) stk
      (mkEven (2 * (encNat w).length) w (2 ^ (encNat w).length)) stk := by
  let f (i : ℕ) : SacEvalState × List BitStackSym :=
    if i % 2 = 0 then
      (mkEven i (ofBits ((encNat w).take (i / 2))) (2 ^ (i / 2)), stk)
    else
      (mkOdd i (ofBits ((encNat w).take (i / 2))) (2 ^ (i / 2)), stk)
  have hfEnd : f (2 * (encNat w).length) =
      (mkEven (2 * (encNat w).length) w (2 ^ (encNat w).length), stk) := by
    have hdiv : 2 * (encNat w).length / 2 = (encNat w).length :=
      Nat.mul_div_right (encNat w).length (by decide)
    have hval : ofBits ((encNat w).take (encNat w).length) = w := by
      rw [List.take_length, ofBits_encNat]
    dsimp only [f]
    simp only [Nat.mul_mod_right, ↓reduceIte, hdiv, hval]
  have hparity (cond : ℕ → Prop) (hcond : ∀ i, cond i → i ≤ 2 * (encNat w).length)
      (P : SacEvalState → Prop)
      (hE : ∀ j acc p, cond (2 * j) → acc ≤ w → p ≤ 2 * (w + 1) → P (mkEven (2 * j) acc p))
      (hO : ∀ j acc p, cond (2 * j + 1) → acc ≤ w → p ≤ 2 * (w + 1) → P (mkOdd (2 * j + 1) acc p)) :
      ∀ i, cond i → P (f i).1 := by
    intro i hi
    have hi_le := hcond i hi
    obtain ⟨hacc, hpow⟩ := sacReadBits_bounds w (i / 2) (by omega)
    dsimp only [f]
    rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
    · simp only [hmod, ↓reduceIte]
      have h1 : 2 * (i / 2) = i := by omega
      have h := hE (i / 2) (ofBits ((encNat w).take (i / 2))) (2 ^ (i / 2))
        (by rwa [h1]) hacc hpow
      rwa [h1] at h
    · simp only [show i % 2 ≠ 0 by omega, ↓reduceIte]
      have h1 : 2 * (i / 2) + 1 = i := by omega
      have h := hO (i / 2) (ofBits ((encNat w).take (i / 2))) (2 ^ (i / 2))
        (by rwa [h1]) hacc hpow
      rwa [h1] at h
  refine DetRun.of_steps (f := f) (by simp [f, ofBits]) hfEnd
    (hparity (· ≤ 2 * (encNat w).length) (fun _ h => h) (SacBounded B)
      (fun j acc p hj => hbdEven j acc p (by omega))
      (fun j acc p hj => hbdOdd j acc p (by omega)))
    (hparity (· < 2 * (encNat w).length) (fun _ h => h.le)
      (fun s => sacEvalMachine.halted s = false)
      (fun j acc p hj _ _ => hliveEven j acc p (by omega))
      (fun j acc p hj _ _ => hliveOdd j acc p (by omega)))
    (hparity (· < 2 * (encNat w).length) (fun _ h => h.le)
      (fun s => sacEvalMachine.branches s = false)
      (fun j acc p hj _ _ => hdetEven j acc p (by omega))
      (fun j acc p hj _ _ => hdetOdd j acc p (by omega))) ?_
  intro i hi
  dsimp only [f]
  rcases Nat.mod_two_eq_zero_or_one i with hmod | hmod
  · have hj : i / 2 < (encNat w).length := by omega
    have h1 : i = 2 * (i / 2) := by omega
    have h2 : i + 1 = 2 * (i / 2) + 1 := by omega
    have hdiv : (i + 1) / 2 = i / 2 := by omega
    simp only [hmod, show (i + 1) % 2 ≠ 0 by omega, ↓reduceIte, hdiv]
    obtain ⟨hs, hop⟩ := hstepEven (i / 2) (ofBits ((encNat w).take (i / 2))) (2 ^ (i / 2)) hj
    rw [← h1] at hs
    rw [← h2] at hop
    simp only [hs, hop, applySafeStackOp]
  · have hj : i / 2 < (encNat w).length := by omega
    have h1 : i = 2 * (i / 2) + 1 := by omega
    have h2 : i + 1 = 2 * (i / 2 + 1) := by omega
    have hdiv : (i + 1) / 2 = i / 2 + 1 := by omega
    simp only [show i % 2 ≠ 0 by omega, show (i + 1) % 2 = 0 by omega, ↓reduceIte, hdiv]
    obtain ⟨hs, hop⟩ := hstepOdd (i / 2) hj (ofBits ((encNat w).take (i / 2))) (2 ^ (i / 2))
    rw [← h1] at hs
    rw [← h2, ← ofBits_take_succ (encNat w) hj, ← pow_succ'] at hs hop
    simp only [hs, hop, applySafeStackOp]

/-- Phase 0: scan `gatesBits C` to reach the encoded output wire in `(gatesBits C).length + 1`
steps. -/
public theorem detRun_scanGatesLen {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {rd B : ℕ} (hB : 4 * (sacInput x C).length + rd + 20 ≤ B) :
    DetRun (sacInput x C) B ((gatesBits C).length + 1)
      ⟨0, x.length, 0, 0, 0, 0, 1, 0, rd, 0, 0, .stay⟩ []
      ⟨1, x.length, 4 * x.length + 2 + 2 * (gatesBits C).length + 1, 0, 0, 0, 1, 0, rd, 0, 0,
        .stay⟩ [] := by
  have hlenY := sacInput_gates_length_le x C
  let sEnd : SacEvalState :=
    ⟨1, x.length, 4 * x.length + 2 + 2 * (gatesBits C).length + 1, 0, 0, 0, 1, 0, rd, 0, 0, .stay⟩
  let f (i : ℕ) : SacEvalState × List BitStackSym :=
    if i ≤ (gatesBits C).length then
      (⟨0, x.length, i, 0, 0, 0, 1, 0, rd, 0, 0, .stay⟩, [])
    else (sEnd, [])
  refine DetRun.of_steps (f := f) (by simp [f]) (by simp [f, sEnd])
    (fun i hi => by
      dsimp only [f, sEnd]
      split_ifs <;> exact sacBounded_mk)
    (fun i hi => by
      dsimp only [f]
      simp only [show i ≤ (gatesBits C).length by omega, ↓reduceIte]
      rfl)
    (fun i hi => by
      dsimp only [f]
      simp only [show i ≤ (gatesBits C).length by omega, ↓reduceIte]
      rfl) ?_
  intro i hi
  dsimp only [f]
  simp only [show i ≤ (gatesBits C).length by omega, ↓reduceIte]
  rw [sacEval_stepState_of_lt (by simp), sacEvalQuery_of_lt (by simp)]
  by_cases hlt : i < (gatesBits C).length
  · have hflag : (sacInput x C)[4 * x.length + 2 + 2 * i]? = some true := by grind
    simp only [sacPhaseQuery, hflag, sacPhaseStep, ↓reduceIte, applySafeStackOp,
      show i + 1 ≤ (gatesBits C).length by omega]
  · obtain rfl : i = (gatesBits C).length := by omega
    have hend : (sacInput x C)[4 * x.length + 2 + 2 * (gatesBits C).length]? = some false := by
      grind
    simp only [sacPhaseQuery, hend, sacPhaseStep, Option.some.injEq, Bool.false_eq_true, ↓reduceIte,
      applySafeStackOp, show ¬(gatesBits C).length + 1 ≤ (gatesBits C).length by omega, sEnd]

/-- Phases 1–2: read the encoded output wire `(C.outputs 0).toNat` into `curWire`. -/
public theorem detRun_readOut {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {rd B : ℕ} (hB : 4 * (sacInput x C).length + rd + 20 ≤ B) :
    DetRun (sacInput x C) B (2 * (encNat (C.outputs 0).toNat).length + 1)
      ⟨1, x.length, 4 * x.length + 2 + 2 * (gatesBits C).length + 1, 0, 0, 0, 1, 0, rd, 0, 0,
        .stay⟩ []
      (sacEvalState x.length (C.outputs 0).toNat rd .stay) [] := by
  set outStart := 4 * x.length + 2 + 2 * (gatesBits C).length + 1
  have hlenY : outStart + 2 * (encNat (C.outputs 0).toNat).length + 1 ≤ (sacInput x C).length := by
    enc_len [sacInput_eq, outStart, gatesBits]
  have hw_lt : (C.outputs 0).toNat < x.length + C.size := Wire.toNat_lt _
  have hsize_le : C.size ≤ (sacInput x C).length := sacInput_size_le
  have hbits := detRun_readNat_bits (y := sacInput x C) (B := B) (w := (C.outputs 0).toNat)
    (fun i acc p => ⟨1, x.length, outStart + i, 0, 0, acc, p, 0, rd, 0, 0, .stay⟩)
    (fun i acc p => ⟨2, x.length, outStart + i, 0, 0, acc, p, 0, rd, 0, 0, .stay⟩) []
    (fun j acc p hj hacc hpow => sacBounded_mk)
    (fun j acc p hj hacc hpow => sacBounded_mk)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun j acc p hj => by
      refine ⟨?_, rfl⟩
      rw [sacEval_stepState_of_lt (by simp), sacEvalQuery_of_lt (by simp)]
      have hfl : (sacInput x C)[outStart + 2 * j]? = some true := by grind
      simp only [sacPhaseQuery, hfl, sacPhaseStep, ↓reduceIte, Nat.add_assoc])
    (fun j hj acc p => by
      refine ⟨?_, rfl⟩
      rw [sacEval_stepState_of_lt (by simp), sacEvalQuery_of_lt (by simp)]
      have hbit : (sacInput x C)[outStart + 2 * j + 1]? = some (encNat (C.outputs 0).toNat)[j] := by
        grind
      rw [show outStart + (2 * j + 1) = outStart + 2 * j + 1 by omega]
      simp only [sacPhaseQuery, hbit, sacPhaseStep]
      cases (encNat (C.outputs 0).toNat)[j] <;>
        simp only [↓reduceIte, Option.some.injEq, Bool.false_eq_true, Nat.add_zero] <;>
        congr 1)
  have hpowEnd : 2 ^ (encNat (C.outputs 0).toNat).length ≤ 2 * ((C.outputs 0).toNat + 1) :=
    (sacReadBits_bounds (C.outputs 0).toNat _ le_rfl).2
  have hendStep : DetRun (sacInput x C) B 1
      ⟨1, x.length, outStart + 2 * (encNat (C.outputs 0).toNat).length, 0, 0, (C.outputs 0).toNat,
        2 ^ (encNat (C.outputs 0).toNat).length, 0, rd, 0, 0, .stay⟩ []
      (sacEvalState x.length (C.outputs 0).toNat rd .stay) [] :=
    DetRun.single sacBounded_mk sacBounded_mk rfl rfl (by
      rw [sacEval_stepState_of_lt (by simp), sacEvalQuery_of_lt (by simp)]
      have hend : (sacInput x C)[outStart + 2 * (encNat (C.outputs 0).toNat).length]? =
          some false := by grind
      simp only [sacPhaseQuery, hend, sacPhaseStep, Option.some.injEq, Bool.false_eq_true,
        ↓reduceIte]) rfl
  simpa only [Nat.add_zero] using hbits.trans hendStep

/-- Phase 4: seek forward across gates `0, ..., k - 1` to position `base = gateOff C k`. -/
public theorem detRun_seekGate {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k rd B : ℕ} (hk : k < C.size) (hB : 4 * (sacInput x C).length + rd + 20 ≤ B)
    (stk : List BitStackSym) :
    ∃ L ≤ (gatesBits C).length + 1,
      DetRun (sacInput x C) B L
        ⟨4, x.length, 0, 0, 0, 0, 1, x.length + k, rd, 0, 0, .stay⟩ stk
        ⟨5, x.length, 0, gateOff C k, 0, 0, 1, x.length + k, rd, 0, 0, .stay⟩ stk := by
  have hlenY := sacInput_gates_length_le x C
  have hsize_le : C.size ≤ (sacInput x C).length := sacInput_size_le
  have hskip : ∀ j ≤ k, ∃ L ≤ gateOff C j,
      DetRun (sacInput x C) B L
        ⟨4, x.length, 0, 0, 0, 0, 1, x.length + k, rd, 0, 0, .stay⟩ stk
        ⟨4, x.length, gateOff C j, 0, j, 0, 1, x.length + k, rd, 0, 0, .stay⟩ stk := by
    intro j hj
    induction j with
    | zero => exact ⟨0, Nat.zero_le _, .refl sacBounded_mk⟩
    | succ j ih =>
      obtain ⟨L₁, hL₁, hrun₁⟩ := ih (by omega)
      have hj_lt : j < C.size := by omega
      have hlt : j < C.code.1.length := C.length_code_fst.symm ▸ hj_lt
      set eLen := (Circuit.encGate Unbounded.encOp C.code.1[j]).length
      have hsucc : gateOff C (j + 1) = gateOff C j + (2 * eLen + 1) := by grind
      have hgo_le : gateOff C (j + 1) ≤ (gatesBits C).length := by grind
      let f (i : ℕ) : SacEvalState × List BitStackSym :=
        if i ≤ eLen then
          (⟨4, x.length, gateOff C j + 2 * i, 0, j, 0, 1, x.length + k, rd, 0, 0, .stay⟩, stk)
        else
          (⟨4, x.length, gateOff C (j + 1), 0, j + 1, 0, 1, x.length + k, rd, 0, 0, .stay⟩, stk)
      have hrun₂ : DetRun (sacInput x C) B (eLen + 1)
          ⟨4, x.length, gateOff C j, 0, j, 0, 1, x.length + k, rd, 0, 0, .stay⟩ stk
          ⟨4, x.length, gateOff C (j + 1), 0, j + 1, 0, 1, x.length + k, rd, 0, 0, .stay⟩ stk := by
        refine DetRun.of_steps (f := f) (by simp [f]) (by simp [f])
          (fun i hi => by
            dsimp only [f]
            split_ifs <;> exact sacBounded_mk)
          (fun i hi => by
            dsimp only [f]
            simp only [show i ≤ eLen by omega, ↓reduceIte]
            rfl)
          (fun i hi => by
            dsimp only [f]
            simp only [show i ≤ eLen by omega, ↓reduceIte]
            rfl) ?_
        intro i hi
        dsimp only [f]
        have hne : j ≠ x.length + k - x.length := by omega
        simp only [show i ≤ eLen by omega, ↓reduceIte]
        rw [sacEval_stepState_of_lt (by simp), sacEvalQuery_of_lt (by simp)]
        by_cases hq : i < eLen
        · have hfl : (sacInput x C)[4 * x.length + 2 + 2 * (gateOff C j + 2 * i) + 1]? =
              some true := by grind
          simp only [sacPhaseQuery, hfl, sacPhaseStep, hne, ↓reduceIte, applySafeStackOp,
            show i + 1 ≤ eLen by omega]
          congr 2
        · obtain rfl : i = eLen := by omega
          have hend : (sacInput x C)[4 * x.length + 2 + 2 * (gateOff C j + 2 * eLen) + 1]? =
              some false := by grind
          simp only [sacPhaseQuery, hend, sacPhaseStep, hne, Option.some.injEq, Bool.false_eq_true,
            ↓reduceIte, applySafeStackOp, show ¬eLen + 1 ≤ eLen by omega]
          congr 2
          omega
      exact ⟨L₁ + (eLen + 1), by omega, hrun₁.trans hrun₂⟩
  obtain ⟨L₁, hL₁, hrun₁⟩ := hskip k le_rfl
  have hgo_le : gateOff C k ≤ (gatesBits C).length := by grind
  refine ⟨L₁ + 1, by omega, hrun₁.trans (DetRun.single sacBounded_mk sacBounded_mk rfl rfl ?_ rfl)⟩
  rw [sacEval_stepState_of_lt (by simp)]
  simp only [sacPhaseStep, Nat.add_sub_cancel_left, ↓reduceIte]

/-- Phase 5: scan the unary opcode of gate `k` in `g.1.toNat` steps. -/
public theorem detRun_readOp {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k rd B : ℕ} (hk : k < C.size) (hB : 4 * (sacInput x C).length + rd + 20 ≤ B)
    (stk : List BitStackSym) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    DetRun (sacInput x C) B g.1.toNat
      ⟨5, x.length, 0, gateOff C k, 0, 0, 1, x.length + k, rd, 0, 0, .stay⟩ stk
      ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, rd, 0, 0, .stay⟩
        stk := by
  intro g
  have hlenY := sacInput_gates_length_le x C
  have hsize_le : C.size ≤ (sacInput x C).length := sacInput_size_le
  have hgo_le : gateOff C k + 2 * (Circuit.encGate Unbounded.encOp g).length + 1 ≤
      (gatesBits C).length := gateOff_encGate_le C hk
  have hop_le := encOp_length_le_encGate g
  let f (i : ℕ) : SacEvalState × List BitStackSym :=
    (⟨5, x.length, 2 * i, gateOff C k, i, 0, 1, x.length + k, rd, 0, 0, .stay⟩, stk)
  refine DetRun.of_steps (f := f) rfl rfl (fun i hi => by exact sacBounded_mk)
    (fun _ _ => rfl) (fun _ _ => rfl) fun i hi => ?_
  dsimp only [f]
  rw [sacEval_stepState_of_lt (by simp), sacEvalQuery_of_lt (by simp)]
  have htr : (sacInput x C)[sacGateBit x.length (gateOff C k) (2 * i)]? = some true := by grind
  simp only [sacPhaseQuery, htr, sacPhaseStep, ↓reduceIte, applySafeStackOp]
  congr 2

/-- Phases 6–7: read child wire `r` of gate `k` in `2 * (encNat w).length` steps. -/
public theorem detRun_readGateWire {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k r mode cw rd B : ℕ} (hk : k < C.size)
    (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (hmode : mode ≤ 3) (hcw : cw ≤ 2 * (sacInput x C).length)
    (hB : 4 * (sacInput x C).length + rd + 20 ≤ B) (stk : List BitStackSym) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    let w := g.2[r]
    DetRun (sacInput x C) B (2 * (encNat w).length)
      ⟨6, x.length, wireOff g r, gateOff C k, mode, 0, 1, cw, rd, 0, 0, .stay⟩ stk
      ⟨6, x.length, wireOff g r + 2 * (encNat w).length, gateOff C k, mode, w,
        2 ^ (encNat w).length, cw, rd, 0, 0, .stay⟩ stk := by
  intro g w
  have hlenY := sacInput_gates_length_le x C
  have hsize_le : C.size ≤ (sacInput x C).length := sacInput_size_le
  have hgo_le : gateOff C k + 2 * (Circuit.encGate Unbounded.encOp g).length + 1 ≤
      (gatesBits C).length := gateOff_encGate_le C hk
  have hr' : r < g.2.length := hr
  have hwo1 : wireOff g (r + 1) = wireOff g r + (2 * (encNat w).length + 1) := by grind
  have hwo2 : wireOff g (r + 1) ≤ (Circuit.encGate Unbounded.encOp g).length := by grind
  have hw_lt : w < x.length + C.size := (sacWireDepth_child_lt C hk hr).1
  simpa only [Nat.add_zero] using detRun_readNat_bits (y := sacInput x C) (B := B) (w := w)
    (fun i acc p => ⟨6, x.length, wireOff g r + i, gateOff C k, mode, acc, p, cw, rd, 0, 0, .stay⟩)
    (fun i acc p => ⟨7, x.length, wireOff g r + i, gateOff C k, mode, acc, p, cw, rd, 0, 0, .stay⟩)
    stk
    (fun j acc p hj hacc hpow => sacBounded_mk)
    (fun j acc p hj hacc hpow => sacBounded_mk)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun j acc p hj => by
      refine ⟨?_, rfl⟩
      rw [sacEval_stepState_of_lt (by simp), sacEvalQuery_of_lt (by simp)]
      have hfl : (sacInput x C)[sacGateBit x.length (gateOff C k) (wireOff g r + 2 * j)]? =
          some true := by grind
      simp only [sacPhaseQuery, hfl, sacPhaseStep, ↓reduceIte, Nat.add_assoc])
    (fun j hj acc p => by
      refine ⟨?_, rfl⟩
      rw [sacEval_stepState_of_lt (by simp), sacEvalQuery_of_lt (by simp)]
      have hbit : (sacInput x C)[sacGateBit x.length (gateOff C k) (wireOff g r + 2 * j + 1)]? =
          some (encNat w)[j] := by grind
      rw [show wireOff g r + (2 * j + 1) = wireOff g r + 2 * j + 1 by omega]
      simp only [sacPhaseQuery, hbit, sacPhaseStep]
      cases (encNat w)[j] <;>
        simp only [↓reduceIte, Option.some.injEq, Bool.false_eq_true, Nat.add_zero] <;>
        congr 1)

/-- Phases 6–7 in mode 1: read child wire `r` and jump to phase 3 with decremented depth budget. -/
public theorem detRun_readGateWire_mode1 {x : List Bool}
    {C : Circuit Unbounded.signature x.length 1} {k r rd B : ℕ} (hk : k < C.size)
    (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (hB : 4 * (sacInput x C).length + rd + 20 ≤ B) (stk : List BitStackSym) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    let w := g.2[r]'hr
    DetRun (sacInput x C) B (2 * (encNat w).length + 1)
      ⟨6, x.length, wireOff g r, gateOff C k, 1, 0, 1, x.length + k, rd, 0, 0, .stay⟩ stk
      (sacEvalState x.length w (rd - 1) .stay) stk := by
  intro g w
  have hread := detRun_readGateWire (C := C) hk hr (mode := 1) (by decide)
    (sacInput_wire_le hk) hB stk
  have hlenY := sacInput_gates_length_le x C
  have hsize_le : C.size ≤ (sacInput x C).length := sacInput_size_le
  have hgo_le : gateOff C k + 2 * (Circuit.encGate Unbounded.encOp g).length + 1 ≤
      (gatesBits C).length := gateOff_encGate_le C hk
  have hw_lt : w < x.length + C.size := (sacWireDepth_child_lt C hk hr).1
  have hpow := (sacReadBits_bounds w (encNat w).length le_rfl).2
  have hwo1 : wireOff g (r + 1) = wireOff g r + (2 * (encNat w).length + 1) := by grind
  have hwo2 : wireOff g (r + 1) ≤ (Circuit.encGate Unbounded.encOp g).length := by grind
  have hmode1 : DetRun (sacInput x C) B 1
      ⟨6, x.length, wireOff g r + 2 * (encNat w).length, gateOff C k, 1, w,
        2 ^ (encNat w).length, x.length + k, rd, 0, 0, .stay⟩ stk
      (sacEvalState x.length w (rd - 1) .stay) stk :=
    DetRun.single sacBounded_mk sacBounded_mk rfl rfl (by
      rw [sacEval_step_phase6 hk hr]
      rfl) rfl
  exact hread.trans hmode1

/-- Phase 10: skip child wire `r` of an OR gate in `(encNat w).length + 1` steps. -/
public theorem detRun_orSkipWire {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {k r rem cw rd B : ℕ} (hk : k < C.size)
    (hr : r < (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (hrem : rem ≤ (C.code.1[k]'(C.length_code_fst ▸ hk)).2.length)
    (hcw : cw ≤ 2 * (sacInput x C).length)
    (hB : 4 * (sacInput x C).length + rd + 20 ≤ B) (stk : List BitStackSym) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    let w := g.2[r]
    DetRun (sacInput x C) B ((encNat w).length + 1)
      ⟨10, x.length, wireOff g r, gateOff C k, rem, 0, 1, cw, rd, 0, 0, .stay⟩ stk
      ⟨9, x.length, wireOff g (r + 1), gateOff C k, rem - 1, 0, 1, cw, rd, 0, 0, .stay⟩ stk := by
  intro g w
  have hlenY := sacInput_gates_length_le x C
  have hgo_le : gateOff C k + 2 * (Circuit.encGate Unbounded.encOp g).length + 1 ≤
      (gatesBits C).length := gateOff_encGate_le C hk
  have hr' : r < g.2.length := hr
  have hrem' : rem ≤ g.2.length := hrem
  have hwo_le : wireOff g (r + 1) ≤ (Circuit.encGate Unbounded.encOp g).length := by grind
  have hwo_succ : wireOff g (r + 1) = wireOff g r + (2 * (encNat w).length + 1) := by grind
  have hrem_le : g.2.length ≤ (Circuit.encGate Unbounded.encOp g).length := by
    have h1 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) g.2
    enc_len [Circuit.encGate]
  let s9 : SacEvalState :=
    ⟨9, x.length, wireOff g (r + 1), gateOff C k, rem - 1, 0, 1, cw, rd, 0, 0, .stay⟩
  let f (i : ℕ) : SacEvalState × List BitStackSym :=
    if i ≤ (encNat w).length then
      (⟨10, x.length, wireOff g r + 2 * i, gateOff C k, rem, 0, 1, cw, rd, 0, 0, .stay⟩, stk)
    else (s9, stk)
  refine DetRun.of_steps (f := f) (by simp [f]) (by simp [f, s9])
    (fun i hi => by
      dsimp only [f, s9]
      split_ifs <;> exact sacBounded_mk)
    (fun i hi => by
      dsimp only [f]
      simp only [show i ≤ (encNat w).length by omega, ↓reduceIte]
      rfl)
    (fun i hi => by
      dsimp only [f]
      simp only [show i ≤ (encNat w).length by omega, ↓reduceIte]
      rfl) ?_
  intro i hi
  dsimp only [f]
  simp only [show i ≤ (encNat w).length by omega, ↓reduceIte]
  rw [sacEval_stepState_of_lt (by simp), sacEvalQuery_of_lt (by simp)]
  by_cases hlt : i < (encNat w).length
  · have hfl : (sacInput x C)[sacGateBit x.length (gateOff C k) (wireOff g r + 2 * i)]? =
        some true := by grind
    simp only [sacPhaseQuery, hfl, sacPhaseStep, ↓reduceIte, applySafeStackOp,
      show i + 1 ≤ (encNat w).length by omega]
    congr 2
  · obtain rfl : i = (encNat w).length := by omega
    have hend : (sacInput x C)[sacGateBit x.length (gateOff C k)
        (wireOff g r + 2 * (encNat w).length)]? = some false := by grind
    simp only [sacPhaseQuery, hend, sacPhaseStep, Option.some.injEq, Bool.false_eq_true, ↓reduceIte,
      applySafeStackOp, show ¬(encNat w).length + 1 ≤ (encNat w).length by omega, s9]
    congr 2
    omega

/-- Generic MSB-first bit-pushing loop (instantiated for phases 11 and 12). -/
private theorem detRun_pushBits (y : List Bool) (B : ℕ)
    (mkState : ℕ → AuxPDA.StackOp BitStackSym → SacEvalState) (sEnd : SacEvalState)
    (endPfx : List BitStackSym) (hbd_end : SacBounded B sEnd)
    (hbd_mid : ∀ m op, m ≤ B → SacBounded B (mkState m op))
    (hlive : ∀ m op, sacEvalMachine.halted (mkState m op) = false)
    (hdet : ∀ m op, sacEvalMachine.branches (mkState m op) = false)
    (hstep0 : ∀ stk op, sacEvalMachine.stepState y (mkState 0 op) stk false = sEnd ∧
      applySafeStackOp sEnd.op stk = endPfx ++ stk)
    (hstepS : ∀ m stk op,
      let sym : BitStackSym := some (decide ((m + 1) % 2 = 1))
      sacEvalMachine.stepState y (mkState (m + 1) op) stk false =
        mkState ((m + 1) / 2) (.push sym) ∧
      (mkState ((m + 1) / 2) (.push sym)).op = .push sym) :
    ∀ (m : ℕ) (stk : List BitStackSym) (_hm : m ≤ B) (op : AuxPDA.StackOp BitStackSym),
      DetRun y B (Nat.size m + 1) (mkState m op) stk sEnd (endPfx ++ natStackBits m ++ stk) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro stk hm op
    cases m with
    | zero =>
      obtain ⟨hs, hst⟩ := hstep0 stk op
      simpa only [Nat.size_zero, zero_add, natStackBits, List.append_nil] using
        DetRun.single (hbd_mid 0 op hm) hbd_end (hlive 0 op) (hdet 0 op) hs hst
    | succ m =>
      have hdiv_lt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      let sym : BitStackSym := some (decide ((m + 1) % 2 = 1))
      obtain ⟨hs, hop⟩ := hstepS m stk op
      have hrest := ih ((m + 1) / 2) hdiv_lt (sym :: stk) (by omega) (.push sym)
      rw [← Nat.size_div_two_add_one (Nat.succ_ne_zero m), Nat.add_right_comm]
      have hrun := DetRun.step (hbd_mid (m + 1) op hm) (hlive (m + 1) op) (hdet (m + 1) op) hs
        (by
          rw [hop]
          rfl) hrest
      simpa only [natStackBits, sym, List.append_assoc, List.cons_append, List.nil_append] using
        hrun

/-- Phase 11: push `pushDepth` bits followed by the `none` frame delimiter. -/
public theorem detRun_pushDepth (y : List Bool) (n cw rd pw B : ℕ)
    (hB : 14 ≤ B ∧ n ≤ B ∧ cw ≤ B ∧ rd ≤ B ∧ pw ≤ B) (m : ℕ) (stk : List BitStackSym)
    (hm : m ≤ B) (op : AuxPDA.StackOp BitStackSym) :
    DetRun y B (Nat.size m + 1)
      ⟨11, n, 0, 0, 0, 0, 1, cw, rd, pw, m, op⟩ stk
      ⟨12, n, 0, 0, 0, 0, 1, cw, rd, pw, 0, .push none⟩ (none :: natStackBits m ++ stk) :=
  detRun_pushBits y B
    (fun m op => ⟨11, n, 0, 0, 0, 0, 1, cw, rd, pw, m, op⟩)
    ⟨12, n, 0, 0, 0, 0, 1, cw, rd, pw, 0, .push none⟩ [none]
    sacBounded_mk (fun _ _ _ => sacBounded_mk) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => ⟨by
      rw [sacEval_stepState_of_lt (by simp)]
      rfl, rfl⟩)
    (fun m _ _ => by
      refine ⟨?_, rfl⟩
      rw [sacEval_stepState_of_lt (by simp)]
      simp only [sacPhaseStep, Nat.succ_ne_zero, ↓reduceIte]
      by_cases h : (m + 1) % 2 = 1 <;> simp [h])
    m stk hm op

/-- Phase 12: push `pushWire` bits and return to phase 3. -/
public theorem detRun_pushWire (y : List Bool) (n cw rd B : ℕ)
    (hB : 14 ≤ B ∧ n ≤ B ∧ cw ≤ B ∧ rd ≤ B) (m : ℕ) (stk : List BitStackSym)
    (hm : m ≤ B) (op : AuxPDA.StackOp BitStackSym) :
    DetRun y B (Nat.size m + 1)
      ⟨12, n, 0, 0, 0, 0, 1, cw, rd, m, 0, op⟩ stk
      (sacEvalState n cw rd .stay) (natStackBits m ++ stk) :=
  detRun_pushBits y B
    (fun m op => ⟨12, n, 0, 0, 0, 0, 1, cw, rd, m, 0, op⟩)
    (sacEvalState n cw rd .stay) []
    sacBounded_mk (fun _ _ _ => sacBounded_mk) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => ⟨by
      rw [sacEval_stepState_of_lt (by simp)]
      rfl, rfl⟩)
    (fun m _ _ => by
      refine ⟨?_, rfl⟩
      rw [sacEval_stepState_of_lt (by simp)]
      simp only [sacPhaseStep, Nat.succ_ne_zero, ↓reduceIte]
      by_cases h : (m + 1) % 2 = 1 <;> simp [h])
    m stk hm op

/-- Generic bit-popping loop stopping at the `none` delimiter (instantiated for phases 13–14). -/
private theorem detRun_popBits (y : List Bool) (B : ℕ)
    (mkState : ℕ → AuxPDA.StackOp BitStackSym → SacEvalState) (mkEnd : ℕ → SacEvalState)
    (hbd_mid : ∀ acc op, acc ≤ B → SacBounded B (mkState acc op))
    (hbd_end : ∀ acc, acc ≤ B → SacBounded B (mkEnd acc))
    (hph : ∀ acc op, (mkState acc op).phase < 15)
    (hlive : ∀ acc op, sacEvalMachine.halted (mkState acc op) = false)
    (hdet : ∀ acc op, sacEvalMachine.branches (mkState acc op) = false)
    (hop_mid : ∀ acc, (mkState acc .pop).op = .pop)
    (hop_end : ∀ acc, (mkEnd acc).op = .pop)
    (hstep_delim : ∀ acc op,
      sacPhaseStep (mkState acc op).phase (mkState acc op)
        ⟨y[sacEvalQuery (mkState acc op)]?, some none, false⟩ = mkEnd acc)
    (hstep_bit : ∀ acc op (b : Bool),
      sacPhaseStep (mkState acc op).phase (mkState acc op)
        ⟨y[sacEvalQuery (mkState acc op)]?, some (some b), false⟩ =
          mkState (2 * acc + b.toNat) .pop)
    (l rest : List BitStackSym) (hl : ∀ s ∈ l, isBitSym s) :
    ∀ (acc : ℕ) (op : AuxPDA.StackOp BitStackSym), foldStackBits acc l ≤ B →
      DetRun y B (l.length + 1) (mkState acc op) (l ++ none :: rest)
        (mkEnd (foldStackBits acc l)) rest := by
  induction l with
  | nil =>
    intro acc op hacc
    have hacc' : acc ≤ B := by simpa only [foldStackBits] using hacc
    refine DetRun.single (hbd_mid acc op hacc') (hbd_end acc hacc') (hlive acc op) (hdet acc op)
      ?_ (by
        rw [hop_end]
        rfl)
    rw [sacEval_stepState_of_lt (hph acc op)]
    exact hstep_delim acc op
  | cons sym l ih =>
    intro acc op hacc
    have hsym := hl sym (by simp)
    have hl' : ∀ t ∈ l, isBitSym t := fun t ht => hl t (by simp [ht])
    have hacc_le : acc ≤ B := (le_foldStackBits acc hl).trans hacc
    cases sym with
    | none => exact hsym.elim
    | some b =>
      have hrest := ih hl' (2 * acc + b.toNat) .pop hacc
      rw [List.length_cons, Nat.succ_add]
      refine DetRun.step (hbd_mid acc op hacc_le) (hlive acc op) (hdet acc op)
        ?_ (by
          rw [hop_mid]
          rfl) hrest
      rw [sacEval_stepState_of_lt (hph acc op)]
      exact hstep_bit acc op b

/-- Phases 13–14: pop one `(w, d)` obligation frame from the stack and enter phase 3. -/
public theorem detRun_popFrame (y : List Bool) (n w d B : ℕ)
    (hB : 14 ≤ B ∧ n ≤ B ∧ w ≤ B ∧ d ≤ B) (rest : List BitStackSym) :
    DetRun y B (Nat.size w + Nat.size d + 2)
      ⟨13, n, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay⟩
      (natStackBits w ++ [none] ++ natStackBits d ++ [none] ++ rest)
      (sacEvalState n w d .pop) rest := by
  obtain ⟨h14, hn, hw, hd⟩ := hB
  have hst : natStackBits w ++ [none] ++ natStackBits d ++ [none] ++ rest =
      natStackBits w ++ none :: (natStackBits d ++ none :: rest) := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have h1 := detRun_popBits y B
    (fun acc op => ⟨13, n, 0, 0, 0, 0, 1, acc, 0, 0, 0, op⟩)
    (fun acc => ⟨14, n, 0, 0, 0, 0, 1, acc, 0, 0, 0, .pop⟩)
    (fun _ _ _ => sacBounded_mk) (fun _ _ => sacBounded_mk)
    (fun _ _ => by simp) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (natStackBits w) (natStackBits d ++ none :: rest) (natStackBits_isBitSym w) 0 .stay (by grind)
  have h2 := detRun_popBits y B
    (fun acc op => ⟨14, n, 0, 0, 0, 0, 1, w, acc, 0, 0, op⟩)
    (fun acc => sacEvalState n w acc .pop)
    (fun _ _ _ => sacBounded_mk) (fun _ _ => sacBounded_mk)
    (fun _ _ => by simp) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ => rfl)
    (natStackBits d) rest (natStackBits_isBitSym d) 0 .pop (by grind)
  simp only [foldStackBits_natStackBits, length_natStackBits] at h1 h2
  rw [hst, show Nat.size w + Nat.size d + 2 = (Nat.size w + 1) + (Nat.size d + 1) by omega]
  exact h1.trans h2

end Cslib.Circuits.Boolean.VenkateswaranSAC1
