/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.UniformNC.VenkateswaranSAC1.Machine
import CslibFrontier.Computability.Circuit.Boolean.UniformNC.VenkateswaranSAC1.MicroLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Tactic.EncLen

/-!
# Proof-tree `SAC¹` evaluator verification via `SacEvalSpec`

Establishes halting, exact acceptance positivity
(`0 < countAccept ↔ sacWireVal C x (C.outputs 0).toNat = true`), and uniform register bounds
(`SacBounded B`) for `sacEvalMachine` in one unified strong induction on the binary proof-tree
potential `evalPot`, consuming the deterministic micro-loop verifications from
`VenkateswaranSAC1.MicroLoops`.

## Main results

* `Cslib.Circuits.Boolean.VenkateswaranSAC1.sacEval_poly_bounds`: polynomial bounds for the
  register cap `B` and the potential multiplier `2 ^ (D₀ + 1) + 2`.
* `Cslib.Circuits.Boolean.VenkateswaranSAC1.sacEval_full_spec`: end-to-end `SacEvalSpec` from
  `sacEvalStart c x` on `sacInput x C` for any depth-bounded semi-unbounded NNF circuit `C`.
-/

namespace Cslib.Circuits.Boolean.VenkateswaranSAC1

open Cslib.Circuits Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.MultiTapeTM
open scoped Cslib.Circuits.Boolean.VenkateswaranSAC1

/-! ### 1. Proof-tree invariants and gate-case verification -/

private def ObsOk {x : List Bool} (C : Circuit Unbounded.signature x.length 1) (D₀ : ℕ)
    (obs : List (ℕ × ℕ)) : Prop :=
  ∀ o ∈ obs, o.1 < x.length + C.size ∧ o.2 ≤ D₀ ∧ sacWireDepth C o.1 ≤ o.2

private def ObsTrue {x : List Bool} (C : Circuit Unbounded.signature x.length 1)
    (obs : List (ℕ × ℕ)) : Prop :=
  ∀ o ∈ obs, sacWireVal C x o.1 = true

private def SacEvalIH {x : List Bool} (C : Circuit Unbounded.signature x.length 1)
    (D₀ d : ℕ) (obs : List (ℕ × ℕ)) : Prop :=
  ∀ w' d' obs' op', evalPot d' obs' < evalPot d obs → w' < x.length + C.size →
    d' ≤ D₀ → sacWireDepth C w' ≤ d' → ObsOk C D₀ obs' →
    let B := 4 * (sacInput x C).length + 2 * D₀ + 20
    SacEvalSpec (sacInput x C) B ((evalPot d' obs' + 1) * B)
      (sacEvalState x.length w' d' op') (frameStack obs')
      (sacWireVal C x w' = true ∧ ObsTrue C obs')

private structure GatePre {x : List Bool} (C : Circuit Unbounded.signature x.length 1)
    (D₀ k d Lseek : ℕ) (obs : List (ℕ × ℕ)) (op : AuxPDA.StackOp BitStackSym)
    (hk : k < C.size) : Prop where
  hd : d ≤ D₀
  hd0 : d ≠ 0
  hdep : sacWireDepth C (x.length + k) ≤ d
  hobs : ObsOk C D₀ obs
  hLseek : Lseek ≤ (gatesBits C).length + 1
  hrun :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    DetRun (sacInput x C) (4 * (sacInput x C).length + 2 * D₀ + 20) (1 + Lseek + g.1.toNat)
      (sacEvalState x.length (x.length + k) d op) (frameStack obs)
      ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0, .stay⟩
      (frameStack obs)

private theorem GatePre.bounds {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {D₀ k d Lseek : ℕ} {obs : List (ℕ × ℕ)} {op : AuxPDA.StackOp BitStackSym} {hk : k < C.size}
    (_hpre : GatePre C D₀ k d Lseek obs op hk) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    4 * x.length + 2 + 2 * (gatesBits C).length + 1 ≤ (sacInput x C).length ∧
    C.size ≤ (sacInput x C).length ∧
    gateOff C k + 2 * (Circuit.encGate Unbounded.encOp g).length + 1 ≤ (gatesBits C).length ∧
    wireOff g 0 ≤ (Circuit.encGate Unbounded.encOp g).length :=
  ⟨sacInput_gates_length_le x C, sacInput_size_le, gateOff_encGate_le C hk, wireOff_le _ 0⟩

/-- Single phase-5 → phase-6 step for `.not`, `.and 1`, or `.and 2` gates. -/
private theorem detRun_phase5_read {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {D₀ k d Lseek mode : ℕ} {obs : List (ℕ × ℕ)} {op : AuxPDA.StackOp BitStackSym}
    {hk : k < C.size} (hpre : GatePre C D₀ k d Lseek obs op hk)
    (hmode : let g := C.code.1[k]'(C.length_code_fst ▸ hk)
      (g.1 = .not ∧ mode = 0) ∨ (g.1 = .and 1 ∧ mode = 1) ∨ (g.1 = .and 2 ∧ mode = 2)) :
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    DetRun (sacInput x C) (4 * (sacInput x C).length + 2 * D₀ + 20) 1
      ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0, .stay⟩
      (frameStack obs)
      ⟨6, x.length, wireOff g 0, gateOff C k, mode, 0, 1, x.length + k, d, 0, 0, .stay⟩
      (frameStack obs) := by
  intro g
  obtain ⟨hlenY, hsize_le, hgo_le, hwo0⟩ := hpre.bounds
  obtain ⟨hd, _, _, _, _, _⟩ := hpre
  dsimp only [g] at *
  have hop_le := encOp_length_le_encGate (C.code.1[k]'(C.length_code_fst ▸ hk))
  have hmode_le : mode ≤ 2 := by
    rcases hmode with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  exact DetRun.single sacBounded_mk sacBounded_mk rfl rfl
    (sacEval_step_phase5_read hk _ false hmode) rfl

/-- Phase-9 step from remaining count `rem ≠ 0` choosing either phase 6 (`pick`) or phase 10
(`skip`). -/
private theorem sacEval_step_phase9 (y : List Bool) (n pos base rem cw rd : ℕ) (hrem : rem ≠ 0)
    (stk : List BitStackSym) (b : Bool) :
    sacEvalMachine.stepState y
        ⟨9, n, pos, base, rem, 0, 1, cw, rd, 0, 0, .stay⟩ stk b =
      if rem = 1 ∨ b = true then
        ⟨6, n, pos, base, 1, 0, 1, cw, rd, 0, 0, .stay⟩
      else
        ⟨10, n, pos, base, rem, 0, 1, cw, rd, 0, 0, .stay⟩ := by
  rw [sacEval_stepState_of_lt (by simp)]
  simp [sacPhaseStep, hrem]

/-- Discharge phase 13 (`sacPop`): accept on empty stack, otherwise pop the next `(w', d')`
obligation frame and invoke the potential induction hypothesis. -/
private theorem sacEval_spec_pop {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {D₀ d : ℕ} {obs : List (ℕ × ℕ)} (hobs : ObsOk C D₀ obs) (hih : SacEvalIH C D₀ d obs) :
    let B := 4 * (sacInput x C).length + 2 * D₀ + 20
    SacEvalSpec (sacInput x C) B (2 * (sacInput x C).length + D₀ + 4 + evalPot d obs * B)
      ⟨13, x.length, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay⟩ (frameStack obs) (ObsTrue C obs) := by
  intro B
  have hlenY := sacInput_gates_length_le x C
  have hsize_le : C.size ≤ (sacInput x C).length := sacInput_size_le
  cases obs with
  | nil =>
    have hstep : DetRun (sacInput x C) B 1 ⟨13, x.length, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay⟩ []
        ⟨16, x.length, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay⟩ [] :=
      DetRun.single sacBounded_mk sacBounded_mk rfl rfl (by
        rw [sacEval_stepState_of_lt (by simp)]
        rfl) rfl
    refine (SacEvalSpec.of_detRun hstep (SacEvalSpec.halt (T := 0) rfl sacBounded_mk
      ⟨fun _ _ ho => by simp at ho, fun _ => rfl⟩)).mono (by omega)
  | cons o obs' =>
    rcases o with ⟨w', d'⟩
    obtain ⟨hw', hd', hdep'⟩ := hobs (w', d') (by simp)
    have hobs' : ObsOk C D₀ obs' := fun o ho => hobs o (by simp [ho])
    have hpop := detRun_popFrame (sacInput x C) x.length w' d' B
      ⟨by omega, by omega, by omega, by omega⟩ (frameStack obs')
    have hnext := hih w' d' obs' .pop (evalPot_pop_lt d w' d' obs') hw' hd' hdep' hobs'
    have hsz_w' := Nat.size_le_self w'
    have hsz_d' := Nat.size_le_self d'
    have hmul : (evalPot d' obs' + 1) * B ≤ evalPot d ((w', d') :: obs') * B :=
      Nat.mul_le_mul_right B (evalPot_pop_lt d w' d' obs')
    have hspec := (SacEvalSpec.of_detRun hpop hnext).mono
      (T' := 2 * (sacInput x C).length + D₀ + 4 + evalPot d ((w', d') :: obs') * B) (by
        change Nat.size w' + Nat.size d' + 2 + (evalPot d' obs' + 1) * B ≤
          2 * (sacInput x C).length + D₀ + 4 + evalPot d ((w', d') :: obs') * B
        omega)
    exact ⟨hspec.haltsIn, hspec.accept_pos_iff.trans ⟨fun ⟨hwT, hall⟩ o ho => by
      rcases List.mem_cons.mp ho with rfl | hm
      · exact hwT
      · exact hall o hm, fun h => ⟨h (w', d') (by simp), fun o ho => h o (by simp [ho])⟩⟩,
      hspec.bounded⟩

/-- Phase-9 OR-choice loop: induction on remaining children `rem = m - r` combining the `skip`
(`b = false`) and `pick` (`b = true`) branches via `SacEvalSpec.branch`. -/
private theorem sacEval_spec_orChoose {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {D₀ k m d : ℕ} {obs : List (ℕ × ℕ)} (hk : k < C.size)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .or m) (hd : d ≤ D₀) (hd0 : d ≠ 0)
    (hdep : sacWireDepth C (x.length + k) ≤ d) (hobs : ObsOk C D₀ obs)
    (hih : SacEvalIH C D₀ d obs) :
    let B := 4 * (sacInput x C).length + 2 * D₀ + 20
    let g := C.code.1[k]'(C.length_code_fst ▸ hk)
    ∀ (rem r : ℕ) (_hrem : m - r = rem) (_hr : r < m),
      SacEvalSpec (sacInput x C) B (2 * (wireOff g m - wireOff g r) + 2 + evalPot d obs * B)
        ⟨9, x.length, wireOff g r, gateOff C k, m - r, 0, 1, x.length + k, d, 0, 0, .stay⟩
        (frameStack obs)
        ((∃ r', r ≤ r' ∧ r' < m ∧ g.2[r']?.elim false (sacWireVal C x) = true) ∧
          ObsTrue C obs) := by
  intro B g rem
  have hlenY := sacInput_gates_length_le x C
  have hsize_le : C.size ≤ (sacInput x C).length := sacInput_size_le
  have hgo_le : gateOff C k + 2 * (Circuit.encGate Unbounded.encOp g).length + 1 ≤
      (gatesBits C).length := gateOff_encGate_le C hk
  have hlen_g2 : g.2.length = m := (sacGate_length_snd C hk).trans (by simp [hop])
  have hm_le : m ≤ (Circuit.encGate Unbounded.encOp g).length := by
    have h1 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) g.2
    enc_len [Circuit.encGate]
  have hB_d : 4 * (sacInput x C).length + d + 20 ≤ B := by omega
  have hpot_mul : (evalPot (d - 1) obs + 1) * B ≤ evalPot d obs * B :=
    Nat.mul_le_mul_right B (evalPot_dec_lt hd0 obs)
  induction rem with
  | zero =>
    intro r hrem hr
    omega
  | succ rem ih =>
    intro r hrem hr
    have hr_c : r < g.2.length := by omega
    set w := g.2[r]'hr_c
    have hwo_r : wireOff g r ≤ (Circuit.encGate Unbounded.encOp g).length := by grind
    have hwo_succ : wireOff g (r + 1) = wireOff g r + (2 * (encNat w).length + 1) := by grind
    have hwo_m := wireOff_mono g (by omega : r + 1 ≤ m) (by omega)
    have hchild : w < x.length + C.size ∧ sacWireDepth C w < sacWireDepth C (x.length + k) :=
      sacWireDepth_child_lt C hk hr_c
    have hpickRun := detRun_readGateWire_mode1 (C := C) hk hr_c hB_d (frameStack obs)
    have hpickSpec := (SacEvalSpec.of_detRun hpickRun (hih w (d - 1) obs .stay
      (evalPot_dec_lt hd0 obs) hchild.1 (by omega) (by omega) hobs)).mono (by omega :
      2 * (encNat w).length + 1 + (evalPot (d - 1) obs + 1) * B ≤
        2 * (wireOff g m - wireOff g r) + 1 + evalPot d obs * B)
    have hbd9 : SacBounded B
        ⟨9, x.length, wireOff g r, gateOff C k, m - r, 0, 1, x.length + k, d, 0, 0, .stay⟩ :=
      sacBounded_mk
    have hne0 : m - r ≠ 0 := by omega
    have hstep (b : Bool) := sacEval_step_phase9 (sacInput x C) x.length (wireOff g r) (gateOff C k)
      (m - r) (x.length + k) d hne0 (frameStack obs) b
    cases rem with
    | zero =>
      have hbr := (SacEvalSpec.branch hbd9 rfl rfl
        (by simpa only [hrem, true_or, ↓reduceIte] using hstep false) rfl hpickSpec
        (by simpa only [or_true, ↓reduceIte] using hstep true) rfl hpickSpec).mono
        (T' := 2 * (wireOff g m - wireOff g r) + 2 + evalPot d obs * B) (by omega)
      refine ⟨hbr.haltsIn, hbr.accept_pos_iff.trans ?_, hbr.bounded⟩
      simp only [or_self]
      exact ⟨fun ⟨hwT, ho⟩ =>
          ⟨⟨r, le_rfl, hr,
            by simpa only [List.getElem?_eq_getElem hr_c, Option.elim_some] using hwT⟩, ho⟩,
        fun ⟨⟨r', hge, hlt, hr'T⟩, ho⟩ => by
          obtain rfl : r' = r := by omega
          exact ⟨by simpa only [List.getElem?_eq_getElem hr_c, Option.elim_some] using hr'T, ho⟩⟩
    | succ rem' =>
      have hne1 : m - r ≠ 1 := by omega
      have hskip := detRun_orSkipWire (C := C) hk hr_c (rem := m - r)
        (by
          change m - r ≤ g.2.length
          omega)
        (sacInput_wire_le hk) hB_d (frameStack obs)
      rw [show m - r - 1 = m - (r + 1) by omega] at hskip
      have hskipSpec := (SacEvalSpec.of_detRun hskip (ih (r + 1) (by omega) (by omega))).mono
        (T' := 2 * (wireOff g m - wireOff g r) + 1 + evalPot d obs * B) (by
          change (encNat w).length + 1 +
              (2 * (wireOff g m - wireOff g (r + 1)) + 2 + evalPot d obs * B) ≤
            2 * (wireOff g m - wireOff g r) + 1 + evalPot d obs * B
          omega)
      have hbr := (SacEvalSpec.branch hbd9 rfl rfl
        (by simpa only [hne1, Bool.false_eq_true, or_self, ↓reduceIte] using hstep false)
        rfl hskipSpec
        (by simpa only [or_true, ↓reduceIte] using hstep true) rfl hpickSpec).mono
        (T' := 2 * (wireOff g m - wireOff g r) + 2 + evalPot d obs * B) (by omega)
      refine ⟨hbr.haltsIn, hbr.accept_pos_iff.trans ?_, hbr.bounded⟩
      constructor
      · rintro (⟨⟨r', hge, hlt, hr'T⟩, ho⟩ | ⟨hwT, ho⟩)
        · exact ⟨⟨r', by omega, hlt, hr'T⟩, ho⟩
        · exact ⟨⟨r, le_rfl, hr,
            by simpa only [List.getElem?_eq_getElem hr_c, Option.elim_some] using hwT⟩, ho⟩
      · rintro ⟨⟨r', hge, hlt, hr'T⟩, ho⟩
        rcases eq_or_lt_of_le hge with rfl | hlt'
        · exact Or.inr
            ⟨by simpa only [List.getElem?_eq_getElem hr_c, Option.elim_some] using hr'T, ho⟩
        · exact Or.inl ⟨⟨r', hlt', hlt, hr'T⟩, ho⟩

/-- Verify a `.not` gate after reaching phase 5 at the end of its opcode. -/
private theorem sacEval_spec_not {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    (hnnf : C.IsSemiUnboundedNNF) {D₀ k d Lseek : ℕ} {obs : List (ℕ × ℕ)}
    {op : AuxPDA.StackOp BitStackSym} (hk : k < C.size)
    (hpre : GatePre C D₀ k d Lseek obs op hk)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .not) (hih : SacEvalIH C D₀ d obs) :
    let B := 4 * (sacInput x C).length + 2 * D₀ + 20
    SacEvalSpec (sacInput x C) B ((evalPot d obs + 1) * B)
      (sacEvalState x.length (x.length + k) d op) (frameStack obs)
      (sacWireVal C x (x.length + k) = true ∧ ObsTrue C obs) := by
  have hstep56 := detRun_phase5_read hpre (Or.inl ⟨hop, rfl⟩)
  obtain ⟨hlenY, hsize_le, hgo_le, _⟩ := hpre.bounds
  obtain ⟨hd, _, _, hobs, hLseek, hrunPre⟩ := hpre
  intro B
  set g := C.code.1[k]'(C.length_code_fst ▸ hk)
  obtain ⟨_, hr0_c, hwi_lt⟩ := isSemiUnboundedNNF_not_child_lt hnnf hk hop
  set wi := g.2[0]'hr0_c
  have htoNat : g.1.toNat = 0 := by simp [hop, Unbounded.Op.toNat]
  have hLr_le : 2 * (encNat wi).length + 1 ≤ (Circuit.encGate Unbounded.encOp g).length :=
    two_mul_encNat_child_le_encGate g hr0_c
  have hread := detRun_readGateWire (C := C) hk hr0_c (mode := 0) (rd := d) (B := B) (by decide)
    (sacInput_wire_le hk) (by omega) (frameStack obs)
  have hstep68 : DetRun (sacInput x C) B 1
      ⟨6, x.length, wireOff g 0 + 2 * (encNat wi).length, gateOff C k, 0, wi,
        2 ^ (encNat wi).length, x.length + k, d, 0, 0, .stay⟩ (frameStack obs)
      ⟨8, x.length, 0, 0, 0, 0, 1, wi, d, 0, 0, .stay⟩ (frameStack obs) :=
    DetRun.single (by
      have hpow := (sacReadBits_bounds wi (encNat wi).length le_rfl).2
      have hwo1 : wireOff g 1 = wireOff g 0 + (2 * (encNat wi).length + 1) := by grind
      have hwo2 : wireOff g 1 ≤ (Circuit.encGate Unbounded.encOp g).length := by grind
      exact sacBounded_mk) sacBounded_mk rfl rfl (by
        rw [sacEval_step_phase6 hk hr0_c]
        rfl) rfl
  have hpre8 := ((hrunPre.trans hstep56).trans hread).trans hstep68
  have hwi_y : (sacInput x C)[2 * wi + 1]? = some x[wi] := by grind
  have hval_not : sacWireVal C x (x.length + k) = !x[wi] := by
    rw [sacWireVal_gate_not hk hop (List.getElem?_eq_getElem hr0_c), sacWireVal_input hwi_lt]
  cases hbx : x[wi]
  · rw [hbx] at hwi_y
    have hstep8p : DetRun (sacInput x C) B 1
        ⟨8, x.length, 0, 0, 0, 0, 1, wi, d, 0, 0, .stay⟩ (frameStack obs)
        ⟨13, x.length, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay⟩ (frameStack obs) :=
      DetRun.single sacBounded_mk sacBounded_mk rfl rfl (by
        rw [sacEval_stepState_of_lt (by simp), sacEvalQuery_of_lt (by simp)]
        simp [sacPhaseQuery, hwi_y, sacPhaseStep, hwi_lt, sacPop]) rfl
    have hfull := (SacEvalSpec.of_detRun (hpre8.trans hstep8p)
      (sacEval_spec_pop (C := C) (D₀ := D₀) (d := d) hobs hih)).mono
      (T' := (evalPot d obs + 1) * B) (by
        have hle : 1 + Lseek + g.1.toNat + 1 + 2 * (encNat wi).length + 1 + 1 +
            (2 * (sacInput x C).length + D₀ + 4) ≤ B := by omega
        change 1 + Lseek + g.1.toNat + 1 + 2 * (encNat wi).length + 1 + 1 +
            (2 * (sacInput x C).length + D₀ + 4 + evalPot d obs * B) ≤
          (evalPot d obs + 1) * B
        nlinarith)
    exact ⟨hfull.haltsIn, hfull.accept_pos_iff.trans (by simp [hval_not, hbx]), hfull.bounded⟩
  · rw [hbx] at hwi_y
    have hstep8h : DetRun (sacInput x C) B 1
        ⟨8, x.length, 0, 0, 0, 0, 1, wi, d, 0, 0, .stay⟩ (frameStack obs)
        (sacHalt ⟨8, x.length, 0, 0, 0, 0, 1, wi, d, 0, 0, .stay⟩ false) (frameStack obs) :=
      DetRun.single sacBounded_mk (sacBounded_sacHalt sacBounded_mk) rfl rfl (by
        rw [sacEval_stepState_of_lt (by simp), sacEvalQuery_of_lt (by simp)]
        simp [sacPhaseQuery, hwi_y, sacPhaseStep, hwi_lt]) rfl
    refine (SacEvalSpec.of_detRun (hpre8.trans hstep8h)
      (SacEvalSpec.halt (T := 0) rfl (sacBounded_sacHalt sacBounded_mk)
        (by simp [hval_not, hbx, sacHalt, sacEvalMachine]))).mono (by
      have hle : 1 + Lseek + g.1.toNat + 1 + 2 * (encNat wi).length + 1 + 1 ≤ B := by omega
      change 1 + Lseek + g.1.toNat + 1 + 2 * (encNat wi).length + 1 + 1 + 0 ≤
        (evalPot d obs + 1) * B
      nlinarith)

/-- Verify a fan-in-2 `.and 2` gate by reading both children, pushing `(w1, d - 1)` onto the
stack, and recursing on `(w0, d - 1)`. -/
private theorem sacEval_spec_and2 {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {D₀ k d Lseek : ℕ} {obs : List (ℕ × ℕ)} {op : AuxPDA.StackOp BitStackSym} (hk : k < C.size)
    (hpre : GatePre C D₀ k d Lseek obs op hk)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .and 2) (hih : SacEvalIH C D₀ d obs) :
    let B := 4 * (sacInput x C).length + 2 * D₀ + 20
    SacEvalSpec (sacInput x C) B ((evalPot d obs + 1) * B)
      (sacEvalState x.length (x.length + k) d op) (frameStack obs)
      (sacWireVal C x (x.length + k) = true ∧ ObsTrue C obs) := by
  have hstep56 := detRun_phase5_read hpre (Or.inr (Or.inr ⟨hop, rfl⟩))
  obtain ⟨hlenY, hsize_le, hgo_le, _⟩ := hpre.bounds
  obtain ⟨hd, hd0, hdep, hobs, hLseek, hrunPre⟩ := hpre
  intro B
  set g := C.code.1[k]'(C.length_code_fst ▸ hk)
  have hlen2 : g.2.length = 2 := by rw [sacGate_length_snd C hk, hop]
  have htoNat : g.1.toNat = 5 := by simp [hop, Unbounded.Op.toNat]
  have hr0_c : 0 < g.2.length := by omega
  have hr1_c : 1 < g.2.length := by omega
  set w0 := g.2[0]'hr0_c
  set w1 := g.2[1]'hr1_c
  have hchild0 : w0 < x.length + C.size ∧ sacWireDepth C w0 < sacWireDepth C (x.length + k) :=
    sacWireDepth_child_lt C hk hr0_c
  have hchild1 : w1 < x.length + C.size ∧ sacWireDepth C w1 < sacWireDepth C (x.length + k) :=
    sacWireDepth_child_lt C hk hr1_c
  have hwo1 : wireOff g 1 = wireOff g 0 + (2 * (encNat w0).length + 1) := by grind
  have hwo2 : wireOff g 2 = wireOff g 1 + (2 * (encNat w1).length + 1) := by grind
  have hwo_le : wireOff g 2 ≤ (Circuit.encGate Unbounded.encOp g).length := by grind
  have hB_rd : 4 * (sacInput x C).length + d + 20 ≤ B := by omega
  have hr0 := detRun_readGateWire (C := C) hk hr0_c (mode := 2) (by decide)
    (sacInput_wire_le hk) hB_rd (frameStack obs)
  have hstep6m2 : DetRun (sacInput x C) B 1
      ⟨6, x.length, wireOff g 0 + 2 * (encNat w0).length, gateOff C k, 2, w0,
        2 ^ (encNat w0).length, x.length + k, d, 0, 0, .stay⟩ (frameStack obs)
      ⟨6, x.length, wireOff g 1, gateOff C k, 3, 0, 1, w0, d, 0, 0, .stay⟩ (frameStack obs) :=
    DetRun.single (by
      have hpow := (sacReadBits_bounds w0 (encNat w0).length le_rfl).2
      exact sacBounded_mk) sacBounded_mk rfl rfl (by
        rw [sacEval_step_phase6 hk hr0_c]
        simp [sacPhaseStep, g, w0, wireOff_succ _ hr0_c, Nat.add_assoc]) rfl
  have hr1 := detRun_readGateWire (C := C) hk hr1_c (mode := 3) (by decide)
    (cw := w0) (by omega) hB_rd (frameStack obs)
  have hstep6m3 : DetRun (sacInput x C) B 1
      ⟨6, x.length, wireOff g 1 + 2 * (encNat w1).length, gateOff C k, 3, w1,
        2 ^ (encNat w1).length, w0, d, 0, 0, .stay⟩ (frameStack obs)
      ⟨11, x.length, 0, 0, 0, 0, 1, w0, d - 1, w1, d - 1, .push none⟩ (none :: frameStack obs) :=
    DetRun.single (by
      have hpow := (sacReadBits_bounds w1 (encNat w1).length le_rfl).2
      exact sacBounded_mk) sacBounded_mk rfl rfl (by
        rw [sacEval_step_phase6 hk hr1_c]
        rfl) rfl
  have hpd := detRun_pushDepth (sacInput x C) x.length w0 (d - 1) w1 B
    ⟨by omega, by omega, by omega, by omega, by omega⟩
    (d - 1) (none :: frameStack obs) (by omega) (.push none)
  have hpw := detRun_pushWire (sacInput x C) x.length w0 (d - 1) B
    ⟨by omega, by omega, by omega, by omega⟩
    w1 (none :: natStackBits (d - 1) ++ none :: frameStack obs) (by omega) (.push none)
  have hobs1 : ObsOk C D₀ ((w1, d - 1) :: obs) := fun o ho => by
    rcases List.mem_cons.mp ho with rfl | hm
    · exact ⟨hchild1.1, by omega, by
        dsimp only
        omega⟩
    · exact hobs o hm
  have hnext := hih w0 (d - 1) ((w1, d - 1) :: obs) .stay (evalPot_split_lt hd0 w1 obs)
    hchild0.1 (by omega) (by omega) hobs1
  have hrun := (((((hrunPre.trans hstep56).trans hr0).trans hstep6m2).trans hr1).trans
    hstep6m3).trans (hpd.trans hpw)
  rw [show natStackBits w1 ++ (none :: natStackBits (d - 1) ++ none :: frameStack obs) =
      frameStack ((w1, d - 1) :: obs) by
    simp only [frameStack, List.append_assoc, List.cons_append, List.nil_append]] at hrun
  have hsz_w1 := Nat.size_le_self w1
  have hsz_d1 := Nat.size_le_self (d - 1)
  have hmul : (evalPot (d - 1) ((w1, d - 1) :: obs) + 1) * B ≤ evalPot d obs * B :=
    Nat.mul_le_mul_right B (evalPot_split_lt hd0 w1 obs)
  have hfull := (SacEvalSpec.of_detRun hrun hnext).mono (T' := (evalPot d obs + 1) * B) (by
    have hle : 1 + Lseek + g.1.toNat + 1 + 2 * (encNat w0).length + 1 +
        2 * (encNat w1).length + 1 + (Nat.size (d - 1) + 1 + (Nat.size w1 + 1)) ≤ B := by omega
    change 1 + Lseek + g.1.toNat + 1 + 2 * (encNat w0).length + 1 +
        2 * (encNat w1).length + 1 + (Nat.size (d - 1) + 1 + (Nat.size w1 + 1)) +
        (evalPot (d - 1) ((w1, d - 1) :: obs) + 1) * B ≤
      (evalPot d obs + 1) * B
    nlinarith)
  refine ⟨hfull.haltsIn, hfull.accept_pos_iff.trans ?_, hfull.bounded⟩
  rw [sacWireVal_gate_and hk hop]
  constructor
  · rintro ⟨hw0, hall⟩
    refine ⟨fun r hr => ?_, fun o ho => hall o (by simp [ho])⟩
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · simpa only [g, List.getElem?_eq_getElem hr0_c, Option.elim_some] using hw0
    · simpa only [g, List.getElem?_eq_getElem hr1_c, Option.elim_some] using
        hall (w1, d - 1) (by simp)
  · rintro ⟨hall, ho⟩
    refine ⟨by
      simpa only [g, List.getElem?_eq_getElem hr0_c, Option.elim_some] using hall 0 (by omega),
      fun o hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm'
    · simpa only [g, List.getElem?_eq_getElem hr1_c, Option.elim_some] using hall 1 (by omega)
    · exact ho o hm'

/-- Verify an `.and m` gate (`m ≤ 2` by `IsSemiUnboundedNNF`). -/
private theorem sacEval_spec_and {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    (hnnf : C.IsSemiUnboundedNNF) {D₀ k m d Lseek : ℕ} {obs : List (ℕ × ℕ)}
    {op : AuxPDA.StackOp BitStackSym} (hk : k < C.size)
    (hpre : GatePre C D₀ k d Lseek obs op hk)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .and m) (hih : SacEvalIH C D₀ d obs) :
    let B := 4 * (sacInput x C).length + 2 * D₀ + 20
    SacEvalSpec (sacInput x C) B ((evalPot d obs + 1) * B)
      (sacEvalState x.length (x.length + k) d op) (frameStack obs)
      (sacWireVal C x (x.length + k) = true ∧ ObsTrue C obs) := by
  obtain ⟨hlenY, hsize_le, hgo_le, _⟩ := hpre.bounds
  intro B
  set g := C.code.1[k]'(C.length_code_fst ▸ hk)
  have hm_le2 := isSemiUnboundedNNF_and_le_two hnnf hk hop
  have hlen_m : g.2.length = m := by rw [sacGate_length_snd C hk, hop]
  have htoNat : g.1.toNat = 2 * m + 1 := by simp [hop, Unbounded.Op.toNat]
  match m, hm_le2, hlen_m, htoNat, hop with
  | 0, _, _, htoNat, hop =>
    obtain ⟨hd, _, _, hobs, hLseek, hrunPre⟩ := hpre
    have hstep5p : DetRun (sacInput x C) B 1
        ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0, .stay⟩
        (frameStack obs)
        ⟨13, x.length, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay⟩ (frameStack obs) :=
      DetRun.single sacBounded_mk sacBounded_mk rfl rfl (by
        rw [sacEval_stepState_of_lt (by simp), sacEvalQuery_of_lt (by simp)]
        have hof_y : (sacInput x C)[sacGateBit x.length (gateOff C k) (2 * g.1.toNat)]? =
            some false := sacInput_opFalse (x := x) hk
        simp only [sacPhaseQuery, hof_y]
        simp [sacPhaseStep, htoNat, sacPop]) rfl
    have hfull := (SacEvalSpec.of_detRun (hrunPre.trans hstep5p)
      (sacEval_spec_pop (C := C) (D₀ := D₀) (d := d) hobs hih)).mono
      (T' := (evalPot d obs + 1) * B) (by
        have hle : 1 + Lseek + g.1.toNat + 1 + (2 * (sacInput x C).length + D₀ + 4) ≤ B := by omega
        change 1 + Lseek + g.1.toNat + 1 +
            (2 * (sacInput x C).length + D₀ + 4 + evalPot d obs * B) ≤
          (evalPot d obs + 1) * B
        nlinarith)
    have hvalT : sacWireVal C x (x.length + k) = true :=
      (sacWireVal_gate_and hk hop).mpr fun r hr => by omega
    exact ⟨hfull.haltsIn, hfull.accept_pos_iff.trans (by simp [hvalT]), hfull.bounded⟩
  | 1, _, hlen1, htoNat, hop =>
    have hstep56 := detRun_phase5_read hpre (Or.inr (Or.inl ⟨hop, rfl⟩))
    obtain ⟨hd, hd0, hdep, hobs, hLseek, hrunPre⟩ := hpre
    have hr0_c : 0 < g.2.length := by omega
    set w0 := g.2[0]'hr0_c
    have hchild0 : w0 < x.length + C.size ∧ sacWireDepth C w0 < sacWireDepth C (x.length + k) :=
      sacWireDepth_child_lt C hk hr0_c
    have hLr_le : 2 * (encNat w0).length + 1 ≤ (Circuit.encGate Unbounded.encOp g).length :=
      two_mul_encNat_child_le_encGate g hr0_c
    have hread1 := detRun_readGateWire_mode1 (C := C) hk hr0_c (rd := d) (B := B)
      (by omega) (frameStack obs)
    have hnext := hih w0 (d - 1) obs .stay (evalPot_dec_lt hd0 obs) hchild0.1 (by omega)
      (by omega) hobs
    have hmul : (evalPot (d - 1) obs + 1) * B ≤ evalPot d obs * B :=
      Nat.mul_le_mul_right B (evalPot_dec_lt hd0 obs)
    have hfull := (SacEvalSpec.of_detRun ((hrunPre.trans hstep56).trans hread1) hnext).mono
      (T' := (evalPot d obs + 1) * B) (by
        have hle : 1 + Lseek + g.1.toNat + 1 + (2 * (encNat w0).length + 1) ≤ B := by omega
        change 1 + Lseek + g.1.toNat + 1 + (2 * (encNat w0).length + 1) +
            (evalPot (d - 1) obs + 1) * B ≤
          (evalPot d obs + 1) * B
        nlinarith)
    refine ⟨hfull.haltsIn, hfull.accept_pos_iff.trans ?_, hfull.bounded⟩
    rw [sacWireVal_gate_and hk hop]
    exact ⟨fun ⟨hw0, ho⟩ => ⟨fun r hr => by
      obtain rfl : r = 0 := by omega
      simpa only [g, List.getElem?_eq_getElem hr0_c, Option.elim_some] using hw0, ho⟩,
      fun ⟨hall, ho⟩ => ⟨by
        simpa only [g, List.getElem?_eq_getElem hr0_c, Option.elim_some] using hall 0 (by omega),
        ho⟩⟩
  | 2, _, _, _, hop => exact sacEval_spec_and2 hk hpre hop hih

/-- Verify an `.or m` gate via `sacEval_spec_orChoose`. -/
private theorem sacEval_spec_or {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {D₀ k m d Lseek : ℕ} {obs : List (ℕ × ℕ)} {op : AuxPDA.StackOp BitStackSym} (hk : k < C.size)
    (hpre : GatePre C D₀ k d Lseek obs op hk)
    (hop : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 = .or m) (hih : SacEvalIH C D₀ d obs) :
    let B := 4 * (sacInput x C).length + 2 * D₀ + 20
    SacEvalSpec (sacInput x C) B ((evalPot d obs + 1) * B)
      (sacEvalState x.length (x.length + k) d op) (frameStack obs)
      (sacWireVal C x (x.length + k) = true ∧ ObsTrue C obs) := by
  obtain ⟨hlenY, hsize_le, hgo_le, hwo0⟩ := hpre.bounds
  obtain ⟨hd, hd0, hdep, hobs, hLseek, hrunPre⟩ := hpre
  intro B
  set g := C.code.1[k]'(C.length_code_fst ▸ hk)
  have hop_le := encOp_length_le_encGate g
  have htoNat : g.1.toNat = 2 * m + 2 := by simp [hop, Unbounded.Op.toNat]
  have hbd5 : SacBounded B
      ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0, .stay⟩ :=
    sacBounded_mk
  cases m with
  | zero =>
    have hstep5h : DetRun (sacInput x C) B 1
        ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0, .stay⟩
        (frameStack obs)
        (sacHalt ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0,
          0, .stay⟩ false) (frameStack obs) :=
      DetRun.single hbd5 (sacBounded_sacHalt hbd5) rfl rfl (by
        rw [sacEval_stepState_of_lt (by simp), sacEvalQuery_of_lt (by simp)]
        have hof_y : (sacInput x C)[sacGateBit x.length (gateOff C k) (2 * g.1.toNat)]? =
            some false := sacInput_opFalse (x := x) hk
        simp only [sacPhaseQuery, hof_y]
        simp [sacPhaseStep, htoNat]) rfl
    refine (SacEvalSpec.of_detRun (hrunPre.trans hstep5h)
      (SacEvalSpec.halt (T := 0) rfl (sacBounded_sacHalt hbd5) (by
        rw [sacWireVal_gate_or hk hop]
        simp [sacHalt, sacEvalMachine]))).mono (by
      have hle : 1 + Lseek + g.1.toNat + 1 ≤ B := by omega
      nlinarith)
  | succ m' =>
    set m := m' + 1
    have hlen_m : g.2.length = m := by rw [sacGate_length_snd C hk, hop]
    have hwo_m : wireOff g m ≤ (Circuit.encGate Unbounded.encOp g).length := by grind
    have hm_le : m ≤ (Circuit.encGate Unbounded.encOp g).length := by
      have h1 := SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) g.2
      enc_len [Circuit.encGate]
    have hstep59 : DetRun (sacInput x C) B 1
        ⟨5, x.length, 2 * g.1.toNat, gateOff C k, g.1.toNat, 0, 1, x.length + k, d, 0, 0, .stay⟩
        (frameStack obs)
        ⟨9, x.length, wireOff g 0, gateOff C k, m - 0, 0, 1, x.length + k, d, 0, 0, .stay⟩
        (frameStack obs) :=
      DetRun.single hbd5 sacBounded_mk rfl rfl
        (sacEval_step_phase5_or hk hop (Nat.succ_pos m') _ false) rfl
    have hor := sacEval_spec_orChoose hk hop hd hd0 hdep hobs hih m 0 (Nat.sub_zero m)
      (Nat.succ_pos m')
    have hfull := (SacEvalSpec.of_detRun (hrunPre.trans hstep59) hor).mono
      (T' := (evalPot d obs + 1) * B) (by
        have hle : 1 + Lseek + g.1.toNat + 1 + (2 * (wireOff g m - wireOff g 0) + 2) ≤ B := by omega
        change 1 + Lseek + g.1.toNat + 1 +
            (2 * (wireOff g m - wireOff g 0) + 2 + evalPot d obs * B) ≤
          (evalPot d obs + 1) * B
        nlinarith)
    refine ⟨hfull.haltsIn, hfull.accept_pos_iff.trans ?_, hfull.bounded⟩
    rw [sacWireVal_gate_or hk hop]
    simp

/-- Unified strong induction on `evalPot d obs`: establishes halting, exact acceptance positivity,
and uniform register bounds `SacBounded B` from any valid obligation configuration. -/
private theorem sacEval_spec {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    (hnnf : C.IsSemiUnboundedNNF) {D₀ : ℕ} :
    let B := 4 * (sacInput x C).length + 2 * D₀ + 20
    ∀ (pot w d : ℕ) (obs : List (ℕ × ℕ)) (op : AuxPDA.StackOp BitStackSym),
      evalPot d obs = pot → w < x.length + C.size → d ≤ D₀ → sacWireDepth C w ≤ d →
      ObsOk C D₀ obs →
      SacEvalSpec (sacInput x C) B ((pot + 1) * B) (sacEvalState x.length w d op) (frameStack obs)
        (sacWireVal C x w = true ∧ ObsTrue C obs) := by
  intro B pot
  induction pot using Nat.strong_induction_on with
  | ind pot ih =>
    intro w d obs op hpot hw hd hdep hobs
    have hlenY := sacInput_gates_length_le x C
    have hsize_le : C.size ≤ (sacInput x C).length := sacInput_size_le
    have hbd3 : SacBounded B (sacEvalState x.length w d op) := sacBounded_mk
    have hih : SacEvalIH C D₀ d obs :=
      fun w' d' obs' op' hlt => ih (evalPot d' obs') (hpot ▸ hlt) w' d' obs' op' rfl
    by_cases hwin : w < x.length
    · have hbit_y : (sacInput x C)[2 * w + 1]? = some x[w] := by grind
      cases hbit : x[w]
      · rw [hbit] at hbit_y
        have hstep : DetRun (sacInput x C) B 1 (sacEvalState x.length w d op) (frameStack obs)
            (sacHalt (sacEvalState x.length w d op) false) (frameStack obs) :=
          DetRun.single hbd3 (sacBounded_sacHalt hbd3) rfl rfl (by
            rw [sacEval_stepState_of_lt (by simp [sacEvalState]),
              sacEvalQuery_of_lt (by simp [sacEvalState])]
            simp [sacEvalState, sacPhaseQuery, hbit_y, sacPhaseStep, hwin]) rfl
        refine (SacEvalSpec.of_detRun hstep
          (SacEvalSpec.halt (T := 0) rfl (sacBounded_sacHalt hbd3) (by
            simp [sacWireVal_input hwin, hbit, sacHalt, sacEvalMachine]))).mono (by
          have hB_le : B ≤ (pot + 1) * B := Nat.le_mul_of_pos_left B (Nat.succ_pos pot)
          omega)
      · rw [hbit] at hbit_y
        have hstep : DetRun (sacInput x C) B 1 (sacEvalState x.length w d op) (frameStack obs)
            ⟨13, x.length, 0, 0, 0, 0, 1, 0, 0, 0, 0, .stay⟩ (frameStack obs) :=
          DetRun.single hbd3 sacBounded_mk rfl rfl (by
            rw [sacEval_stepState_of_lt (by simp [sacEvalState]),
              sacEvalQuery_of_lt (by simp [sacEvalState])]
            simp [sacEvalState, sacPhaseQuery, hbit_y, sacPhaseStep, hwin, sacPop]) rfl
        have hpop := sacEval_spec_pop (C := C) (D₀ := D₀) (d := d) hobs hih
        have hfull := (SacEvalSpec.of_detRun hstep hpop).mono (T' := (pot + 1) * B) (by
          change 1 + (2 * (sacInput x C).length + D₀ + 4 + evalPot d obs * B) ≤ (pot + 1) * B
          rw [hpot]
          have hle : 1 + (2 * (sacInput x C).length + D₀ + 4) ≤ B := by omega
          nlinarith)
        exact ⟨hfull.haltsIn, hfull.accept_pos_iff.trans (by simp [sacWireVal_input hwin, hbit]),
          hfull.bounded⟩
    · set k := w - x.length
      have hk : k < C.size := by omega
      have hwk : w = x.length + k := by omega
      have hd0 : d ≠ 0 := by
        have := sacWireDepth_gate_pos C hk
        rw [← hwk] at this
        omega
      have hstep34 : DetRun (sacInput x C) B 1 (sacEvalState x.length (x.length + k) d op)
          (frameStack obs) ⟨4, x.length, 0, 0, 0, 0, 1, x.length + k, d, 0, 0, .stay⟩
          (frameStack obs) :=
        DetRun.single (hwk ▸ hbd3) sacBounded_mk rfl rfl (by
          rw [sacEval_stepState_of_lt (by simp [sacEvalState])]
          simp [sacEvalState, sacPhaseStep, hd0]) rfl
      obtain ⟨Lseek, hLseek, hseek⟩ :=
        detRun_seekGate (C := C) (rd := d) (B := B) hk (by omega) (frameStack obs)
      have hop := detRun_readOp (C := C) (rd := d) (B := B) hk (by omega) (frameStack obs)
      have hpre : GatePre C D₀ k d Lseek obs op hk :=
        ⟨hd, hd0, hwk ▸ hdep, hobs, hLseek, (hstep34.trans hseek).trans hop⟩
      rw [hwk, ← hpot]
      cases hopG : (C.code.1[k]'(C.length_code_fst ▸ hk)).1 with
      | not => exact sacEval_spec_not hnnf hk hpre hopG hih
      | and m => exact sacEval_spec_and hnnf hk hpre hopG hih
      | or m => exact sacEval_spec_or hk hpre hopG hih

/-! ### 2. Polynomial bounds and end-to-end evaluator theorem -/

/-- Polynomial bounds for the register cap `B`, the depth cap `D₀`, and the potential factor
`2 ^ (D₀ + 1) + 2`. -/
public theorem sacEval_poly_bounds {C : ∀ n, Circuit Unbounded.signature n 1} {c : ℕ}
    (hylen : PolyBounded List.length fun x : List Bool => (sacInput x (C x.length)).length) :
    let D₀ (x : List Bool) := c * (Nat.size x.length + 1)
    let B (x : List Bool) := 4 * (sacInput x (C x.length)).length + 2 * D₀ x + 20
    (∀ x, (C x.length).depth ≤ c * (Nat.log 2 x.length + 1) → (C x.length).depth ≤ D₀ x) ∧
    PolyBounded List.length B ∧
    PolyBounded List.length (fun x => 2 ^ (D₀ x + 1) + 2) := by
  intro D₀ B
  have hsz_le (x : List Bool) : Nat.size x.length ≤ Nat.log2 x.length + 1 := by
    rw [Nat.log2_eq_log_two]
    exact Nat.size_le_log_two_add_one x.length
  have hpow_log2 (x : List Bool) : 2 ^ Nat.log2 x.length ≤ x.length + 1 := by
    rw [Nat.log2_eq_log_two]
    cases h : x.length with
    | zero => simp
    | succ m => exact (Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)).trans (Nat.le_succ _)
  refine ⟨fun x hd =>
    hd.trans (Nat.mul_le_mul_left c
      (Nat.add_le_add_right (Nat.log2_eq_log_two ▸ Nat.log2_le_size x.length) 1)),
    by growth_poly [hsz_le], by growth_poly [hsz_le, hpow_log2]⟩

/-- End-to-end `SacEvalSpec` from `sacEvalStart c x` on `sacInput x C`. -/
public theorem sacEval_full_spec {x : List Bool} {C : Circuit Unbounded.signature x.length 1}
    {c : ℕ} (hnnf : C.IsSemiUnboundedNNF) (hdep : C.depth ≤ c * (Nat.size x.length + 1)) :
    let D₀ := c * (Nat.size x.length + 1)
    let B := 4 * (sacInput x C).length + 2 * D₀ + 20
    SacEvalSpec (sacInput x C) B ((2 ^ (D₀ + 1) + 2) * B) (sacEvalStart c x) []
      (sacWireVal C x (C.outputs 0).toNat = true) := by
  intro D₀ B
  have hB_rd : 4 * (sacInput x C).length + D₀ + 20 ≤ B := by omega
  have hstart := (detRun_scanGatesLen (C := C) (rd := D₀) hB_rd).trans
    (detRun_readOut (C := C) (rd := D₀) hB_rd)
  have hLstart : (gatesBits C).length + 1 + (2 * (encNat (C.outputs 0).toNat).length + 1) ≤ B := by
    have hlenY : 4 * x.length + 2 + 2 * (gatesBits C).length + 1 +
        2 * (encNat (C.outputs 0).toNat).length + 1 = (sacInput x C).length := by
      enc_len [sacInput_eq, gatesBits]
    omega
  have heval := sacEval_spec hnnf (D₀ := D₀) (evalPot D₀ []) (C.outputs 0).toNat D₀ [] .stay rfl
    (Wire.toNat_lt _) le_rfl ((sacWireDepth_output_le _).trans hdep) (by simp [ObsOk])
  have hev : evalPot D₀ [] + 1 ≤ 2 ^ (D₀ + 1) + 1 := by
    have hpos : 1 ≤ 2 ^ (D₀ + 1) := Nat.one_le_two_pow
    simp only [evalPot, stackPot, Nat.add_zero]
    omega
  have hfull := (SacEvalSpec.of_detRun hstart heval).mono (T' := (2 ^ (D₀ + 1) + 2) * B) (by
    change (gatesBits C).length + 1 + (2 * (encNat (C.outputs 0).toNat).length + 1) +
        (evalPot D₀ [] + 1) * B ≤ (2 ^ (D₀ + 1) + 2) * B
    have hmul : (evalPot D₀ [] + 1) * B + B ≤ (2 ^ (D₀ + 1) + 2) * B := by
      calc (evalPot D₀ [] + 1) * B + B = (evalPot D₀ [] + 1 + 1) * B := by ring
        _ ≤ (2 ^ (D₀ + 1) + 2) * B := Nat.mul_le_mul_right B (by omega)
    omega)
  exact ⟨hfull.haltsIn, hfull.accept_pos_iff.trans (by simp [ObsTrue]), hfull.bounded⟩

end Cslib.Circuits.Boolean.VenkateswaranSAC1
