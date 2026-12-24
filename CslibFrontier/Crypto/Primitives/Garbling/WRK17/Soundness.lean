/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.WRK17.Protocol

/-!
# WRK '17 Correctness and Information-Theoretic Online Output Soundness

This module proves honest evaluation correctness and the **information-theoretic online
output-soundness (correctness-with-abort) step** after Wang, Ranellucci, and Katz
[WangRanellucciKatz2017] over any `Cslib.Circuits.Circuit HalfGates.signature n m` and any
characteristic-`2` ring `F`, in the valid-preprocessing (`Preproc.Valid`), independent-`ΔB`
(`Preproc.rekeyB`), single-message all-Evaluator-input (`x : Fin n → Bool`) model.

This is **not** the full CCS 2017 active/malicious UC two-party computation security theorem:
interactive preprocessing (`Π_Pre`), two-party Garbler-input opening, selective-failure and
input-privacy resistance against a malicious garbler, computational circular-correlation-robustness
evaluator privacy, and UC simulation are not formalized here (tracked in #13384, #5293).

## Correctness

On valid preprocessing `P.Valid` and honest active input labels `inputLabels P x`, every gate
evaluates without aborting to `(z_w, L_{w, z_w})` (`gate_honest_eval`, `evalAllWires_honest`), and
`eval C H P (garble C H P) (inputLabels P x) x = some (C.eval HalfGates.interpretation x)`
(`eval_correct`).

## Online Output Soundness (Correctness-with-Abort)

For an arbitrary malicious garbled circuit `G` and input labels `inLabels` committed independently
of Evaluator `B`'s secret global key `ΔB`, the unverified wire trace `trace` does not depend on
`ΔB` (`trace_rekeyB`). If all input mask openings are honest, either every wire of `trace` carries
its honest masked bit, or there is a first AND gate whose decrypted row flips `sA`
(`trace_honest_or_first_flipped_gate`). Consequently, any `ΔB` that makes `eval` accept a wrong
output `y ≠ C.eval HalfGates.interpretation x` is pinned to a single value `Δ₀ : F`
(`eval_maliciousGarbler_unique_deltaB`), yielding the circuit-size-independent bound `1 / |F|`
(`eval_rekeyB_maliciousGarbler_sound_le`).

## Main definitions

* `Cslib.Crypto.Garbling.WRK17.honestWireState`: honest active wire state `(v_w ⊕ λ_w, L_{w, z_w})`.
* `Cslib.Crypto.Garbling.WRK17.traceGateDec`: decrypted garbled row at gate `g` along `trace`.

## Main results

* `Cslib.Crypto.Garbling.WRK17.gate_honest_eval`,
  `Cslib.Crypto.Garbling.WRK17.eval_correct`: single-gate and full-circuit correctness.
* `Cslib.Crypto.Garbling.WRK17.trace_rekeyB`,
  `Cslib.Crypto.Garbling.WRK17.eval_rekeyB_eq_some_iff`: `ΔB`-invariance of `trace` and exact
  characterization of accepting evaluations.
* `Cslib.Crypto.Garbling.WRK17.trace_honest_or_first_flipped_gate`: first-flipped-gate dichotomy.
* `Cslib.Crypto.Garbling.WRK17.eval_maliciousGarbler_unique_deltaB`,
  `Cslib.Crypto.Garbling.WRK17.eval_rekeyB_maliciousGarbler_sound_le`: information-theoretic online
  output soundness `≤ 1 / |F|` independent of circuit size and output count.

## References

* [X. Wang, S. Ranellucci, J. Katz, *Authenticated Garbling and Efficient Maliciously Secure
  Two-Party Computation*][WangRanellucciKatz2017]
-/

@[expose] public section

namespace Cslib.Crypto.Garbling.WRK17

open Cslib.Circuits Probability
open scoped ENNReal

/-! ### Honest Evaluation Correctness -/

/-- Honest active wire state `(v_w ⊕ λ_w, L_{w, v_w ⊕ λ_w})` for wire `w` on input `x`. -/
def honestWireState {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (P : Preproc C F) (x : Fin n → Bool)
    (w : Wire n C.size) : WireState F :=
  let zw := C.program.trace HalfGates.interpretation x w ^^ (P.wireMask w).secret
  ⟨zw, label (P.L0 w) P.ΔA zw⟩

private theorem bool_xor_four (a b c d : Bool) :
    ((a ^^ c) ^^ (b ^^ d)) = ((a ^^ b) ^^ (c ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- **Single-gate honest evaluation**: on honest active masked inputs and Free-XOR labels,
`gateEval` on `garbleTable` never aborts and returns `⟨zw, L_{w, zw}⟩` for both XOR and AND
gates. -/
theorem gate_honest_eval {n m : ℕ} {F : Type*} [Ring F] [DecidableEq F] [CharP F 2]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc C F) (hP : P.Valid)
    (g : Fin C.size) (vu vv : Bool) :
    let u := HalfGates.left C g
    let v := HalfGates.right C g
    let w : Wire n C.size := .gate g
    let zu := vu ^^ (P.wireMask u).secret
    let zv := vv ^^ (P.wireMask v).secret
    let vw := HalfGates.interpretation (HalfGates.op C g) ![vu, vv]
    let zw := vw ^^ (P.wireMask w).secret
    gateEval C H P (garbleTable C H P) g
        ⟨zu, label (P.L0 u) P.ΔA zu⟩ ⟨zv, label (P.L0 v) P.ΔA zv⟩ =
      some ⟨zw, label (P.L0 w) P.ΔA zw⟩ := by
  dsimp only
  cases hop : HalfGates.op C g with
  | xor =>
    have hbit := bool_xor_four vu vv (P.wireMask (HalfGates.left C g)).secret
      (P.wireMask (HalfGates.right C g)).secret
    simp only [gateEval, hop, reduceCtorEq, ↓reduceDIte, HalfGates.interpretation,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.add_eq_xor,
      hP.xor_wireMask g hop, AuthBit.secret_xor, label_add, ← hP.xor_L0 g hop, hbit]
  | and =>
    simp only [gateEval, hop, ↓reduceDIte]
    set g' : AndGate C := ⟨g, hop⟩
    set u := HalfGates.left C g
    set v := HalfGates.right C g
    set w : Wire n C.size := .gate g
    set zu := vu ^^ (P.wireMask u).secret
    set zv := vv ^^ (P.wireMask v).secret
    set rowBit := P.andRowAuthBit g' zu zv
    have hvalid := P.andRowAuthBit_valid hP g' zu zv
    have hsec : rowBit.secret = ((vu && vv) ^^ (P.wireMask w).secret) := by
      rw [P.andRowAuthBit_secret hP g' zu zv]
      simp [zu, zv, u, v, w, g']
    have hdec :
        (H g zu zv (label (P.L0 u) P.ΔA zu) (label (P.L0 v) P.ΔA zv)).xor
          (garbleTable C H P g' zu zv) = honestAndPlain (P.L0 w) P.ΔA rowBit :=
      Row.xor_involutive _ _
    have hok : (⟨(honestAndPlain (P.L0 w) P.ΔA rowBit).bit,
        (honestAndPlain (P.L0 w) P.ΔA rowBit).mac⟩ : Opening F).verifies rowBit P.ΔB :=
      hvalid.macA_eq
    unfold evalAndGate
    dsimp only
    rw [hdec, ite_eq_left_of_eq_true _ _ (eq_true hok)]
    simp only [honestAndPlain, HalfGates.interpretation, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Bool.mul_eq_and, Option.some.injEq,
      WireState.mk.injEq]
    refine ⟨hsec, ?_⟩
    rw [hvalid.macB_eq, label, label, add_assoc, add_assoc, ← add_assoc rowBit.keyA,
      CharTwo.add_self_eq_zero, zero_add, ← add_assoc, add_assoc (P.L0 w), ← ite_xor]
    exact congrArg (fun b => P.L0 w + if b then P.ΔA else 0) hsec

/-- Honest `evalAllWires` succeeds on every wire and equals `honestWireState C P x`. -/
theorem evalAllWires_honest {n m : ℕ} {F : Type*} [Ring F] [DecidableEq F] [CharP F 2]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc C F) (hP : P.Valid) (x : Fin n → Bool) :
    evalAllWires C H P (garble C H P) (inputLabels P x) x = some (honestWireState C P x) := by
  have hfix : evalStepOpt C H P (garble C H P) (inputLabels P x) x
      (fun w => some (honestWireState C P x w)) =
      fun w => some (honestWireState C P x w) := by
    funext w
    cases w with
    | input i =>
      simp [evalStepOpt, initWire, garble, AuthBit.openA, inputLabels, honestWireState,
        AuthBit.secret, Program.trace_input]
    | gate g =>
      have hgate := gate_honest_eval C H P hP g
        (C.program.trace HalfGates.interpretation x (HalfGates.left C g))
        (C.program.trace HalfGates.interpretation x (HalfGates.right C g))
      have htr : C.program.trace HalfGates.interpretation x (.gate g) =
          HalfGates.interpretation (HalfGates.op C g)
            ![C.program.trace HalfGates.interpretation x (HalfGates.left C g),
              C.program.trace HalfGates.interpretation x (HalfGates.right C g)] := by
        rw [HalfGates.trace_gate]
        cases HalfGates.op C g <;> rfl
      simpa only [evalStepOpt, Wire.elim_gate, Option.bind_some, garble, honestWireState, htr] using
        hgate
  have hew := (isLocal_evalStepOpt C H P (garble C H P) (inputLabels P x) x).eq_of_isFixed
    (evalWires_isFixed C H P (garble C H P) (inputLabels P x) x) hfix
  simp [evalAllWires, hew]

/-- **Full-circuit correctness of WRK '17 authenticated garbling**: evaluating the honest garbled
circuit `garble C H P` on `inputLabels P x` never aborts and returns
`some (C.eval HalfGates.interpretation x)`. -/
theorem eval_correct {n m : ℕ} {F : Type*} [Ring F] [DecidableEq F] [CharP F 2]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc C F) (hP : P.Valid) (x : Fin n → Bool) :
    eval C H P (garble C H P) (inputLabels P x) x =
      some (C.eval HalfGates.interpretation x) := by
  unfold eval
  have hok : (∀ i : Fin n, ((garble C H P).inOpen i).verifies (P.wireMask (.input i)) P.ΔB) ∧
      (∀ o : Fin m, ((garble C H P).outOpen o).verifies (P.wireMask (C.outputs o)) P.ΔB) :=
    ⟨fun i => (hP.wireMask_valid (.input i)).openA_verifies,
     fun o => (hP.wireMask_valid (C.outputs o)).openA_verifies⟩
  rw [ite_eq_left_of_eq_true _ _ (eq_true hok), evalAllWires_honest C H P hP x, Option.map_some,
    Option.some.injEq]
  funext o
  simp only [honestWireState, garble, AuthBit.openA, AuthBit.secret, Bool.xor_assoc,
    Bool.xor_self, Bool.xor_false]
  rfl

/-! ### `ΔB`-Invariance of the Unverified Trace and Active Malicious-Garbler Soundness -/

/-- Decrypted garbled row `(sA', macA', rawLbl')` encountered at AND gate `g` along `trace`. -/
def traceGateDec {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc C F) (G : Garbled C F)
    (inLabels : Fin n → F) (x : Fin n → Bool) (g : AndGate C) : Row F :=
  let wu := trace C H P G inLabels x (HalfGates.left C g.val)
  let wv := trace C H P G inLabels x (HalfGates.right C g.val)
  (H g.val wu.maskedBit wv.maskedBit wu.label wv.label).xor (G.table g wu.maskedBit wv.maskedBit)

private theorem gateDet_rekeyB {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F) (P : Preproc C F)
    (table : AndGate C → Bool → Bool → Row F)
    (g : Fin C.size) (wu wv : WireState F) (ΔB' : F) :
    gateDet C H (P.rekeyB ΔB') table g wu wv = gateDet C H P table g wu wv := by
  unfold gateDet
  split_ifs with h
  · cases wu.maskedBit <;> cases wv.maskedBit <;> rfl
  · rfl

/-- The unverified trace `trace` is independent of Evaluator `B`'s secret global key `ΔB`. -/
theorem trace_rekeyB {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc C F) (G : Garbled C F)
    (inLabels : Fin n → F) (x : Fin n → Bool) (ΔB' : F) :
    trace C H (P.rekeyB ΔB') G inLabels x = trace C H P G inLabels x := by
  have h : ∀ k (w : Wire n C.size), w.toNat = k →
      trace C H (P.rekeyB ΔB') G inLabels x w = trace C H P G inLabels x w := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro w hk
      cases w with
      | input i => simp [trace_input, initWire, Preproc.rekeyB, AuthBit.rekeyB]
      | gate g =>
        rw [trace_gate, trace_gate,
          ih _ (by simpa [← hk, Wire.toNat_gate] using HalfGates.toNat_left_lt C g) _ rfl,
          ih _ (by simpa [← hk, Wire.toNat_gate] using HalfGates.toNat_right_lt C g) _ rfl,
          gateDet_rekeyB]
  exact funext fun w => h w.toNat w rfl

/-- Exact characterization of `eval` returning `some y` under re-keyed preprocessing `P.rekeyB ΔB`:
input openings, every AND gate's decrypted row along `trace`, and output openings all pass IT-MAC
verification under `ΔB`, and `y` is obtained by unmasking `trace` at `C.outputs`. -/
theorem eval_rekeyB_eq_some_iff {n m : ℕ} {F : Type*} [Ring F] [DecidableEq F] [CharP F 2]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc C F) (G : Garbled C F)
    (inLabels : Fin n → F) (x : Fin n → Bool) (ΔB : F) (y : Fin m → Bool) :
    eval C H (P.rekeyB ΔB) G inLabels x = some y ↔
      (∀ i : Fin n, (G.inOpen i).verifies ((P.wireMask (.input i)).rekeyB ΔB) ΔB) ∧
      (∀ g : AndGate C,
        let wu := trace C H P G inLabels x (HalfGates.left C g.val)
        let wv := trace C H P G inLabels x (HalfGates.right C g.val)
        let rowBit := P.andRowAuthBit g wu.maskedBit wv.maskedBit
        let dec := traceGateDec C H P G inLabels x g
        (⟨dec.bit, dec.mac⟩ : Opening F).verifies (rowBit.rekeyB ΔB) ΔB) ∧
      (∀ o : Fin m, (G.outOpen o).verifies ((P.wireMask (C.outputs o)).rekeyB ΔB) ΔB) ∧
      (∀ o : Fin m, y o = ((trace C H P G inLabels x (C.outputs o)).maskedBit ^^
        ((G.outOpen o).bit ^^ (P.wireMask (C.outputs o)).rB))) := by
  unfold eval
  constructor
  · intro h
    split_ifs at h with hio
    obtain ⟨wires, hw, hy⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hgates, rfl⟩ := (evalAllWires_eq_some_iff C H (P.rekeyB ΔB) G inLabels x wires).mp hw
    have htr := trace_rekeyB C H P G inLabels x ΔB
    refine ⟨hio.1, fun g => ?_, hio.2, fun o => ?_⟩
    · have hok := hgates g
      simp only [gateMacOk, g.property, ↓reduceDIte, htr, Preproc.andRowAuthBit_rekeyB,
        decide_eq_true_eq] at hok
      exact hok
    · rw [← hy, htr]
      rfl
  · rintro ⟨hin, hgates, hout, hy⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hin, hout⟩)]
    have htr := trace_rekeyB C H P G inLabels x ΔB
    have hw : evalAllWires C H (P.rekeyB ΔB) G inLabels x = some (trace C H P G inLabels x) := by
      rw [evalAllWires_eq_some_iff]
      refine ⟨fun g => ?_, htr.symm⟩
      simp only [gateMacOk, g.property, ↓reduceDIte, htr, Preproc.andRowAuthBit_rekeyB,
        decide_eq_true_eq]
      exact hgates g
    rw [hw, Option.map_some, Option.some.injEq]
    funext o
    exact (hy o).symm

/-- **First-flipped-gate dichotomy**: assuming no input mask opening flipped, either every wire of
`trace` carries its honest masked bit `v_w ⊕ λ_w`, or there exists a first AND gate `g` whose
inputs carry honest masked bits and whose decrypted row flips `sA`. -/
theorem trace_honest_or_first_flipped_gate {n m : ℕ} {F : Type*} [Add F] [Zero F]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc C F) (hP : P.Valid)
    (G : Garbled C F) (inLabels : Fin n → F) (x : Fin n → Bool)
    (hIn : ∀ i : Fin n, (G.inOpen i).bit = (P.wireMask (.input i)).rA) :
    (∀ w : Wire n C.size,
      (trace C H P G inLabels x w).maskedBit =
        (C.program.trace HalfGates.interpretation x w ^^ (P.wireMask w).secret)) ∨
    (∃ g : AndGate C,
      let wu := trace C H P G inLabels x (HalfGates.left C g.val)
      let wv := trace C H P G inLabels x (HalfGates.right C g.val)
      (traceGateDec C H P G inLabels x g).bit ≠
        (P.andRowAuthBit g wu.maskedBit wv.maskedBit).rA) := by
  let honest (w : Wire n C.size) : Prop :=
    (trace C H P G inLabels x w).maskedBit =
      (C.program.trace HalfGates.interpretation x w ^^ (P.wireMask w).secret)
  have hInput : ∀ i : Fin n, honest (.input i) := fun i => by
    simp only [honest, trace_input, initWire, hIn i, Program.trace_input, AuthBit.secret]
  by_cases hAll : ∀ w : Wire n C.size, honest w
  · exact Or.inl hAll
  · right
    have hBadGate : ∃ g : Fin C.size, ¬ honest (.gate g) := by
      by_contra hno
      push Not at hno
      exact hAll fun | .input i => hInput i | .gate g => hno g
    obtain ⟨g, hgn, hmin⟩ := WellFounded.has_min wellFounded_lt
      {g : Fin C.size | ¬ honest (.gate g)} hBadGate
    have hEarlier : ∀ v : Wire n C.size,
        v.toNat < (Wire.gate g : Wire n C.size).toNat → honest v := by
      intro v hv
      cases v with
      | input i => exact hInput i
      | gate j =>
        by_contra hjn
        exact hmin j hjn (by simpa [Wire.toNat_gate] using hv)
    have hL : honest (HalfGates.left C g) :=
      hEarlier _ (by simpa [Wire.toNat_gate] using HalfGates.toNat_left_lt C g)
    have hR : honest (HalfGates.right C g) :=
      hEarlier _ (by simpa [Wire.toNat_gate] using HalfGates.toNat_right_lt C g)
    cases hop : HalfGates.op C g with
    | xor =>
      exfalso
      apply hgn
      simp only [honest, trace_gate, gateDet, hop, reduceCtorEq, ↓reduceDIte, HalfGates.trace_gate,
        ↓reduceIte, Bool.add_eq_xor, hP.xor_wireMask g hop, AuthBit.secret_xor, hL, hR]
      exact bool_xor_four _ _ _ _
    | and =>
      refine ⟨⟨g, hop⟩, fun hEq => hgn ?_⟩
      simp only [honest, trace_gate, gateDet, hop, ↓reduceDIte]
      change ((traceGateDec C H P G inLabels x ⟨g, hop⟩).bit ^^
          (P.andRowAuthBit ⟨g, hop⟩
            (trace C H P G inLabels x (HalfGates.left C g)).maskedBit
            (trace C H P G inLabels x (HalfGates.right C g)).maskedBit).rB) = _
      rw [hEq]
      change (P.andRowAuthBit ⟨g, hop⟩ _ _).secret = _
      rw [P.andRowAuthBit_secret hP ⟨g, hop⟩, hL, hR, HalfGates.trace_gate]
      simp [hop, Bool.mul_eq_and]

/-- **Unique-key pinning lemma**: for any malicious garbled circuit `G` and input labels `inLabels`
committed independently of `ΔB`, a single key `Δ₀ : F` bounds every `ΔB` yielding an accepted
incorrect output `y ≠ C.eval HalfGates.interpretation x`. -/
theorem eval_maliciousGarbler_unique_deltaB
    {n m : ℕ} {F : Type*} [Ring F] [DecidableEq F] [CharP F 2]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc C F) (hP : P.Valid)
    (G : Garbled C F) (inLabels : Fin n → F) (x : Fin n → Bool) :
    ∃ Δ₀ : F, ∀ ΔB : F,
      (∃ y, eval C H (P.rekeyB ΔB) G inLabels x = some y ∧
        y ≠ C.eval HalfGates.interpretation x) →
      ΔB = Δ₀ := by
  by_cases hIn : ∀ i : Fin n, (G.inOpen i).bit = (P.wireMask (.input i)).rA
  · rcases trace_honest_or_first_flipped_gate C H P hP G inLabels x hIn with
        hhon | ⟨g, hflip⟩
    · by_cases hOut : ∀ o : Fin m, (G.outOpen o).bit = (P.wireMask (C.outputs o)).rA
      · refine ⟨0, fun ΔB ⟨y, heval, hne⟩ => False.elim (hne (funext fun o => ?_))⟩
        obtain ⟨_, _, _, hy⟩ := (eval_rekeyB_eq_some_iff C H P G inLabels x ΔB y).mp heval
        rw [hy o, hhon (C.outputs o), hOut o]
        simp [AuthBit.secret, Circuit.eval]
      · push Not at hOut
        obtain ⟨o₀, ho₀⟩ := hOut
        refine ⟨(G.outOpen o₀).mac + (P.wireMask (C.outputs o₀)).macA,
          fun ΔB ⟨y, heval, _⟩ => ?_⟩
        obtain ⟨_, _, hout, _⟩ := (eval_rekeyB_eq_some_iff C H P G inLabels x ΔB y).mp heval
        exact (Opening.verifies_rekeyB_forge_iff ho₀).mp (hout o₀)
    · set wu := trace C H P G inLabels x (HalfGates.left C g.val)
      set wv := trace C H P G inLabels x (HalfGates.right C g.val)
      set rowBit := P.andRowAuthBit g wu.maskedBit wv.maskedBit
      set dec := traceGateDec C H P G inLabels x g
      refine ⟨dec.mac + rowBit.macA, fun ΔB ⟨y, heval, _⟩ => ?_⟩
      obtain ⟨_, hgates, _, _⟩ := (eval_rekeyB_eq_some_iff C H P G inLabels x ΔB y).mp heval
      exact (Opening.verifies_rekeyB_forge_iff hflip).mp (hgates g)
  · push Not at hIn
    obtain ⟨i₀, hi₀⟩ := hIn
    refine ⟨(G.inOpen i₀).mac + (P.wireMask (.input i₀)).macA, fun ΔB ⟨y, heval, _⟩ => ?_⟩
    obtain ⟨hin, _, _, _⟩ := (eval_rekeyB_eq_some_iff C H P G inLabels x ΔB y).mp heval
    exact (Opening.verifies_rekeyB_forge_iff hi₀).mp (hin i₀)

/-- **WRK '17 Information-Theoretic Online Output Soundness (correctness-with-abort step,
independent of circuit size)**: in the valid-preprocessing (`P.Valid`), independent-`ΔB`
(`P.rekeyB ΔB`), single-message all-Evaluator-input (`x : Fin n → Bool`) model after
[WangRanellucciKatz2017], for any XOR/AND circuit `C`, hash `H`, valid preprocessing `P`,
arbitrary malicious garbled circuit `G`, input labels `inLabels`, and input `x`:
`Pr_{ΔB}[∃ y, eval C H (P.rekeyB ΔB) G inLabels x = some y ∧ y ≠ C.eval x] ≤ 1 / |F|`.

This is the online output-soundness step, not the full CCS 2017 UC 2PC security theorem (it does
not formalize interactive preprocessing `Π_Pre`, two-party Garbler-input opening, selective-failure
or input-privacy resistance against a malicious garbler, computational CCR evaluator privacy, or
UC simulation; tracked in #13384, #5293). -/
theorem eval_rekeyB_maliciousGarbler_sound_le
    {n m : ℕ} {F : Type*} [Ring F] [Fintype F] [DecidableEq F] [CharP F 2]
    (C : Circuit HalfGates.signature n m) (H : Hash C.size F)
    (P : Preproc C F) (hP : P.Valid)
    (G : Garbled C F) (inLabels : Fin n → F) (x : Fin n → Bool) :
    (PMF.uniformOfFintype F).toOuterMeasure
        {ΔB : F | ∃ y, eval C H (P.rekeyB ΔB) G inLabels x = some y ∧
          y ≠ C.eval HalfGates.interpretation x} ≤
      1 / (Fintype.card F : ℝ≥0∞) := by
  obtain ⟨Δ₀, hΔ₀⟩ := eval_maliciousGarbler_unique_deltaB C H P hP G inLabels x
  calc
    (PMF.uniformOfFintype F).toOuterMeasure
        {ΔB : F | ∃ y, eval C H (P.rekeyB ΔB) G inLabels x = some y ∧
          y ≠ C.eval HalfGates.interpretation x}
      ≤ (PMF.uniformOfFintype F).toOuterMeasure {Δ₀} :=
        (PMF.uniformOfFintype F).toOuterMeasure.mono fun ΔB hΔB => hΔ₀ ΔB hΔB
    _ = 1 / (Fintype.card F : ℝ≥0∞) := by
        rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, one_div]

end Cslib.Crypto.Garbling.WRK17
