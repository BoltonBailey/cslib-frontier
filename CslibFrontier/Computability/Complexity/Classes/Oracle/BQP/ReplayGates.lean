/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BQP.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Reversible
import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Tactic.PolyTime

/-!
# Reversible wire-routing and single-bit oracle query lemmas

Shared classical gate-list lemmas used by the `BPP^A ⊆ BQP^A` replay compiler and the uniform
quantum oracle circuit for Simon's problem:

* moving a classical input block to a fresh offset, copying compiled Boolean circuit outputs into
  the prefix query register, and compiling a 1-output Boolean circuit into qubit `0`;
* commuting classical runs with disjoint single-wire updates and two-CNOT wire moves;
* evaluating a single-bit coherent `.query` on a computational basis ket whose response wire is
  initialized to `false`.

## Main definitions

* `Cslib.Quantum.moveInputCodes`: CNOT sequence moving `1 .. ℓ` to `xBase .. xBase + ℓ - 1` and
  zeroing `1 .. ℓ`.
* `Cslib.Quantum.copyQueryCodes`: CNOT sequence copying compiled Boolean outputs into `0 .. Q - 1`.
* `Cslib.Quantum.compileBoolBitCodes`: reversible evaluation of a 1-output Boolean circuit at
  offset `xBase` copying output bit `0` to qubit `0`.

## Main results

* `Cslib.Quantum.classicalRun_update_of_disjoint`: classical runs commute with untouched wire
  updates.
* `Cslib.Quantum.classicalRun_moveBit`: two-CNOT wire move between two zeroed wires.
* `Cslib.Quantum.classicalRun_moveInputCodes`: basis-state action of `moveInputCodes`.
* `Cslib.Quantum.readBit_classicalRun_copyQueryCodes`: basis-state action of `copyQueryCodes`.
* `Cslib.Quantum.mem_accepting_classicalRun_compileBoolBitCodes`: acceptance characterization of
  `compileBoolBitCodes`.
* `Cslib.Quantum.eval_query_ket_of_response_false`: basis-state action of `.query` when the
  response qubit starts at `false`.
-/

public section

namespace Cslib.Quantum

open GateCode

/-- Classical gate codes that neither target nor read wire `q` commute with updating wire `q`. -/
theorem classicalRun_update_of_disjoint {W : ℕ} {gs : List GateCode} {q : ℕ} (hq : q < W)
    (ht : ∀ g ∈ gs, target g ≠ q) (hc : ∀ g ∈ gs, q ∉ controls g)
    (Z : Fin W → Bool) (bit : Bool) :
    classicalRun gs (Function.update Z ⟨q, hq⟩ bit) =
      Function.update (classicalRun gs Z) ⟨q, hq⟩ bit := by
  let eQ : Fin 1 ↪ Fin W := ⟨fun _ => ⟨q, hq⟩, fun _ _ _ => Subsingleton.elim _ _⟩
  have hupd (X : Fin W → Bool) : Function.update X ⟨q, hq⟩ bit = glue eQ (fun _ => bit) X :=
    funext fun i => by
      by_cases hi : i = ⟨q, hq⟩
      · exact hi.symm ▸
          (Function.update_self _ _ _).trans (glue_apply_emb eQ (fun _ => bit) X 0).symm
      · exact (Function.update_of_ne hi _ _).trans (glue_of_not eQ _ X fun _ hj => hi hj.symm).symm
  rw [hupd Z, hupd (classicalRun gs Z)]
  exact classicalRun_glue eQ (fun g hg _ => (ht g hg).symm) (fun g hg _ => hc g hg) _ Z

/-- Two-CNOT wire move: when `dst` and `src` are distinct and initially `false` in `Y`,
running `[⟨false, dst, [src]⟩, ⟨false, src, [dst]⟩]` after placing `b` on `src` moves `b`
onto `dst` and restores `src` to `false`. -/
theorem classicalRun_moveBit {W dst src : ℕ} (hne : dst ≠ src) (hdst : dst < W) (hsrc : src < W)
    {Y : Fin W → Bool} (hdst0 : readBit Y dst = false) (hsrc0 : readBit Y src = false)
    (b : Bool) :
    classicalRun [⟨false, dst, [src]⟩, ⟨false, src, [dst]⟩]
      (Function.update Y ⟨src, hsrc⟩ b) =
      Function.update Y ⟨dst, hdst⟩ b := by
  refine funext_readBit fun p => ?_
  simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep, readBit_update,
    List.all_cons, List.all_nil, Bool.and_true]
  by_cases hpd : p = dst <;> by_cases hps : p = src <;>
    simp [hpd, hps, hne, hne.symm, hdst, hsrc, hdst0, hsrc0]

/-- Action of a disjoint parallel CNOT block XORing `src .. src + ℓ - 1` into
`dst .. dst + ℓ - 1`. -/
private theorem readBit_classicalRun_cnotBlock {W dst src ℓ : ℕ}
    (hdisj : src + ℓ ≤ dst ∨ dst + ℓ ≤ src) (hdst : dst + ℓ ≤ W) (Y : Fin W → Bool) (p : ℕ) :
    readBit (classicalRun ((List.range ℓ).map fun i => ⟨false, dst + i, [src + i]⟩) Y) p =
      if dst ≤ p ∧ p < dst + ℓ then
        readBit Y p ^^ readBit Y (src + (p - dst))
      else readBit Y p := by
  have h := readBit_classicalRun_cnotCopy (m := W) (k := ℓ) (fun i => dst + i) (fun i => src + i)
    (fun _ _ => by omega) (fun _ _ _ _ _ => by omega) (fun _ _ _ _ => by omega) Y
  split_ifs with hp
  · simpa only [show dst + (p - dst) = p by omega] using h.1 (p - dst) (by omega)
  · exact h.2 p fun _ _ => by omega

/-- Move input word `x` from wires `1 .. ℓ` into `xBase .. xBase + ℓ - 1` and zero `1 .. ℓ`. -/
@[expose] def moveInputCodes (xBase ℓ : ℕ) : List GateCode :=
  ((List.range ℓ).map fun i => ⟨false, xBase + i, [1 + i]⟩) ++
    ((List.range ℓ).map fun i => ⟨false, 1 + i, [xBase + i]⟩)

theorem isClassical_moveInputCodes {W xBase ℓ : ℕ} (h1 : ℓ + 1 ≤ xBase)
    (h2 : xBase + ℓ ≤ W) : IsClassical W (moveInputCodes xBase ℓ) :=
  IsClassical.append.mpr
    ⟨isClassical_cnotCopy _ _ (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega),
      isClassical_cnotCopy _ _ (fun _ _ => by omega) (fun _ _ => by omega) (fun _ _ => by omega)⟩

/-- **Moving the input block places `x` at `xBase .. xBase + ℓ - 1` and zeroes all other wires.** -/
theorem classicalRun_moveInputCodes {W xBase ℓ : ℕ} (h1 : ℓ + 1 ≤ xBase)
    (h2 : xBase + ℓ ≤ W) {x : List Bool} (hx : x.length = ℓ) (p : ℕ) :
    readBit (classicalRun (moveInputCodes xBase ℓ) (inputState W (false :: x))) p =
      if xBase ≤ p ∧ p < xBase + ℓ then x.getD (p - xBase) false else false := by
  have hX₀ (q : ℕ) : readBit (inputState W (false :: x)) q =
      if 1 ≤ q ∧ q < 1 + ℓ then x.getD (q - 1) false else false := by
    by_cases hq : q < 1 + ℓ
    · rw [readBit_inputState (by simp [hx]; omega) q]
      rcases q with _ | k <;> simp [hq]
    · rw [readBit_inputState_of_le (by simp [hx]; omega), ite_eq_right (by omega)]
  rw [moveInputCodes, classicalRun_append,
    readBit_classicalRun_cnotBlock (.inr (by omega)) (by omega)]
  simp only [readBit_classicalRun_cnotBlock (dst := xBase) (src := 1) (ℓ := ℓ) (.inl (by omega)) h2,
    hX₀]
  split_ifs <;> grind

/-- Copy `Q` output wires from a shifted compiled circuit at `xBase` into prefix wires
`0 .. Q - 1`. -/
@[expose] def copyQueryCodes (xBase z Q : ℕ) (outputs : List ℕ) : List GateCode :=
  (List.range Q).map fun j => ⟨false, j, [xBase + Reversible.outQubit z (outputs.getD j 0)]⟩

theorem isClassical_copyQueryCodes {W xBase z Q : ℕ} (outputs : List ℕ)
    (hQ : Q ≤ xBase) (hz : xBase + z < W) : IsClassical W (copyQueryCodes xBase z Q outputs) :=
  isClassical_cnotCopy _ _ (fun _ _ => by omega)
    (fun j _ => (Nat.add_le_add_left (Nat.min_le_left z (outputs.getD j 0)) xBase).trans_lt hz)
    (fun _ _ => by omega)

/-- **Copying compiled output wires XORs them into `0 .. Q - 1` and leaves higher wires intact.** -/
theorem readBit_classicalRun_copyQueryCodes {W xBase z Q : ℕ} (outputs : List ℕ)
    (hQ : Q ≤ xBase) (hz : xBase + z < W) (Y : Fin W → Bool) (p : ℕ) :
    readBit (classicalRun (copyQueryCodes xBase z Q outputs) Y) p =
      if p < Q then
        readBit Y p ^^ readBit Y (xBase + Reversible.outQubit z (outputs.getD p 0))
      else readBit Y p := by
  have h := readBit_classicalRun_cnotCopy (m := W) (k := Q) (fun j => j)
    (fun j => xBase + Reversible.outQubit z (outputs.getD j 0))
    (fun _ _ => by omega) (fun _ _ _ _ heq => heq) (fun _ _ _ _ => by omega) Y
  split_ifs with hp
  · exact h.1 p hp
  · exact h.2 p fun _ _ => by omega

/-- **Coherent `.query` action on a computational basis ket whose response wire `Q` is `false`.** -/
theorem eval_query_ket_of_response_false {Q W : ℕ} (A : Set (List Bool))
    (hqW : Q + 1 ≤ W) {Y : Fin W → Bool} (hresp : readBit Y Q = false) :
    Circuit.eval
      (OracleCircuit.toCircuit W (languageOracleTable A Q 1) [.query]) (ket Y) =
      ket (Function.update Y ⟨Q, by omega⟩
        (languageOracleBit A fun i : Fin Q => readBit Y i.val)) := by
  simp only [OracleCircuit.toCircuit, List.filterMap_cons, List.filterMap_nil,
    OracleGateCode.toPlacedGate?, hqW, ↓reduceDIte, Circuit.eval_cons, Circuit.eval_nil]
  set emb := Fin.castLEEmb hqW
  obtain ⟨⟨q, y, w⟩, rfl⟩ := (queryRegisters emb).symm.surjective Y
  have h0 : emb (Fin.natAdd Q 0) = ⟨Q, by omega⟩ := Fin.ext (by simp [emb])
  have hq_eq : (fun i : Fin Q => readBit ((queryRegisters emb).symm (q, y, w)) i.val) = q :=
    funext fun i => by
      rw [readBit_of_lt _ (by omega),
        show (⟨i.val, by omega⟩ : Fin W) = emb (Fin.castAdd 1 i) from rfl,
        queryRegisters_symm_query]
  have hy0 : y 0 = false := by
    rw [readBit_of_lt _ (by omega), ← h0, queryRegisters_symm_response] at hresp
    exact hresp
  rw [xorQuery_eval_ket]
  congr 1
  apply (queryRegisters emb).injective
  simp only [Equiv.apply_symm_apply, queryRegisters_apply, Prod.mk.injEq, hq_eq]
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun j => ?_⟩
  · rw [Function.update_of_ne (by simp [emb, Fin.ext_iff]; omega), queryRegisters_symm_query]
  · rcases Subsingleton.elim i 0 with rfl
    rw [h0, Function.update_self]
    simp [Pi.add_apply, Bool.add_eq_xor, hy0, languageOracleTable]
  · rw [Function.update_of_ne fun h' => j.property ⟨Fin.natAdd Q 0, h0.trans h'.symm⟩,
      queryRegisters_symm_workspace emb q y w j.val j.property]

/-- Reversible classical gate codes evaluating a 1-output compiled Boolean circuit at offset `xB`
and XORing its output bit `0` onto qubit `0`. -/
@[expose] def compileBoolBitCodes (inW xB : ℕ)
    (code : List (Circuits.Boolean.Op × List ℕ) × List ℕ) : List GateCode :=
  let z := inW + code.1.length
  ((Reversible.codes inW z code.1).map (GateCode.shift xB)) ++
    [⟨false, 0, [xB + Reversible.outQubit z (code.2.getD 0 0)]⟩]

theorem isClassical_compileBoolBitCodes {W inW xB : ℕ}
    (code : List (Circuits.Boolean.Op × List ℕ) × List ℕ)
    (hxB : 0 < xB) (hzW : xB + (inW + code.1.length + 1) ≤ W) :
    IsClassical W (compileBoolBitCodes inW xB code) :=
  IsClassical.append.mpr ⟨isClassical_map_shift hzW
    (Reversible.isClassical_codes le_rfl (Nat.lt_succ_self _)), fun _ hg => by
    rw [List.mem_singleton.mp hg]
    exact ⟨rfl, by simp [GateCode.WellFormed, Reversible.outQubit]; omega⟩⟩

/-- **Acceptance characterization of `compileBoolBitCodes`**: when `Y₀` vanishes below `xB > 0`
and holds `w` (padded with zeros) on `xB .. xB + inW + C.code.1.length`, running
`compileBoolBitCodes inW xB C.code` sets qubit `0` to `C`'s output bit `0`. -/
theorem mem_accepting_classicalRun_compileBoolBitCodes {W xB inW : ℕ}
    (C : Circuits.Circuit Circuits.Boolean.signature inW 1)
    (hxB : 0 < xB) (hz_le : xB + (inW + C.code.1.length + 1) ≤ W)
    {w : List Bool} (hw : w.length = inW)
    {Y₀ : Fin W → Bool}
    (hlow : ∀ p < xB, readBit Y₀ p = false)
    (hblk : ∀ p, xB ≤ p → p < xB + (inW + C.code.1.length + 1) →
      readBit Y₀ p = w.getD (p - xB) false) :
    classicalRun (compileBoolBitCodes inW xB C.code) Y₀ ∈ accepting W ↔
      C.eval Circuits.Boolean.interpretation (fun i => w[i.val]'(by omega)) 0 = true := by
  have hW_pos : 0 < W := by omega
  obtain ⟨hY₁_out_blk, hY₁_out⟩ := Reversible.readBit_shiftedCodes_outQubit C hz_le hw hblk
  rw [compileBoolBitCodes, mem_accepting hW_pos,
    ← readBit_of_lt (classicalRun _ Y₀) hW_pos, classicalRun_append]
  simp only [classicalRun_cons, classicalRun_nil, readBit_classicalStep,
    hW_pos, and_self, decide_true, Bool.true_and, List.all_cons, List.all_nil, Bool.and_true,
    hY₁_out_blk 0 (.inl hxB), hlow 0 hxB, Bool.false_xor]
  exact iff_of_eq (congrArg (· = true) (hY₁_out 0))

/-- **Uncomputing copied query wires and shifted scratch wires after updating wire `Q`.** -/
theorem classicalRun_uncompute_copy_and_eval {W xB z Q : ℕ} (outputs : List ℕ)
    {subG : List GateCode} (hsub : IsClassical (z + 1) subG)
    (hz_le : xB + (z + 1) ≤ W) (hQxB : Q < xB) (hQW : Q < W)
    (Y₀ : Fin W → Bool) (bit : Bool) :
    let evalG := subG.map (GateCode.shift xB)
    let copyG := copyQueryCodes xB z Q outputs
    classicalRun (copyG ++ evalG.reverse)
      (Function.update (classicalRun (evalG ++ copyG) Y₀) ⟨Q, hQW⟩ bit) =
      Function.update Y₀ ⟨Q, hQW⟩ bit := by
  dsimp only
  set evalG := subG.map (GateCode.shift xB)
  set copyG := copyQueryCodes xB z Q outputs
  rw [classicalRun_append, classicalRun_append]
  have hcopy_idem (X : Fin W → Bool) : classicalRun copyG (classicalRun copyG X) = X := by
    refine funext_readBit fun p => ?_
    simp only [copyG, readBit_classicalRun_copyQueryCodes (W := W) (z := z) outputs hQxB.le
      (by omega)]
    split_ifs <;> grind
  rw [classicalRun_update_of_disjoint hQW
      (by simp only [copyG, copyQueryCodes, List.mem_map, List.mem_range, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂]; omega)
      (by simp only [copyG, copyQueryCodes, List.mem_map, List.mem_range, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂, List.mem_singleton]; omega),
    hcopy_idem,
    classicalRun_update_of_disjoint hQW
      (by simp only [evalG, List.mem_reverse, List.mem_map, GateCode.shift, GateCode.relabel,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]; omega)
      (by simp only [evalG, List.mem_reverse, List.mem_map, GateCode.shift, GateCode.relabel,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, not_exists, not_and]; omega),
    ← classicalUnrun_eq_classicalRun_reverse,
    classicalUnrun_classicalRun (isClassical_map_shift hz_le hsub)]

/-- A classical–query–classical instruction block `pre ++ [.query] ++ post` is well-formed
whenever `pre` and `post` are classical on `W` and the query/response registers fit in `W`. -/
theorem wellFormed_classical_query_classical {W qW rW : ℕ} {pre post : List GateCode}
    (hpre : IsClassical W pre) (hpost : IsClassical W post) (hqr : qW + rW ≤ W) :
    ∀ inst ∈ (pre.map fun g => OracleGateCode.gate ⟨false, g⟩) ++ [.query] ++
        (post.map fun g => OracleGateCode.gate ⟨false, g⟩),
      inst.WellFormed qW rW W := by
  intro inst hinst
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hinst
  rcases hinst with (⟨g, hg, rfl⟩ | rfl) | ⟨g, hg, rfl⟩
  · exact (hpre g hg).2
  · exact hqr
  · exact (hpost g hg).2

/-! ### Polynomial-time gate-list combinators -/

section PolyTime

open _root_.Turing.MultiTapeTM

theorem computableInPolyTime_swapStoreCodes {γ : Type} {enc : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun c => ([⟨false, a c, [b c]⟩, ⟨false, b c, [a c]⟩] : List GateCode))
      enc (encList encGateCode) := by
  polytime

@[fun_prop] theorem computableInPolyTime_moveInputCodes {γ : Type} {enc : γ ↪ List Bool}
    {xB ℓ : γ → ℕ} (hxB : ComputableInPolyTime xB enc encUnary)
    (hℓ : ComputableInPolyTime ℓ enc encUnary) :
    ComputableInPolyTime (fun c => moveInputCodes (xB c) (ℓ c)) enc (encList encGateCode) := by
  polytime [moveInputCodes]

theorem computableInPolyTime_map_shift {γ : Type} {enc : γ ↪ List Bool}
    {o : γ → ℕ} {gs : γ → List GateCode}
    (ho : ComputableInPolyTime o enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun c => (gs c).map (GateCode.shift (o c)))
      enc (encList encGateCode) := by
  polytime [GateCode.shift, GateCode.relabel]

theorem computableInPolyTime_copyQueryCodes {γ : Type} {enc : γ ↪ List Bool}
    {xB z Q : γ → ℕ} {outputs : γ → List ℕ}
    (hxB : ComputableInPolyTime xB enc encUnary)
    (hz : ComputableInPolyTime z enc encUnary)
    (hQ : ComputableInPolyTime Q enc encUnary)
    (hout : ComputableInPolyTime outputs enc (encList encNat)) :
    ComputableInPolyTime (fun c => copyQueryCodes (xB c) (z c) (Q c) (outputs c))
      enc (encList encGateCode) := by
  polytime [copyQueryCodes]

theorem computableInPolyTime_compileBoolBitCodes {γ : Type} {enc : γ ↪ List Bool}
    {inW xB : γ → ℕ} {code : γ → List (Circuits.Boolean.Op × List ℕ) × List ℕ}
    (hinW : ComputableInPolyTime inW enc encUnary)
    (hxB : ComputableInPolyTime xB enc encUnary)
    (hcode : ComputableInPolyTime code enc Circuits.Boolean.encCode) :
    ComputableInPolyTime (fun c => compileBoolBitCodes (inW c) (xB c) (code c))
      enc (encList encGateCode) := by
  polytime [compileBoolBitCodes, GateCode.shift, GateCode.relabel]

theorem computableInPolyTime_toOracleGates {γ : Type} {enc : γ ↪ List Bool}
    {gs : γ → List GateCode} (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun c => (gs c).map fun g => OracleGateCode.gate ⟨false, g⟩)
      enc (encList encOracleGateCode) := by
  polytime

end PolyTime

end Cslib.Quantum
