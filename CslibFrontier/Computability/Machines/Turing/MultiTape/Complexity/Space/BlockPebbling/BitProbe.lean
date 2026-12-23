/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Machines.Turing.MultiTape.Deterministic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Lookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.WordsCfg
import Mathlib.Basic.Finite.Sum
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Size

/-!
# Amortized linear-time output-bit probe Turing machine

Given a deterministic `k`-work-tape Turing machine `M : MultiTapeTM k Bool Q`, this module
constructs a deterministic `(k + 1)`-work-tape machine `bitProbeTM M` that, on virtual input
`virtWord w mode j = delimit w ++ (mode :: encNat j)`, simulates `M` on `w` while maintaining an
LSB-first binary borrow counter initialized to `j` on work tape `Fin.last k`. Whenever `M` emits
an output bit, the counter decrements in amortized `O(1)` time (via `bitsPhi`), halting with
`[out.getD j false]` when `mode = true` or `[decide (j < out.length)]` when `mode = false` in
total time `bitProbeClock w.length (encNat j).length T = 4 * |w| + 9 * |encNat j| + 10 * T + 8`.

## Main definitions

* `Turing.MultiTapeTM.BlockPebbling.ProbeState`: control states of `bitProbeTM M`.
* `Turing.MultiTapeTM.BlockPebbling.virtWord`: framed input `w` followed by `mode`
  and binary output-bit index `j`.
* `Turing.MultiTapeTM.BlockPebbling.bitProbeTM`: deterministic `(k + 1)`-work-tape
  output-bit probe machine for `M`.
* `Turing.MultiTapeTM.BlockPebbling.bitProbeClock`: linear halting time bound
  `4 * N + 9 * J + 10 * T + 8`.

## Main results

* `Turing.MultiTapeTM.BlockPebbling.length_virtWord`: exact bit length of `virtWord`.
* `Turing.MultiTapeTM.BlockPebbling.bitProbeTM_spec`: exact halting time and single-bit
  output specification of `bitProbeTM M`.
-/

public section

namespace Turing.MultiTapeTM.BlockPebbling

/-! ### 1. Amortized LSB-first binary borrow decrement -/

private def decBits : List Bool → List Bool
  | [] => []
  | true :: [] => []
  | true :: b :: tl => false :: b :: tl
  | false :: tl => true :: decBits tl

private def borrowLen : List Bool → ℕ
  | false :: tl => borrowLen tl + 1
  | _ => 0

private def bitsPhi (l : List Bool) : ℕ :=
  l.count false + 2 * l.length

private theorem true_mem_bits_of_pos : ∀ r : ℕ, 1 ≤ r → true ∈ Nat.bits r := fun r => by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
    · rw [Nat.bit0_bits m (by omega)]
      exact List.mem_cons_of_mem false (ih m (by omega) (by omega))
    · rw [Nat.bit1_bits m]
      exact List.mem_cons_self

private theorem decBits_bits :
    ∀ r : ℕ, 1 ≤ r → decBits (Nat.bits r) = Nat.bits (r - 1) := fun r => by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    rcases Nat.even_or_odd' r with ⟨m, rfl | rfl⟩
    · rw [Nat.bit0_bits m (by omega), decBits, ih m (by omega) (by omega),
        show 2 * m - 1 = 2 * (m - 1) + 1 by omega, Nat.bit1_bits]
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [show 2 * 0 + 1 = 1 from rfl, Nat.one_bits, decBits, Nat.sub_self, Nat.zero_bits]
      · rw [Nat.bit1_bits m, Nat.add_sub_cancel, Nat.bit0_bits m hm.ne']
        rcases hb : Nat.bits m with _ | ⟨b, tl⟩
        · exact absurd (Nat.bits_eq_nil.mp hb) hm.ne'
        · rfl

private theorem borrowLen_add_bitsPhi_decBits :
    ∀ l : List Bool, true ∈ l → borrowLen l + bitsPhi (decBits l) ≤ bitsPhi l + 1
  | [], h => absurd h List.not_mem_nil
  | true :: [], _ => by simp [borrowLen, decBits, bitsPhi]
  | true :: b :: tl, _ => by
    simp only [borrowLen, decBits, bitsPhi, List.count_cons, beq_self_eq_true, ↓reduceIte,
      Bool.true_beq, Bool.false_eq_true, List.length_cons]
    omega
  | false :: tl, h => by
    have ih := borrowLen_add_bitsPhi_decBits tl (by simpa using h)
    simp only [borrowLen, decBits, bitsPhi, List.count_cons, beq_self_eq_true, ↓reduceIte,
      Bool.true_beq, Bool.false_eq_true, List.length_cons] at ih ⊢
    omega

private theorem bitsPhi_bits_le (j : ℕ) : bitsPhi (Nat.bits j) ≤ 3 * j.size := by
  have hc : (Nat.bits j).count false ≤ (Nat.bits j).length := List.count_le_length
  rw [← Nat.size_eq_bits_len]
  unfold bitsPhi
  omega

/-! ### 2. Machine definition and virtual-input indexing -/

/-- Control states of `bitProbeTM M`, simulating `M` on `virtWord w mode j` with an LSB-first
binary borrow counter on work tape `Fin.last k`. -/
inductive ProbeState (Q : Type) where
  /-- Scanning an even (marker) cell of `delimit w`. -/
  | scanEven
  /-- Scanning an odd (data) cell of `delimit w`. -/
  | scanOdd
  /-- Reading the `mode` bit immediately after the `false` terminator of `delimit w`. -/
  | readMode
  /-- Copying `encNat j` onto counter work tape `Fin.last k`. -/
  | copyBits (mode : Bool)
  /-- Rewinding the counter head back to cell `0`. -/
  | rewindCtr (mode : Bool)
  /-- Rewinding the input head back to cell `0`. -/
  | rewindIn (mode : Bool)
  /-- Entering simulation after checking whether `w` is empty. -/
  | enterSim (mode : Bool)
  /-- Simulating `M` in state `q`, tracking whether the virtual input head is at the right end. -/
  | sim (mode : Bool) (q : Q) (atRightBd : Bool)
  /-- Second physical step of a rightward virtual input move. -/
  | stepRight (mode : Bool) (q : Q) (needDec : Bool)
  /-- Second physical step of a leftward virtual input move. -/
  | stepLeft (mode : Bool) (q : Q) (needDec : Bool)
  /-- Scanning right across leading `false` bits of the counter while flipping them to `true`. -/
  | decScan (mode : Bool) (q : Q) (atRightBd : Bool)
  /-- Peeking one cell past the first `true` bit to detect whether it is the MSB. -/
  | decPeek (mode : Bool) (q : Q) (atRightBd : Bool)
  /-- Writing `none` (MSB) or `some false` (non-MSB) at the first `true` cell. -/
  | decWrite (mode : Bool) (q : Q) (atRightBd : Bool) (val : Option Bool)
  /-- Rewinding the counter head back to cell `0` after decrementing. -/
  | decBack (mode : Bool) (q : Q) (atRightBd : Bool)
  deriving DecidableEq

private def probeStateTag {Q : Type} :
    ProbeState Q → (Fin 3 ⊕ Fin 4 × Bool) ⊕ (Fin 7 × Bool × Q × Bool × Option Bool)
  | .scanEven => .inl (.inl 0)
  | .scanOdd => .inl (.inl 1)
  | .readMode => .inl (.inl 2)
  | .copyBits m => .inl (.inr (0, m))
  | .rewindCtr m => .inl (.inr (1, m))
  | .rewindIn m => .inl (.inr (2, m))
  | .enterSim m => .inl (.inr (3, m))
  | .sim m q b => .inr (0, m, q, b, none)
  | .stepRight m q d => .inr (1, m, q, d, none)
  | .stepLeft m q d => .inr (2, m, q, d, none)
  | .decScan m q b => .inr (3, m, q, b, none)
  | .decPeek m q b => .inr (4, m, q, b, none)
  | .decWrite m q b v => .inr (5, m, q, b, v)
  | .decBack m q b => .inr (6, m, q, b, none)

instance instFiniteProbeState {Q : Type} [Finite Q] : Finite (ProbeState Q) :=
  Finite.of_injective probeStateTag fun a b h => by
    cases a <;> cases b <;> simp_all [probeStateTag]

/-- Virtual input word presented to `bitProbeTM M`: framed `w` followed by `mode` and binary `j`. -/
@[expose] def virtWord (w : List Bool) (mode : Bool) (j : ℕ) : List Bool :=
  delimit w ++ (mode :: encNat j)

/-- Exact bit length of `virtWord w mode j`. -/
theorem length_virtWord (w : List Bool) (mode : Bool) (j : ℕ) :
    (virtWord w mode j).length = 2 * w.length + (encNat j).length + 2 := by
  simp only [virtWord, length_delimit_append, List.length_cons]
  omega

private def noopWork (k : ℕ) : Fin (k + 1) → Option (Option Bool) × SignType :=
  fun _ => (none, 0)

private def ctrWork {k : ℕ} (wr : Option (Option Bool)) (mv : SignType) :
    Fin (k + 1) → Option (Option Bool) × SignType :=
  Fin.lastCases (wr, mv) (fun _ => (none, 0))

private def simWork {k : ℕ} (wAct : Fin k → Option (Option Bool) × SignType) :
    Fin (k + 1) → Option (Option Bool) × SignType :=
  Fin.lastCases (none, 0) wAct

private def afterMoveState {Q : Type} (mode : Bool) (q' : Q) (atRightBd : Bool)
    (needDec : Bool) : ProbeState Q :=
  if needDec then .decScan mode q' atRightBd else .sim mode q' atRightBd

private def simMove {Q : Type} (mode : Bool) (q' : Q) (atRightBd inNone needDec : Bool) :
    SignType → SignType × ProbeState Q
  | .zero => (0, afterMoveState mode q' atRightBd needDec)
  | .pos =>
    if atRightBd then (0, afterMoveState mode q' true needDec)
    else (1, .stepRight mode q' needDec)
  | .neg =>
    if atRightBd then (-1, afterMoveState mode q' false needDec)
    else if inNone then (0, afterMoveState mode q' false needDec)
    else (-1, .stepLeft mode q' needDec)

private noncomputable def bitProbeTr {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (st : ProbeState Q) (inp : Option Bool) (work : Fin (k + 1) → Option Bool) :
    Action (k + 1) Bool (ProbeState Q) :=
  match st with
  | .scanEven =>
    match inp with
    | some true => ⟨1, noopWork k, none, some .scanOdd⟩
    | _ => ⟨1, noopWork k, none, some .readMode⟩
  | .scanOdd => ⟨1, noopWork k, none, some .scanEven⟩
  | .readMode => ⟨1, noopWork k, none, some (.copyBits (inp.getD false))⟩
  | .copyBits mode =>
    match inp with
    | some b => ⟨1, ctrWork (some (some b)) 1, none, some (.copyBits mode)⟩
    | none => ⟨0, ctrWork none (-1), none, some (.rewindCtr mode)⟩
  | .rewindCtr mode =>
    match work (Fin.last k) with
    | some _ => ⟨0, ctrWork none (-1), none, some (.rewindCtr mode)⟩
    | none => ⟨-1, ctrWork none 1, none, some (.rewindIn mode)⟩
  | .rewindIn mode =>
    match inp with
    | some _ => ⟨-1, noopWork k, none, some (.rewindIn mode)⟩
    | none => ⟨1, noopWork k, none, some (.enterSim mode)⟩
  | .enterSim mode =>
    if inp == some true then ⟨1, noopWork k, none, some (.sim mode M.q₀ false)⟩
    else ⟨0, noopWork k, none, some (.sim mode M.q₀ true)⟩
  | .sim mode q atRightBd =>
    let mInp := if atRightBd then none else inp
    let act := M.tr q mInp fun i => work (Fin.castSucc i)
    match act.output, (work (Fin.last k)).isNone, act.state with
    | some outBit, true, _ => ⟨0, noopWork k, some (if mode then outBit else true), none⟩
    | _, _, none => ⟨0, noopWork k, some false, none⟩
    | _, _, some q' =>
      let mv := simMove mode q' atRightBd inp.isNone act.output.isSome act.inputTape
      ⟨mv.1, simWork act.workTapes, none, some mv.2⟩
  | .stepRight mode q' needDec =>
    if inp == some true then ⟨1, noopWork k, none, some (afterMoveState mode q' false needDec)⟩
    else ⟨0, noopWork k, none, some (afterMoveState mode q' true needDec)⟩
  | .stepLeft mode q' needDec => ⟨-1, noopWork k, none, some (afterMoveState mode q' false needDec)⟩
  | .decScan mode q' atRightBd =>
    match work (Fin.last k) with
    | some false => ⟨0, ctrWork (some (some true)) 1, none, some (.decScan mode q' atRightBd)⟩
    | some true => ⟨0, ctrWork none 1, none, some (.decPeek mode q' atRightBd)⟩
    | none => ⟨0, noopWork k, none, some (.sim mode q' atRightBd)⟩
  | .decPeek mode q' atRightBd =>
    match work (Fin.last k) with
    | none => ⟨0, ctrWork none (-1), none, some (.decWrite mode q' atRightBd none)⟩
    | some _ => ⟨0, ctrWork none (-1), none, some (.decWrite mode q' atRightBd (some false))⟩
  | .decWrite mode q' atRightBd val =>
    ⟨0, ctrWork (some val) (-1), none, some (.decBack mode q' atRightBd)⟩
  | .decBack mode q' atRightBd =>
    match work (Fin.last k) with
    | some _ => ⟨0, ctrWork none (-1), none, some (.decBack mode q' atRightBd)⟩
    | none => ⟨0, ctrWork none 1, none, some (.sim mode q' atRightBd)⟩

/-- Deterministic `(k + 1)`-work-tape output-bit probe machine for `M`. -/
noncomputable def bitProbeTM {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q) :
    MultiTapeTM (k + 1) Bool (ProbeState Q) :=
  ofTr .scanEven (bitProbeTr M)

/-! ### 3. Input-tape lookup, `tapeOfList` update, and configuration algebra -/

private theorem inputAt_virtWord_even {w : List Bool} {mode : Bool} {j p : ℕ}
    (hp : p < w.length) :
    inputAt (virtWord w mode j) (2 * p + 1) = some true :=
  (getElem?_delimit_append w (mode :: encNat j) hp).1

private theorem inputAt_virtWord_odd {w : List Bool} {mode : Bool} {j p : ℕ}
    (hp : p < w.length) :
    inputAt (virtWord w mode j) (2 * p + 2) = some w[p] :=
  (getElem?_delimit_append w (mode :: encNat j) hp).2

private theorem inputAt_virtWord_term (w : List Bool) (mode : Bool) (j : ℕ) :
    inputAt (virtWord w mode j) (2 * w.length + 1) = some false :=
  getElem?_delimit_append_length w (mode :: encNat j)

private theorem inputAt_virtWord_mode (w : List Bool) (mode : Bool) (j : ℕ) :
    inputAt (virtWord w mode j) (2 * w.length + 2) = some mode :=
  getElem?_delimit_append_boundary w (mode :: encNat j) 0

private theorem inputAt_virtWord_bit (w : List Bool) (mode : Bool) (j r : ℕ) :
    inputAt (virtWord w mode j) (2 * w.length + 3 + r) = (encNat j)[r]? := by
  rw [show 2 * w.length + 3 + r = (2 * w.length + 1 + (r + 1)) + 1 by omega, inputAt_succ,
    virtWord, getElem?_delimit_append_boundary]
  rfl

private theorem tapeOfList_update_cons (pfx tl : List Bool) (old new : Bool) :
    Function.update (tapeOfList (pfx ++ old :: tl)) (pfx.length : ℤ) (some new) =
      tapeOfList (pfx ++ new :: tl) := by
  funext z
  cases z with
  | negSucc _ => simp [Function.update]
  | ofNat n =>
    simp only [Function.update, Int.ofNat_eq_natCast, Nat.cast_inj, tapeOfList_ofNat]
    split_ifs with h
    · subst h
      simp
    · rcases lt_or_gt_of_ne h with hlt | hgt
      · simp [List.getElem?_append_left hlt]
      · rw [List.getElem?_append_right hgt.le, List.getElem?_append_right hgt.le,
          show n - pfx.length = (n - pfx.length - 1) + 1 by omega]
        rfl

private theorem fin_movePos {n i : ℕ} (hi : i < n + 2) (h : i < n + 1) :
    moveInputPos (⟨i, hi⟩ : Fin (n + 2)) 1 = ⟨i + 1, by omega⟩ :=
  Fin.ext (by
    simp only [val_moveInputPos_pos]
    omega)

private theorem fin_moveNeg {n i : ℕ} (hi : i < n + 2) :
    moveInputPos (⟨i, hi⟩ : Fin (n + 2)) (-1) = ⟨i - 1, by omega⟩ :=
  Fin.ext (by simp only [val_moveInputPos_neg])

private def physInputPos (N : ℕ) (p_M : Fin (N + 2)) : ℕ :=
  if p_M.val = N + 1 then 2 * N + 1 else 2 * p_M.val

private theorem decide_moveInputPos_neg_eq {N : ℕ} (p : Fin (N + 2)) :
    decide ((moveInputPos p (-1)).val = N + 1) = false :=
  decide_eq_false (by
    have := p.isLt
    rw [val_moveInputPos_neg]
    omega)

private theorem physInputPos_moveNeg {N : ℕ} (p : Fin (N + 2)) :
    physInputPos N (moveInputPos p (-1)) =
      if p.val = 0 then 0
      else if p.val = N + 1 then physInputPos N p - 1
      else physInputPos N p - 2 := by
  have := p.isLt
  simp only [physInputPos, val_moveInputPos_neg]
  split_ifs <;> omega

private theorem physInputPos_movePos {N : ℕ} (p : Fin (N + 2)) :
    physInputPos N (moveInputPos p 1) =
      if p.val = N + 1 then physInputPos N p
      else if p.val = N then physInputPos N p + 1
      else physInputPos N p + 2 := by
  have := p.isLt
  simp only [physInputPos, val_moveInputPos_pos]
  split_ifs <;> omega

private theorem physInputPos_lt {w : List Bool} {mode : Bool} {j : ℕ}
    (p_M : Fin (w.length + 2)) :
    physInputPos w.length p_M < (virtWord w mode j).length + 2 := by
  have := p_M.isLt
  unfold physInputPos
  rw [length_virtWord]
  split_ifs <;> omega

private def probeCfg {k : ℕ} {Q : Type} {V : List Bool} (st : ProbeState Q)
    (ip : Fin (V.length + 2)) (wT : Fin k → ℤ → Option Bool) (wP : Fin k → ℤ)
    (ct : ℤ → Option Bool) (cp : ℤ) : Cfg (k + 1) Bool (ProbeState Q) V :=
  { state := some st
    inputPos := ip
    workTapes := Fin.lastCases ct wT
    workTapePos := Fin.lastCases cp wP
    output := [] }

@[local simp] private theorem probeCfg_workTapeSymbols_last {k : ℕ} {Q : Type} {V : List Bool}
    (st : ProbeState Q) (ip : Fin (V.length + 2)) (wT : Fin k → ℤ → Option Bool)
    (wP : Fin k → ℤ) (ct : ℤ → Option Bool) (cp : ℤ) :
    (probeCfg st ip wT wP ct cp).workTapeSymbols (Fin.last k) = ct cp := by
  simp [probeCfg, Cfg.workTapeSymbols]

@[local simp] private theorem apply_noopWork {k : ℕ} {Q : Type} {V : List Bool}
    (c : Cfg (k + 1) Bool (ProbeState Q) V) (inMv : SignType) (out : Option Bool)
    (nxt : Option (ProbeState Q)) :
    (Action.mk inMv (noopWork k) out nxt).apply c =
      { c with
        state := nxt
        inputPos := moveInputPos c.inputPos inMv
        output := c.output ++ out.toList } :=
  Cfg.ext rfl rfl (funext fun _ => by simp [Action.apply, noopWork])
    (funext fun _ => by simp [Action.apply, noopWork]) rfl

@[local simp] private theorem apply_noopWork_probeCfg {k : ℕ} {Q : Type} {V : List Bool}
    (st st' : ProbeState Q) (ip : Fin (V.length + 2)) (wT : Fin k → ℤ → Option Bool)
    (wP : Fin k → ℤ) (ct : ℤ → Option Bool) (cp : ℤ) (inMv : SignType) :
    (Action.mk inMv (noopWork k) none (some st')).apply (probeCfg st ip wT wP ct cp) =
      probeCfg st' (moveInputPos ip inMv) wT wP ct cp := by
  simp [probeCfg]

@[local simp] private theorem apply_ctrWork_probeCfg {k : ℕ} {Q : Type} {V : List Bool}
    (st st' : ProbeState Q) (ip : Fin (V.length + 2)) (wT : Fin k → ℤ → Option Bool)
    (wP : Fin k → ℤ) (ct : ℤ → Option Bool) (cp : ℤ) (inMv : SignType)
    (wr : Option (Option Bool)) (mv : SignType) :
    (Action.mk inMv (ctrWork wr mv) none (some st')).apply (probeCfg st ip wT wP ct cp) =
      probeCfg st' (moveInputPos ip inMv) wT wP
        (wr.elim ct (Function.update ct cp)) (cp + (mv : ℤ)) := by
  refine Cfg.ext rfl rfl (funext fun t => ?_) (funext fun t => ?_)
    (by simp [Action.apply, probeCfg])
  · refine Fin.lastCases ?_ (fun _ => by simp [Action.apply, ctrWork, probeCfg]) t
    cases wr <;> simp [Action.apply, ctrWork, probeCfg]
  · refine Fin.lastCases (by simp [Action.apply, ctrWork, probeCfg])
      (fun _ => by simp [Action.apply, ctrWork, probeCfg]) t

private theorem probeCfg_ip_eq {k : ℕ} {Q : Type} {V : List Bool} {st : ProbeState Q}
    {ip₁ ip₂ : Fin (V.length + 2)} {wT : Fin k → ℤ → Option Bool} {wP : Fin k → ℤ}
    {ct : ℤ → Option Bool} {cp : ℤ} (h : ip₁.val = ip₂.val) :
    probeCfg st ip₁ wT wP ct cp = probeCfg st ip₂ wT wP ct cp :=
  congrArg (fun ip => probeCfg st ip wT wP ct cp) (Fin.ext h)

private theorem apply_simWork_apply {k : ℕ} {Q : Type} {w V : List Bool}
    (st st' : ProbeState Q) (ip : Fin (V.length + 2)) (c_M : Cfg k Bool Q w)
    (act : Action k Bool Q) (ct : ℤ → Option Bool) (cp : ℤ) (inMv : SignType) :
    (Action.mk inMv (simWork act.workTapes) none (some st')).apply
        (probeCfg st ip c_M.workTapes c_M.workTapePos ct cp) =
      probeCfg st' (moveInputPos ip inMv) (act.apply c_M).workTapes (act.apply c_M).workTapePos
        ct cp := by
  refine Cfg.ext rfl rfl (funext fun t => ?_) (funext fun t => ?_)
    (by simp [Action.apply, probeCfg])
  · exact Fin.lastCases (by simp [Action.apply, simWork, probeCfg])
      (fun i => by simp [Action.apply, simWork, probeCfg]) t
  · exact Fin.lastCases (by simp [Action.apply, simWork, probeCfg])
      (fun i => by simp [Action.apply, simWork, probeCfg]) t

private theorem step_probeCfg {k : ℕ} {Q : Type} {V : List Bool} (M : MultiTapeTM k Bool Q)
    (st : ProbeState Q) (ip : Fin (V.length + 2)) (wT : Fin k → ℤ → Option Bool)
    (wP : Fin k → ℤ) (ct : ℤ → Option Bool) (cp : ℤ) :
    (bitProbeTM M).step (probeCfg st ip wT wP ct cp) =
      (bitProbeTr M st (inputAt V ip.val)
        (probeCfg st ip wT wP ct cp).workTapeSymbols).apply (probeCfg st ip wT wP ct cp) := by
  rw [step_of_state rfl, bitProbeTM, tr_ofTr, Cfg.inputSymbol_eq_inputAt]
  rfl

private def simCfg {k : ℕ} {Q : Type} {w : List Bool} (mode : Bool) (j : ℕ)
    (c_M : Cfg k Bool Q w) (q : Q) :
    Cfg (k + 1) Bool (ProbeState Q) (virtWord w mode j) :=
  probeCfg (.sim mode q (decide (c_M.inputPos.val = w.length + 1)))
    ⟨physInputPos w.length c_M.inputPos, physInputPos_lt c_M.inputPos⟩
    c_M.workTapes c_M.workTapePos (tapeOfList (Nat.bits (j - c_M.output.length))) 0

/-! ### 4. Phase 1: scan `delimit w`, copy `encNat j`, rewind, and enter `.sim` -/

private abbrev blankProbeCfg {k : ℕ} {Q : Type} (V : List Bool) (st : ProbeState Q)
    (ip : ℕ) (hip : ip < V.length + 2) (ct : ℤ → Option Bool) (cp : ℤ) :
    Cfg (k + 1) Bool (ProbeState Q) V :=
  probeCfg st ⟨ip, hip⟩ (fun _ _ => none) (fun _ => 0) ct cp

private theorem bitProbeTM_phase1_copy {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (w : List Bool) (mode : Bool) (j : ℕ) :
    (bitProbeTM M).runFrom (Cfg.init .scanEven (virtWord w mode j))
        (2 * w.length + 2 + (encNat j).length) =
      blankProbeCfg (k := k) (virtWord w mode j) (.copyBits mode)
        (2 * w.length + 3 + (encNat j).length)
        (by
          rw [length_virtWord]
          omega)
        (tapeOfList (encNat j)) ((encNat j).length : ℤ) := by
  have hVlen := length_virtWord w mode j
  have hscan : ∀ p (hp : p ≤ w.length),
      (bitProbeTM M).runFrom (Cfg.init .scanEven (virtWord w mode j)) (2 * p) =
        blankProbeCfg (virtWord w mode j) .scanEven (2 * p + 1) (by omega)
          (tapeOfList []) 0 := fun p hp => by
    induction p with
    | zero =>
      change Cfg.init (ProbeState.scanEven : ProbeState Q) (virtWord w mode j) = _
      refine Cfg.ext rfl (Fin.ext rfl) (funext fun t => ?_) (funext fun t => ?_) rfl <;>
        cases t using Fin.lastCases <;> simp [Cfg.init, probeCfg]
    | succ p ih =>
      conv_lhs => rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega]
      rw [runFrom_succ, runFrom_succ, ih (by omega), step_probeCfg,
        inputAt_virtWord_even (by omega)]
      simp only [bitProbeTr, apply_noopWork_probeCfg]
      rw [fin_movePos _ (by omega), step_probeCfg]
      simp only [bitProbeTr, apply_noopWork_probeCfg]
      rw [fin_movePos _ (by omega)]
      exact probeCfg_ip_eq (by
        dsimp only
        omega)
  have hmode : (bitProbeTM M).runFrom (Cfg.init .scanEven (virtWord w mode j))
        (2 * w.length + 2) =
      blankProbeCfg (virtWord w mode j) (.copyBits mode) (2 * w.length + 3) (by omega)
        (tapeOfList ((encNat j).take 0)) 0 := by
    rw [runFrom_succ, runFrom_succ, hscan w.length le_rfl, step_probeCfg, inputAt_virtWord_term]
    simp only [bitProbeTr, apply_noopWork_probeCfg]
    rw [fin_movePos _ (by omega), step_probeCfg, inputAt_virtWord_mode]
    simp only [bitProbeTr, Option.getD_some, apply_noopWork_probeCfg, List.take_zero]
    rw [fin_movePos _ (by omega)]
  have hcopy : ∀ r (hr : r ≤ (encNat j).length),
      (bitProbeTM M).runFrom (Cfg.init .scanEven (virtWord w mode j)) (2 * w.length + 2 + r) =
        blankProbeCfg (virtWord w mode j) (.copyBits mode) (2 * w.length + 3 + r) (by omega)
          (tapeOfList ((encNat j).take r)) (r : ℤ) := fun r hr => by
    induction r with
    | zero => simpa using hmode
    | succ r ih =>
      have hr_lt : r < (encNat j).length := by omega
      rw [← Nat.add_assoc, runFrom_succ, ih hr_lt.le, step_probeCfg, inputAt_virtWord_bit,
        List.getElem?_eq_getElem hr_lt]
      simp only [bitProbeTr, apply_ctrWork_probeCfg, Option.elim_some,
        update_tapeOfList_take (encNat j) hr_lt, SignType.coe_one, ← Nat.cast_add_one]
      rw [fin_movePos _ (by omega)]
      exact probeCfg_ip_eq (by
        dsimp only
        omega)
  simpa only [List.take_length] using hcopy (encNat j).length le_rfl

private theorem bitProbeTM_ctrRewind {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {V : List Bool} {st st' : ProbeState Q} {inMv : SignType} {ip : Fin (V.length + 2)}
    {wT : Fin k → ℤ → Option Bool} {wP : Fin k → ℤ} {l : List Bool}
    (hSome : ∀ inp work b, work (Fin.last k) = some b →
      bitProbeTr M st inp work = ⟨0, ctrWork none (-1), none, some st⟩)
    (hNone : ∀ inp work, work (Fin.last k) = none →
      bitProbeTr M st inp work = ⟨inMv, ctrWork none 1, none, some st'⟩) :
    ∀ off ≤ l.length,
      (bitProbeTM M).runFrom (probeCfg st ip wT wP (tapeOfList l) ((off : ℤ) - 1)) (off + 1) =
        probeCfg st' (moveInputPos ip inMv) wT wP (tapeOfList l) 0 := by
  intro off hoff
  induction off with
  | zero =>
    rw [Nat.cast_zero, zero_sub, zero_add, runFrom_one, step_probeCfg,
      hNone _ _ (by simpa using tapeOfList_negSucc l 0)]
    simp
  | succ off ih =>
    have hwk : tapeOfList l (off : ℤ) = some l[off] := by
      rw [tapeOfList_ofNat, List.getElem?_eq_getElem (by omega)]
    rw [show off + 1 + 1 = 1 + (off + 1) by omega, runFrom_add, runFrom_one,
      show ((off + 1 : ℕ) : ℤ) - 1 = (off : ℤ) by omega, step_probeCfg,
      hSome _ _ l[off] (by rw [probeCfg_workTapeSymbols_last, hwk])]
    simp only [apply_ctrWork_probeCfg, Option.elim_none, moveInputPos_zero, SignType.coe_neg,
      SignType.coe_one, ← sub_eq_add_neg]
    exact ih (by omega)

private theorem bitProbeTM_phase1 {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (w : List Bool) (mode : Bool) (j : ℕ) :
    (bitProbeTM M).runFrom (Cfg.init .scanEven (virtWord w mode j))
        (4 * w.length + 3 * (encNat j).length + 8) =
      simCfg mode j (Cfg.init M.q₀ w) M.q₀ := by
  have hVlen := length_virtWord w mode j
  have hrew_ctr := (bitProbeTM_ctrRewind (V := virtWord w mode j) M
    (st := .rewindCtr mode) (st' := .rewindIn mode)
    (inMv := -1) (ip := ⟨2 * w.length + 3 + (encNat j).length, by omega⟩)
    (wT := fun _ _ => none) (wP := fun _ => 0)
    (l := encNat j) (fun _ _ _ h => by simp [bitProbeTr, h])
    (fun _ _ h => by simp [bitProbeTr, h]) (encNat j).length le_rfl).trans
    (probeCfg_ip_eq (by
      simp only [val_moveInputPos_neg]
      omega) : _ = blankProbeCfg (virtWord w mode j) (.rewindIn mode)
        (2 * w.length + 2 + (encNat j).length) (by omega) (tapeOfList (encNat j)) 0)
  have hrew_in : ∀ s (hs : s ≤ (virtWord w mode j).length),
      (bitProbeTM M).runFrom
          (blankProbeCfg (virtWord w mode j) (.rewindIn mode) s (by omega)
            (tapeOfList (encNat j)) 0) s =
        blankProbeCfg (virtWord w mode j) (.rewindIn mode) 0 (by omega)
          (tapeOfList (encNat j)) 0 := fun s hs => by
    induction s with
    | zero => rfl
    | succ s ih =>
      have hadd := (bitProbeTM M).runFrom_add
        (blankProbeCfg (virtWord w mode j) (.rewindIn mode) (s + 1) (by omega)
          (tapeOfList (encNat j)) 0) 1 s
      rw [Nat.add_comm 1 s] at hadd
      rw [hadd, runFrom_one, step_probeCfg, inputAt_succ, List.getElem?_eq_getElem (by omega)]
      simp only [bitProbeTr, apply_noopWork_probeCfg, fin_moveNeg, Nat.add_sub_cancel]
      exact ih (by omega)
  rw [show 4 * w.length + 3 * (encNat j).length + 8 =
      (2 * w.length + 2 + (encNat j).length) +
        (1 + (((encNat j).length + 1) +
          ((2 * w.length + 2 + (encNat j).length) + (1 + 1)))) by omega,
    runFrom_add, bitProbeTM_phase1_copy M w mode j, runFrom_add, runFrom_one, step_probeCfg,
    inputAt_virtWord_bit, List.getElem?_eq_none le_rfl]
  simp only [bitProbeTr, apply_ctrWork_probeCfg, Option.elim_none, moveInputPos_zero,
    SignType.coe_neg, SignType.coe_one, ← sub_eq_add_neg]
  rw [runFrom_add, hrew_ctr, runFrom_add,
    hrew_in (2 * w.length + 2 + (encNat j).length) (by omega),
    runFrom_add, runFrom_one, runFrom_one, step_probeCfg, inputAt_zero]
  simp only [bitProbeTr, apply_noopWork_probeCfg]
  rw [fin_movePos _ (by omega), step_probeCfg]
  cases w with
  | nil =>
    rw [show inputAt (virtWord [] mode j) 1 = some false from inputAt_virtWord_term [] mode j]
    simp [bitProbeTr, simCfg, physInputPos, Cfg.init, encNat_apply, probeCfg]
  | cons b tl =>
    rw [show inputAt (virtWord (b :: tl) mode j) 1 = some true from
      inputAt_virtWord_even (w := b :: tl) (mode := mode) (j := j) (p := 0) (Nat.succ_pos _)]
    simp only [bitProbeTr, beq_self_eq_true, ↓reduceIte, apply_noopWork_probeCfg, simCfg, Cfg.init,
      encNat_apply, List.length_nil, Nat.sub_zero]
    rw [fin_movePos _ (by omega)]
    exact probeCfg_ip_eq (by simp [physInputPos])

/-! ### 5. Counter decrement subroutine (`decScan`) -/

private theorem bitProbeTM_decScan {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {V : List Bool} (mode : Bool) (q' : Q) (atRightBd : Bool)
    (ip : Fin (V.length + 2)) (wT : Fin k → ℤ → Option Bool) (wP : Fin k → ℤ) :
    ∀ (suffix : List Bool), true ∈ suffix → ∀ (off : ℕ),
      (bitProbeTM M).runFrom (probeCfg (.decScan mode q' atRightBd) ip wT wP
          (tapeOfList (List.replicate off true ++ suffix)) (off : ℤ))
          (off + 2 * borrowLen suffix + 4) =
        probeCfg (.sim mode q' atRightBd) ip wT wP
          (tapeOfList (List.replicate off true ++ decBits suffix)) 0
  | [], h, _ => absurd h List.not_mem_nil
  | false :: tl, h, off => by
    have hwk : tapeOfList (List.replicate off true ++ false :: tl) (off : ℤ) = some false := by
      simp [tapeOfList_ofNat]
    have hupd : Function.update (tapeOfList (List.replicate off true ++ false :: tl)) (off : ℤ)
        (some true) = tapeOfList (List.replicate (off + 1) true ++ tl) := by
      simpa only [List.length_replicate, List.replicate_succ', List.append_assoc,
        List.singleton_append] using tapeOfList_update_cons (List.replicate off true) tl false true
    rw [show off + 2 * borrowLen (false :: tl) + 4 = 1 + ((off + 1) + 2 * borrowLen tl + 4) by
        simp only [borrowLen]
        omega,
      runFrom_add, runFrom_one, step_probeCfg]
    simp only [bitProbeTr, probeCfg_workTapeSymbols_last, hwk, apply_ctrWork_probeCfg,
      Option.elim_some, moveInputPos_zero, hupd, SignType.coe_one, ← Nat.cast_add_one]
    refine (bitProbeTM_decScan M mode q' atRightBd ip wT wP tl (by simpa using h) (off + 1)).trans
      ?_
    rw [List.replicate_succ', List.append_assoc]
    rfl
  | true :: rest, _, off => by
    let l₀ := List.replicate off true ++ true :: rest
    let l₁ := List.replicate off true ++ decBits (true :: rest)
    let val : Option Bool := rest.head?.map fun _ => false
    have hwk1 : tapeOfList l₀ (off : ℤ) = some true := by simp [l₀, tapeOfList_ofNat]
    have hwk2 : tapeOfList l₀ ((off : ℤ) + 1) = rest.head? := by
      rw [← Nat.cast_add_one, tapeOfList_ofNat, List.getElem?_append_right (by simp)]
      cases rest <;> simp
    have hupd : Function.update (tapeOfList l₀) (off : ℤ) val = tapeOfList l₁ := by
      cases rest with
      | nil =>
        simp [l₀, l₁, val, decBits, tapeOfList_append_single, Function.update_idem,
          Function.update_eq_self_iff, tapeOfList_ofNat]
      | cons b tl =>
        simpa only [l₀, l₁, val, decBits, List.length_replicate, List.head?_cons,
          Option.map_some] using tapeOfList_update_cons (List.replicate off true) (b :: tl)
            true false
    change (bitProbeTM M).runFrom
      (probeCfg (.decScan mode q' atRightBd) ip wT wP (tapeOfList l₀) (off : ℤ)) _ =
      probeCfg (.sim mode q' atRightBd) ip wT wP (tapeOfList l₁) 0
    rw [show off + 2 * borrowLen (true :: rest) + 4 = 1 + (1 + (1 + (off + 1))) by
        simp only [borrowLen]
        omega,
      runFrom_add, runFrom_one, step_probeCfg]
    simp only [bitProbeTr, probeCfg_workTapeSymbols_last, hwk1, apply_ctrWork_probeCfg,
      Option.elim_none, moveInputPos_zero, SignType.coe_one]
    rw [runFrom_add, runFrom_one, step_probeCfg]
    have hstep2 : (bitProbeTr M (.decPeek mode q' atRightBd) (inputAt V ip.val)
        (probeCfg (.decPeek mode q' atRightBd) ip wT wP (tapeOfList l₀)
          ((off : ℤ) + 1)).workTapeSymbols).apply
        (probeCfg (.decPeek mode q' atRightBd) ip wT wP (tapeOfList l₀) ((off : ℤ) + 1)) =
        probeCfg (.decWrite mode q' atRightBd val) ip wT wP (tapeOfList l₀) (off : ℤ) := by
      simp only [bitProbeTr, probeCfg_workTapeSymbols_last, hwk2]
      cases rest <;> simp [val]
    rw [hstep2, runFrom_add, runFrom_one, step_probeCfg]
    simp only [bitProbeTr, apply_ctrWork_probeCfg, Option.elim_some, hupd, moveInputPos_zero,
      SignType.coe_neg, SignType.coe_one, ← sub_eq_add_neg]
    simpa only [moveInputPos_zero] using bitProbeTM_ctrRewind M (inMv := 0)
      (fun _ _ _ h => by simp [bitProbeTr, h]) (fun _ _ h => by simp [bitProbeTr, h])
      off (by simp [l₁])

private theorem bitProbeTM_decBits_zero {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {w : List Bool} (mode : Bool) (j : ℕ) (c_M' : Cfg k Bool Q w) (q' : Q)
    {r : ℕ} (hr : 1 ≤ r) (hr' : r - 1 = j - c_M'.output.length) :
    ∃ t, (bitProbeTM M).runFrom
          (probeCfg (.decScan mode q' (decide (c_M'.inputPos.val = w.length + 1)))
            ⟨physInputPos w.length c_M'.inputPos, physInputPos_lt c_M'.inputPos⟩
            c_M'.workTapes c_M'.workTapePos (tapeOfList (Nat.bits r)) 0) t =
        simCfg mode j c_M' q' ∧
      t + 2 * bitsPhi (Nat.bits (j - c_M'.output.length)) ≤ 6 + 2 * bitsPhi (Nat.bits r) := by
  have hmem := true_mem_bits_of_pos r hr
  have hdec := bitProbeTM_decScan (V := virtWord w mode j) M mode q'
    (decide (c_M'.inputPos.val = w.length + 1))
    ⟨physInputPos w.length c_M'.inputPos, physInputPos_lt c_M'.inputPos⟩
    c_M'.workTapes c_M'.workTapePos (Nat.bits r) hmem 0
  have hphi := borrowLen_add_bitsPhi_decBits (Nat.bits r) hmem
  simp only [List.replicate_zero, List.nil_append, Nat.cast_zero, zero_add,
    decBits_bits r hr, hr'] at hdec hphi
  exact ⟨2 * borrowLen (Nat.bits r) + 4, hdec, by omega⟩

/-! ### 6. Phase 2: step-by-step simulation with amortized potential fuel -/

private theorem simCfg_symbols {k : ℕ} {Q : Type} {w : List Bool} (mode : Bool) (j : ℕ)
    (c_M : Cfg k Bool Q w) (q : Q) :
    (if decide (c_M.inputPos.val = w.length + 1) then none
        else inputAt (virtWord w mode j) (physInputPos w.length c_M.inputPos)) = c_M.inputSymbol ∧
    (fun i : Fin k => (simCfg mode j c_M q).workTapeSymbols (Fin.castSucc i)) =
      c_M.workTapeSymbols := by
  refine ⟨?_, funext fun i => by simp [simCfg, probeCfg, Cfg.workTapeSymbols]⟩
  rw [Cfg.inputSymbol_eq_inputAt]
  by_cases hright : c_M.inputPos.val = w.length + 1
  · simp [hright, inputAt]
  · simp only [hright, decide_false, Bool.false_eq_true, ↓reduceIte, physInputPos]
    rcases Nat.eq_zero_or_pos c_M.inputPos.val with hp0 | hppos
    · simp [hp0]
    · have hp_lt : c_M.inputPos.val - 1 < w.length := by
        have := c_M.inputPos.isLt
        omega
      rw [show 2 * c_M.inputPos.val = 2 * (c_M.inputPos.val - 1) + 2 by omega,
        inputAt_virtWord_odd hp_lt, inputAt, ite_eq_right hppos.ne',
        List.getElem?_eq_getElem hp_lt]

private theorem bitProbeTr_sim_eq {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {w : List Bool} (mode : Bool) (j : ℕ) (c_M : Cfg k Bool Q w) (q : Q) :
    let act := M.tr q c_M.inputSymbol c_M.workTapeSymbols
    let inp := inputAt (virtWord w mode j) (physInputPos w.length c_M.inputPos)
    bitProbeTr M (.sim mode q (decide (c_M.inputPos.val = w.length + 1))) inp
      (simCfg mode j c_M q).workTapeSymbols =
      match act.output, ((simCfg mode j c_M q).workTapeSymbols (Fin.last k)).isNone, act.state with
      | some outBit, true, _ => ⟨0, noopWork k, some (if mode then outBit else true), none⟩
      | _, _, none => ⟨0, noopWork k, some false, none⟩
      | _, _, some q' =>
        let mv := simMove mode q' (decide (c_M.inputPos.val = w.length + 1)) inp.isNone
          act.output.isSome act.inputTape
        ⟨mv.1, simWork act.workTapes, none, some mv.2⟩ := by
  obtain ⟨hInSym, hWkSym⟩ := simCfg_symbols mode j c_M q
  unfold bitProbeTr
  simp only [hInSym, hWkSym]

private theorem bitProbeTM_step_sim_live {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {w : List Bool} (mode : Bool) (j : ℕ) (c_M : Cfg k Bool Q w) {q q' : Q}
    (hnot_hit : ¬((M.tr q c_M.inputSymbol c_M.workTapeSymbols).output.isSome = true ∧
      ((simCfg mode j c_M q).workTapeSymbols (Fin.last k)).isNone = true))
    (hq' : (M.tr q c_M.inputSymbol c_M.workTapeSymbols).state = some q') :
    let act := M.tr q c_M.inputSymbol c_M.workTapeSymbols
    let mv := simMove mode q' (decide (c_M.inputPos.val = w.length + 1))
      (inputAt (virtWord w mode j) (physInputPos w.length c_M.inputPos)).isNone
      act.output.isSome act.inputTape
    (bitProbeTM M).step (simCfg mode j c_M q) =
      probeCfg mv.2
        (moveInputPos ⟨physInputPos w.length c_M.inputPos, physInputPos_lt c_M.inputPos⟩ mv.1)
        (act.apply c_M).workTapes (act.apply c_M).workTapePos
        (tapeOfList (Nat.bits (j - c_M.output.length))) 0 := by
  intro act mv
  have htr : bitProbeTr M (.sim mode q (decide (c_M.inputPos.val = w.length + 1)))
      (inputAt (virtWord w mode j) (physInputPos w.length c_M.inputPos))
      (simCfg mode j c_M q).workTapeSymbols =
      ⟨mv.1, simWork act.workTapes, none, some mv.2⟩ := by
    rw [bitProbeTr_sim_eq M mode j c_M q, hq']
    rcases hout : act.output with _ | ob
    · simp [mv, act, hout]
    · cases hcz : ((simCfg mode j c_M q).workTapeSymbols (Fin.last k)).isNone
      · simp [mv, act, hout]
      · exact absurd ⟨by simp [act, hout], hcz⟩ hnot_hit
  rw [simCfg, step_probeCfg]
  dsimp only
  rw [← simCfg, htr, simCfg, apply_simWork_apply]

@[local simp] private theorem step_stepLeft {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {V : List Bool} (mode : Bool) (q' : Q) (needDec : Bool)
    (ip : Fin (V.length + 2)) (wT : Fin k → ℤ → Option Bool) (wP : Fin k → ℤ)
    (ct : ℤ → Option Bool) (cp : ℤ) :
    (bitProbeTM M).step (probeCfg (.stepLeft mode q' needDec) ip wT wP ct cp) =
      probeCfg (afterMoveState mode q' false needDec) (moveInputPos ip (-1)) wT wP ct cp := by
  rw [step_probeCfg]
  simp [bitProbeTr, probeCfg]

@[local simp] private theorem step_stepRight {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {V : List Bool} (mode : Bool) (q' : Q) (needDec : Bool)
    (ip : Fin (V.length + 2)) (wT : Fin k → ℤ → Option Bool) (wP : Fin k → ℤ)
    (ct : ℤ → Option Bool) (cp : ℤ) :
    (bitProbeTM M).step (probeCfg (.stepRight mode q' needDec) ip wT wP ct cp) =
      if inputAt V ip.val == some true then
        probeCfg (afterMoveState mode q' false needDec) (moveInputPos ip 1) wT wP ct cp
      else probeCfg (afterMoveState mode q' true needDec) ip wT wP ct cp := by
  rw [step_probeCfg]
  unfold bitProbeTr
  split_ifs <;> simp [probeCfg]

private theorem inputAt_physInputPos_isNone {w : List Bool} {mode : Bool} {j : ℕ}
    {p : Fin (w.length + 2)} (hbd : p.val ≠ w.length + 1) :
    (inputAt (virtWord w mode j) (physInputPos w.length p)).isNone = decide (p.val = 0) := by
  rcases Nat.eq_zero_or_pos p.val with hp0 | hppos
  · simp [physInputPos, hp0]
  · have hp_lt : p.val - 1 < w.length := by
      have := p.isLt
      omega
    rw [physInputPos, ite_eq_right hbd, show 2 * p.val = 2 * (p.val - 1) + 2 by omega,
      inputAt_virtWord_odd hp_lt, decide_eq_false hppos.ne']
    rfl

private theorem probeCfg_move_done {k : ℕ} {Q : Type} {w : List Bool}
    {M : MultiTapeTM k Bool Q} {mode : Bool} {j : ℕ} {c_M c_M' : Cfg k Bool Q w}
    {q q' : Q} {needDec bd' : Bool} {d : ℕ} {ip' : Fin ((virtWord w mode j).length + 2)}
    (hd : d ≤ 2)
    (hr : (bitProbeTM M).runFrom (simCfg mode j c_M q) d =
      probeCfg (afterMoveState mode q' bd' needDec) ip' c_M'.workTapes c_M'.workTapePos
        (tapeOfList (Nat.bits (j - c_M.output.length))) 0)
    (hbd' : decide (c_M'.inputPos.val = w.length + 1) = bd')
    (hip' : ip'.val = physInputPos w.length c_M'.inputPos) :
    ∃ d ≤ 2, (bitProbeTM M).runFrom (simCfg mode j c_M q) d =
      probeCfg (afterMoveState mode q' (decide (c_M'.inputPos.val = w.length + 1)) needDec)
        ⟨physInputPos w.length c_M'.inputPos, physInputPos_lt c_M'.inputPos⟩
        c_M'.workTapes c_M'.workTapePos (tapeOfList (Nat.bits (j - c_M.output.length))) 0 :=
  ⟨d, hd, hr.trans (hbd' ▸ probeCfg_ip_eq hip')⟩

private theorem bitProbeTM_move_step {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {w : List Bool} (mode : Bool) (j : ℕ) (c_M : Cfg k Bool Q w) {q q' : Q}
    (hnot_hit : ¬((M.tr q c_M.inputSymbol c_M.workTapeSymbols).output.isSome = true ∧
      ((simCfg mode j c_M q).workTapeSymbols (Fin.last k)).isNone = true))
    (hq' : (M.tr q c_M.inputSymbol c_M.workTapeSymbols).state = some q') :
    let act := M.tr q c_M.inputSymbol c_M.workTapeSymbols
    let c_M' := act.apply c_M
    ∃ d ≤ 2, (bitProbeTM M).runFrom (simCfg mode j c_M q) d =
      probeCfg (afterMoveState mode q' (decide (c_M'.inputPos.val = w.length + 1))
          act.output.isSome)
        ⟨physInputPos w.length c_M'.inputPos, physInputPos_lt c_M'.inputPos⟩
        c_M'.workTapes c_M'.workTapePos
        (tapeOfList (Nat.bits (j - c_M.output.length))) 0 := by
  intro act c_M'
  let ip₀ : Fin ((virtWord w mode j).length + 2) := ⟨_, physInputPos_lt c_M.inputPos⟩
  have hstep := bitProbeTM_step_sim_live M mode j c_M hnot_hit hq'
  have hstep1 := ((bitProbeTM M).runFrom_one (simCfg mode j c_M q)).trans hstep
  have hstep2 : (bitProbeTM M).runFrom (simCfg mode j c_M q) 2 = _ :=
    congrArg (bitProbeTM M).step hstep
  have hvlen := length_virtWord w mode j
  have hp_lt := c_M.inputPos.isLt
  cases hm : act.inputTape with
  | zero =>
    exact probeCfg_move_done (Nat.le_succ 1) (by simpa [ip₀, c_M', act, hm, simMove] using hstep1)
      (by simp [c_M', Action.apply, hm]) (by simp [c_M', Action.apply, hm])
  | neg_one =>
    have hbd' : decide (c_M'.inputPos.val = w.length + 1) = false := by
      simpa [c_M', Action.apply, hm] using decide_moveInputPos_neg_eq c_M.inputPos
    by_cases hbd : c_M.inputPos.val = w.length + 1
    · exact probeCfg_move_done (Nat.le_succ 1)
        (by simpa [ip₀, c_M', act, hm, hbd, simMove] using hstep1) hbd'
        (by simp [val_moveInputPos_neg, c_M', Action.apply, hm, physInputPos_moveNeg, hbd])
    · rcases Nat.eq_zero_or_pos c_M.inputPos.val with hp0 | hppos
      · exact probeCfg_move_done (Nat.le_succ 1)
          (by simpa [ip₀, c_M', act, hm, hbd, hp0, physInputPos, simMove] using hstep1)
          hbd' (by simp [c_M', Action.apply, hm, physInputPos, hp0])
      · have hsym := (inputAt_physInputPos_isNone (mode := mode) (j := j) hbd).trans
          (decide_eq_false hppos.ne')
        exact probeCfg_move_done le_rfl
          (by simpa [ip₀, c_M', act, hm, hbd, hsym, simMove] using hstep2) hbd'
          (by simp [val_moveInputPos_neg, c_M', Action.apply, hm, physInputPos_moveNeg,
            hppos.ne', hbd, Nat.sub_sub])
  | one =>
    have hbd_pos : decide (c_M'.inputPos.val = w.length + 1) =
        decide (w.length ≤ c_M.inputPos.val) := by simp [c_M', Action.apply, hm]
    by_cases hbd : c_M.inputPos.val = w.length + 1
    · exact probeCfg_move_done (Nat.le_succ 1)
        (by simpa [ip₀, c_M', act, hm, hbd, simMove] using hstep1)
        (hbd_pos.trans (decide_eq_true (by omega)))
        (by simp [c_M', Action.apply, hm, physInputPos_movePos, hbd])
    · have hmv1 : (moveInputPos ip₀ 1).val = 2 * c_M.inputPos.val + 1 := by
        simp only [val_moveInputPos_pos, ip₀, physInputPos, ite_eq_right hbd]
        omega
      have hr2 : (bitProbeTM M).runFrom (simCfg mode j c_M q) 2 =
          if inputAt (virtWord w mode j) (moveInputPos ip₀ 1).val == some true then
            probeCfg (afterMoveState mode q' false act.output.isSome)
              (moveInputPos (moveInputPos ip₀ 1) 1) c_M'.workTapes c_M'.workTapePos
              (tapeOfList (Nat.bits (j - c_M.output.length))) 0
          else probeCfg (afterMoveState mode q' true act.output.isSome) (moveInputPos ip₀ 1)
            c_M'.workTapes c_M'.workTapePos (tapeOfList (Nat.bits (j - c_M.output.length))) 0 := by
        simpa [ip₀, c_M', act, hm, hbd, simMove] using hstep2
      rcases eq_or_lt_of_le (show c_M.inputPos.val ≤ w.length by omega) with hp_eq | hp_lt'
      · exact probeCfg_move_done le_rfl
          (by simpa only [hmv1, hp_eq, inputAt_virtWord_term, beq_iff_eq, Option.some.injEq,
            Bool.false_eq_true, ↓reduceIte] using hr2)
          (hbd_pos.trans (decide_eq_true (by omega)))
          (by simp [hmv1, c_M', Action.apply, hm, physInputPos, hp_eq])
      · exact probeCfg_move_done le_rfl
          (by simpa only [hmv1, inputAt_virtWord_even hp_lt', beq_self_eq_true, ↓reduceIte]
            using hr2)
          (hbd_pos.trans (decide_eq_false (by omega)))
          (by simp [val_moveInputPos_pos, hmv1, c_M', Action.apply, hm, physInputPos, hp_lt'.ne,
            hp_lt'.le, Nat.mul_add,
            show 2 * c_M.inputPos.val < (virtWord w mode j).length by omega])

private theorem simCfg_ctr_isNone {k : ℕ} {Q : Type} {w : List Bool}
    (mode : Bool) (j : ℕ) (c_M : Cfg k Bool Q w) (q : Q) :
    ((simCfg mode j c_M q).workTapeSymbols (Fin.last k)).isNone = true ↔
      j - c_M.output.length = 0 := by
  simp [simCfg, tapeOfList_zero, Option.isNone_iff_eq_none, List.head?_eq_none_iff]

private theorem runFrom_simCfg_halt {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {w : List Bool} (mode : Bool) (j : ℕ) (c_M : Cfg k Bool Q w) (q : Q) (b : Bool)
    {fuel : ℕ} (hfuel : 1 ≤ fuel)
    (htr : bitProbeTr M (.sim mode q (decide (c_M.inputPos.val = w.length + 1)))
      (inputAt (virtWord w mode j) (physInputPos w.length c_M.inputPos))
      (simCfg mode j c_M q).workTapeSymbols = ⟨0, noopWork k, some b, none⟩) :
    ((bitProbeTM M).runFrom (simCfg mode j c_M q) fuel).Halted ∧
      ((bitProbeTM M).runFrom (simCfg mode j c_M q) fuel).output = [b] := by
  have h1 : (bitProbeTM M).step (simCfg mode j c_M q) =
      { simCfg mode j c_M q with state := none, output := [b] } := by
    rw [simCfg, step_probeCfg]
    dsimp only
    rw [← simCfg, htr]
    simp [simCfg, probeCfg]
  have hh1 : ((bitProbeTM M).runFrom (simCfg mode j c_M q) 1).Halted := by
    rw [runFrom_one, h1]
  rw [(bitProbeTM M).runFrom_eq_of_halt _ hfuel hh1, runFrom_one, h1]
  exact ⟨rfl, rfl⟩

private theorem bitProbeTM_phase2 {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    (w : List Bool) (mode : Bool) (j : ℕ) (s : ℕ) :
    ∀ (c_M : Cfg k Bool Q w) (q : Q),
      c_M.state = some q → c_M.output.length ≤ j → (M.runFrom c_M s).Halted →
      let finalOut := (M.runFrom c_M s).output
      let fuel := 10 * s + 2 * bitsPhi (Nat.bits (j - c_M.output.length))
      ((bitProbeTM M).runFrom (simCfg mode j c_M q) fuel).Halted ∧
        ((bitProbeTM M).runFrom (simCfg mode j c_M q) fuel).output =
          [if mode then finalOut.getD j false else decide (j < finalOut.length)] := by
  induction s with
  | zero => exact fun _ _ hm _ hhalt => absurd hhalt (by simp [runFrom, Cfg.Halted, hm])
  | succ s ih =>
    intro c_M q hm ho hhalt finalOut fuel
    let act := M.tr q c_M.inputSymbol c_M.workTapeSymbols
    have hrun_M : M.runFrom c_M (s + 1) = M.runFrom (act.apply c_M) s := by
      rw [show s + 1 = 1 + s by omega, runFrom_add, runFrom_one, step_of_state hm]
    by_cases hhit : act.output.isSome = true ∧
        ((simCfg mode j c_M q).workTapeSymbols (Fin.last k)).isNone = true
    · obtain ⟨outBit, houtBit⟩ := Option.isSome_iff_exists.mp hhit.1
      have hj_eq : c_M.output.length = j :=
        Nat.le_antisymm ho (Nat.sub_eq_zero_iff_le.mp ((simCfg_ctr_isNone mode j c_M q).mp hhit.2))
      obtain ⟨suf, hsuf, -⟩ := M.exists_output_suffix (act.apply c_M) s
      have hfinalOut : finalOut = c_M.output ++ outBit :: suf := by
        simpa [finalOut, hrun_M, Action.apply, houtBit] using hsuf
      simpa [hfinalOut, hj_eq, List.getD_eq_getElem?_getD, List.getElem?_append_right] using
        runFrom_simCfg_halt M mode j c_M q (if mode then outBit else true) (by omega)
          (by rw [bitProbeTr_sim_eq, houtBit, hhit.2])
    · have hrem_pos {ob : Bool} (hout : act.output = some ob) : 1 ≤ j - c_M.output.length :=
        by_contra fun h0 => hhit ⟨by simp [hout], (simCfg_ctr_isNone mode j c_M q).mpr (by omega)⟩
      rcases hq' : act.state with _ | q'
      · have hfo : finalOut = c_M.output ++ act.output.toList :=
          congrArg Cfg.output (hrun_M.trans (M.runFrom_eq_of_halt _ (Nat.zero_le s) hq'))
        have hlen_le : finalOut.length ≤ j := by
          rcases hout : act.output with _ | ob
          · simp [hfo, hout, ho]
          · exact (by simp [hfo, hout] : finalOut.length = c_M.output.length + 1).trans_le
              (Nat.succ_le_of_lt (Nat.sub_pos_iff_lt.mp (hrem_pos hout)))
        simpa only [List.getD_eq_default finalOut false hlen_le,
          decide_eq_false (by omega : ¬j < finalOut.length), ite_self] using
          runFrom_simCfg_halt M mode j c_M q false (by omega) (by
            rw [bitProbeTr_sim_eq, hq']
            rcases hout : act.output with _ | ob
            · rfl
            · simp [Bool.eq_false_iff.mpr fun h => hhit ⟨by simp [hout], h⟩])
      · obtain ⟨d, hd_le, hmv⟩ := bitProbeTM_move_step M mode j c_M hhit hq'
        let c_M' := act.apply c_M
        suffices ∃ t, (bitProbeTM M).runFrom (simCfg mode j c_M q) t = simCfg mode j c_M' q' ∧
            c_M'.output.length ≤ j ∧
            t + (10 * s + 2 * bitsPhi (Nat.bits (j - c_M'.output.length))) ≤ fuel by
          obtain ⟨t, hcfg', ho', ht⟩ := this
          obtain ⟨hhalt_ih, hout_ih⟩ := ih c_M' q' hq' ho' (hrun_M ▸ hhalt)
          rw [(bitProbeTM M).runFrom_eq_of_halt _ ht (by rwa [runFrom_add, hcfg']), runFrom_add,
            hcfg']
          exact ⟨hhalt_ih, by simpa only [finalOut, hrun_M] using hout_ih⟩
        rcases hout : act.output with _ | outBit
        · have hout_eq : c_M'.output = c_M.output := by simp [c_M', Action.apply, hout]
          exact ⟨d, by simpa only [simCfg, afterMoveState, hout_eq, Option.isSome_none,
            Bool.false_eq_true, ↓reduceIte,
            show (M.tr q c_M.inputSymbol c_M.workTapeSymbols).output = none from hout] using hmv,
            hout_eq ▸ ho, hout_eq.symm ▸ by omega⟩
        · have hlen' : c_M'.output.length = c_M.output.length + 1 := by
            simp [c_M', Action.apply, hout]
          have hrem := hrem_pos hout
          obtain ⟨t_d, hdec, hphi⟩ := bitProbeTM_decBits_zero M mode j c_M' q' hrem (by omega)
          refine ⟨d + t_d, ?_, by omega, by omega⟩
          rw [runFrom_add, hmv]
          simpa only [afterMoveState, Option.isSome_some, ↓reduceIte,
            show (M.tr q c_M.inputSymbol c_M.workTapeSymbols).output = some outBit from hout] using
            hdec

/-- Linear halting clock for `bitProbeTM M` on `virtWord w mode j` when `M` halts on `w` in `T`
steps. -/
@[expose] def bitProbeClock (N J T : ℕ) : ℕ :=
  4 * N + 9 * J + 10 * T + 8

/-- Exact halting time and single-bit output specification of `bitProbeTM M` on `virtWord w mode j`
for every `w`, `mode`, `j`, and source halting time `T`. -/
theorem bitProbeTM_spec {k : ℕ} {Q : Type} (M : MultiTapeTM k Bool Q)
    {w : List Bool} {T : ℕ} (hhalt : (M.runFrom (Cfg.init M.q₀ w) T).Halted)
    (mode : Bool) (j : ℕ) :
    let V := virtWord w mode j
    let clk := bitProbeClock w.length (encNat j).length T
    ((bitProbeTM M).runFrom (Cfg.init (bitProbeTM M).q₀ V) clk).Halted ∧
      ((bitProbeTM M).runFrom (Cfg.init (bitProbeTM M).q₀ V) clk).output =
        [if mode then ((M.runFrom (Cfg.init M.q₀ w) T).output).getD j false
          else decide (j < ((M.runFrom (Cfg.init M.q₀ w) T).output).length)] := by
  intro V clk
  have hp2 := bitProbeTM_phase2 M w mode j T (Cfg.init M.q₀ w) M.q₀ rfl (Nat.zero_le j) hhalt
  simp only [Cfg.init, List.length_nil, Nat.sub_zero] at hp2
  have hphi : bitsPhi (Nat.bits j) ≤ 3 * (encNat j).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact bitsPhi_bits_le j
  have hle : (4 * w.length + 3 * (encNat j).length + 8) +
      (10 * T + 2 * bitsPhi (Nat.bits j)) ≤ clk := by
    dsimp only [clk, bitProbeClock]
    omega
  have hq0 : (bitProbeTM M).q₀ = .scanEven := rfl
  have h1 := bitProbeTM_phase1 M w mode j
  have hhalted : ((bitProbeTM M).runFrom (Cfg.init .scanEven V)
      ((4 * w.length + 3 * (encNat j).length + 8) +
        (10 * T + 2 * bitsPhi (Nat.bits j)))).Halted := by
    rw [runFrom_add, h1]
    exact hp2.1
  rw [hq0, (bitProbeTM M).runFrom_eq_of_halt _ hle hhalted, runFrom_add, h1]
  exact hp2

end Turing.MultiTapeTM.BlockPebbling
