/-
Copyright (c) 2026 András Z. Salamon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: András Z. Salamon
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.AlphabetReduction.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.InputMap
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.CopyBlock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run.FirstStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# One round of the alphabet-reduction machine

A configuration `c'` of `Turing.MultiTapeTM.alphabetReduce tm ι b` on input `x` represents a
configuration `c` of `tm` on input `x.map ι` (`Turing.MultiTapeTM.AlphabetReduction.Represents`)
when both are in the same state of `tm`, at the start of a round, with the same input head
position and the output of `c` mapped back by `ι`, and each work tape of `c'` holds the blocks of
the corresponding work tape of `c`, with its head on the first cell of the block of the head of
`c`.

## Main results

* `Turing.MultiTapeTM.AlphabetReduction.represents_init`: initial configurations represent each
  other.
* `Turing.MultiTapeTM.AlphabetReduction.round`: from a represented running configuration, a round
  of `3 * w` steps reaches a configuration representing the next one, or halts with its output.
* `Turing.MultiTapeTM.AlphabetReduction.sim_runFrom`: the same for `t` rounds, used for the time
  bound and the output.
* `Turing.MultiTapeTM.AlphabetReduction.round_workTapePos`: during a round each work head stays
  within `w` cells of the start of the block of the head of `tm`.
* `Turing.MultiTapeTM.AlphabetReduction.workTapePos_runFrom_mem`: the same for `t` rounds, used
  for the space bound.

The configurations inside a round, and the lemmas about them, are private.
-/

@[expose] public section

namespace Turing.MultiTapeTM.AlphabetReduction

variable {k w : ℕ} {Γ Q : Type*}

/-- The tape `T` holds the blocks of the cells of `G`. -/
def BlockRel (b : BlockCode Γ w) (T : ℤ → Option Bool) (G : ℤ → Option Γ) : Prop :=
  ∀ (p : ℤ) (r : Fin w), T (w * p + r) = b.enc (G p) r

/-- The tape `T` with the cells from `m` on of the block starting at `base` rewritten by the write
instruction `wr`: the interval `[base + m, base + w)` is replaced (`CopyBlock.writeBlock`). -/
private def blockTape (b : BlockCode Γ w) (T : ℤ → Option Bool) (base : ℤ) (wr : Option (Option Γ))
    (m : ℕ) : ℤ → Option Bool :=
  match wr with
  | none => T
  | some a => CopyBlock.writeBlock T (base + m)
    (fun d => if h : (d + m).toNat < w then b.enc a ⟨(d + m).toNat, h⟩ else none) (w - m)

/-- The cells of `blockTape`, by their offset in the block. -/
private lemma blockTape_some (b : BlockCode Γ w) (T : ℤ → Option Bool) (base : ℤ) (a : Option Γ)
    (m : ℕ) : blockTape b T base (some a) m = fun z =>
      if h : base + m ≤ z ∧ (z - base).toNat < w then b.enc a ⟨(z - base).toNat, h.2⟩ else T z := by
  funext z
  simp only [blockTape, CopyBlock.writeBlock]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 3; ring)

/-- How far a head of `tm` moving by `d` has moved after `c` steps of the move phase. -/
private def disp (w c : ℕ) : SignType → ℤ
  | .neg => -(min c (w - 1) : ℕ)
  | .zero => (min c 1 : ℕ)
  | .pos => c

variable [NeZero w] {tm : MultiTapeTM k Γ Q} {ι : Bool ↪ Γ} {b : BlockCode Γ w} {x : List Bool}

/-- The configuration `c'` represents the configuration `c` of `tm`; see the module docstring. -/
structure Represents (b : BlockCode Γ w) (ι : Bool ↪ Γ) (c : Cfg k Γ Q (x.map ι))
    (c' : Cfg k Bool (State k w Γ Q) x) : Prop where
  state : c'.state = c.state.map fun q => .read q 0 emptyBuf
  inputPos : (c'.inputPos : ℕ) = c.inputPos
  workTapes : ∀ i, BlockRel b (c'.workTapes i) (c.workTapes i)
  workTapePos : ∀ i, c'.workTapePos i = w * c.workTapePos i
  output : c'.output = c.output.filterMap (Function.partialInv ι)

/-- The configuration `c'` represents `c`, or both have halted with corresponding outputs. -/
def Sim (b : BlockCode Γ w) (ι : Bool ↪ Γ) (c : Cfg k Γ Q (x.map ι))
    (c' : Cfg k Bool (State k w Γ Q) x) : Prop :=
  Represents b ι c c' ∨
    c.state = none ∧ c'.state = none ∧ c'.output = c.output.filterMap (Function.partialInv ι)

lemma represents_init : Represents b ι (tm.initCfg (x.map ι)) ((tm.alphabetReduce ι b).initCfg x) :=
  { state := rfl
    inputPos := rfl
    workTapes := fun i p r => by simp [MultiTapeNTM.initCfg, b.enc_none]
    workTapePos := fun i => by simp [MultiTapeNTM.initCfg]
    output := rfl }

/-- A step of the simulator from a running configuration. -/
private lemma step_eq (c' : Cfg k Bool (State k w Γ Q) x) {s : State k w Γ Q}
    (hs : c'.state = some s) :
    (tm.alphabetReduce ι b).step c' =
      (transition tm ι b s c'.inputSymbol c'.workTapeSymbols).apply c' := by
  rw [step_of_state hs, alphabetReduce, tr_ofTr]

/-! ### The read phase -/

/-- The configuration about to read cell `j` of each block, from the start `c'` of the round. -/
private def readCfg (c' : Cfg k Bool (State k w Γ Q) x) (q : Q) (j : ℕ) (hj : j < w) :
    Cfg k Bool (State k w Γ Q) x :=
  { c' with
    state := some (.read q ⟨j, hj⟩ fun i r =>
      if r.val < j then c'.workTapes i (c'.workTapePos i + r) else none)
    workTapePos := fun i => c'.workTapePos i + j }

private lemma readCfg_zero (c' : Cfg k Bool (State k w Γ Q) x) {q : Q}
    (h : c'.state = some (.read q 0 emptyBuf)) :
    readCfg c' q 0 (NeZero.pos w) = c' := by
  refine Cfg.ext ?_ rfl rfl (funext fun i => by simp [readCfg]) rfl
  simp only [readCfg, h]
  rfl

private lemma step_readCfg (c' : Cfg k Bool (State k w Γ Q) x) (q : Q) (j : ℕ) (hj : j + 1 < w) :
    (tm.alphabetReduce ι b).step (readCfg c' q j (by omega)) = readCfg c' q (j + 1) hj := by
  rw [step_eq _ rfl]
  simp only [transition, hj, ↓reduceDIte]
  refine Cfg.ext ?_ (by simp [readCfg]) (by simp [readCfg]) (funext fun i => ?_)
    (by simp [readCfg])
  · simp only [Action.apply_state, readCfg, Option.some.injEq, State.read.injEq, true_and]
    funext i r
    by_cases hr : r = ⟨j, by omega⟩
    · subst hr
      simp [Cfg.workTapeSymbols]
    · have : r.val ≠ j := fun h => hr (Fin.ext h)
      simp only [ne_eq, hr, not_false_eq_true, Function.update_of_ne]
      congr 1
      exact propext (by omega)
  · simp [readCfg, SignType.cast]
    omega

private lemma runFrom_readCfg (c' : Cfg k Bool (State k w Γ Q) x) (q : Q) (j : ℕ) (hj : j < w) :
    (tm.alphabetReduce ι b).runFrom (readCfg c' q 0 (NeZero.pos w)) j = readCfg c' q j hj := by
  induction j with
  | zero => rfl
  | succ j ih => rw [runFrom_succ, ih (by omega), step_readCfg]

/-! ### Writing the new blocks -/

omit [NeZero w] in
/-- Rewriting the cells of a block from `w` on rewrites an empty suffix, which leaves the tape
unchanged. -/
private lemma blockTape_width (T : ℤ → Option Bool) (base : ℤ) (wr : Option (Option Γ)) :
    blockTape b T base wr w = T := by
  cases wr with
  | none => rfl
  | some a => simp only [blockTape, Nat.sub_self, CopyBlock.writeBlock_zero]

/-- The work tape after a write instruction at a position. -/
private def applyWrite {S : Type*} (T : ℤ → Option S) (pos : ℤ) : Option (Option S) → ℤ → Option S
  | none => T
  | some s => Function.update T pos s

omit [NeZero w] in
private lemma apply_workTapes {S St : Type*} {inp : List S} (a : Action k S St)
    (cfg : Cfg k S St inp) (i : Fin k) :
    (a.apply cfg).workTapes i =
      applyWrite (cfg.workTapes i) (cfg.workTapePos i) (a.workTapes i).1 := by
  simp only [Action.apply_workTapes]
  split <;> simp_all [applyWrite]

omit [NeZero w] in
/-- Writing cell `m` of a block. -/
private lemma applyWrite_writeCell (T : ℤ → Option Bool) (base : ℤ) (wr : Option (Option Γ)) (m : ℕ)
    (hm : m < w) :
    applyWrite (blockTape b T base wr (m + 1)) (base + m) (writeCell b wr ⟨m, hm⟩) =
      blockTape b T base wr m := by
  cases wr with
  | none => rfl
  | some a =>
    funext z
    simp only [applyWrite, writeCell, Option.map_some, blockTape_some]
    by_cases hz : z = base + m
    · subst hz
      simp only [Function.update_self]
      split_ifs with h
      · congr
        omega
      · omega
    · rw [Function.update_of_ne hz]
      split_ifs <;> first | rfl | omega

/-- A configuration after the decision step of a round that started at `c'`: in state `s`, with
input head `ip`, output `out`, the cells from `m` on of each new block written, and heads at
`pos`. -/
private def postCfg (b : BlockCode Γ w) (c' : Cfg k Bool (State k w Γ Q) x)
    (s : Option (State k w Γ Q)) (ip : Fin (x.length + 2)) (out : List Bool)
    (wr : Fin k → Option (Option Γ)) (m : ℕ) (pos : Fin k → ℤ) : Cfg k Bool (State k w Γ Q) x :=
  ⟨s, ip, fun i => blockTape b (c'.workTapes i) (c'.workTapePos i) (wr i) m, pos, out⟩

private lemma step_write (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q) (j : ℕ) (hj : j < w)
    (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType) (ip : Fin (x.length + 2))
    (out : List Bool) :
    (tm.alphabetReduce ι b).step
        (postCfg b c' (some (.write q' ⟨j, hj⟩ wr d)) ip out wr (j + 1)
          fun i => c'.workTapePos i + j) =
      postCfg b c' (some (afterWrite q' ⟨j, hj⟩ wr d)) ip out wr j
        fun i => c'.workTapePos i + j - 1 := by
  rw [step_eq _ rfl]
  refine Cfg.ext rfl (by simp [transition, postCfg]) (funext fun i => ?_)
    (funext fun i => by simp [transition, postCfg, SignType.cast]; omega)
    (by simp [transition, postCfg])
  rw [apply_workTapes]
  exact applyWrite_writeCell _ _ _ _ hj

/-- The write phase: `l` steps after the cells from `m + l` on of each new block are written, the
cells from `m` on are. -/
private lemma runFrom_afterWrite (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q)
    (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType) (ip : Fin (x.length + 2))
    (out : List Bool) (l m n : ℕ) (h : m + l = n) (hn : n < w) :
    (tm.alphabetReduce ι b).runFrom
        (postCfg b c' (some (afterWrite q' ⟨n, hn⟩ wr d)) ip out wr n
          fun i => c'.workTapePos i + n - 1) l =
      postCfg b c' (some (afterWrite q' ⟨m, by omega⟩ wr d)) ip out wr m
        fun i => c'.workTapePos i + m - 1 := by
  induction l generalizing m n with
  | zero =>
    subst h
    rfl
  | succ l ih =>
    obtain rfl : n = m + l + 1 := by omega
    have hw : afterWrite q' ⟨m + l + 1, hn⟩ wr d = .write q' ⟨m + l, by omega⟩ wr d := by
      simp [afterWrite]
    have hp : (fun i => c'.workTapePos i + ((m + l + 1 : ℕ) : ℤ) - 1) =
        fun i => c'.workTapePos i + ((m + l : ℕ) : ℤ) := by
      funext i
      push_cast
      ring
    rw [runFrom_succ_eq_step, hw, hp, step_write, ih m (m + l) rfl]

/-! ### Moving the heads -/

/-- The configuration after `c` steps of the move phase. -/
private def moveCfg (b : BlockCode Γ w) (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q) (c : ℕ)
    (hc : c < w + 1) (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType)
    (ip : Fin (x.length + 2)) (out : List Bool) : Cfg k Bool (State k w Γ Q) x :=
  postCfg b c' (some (.move q' ⟨c, hc⟩ d)) ip out wr 0
    fun i => c'.workTapePos i - 1 + disp w c (d i)

omit [NeZero w] in
private lemma disp_succ (c : ℕ) (hc : c < w + 1) (s : SignType) :
    disp w c s + (moveStep w ⟨c, hc⟩ s : ℤ) = disp w (c + 1) s := by
  cases s <;> simp only [disp, moveStep] <;> (try split_ifs) <;> simp [SignType.cast] <;> omega

private lemma step_moveCfg (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q) (c : ℕ) (hc : c < w)
    (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType) (ip : Fin (x.length + 2))
    (out : List Bool) :
    (tm.alphabetReduce ι b).step (moveCfg b c' q' c (by omega) wr d ip out) =
      moveCfg b c' q' (c + 1) (by omega) wr d ip out := by
  rw [step_eq _ rfl]
  refine Cfg.ext ?_ (by simp [transition, moveCfg, postCfg])
    (by simp [transition, moveCfg, postCfg])
    (funext fun i => ?_) (by simp [transition, moveCfg, postCfg])
  · simp [transition, moveCfg, postCfg, show c ≠ w by omega]
  · simp only [moveCfg, postCfg, transition, Action.apply_workTapePos]
    rw [← disp_succ c (by omega)]
    ring

private lemma runFrom_moveCfg (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q)
    (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType) (ip : Fin (x.length + 2))
    (out : List Bool) (c : ℕ) (hc : c < w + 1) :
    (tm.alphabetReduce ι b).runFrom (moveCfg b c' q' 0 (by omega) wr d ip out) c =
      moveCfg b c' q' c hc wr d ip out := by
  induction c with
  | zero => rfl
  | succ c ih => rw [runFrom_succ, ih (by omega), step_moveCfg c' q' c (by omega)]

private lemma step_moveCfg_last (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q)
    (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType) (ip : Fin (x.length + 2))
    (out : List Bool) :
    (tm.alphabetReduce ι b).step (moveCfg b c' q' w (by omega) wr d ip out) =
      postCfg b c' (some (.read q' 0 emptyBuf)) ip out wr 0
        fun i => c'.workTapePos i - 1 + disp w (w + 1) (d i) := by
  rw [step_eq _ rfl]
  refine Cfg.ext ?_ (by simp [transition, moveCfg, postCfg])
    (by simp [transition, moveCfg, postCfg])
    (funext fun i => ?_) (by simp [transition, moveCfg, postCfg])
  · simp [transition, moveCfg, postCfg]
  · simp only [moveCfg, postCfg, transition, Action.apply_workTapePos]
    rw [← disp_succ w (by omega)]
    ring

/-! ### The decision step -/

omit [NeZero w] in
private lemma readCfg_inputSymbol (c' : Cfg k Bool (State k w Γ Q) x) (q : Q) (j : ℕ) (hj : j < w) :
    (readCfg c' q j hj).inputSymbol = c'.inputSymbol :=
  rfl

/-- The decision step of a round: it reads the last cell of each block, takes the action `a` of
`tm`, and writes the last cell of each new block. -/
private lemma step_decide {c : Cfg k Γ Q (x.map ι)} {c' : Cfg k Bool (State k w Γ Q) x} {q : Q}
    (hR : Represents b ι c c') (n : ℕ) (hn : n + 1 = w) (a : Action k Γ Q)
    (ha : a = tm.tr q c.inputSymbol c.workTapeSymbols) :
    (tm.alphabetReduce ι b).step (readCfg c' q n (by omega)) =
      postCfg b c'
        (a.state.map fun q' => afterWrite q' ⟨n, by omega⟩ (fun i => (a.workTapes i).1)
          fun i => (a.workTapes i).2)
        (moveInputPos c'.inputPos a.inputTape)
        (c'.output ++ (a.output.bind (Function.partialInv ι)).toList)
        (fun i => (a.workTapes i).1) n (fun i => c'.workTapePos i + n - 1) := by
  have hbuf : ∀ i, Function.update
      (fun r : Fin w => if r.val < n then c'.workTapes i (c'.workTapePos i + r) else none)
      ⟨n, by omega⟩ (c'.workTapes i (c'.workTapePos i + n)) = b.enc (c.workTapeSymbols i) := by
    intro i
    funext r
    have hblock := hR.workTapes i (c.workTapePos i) r
    rw [← hR.workTapePos i] at hblock
    by_cases hr : r = ⟨n, by omega⟩
    · subst hr
      simpa [Cfg.workTapeSymbols] using hblock
    · have hlt : r.val < n := by
        have := r.isLt
        have : r.val ≠ n := fun h => hr (Fin.ext h)
        omega
      simpa [Function.update_of_ne hr, hlt, Cfg.workTapeSymbols] using hblock
  have hact :
      tm.tr q (c'.inputSymbol.map ι) (fun i => b.dec (b.enc (c.workTapeSymbols i))) = a := by
    simp only [BlockCode.dec_enc, ha, InputMap.inputSymbol_map_of_inputPos_eq ι hR.inputPos.symm]
  rw [step_eq _ rfl]
  have hlast : ¬(n + 1 < w) := by omega
  simp only [transition, hlast, ↓reduceDIte, readCfg_inputSymbol]
  rw [show (readCfg c' q n (by omega)).workTapeSymbols =
      fun i => c'.workTapes i (c'.workTapePos i + n) from rfl]
  simp only [readCfg, hbuf, hact]
  refine Cfg.ext rfl rfl (funext fun i => ?_) (funext fun i => ?_) rfl
  · rw [apply_workTapes]
    have := applyWrite_writeCell (b := b) (c'.workTapes i) (c'.workTapePos i) (a.workTapes i).1 n
      (by omega)
    rw [hn, blockTape_width] at this
    exact this
  · simp [postCfg, SignType.cast]
    omega

private lemma runFrom_afterDecision (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q)
    (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType) (ip : Fin (x.length + 2))
    (out : List Bool) (n : ℕ) (hn : n < w) :
    (tm.alphabetReduce ι b).runFrom
        (postCfg b c' (some (afterWrite q' ⟨n, hn⟩ wr d)) ip out wr n
          fun i => c'.workTapePos i + n - 1) n =
      postCfg b c' (some (.move q' 0 d)) ip out wr 0 fun i => c'.workTapePos i - 1 := by
  rw [runFrom_afterWrite c' q' wr d ip out n 0 n (Nat.zero_add n) hn]
  simp [afterWrite]

omit [NeZero w] in
private lemma moveCfg_zero (c' : Cfg k Bool (State k w Γ Q) x) (q' : Q)
    (wr : Fin k → Option (Option Γ)) (d : Fin k → SignType) (ip : Fin (x.length + 2))
    (out : List Bool) :
    moveCfg b c' q' 0 (by omega) wr d ip out =
      postCfg b c' (some (.move q' 0 d)) ip out wr 0 fun i => c'.workTapePos i - 1 := by
  simp only [moveCfg]
  congr 2
  funext i
  cases d i <;> simp [disp]

/-! ### A whole round -/

omit [NeZero w] in
private lemma eq_of_mem_block {p p' : ℤ} {r : ℕ} (hr : r < w) (h₁ : w * p ≤ w * p' + r)
    (h₂ : w * p' + r - w * p < w) : p' = p := by
  rcases lt_trichotomy p' p with h | h | h
  · have : w * p' + w ≤ w * p := by nlinarith
    have : (r : ℤ) < w := by exact_mod_cast hr
    linarith
  · exact h
  · have : w * p + w ≤ w * p' := by nlinarith
    have : (0 : ℤ) ≤ r := by positivity
    linarith

omit [NeZero w] in
/-- Rewriting a whole block of a tape holding blocks. -/
private lemma blockRel_blockTape {T : ℤ → Option Bool} {G : ℤ → Option Γ} (h : BlockRel b T G)
    (p : ℤ) (wr : Option (Option Γ)) :
    BlockRel b (blockTape b T (w * p) wr 0) (applyWrite G p wr) := by
  intro p' r
  cases wr with
  | none => exact h p' r
  | some a =>
    simp only [blockTape_some, applyWrite]
    have hr : (r : ℤ) < w := by exact_mod_cast r.isLt
    split_ifs with hc
    · have hz0 : 0 ≤ w * p' + r - w * p := by linarith [hc.1]
      have hz : (((w * p' + r - w * p).toNat : ℕ) : ℤ) = w * p' + r - w * p :=
        Int.toNat_of_nonneg hz0
      have hlt : w * p' + r - w * p < w := by
        have := hc.2
        omega
      obtain rfl := eq_of_mem_block r.isLt (by linarith [hc.1]) hlt
      simp only [Function.update_self]
      congr
      omega
    · have hp : p' ≠ p := by
        rintro rfl
        apply hc
        refine ⟨by simp, ?_⟩
        simp
      rw [Function.update_of_ne hp]
      exact h p' r

omit [NeZero w] in
private lemma disp_full (hw : 0 < w) (s : SignType) : disp w (w + 1) s - 1 = w * (s : ℤ) := by
  cases s with
  | zero => simp [disp, SignType.cast]
  | neg => simp [disp, SignType.cast]; omega
  | pos => simp [disp, SignType.cast]

private lemma disp_bounds {c : ℕ} (hc : c ≤ w + 1) (s : SignType) :
    1 - (w : ℤ) ≤ disp w c s ∧ disp w c s ≤ w + 1 := by
  have := NeZero.pos w
  cases s <;> simp only [disp] <;> omega

/-- **One round.** From a configuration representing a running configuration `c` of `tm`, the
simulator reaches in `3 * w` steps a configuration representing the next configuration of `tm`,
or halts with the corresponding output when `tm` halts. -/
theorem round {c : Cfg k Γ Q (x.map ι)} {c' : Cfg k Bool (State k w Γ Q) x} {q : Q}
    (hR : Represents b ι c c') (hq : c.state = some q) :
    Sim b ι (tm.step c) ((tm.alphabetReduce ι b).runFrom c' (3 * w)) := by
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = w := ⟨w - 1, by have := NeZero.pos w; omega⟩
  have hc' : c'.state = some (.read q 0 emptyBuf) := by rw [hR.state, hq]; rfl
  set a := tm.tr q c.inputSymbol c.workTapeSymbols with ha
  rw [show 3 * w = n + (1 + (n + (w + 1))) by omega, runFrom_add, ← readCfg_zero c' hc',
    runFrom_readCfg c' q n (by omega), runFrom_add, runFrom_one, step_decide hR n hn a ha,
    step_of_state hq, ← ha]
  have hout : c'.output ++ (a.output.bind (Function.partialInv ι)).toList =
      (a.apply c).output.filterMap (Function.partialInv ι) := by
    simp [hR.output, List.filterMap_eq_flatMap_toList, Option.toList_bind, Function.comp_def]
  cases hs : a.state with
  | none =>
    right
    rw [runFrom_eq_of_halt _ _ (Nat.zero_le _) (by simp [postCfg, runFrom])]
    simp only [runFrom, Function.iterate_zero, id_eq]
    exact ⟨by simp [hs], by simp [postCfg], by simpa [postCfg] using hout⟩
  | some q' =>
    left
    simp only [Option.map_some]
    rw [runFrom_add, runFrom_afterDecision, ← moveCfg_zero, runFrom_add,
      runFrom_moveCfg _ _ _ _ _ _ w (by omega), runFrom_one, step_moveCfg_last]
    refine ⟨by simp [postCfg, hs], ?_, fun i => ?_, fun i => ?_, by simpa [postCfg] using hout⟩
    · simp only [postCfg, Action.apply_inputPos]
      rw [val_moveInputPos_eq_moveInputPosNat, val_moveInputPos_eq_moveInputPosNat, hR.inputPos]
      simp
    · simp only [postCfg]
      rw [apply_workTapes, hR.workTapePos i]
      exact blockRel_blockTape (hR.workTapes i) _ _
    · simp only [postCfg, Action.apply_workTapePos, hR.workTapePos i]
      have := disp_full (NeZero.pos w) (a.workTapes i).2
      linarith

/-! ### Whole runs -/

/-- **The simulation.** After `t` steps of `tm` and `3 * w * t` steps of the simulator, the
configurations still correspond. -/
theorem sim_runFrom {c : Cfg k Γ Q (x.map ι)} {c' : Cfg k Bool (State k w Γ Q) x}
    (h : Sim b ι c c') (t : ℕ) :
    Sim b ι (tm.runFrom c t) ((tm.alphabetReduce ι b).runFrom c' (3 * w * t)) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [runFrom_succ, show 3 * w * (t + 1) = 3 * w * t + 3 * w by ring, runFrom_add]
    rcases ih with hR | ⟨hs, hs', hout⟩
    · cases hq : (tm.runFrom c t).state with
      | some q => exact round hR hq
      | none =>
        have hs' : ((tm.alphabetReduce ι b).runFrom c' (3 * w * t)).state = none := by
          rw [hR.state, hq]
          rfl
        right
        rw [step_of_halt hq, runFrom_eq_of_halt _ ((tm.alphabetReduce ι b).runFrom c' (3 * w * t))
          (Nat.zero_le _) hs']
        exact ⟨hq, hs', hR.output⟩
    · right
      rw [step_of_halt hs, runFrom_eq_of_halt _ ((tm.alphabetReduce ι b).runFrom c' (3 * w * t))
        (Nat.zero_le _) hs']
      exact ⟨hs, hs', hout⟩

/-! ### Head positions -/

/-- **Heads in a round.** During the round from a configuration representing a running
configuration `c` of `tm`, each work head of the simulator stays within `w` cells of the first
cell of the block of the head of `c`. -/
theorem round_workTapePos {c : Cfg k Γ Q (x.map ι)} {c' : Cfg k Bool (State k w Γ Q) x} {q : Q}
    (hR : Represents b ι c c') (hq : c.state = some q) {j : ℕ} (hj : j ≤ 3 * w) (i : Fin k) :
    ((tm.alphabetReduce ι b).runFrom c' j).workTapePos i ∈
      Finset.Icc (w * c.workTapePos i - w) (w * c.workTapePos i + w) := by
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = w := ⟨w - 1, by have := NeZero.pos w; omega⟩
  have hc' : c'.state = some (.read q 0 emptyBuf) := by rw [hR.state, hq]; rfl
  have hpos := hR.workTapePos i
  rw [Finset.mem_Icc]
  -- the read phase
  rcases Nat.lt_or_ge j (n + 1) with hj₁ | hj₁
  · rw [← readCfg_zero c' hc', runFrom_readCfg _ q j (by omega)]
    simp only [readCfg]
    omega
  -- the decision step
  obtain ⟨l, rfl⟩ : ∃ l, j = n + (1 + l) := ⟨j - (n + 1), by omega⟩
  set a := tm.tr q c.inputSymbol c.workTapeSymbols with ha
  rw [runFrom_add, ← readCfg_zero c' hc', runFrom_readCfg _ q n (by omega), runFrom_add,
    runFrom_one, step_decide hR n hn a ha]
  cases hs : a.state with
  | none =>
    rw [runFrom_eq_of_halt _ _ (Nat.zero_le _) (by simp [postCfg, runFrom])]
    simp only [runFrom, Function.iterate_zero, id_eq, postCfg]
    omega
  | some q' =>
    simp only [Option.map_some]
    -- the write phase
    rcases Nat.lt_or_ge l (n + 1) with hl | hl
    · rw [runFrom_afterWrite c' q' _ _ _ _ l (n - l) n (by omega) (by omega)]
      simp only [postCfg]
      omega
    -- the move phase
    obtain ⟨e, rfl⟩ : ∃ e, l = n + e := ⟨l - n, by omega⟩
    rw [runFrom_add, runFrom_afterDecision, ← moveCfg_zero]
    have he : e ≤ w + 1 := by omega
    have hd := disp_bounds he (a.workTapes i).2
    rcases Nat.lt_or_ge e (w + 1) with he' | he'
    · rw [runFrom_moveCfg _ _ _ _ _ _ e he']
      simp only [moveCfg, postCfg]
      omega
    · obtain rfl : e = w + 1 := by omega
      rw [runFrom_succ, runFrom_moveCfg _ _ _ _ _ _ w (by omega), step_moveCfg_last]
      simp only [postCfg]
      omega

/-- **Heads in a whole run.** In the first `3 * w * t` steps of the simulator, each work head
stays within `w` cells of the first cell of the block of a cell that the head of `tm` is on within
its first `t` steps. -/
theorem workTapePos_runFrom_mem (t : ℕ) {n : ℕ} (hn : n ≤ 3 * w * t) (i : Fin k) :
    ∃ u ≤ t,
      ((tm.alphabetReduce ι b).runFrom ((tm.alphabetReduce ι b).initCfg x) n).workTapePos i ∈
        Finset.Icc (w * (tm.runFrom (tm.initCfg (x.map ι)) u).workTapePos i - w)
          (w * (tm.runFrom (tm.initCfg (x.map ι)) u).workTapePos i + w) := by
  induction t generalizing n with
  | zero =>
    obtain rfl : n = 0 := by simpa using hn
    refine ⟨0, le_rfl, ?_⟩
    simp [runFrom, MultiTapeNTM.initCfg]
  | succ t ih =>
    rcases Nat.lt_or_ge (3 * w * t) n with hlt | hle
    · by_cases hs : ((tm.alphabetReduce ι b).runFrom
          ((tm.alphabetReduce ι b).initCfg x) (3 * w * t)).state = none
      · rw [runFrom_eq_of_halt _ _ hlt.le hs]
        obtain ⟨u, hu, h⟩ := ih le_rfl
        exact ⟨u, by omega, h⟩
      rcases sim_runFrom (Or.inl (represents_init (tm := tm) (b := b))) t with hR | ⟨-, hs', -⟩
      · obtain ⟨q, hq⟩ : ∃ q, (tm.runFrom (tm.initCfg (x.map ι)) t).state = some q := by
          refine Option.ne_none_iff_exists'.mp fun hq => hs ?_
          rw [hR.state, hq]
          rfl
        obtain ⟨j, rfl⟩ : ∃ j, n = 3 * w * t + j := ⟨n - 3 * w * t, by omega⟩
        rw [Nat.mul_add_one] at hn
        rw [runFrom_add]
        exact ⟨t, by omega, round_workTapePos hR hq (by omega) i⟩
      · exact absurd hs' hs
    · obtain ⟨u, hu, h⟩ := ih hle
      exact ⟨u, by omega, h⟩

end Turing.MultiTapeTM.AlphabetReduction
