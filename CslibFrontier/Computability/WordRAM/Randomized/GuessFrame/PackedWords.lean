/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BinaryPathCount
public import CslibFrontier.Computability.WordRAM.ScratchInput
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Computability.WordRAM.ExactNotation
import CslibFrontier.Computability.WordRAM.RegisterFrame
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Dynamically guess a packed word interval

A fixed eight-register loop samples each word one bit at a time, least significant bit
first, and stores it directly in the next cell. All words have the same digit count
`d ≤ w`, where `w` is the machine width.

## Main definitions

* `orderedBits` draws a bit vector in order. Its zero and successor equations expose
  the fair choices one at a time.
* `code` takes the digit count and word count in the registers set by `initial`.
* `install` describes the final memory. The exact running time is `ticks d n`.

## Main results

* `orderedBits_depth` and `orderedBits_eval` give the exact depth and uniform law of each draw.
* `exec` proves the uniform memory law and exact number of binary choices.
* `exec_rename` runs the generator in any injected register bank of a larger machine, as one
  uniform draw of the word array followed by a function of the draw.
* `initial_fits` bounds the registers. The memory lemmas `install_read`, `install_outside`,
  `install_fits` and `install_injective` describe the written interval.
-/

public section

namespace Cslib.WordRAM.GuessFrame.PackedWords

open Cslib.Probability RegisterTrace.BinaryChoice

open OracleComp (replicateFin replicateFin_zero replicateFin_succ)

private theorem replicateFin_depth {α : Type} {coin : ProbComp α} {d : ℕ}
    (h : AtDepth d coin) (n : ℕ) : AtDepth (d * n) (replicateFin n coin) := by
  induction n with
  | zero => exact .pure _
  | succ n ih =>
    rw [Nat.mul_succ]
    simpa only [replicateFin_succ, ← bind_pure_comp, Nat.add_comm] using
      h.bindMap (fun _ _ => ih) (fun x xs => Fin.cons (α := fun _ : Fin (n + 1) => α) x xs)

private theorem replicateFin_eval {α : Type} [Fintype α] [Nonempty α] {coin : ProbComp α}
    (h : coin.eval = PMF.uniformOfFintype α) (n : ℕ) :
    ProbComp.eval (replicateFin n coin) = PMF.uniformOfFintype (Fin n → α) := by
  rw [ProbComp.eval_replicateFin, h, PMF.pi_uniformOfFintype]

private theorem depth_bounded {α : Type} {m : ProbComp α} {d : ℕ} (h : AtDepth d m) :
    m.IsQueryBounded d := by
  induction h with
  | pure a => exact .pure a 0
  | @bit n next _ ih =>
    simpa only [Nat.add_comm] using (ProbComp.isQueryBounded_unifFin 1).bind ih

private noncomputable def fairBit : ProbComp Bool := finTwoEquiv <$> ProbComp.unifFin 1

private theorem fairBit_depth : AtDepth 1 fairBit := by
  have h : AtDepth 1 (ProbComp.unifFin 1) := by
    simpa only [bind_pure] using
      (AtDepth.bit (n := 0) (fun b => pure b) fun b => .pure b)
  exact h.map finTwoEquiv

private theorem fairBit_eval : fairBit.eval = PMF.uniformOfFintype Bool := by
  rw [fairBit, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.uniformOfFintype_map_equiv]

/-- The ordered native fair requests shared by dynamic binary frame writers. -/
noncomputable def orderedBits (n : ℕ) : ProbComp (BitString n) := replicateFin n fairBit

/-- No requests are needed for the empty bit vector. -/
@[simp] theorem orderedBits_zero : orderedBits 0 = pure (fun i => Fin.elim0 i) := by
  exact replicateFin_zero _

/-- A first binary request precedes all requests for the remaining ordered bits. -/
theorem orderedBits_succ (n : ℕ) : orderedBits (n + 1) = (do
    let b ← ProbComp.unifFin 1
    let bs ← orderedBits n
    pure (Fin.cons (finTwoEquiv b) bs)) := by
  simp only [orderedBits, replicateFin_succ, fairBit, ← bind_pure_comp, bind_assoc, pure_bind]

/-- Every branch uses exactly the designated number of fair requests. -/
theorem orderedBits_depth (n : ℕ) : AtDepth n (orderedBits n) := by
  simpa only [orderedBits, Nat.one_mul] using replicateFin_depth fairBit_depth n

/-- The ordered requests produce the uniform law on literal bit vectors. -/
theorem orderedBits_eval (n : ℕ) : (orderedBits n).eval = PMF.uniformOfFintype (BitString n) :=
  replicateFin_eval fairBit_eval n

private abbrev cursor : Fin 8 := 0
private abbrev remaining : Fin 8 := 1
private abbrev width : Fin 8 := 2
private abbrev zero : Fin 8 := 3
private abbrev one : Fin 8 := 4
private abbrev index : Fin 8 := 5
private abbrev value : Fin 8 := 6
private abbrev digit : Fin 8 := 7

private def stepBit : Code .exact 8 := ram_exact[
  digit ← digit <<< index; value ← value + digit; index ← index + one; digit ← zero ]

private def bitBody : Code .exact 8 := .seq (.rand digit one) stepBit
private def bitLoop : Code .exact 8 := .loop (.lt index width) bitBody

private def reset : Code .exact 8 := ram_exact[index ← zero; value ← zero]
private def put : Code .exact 8 := ram_exact[
  *cursor ← value; cursor ← cursor + one; remaining ← remaining - one ]
private def wordBody : Code .exact 8 := .seq reset (.seq bitLoop put)

/-- Guess as many binary words as requested. The code is independent of all input dimensions. -/
def code : Code .exact 8 := .loop (.lt zero remaining) wordBody

/-- Initial cursor, total word count and number of digits per generated word. -/
@[expose] def initial (d base words : ℕ) (mem : ℕ → ℕ) : Data 8 :=
  ⟨![base, words, d, 0, 1, 0, 0, 0], mem⟩

private structure State where
  cursor : ℕ
  remaining : ℕ
  index : ℕ
  value : ℕ
  mem : ℕ → ℕ

private def State.data (q : State) (w : ℕ) : Data 8 :=
  ⟨![q.cursor, q.remaining, w, 0, 1, q.index, q.value, 0], q.mem⟩

private def asState (q : Data 8) : State :=
  ⟨q.regs cursor, q.regs remaining, q.regs index, q.regs value, q.mem⟩

private theorem asState_data (q : State) (w : ℕ) : asState (q.data w) = q := by
  cases q
  rfl

private def appendBit (q : State) (b : Bool) : State :=
  { q with index := q.index + 1, value := q.value + b.toNat * 2 ^ q.index }

attribute [local grind =] appendBit

private theorem appendBit_lt (q : State) (b : Bool) (hv : q.value < 2 ^ q.index) :
    (appendBit q b).value < 2 ^ (appendBit q b).index := by
  change q.value + b.toNat * 2 ^ q.index < 2 ^ (q.index + 1)
  cases b <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.zero_mul, Nat.one_mul, Nat.add_zero,
    pow_succ] <;> omega

private theorem stepBit_exec {w d : ℕ} (q : State) (b : Bool) (hd : d ≤ w)
    (hi : q.index < d) (hv : q.value < 2 ^ q.index) :
    Exec w stepBit ((q.data d).set digit b.toNat) ((appendBit q b).data d) 4 := by
  have hmon : q.index + 1 ≤ w := (Nat.succ_le_of_lt hi).trans hd
  have hsum : Fits w (q.value + b.toNat * 2 ^ q.index) :=
    (appendBit_lt q b hv).trans_le (Nat.pow_le_pow_right (by decide) hmon)
  have hshift : Fits w (b.toNat * 2 ^ q.index) := by fits
  have hidx : Fits w (q.index + 1) := Nat.lt_two_pow_self.trans_le' hmon
  refine WP.Exact.exec ?_
  wram_exec [stepBit, State.data, Nat.shiftLeft_eq, hshift, hsum, hidx]
  · refine Data.ext (funext fun i => ?_) rfl
    fin_cases i <;> rfl
  all_goals assumption

private theorem bitBody_exec {w d : ℕ} (q : State) (hd : d ≤ w)
    (hi : q.index < d) (hv : q.value < 2 ^ q.index) :
    ExecRand w bitBody (q.data d) ((fun b => ((appendBit q b).data d, 5)) <$> fairBit) := by
  have h₁ : Fits w 1 := Nat.one_lt_two_pow_iff.mpr (by omega)
  have hbit (b : Fin 2) : (finTwoEquiv b).toNat = b.val := by fin_cases b <;> rfl
  let x := q.data d
  have hrun := ExecRand.seq (ExecRand.rand (B := .exact) (dst := digit) (src := one) (x := x) h₁)
    (m₂ := fun y => pure ((appendBit q (decide (y.regs digit = 1))).data d, 4)) fun a ha => by
      supp_cases ha with ⟨b, rfl⟩
      have hb : decide ((x.set digit b.val).regs digit = 1) = finTwoEquiv b := by
        fin_cases b <;> rfl
      rw [hb, ← hbit b]
      exact (stepBit_exec q (finTwoEquiv b) hd hi hv).execRand
  unfold bitBody
  convert hrun using 1
  simp only [fairBit, ← bind_pure_comp, bind_assoc, pure_bind]
  exact congrArg (ProbComp.unifFin 1 >>= ·) (funext fun b => by fin_cases b <;> rfl)

private def takeBits (q : State) {d : ℕ} (bits : BitString d) : State :=
  { q with
    index := q.index + d
    value := q.value + 2 ^ q.index * (BitString.equivFin d bits).val }

private theorem takeBits_cons (q : State) (b : Bool) {d : ℕ} (bits : BitString d) :
    takeBits q (Fin.cons b bits) = takeBits (appendBit q b) bits := by
  have hi : q.index + (d + 1) = q.index + 1 + d := by omega
  have hv : q.value + 2 ^ q.index * (BitString.equivFin (d + 1) (Fin.cons b bits)).val =
      (q.value + b.toNat * 2 ^ q.index) + 2 ^ (q.index + 1) * (BitString.equivFin d bits).val := by
    rw [BitString.val_equivFin_cons, pow_succ]
    ring
  simp only [takeBits, appendBit, hi, hv]

private theorem takeBits_zero (q : State) (bits : BitString 0) : takeBits q bits = q := by
  cases q
  simp [takeBits]

private theorem bitLoop_exec {w d : ℕ} (k : ℕ) (q : State) (hd : d ≤ w)
    (hw : q.index + k = d) (hv : q.value < 2 ^ q.index) :
    ExecRand w bitLoop (q.data d)
      ((fun bits => ((takeBits q bits).data d, 7 * k + 2)) <$> orderedBits k) := by
  induction k generalizing q with
  | zero =>
    have hstop : ¬(Cond.lt index width).Holds (q.data d) := by
      change ¬q.index < d
      omega
    simpa only [bitLoop, orderedBits_zero, map_pure, takeBits_zero, Nat.mul_zero,
      Nat.zero_add] using
      (ExecRand.loop_exit (body := bitBody) hstop)
  | succ k ih =>
    have hi : q.index < d := by omega
    have hgo : (Cond.lt index width).Holds (q.data d) := hi
    let next (a : Data 8) :=
      (fun bits => ((takeBits (asState a) bits).data d, 7 * k + 2)) <$> orderedBits k
    have h := ExecRand.loop_iter (ml := next) hgo (bitBody_exec q hd hi hv) fun z hz => by
      supp_cases hz with ⟨b, -, rfl⟩
      simpa only [next, asState_data, bitLoop] using
        ih (appendBit q b) (by grind) (appendBit_lt q b hv)
    unfold bitLoop
    convert h using 1
    simp only [orderedBits_succ, fairBit, next, ← bind_pure_comp, bind_assoc, pure_bind,
      asState_data, takeBits_cons]
    refine congrArg (ProbComp.unifFin 1 >>= ·) (funext fun b =>
      congrArg (orderedBits k >>= ·) (funext fun bits => ?_))
    congr 2
    omega

private def resetState (q : State) : State := { q with index := 0, value := 0 }

private theorem reset_exec {w : ℕ} (d : ℕ) (q : State) :
    Exec w reset (q.data d) ((resetState q).data d) 2 := by
  refine WP.Exact.exec ?_
  wram_exec [reset, State.data]
  refine Data.ext (funext fun i => ?_) rfl
  fin_cases i <;> rfl

private def written (q : State) : State :=
  { q with
    cursor := q.cursor + 1
    remaining := q.remaining - 1
    mem := Function.update q.mem q.cursor q.value }

private theorem written_exec {w : ℕ} (d : ℕ) (q : State) (hp : 0 < q.remaining)
    (hc : Fits w (q.cursor + 1)) (hr : Fits w q.remaining) :
    Exec w put (q.data d) ((written q).data d) 3 := by
  have hsub : Fits w (q.remaining - 1) := by fits
  refine WP.Exact.exec ?_
  wram_exec [put, State.data, hc, hsub, (by omega : 1 ≤ q.remaining)]
  · refine Data.ext (funext fun i => ?_) rfl
    fin_cases i <;> rfl
  all_goals assumption

private def wordState (q : State) {w : ℕ} (bits : BitString w) : State :=
  written (takeBits (resetState q) bits)

private theorem wordState_mem (q : State) {w : ℕ} (bits : BitString w) :
    (wordState q bits).mem = Function.update q.mem q.cursor (BitString.equivFin w bits).val := by
  simp [wordState, written, takeBits, resetState]

private theorem wordBody_exec {w d : ℕ} (q : State) (hd : d ≤ w) (hp : 0 < q.remaining)
    (hcap : Fits w (q.cursor + q.remaining)) :
    ExecRand w wordBody (q.data d)
      ((fun bits => ((wordState q bits).data d, 7 * d + 7)) <$> orderedBits d) := by
  have hc : Fits w (q.cursor + 1) := by fits
  have hr : Fits w q.remaining := by fits
  let next (x : Data 8) : ProbComp (Data 8 × ℕ) := pure ((written (asState x)).data d, 3)
  have hinner := bitLoop_exec d (resetState q) hd
    (by simp [resetState]) (by simp [resetState])
  have hseq := ExecRand.seq (m₂ := next) hinner fun a ha => by
    supp_cases ha with ⟨bits, -, rfl⟩
    simpa only [next, asState_data] using
      (written_exec d (takeBits (resetState q) bits) hp hc hr).execRand
  have hrun := (reset_exec d q).seqRand hseq
  unfold wordBody
  convert hrun using 1
  simp only [next, ← bind_pure_comp, bind_assoc, pure_bind, asState_data, wordState]
  refine congrArg (orderedBits d >>= ·) (funext fun bits => ?_)
  congr 2
  omega

private def wordsState (q : State) {w : ℕ} : {count : ℕ} → (Fin count → BitString w) → State
  | 0, _ => q
  | _ + 1, words => wordsState (wordState q (words 0)) (words ∘ Fin.succ)

private theorem wordsState_cons (q : State) {w count : ℕ} (b : BitString w)
    (bs : Fin count → BitString w) :
    wordsState q (Fin.cons b bs) = wordsState (wordState q b) bs := by
  simp only [wordsState, Fin.cons_zero]
  rfl

private theorem wordsLoop_exec {w d : ℕ} (count : ℕ) (q : State) (hd : d ≤ w)
    (hc : q.remaining = count) (hcap : Fits w (q.cursor + count)) :
    ExecRand w code (q.data d)
      ((fun bits => ((wordsState q bits).data d, (7 * d + 9) * count + 2)) <$>
        replicateFin count (orderedBits d)) := by
  induction count generalizing q with
  | zero =>
    have hstop : ¬(Cond.lt zero remaining).Holds (q.data d) := by
      change ¬0 < q.remaining
      omega
    simpa only [code, replicateFin_zero, wordsState, map_pure, Nat.mul_zero, Nat.zero_add] using
      (ExecRand.loop_exit (body := wordBody) hstop)
  | succ k ih =>
    have hgo : (Cond.lt zero remaining).Holds (q.data d) := by
      change 0 < q.remaining
      omega
    have hbody := wordBody_exec q hd hgo (hc ▸ hcap)
    let next (x : Data 8) :=
      (fun bits => ((wordsState (asState x) bits).data d, (7 * d + 9) * k + 2)) <$>
        replicateFin k (orderedBits d)
    have hr := ExecRand.loop_iter (ml := next) hgo hbody fun z hz => by
      supp_cases hz with ⟨bits, -, rfl⟩
      simpa only [next, asState_data, code] using
        ih (wordState q bits)
          (by
            change q.remaining - 1 = k
            omega)
          (by
            change Fits w (q.cursor + 1 + k)
            fits)
    unfold code
    convert hr using 1
    simp only [replicateFin_succ, next, ← bind_pure_comp, bind_assoc, pure_bind,
      asState_data, wordsState_cons]
    refine congrArg (orderedBits d >>= ·) (funext fun bits =>
      congrArg (replicateFin k (orderedBits d) >>= ·) (funext fun rest => ?_))
    rw [Nat.mul_succ]
    congr 2
    omega

private theorem wordsState_spec {w n : ℕ} (q : State) (bits : Fin n → BitString w) :
    (∀ i : Fin n,
      (wordsState q bits).mem (q.cursor + i.val) = (BitString.equivFin w (bits i)).val) ∧
      ∀ j, j < q.cursor ∨ q.cursor + n ≤ j → (wordsState q bits).mem j = q.mem j := by
  induction n generalizing q with
  | zero => exact ⟨fun i => Fin.elim0 i, fun _ _ => rfl⟩
  | succ n ih =>
    let a := wordState q (bits 0)
    obtain ⟨ha, hframe⟩ := ih a (bits ∘ Fin.succ)
    change (∀ i : Fin (n + 1), (wordsState a (bits ∘ Fin.succ)).mem (q.cursor + i.val) =
      (BitString.equivFin w (bits i)).val) ∧ _
    have hcursor : a.cursor = q.cursor + 1 := rfl
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.val_zero, Nat.add_zero]
        rw [hframe _ (Or.inl (by omega)), wordState_mem, Function.update_self]
      · have hh := ha j
        rw [hcursor] at hh
        simpa only [Fin.val_succ, Function.comp_apply,
          show q.cursor + 1 + j.val = q.cursor + (j.val + 1) by omega] using hh
    · intro j hj
      rw [show wordsState q bits = wordsState a (bits ∘ Fin.succ) from rfl,
        hframe _ (by rw [hcursor]; omega), wordState_mem, Function.update_of_ne (by omega)]

/-- The physical memory resulting from a particular array of guessed words. -/
@[expose] def install {w n : ℕ} (mem : ℕ → ℕ) (base : ℕ) (bits : Fin n → BitString w) : ℕ → ℕ :=
  ScratchInput.installPrefix mem (fun i => if hi : i < n then
    (BitString.equivFin w (bits ⟨i, hi⟩)).val else 0) base n

/-- The writer stores each string using the numbering of `BitString.equivFin`. -/
@[simp] theorem install_read {w n : ℕ} (mem : ℕ → ℕ) (base : ℕ) (bits : Fin n → BitString w)
    (i : Fin n) : install mem base bits (base + i.val) = (BitString.equivFin w (bits i)).val := by
  rw [install, ScratchInput.installPrefix_read i.isLt]
  simp only [i.isLt, ↓reduceDIte]

/-- No cell outside the packed interval is modified. -/
theorem install_outside {w n : ℕ} (mem : ℕ → ℕ) (base : ℕ) (bits : Fin n → BitString w)
    {j : ℕ} (h : j < base ∨ base + n ≤ j) : install mem base bits j = mem j :=
  ScratchInput.installPrefix_outside h

/-- Installing words of at most the machine width keeps every cell within the word. -/
theorem install_fits {w d n : ℕ} (hd : d ≤ w) (mem : ℕ → ℕ) (base : ℕ)
    (bits : Fin n → BitString d) (hmem : ∀ j, Fits w (mem j)) (j : ℕ) :
    Fits w (install mem base bits j) := by
  by_cases h : j < base ∨ base + n ≤ j
  · exact install_outside _ _ _ h ▸ hmem j
  · have hj : j = base + (⟨j - base, by omega⟩ : Fin n).val := by grind
    rw [hj, install_read]
    exact (BitString.equivFin d _).isLt.trans_le (Nat.pow_le_pow_right (by decide) hd)

/-- Two distinct raw guess arrays give distinct physical certificate memories. -/
theorem install_injective {w n : ℕ} (mem : ℕ → ℕ) (base : ℕ) :
    Function.Injective (install (w := w) (n := n) mem base) := by
  intro a b hh
  funext i
  apply (BitString.equivFin w).injective
  apply Fin.ext
  simpa only [install_read] using congrFun hh (base + i.val)

private theorem wordsState_mem {w n : ℕ} (q : State) (bits : Fin n → BitString w) :
    (wordsState q bits).mem = install q.mem q.cursor bits := by
  obtain ⟨hread, hframe⟩ := wordsState_spec q bits
  funext j
  by_cases h : j < q.cursor ∨ q.cursor + n ≤ j
  · rw [hframe j h, install_outside _ _ _ h]
  · have hi : j = q.cursor + (⟨j - q.cursor, by omega⟩ : Fin n).val := by grind
    rw [hi, hread, install_read]

/-- Number of execution ticks on every branch of the packed-word generator. -/
@[expose] def ticks (d count : ℕ) : ℕ := (7 * d + 9) * count + 2

/-- The generator draws `d` bits for each of `n` words on a machine of width `w ≥ d`.
Its final memory is the uniform pushforward over all such arrays. -/
theorem exec (w d base n : ℕ) (mem : ℕ → ℕ) (hd : d ≤ w) (hfit : Fits w (base + n)) :
    ExecRandLaw w code (initial d base n mem)
      (fun y => ∀ j, j < base ∨ base + n ≤ j → y.mem j = mem j)
      (ticks d n) (d * n) (·.mem)
      ((PMF.uniformOfFintype (Fin n → BitString d)).map (install mem base)) ∧
    AtDepth (d * n) (codeComp w code (initial d base n mem)) := by
  let q : State := ⟨base, n, 0, 0, mem⟩
  let m := (fun bits => ((wordsState q bits).data d, ticks d n)) <$>
    replicateFin n (orderedBits d)
  have he : ExecRand w code (initial d base n mem) m := wordsLoop_exec n q hd rfl hfit
  have hdepth : AtDepth (d * n) m := (replicateFin_depth (orderedBits_depth d) n).map _
  refine ⟨⟨m, he, depth_bounded hdepth, ?_, ?_⟩, he.codeComp_eq.symm ▸ hdepth⟩
  · intro z hz
    obtain ⟨bits, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
    exact ⟨fun j hj => (wordsState_spec q bits).2 j hj, le_rfl⟩
  · simp only [m, Functor.map_map, ProbComp.eval_map,
      replicateFin_eval (orderedBits_eval d) n, State.data, wordsState_mem, q]

/-- The generator renamed into the injected register bank `bank` of a larger machine runs as
one uniform draw of `n` words of `d` bits, using exactly `d * n` binary choices on every branch,
followed by a function of the drawn array. Each final state has the array installed at `base`
and keeps every register outside the bank. -/
theorem exec_rename {r : ℕ} (w d base n : ℕ) (bank : Fin 8 ↪ Fin r) (x : Data r)
    (hd : d ≤ w) (hfit : Fits w (base + n))
    (hx : x.comap bank = initial d base n x.mem) :
    ∃ (draw : ProbComp (Fin n → BitString d)) (state : (Fin n → BitString d) → Data r),
      ExecRand w (code.rename bank) x ((fun bits => (state bits, ticks d n)) <$> draw) ∧
      AtDepth (d * n) draw ∧ draw.eval = PMF.uniformOfFintype (Fin n → BitString d) ∧
      ∀ bits, (state bits).mem = install x.mem base bits ∧
        ∀ i, (∀ j, bank j ≠ i) → (state bits).regs i = x.regs i := by
  let q : State := ⟨base, n, 0, 0, x.mem⟩
  have hRun : ExecRand w code (x.comap bank)
      ((fun bits => ((wordsState q bits).data d, ticks d n)) <$>
        replicateFin n (orderedBits d)) := hx ▸ wordsLoop_exec n q hd rfl hfit
  refine ⟨replicateFin n (orderedBits d), fun bits => ((wordsState q bits).data d).extend bank x,
    ?_, replicateFin_depth (orderedBits_depth d) n, replicateFin_eval (orderedBits_eval d) n,
    fun bits => ⟨wordsState_mem q bits, fun i hi => Data.extend_regs_of_forall_ne _ _ _ hi⟩⟩
  simpa only [Functor.map_map, Function.comp_def] using hRun.rename bank.injective

/-- When the binary request word fits, all initialized writer registers fit as well. -/
theorem initial_fits (w d base n : ℕ) (mem : ℕ → ℕ) (hd : d ≤ w)
    (h : Fits w (base + n)) (h₁ : Fits w 1) (i : Fin 8) :
    Fits w ((initial d base n mem).regs i) := by
  have hb : Fits w base := by fits
  have hn : Fits w n := by fits
  have hw : Fits w d := Nat.lt_two_pow_self.trans_le' hd
  have hz := fits_zero w
  fin_cases i <;> first | exact hb | exact hn | exact hw | exact hz | exact h₁

-- Each word is little-endian. The cell just beyond the written interval stays unchanged.
private example :
    let bits : Fin 2 → BitString 2 := ![![true, false], ![false, true]]
    let mem := install (fun _ => 7) 3 bits
    mem 3 = 1 ∧ mem 4 = 2 ∧ mem 5 = 7 := by
  decide

end Cslib.WordRAM.GuessFrame.PackedWords

end
