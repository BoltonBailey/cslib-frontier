/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Catalytic.VertexEqualityNative
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsTriple
public import Mathlib.Data.Nat.Digits.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsForms
import Mathlib.Tactic.IntervalCases

/-!
# Catalytic vertex equality as a procedure of a counter program with calls

The catalytic vertex-equality test (`Cslib.Catalytic.nativeVertexProc`) compares two values that
are not stored: in each of its `64` visits it asks for one endpoint, folds it into a borrowed
memory, and forgets it. Here the test is a procedure of a counter program with calls
(`Turing.CounterProgram.WithCalls`). The endpoints are values of a procedure `visit`, called with
an argument `u` and a side. The memory lives in global registers that the procedure borrows: the
registers of the two stages, packed as numbers in base `2 ^ k` (`Nat.ofDigits`), their
accumulators and the key table, packed in base `2`. The procedure keeps the argument `u`, one
result bit and a scratch register across its calls, so that a call charges the width of `u` and a
constant.

The bodies are functions of an assignment of procedure numbers and global registers
(`Cslib.Catalytic.VertexEqIndex`). The specification holds in every program whose bodies at these
numbers are these bodies, given the specification of `visit`: on the stored form of any catalytic
state it returns the value of the side and leaves the global registers unchanged.

## Main definitions

* `Cslib.Catalytic.SweepSlots`, `Cslib.Catalytic.sweepBody`: a pass of a stage over its packed
  register, as a procedure.
* `Cslib.Catalytic.keyBody`: the key test, as a procedure.
* `Cslib.Catalytic.VertexEqIndex`, `Cslib.Catalytic.vertexEqBody`: the vertex test.
* `Cslib.Catalytic.vertexEqLeafBody`, `Cslib.Catalytic.vertexPhaseBody`: the vertex test whose
  visits run each phase at the endpoint and return only its bit, and the phase as a procedure.
* `Cslib.Catalytic.vertexBlock`: the twelve global registers that hold a memory.

## Main results

* `Cslib.Catalytic.runs_sweepBody`, `Cslib.Catalytic.runs_keyBody`: the passes and the key test
  follow those of `Cslib.Catalytic.nativeVertexProc` on packed numbers.
* `Cslib.Catalytic.vertexEqBody_triple`: **the restore law.** Started with global registers that
  hold the stored form of any catalytic state, the vertex test returns `1` if the two endpoints
  are equal and `0` otherwise, and ends with the global registers it started with.
* `Cslib.Catalytic.vertexEqLeafBody_triple`, `Cslib.Catalytic.vertexPhaseBody_triple`: the same
  law for the test with the phases at the endpoints. A visit that finds its endpoint only at the
  end of a deep computation, and restores its own state afterwards, keeps nothing of the endpoint:
  the memory of the test, in global registers, is the only store that the phase changes.
* `Cslib.Catalytic.vertexBlock_ofState_lt`: the registers of the block of a stored catalytic state
  are below `2 ^ K` once `vertexCatBits B n < K`, as the runs of a visit need.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  Section 9.6, Lemma 9.9 (`lem:fp-catalytic`), as for
  `CslibFrontier.Computability.Catalytic.VertexEquality`.
-/

public section

namespace Cslib.Catalytic

open Turing Turing.CounterProgram Turing.CounterProgram.WithCalls

/-! ### Packed registers -/

/-- The digit at a position of a packed register, and the register with that digit replaced. -/
private theorem ofDigits_digit {b x y : ℕ} {l₁ l₂ : List ℕ} (hl₁ : ∀ z ∈ l₁, z < b)
    (hx : x < b) :
    Nat.ofDigits b (l₁ ++ x :: l₂) / b ^ l₁.length % b = x ∧
      Nat.ofDigits b (l₁ ++ x :: l₂) - x * b ^ l₁.length + y * b ^ l₁.length =
        Nat.ofDigits b (l₁ ++ y :: l₂) := by
  have hA := Nat.ofDigits_lt_base_pow_length_of_pos _ hl₁
  have hp : 0 < b ^ l₁.length := Nat.pow_pos (by omega)
  simp only [Nat.ofDigits_append, Nat.ofDigits_cons]
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hA, zero_add, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hx]
  · have : x * b ^ l₁.length ≤ b ^ l₁.length * (x + b * Nat.ofDigits b l₂) := by
      rw [Nat.mul_comm x]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    rw [Nat.mul_add, Nat.mul_add]
    have : x * b ^ l₁.length = b ^ l₁.length * x := Nat.mul_comm _ _
    have : y * b ^ l₁.length = b ^ l₁.length * y := Nat.mul_comm _ _
    omega

/-! ### Bounds of the registers -/

/-- All registers are below `2 ^ K`. -/
private abbrev Bounded (K : ℕ) (l : List ℕ) : Prop := ∀ x ∈ l, x < 2 ^ K

private theorem bounded_cons {K a : ℕ} {l : List ℕ} :
    Bounded K (a :: l) ↔ a < 2 ^ K ∧ Bounded K l :=
  List.forall_mem_cons

private theorem bounded_nil {K : ℕ} : Bounded K [] ↔ True :=
  iff_true_intro fun _ h => absurd h List.not_mem_nil

/-- Four registers below `2 ^ K`. -/
private theorem bounded_four {K a b c d : ℕ} (ha : a < 2 ^ K) (hb : b < 2 ^ K) (hc : c < 2 ^ K)
    (hd : d < 2 ^ K) : Bounded K [a, b, c, d] := by
  simp only [bounded_cons, bounded_nil]
  exact ⟨ha, hb, hc, hd, trivial⟩

private theorem fits_of_bounded {K W G : ℕ} {g r : List ℕ} (hg : Bounded K g)
    (hG : g.length * (2 * K + 1) ≤ G) (hr : Bounded K r) (hW : r.length * (2 * K + 1) ≤ W) :
    Fits W G (g, r) :=
  ⟨(Small.width_le ⟨le_rfl, hg⟩).trans hG, (Small.width_le ⟨le_rfl, hr⟩).trans hW⟩

private theorem bounded_write {K : ℕ} {g : List ℕ} (hg : Bounded K g) {j v : ℕ} (hv : v < 2 ^ K) :
    Bounded K (write g j v) :=
  forall_mem_write hg (Nat.two_pow_pos K) hv

/-- A register of `K > a` bits holds a bit: `2 ≤ 2 ^ K`. -/
private theorem two_le_two_pow_of_lt {a K : ℕ} (h : a < K) : 2 ≤ 2 ^ K :=
  Nat.le_self_pow (by omega) 2

private theorem length_write_of_lt {g : List ℕ} {j : ℕ} (hj : j < g.length) (v : ℕ) :
    (write g j v).length = g.length := by
  rw [length_write]; omega

/-! ### A pass over a packed register -/

/-- The global registers of a stage: its packed register and its accumulator, the parameters of
its passes, and the value that its passes read. -/
structure SweepSlots where
  /-- The packed register. -/
  reg : ℕ
  /-- The accumulator. -/
  acc : ℕ
  /-- The modulus minus one. -/
  top : ℕ
  /-- The base of the digits minus one. -/
  digitTop : ℕ
  /-- The length of the register. -/
  len : ℕ
  /-- The value that a pass reads. -/
  value : ℕ

namespace SweepBody

/-- The modulus. -/
private abbrev M : Expr := .reg 7
/-- The base of the digits. -/
private abbrev D : Expr := .reg 8
/-- The power of the modulus at the position of the pass. -/
private abbrev pw : Expr := .reg 11
/-- The packed register. -/
private abbrev R : Expr := .reg 12
/-- The accumulator. -/
private abbrev acc : Expr := .reg 13
/-- The digits of the value that the pass has not read. -/
private abbrev rest : Expr := .reg 6
/-- The entry of the register at the position of the pass. -/
private abbrev dig : Expr := .mod (.div R pw) M
/-- The digit of the value at the position of the pass. -/
private abbrev d : Expr := .mod rest D
/-- A coefficient `a + b * top`, from the arguments `i` and `i + 1`. -/
private abbrev coef (i : ℕ) : Expr := .add (.reg i) (.mul (.reg (i + 1)) (.sub M (.const 1)))

/-- The new accumulator. -/
private abbrev accE : Expr :=
  .mod (.add acc (.mul (.add (.mul (coef 2) d) (.mul (coef 4) dig)) d)) M
/-- The new packed register. -/
private abbrev regE : Expr :=
  .add (.sub R (.mul dig pw)) (.mul (.mod (.add dig (.mul (coef 0) d)) M) pw)

/-- One entry of the pass. -/
private abbrev step : Stmt :=
  .seq (.assign 13 accE) <| .seq (.assign 12 regE) <|
  .seq (.assign 6 (.div rest D)) <|
  .seq (.assign 11 (.mul pw M)) (.assign 10 (.add (.reg 10) (.const 1)))

end SweepBody

open SweepBody in
/-- The start of a pass: the value, the modulus, the base, the length, the position `0`, the power
`1`, the packed register and the accumulator, in the local registers `6` to `13`. -/
private abbrev SweepBody.init (s : SweepSlots) : Stmt :=
  .seq (.load 6 s.value) <| .seq (.load 7 s.top) <| .seq (.assign 7 (.add M (.const 1))) <|
  .seq (.load 8 s.digitTop) <| .seq (.assign 8 (.add D (.const 1))) <| .seq (.load 9 s.len) <|
  .seq (.assign 10 (.const 0)) <| .seq (.assign 11 (.const 1)) <| .seq (.load 12 s.reg)
    (.load 13 s.acc)

open SweepBody in
/-- **A pass of a stage, as a procedure.** Its arguments are the coefficients `mask`, `norm` and
`dot` of the pass, each as `a + b * top` by two arguments `a, b`. It reads the value from the
global register `s.value` and updates the packed register and the accumulator of the stage. -/
def sweepBody (s : SweepSlots) : Stmt :=
  .seq (SweepBody.init s) <| .seq (.loop (.reg 10) (.reg 9) SweepBody.step) <|
  .seq (.store s.reg R) (.store s.acc acc)

/-- The state of a pass after `i` entries. -/
private abbrev sweepState (sw : Sweep) (rl : List ℕ) (acc v i : ℕ) : SweepState :=
  (rl.take i).foldl sw.step ⟨[], acc, v⟩

/-- The register of a pass after `i` entries has `min i rl.length` entries below `sw.top + 1`; the
accumulator is the one it started with or below `sw.top + 1`. -/
private theorem sweepState_bounds (sw : Sweep) (rl : List ℕ) {acc v : ℕ} (i : ℕ) :
    (sweepState sw rl acc v i).reg.length = min i rl.length ∧
      (∀ x ∈ (sweepState sw rl acc v i).reg, x < sw.top + 1) ∧
      (sweepState sw rl acc v i).acc < max (sw.top + 1) (acc + 1) ∧
      (sweepState sw rl acc v i).rest ≤ v := by
  suffices ∀ (l : List ℕ) (s : SweepState), (∀ x ∈ s.reg, x < sw.top + 1) →
      (l.foldl sw.step s).reg.length = s.reg.length + l.length ∧
        (∀ x ∈ (l.foldl sw.step s).reg, x < sw.top + 1) ∧
        (l.foldl sw.step s).acc < max (sw.top + 1) (s.acc + 1) ∧
        (l.foldl sw.step s).rest ≤ s.rest by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := this (rl.take i) ⟨[], acc, v⟩ (by simp)
    exact ⟨by simpa using h₁, h₂, h₃, h₄⟩
  intro l
  induction l with
  | nil =>
    intro s h₁
    exact ⟨by simp, h₁, Nat.lt_of_lt_of_le (Nat.lt_succ_self s.acc) (le_max_right _ _), le_rfl⟩
  | cons r l ih =>
    intro s h₁
    have hpos : 0 < sw.top + 1 := Nat.succ_pos _
    obtain ⟨e₁, e₂, e₃, e₄⟩ := ih (sw.step s r)
      (by
        simp only [Sweep.step, List.mem_append, List.mem_singleton]
        rintro x (hx | rfl)
        exacts [h₁ x hx, Nat.mod_lt _ hpos])
    have hs : (sw.step s r).acc < sw.top + 1 := Nat.mod_lt _ hpos
    refine ⟨?_, e₂, e₃.trans_le (max_le (le_max_left _ _) (hs.trans_le (le_max_left _ _))),
      e₄.trans (Nat.div_le_self _ _)⟩
    rw [List.foldl_cons, e₁]
    simp [Sweep.step]
    omega

/-- The locals of a pass after `i` entries. -/
private abbrev sweepLocals (sw : Sweep) (cs rl : List ℕ) (acc v i : ℕ) : List ℕ :=
  cs ++ [(sweepState sw rl acc v i).rest, sw.top + 1, sw.digitTop + 1, sw.len, i,
    (sw.top + 1) ^ i, Nat.ofDigits (sw.top + 1) ((sweepState sw rl acc v i).reg ++ rl.drop i),
    (sweepState sw rl acc v i).acc]

/-- The coefficients of a pass, as `a + b * top` by two arguments each. -/
abbrev SweepCoefs (sw : Sweep) (cs : List ℕ) : Prop :=
  cs.length = 6 ∧ sw.mask = cs.getD 0 0 + cs.getD 1 0 * sw.top ∧
    sw.norm = cs.getD 2 0 + cs.getD 3 0 * sw.top ∧ sw.dot = cs.getD 4 0 + cs.getD 5 0 * sw.top

private theorem runs_of_eq {P : WithCalls} {w : List Bool} {W G n : ℕ} {s : Stmt}
    {x y y' : List ℕ × List ℕ} (h : P.Runs w W G s x n y) (e : y = y') : P.Runs w W G s x n y' :=
  e ▸ h

private theorem runs_store' {P : WithCalls} {w : List Bool} {W G n : ℕ} {g r : List ℕ} {j v : ℕ}
    {e : Expr} (he : e.eval r = v) (h₁ : Fits W G (g, r)) (h₂ : Fits W G (write g j v, r)) :
    P.Runs w W G (.store j e) (g, r) n (write g j v, r) := by
  subst he; exact .store h₁ h₂

private theorem getD_lt_of_bounded {K : ℕ} {g : List ℕ} (hg : Bounded K g) (j : ℕ) :
    g.getD j 0 < 2 ^ K := by
  rw [List.getD_eq_getElem?_getD]
  cases h : g[j]? with
  | none => exact Nat.two_pow_pos K
  | some x => exact hg x (List.mem_of_getElem? h)

/-- The locals of a pass, before and after each entry, are below `2 ^ K`. -/
private theorem bounded_sweepLocals {K : ℕ} (sw : Sweep) {cs rl : List ℕ} {acc v : ℕ}
    (hcs : Bounded K cs) (hv : v < 2 ^ K) (hrl : rl.length = sw.len)
    (hrlM : ∀ x ∈ rl, x < sw.top + 1) (hacc : acc < 2 ^ K) (hlen : sw.len < 2 ^ K)
    (hK : (sw.top + 1) ^ sw.len < 2 ^ K ∧ sw.top + 1 < 2 ^ K ∧ sw.digitTop + 1 < 2 ^ K) {i : ℕ}
    (hi : i ≤ sw.len) : Bounded K (sweepLocals sw cs rl acc v i) := by
  obtain ⟨hl, hreg, hacc', hrest⟩ := sweepState_bounds (acc := acc) (v := v) sw rl i
  have hR := Nat.ofDigits_lt_base_pow_length_of_pos ((sweepState sw rl acc v i).reg ++ rl.drop i)
    fun x hx => (List.mem_append.1 hx).elim (hreg x) fun hx => hrlM x (List.mem_of_mem_drop hx)
  rw [List.length_append, hl, List.length_drop, hrl, Nat.min_eq_left hi,
    Nat.add_sub_cancel' hi] at hR
  have hpow : (sw.top + 1) ^ i ≤ (sw.top + 1) ^ sw.len := Nat.pow_le_pow_right (by omega) hi
  simp only [sweepLocals, Bounded, List.forall_mem_append, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨hcs, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- One entry of a pass on the locals of a pass. -/
private theorem runs_sweepStep {P : WithCalls} {w : List Bool} {W G K n : ℕ} {g : List ℕ}
    {sw : Sweep} {c₀ c₁ c₂ c₃ c₄ c₅ : ℕ} {rl : List ℕ} {acc v i : ℕ}
    (hmask : sw.mask = c₀ + c₁ * sw.top) (hnorm : sw.norm = c₂ + c₃ * sw.top)
    (hdot : sw.dot = c₄ + c₅ * sw.top) (hrl : rl.length = sw.len)
    (hrlM : ∀ x ∈ rl, x < sw.top + 1) (hi : i < sw.len)
    (hfit : ∀ r, Bounded K r → r.length ≤ 14 → Fits W G (g, r))
    (hL : Bounded K (sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v i))
    (hL' : Bounded K (sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v (i + 1))) :
    P.Runs w W G SweepBody.step (g, sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v i) n
      (g, sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v (i + 1)) := by
  set st := sweepState sw rl acc v i with hst
  have hir : i < rl.length := hrl ▸ hi
  obtain ⟨hlen, hreg, -, -⟩ := sweepState_bounds (acc := acc) (v := v) sw rl i
  rw [← hst, Nat.min_eq_left hir.le] at hlen
  have hnext : sweepState sw rl acc v (i + 1) = sw.step st rl[i] := by
    simp only [sweepState, hst, List.take_add_one, List.getElem?_eq_getElem hir,
      Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
  obtain ⟨h₁, h₂⟩ := ofDigits_digit (l₂ := rl.drop (i + 1)) hreg (hrlM _ (List.getElem_mem hir))
    (y := (rl[i] + sw.mask * (st.rest % (sw.digitTop + 1))) % (sw.top + 1))
  rw [hlen, ← hst] at h₁ h₂
  simp only [sweepLocals, hnext, ← hst, List.drop_eq_getElem_cons hir, Sweep.step,
    List.append_assoc, List.cons_append, List.nil_append, bounded_cons,
    bounded_nil, and_true, pow_succ] at hL hL' ⊢
  refine runs_of_eq (.seq (.assign (hfit _ ?_ ?_) (hfit _ ?_ ?_)) <| .seq (.assign (hfit _ ?_ ?_)
    (hfit _ ?_ ?_)) <| .seq (.assign (hfit _ ?_ ?_) (hfit _ ?_ ?_)) <| .seq (.assign (hfit _ ?_ ?_)
    (hfit _ ?_ ?_)) (.assign (hfit _ ?_ ?_) (hfit _ ?_ ?_))) ?_
  all_goals simp only [Expr.eval, write, List.headD_cons, List.tail_cons, List.getD_cons_succ,
    List.getD_cons_zero, h₁, Nat.add_sub_cancel, ← hmask, ← hnorm, ← hdot, h₂, bounded_cons,
    bounded_nil, and_true, List.length_cons, List.length_nil]
  all_goals first | rfl | (and_intros <;> omega)

/-- **A pass on a packed register.** Started with global registers that hold the parameters of a
pass `sw`, a register `rl` packed in base `sw.top + 1`, an accumulator and a value, and with the
coefficients of `sw` as arguments, the body of a pass ends with the packed register and the
accumulator of `sw.run`. -/
theorem runs_sweepBody {P : WithCalls} {w : List Bool} {W G K n : ℕ} (s : SweepSlots)
    {g : List ℕ} {sw : Sweep} {cs rl : List ℕ} {acc v : ℕ} (hcs : SweepCoefs sw cs)
    (htop : g.getD s.top 0 = sw.top) (hdt : g.getD s.digitTop 0 = sw.digitTop)
    (hlen : g.getD s.len 0 = sw.len) (hreg : g.getD s.reg 0 = Nat.ofDigits (sw.top + 1) rl)
    (hacc : g.getD s.acc 0 = acc) (hval : g.getD s.value 0 = v) (hrl : rl.length = sw.len)
    (hrlM : ∀ x ∈ rl, x < sw.top + 1) (hgK : ∀ x ∈ g, x < 2 ^ K) (hcsK : ∀ x ∈ cs, x < 2 ^ K)
    (hG : g.length * (2 * K + 1) ≤ G)
    (hW : 14 * (2 * K + 1) ≤ W) (hslots : s.reg < g.length ∧ s.acc < g.length)
    (hK : (sw.top + 1) ^ sw.len < 2 ^ K ∧ sw.top + 1 < 2 ^ K ∧ sw.digitTop + 1 < 2 ^ K) :
    ∃ r, P.Runs w W G (sweepBody s) (g, cs) n
      (write (write g s.reg (Nat.ofDigits (sw.top + 1) (sw.run rl acc v).reg)) s.acc
        (sw.run rl acc v).acc, r) ∧ ∀ x ∈ r, x < 2 ^ K := by
  obtain ⟨hcs6, hmask, hnorm, hdot⟩ := hcs
  obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, rfl⟩ : ∃ c₀ c₁ c₂ c₃ c₄ c₅, cs = [c₀, c₁, c₂, c₃, c₄, c₅] := by
    match cs, hcs6 with
    | [c₀, c₁, c₂, c₃, c₄, c₅], _ => exact ⟨c₀, c₁, c₂, c₃, c₄, c₅, rfl⟩
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hmask hnorm hdot
  have hLK {i : ℕ} := bounded_sweepLocals (i := i) sw hcsK (hval ▸ getD_lt_of_bounded hgK _) hrl
    hrlM (hacc ▸ getD_lt_of_bounded hgK _) (hlen ▸ getD_lt_of_bounded hgK _) hK
  have hfit (r : List ℕ) (hr : Bounded K r) (hl : r.length ≤ 14) : Fits W G (g, r) :=
    fits_of_bounded hgK hG hr ((Nat.mul_le_mul_right _ hl).trans hW)
  -- the initialization
  have h₀ := hLK (Nat.zero_le _)
  simp only [sweepLocals, sweepState, List.take_zero, List.foldl_nil, List.nil_append,
    List.drop_zero, pow_zero, List.cons_append, bounded_cons, bounded_nil, and_true] at h₀
  have hinit : P.Runs w W G (SweepBody.init s) (g, [c₀, c₁, c₂, c₃, c₄, c₅]) n
      (g, sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v 0) := by
    refine runs_of_eq (.seq (.load ?_ ?_) (.seq (.load ?_ ?_) (.seq (.assign ?_ ?_)
      (.seq (.load ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.load ?_ ?_) (.seq (.assign ?_ ?_)
      (.seq (.assign ?_ ?_) (.seq (.load ?_ ?_) (.load ?_ ?_)))))))))) ?_
    all_goals first
      | (simp [-List.getD_eq_getElem?_getD, List.getD_cons_succ, List.getD_cons_zero, write, hval,
          htop, hdt, hlen, hreg, hacc, sweepLocals, sweepState]; done)
      | (apply hfit <;> simp only [bounded_cons, bounded_nil, and_true, List.length_cons,
          List.length_nil, zero_add, Nat.reduceAdd, Nat.reduceLeDiff, write, List.headD_cons,
          List.tail_cons, List.tail_nil, Expr.eval_add, Expr.eval_reg, Expr.eval_const,
          List.getD_cons_succ, List.getD_cons_zero, hval, htop, hdt, hlen, hreg, hacc];
          (and_intros <;> omega))
  -- the loop
  have hloop := Triple.loop (P := P) (w := w) (W := W) (G := G) (n := n)
    (I := fun x => ∃ i ≤ sw.len, x = (g, sweepLocals sw [c₀, c₁, c₂, c₃, c₄, c₅] rl acc v i))
    (a := .reg 10) (b := .reg 9) (s := SweepBody.step) (fun x => sw.len - x.2.getD 10 0)
    (fun x ⟨i, hi, hx⟩ _ => hx ▸ hfit _ (hLK hi) (by simp [sweepLocals]))
    (fun k x ⟨⟨i, hi, hx⟩, hlt, hk⟩ => by
      subst hx
      have hil : i < sw.len := by simpa [sweepLocals] using hlt
      refine ⟨_, runs_sweepStep hmask hnorm hdot hrl hrlM hil hfit (hLK hi) (hLK hil),
        ⟨i + 1, hil, rfl⟩, ?_⟩
      simp [sweepLocals] at hk ⊢
      omega)
  obtain ⟨x, hxr, ⟨i, hi, rfl⟩, hge⟩ := hloop _ ⟨0, Nat.zero_le _, rfl⟩
  obtain rfl : i = sw.len := by simp [sweepLocals] at hge; omega
  -- the stores
  have hLb := hLK (le_refl sw.len)
  simp only [sweepLocals, List.drop_eq_nil_of_le hrl.le, List.append_nil] at hxr hLb
  have hfit' {g' : List ℕ} (hg' : Small g.length K g') : Fits W G (g', _) :=
    ⟨hg'.width_le.trans hG, (Small.width_le ⟨by simp, hLb⟩).trans hW⟩
  have hg₁ := Small.write ⟨le_rfl, hgK⟩ hslots.1 (hLb _ (by simp [sweepState, Sweep.run] :
    Nat.ofDigits (sw.top + 1) (sw.run rl acc v).reg ∈ _))
  have hg₂ := hg₁.write hslots.2
    (hLb _ (by simp [sweepState, Sweep.run] : (sw.run rl acc v).acc ∈ _))
  exact ⟨_, .seq hinit (.seq hxr (.seq (runs_store' rfl (hfit' ⟨le_rfl, hgK⟩) (hfit' hg₁))
    (runs_store' rfl (hfit' hg₁) (hfit' hg₂)))), hLb⟩

/-! ### The key test -/

namespace KeyBody

/-- The entry of the key table at the accumulator. -/
private abbrev bit : Expr := .mod (.div (.reg 4) (.reg 2)) (.const 2)

/-- The key table with the entry at the accumulator flipped. -/
private abbrev flip : Expr :=
  .add (.sub (.reg 4) (.mul bit (.reg 2))) (.mul (.sub (.const 1) bit) (.reg 2))

/-- The start of the key test: the accumulator `a`, the power `1` and the table. -/
private abbrev start (table acc : ℕ) : Stmt :=
  .seq (.load 1 acc) <| .seq (.assign 2 (.const 1)) <| .seq (.assign 3 (.const 0)) (.load 4 table)

/-- The start of the key test, then the power `2 ^ a`. -/
private abbrev init (table acc : ℕ) : Stmt :=
  .seq (start table acc) <| .loop (.reg 3) (.reg 1)
    (.seq (.assign 2 (.mul (.reg 2) (.const 2))) (.assign 3 (.add (.reg 3) (.const 1))))

end KeyBody

/-- **The key test, as a procedure.** Its value is the entry of the key table (global register
`table`) at the accumulator of the second stage (global register `acc`). With the argument `0` it
also flips that entry. -/
def keyBody (table acc : ℕ) : Stmt :=
  .seq (KeyBody.init table acc) <|
  .seq (.ite (.reg 0) (.const 1) (.store table KeyBody.flip) .skip) (.assign 0 KeyBody.bit)

/-- **The key test on a packed table.** -/
theorem runs_keyBody {P : WithCalls} {w : List Bool} {W G K n : ℕ} (table acc : ℕ)
    {g tl : List ℕ} {a mode : ℕ} (htab : g.getD table 0 = Nat.ofDigits 2 tl)
    (hacc : g.getD acc 0 = a) (ha : a < tl.length) (htl : ∀ x ∈ tl, x < 2) (hmode : mode < 2)
    (hgK : ∀ x ∈ g, x < 2 ^ K) (hG : g.length * (2 * K + 1) ≤ G) (hW : 5 * (2 * K + 1) ≤ W)
    (hslot : table < g.length) (hK : tl.length ≤ K) :
    ∃ r, P.Runs w W G (keyBody table acc) (g, [mode]) n
      ((if mode = 0 then write g table (Nat.ofDigits 2 (tl.set a (1 - tl.getD a 0))) else g), r) ∧
      r.getD 0 0 = tl.getD a 0 := by
  have hT : Nat.ofDigits 2 tl < 2 ^ K := (Nat.ofDigits_lt_base_pow_length (by norm_num)
    htl).trans_le (Nat.pow_le_pow_right (by norm_num) hK)
  have haK : 2 ^ a < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have haK' : a < 2 ^ K := (Nat.lt_two_pow_self).trans haK
  have hpowa (i : ℕ) (hi : i ≤ a) : 2 ^ i < 2 ^ K :=
    (Nat.pow_le_pow_right (by norm_num) hi).trans_lt haK
  have hfit {r : List ℕ} (hr : Bounded K r) (hl : r.length ≤ 5) : Fits W G (g, r) :=
    fits_of_bounded hgK hG hr ((Nat.mul_le_mul_right _ hl).trans hW)
  have h2K := two_le_two_pow_of_lt (ha.trans_le hK)
  have hm : mode < 2 ^ K := by omega
  have hstart : P.Runs w W G (KeyBody.start table acc) (g, [mode]) n
      (g, [mode, a, 1, 0, Nat.ofDigits 2 tl]) := by
    refine runs_of_eq (.seq (.load ?_ ?_) (.seq (.assign ?_ ?_) (.seq (.assign ?_ ?_)
      (.load ?_ ?_)))) ?_
    all_goals first
      | (simp [-List.getD_eq_getElem?_getD, write, hacc, htab]; done)
      | (apply hfit <;> simp only [bounded_cons, bounded_nil, and_true, List.length_cons,
          List.length_nil, write, List.headD_cons, List.tail_cons, List.tail_nil, hacc, htab,
          Expr.eval_const, zero_add, Nat.reduceAdd, Nat.reduceLeDiff];
          (and_intros <;> omega))
  have hloop := Triple.loop (P := P) (w := w) (W := W) (G := G) (n := n)
    (I := fun x => ∃ i ≤ a, x = (g, [mode, a, 2 ^ i, i, Nat.ofDigits 2 tl])) (a := .reg 3)
    (b := .reg 1) (s := .seq (.assign 2 (.mul (.reg 2) (.const 2)))
      (.assign 3 (.add (.reg 3) (.const 1)))) (fun x => a - x.2.getD 3 0)
    (fun x ⟨i, hi, hx⟩ _ => hx ▸ hfit (by simp only [Bounded, List.mem_cons, List.not_mem_nil,
        or_false, forall_eq_or_imp, ↓forallImpEq, forall_const]; and_intros <;> first | omega |
      exact hpowa i hi) (by simp))
    (fun k x ⟨⟨i, hi, hx⟩, hlt, hk⟩ => by
      subst hx
      have hia : i < a := by simpa using hlt
      refine ⟨_, runs_of_eq (.seq (.assign (hfit ?_ ?_) (hfit ?_ ?_)) (.assign (hfit ?_ ?_)
        (hfit ?_ ?_))) ?_, ⟨i + 1, hia, rfl⟩, ?_⟩
      all_goals simp only [List.getD_cons_succ, List.getD_cons_zero, bounded_cons, bounded_nil,
          and_true, List.length_cons, List.length_nil, write, List.headD_cons, List.tail_cons,
          Expr.eval_mul, Expr.eval_reg, Expr.eval_const, Expr.eval_add, pow_succ] at hk ⊢
      all_goals first | omega | (and_intros <;> first | omega | exact hpowa i hia.le |
        (rw [← pow_succ]; exact hpowa (i + 1) hia)))
  obtain ⟨x, hxr, ⟨i, hi, rfl⟩, hge⟩ := hloop _ ⟨0, Nat.zero_le _, rfl⟩
  have hia : i = a := by simp at hge; omega
  subst hia
  -- the entry and the flip
  have hsplit : tl = tl.take i ++ tl[i] :: tl.drop (i + 1) := by
    rw [← List.drop_eq_getElem_cons ha, List.take_append_drop]
  have hti := htl _ (List.getElem_mem ha)
  have hlen : (tl.take i).length = i := by simp; omega
  have hdig := ofDigits_digit (y := 1 - tl[i]) (l₁ := tl.take i) (l₂ := tl.drop (i + 1))
    (fun z hz => htl z (List.mem_of_mem_take hz)) hti
  rw [← hsplit, hlen] at hdig
  have hget : tl.getD i 0 = tl[i] := by simp [ha]
  have hset : tl.set i (1 - tl.getD i 0) = tl.take i ++ (1 - tl[i]) :: tl.drop (i + 1) := by
    rw [List.set_eq_take_append_cons_drop, ite_eq_left ha, hget]
  set L := [mode, i, 2 ^ i, i, Nat.ofDigits 2 tl] with hL
  have hbit : KeyBody.bit.eval L = tl.getD i 0 := by
    simp only [Expr.eval, hL]
    simp [-List.getD_eq_getElem?_getD, List.getD_cons_succ, List.getD_cons_zero, hdig.1, hget]
  have hflip : KeyBody.flip.eval L = Nat.ofDigits 2 (tl.set i (1 - tl.getD i 0)) := by
    simp only [Expr.eval] at hbit ⊢
    rw [hbit, hset, ← hdig.2, hget]
    simp [-List.getD_eq_getElem?_getD, List.getD_cons_succ, List.getD_cons_zero, hL,
      Nat.mul_comm]
  have hLb : Bounded K L := by
    simp only [hL, bounded_cons, bounded_nil, and_true]
    omega
  have hF : Nat.ofDigits 2 (tl.set i (1 - tl.getD i 0)) < 2 ^ K :=
    (Nat.ofDigits_lt_base_pow_length (by norm_num) (by
      intro z hz
      rw [hset] at hz
      simp only [List.mem_append, List.mem_cons] at hz
      rcases hz with hz | rfl | hz
      exacts [htl z (List.mem_of_mem_take hz), by omega, htl z (List.mem_of_mem_drop hz)])).trans_le
      (by rw [List.length_set]; exact Nat.pow_le_pow_right (by norm_num) hK)
  have hg' := bounded_write hgK hF (j := table)
  have hl' := length_write_of_lt hslot (Nat.ofDigits 2 (tl.set i (1 - tl.getD i 0)))
  have hite : P.Runs w W G (.ite (.reg 0) (.const 1) (.store table KeyBody.flip) .skip) (g, L) n
      ((if mode = 0 then write g table (Nat.ofDigits 2 (tl.set i (1 - tl.getD i 0))) else g),
        L) := by
    by_cases h0 : mode = 0
    · subst h0
      exact .ite_lt (by simp [hL]) (runs_store' hflip (hfit hLb (by simp [hL]))
        (fits_of_bounded hg' (hl' ▸ hG) hLb (by simp [hL]; omega)))
    · rw [ite_eq_right h0]
      exact .ite_ge (by simp [hL]; omega) (.skip (hfit hLb (by simp [hL])))
  obtain ⟨hgK', hlK'⟩ : Bounded K (if mode = 0 then write g table
      (Nat.ofDigits 2 (tl.set i (1 - tl.getD i 0))) else g) ∧ (if mode = 0 then write g table
      (Nat.ofDigits 2 (tl.set i (1 - tl.getD i 0))) else g).length = g.length := by
    split
    exacts [⟨hg', hl'⟩, ⟨hgK, rfl⟩]
  have hb2 : tl.getD i 0 < 2 ^ K := by rw [hget]; omega
  have hLb' := bounded_write hLb hb2 (j := 0)
  refine ⟨_, .seq (.seq hstart hxr) (.seq hite (runs_of_eq (.assign (fits_of_bounded hgK'
    (hlK' ▸ hG) hLb (by simp [hL]; omega)) (fits_of_bounded hgK' (hlK' ▸ hG) (hbit ▸ hLb')
    (by simp [hL, write]; omega))) (by rw [hbit]))), ?_⟩
  simp [write, hL]

/-! ### The vertex test -/

/-- The procedures that the vertex test calls and the first of its twelve global registers. -/
structure VertexEqIndex where
  /-- The endpoints: called with the argument of the test and a side, `0` or `1`. -/
  visit : ℕ
  /-- The pass of the first stage, with body `sweepBody ix.stage₁`. -/
  sweep₁ : ℕ
  /-- The pass of the second stage, with body `sweepBody ix.stage₂`. -/
  sweep₂ : ℕ
  /-- The key test, with body `keyBody (ix.base + 4) (ix.base + 3)`. -/
  key : ℕ
  /-- The first global register of the test (`Cslib.Catalytic.vertexBlock`). -/
  base : ℕ

namespace VertexEqIndex

variable (ix : VertexEqIndex)

/-- The global registers of the first stage; its passes read the visited value. -/
abbrev stage₁ : SweepSlots := ⟨ix.base, ix.base + 1, ix.base + 6, ix.base + 7, ix.base + 8,
  ix.base + 5⟩

/-- The global registers of the second stage; its passes read the accumulator of the first. -/
abbrev stage₂ : SweepSlots := ⟨ix.base + 2, ix.base + 3, ix.base + 9, ix.base + 10, ix.base + 11,
  ix.base + 1⟩

end VertexEqIndex

/-- The twelve global registers of the vertex test, from `ix.base` on: the packed register and
the accumulator of each stage, the packed key table, the visited value, and the parameters of the
two stages. -/
@[expose] def vertexBlock (w : VertexWidths) (m : VertexMemory) (val : ℕ) : List ℕ :=
  [Nat.ofDigits (w.top₁ + 1) m.reg₁, m.acc₁, Nat.ofDigits (w.top₂ + 1) m.reg₂, m.acc₂,
    Nat.ofDigits 2 m.table, val, w.top₁, w.digitTop₁, w.len₁, w.top₂, w.digitTop₂, w.len₂]

/-- The coefficients of the squared-distance pass of a phase (`Cslib.Catalytic.sqDistSweep`), as
`a + b * top` by two numbers each. -/
private def sweepCoefs (neg : Bool) (q : ℕ) : List ℕ :=
  (if q = 0 then [1, 0] else if q = 2 then [0, 1] else [0, 0]) ++
  (if q < 2 then (if neg then [0, 1] else [1, 0]) else [0, 0]) ++
  (if q = 1 then (if neg then [2, 0] else [0, 2])
    else if q = 3 then (if neg then [0, 2] else [2, 0])
    else [0, 0])

private theorem sweepCoefs_spec (top digitTop len : ℕ) (neg : Bool) (q : Fin 4) :
    SweepCoefs (sqDistSweep top digitTop len neg q) (sweepCoefs neg q.val) := by
  fin_cases q <;> cases neg <;> simp [SweepCoefs, sqDistSweep, sweepCoefs] <;> ring

/-- A call of a pass with the coefficients of a phase. -/
private abbrev callSweep (proc : ℕ) (neg : Bool) (q : ℕ) : Stmt :=
  .seq (.call 3 proc ((sweepCoefs neg q).map .const)) (.assign 3 (.const 0))

/-- A call of the key test in a mode: with `0` it flips the entry, with `1` it adds the entry
to the result bit (local register `2`). -/
private abbrev callKey (proc mode : ℕ) : Stmt :=
  .seq (.call 3 proc [.const mode]) <|
  .seq (if mode = 1 then .assign 2 (.mod (.add (.reg 2) (.reg 3)) (.const 2)) else .skip)
    (.assign 3 (.const 0))

/-- The work of a phase of the vertex test once the visited value is in its global register: the
key test at the start of a block of sixteen phases; the pass of the second stage at the start of a
block of four; the pass of the first stage; and the visited value cleared. The local registers are
an argument, a cleared register, the result bit and a scratch register. -/
private def vertexPhaseRest (ix : VertexEqIndex) (p : Fin 64) : Stmt :=
  .seq (if p.val % 16 = 0 then callKey ix.key (p.val / 16 % 2) else .skip) <|
  .seq (if p.val % 4 = 0 then callSweep ix.sweep₂ (decide (p.val / 16 % 2 = 1)) (p.val / 4 % 4)
    else .skip) <|
  .seq (callSweep ix.sweep₁ (decide (p.val / 4 % 4 % 2 = 1)) (p.val % 4))
    (.store (ix.base + 5) (.const 0))

/-- One phase of the vertex test: the visit of an endpoint, stored in the global register of the
visited value, and the work of the phase (`Cslib.Catalytic.vertexPhaseRest`). The local registers
are the argument, the visited value, the result bit and a scratch register. -/
private def vertexEqPhase (ix : VertexEqIndex) (p : Fin 64) : Stmt :=
  .seq (.call 1 ix.visit [.reg 0, .const (p.val % 2)]) <|
  .seq (.store (ix.base + 5) (.reg 1)) <| .seq (.assign 1 (.const 0)) (vertexPhaseRest ix p)

/-- **The catalytic vertex test, as a procedure.** Its argument `u` is passed to the endpoints;
its value is `1` if the endpoints are equal and `0` otherwise. -/
def vertexEqBody (ix : VertexEqIndex) : Stmt :=
  .seq (.assign 3 (.const 0)) <|
  .seq ((List.finRange 64).foldr (fun p s => .seq (vertexEqPhase ix p) s) .skip)
    (.assign 0 (.reg 2))

/-- The work of the phases `k ≤ p < k + n`, selected by the value `p` of local register `0`
(`Cslib.Catalytic.vertexPhaseRest`). -/
private def vertexPhaseSwitch (ix : VertexEqIndex) : ℕ → ℕ → Stmt
  | _, 0 => .skip
  | k, n + 1 => .ite (.reg 0) (.const (k + 1))
      (if h : k < 64 then vertexPhaseRest ix ⟨k, h⟩ else .skip) (vertexPhaseSwitch ix (k + 1) n)

/-- **A phase at an endpoint.** Called with a phase `p < 64` and a visited value `v`, the procedure
stores `v` in the global register of the visited value, does the work of phase `p` on the memory of
the test, and returns the bit that the phase adds to the result. A visit that runs at an endpoint
calls it there (`Cslib.Catalytic.vertexEqLeafBody`), so that the endpoint is never returned. -/
def vertexPhaseBody (ix : VertexEqIndex) : Stmt :=
  .seq (.store (ix.base + 5) (.reg 1)) <| .seq (.assign 1 (.const 0)) <|
  .seq (.assign 3 (.const 0)) <| .seq (vertexPhaseSwitch ix 0 64) (.assign 0 (.reg 2))

/-- One phase of the vertex test whose visits run the phase at the endpoint: the visit, called with
the argument, the side and the phase, returns the bit of the phase, which is added to the result
bit. -/
private def vertexEqLeafPhase (ix : VertexEqIndex) (p : Fin 64) : Stmt :=
  .seq (.call 3 ix.visit [.reg 0, .const (p.val % 2), .const p.val]) <|
  .seq (.assign 2 (.mod (.add (.reg 2) (.reg 3)) (.const 2))) (.assign 3 (.const 0))

/-- **The catalytic vertex test with the phases at the endpoints, as a procedure.** As
`Cslib.Catalytic.vertexEqBody`, but no endpoint is returned to the test: phase `p` calls the visit
with the argument `u`, the side `p % 2` and `p`, and the visit is to run phase `p` while it is at
the endpoint (by a call of `Cslib.Catalytic.vertexPhaseBody`) and to return only the bit of the
phase. Across the visits the test keeps `u`, the result bit and a scratch register. -/
def vertexEqLeafBody (ix : VertexEqIndex) : Stmt :=
  .seq (.assign 3 (.const 0)) <|
  .seq ((List.finRange 64).foldr (fun p s => .seq (vertexEqLeafPhase ix p) s) .skip)
    (.assign 0 (.reg 2))

/-! #### Registers of a block in a list of global registers -/

private theorem write_append (pre l : List ℕ) (k v : ℕ) :
    write (pre ++ l) (pre.length + k) v = pre ++ write l k v := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    rw [List.cons_append, List.length_cons, show pre.length + 1 + k = (pre.length + k) + 1 by omega]
    simp [write, ih]

private theorem write_append_left {l : List ℕ} (post : List ℕ) {k : ℕ} (hk : k < l.length)
    (v : ℕ) : write (l ++ post) k v = write l k v ++ post := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => simp [write, ih (Nat.lt_of_succ_lt_succ hk)]

private theorem getD_append_length (pre l : List ℕ) (k : ℕ) :
    (pre ++ l).getD (pre.length + k) 0 = l.getD k 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]

/-! #### Well-formed memories -/

/-- The lengths and bounds of the stored memory of a catalytic state. -/
private abbrev Wf (w : VertexWidths) (m : VertexMemory) : Prop :=
  m.reg₁.length = w.len₁ ∧ (∀ x ∈ m.reg₁, x < w.top₁ + 1) ∧ m.acc₁ < w.top₁ + 1 ∧
    m.reg₂.length = w.len₂ ∧ (∀ x ∈ m.reg₂, x < w.top₂ + 1) ∧ m.acc₂ < w.top₂ + 1 ∧
    m.table.length = w.top₂ + 1 ∧ ∀ x ∈ m.table, x < 2

private theorem wf_ofState {B n : ℕ} (T : VertexCatState B n) :
    Wf (vertexWidths B n) (.ofState T) := by
  obtain ⟨T₁, T₂, W⟩ := T
  have h₁ : 2 ^ outerAccBits B n - 1 + 1 = 2 ^ outerAccBits B n :=
    Nat.sub_add_cancel Nat.one_le_two_pow
  have h₂ : 2 ^ innerAccBits B n - 1 + 1 = 2 ^ innerAccBits B n :=
    Nat.sub_add_cancel Nat.one_le_two_pow
  simp only [Wf, VertexMemory.ofState, vertexWidths, residues, h₁, h₂, List.length_ofFn,
    List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]
  and_intros <;> first | trivial | (intro i; exact ZMod.val_lt _) | exact ZMod.val_lt _

/-- The sizes of the parameters of the test, against the bits of the catalytic state. -/
private theorem vertexWidths_le (B n : ℕ) :
    let w := vertexWidths B n
    (w.top₁ + 1) ^ w.len₁ ≤ 2 ^ vertexCatBits B n ∧ w.top₁ + 1 ≤ 2 ^ vertexCatBits B n ∧
      w.digitTop₁ + 1 ≤ 2 ^ vertexCatBits B n ∧ w.len₁ ≤ vertexCatBits B n ∧
      (w.top₂ + 1) ^ w.len₂ ≤ 2 ^ vertexCatBits B n ∧ w.top₂ + 1 ≤ vertexCatBits B n ∧
      w.digitTop₂ + 1 ≤ 2 ^ vertexCatBits B n ∧ w.len₂ ≤ vertexCatBits B n ∧ 1 < w.top₁ + 1 ∧
      1 < w.top₂ + 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆₇⟩ := le_vertexCatBits B n
  have h₆ : outerDigits B n * outerAccBits B n ≤ vertexCatBits B n := by omega
  have h₇ : innerDigits B n * innerAccBits B n ≤ vertexCatBits B n := by omega
  have hq₁ : outerChunkBits B ≤ outerAccBits B n := by simp only [outerAccBits]; omega
  have hq₂ : innerChunkBits B ≤ innerAccBits B n := by simp only [innerAccBits]; omega
  have hk₁ : 0 < outerAccBits B n := by simp [outerAccBits]
  have hk₂ : 0 < innerAccBits B n := by simp [innerAccBits]
  have e (k : ℕ) : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel Nat.one_le_two_pow
  have hp {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) h
  have h1 {k : ℕ} (hk : 0 < k) : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
  simp only [vertexWidths, e, ← pow_mul]
  refine ⟨hp (by rw [Nat.mul_comm]; exact h₆), hp h₁, hp (hq₁.trans h₁), h₃,
    hp (by rw [Nat.mul_comm]; exact h₇), h₅, hp (hq₂.trans h₂), h₄, h1 hk₁, h1 hk₂⟩

private theorem bounded_block {B n K : ℕ} (hK : vertexCatBits B n < K) {m : VertexMemory}
    (hm : Wf (vertexWidths B n) m) {val : ℕ} (hval : val < 2 ^ K) :
    Bounded K (vertexBlock (vertexWidths B n) m val) := by
  obtain ⟨e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₈, e₉, e₁₀⟩ := vertexWidths_le B n
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩ := hm
  have hVK : 2 ^ vertexCatBits B n < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) hK
  have hV : vertexCatBits B n < 2 ^ vertexCatBits B n := Nat.lt_two_pow_self
  have p₁ := Nat.ofDigits_lt_base_pow_length e₉ m₂
  have p₂ := Nat.ofDigits_lt_base_pow_length e₁₀ m₅
  have p₃ := Nat.ofDigits_lt_base_pow_length (by norm_num) m₈
  rw [m₁] at p₁
  rw [m₄] at p₂
  rw [m₇] at p₃
  have p₄ : 2 ^ ((vertexWidths B n).top₂ + 1) ≤ 2 ^ vertexCatBits B n :=
    Nat.pow_le_pow_right (by norm_num) e₆
  simp only [Bounded, vertexBlock, List.mem_cons, List.not_mem_nil, or_false]
  rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> omega

/-- **The block of a stored state is small.** The twelve global registers of the vertex test that
hold the stored form of a catalytic state and a visited value below `2 ^ K` are below `2 ^ K`, once
`vertexCatBits B n < K`. A visit that starts on these registers needs this bound to fit. -/
theorem vertexBlock_ofState_lt {B n K : ℕ} (hK : vertexCatBits B n < K) (T : VertexCatState B n)
    {val : ℕ} (hval : val < 2 ^ K) :
    ∀ x ∈ vertexBlock (vertexWidths B n) (.ofState T) val, x < 2 ^ K :=
  bounded_block hK (wf_ofState T) hval

/-! #### The phases -/

private theorem width_le_one {u c : ℕ} (hc : c < 2) : width [u, 0, c, 0] ≤ width [u, 0, 1, 0] := by
  interval_cases c <;> simp


section Phase

variable {P : WithCalls} {word : List Bool} {W G K : ℕ} (ix : VertexEqIndex) {B n₀ : ℕ}
  {pre post : List ℕ}

/-- The global registers with the block of the test holding a memory and a visited value. -/
private abbrev glob (B n₀ : ℕ) (pre post : List ℕ) (m : VertexMemory) (val : ℕ) : List ℕ :=
  pre ++ (vertexBlock (vertexWidths B n₀) m val ++ post)

private theorem glob_getD (hpre : pre.length = ix.base) (m : VertexMemory) (val k : ℕ)
    (hk : k < 12) : (glob B n₀ pre post m val).getD (ix.base + k) 0 =
      (vertexBlock (vertexWidths B n₀) m val).getD k 0 := by
  rw [← hpre, getD_append_length]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [vertexBlock]; omega :
    k < (vertexBlock (vertexWidths B n₀) m val).length)]

private theorem glob_length (m : VertexMemory) (val : ℕ) :
    (glob B n₀ pre post m val).length = pre.length + 12 + post.length := by
  simp [vertexBlock]; omega

/-- A write to a register of the block, at `ix.base + k`, writes to the block. -/
private theorem write_block (hpre : pre.length = ix.base) {l : List ℕ} {k j : ℕ}
    (hj : j = ix.base + k := by rfl) (hk : k < l.length) (v : ℕ) :
    write (pre ++ (l ++ post)) j v = pre ++ (write l k v ++ post) := by
  rw [hj, ← hpre, write_append, write_append_left _ hk]

/-- A store to the global register of the visited value. -/
private theorem runs_storeVal (hpre : pre.length = ix.base) {m : VertexMemory} {v x : ℕ} {e : Expr}
    {r : List ℕ} {n : ℕ} (he : e.eval r = x) (h₁ : Fits W G (glob B n₀ pre post m v, r))
    (h₂ : Fits W G (glob B n₀ pre post m x, r)) :
    P.Runs word W G (.store (ix.base + 5) e) (glob B n₀ pre post m v, r) n
      (glob B n₀ pre post m x, r) := by
  have e₅ : write (glob B n₀ pre post m v) (ix.base + 5) x = glob B n₀ pre post m x :=
    write_block ix hpre rfl (by simp [vertexBlock]) x
  exact e₅ ▸ runs_store' he h₁ (e₅ ▸ h₂)

private theorem bounded_glob (hK : vertexCatBits B n₀ < K) (hpreK : Bounded K pre)
    (hpostK : Bounded K post) {m : VertexMemory} (hm : Wf (vertexWidths B n₀) m) {val : ℕ}
    (hval : val < 2 ^ K) : Bounded K (glob B n₀ pre post m val) := by
  intro z hz
  simp only [List.mem_append] at hz
  rcases hz with hz | hz | hz
  exacts [hpreK z hz, bounded_block hK hm hval z hz, hpostK z hz]

variable (hpre : pre.length = ix.base) (hK : vertexCatBits B n₀ < K)
  (hpreK : ∀ x ∈ pre, x < 2 ^ K) (hpostK : ∀ x ∈ post, x < 2 ^ K)
  (hG : (pre.length + 12 + post.length) * (2 * K + 1) ≤ G)
  (hW : 14 * (2 * K + 1) ≤ W)
include hpre hK hpreK hpostK hG hW

omit hpre hW in
private theorem fits_glob {L : ℕ} (hW : L * (2 * K + 1) ≤ W) {m : VertexMemory}
    (hm : Wf (vertexWidths B n₀) m) {val : ℕ} (hval : val < 2 ^ K) {r : List ℕ} (hr : Bounded K r)
    (hl : r.length ≤ L) : Fits W G (glob B n₀ pre post m val, r) :=
  fits_of_bounded (bounded_glob hK hpreK hpostK hm hval) (by rw [glob_length]; exact hG) hr
    ((Nat.mul_le_mul_right _ hl).trans hW)

omit hpre hK hpreK hpostK hG hW in
private theorem bounded_sweepCoefs (hK : 2 ≤ K) (neg : Bool) (q : ℕ) :
    Bounded K (sweepCoefs neg q) := by
  have h2 : 2 < 2 ^ K :=
    lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hK)
  intro z hz
  simp only [sweepCoefs, List.mem_append] at hz
  split_ifs at hz <;> simp at hz <;> omega

/-- A call of the pass of the first stage (`outer`), or of the second, which reads the accumulator
of the first. -/
private theorem runs_callStage (outer : Bool)
    (hs : P.body (bif outer then ix.sweep₁ else ix.sweep₂) =
      sweepBody (bif outer then ix.stage₁ else ix.stage₂))
    {m : VertexMemory} (hm : Wf (vertexWidths B n₀) m) {v : ℕ} (hv : v < 2 ^ K) (neg : Bool)
    (q : Fin 4) {r : List ℕ} (hr : Bounded K r) (hrl : r.length = 4) {nb : ℕ}
    (hn : width r + 1 ≤ nb) :
    P.Runs word W G (callSweep (bif outer then ix.sweep₁ else ix.sweep₂) neg q.val)
      (glob B n₀ pre post m v, r) nb (glob B n₀ pre post (bif outer then
        m.outer (vertexWidths B n₀) neg q v else m.inner (vertexWidths B n₀) neg q) v,
        write r 3 0) ∧
      Wf (vertexWidths B n₀) (bif outer then m.outer (vertexWidths B n₀) neg q v else
        m.inner (vertexWidths B n₀) neg q) := by
  set vw := vertexWidths B n₀
  obtain ⟨e₁, e₂, e₃, -, e₅, e₆, e₇, -, -, -⟩ := vertexWidths_le B n₀
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩ := id hm
  have hVK : 2 ^ vertexCatBits B n₀ < 2 ^ K := Nat.pow_lt_pow_right (by norm_num) hK
  have hV : vertexCatBits B n₀ < 2 ^ vertexCatBits B n₀ := Nat.lt_two_pow_self
  have hgd (k : ℕ) (hk : k < 12 := by norm_num) {x : ℕ}
      (hx : (vertexBlock vw m v).getD k 0 = x := by rfl) :
      (glob B n₀ pre post m v).getD (ix.base + k) 0 = x :=
    (glob_getD ix hpre m v k hk).trans hx
  have hgK := bounded_glob hK hpreK hpostK hm hv
  have hcK := bounded_sweepCoefs (K := K) (by omega) neg q
  have hgG : (glob B n₀ pre post m v).length * (2 * K + 1) ≤ G := by rw [glob_length]; exact hG
  -- the body, by stage
  obtain ⟨r', hbody, hr'K, hm'⟩ : ∃ r', P.Runs word W G (sweepBody (bif outer then ix.stage₁ else
      ix.stage₂)) (glob B n₀ pre post m v, sweepCoefs neg q) 0 (glob B n₀ pre post
        (bif outer then m.outer vw neg q v else m.inner vw neg q) v, r') ∧ Bounded K r' ∧
      Wf vw (bif outer then m.outer vw neg q v else m.inner vw neg q) := by
    cases outer
    · obtain ⟨h₁, h₂, h₃, -⟩ := sweepState_bounds (v := m.acc₁)
        (sqDistSweep vw.top₂ vw.digitTop₂ vw.len₂ neg q) m.reg₂ vw.len₂
      obtain ⟨r', hr', hr'K⟩ := runs_sweepBody (P := P) (w := word) (n := 0) ix.stage₂
        (rl := m.reg₂) (sweepCoefs_spec _ _ _ neg q) (hgd 9) (hgd 10) (hgd 11) (hgd 2) (hgd 3)
        (hgd 1) m₄ m₅ hgK hcK hgG hW (by simp only [glob_length]; omega)
        ⟨lt_of_le_of_lt e₅ hVK, lt_of_le_of_lt e₆ (hV.trans hVK), lt_of_le_of_lt e₇ hVK⟩
      rw [write_block ix hpre (k := 2) rfl (by simp [vertexBlock]),
        write_block ix hpre (k := 3) rfl (by simp [vertexBlock, write])] at hr'
      exact ⟨r', hr', hr'K, m₁, m₂, m₃, h₁.trans (min_eq_left m₄.ge), h₂,
        h₃.trans_le (max_le le_rfl m₆), m₇, m₈⟩
    · obtain ⟨h₁, h₂, h₃, -⟩ := sweepState_bounds (v := v)
        (sqDistSweep vw.top₁ vw.digitTop₁ vw.len₁ neg q) m.reg₁ vw.len₁
      obtain ⟨r', hr', hr'K⟩ := runs_sweepBody (P := P) (w := word) (n := 0) ix.stage₁
        (rl := m.reg₁) (sweepCoefs_spec _ _ _ neg q) (hgd 6) (hgd 7) (hgd 8) (hgd 0) (hgd 1)
        (hgd 5) m₁ m₂ hgK hcK hgG hW (by simp only [glob_length]; omega)
        ⟨lt_of_le_of_lt e₁ hVK, lt_of_le_of_lt e₂ hVK, lt_of_le_of_lt e₃ hVK⟩
      rw [write_block ix hpre (j := ix.base) (k := 0) rfl (by simp [vertexBlock]),
        write_block ix hpre (k := 1) rfl (by simp [vertexBlock, write])] at hr'
      exact ⟨r', hr', hr'K, h₁.trans (min_eq_left m₁.ge), h₂,
        h₃.trans_le (max_le le_rfl m₃), m₄, m₅, m₆, m₇, m₈⟩
  -- the call
  have hargs : ((sweepCoefs neg q).map Expr.const).map (·.eval r) = sweepCoefs neg q := by
    simp [List.map_map, Function.comp_def]
  have hr3 : Bounded K (write r 3 (r'.getD 0 0)) := bounded_write hr (getD_lt_of_bounded hr'K 0)
  have hl3 : (write r 3 (r'.getD 0 0)).length ≤ 14 := by rw [length_write_of_lt (by omega)]; omega
  have hf := fits_glob hK hpreK hpostK hG hW hm' hv hr3 hl3
  refine ⟨.seq (.call (fits_glob hK hpreK hpostK hG hW hm hv hr (by omega))
    (by rw [hargs, hs]; exact hbody) hf (by omega)) ?_, hm'⟩
  have := Runs.assign (P := P) (w := word) (n := nb) (i := 3) (e := .const 0) hf
    (fits_glob hK hpreK hpostK hG hW hm' hv (bounded_write hr3 (Nat.two_pow_pos K))
      (by rw [length_write, length_write_of_lt (by omega)]; omega))
  simpa [write_write] using this

/-- A call of the key test. -/
private theorem runs_callKey (hk : P.body ix.key = keyBody (ix.base + 4) (ix.base + 3))
    {m : VertexMemory} (hm : Wf (vertexWidths B n₀) m) {v : ℕ} (hv : v < 2 ^ K) (kp : Fin 4)
    (l : ZMod 2) {u : ℕ} (hu : u < 2 ^ K) {nb : ℕ} (hn : width [u, 0, l.val, 0] + 1 ≤ nb) :
    P.Runs word W G (callKey ix.key (kp.val % 2)) (glob B n₀ pre post m v, [u, 0, l.val, 0]) nb
      (glob B n₀ pre post (VertexMemory.key kp (m, l)).1 v,
        [u, 0, (VertexMemory.key kp (m, l)).2.val, 0]) ∧
      Wf (vertexWidths B n₀) (VertexMemory.key kp (m, l)).1 := by
  obtain ⟨-, -, -, -, -, e₆, -, -, -, -⟩ := vertexWidths_le B n₀
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆, m₇, m₈⟩ := id hm
  have hV : vertexCatBits B n₀ < 2 ^ vertexCatBits B n₀ := Nat.lt_two_pow_self
  have h2K := two_le_two_pow_of_lt hK
  have hl2 : l.val < 2 := ZMod.val_lt l
  set t := m.table.getD m.acc₂ 0 with ht
  have ht2 : t < 2 := by
    rw [ht, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact m₈ _ (List.getElem_mem _)
  have hfit {m' : VertexMemory} (hm' : Wf (vertexWidths B n₀) m') (c d : ℕ) (hc : c < 2)
      (hd : d < 2) : Fits W G (glob B n₀ pre post m' v, [u, 0, c, d]) :=
    fits_glob hK hpreK hpostK hG hW hm' hv (bounded_four hu (by omega) (by omega) (by omega))
      (by simp)
  obtain ⟨r', hr', hr'0⟩ := runs_keyBody (P := P) (w := word) (n := 0) (K := K) (W := W) (G := G)
    (ix.base + 4) (ix.base + 3) (g := glob B n₀ pre post m v) (tl := m.table) (a := m.acc₂)
    (mode := kp.val % 2) ((glob_getD ix hpre m v 4 (by norm_num)).trans rfl)
    ((glob_getD ix hpre m v 3 (by norm_num)).trans rfl) (by omega) m₈ (Nat.mod_lt _ (by norm_num))
    (bounded_glob hK hpreK hpostK hm hv) (by rw [glob_length]; exact hG)
    ((Nat.mul_le_mul_right _ (by norm_num : 5 ≤ 14)).trans hW) (by simp only [glob_length]; omega)
    (by omega)
  rw [← ht] at hr' hr'0
  have hcall {m' : VertexMemory} (hm' : Wf (vertexWidths B n₀) m')
      (h : P.Runs word W G (keyBody (ix.base + 4) (ix.base + 3)) (glob B n₀ pre post m v,
        [kp.val % 2]) 0 (glob B n₀ pre post m' v, r')) :
      P.Runs word W G (.call 3 ix.key [.const (kp.val % 2)]) (glob B n₀ pre post m v,
        [u, 0, l.val, 0]) nb (glob B n₀ pre post m' v, [u, 0, l.val, t]) :=
    runs_of_eq (.call (hfit hm _ _ hl2 (by omega)) (hk ▸ h)
      (by rw [hr'0]; exact hfit hm' _ _ hl2 ht2) (by omega)) (by rw [hr'0]; rfl)
  rcases Nat.mod_two_eq_zero_or_one kp.val with h | h
  · -- flip the entry
    have hm' : Wf (vertexWidths B n₀) { m with table := m.table.set m.acc₂ (1 - t) } := by
      refine ⟨m₁, m₂, m₃, m₄, m₅, m₆, by simpa using m₇, fun x hx => ?_⟩
      rcases List.mem_or_eq_of_mem_set hx with hx | rfl
      exacts [m₈ x hx, by omega]
    rw [ite_eq_left h, write_block ix hpre (k := 4) rfl (by simp [vertexBlock])] at hr'
    rw [h] at hcall hr'
    simp only [callKey, VertexMemory.key, h, Nat.zero_ne_one, ↓reduceIte, ← ht]
    have h₁ := hfit hm' l.val t hl2 ht2
    exact ⟨.seq (hcall hm' hr') (.seq (.skip h₁) (.assign h₁ (hfit hm' l.val 0 hl2 (by omega)))),
      hm'⟩
  · -- add the entry to the bit
    have hval : (l + (t : ZMod 2)).val = (l.val + t) % 2 := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt ht2]
    rw [ite_eq_right_of_eq_false _ _ (by simp [h])] at hr'
    rw [h] at hcall hr'
    simp only [callKey, VertexMemory.key, h, ↓reduceIte, one_ne_zero, ← ht, hval]
    have h₁ := hfit hm l.val t hl2 ht2
    have h₂ := hfit hm ((l.val + t) % 2) t (Nat.mod_lt _ (by norm_num)) ht2
    exact ⟨.seq (hcall hm hr') (.seq (.assign h₁ h₂)
      (.assign h₂ (hfit hm _ 0 (Nat.mod_lt _ (by norm_num)) (by omega)))), hm⟩

/-- **The work of a phase** follows the visit of the vertex test on stored numbers, once the visited
value is in its global register. -/
private theorem runs_phaseRest (hs₁ : P.body ix.sweep₁ = sweepBody ix.stage₁)
    (hs₂ : P.body ix.sweep₂ = sweepBody ix.stage₂)
    (hk : P.body ix.key = keyBody (ix.base + 4) (ix.base + 3)) {u val nb : ℕ}
    (hu : u < 2 ^ K) (hvK : val < 2 ^ K) (hn : width [u, 0, 1, 0] + 1 ≤ nb) (p : Fin 64)
    (T : VertexCatState B n₀) (l : ZMod 2) :
    P.Runs word W G (vertexPhaseRest ix p) (glob B n₀ pre post (.ofState T) val, [u, 0, l.val, 0])
      nb (glob B n₀ pre post (.ofState ((vertexEqProc B n₀).step p val (T, l)).1) 0,
        [u, 0, ((vertexEqProc B n₀).step p val (T, l)).2.val, 0]) := by
  set vw := vertexWidths B n₀
  have h2K := two_le_two_pow_of_lt hK
  have hfit {m : VertexMemory} (hm : Wf vw m) (v : ℕ) (hv : v < 2 ^ K) (c : ℕ) (hc : c < 2) :
      Fits W G (glob B n₀ pre post m v, [u, 0, c, 0]) :=
    fits_glob hK hpreK hpostK hG hW hm hv (bounded_four hu (by omega) (by omega) (by omega))
      (by simp)
  have hw (c : ℕ) (hc : c < 2) : width [u, 0, c, 0] + 1 ≤ nb := by
    have := width_le_one (u := u) hc; omega
  have hr (c : ℕ) (hc : c < 2) : Bounded K [u, 0, c, 0] :=
    bounded_four hu (by omega) (by omega) (by omega)
  -- the key test
  set s₁ := VertexMemory.keyStep p (.ofState T, l) with hs₁d
  have hl₁ : s₁.2.val < 2 := ZMod.val_lt _
  obtain ⟨hkey, hm₁⟩ : P.Runs word W G (if p.val % 16 = 0 then callKey ix.key (p.val / 16 % 2)
      else .skip) (glob B n₀ pre post (.ofState T) val, [u, 0, l.val, 0]) nb
      (glob B n₀ pre post s₁.1 val, [u, 0, s₁.2.val, 0]) ∧ Wf vw s₁.1 := by
    by_cases h : p.val % 16 = 0 <;> simp only [hs₁d, VertexMemory.keyStep, h, ↓reduceIte]
    · exact runs_callKey ix hpre hK hpreK hpostK hG hW hk (wf_ofState T) hvK (vertexPhase p).key l
        hu (hw _ (ZMod.val_lt l))
    · exact ⟨.skip (hfit (wf_ofState T) val hvK _ (ZMod.val_lt l)), wf_ofState T⟩
  -- the second stage
  set m₂ := s₁.1.innerStep vw p with hm₂
  obtain ⟨hinner, hm₂'⟩ : P.Runs word W G (if p.val % 4 = 0 then
      callSweep ix.sweep₂ (decide (p.val / 16 % 2 = 1)) (p.val / 4 % 4) else .skip)
      (glob B n₀ pre post s₁.1 val, [u, 0, s₁.2.val, 0]) nb
      (glob B n₀ pre post m₂ val, [u, 0, s₁.2.val, 0]) ∧ Wf vw m₂ := by
    by_cases h : p.val % 4 = 0 <;> simp only [hm₂, VertexMemory.innerStep, h, ↓reduceIte]
    · exact runs_callStage ix hpre hK hpreK hpostK hG hW false hs₂ hm₁ hvK _ (vertexPhase p).inner
        (hr _ hl₁) rfl (hw _ hl₁)
    · exact ⟨.skip (hfit hm₁ val hvK _ hl₁), hm₁⟩
  -- the first stage
  obtain ⟨houter, hm₃⟩ := runs_callStage ix hpre hK hpreK hpostK hG hW true hs₁ hm₂' hvK
    (decide ((vertexPhase p).inner.val % 2 = 1)) (vertexPhase p).outer (hr _ hl₁) rfl (hw _ hl₁)
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((show (nativeVertexProc vw).step p val (.ofState T, l) =
    (_, s₁.2) from rfl).symm.trans (nativeVertexProc_step B n₀ p val (T, l)))
  rw [← e₁, ← e₂]
  exact .seq hkey (.seq hinner (.seq houter (runs_storeVal ix hpre rfl (hfit hm₃ val hvK _ hl₁)
    (hfit hm₃ 0 (by omega) _ hl₁))))

/-- **One phase of the test** follows the visit of the vertex test on stored numbers. -/
private theorem runs_phase (hs₁ : P.body ix.sweep₁ = sweepBody ix.stage₁)
    (hs₂ : P.body ix.sweep₂ = sweepBody ix.stage₂)
    (hk : P.body ix.key = keyBody (ix.base + 4) (ix.base + 3)) {u x y Bv nb : ℕ}
    (hu : u < 2 ^ K) (hx : x < 2 ^ K) (hy : y < 2 ^ K)
    (hvisit : ∀ (T : VertexCatState B n₀) (s : ℕ), s < 2 →
      P.Triple word W G Bv (· = (glob B n₀ pre post (.ofState T) 0, [u, s])) (P.body ix.visit)
        fun z => z.1 = glob B n₀ pre post (.ofState T) 0 ∧ z.2.getD 0 0 = if s = 0 then x else y)
    (hn : width [u, 0, 1, 0] + 1 + Bv ≤ nb) (p : Fin 64) (T : VertexCatState B n₀) (l : ZMod 2) :
    P.Runs word W G (vertexEqPhase ix p) (glob B n₀ pre post (.ofState T) 0, [u, 0, l.val, 0]) nb
      (glob B n₀ pre post (.ofState ((vertexEqProc B n₀).step p
          (bif decide (p.val % 2 = 1) then y else x) (T, l)).1) 0,
        [u, 0, ((vertexEqProc B n₀).step p (bif decide (p.val % 2 = 1) then y else x) (T, l)).2.val,
          0]) := by
  set val := bif decide (p.val % 2 = 1) then y else x with hval
  have hvK : val < 2 ^ K := by rw [hval]; cases decide (p.val % 2 = 1) <;> assumption
  have hm := wf_ofState T
  have hl2 : l.val < 2 := ZMod.val_lt l
  have h2K := two_le_two_pow_of_lt hK
  have hfit (v : ℕ) (hv : v < 2 ^ K) (b : ℕ) (hb : b < 2 ^ K) :
      Fits W G (glob B n₀ pre post (.ofState T) v, [u, b, l.val, 0]) :=
    fits_glob hK hpreK hpostK hG hW hm hv
      (bounded_four (by omega) (by omega) (by omega) (by omega)) (by simp)
  -- the visit
  have hside : (if p.val % 2 = 0 then x else y) = val := by
    rw [hval]; rcases Nat.mod_two_eq_zero_or_one p.val with h | h <;> simp [h]
  obtain ⟨⟨g₁, r₁⟩, hr₁, hg₁, hv₁⟩ := hvisit T (p.val % 2) (Nat.mod_lt _ (by norm_num)) _ rfl
  simp only at hg₁ hv₁
  subst hg₁
  rw [hside] at hv₁
  have hcall : P.Runs word W G (.call 1 ix.visit [.reg 0, .const (p.val % 2)])
      (glob B n₀ pre post (.ofState T) 0, [u, 0, l.val, 0]) nb
      (glob B n₀ pre post (.ofState T) 0, [u, val, l.val, 0]) := by
    have := Runs.call (i := 1) (p := ix.visit) (args := [.reg 0, .const (p.val % 2)]) (n := nb)
      (hfit 0 (by omega) 0 (by omega)) hr₁ (by rw [hv₁]; exact hfit 0 (by omega) val hvK)
      (by have := width_le_one (u := u) hl2; omega)
    rwa [hv₁] at this
  exact .seq hcall (.seq (runs_storeVal ix hpre rfl (hfit 0 (by omega) val hvK)
    (hfit val hvK val hvK)) (.seq (.assign (hfit val hvK val hvK) (hfit val hvK 0 (by omega)))
    (runs_phaseRest ix hpre hK hpreK hpostK hG hW hs₁ hs₂ hk hu hvK (by omega) p T l)))

omit hpre hW in
/-- A list of phases, each of which follows the visit of the vertex test on stored numbers, follows
the vertex test on stored numbers. -/
private theorem runs_phaseList (hW : 4 * (2 * K + 1) ≤ W) (ph : Fin 64 → Stmt) {u x y nb : ℕ}
    (hu : u < 2 ^ K)
    (hph : ∀ (p : Fin 64) (T : VertexCatState B n₀) (l : ZMod 2),
      P.Runs word W G (ph p) (glob B n₀ pre post (.ofState T) 0, [u, 0, l.val, 0]) nb
        (glob B n₀ pre post (.ofState ((vertexEqProc B n₀).step p
            (bif decide (p.val % 2 = 1) then y else x) (T, l)).1) 0,
          [u, 0, ((vertexEqProc B n₀).step p (bif decide (p.val % 2 = 1) then y else x)
            (T, l)).2.val, 0]))
    (ps : List (Fin 64)) (T : VertexCatState B n₀) (l : ZMod 2) :
    ∃ (T' : VertexCatState B n₀) (l' : ZMod 2),
      ps.foldl (fun s p => (nativeVertexProc (vertexWidths B n₀)).step p
        (bif (nativeVertexProc (vertexWidths B n₀)).side p then y else x) s) (.ofState T, l) =
        (.ofState T', l') ∧
      P.Runs word W G (ps.foldr (fun p s => .seq (ph p) s) .skip)
        (glob B n₀ pre post (.ofState T) 0, [u, 0, l.val, 0]) nb
        (glob B n₀ pre post (.ofState T') 0, [u, 0, l'.val, 0]) := by
  induction ps generalizing T l with
  | nil =>
    have h2K := two_le_two_pow_of_lt hK
    have := ZMod.val_lt l
    exact ⟨T, l, rfl, .skip (fits_glob hK hpreK hpostK hG hW (wf_ofState T) (Nat.two_pow_pos K)
      (bounded_four hu (Nat.two_pow_pos K) (by omega) (Nat.two_pow_pos K)) (by simp))⟩
  | cons p ps ih =>
    obtain ⟨T', l', h, hr⟩ := ih ((vertexEqProc B n₀).step p
      (bif decide (p.val % 2 = 1) then y else x) (T, l)).1
      ((vertexEqProc B n₀).step p (bif decide (p.val % 2 = 1) then y else x) (T, l)).2
    refine ⟨T', l', ?_, .seq (hph p T l) hr⟩
    rw [List.foldl_cons, ← h]
    exact congrArg (ps.foldl _) (nativeVertexProc_step B n₀ p _ (T, l))

omit hpre hW in
/-- **The vertex test from its phases.** With the result bit cleared, the `64` phases follow the
visits of the vertex test on stored numbers, and the value is the result bit: `1` if the endpoints
are equal and `0` otherwise. The global registers are restored. -/
private theorem triple_of_phases (hW : 4 * (2 * K + 1) ≤ W) (ph : Fin 64 → Stmt) {u x y nb : ℕ}
    (hu : u < 2 ^ K) (hx : x < 2 ^ n₀) (hy : y < 2 ^ n₀)
    (hph : ∀ (p : Fin 64) (T : VertexCatState B n₀) (l : ZMod 2),
      P.Runs word W G (ph p) (glob B n₀ pre post (.ofState T) 0, [u, 0, l.val, 0]) nb
        (glob B n₀ pre post (.ofState ((vertexEqProc B n₀).step p
            (bif decide (p.val % 2 = 1) then y else x) (T, l)).1) 0,
          [u, 0, ((vertexEqProc B n₀).step p (bif decide (p.val % 2 = 1) then y else x)
            (T, l)).2.val, 0]))
    (T : VertexCatState B n₀) :
    P.Triple word W G nb (· = (glob B n₀ pre post (.ofState T) 0, [u]))
      (.seq (.assign 3 (.const 0)) <|
        .seq ((List.finRange 64).foldr (fun p s => .seq (ph p) s) .skip) (.assign 0 (.reg 2)))
      fun z => z.1 = glob B n₀ pre post (.ofState T) 0 ∧ z.2.getD 0 0 = if x = y then 1 else 0 := by
  rintro _ rfl
  have h2K := two_le_two_pow_of_lt hK
  obtain ⟨T', l', h, hr⟩ := runs_phaseList hK hpreK hpostK hG hW ph hu hph (List.finRange 64) T 0
  have hrun := run_nativeVertexProc B n₀ hx hy T 0
  simp only [ExcursionProc.run, Fin.foldl_eq_finRange_foldl] at hrun
  rw [hrun] at h
  obtain ⟨hT, hl⟩ := Prod.mk.inj h
  rw [← hT, ← hl] at hr
  have hv : ((0 : ZMod 2) + if x = y then 1 else 0).val = if x = y then 1 else 0 := by
    split <;> rfl
  rw [hv] at hr
  have hb : (if x = y then 1 else 0) < 2 ^ K := by split <;> omega
  have hfit (a c : ℕ) (ha : a < 2 ^ K) (hc : c < 2 ^ K) {r : List ℕ} (hr : r = [a, 0, c, 0]) :
      Fits W G (glob B n₀ pre post (.ofState T) 0, r) := hr ▸ fits_glob hK hpreK hpostK hG hW
    (wf_ofState T) (Nat.two_pow_pos K) (bounded_four ha (Nat.two_pow_pos K) hc (Nat.two_pow_pos K))
    (by simp)
  have hfit₀ : Fits W G (glob B n₀ pre post (.ofState T) 0, [u]) :=
    fits_glob hK hpreK hpostK hG hW (wf_ofState T) (Nat.two_pow_pos K)
      (by simpa [Bounded] using hu) (by simp)
  exact ⟨_, .seq (.assign hfit₀ (hfit u 0 hu (by omega) rfl))
    (.seq hr (.assign (hfit u _ hu hb rfl) (hfit _ _ hb hb rfl))), rfl, rfl⟩

end Phase

/-- **The catalytic vertex test.** Let the program have the bodies of the test at the indices
`ix`, and let the endpoint procedure `ix.visit`, called with `u` and a side `s`, return `x` for
`s = 0` and `y` for `s = 1` and leave the global registers unchanged, while the twelve global
registers from `ix.base` on hold the stored form of any catalytic state `T`. Then the test, called
with `u`, returns `1` if `x = y` and `0` otherwise, and it restores all global registers. The
budget covers four local registers and the budget of the endpoints. -/
theorem vertexEqBody_triple {P : WithCalls} {word : List Bool} {W G K : ℕ} (ix : VertexEqIndex)
    {B n₀ : ℕ} {pre post : List ℕ} (hpre : pre.length = ix.base) (hK : vertexCatBits B n₀ < K)
    (hpreK : ∀ x ∈ pre, x < 2 ^ K) (hpostK : ∀ x ∈ post, x < 2 ^ K)
    (hG : (pre.length + 12 + post.length) * (2 * K + 1) ≤ G) (hW : 14 * (2 * K + 1) ≤ W)
    (hs₁ : P.body ix.sweep₁ = sweepBody ix.stage₁) (hs₂ : P.body ix.sweep₂ = sweepBody ix.stage₂)
    (hk : P.body ix.key = keyBody (ix.base + 4) (ix.base + 3)) {u x y Bv nb : ℕ}
    (hu : u < 2 ^ K) (hx : x < 2 ^ n₀) (hy : y < 2 ^ n₀)
    (hvisit : ∀ (T : VertexCatState B n₀) (s : ℕ), s < 2 →
      P.Triple word W G Bv
        (· = (pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post), [u, s]))
        (P.body ix.visit) fun z =>
          z.1 = pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post) ∧
            z.2.getD 0 0 = if s = 0 then x else y)
    (hn : width [u, 0, 1, 0] + 1 + Bv ≤ nb) (T : VertexCatState B n₀) :
    P.Triple word W G nb
      (· = (pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post), [u]))
      (vertexEqBody ix) fun z =>
        z.1 = pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post) ∧
          z.2.getD 0 0 = if x = y then 1 else 0 := by
  have hnK : 2 ^ n₀ ≤ 2 ^ K :=
    Nat.pow_le_pow_right (by norm_num) ((self_le_vertexCatBits B n₀).trans hK.le)
  exact triple_of_phases hK hpreK hpostK hG (by omega) (vertexEqPhase ix) hu hx hy
    (runs_phase ix hpre hK hpreK hpostK hG hW hs₁ hs₂ hk hu (hx.trans_le hnK) (hy.trans_le hnK)
      hvisit hn) T

/-! ### The test with the phases at the endpoints -/

/-- The key test of a phase adds a bit to the result bit that does not depend on it. -/
private theorem keyStep_add (p : Fin 64) (m : VertexMemory) (l : ZMod 2) :
    VertexMemory.keyStep p (m, l) =
      ((VertexMemory.keyStep p (m, 0)).1, l + (VertexMemory.keyStep p (m, 0)).2) := by
  unfold VertexMemory.keyStep VertexMemory.key
  split_ifs <;> simp

/-- A phase of the vertex test adds a bit to the result bit that does not depend on it. -/
private theorem vertexEqProc_step_add {B n : ℕ} (p : Fin 64) (v : ℕ) (T : VertexCatState B n)
    (l : ZMod 2) :
    VertexMemory.ofState ((vertexEqProc B n).step p v (T, l)).1 =
        VertexMemory.ofState ((vertexEqProc B n).step p v (T, 0)).1 ∧
      ((vertexEqProc B n).step p v (T, l)).2 = l + ((vertexEqProc B n).step p v (T, 0)).2 := by
  have h₁ := nativeVertexProc_step B n p v (T, l)
  have h₀ := nativeVertexProc_step B n p v (T, 0)
  simp only [nativeVertexProc, VertexMemory.step] at h₁ h₀
  rw [keyStep_add p _ l] at h₁
  dsimp only at h₁
  obtain ⟨a₁, b₁⟩ := Prod.mk.inj h₁
  obtain ⟨a₀, b₀⟩ := Prod.mk.inj h₀
  exact ⟨a₁.symm.trans a₀, by rw [← b₁, ← b₀]⟩

section LeafPhase

variable {P : WithCalls} {word : List Bool} {W G K : ℕ} (ix : VertexEqIndex) {B n₀ : ℕ}
  {pre post : List ℕ}

/-- The selection of the work of a phase runs the work of the selected phase. -/
private theorem runs_vertexPhaseSwitch {p : ℕ} (hp : p < 64) {g r : List ℕ} (hr : r.getD 0 0 = p)
    {nb : ℕ} {x' : List ℕ × List ℕ}
    (h : P.Runs word W G (vertexPhaseRest ix ⟨p, hp⟩) (g, r) nb x') :
    ∀ k n, k ≤ p → p < k + n → P.Runs word W G (vertexPhaseSwitch ix k n) (g, r) nb x'
  | _, 0, _, h₂ => by omega
  | k, n + 1, h₁, h₂ => by
    by_cases hk : p < k + 1
    · obtain rfl : k = p := by omega
      exact .ite_lt (by change r.getD 0 0 < k + 1; omega) (by simpa [hp] using h)
    · exact .ite_ge (by change k + 1 ≤ r.getD 0 0; omega)
        (runs_vertexPhaseSwitch hp hr h (k + 1) n (by omega) (by omega))

variable (hpre : pre.length = ix.base) (hK : vertexCatBits B n₀ < K)
  (hpreK : ∀ x ∈ pre, x < 2 ^ K) (hpostK : ∀ x ∈ post, x < 2 ^ K)
  (hG : (pre.length + 12 + post.length) * (2 * K + 1) ≤ G)
  (hW : 4 * (2 * K + 1) ≤ W)
include hpre hK hpreK hpostK hG hW

omit hpre in
/-- One phase of the test whose visits run the phase at the endpoint. -/
private theorem runs_leafPhase {u x y Bv nb : ℕ} (hu : u < 2 ^ K)
    (hvisit : ∀ (T : VertexCatState B n₀) (p : Fin 64),
      P.Triple word W G Bv (· = (glob B n₀ pre post (.ofState T) 0, [u, p.val % 2, p.val]))
        (P.body ix.visit) fun z =>
          z.1 = glob B n₀ pre post (.ofState ((vertexEqProc B n₀).step p
            (if p.val % 2 = 0 then x else y) (T, 0)).1) 0 ∧
          z.2.getD 0 0 =
            ((vertexEqProc B n₀).step p (if p.val % 2 = 0 then x else y) (T, 0)).2.val)
    (hn : width [u, 0, 1, 0] + 1 + Bv ≤ nb) (p : Fin 64) (T : VertexCatState B n₀) (l : ZMod 2) :
    P.Runs word W G (vertexEqLeafPhase ix p) (glob B n₀ pre post (.ofState T) 0, [u, 0, l.val, 0])
      nb (glob B n₀ pre post (.ofState ((vertexEqProc B n₀).step p
          (bif decide (p.val % 2 = 1) then y else x) (T, l)).1) 0,
        [u, 0, ((vertexEqProc B n₀).step p (bif decide (p.val % 2 = 1) then y else x) (T, l)).2.val,
          0]) := by
  have hside : (if p.val % 2 = 0 then x else y) = bif decide (p.val % 2 = 1) then y else x := by
    rcases Nat.mod_two_eq_zero_or_one p.val with h | h <;> simp [h]
  obtain ⟨⟨g₁, r₁⟩, hr₁, hg₁, hv₁⟩ := hvisit T p _ rfl
  simp only at hg₁ hv₁
  rw [hside] at hg₁ hv₁
  set val := bif decide (p.val % 2 = 1) then y else x
  obtain ⟨e₁, e₂⟩ := vertexEqProc_step_add p val T l
  rw [e₁, e₂]
  set s₀ := (vertexEqProc B n₀).step p val (T, 0)
  subst hg₁
  have h2K := two_le_two_pow_of_lt hK
  have hb : s₀.2.val < 2 := ZMod.val_lt _
  have hl : l.val < 2 := ZMod.val_lt _
  have hlb : (l + s₀.2).val < 2 := ZMod.val_lt _
  have hfit (T' : VertexCatState B n₀) (a b : ℕ) (ha : a < 2) (hb : b < 2) :
      Fits W G (glob B n₀ pre post (.ofState T') 0, [u, 0, a, b]) :=
    fits_glob hK hpreK hpostK hG hW (wf_ofState T') (Nat.two_pow_pos K)
      (bounded_four (by omega) (by omega) (by omega) (by omega)) (by simp)
  have hcall := Runs.call (i := 3) (p := ix.visit)
    (args := [.reg 0, .const (p.val % 2), .const p.val]) (n := nb) (hfit T _ 0 hl (by omega)) hr₁
    (by rw [hv₁]; simpa [write] using hfit s₀.1 _ _ hl hb)
    (by have := width_le_one (u := u) hl; omega)
  rw [hv₁] at hcall
  simp only [write, List.tail_cons, List.headD_cons] at hcall
  have hval : (l.val + s₀.2.val) % 2 = (l + s₀.2).val := (ZMod.val_add l s₀.2).symm
  refine .seq hcall (.seq (runs_of_eq (.assign (hfit _ _ _ hl hb) ?_) ?_)
    (runs_of_eq (.assign (hfit s₀.1 _ _ hlb hb) ?_) ?_))
  · simpa [write, hval] using hfit s₀.1 _ _ hlb hb
  · simp [write, hval]
  · simpa [write] using hfit s₀.1 _ _ hlb (by omega : 0 < 2)
  · simp [write]

end LeafPhase

/-- **A phase at an endpoint.** Let the program have the bodies of the passes and the key test at
the indices `ix`. Called with a phase `p < 64` and a value `v`, while the twelve global registers
from `ix.base` on hold the stored form of any catalytic state `T`, the procedure
`Cslib.Catalytic.vertexPhaseBody` returns the bit that phase `p` of the vertex test with visited
value `v` adds to the result bit, and leaves the stored form of the state after that phase; the
other global registers are unchanged. The budget covers four local registers. -/
theorem vertexPhaseBody_triple {P : WithCalls} {word : List Bool} {W G K : ℕ}
    (ix : VertexEqIndex) {B n₀ : ℕ} {pre post : List ℕ} (hpre : pre.length = ix.base)
    (hK : vertexCatBits B n₀ < K) (hpreK : ∀ x ∈ pre, x < 2 ^ K) (hpostK : ∀ x ∈ post, x < 2 ^ K)
    (hG : (pre.length + 12 + post.length) * (2 * K + 1) ≤ G) (hW : 14 * (2 * K + 1) ≤ W)
    (hs₁ : P.body ix.sweep₁ = sweepBody ix.stage₁) (hs₂ : P.body ix.sweep₂ = sweepBody ix.stage₂)
    (hk : P.body ix.key = keyBody (ix.base + 4) (ix.base + 3)) (p : Fin 64) {v nb : ℕ}
    (hv : v < 2 ^ K) (hn : width [p.val, 0, 1, 0] + 1 ≤ nb) (T : VertexCatState B n₀) :
    P.Triple word W G nb
      (· = (pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post), [p.val, v]))
      (vertexPhaseBody ix) fun z =>
        z.1 = pre ++ (vertexBlock (vertexWidths B n₀)
          (.ofState ((vertexEqProc B n₀).step p v (T, 0)).1) 0 ++ post) ∧
          z.2.getD 0 0 = ((vertexEqProc B n₀).step p v (T, 0)).2.val := by
  rintro _ rfl
  have h2K := two_le_two_pow_of_lt hK
  have h64 : 64 ≤ 2 ^ K := by
    have h₁ : 3 ≤ innerAccBits B n₀ := by
      have := le_max_left 1 (outerChunkBits B / 2)
      simp only [innerAccBits, innerChunkBits]; omega
    have h₂ : 2 ^ 3 ≤ 2 ^ innerAccBits B n₀ := Nat.pow_le_pow_right (by norm_num) h₁
    have h₃ : 2 ^ innerAccBits B n₀ ≤ vertexCatBits B n₀ := by simp only [vertexCatBits]; omega
    have h₅ : 2 ^ 9 ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hp : p.val < 2 ^ K := by have := p.isLt; omega
  set s₀ := (vertexEqProc B n₀).step p v (T, 0)
  have hb : s₀.2.val < 2 := ZMod.val_lt _
  have hfit (T' : VertexCatState B n₀) (a : ℕ) (ha : a < 2 ^ K) {r : List ℕ} (hr : Bounded K r)
      (hl : r.length ≤ 14) : Fits W G (glob B n₀ pre post (.ofState T') a, r) :=
    fits_glob hK hpreK hpostK hG hW (wf_ofState T') ha hr hl
  have hbd₂ : Bounded K [p.val, v] := by
    simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> assumption
  have hrest :=
    runs_phaseRest (word := word) ix hpre hK hpreK hpostK hG hW hs₁ hs₂ hk hp hv hn p T 0
  rw [ZMod.val_zero] at hrest
  have hbK : s₀.2.val < 2 ^ K := by omega
  have hl₁ : Bounded K [p.val, 0, s₀.2.val, 0] :=
    bounded_four hp (Nat.two_pow_pos K) hbK (Nat.two_pow_pos K)
  have hl₂ : Bounded K [s₀.2.val, 0, s₀.2.val, 0] :=
    bounded_four hbK (Nat.two_pow_pos K) hbK (Nat.two_pow_pos K)
  refine ⟨_, .seq (runs_storeVal ix hpre rfl (hfit T 0 (Nat.two_pow_pos K) hbd₂ (by simp))
      (hfit T v hv hbd₂ (by simp))) <|
    .seq (runs_of_eq (.assign (hfit T v hv hbd₂ (by simp)) ?_) ?_) <|
    .seq (runs_of_eq (.assign (hfit T v hv (r := [p.val, 0]) ?_ (by simp)) ?_) ?_) <|
    .seq (runs_vertexPhaseSwitch ix p.isLt rfl hrest 0 64 (Nat.zero_le _) (by omega))
      (.assign (hfit _ 0 (Nat.two_pow_pos K) hl₁ (by simp)) ?_), rfl, ?_⟩
  · simpa [write] using hfit T v hv (r := [p.val, 0]) (by
      simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl) <;> omega) (by simp)
  · simp [write]
  · simp only [Bounded, List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> omega
  · simpa [write] using hfit T v hv (bounded_four hp (Nat.two_pow_pos K) (Nat.two_pow_pos K)
      (Nat.two_pow_pos K)) (by simp)
  · simp [write]
  · simpa [write] using hfit s₀.1 0 (Nat.two_pow_pos K) hl₂ (by simp)
  · simp only [write, List.getD_cons_zero]; rfl

/-- **The catalytic vertex test with the phases at the endpoints.** Let the visit `ix.visit`, called
with `u`, the side `p % 2` and a phase `p`, while the twelve global registers after `pre` hold the
stored form of any catalytic state `T`, return the bit that phase `p` adds to the result bit on the
endpoint of the side (`x` for side `0`, `y` for side `1`), leave the stored form of the state after
the phase, and leave the other global registers unchanged. Then the test, called with `u`, returns
`1` if `x = y` and `0` otherwise, and it restores all global registers. The visit never hands an
endpoint back to the test: it is to run the phase where it finds the endpoint, by a call of
`Cslib.Catalytic.vertexPhaseBody` (`Cslib.Catalytic.vertexPhaseBody_triple`). The budget covers four
local registers and the budget of the visits. -/
theorem vertexEqLeafBody_triple {P : WithCalls} {word : List Bool} {W G K : ℕ}
    (ix : VertexEqIndex) {B n₀ : ℕ} {pre post : List ℕ} (hK : vertexCatBits B n₀ < K)
    (hpreK : ∀ x ∈ pre, x < 2 ^ K) (hpostK : ∀ x ∈ post, x < 2 ^ K)
    (hG : (pre.length + 12 + post.length) * (2 * K + 1) ≤ G) (hW : 4 * (2 * K + 1) ≤ W)
    {u x y Bv nb : ℕ} (hu : u < 2 ^ K) (hx : x < 2 ^ n₀) (hy : y < 2 ^ n₀)
    (hvisit : ∀ (T : VertexCatState B n₀) (p : Fin 64),
      P.Triple word W G Bv
        (· = (pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post),
          [u, p.val % 2, p.val]))
        (P.body ix.visit) fun z =>
          z.1 = pre ++ (vertexBlock (vertexWidths B n₀) (.ofState ((vertexEqProc B n₀).step p
            (if p.val % 2 = 0 then x else y) (T, 0)).1) 0 ++ post) ∧
          z.2.getD 0 0 =
            ((vertexEqProc B n₀).step p (if p.val % 2 = 0 then x else y) (T, 0)).2.val)
    (hn : width [u, 0, 1, 0] + 1 + Bv ≤ nb) (T : VertexCatState B n₀) :
    P.Triple word W G nb
      (· = (pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post), [u]))
      (vertexEqLeafBody ix) fun z =>
        z.1 = pre ++ (vertexBlock (vertexWidths B n₀) (.ofState T) 0 ++ post) ∧
          z.2.getD 0 0 = if x = y then 1 else 0 :=
  triple_of_phases hK hpreK hpostK hG hW (vertexEqLeafPhase ix) hu hx hy
    (runs_leafPhase ix hK hpreK hpostK hG hW hu hvisit hn) T

end Cslib.Catalytic
