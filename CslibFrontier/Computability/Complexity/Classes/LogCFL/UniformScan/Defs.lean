/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.DoubleCounting
public import CslibFrontier.Computability.Complexity.Classes.LogCFL.ScanMachine
import Mathlib.Tactic.Positivity

/-!
# Shared Definitions and Circuit Glue for the Uniform Min-Isolation Scan

Defines the shared semantic predicates, bit-stack helpers, fixed-input circuit abbreviations, and
basic circuit/machine correspondence lemmas used across the `UniformScan` verification modules.

## Main definitions

* `Cslib.Complexity.LogCFL.UniformScan.RunsTo`: combined halting and exact accepting-branch count
  specification for a `Turing.CountingStackMachine`.
* `Cslib.Complexity.LogCFL.UniformScan.bitsOfNat`,
  `Cslib.Complexity.LogCFL.UniformScan.pushEncodedNat`: MSB-first binary encoding of gate indices
  on the pushdown bit stack.
* `Cslib.Complexity.LogCFL.UniformScan.initScanState`,
  `Cslib.Complexity.LogCFL.UniformScan.mkScanRet`,
  `Cslib.Complexity.LogCFL.UniformScan.stepNextStack`: named fixed-input state and transition
  abbreviations.
* `Cslib.Complexity.LogCFL.UniformScan.ScanPhase.isDet`: classifier for non-halting,
  non-branching machine phases.
* `Cslib.Complexity.LogCFL.UniformScan.LayerCtx`: outer layer-summary invariant preserved across
  OR-gate scans and outer sweeps.

## Main results

* `Cslib.Complexity.LogCFL.UniformScan.gateKind_circuitW`,
  `Cslib.Complexity.LogCFL.UniformScan.orChildBool_query_eq`,
  `Cslib.Complexity.LogCFL.UniformScan.evalGateWeight_eq_wt`: exact agreement between the
  machine's local gate-kind, OR-child, and Justesen weight queries and `circuitW` / `weightW`.
* `Cslib.Complexity.LogCFL.UniformScan.scan_det_le`: deterministic single-step lifting lemma for
  `RunsTo` on `scanMachine`.

## Implementation notes

The fixed-input parameter shorthands (`sN`, `surfW`, `roundsW`, `gatesW`, `seedLenW`, `cfgW`,
`circuitW`, `weightW`, `maxGateW`, `maxDfsW`) are declared as `abbrev`s so definitional
unfolding works seamlessly across the DFS, OR-scan, outer-loop, state-bound, and compilation
modules.

## References

* [W. M. Hoza, *NL = UL*, ECCC TR26-323][Hoza2026NLUL]
* [A. Pavan, N. V. Vinodchandran, *LogCFL = UAux(O(log n), poly(n))*, ECCC
  TR26-340][PavanVinodchandran2026]
* [K. Reinhardt, E. Allender, *Making Nondeterminism Unambiguous*, SIAM J. Comput. 29(4),
  Theorem 4.1][ReinhardtAllender2000]
-/

public section

namespace Cslib.Complexity.LogCFL.UniformScan

open Cslib.Circuits.Boolean Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit
open Cslib.Code.JustesenFamily Cslib.Complexity.LogCFL.BalancedEncoding
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.AuxPDA.SurfaceRadix
open _root_.Turing.MultiTapeTM

/-! ### Generic `CountingStackMachine` step-composition helpers -/

section StackHelpers

/-- Combined halting and exact accepting-branch count specification for a
`CountingStackMachine`. -/
structure RunsTo {σ : Type*} (M : CountingStackMachine σ) (w : List Bool)
    (t : ℕ) (s : σ) (stk : List BitStackSym) (K : ℕ) : Prop where
  /-- Every branch from `(s, stk)` on input `w` halts within `t` steps. -/
  haltsIn : M.HaltsIn w t s stk
  /-- The total number of accepting branches within `t` steps equals `K`. -/
  countAccept_eq : M.countAccept w t s stk = K

variable {σ : Type*} {M : CountingStackMachine σ} {w : List Bool}

theorem RunsTo.halt {t : ℕ} {s : σ} {stk : List BitStackSym} (hh : M.halted s = true) :
    RunsTo M w t s stk (if M.accept s then 1 else 0) where
  haltsIn := .halt hh
  countAccept_eq := by
    unfold CountingStackMachine.countAccept
    cases t <;> simp [hh]

theorem RunsTo.mono {t t' K : ℕ} {s : σ} {stk : List BitStackSym}
    (h : RunsTo M w t s stk K) (hle : t ≤ t') :
    RunsTo M w t' s stk K where
  haltsIn := CountingStackMachine.HaltsIn.mono M w h.haltsIn hle
  countAccept_eq :=
    (CountingStackMachine.HaltsIn.countAccept_eq M w h.haltsIn hle).trans h.countAccept_eq

theorem RunsTo.mono_eq {t t' K K' : ℕ} {s : σ} {stk : List BitStackSym}
    (h : RunsTo M w t s stk K) (hle : t ≤ t') (hK : K = K') :
    RunsTo M w t' s stk K' :=
  hK ▸ h.mono hle

theorem RunsTo.det {t K : ℕ} {s s' : σ} {stk stk' : List BitStackSym}
    (hlive : M.halted s = false) (hdet : M.branches s = false)
    (hstep : M.stepState w s stk false = s')
    (hstk : applySafeStackOp (M.stackOp s') stk = stk')
    (hnext : RunsTo M w t s' stk' K) :
    RunsTo M w (t + 1) s stk K where
  haltsIn := .det hlive hdet (hstep ▸ hstk ▸ hnext.haltsIn)
  countAccept_eq := by
    simp [CountingStackMachine.countAccept, hlive, hdet, hstep, hstk, hnext.countAccept_eq]

theorem RunsTo.branch {t K0 K1 : ℕ} {s s0 s1 : σ} {stk stk0 stk1 : List BitStackSym}
    (hlive : M.halted s = false) (hbr : M.branches s = true)
    (hstep0 : M.stepState w s stk false = s0)
    (hstk0 : applySafeStackOp (M.stackOp s0) stk = stk0)
    (h0 : RunsTo M w t s0 stk0 K0)
    (hstep1 : M.stepState w s stk true = s1)
    (hstk1 : applySafeStackOp (M.stackOp s1) stk = stk1)
    (h1 : RunsTo M w t s1 stk1 K1) :
    RunsTo M w (t + 1) s stk (K0 + K1) where
  haltsIn := .branch hlive hbr fun
    | false => hstep0 ▸ hstk0 ▸ h0.haltsIn
    | true => hstep1 ▸ hstk1 ▸ h1.haltsIn
  countAccept_eq := by
    simp [CountingStackMachine.countAccept, hlive, hbr, hstep0, hstk0, hstep1, hstk1,
      h0.countAccept_eq, h1.countAccept_eq]

/-- Next stack produced by applying the stack operation of the successor state of `(st, stk)`. -/
abbrev stepNextStack (M : CountingStackMachine σ) (w : List Bool)
    (st : σ) (stk : List BitStackSym) (b : Bool) : List BitStackSym :=
  applySafeStackOp (M.stackOp (M.stepState w st stk b)) stk

/-- Bounded upward loop induction from `0` to `N`, stepping by `stepT` per iteration from
terminal cost `baseT`. -/
theorem RunsTo.countdown {α : Type*} {N stepT baseT : ℕ} {state : α → σ}
    {P : ℕ → α → Prop} {K : ℕ → α → ℕ} {stk : List BitStackSym} {x : α} (hx : P 0 x)
    (hbase : ∀ y, P N y → RunsTo M w baseT (state y) stk (K N y))
    (hstep : ∀ j, j < N → ∀ y, P j y →
      (∀ y', P (j + 1) y' →
        RunsTo M w ((N - (j + 1)) * stepT + baseT) (state y') stk (K (j + 1) y')) →
      RunsTo M w (stepT + ((N - (j + 1)) * stepT + baseT)) (state y) stk (K j y)) :
    RunsTo M w (N * stepT + baseT) (state x) stk (K 0 x) := by
  suffices ∀ d j, j + d = N → ∀ y, P j y → RunsTo M w (d * stepT + baseT) (state y) stk (K j y)
    from this N 0 (Nat.zero_add N) x hx
  intro d
  induction d with
  | zero =>
    intro j hj y hy
    obtain rfl : j = N := by omega
    simpa using hbase y hy
  | succ d ih =>
    intro j hj y hy
    have hdj : N - (j + 1) = d := by omega
    exact (hstep j (by omega) y hy fun y' hy' => hdj ▸ ih (j + 1) (by omega) y' hy').mono (by
      rw [hdj, Nat.succ_mul]
      omega)

end StackHelpers

/-! ### Binary bit-stack encoding (`bitsOfNat` / `pushEncodedNat`) -/

section BitStack

/-- MSB-first binary bits of `n` (`0 => []`), reusing `Nat.bits`. -/
abbrev bitsOfNat (n : ℕ) : List Bool := n.bits.reverse

theorem bitsOfNat_succ (m : ℕ) :
    bitsOfNat (m + 1) = bitsOfNat ((m + 1) / 2) ++ [decide ((m + 1) % 2 = 1)] := by
  have hbit : Nat.bit (decide ((m + 1) % 2 = 1)) ((m + 1) / 2) = m + 1 := by
    rw [Nat.bit_val]
    by_cases h : (m + 1) % 2 = 1 <;> simp [h] <;> omega
  conv_lhs => rw [bitsOfNat, ← hbit]
  rw [Nat.bits_append_bit ((m + 1) / 2) _ fun _ => decide_eq_true (by omega), List.reverse_cons]

@[scoped grind =]
theorem bitsOfNat_length (n : ℕ) : (bitsOfNat n).length = Nat.size n := by
  rw [bitsOfNat, List.length_reverse, ← Nat.size_eq_bits_len]

theorem le_foldl_bitsOfNat (bs : List Bool) (acc : ℕ) :
    acc ≤ bs.foldl (fun a b => 2 * a + b.toNat) acc := by
  induction bs generalizing acc with
  | nil => exact le_rfl
  | cons b bs ih => exact (by omega : acc ≤ 2 * acc + b.toNat).trans (ih _)

scoped grind_pattern le_foldl_bitsOfNat => bs.foldl (fun a b => 2 * a + b.toNat) acc

@[scoped grind =]
theorem foldl_bitsOfNat (n : ℕ) :
    (bitsOfNat n).foldl (fun a b => 2 * a + b.toNat) 0 = n :=
  Cslib.BitString.binaryValue_reverse_bits n

/-- If the MSB-first bit list `bitsOfNat n` is empty, then `n = 0`. -/
theorem eq_zero_of_bitsOfNat_eq_nil {n : ℕ} (h : bitsOfNat n = []) : n = 0 := by
  simpa [h] using (foldl_bitsOfNat n).symm

/-- Decoding the tail of `bitsOfNat n = b :: bs` from initial accumulator `b.toNat` recovers
`n`. -/
theorem foldl_of_bitsOfNat_eq_cons {n : ℕ} {b : Bool} {bs : List Bool}
    (h : bitsOfNat n = b :: bs) :
    bs.foldl (fun a x => 2 * a + x.toNat) b.toNat = n := by
  simpa [h, List.foldl_cons] using foldl_bitsOfNat n

/-- Push `r` onto `stk` as `bitsOfNat r` (MSB on top) terminated by frame delimiter `none`. -/
@[expose] def pushEncodedNat (r : ℕ) (stk : List BitStackSym) : List BitStackSym :=
  (bitsOfNat r).map some ++ (none :: stk)

/-- Encoding `0` on the bit stack pushes only the frame delimiter `none`. -/
@[simp, scoped grind =]
theorem pushEncodedNat_zero (stk : List BitStackSym) : pushEncodedNat 0 stk = none :: stk := rfl

/-- Pushing the LSB of a nonzero `n` onto `stk` preserves `(bitsOfNat n).map some ++ stk`. -/
theorem bitsOfNat_map_some_div_two {n : ℕ} (hn : n ≠ 0) (stk : List BitStackSym) :
    (bitsOfNat (n / 2)).map some ++ (some (decide (n % 2 = 1)) :: stk) =
      (bitsOfNat n).map some ++ stk := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [bitsOfNat_succ, List.map_append, List.map_singleton, List.append_assoc,
    List.singleton_append]

end BitStack

/-! ### Phase classifier and fixed-input circuit shorthands -/

section FixedInputDefs

attribute [local instance low] Classical.propDecidable

/-- Classifier for deterministic non-halting phases (neither halting nor branching). -/
@[expose] def ScanPhase.isDet : ScanPhase → Bool
  | .haltReject | .haltDone | .scanBranch | .dfsGuessOr => false
  | _ => true

private theorem scanHalted_eq_false_of_isDet {st : ScanState} (h : st.phase.isDet = true) :
    scanHalted st = false := by
  cases hph : st.phase <;> simp [ScanPhase.isDet, scanHalted, hph] at h ⊢

private theorem scanBranches_eq_false_of_isDet {st : ScanState} (h : st.phase.isDet = true) :
    scanBranches st = false := by
  cases hph : st.phase <;> simp [ScanPhase.isDet, scanBranches, hph] at h ⊢

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]

/-- Logarithmic work-space bound `cSpace * (log₂ |w| + 1)` on input `w`. -/
abbrev sN (cSpace : ℕ) (w : List Bool) : ℕ := cSpace * (Nat.log2 w.length + 1)

/-- Number of surface configurations of `M.withEmptyStackHalt` on input `w` in space `sN`. -/
noncomputable abbrev surfW (_M : AuxPDA k Bool StackSym State) (cSpace : ℕ)
    (w : List Bool) : ℕ :=
  surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) w.length (sN cSpace w)

/-- Number of balanced-contraction rounds for polynomial time `At * (|w| + 1) ^ Dt`. -/
abbrev roundsW (At Dt : ℕ) (w : List Bool) : ℕ :=
  roundsForSize (4 * (At * (w.length + 1) ^ Dt) + 3)

/-- Total gate count of the balanced contraction circuit `circuitW` on input `w`. -/
noncomputable abbrev gatesW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ℕ :=
  balancedGateCount (surfW M cSpace w) (roundsW At Dt w)

/-- Justesen seed bit-length `codeLength gatesW 0` for `circuitW`. -/
noncomputable abbrev seedLenW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ℕ :=
  codeLength (gatesW M cSpace At Dt w) 0

/-- Initial `ScanConfig` constructed by `scanStart` for input `w`. -/
noncomputable abbrev cfgW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ScanConfig :=
  scanStartConfig M cSpace At Dt w.length

/-- Initial `ScanState` at `.initSeed` with zeroed registers and configuration `cfgW`. -/
noncomputable abbrev initScanState (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ScanState :=
  { cfg := cfgW M cSpace At Dt w
    phase := .initSeed
    resultAccept := false
    outer := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
    scan := ⟨0, 0, 0, 0, 0, false, 0, false⟩
    dfs := ⟨0, 0, 0, false, 0, 0, 0, false⟩ }

/-- Ruzzo–Venkateswaran balanced contraction circuit on `Fin (gatesW ...)` for input `w`. -/
noncomputable abbrev circuitW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : LayeredSemiUnboundedCircuit (Fin (gatesW M cSpace At Dt w)) :=
  balancedCircuitFin
    (⟨startSurfID M.withEmptyStackHalt w.length (sN cSpace w),
      startSurfID_lt M.withEmptyStackHalt w.length (sN cSpace w)⟩ : Fin (surfW M cSpace w))
    (fun v => acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State)
      w.length (sN cSpace w) v.val = true)
    (fun a b => staySurfBool M.withEmptyStackHalt w.length (sN cSpace w) a.val b.val
      (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length (sN cSpace w) a.val) false) = true)
    (fun a a' b' b => pushPopSurfBool M.withEmptyStackHalt w.length (sN cSpace w)
      a.val a'.val b'.val b.val
      (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length (sN cSpace w) a.val) false)
      (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
        w.length (sN cSpace w) b'.val) false) = true)
    (roundsW At Dt w)

/-- Justesen-generated gate weighting of `circuitW` indexed by `seed < 2 ^ seedLenW`. -/
noncomputable abbrev weightW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) (seed : ℕ) (hseed : seed < 2 ^ seedLenW M cSpace At Dt w) :
    Fin (gatesW M cSpace At Dt w) → ℕ :=
  (circuitW M cSpace At Dt w).generatedGateWeight ((BitString.equivFin _).symm ⟨seed, hseed⟩)

/-- Uniform upper bound on any single Justesen-generated gate weight in `circuitW`. -/
noncomputable abbrev maxGateW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ℕ :=
  generatedGateWeightBound (gatesW M cSpace At Dt w) (roundsW At Dt w + 2)

/-- Uniform upper bound on accumulated DFS proof-tree weight across any path in `circuitW`. -/
noncomputable abbrev maxDfsW (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ)
    (w : List Bool) : ℕ :=
  2 ^ (2 * roundsW At Dt w + 5) * maxGateW M cSpace At Dt w

/-- State reached upon entering `.scanReturn` with scan summary `res` and final DFS registers
`dFin`. -/
abbrev mkScanRet (N : ℕ) (st : ScanState) (res : ScanOrResult) (dFin : DfsState) :
    ScanState :=
  { st with
    phase := .scanReturn
    scan := { st.scan with
      candU := N, seenCount := st.outer.curCount, seenSum := st.outer.curSum,
      gFound := res.found, gMinW := res.minW, gTie := res.tie }
    dfs := dFin }

variable (M : AuxPDA k Bool StackSym State) (cSpace At Dt : ℕ) (targetAccept : Bool) (w : List Bool)

theorem circuitW_inNormalForm : (circuitW M cSpace At Dt w).InNormalForm :=
  balancedCircuitFin_inNormalForm _ _ _ _ _

theorem gateKind_circuitW (g : Fin (gatesW M cSpace At Dt w)) :
    match (circuitW M cSpace At Dt w).kind g with
    | .leaf true => gateKindTag (surfW M cSpace w) (roundsW At Dt w) g.val = 0
    | .leaf false => False
    | .and (.unary c) =>
        gateKindTag (surfW M cSpace w) (roundsW At Dt w) g.val = 1 ∧
        gateChild1 (surfW M cSpace w) (roundsW At Dt w)
          (startSurfID M.withEmptyStackHalt w.length (sN cSpace w)) g.val = c.val
    | .and (.binary l r) =>
        gateKindTag (surfW M cSpace w) (roundsW At Dt w) g.val = 2 ∧
        gateChild1 (surfW M cSpace w) (roundsW At Dt w)
          (startSurfID M.withEmptyStackHalt w.length (sN cSpace w)) g.val = l.val ∧
        gateChild2 (surfW M cSpace w) (roundsW At Dt w) g.val = r.val
    | .or => gateKindTag (surfW M cSpace w) (roundsW At Dt w) g.val = 3 := by
  let s0 : Fin (surfW M cSpace w) := ⟨startSurfID M.withEmptyStackHalt w.length (sN cSpace w),
    startSurfID_lt M.withEmptyStackHalt w.length (sN cSpace w)⟩
  have h := gateKind_eq (R := roundsW At Dt w) (start := s0)
    (accept := fun _ => False) (stay := fun _ _ => False) (pushPop := fun _ _ _ _ => False) g
  have hkeq : (balancedCircuitFin s0 (fun _ => False) (fun _ _ => False) (fun _ _ _ _ => False)
      (roundsW At Dt w)).kind g = (circuitW M cSpace At Dt w).kind g := rfl
  rw [hkeq] at h
  generalize (circuitW M cSpace At Dt w).kind g = knd at h ⊢
  rcases knd with (_ | _) | (_ | _) | _ <;> exact h

theorem gateChild1_circuitW_le (g : Fin (gatesW M cSpace At Dt w))
    (htag : gateKindTag (surfW M cSpace w) (roundsW At Dt w) g.val = 1 ∨
      gateKindTag (surfW M cSpace w) (roundsW At Dt w) g.val = 2) :
    gateChild1 (surfW M cSpace w) (roundsW At Dt w)
      (startSurfID M.withEmptyStackHalt w.length (sN cSpace w)) g.val ≤
      gatesW M cSpace At Dt w := by
  have hgk := gateKind_circuitW M cSpace At Dt w g
  rcases hk : (circuitW M cSpace At Dt w).kind g with (_ | _) | (c | ⟨l, _⟩) | _ <;>
    rw [hk] at hgk
  · exact hgk.elim
  · omega
  · exact hgk.2 ▸ c.isLt.le
  · exact hgk.2.1 ▸ l.isLt.le
  · omega

/-- Halting predicate of `scanMachine` reduces to `scanHalted`. -/
@[simp, scoped grind =]
theorem scanMachine_halted : (scanMachine M cSpace targetAccept).halted = scanHalted := rfl

/-- Acceptance predicate of `scanMachine` reduces to `scanAccept`. -/
@[simp, scoped grind =]
theorem scanMachine_accept : (scanMachine M cSpace targetAccept).accept = scanAccept := rfl

/-- Branching predicate of `scanMachine` reduces to `scanBranches`. -/
@[simp, scoped grind =]
theorem scanMachine_branches : (scanMachine M cSpace targetAccept).branches = scanBranches := rfl

/-- Stack-operation callback of `scanMachine` reduces to `scanStackOp`. -/
@[simp, scoped grind =]
theorem scanMachine_stackOp : (scanMachine M cSpace targetAccept).stackOp = scanStackOp := rfl

/-- `scanQuery` in `.dfsOrQ1` issues the first OR-child input query for `dfsCur`. -/
@[simp, scoped grind =]
theorem scanQuery_dfsOrQ1 {st : ScanState} (hph : st.phase = .dfsOrQ1) :
    scanQuery (k := k) (StackSym := StackSym) (State := State) cSpace st =
      orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
        st.cfg.surfCount st.cfg.rounds st.cfg.inputLen
        (cSpace * (Nat.log2 st.cfg.inputLen + 1)) st.dfs.dfsCur := by
  simp [scanQuery, hph]

/-- `scanQuery` in `.dfsOrQ2` issues the second OR-child input query for `dfsCur`. -/
@[simp, scoped grind =]
theorem scanQuery_dfsOrQ2 {st : ScanState} (hph : st.phase = .dfsOrQ2) :
    scanQuery (k := k) (StackSym := StackSym) (State := State) cSpace st =
      orChildQuery2 (k := k) (StackSym := StackSym) (State' := Option State)
        st.cfg.surfCount st.cfg.rounds st.cfg.inputLen
        (cSpace * (Nat.log2 st.cfg.inputLen + 1)) st.dfs.dfsCur := by
  simp [scanQuery, hph]

/-- `scanQuery` in `.orCheck1` issues the first OR-child input query for `targetOr`. -/
@[simp, scoped grind =]
theorem scanQuery_orCheck1 {st : ScanState} (hph : st.phase = .orCheck1) :
    scanQuery (k := k) (StackSym := StackSym) (State := State) cSpace st =
      orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
        st.cfg.surfCount st.cfg.rounds st.cfg.inputLen
        (cSpace * (Nat.log2 st.cfg.inputLen + 1)) st.scan.targetOr := by
  simp [scanQuery, hph]

/-- `scanQuery` in `.orCheck2` issues the second OR-child input query for `targetOr`. -/
@[simp, scoped grind =]
theorem scanQuery_orCheck2 {st : ScanState} (hph : st.phase = .orCheck2) :
    scanQuery (k := k) (StackSym := StackSym) (State := State) cSpace st =
      orChildQuery2 (k := k) (StackSym := StackSym) (State' := Option State)
        st.cfg.surfCount st.cfg.rounds st.cfg.inputLen
        (cSpace * (Nat.log2 st.cfg.inputLen + 1)) st.scan.targetOr := by
  simp [scanQuery, hph]

theorem haltReject_run (t : ℕ) (st : ScanState) (stk : List BitStackSym)
    (hph : st.phase = .haltReject) :
    RunsTo (scanMachine M cSpace targetAccept) w t st stk 0 :=
  (RunsTo.halt (M := scanMachine M cSpace targetAccept) (w := w) (t := t) (s := st) (stk := stk)
    (by simp [scanHalted, hph])).mono_eq le_rfl (by simp [scanAccept, hph])

theorem scan_det_le {t t' K : ℕ} {st st' : ScanState} {stk stk' : List BitStackSym}
    (hdet : st.phase.isDet = true)
    (hstep : (scanMachine M cSpace targetAccept).stepState w st stk false = st')
    (hstk : applySafeStackOp ((scanMachine M cSpace targetAccept).stackOp st') stk = stk')
    (hnext : RunsTo (scanMachine M cSpace targetAccept) w t st' stk' K)
    (hle : t + 1 ≤ t' := by exact le_rfl) :
    RunsTo (scanMachine M cSpace targetAccept) w t' st stk K :=
  (RunsTo.det
    (scanHalted_eq_false_of_isDet hdet)
    (scanBranches_eq_false_of_isDet hdet)
    hstep hstk hnext).mono hle

/-- Unfold `stepState` of `scanMachine` to `scanNextPhase` without unfolding `scanMachine`
itself. -/
@[simp, scoped grind =]
theorem scanMachine_stepState {M : AuxPDA k Bool StackSym State} {cSpace : ℕ}
    {targetAccept : Bool} {w : List Bool} (st : ScanState) (stk : List BitStackSym) (b : Bool) :
    (scanMachine M cSpace targetAccept).stepState w st stk b =
      scanNextPhase M cSpace targetAccept st.phase
        (st, ⟨w[scanQuery (k := k) (StackSym := StackSym) (State := State) cSpace st]?,
          stk.head?, b⟩) := rfl

/-- Deterministic single-step lifting with implicit machine parameters and default `isDet`, `rfl`
stack-op, and linear arithmetic time-bound obligations. -/
theorem RunsTo.scanStep {M : AuxPDA k Bool StackSym State} {cSpace : ℕ}
    {targetAccept : Bool} {w : List Bool} {t t' K : ℕ}
    {st st' : ScanState} {stk stk' : List BitStackSym}
    (hstep : (scanMachine M cSpace targetAccept).stepState w st stk false = st')
    (hnext : RunsTo (scanMachine M cSpace targetAccept) w t st' stk' K)
    (hdet : st.phase.isDet = true := by
      first
      | rfl
      | grind [ScanPhase.isDet])
    (hstk : applySafeStackOp (scanStackOp st') stk = stk' := by rfl)
    (hle : t + 1 ≤ t' := by
      first
      | exact le_rfl
      | omega
      | simp only [Nat.succ_mul]
        omega) :
    RunsTo (scanMachine M cSpace targetAccept) w t' st stk K :=
  scan_det_le M cSpace targetAccept w hdet hstep hstk hnext hle

/-- Field projections of `cfgW` matching the fixed-input circuit shorthands. -/
@[simp]
lemma cfgW_fields :
    (cfgW M cSpace At Dt w).inputLen = w.length ∧
    (cfgW M cSpace At Dt w).surfCount = surfW M cSpace w ∧
    (cfgW M cSpace At Dt w).rounds = roundsW At Dt w ∧
    (cfgW M cSpace At Dt w).gateCount = gatesW M cSpace At Dt w ∧
    (cfgW M cSpace At Dt w).startSurf = startSurfID M.withEmptyStackHalt w.length (sN cSpace w) ∧
    (cfgW M cSpace At Dt w).seedLen = seedLenW M cSpace At Dt w :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `gateBits` field of `cfgW` equals `Nat.size (gatesW ...)`. -/
@[simp, scoped grind =]
theorem cfgW_gateBits :
    (cfgW M cSpace At Dt w).gateBits = Nat.size (gatesW M cSpace At Dt w) := rfl

/-- `gateLayer` on `Fin (gatesW ...)` agrees with `(circuitW ...).layer`. -/
@[simp, scoped grind =]
theorem gateLayer_circuitW (g : Fin (gatesW M cSpace At Dt w)) :
    gateLayer (surfW M cSpace w) (roundsW At Dt w) g.val =
      (circuitW M cSpace At Dt w).layer g :=
  gateLayer_eq g

theorem orChildBool_query_eq (g c : Fin (gatesW M cSpace At Dt w)) :
    orChildBool M.withEmptyStackHalt (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w)
      g.val c.val
      ((w[orChildQuery1 (k := k) (StackSym := StackSym) (State' := Option State)
        (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w) g.val]?).getD false)
      ((w[orChildQuery2 (k := k) (StackSym := StackSym) (State' := Option State)
        (surfW M cSpace w) (roundsW At Dt w) w.length (sN cSpace w) g.val]?).getD false) =
      decide ((circuitW M cSpace At Dt w).orChild g c) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  dsimp only [circuitW]
  simpa only [List.getD_eq_getElem?_getD] using
    orChildBool_eq M.withEmptyStackHalt w (sN cSpace w) (roundsW At Dt w) g c

/-- Shared layer-`m` outer-context invariant carried through OR-gate scans and outer sweeps. -/
structure LayerCtx {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w) (m : ℕ)
    (st : ScanState) : Prop where
  /-- Machine configuration equals `cfgW`. -/
  cfg_eq : st.cfg = cfgW M cSpace At Dt w
  /-- Current Justesen seed register equals `seed`. -/
  seed_eq : st.outer.seed = seed
  /-- Current AND-layer index equals `m`. -/
  layerM_eq : st.outer.layerM = m
  /-- Count of satisfied AND gates at layer `2 * m + 1` matches `layerSummary`. -/
  curCount_eq : st.outer.curCount =
    ((circuitW M cSpace At Dt w).layerSummary (weightW M cSpace At Dt w seed hseed) m).count
  /-- Sum of minimum proof-tree weights at layer `2 * m + 1` matches `layerSummary`. -/
  curSum_eq : st.outer.curSum =
    ((circuitW M cSpace At Dt w).layerSummary (weightW M cSpace At Dt w seed hseed) m).sum

lemma LayerCtx.of_eq {seed : ℕ} {hseed : seed < 2 ^ seedLenW M cSpace At Dt w} {m : ℕ}
    {st st' : ScanState} (h : LayerCtx M cSpace At Dt w hseed m st)
    (hcfg : st'.cfg = st.cfg := by rfl)
    (hsd : st'.outer.seed = st.outer.seed := by rfl)
    (hm : st'.outer.layerM = st.outer.layerM := by rfl)
    (hcc : st'.outer.curCount = st.outer.curCount := by rfl)
    (hcs : st'.outer.curSum = st.outer.curSum := by rfl) :
    LayerCtx M cSpace At Dt w hseed m st' :=
  ⟨hcfg.trans h.cfg_eq, hsd.trans h.seed_eq, hm.trans h.layerM_eq,
    hcc.trans h.curCount_eq, hcs.trans h.curSum_eq⟩

theorem maxGateW_pos : 0 < maxGateW M cSpace At Dt w := by
  unfold maxGateW generatedGateWeightBound
  positivity

theorem evalGateWeight_eq_wt {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (g : Fin (gatesW M cSpace At Dt w)) :
    evalGateWeight (cfgW M cSpace At Dt w) seed g.val =
      weightW M cSpace At Dt w seed hseed g := by
  unfold evalGateWeight cfgW scanStartConfig
  have handLe : (circuitW M cSpace At Dt w).andLevel g ≤ roundsW At Dt w + 2 :=
    balancedCircuitFin_andLevel_le _ _ _ _ _ g
  have hnorm := circuitW_inNormalForm M cSpace At Dt w
  have hisAnd : decide ((circuitW M cSpace At Dt w).layer g % 2 = 1) =
      (circuitW M cSpace At Dt w).isAndGate g := by
    cases hk : (circuitW M cSpace At Dt w).kind g with
    | leaf _ => simp [isAndGate, hk, hnorm.layer_zero_of_leaf hk]
    | and _ => simp [isAndGate, hk, Nat.odd_iff.mp (hnorm.odd_of_and hk)]
    | or => simp [isAndGate, hk, Nat.even_iff.mp (hnorm.pos_even_of_or hk).2]
  simp only [gateLayer_circuitW, Nat.size_pow, hisAnd,
    Nat.min_eq_left (by omega :
      seedLenW M cSpace At Dt w ≤ seedLenW M cSpace At Dt w + roundsW At Dt w + 3),
    Nat.min_eq_left (show (circuitW M cSpace At Dt w).layer g / 2 ≤
      seedLenW M cSpace At Dt w + roundsW At Dt w + 3 by
      change (circuitW M cSpace At Dt w).andLevel g ≤ _
      omega)]
  exact WeightGenerator.gateWeightRank_justesen_eq (circuitW M cSpace At Dt w) ⟨seed, hseed⟩ g

private theorem wt_lt_maxGateW {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (g : Fin (gatesW M cSpace At Dt w)) :
    weightW M cSpace At Dt w seed hseed g < maxGateW M cSpace At Dt w :=
  (circuitW M cSpace At Dt w).generatedGateWeight_lt_bound _ g
    (balancedCircuitFin_andLevel_le _ _ _ _ _ g)

theorem evalGateWeight_lt_maxGateW {st : ScanState}
    (hcfg : st.cfg = cfgW M cSpace At Dt w) (hseed : st.outer.seed < 2 ^ seedLenW M cSpace At Dt w)
    (g : Fin (gatesW M cSpace At Dt w)) :
    evalGateWeight st.cfg st.outer.seed g.val < maxGateW M cSpace At Dt w := by
  rw [hcfg, evalGateWeight_eq_wt M cSpace At Dt w hseed g]
  exact wt_lt_maxGateW M cSpace At Dt w hseed g

theorem wt_leaf_zero {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (g : Fin (gatesW M cSpace At Dt w)) (b : Bool)
    (hk : (circuitW M cSpace At Dt w).kind g = .leaf b) :
    weightW M cSpace At Dt w seed hseed g = 0 := by
  simp [weightW, generatedGateWeight, seededGateWeight, hk]

theorem wt_or_zero {seed : ℕ} (hseed : seed < 2 ^ seedLenW M cSpace At Dt w)
    (g : Fin (gatesW M cSpace At Dt w))
    (hk : (circuitW M cSpace At Dt w).kind g = .or) :
    weightW M cSpace At Dt w seed hseed g = 0 := by
  simp [weightW, generatedGateWeight, seededGateWeight, hk]

end FixedInputDefs

end Cslib.Complexity.LogCFL.UniformScan
