/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.AuxPDACompiler
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.BalancedCircuit
public import CslibFrontier.Computability.Machines.AuxPDA.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpaceLib
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Radix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Tactic.Space

/-!
# Compact radix encoding and logspace predicates for bounded `AuxPDA` surfaces

Packs bounded-space surface configurations (`Turing.AuxPDA.BoundedSurfaceCfg`) into
`Fin (surfBound …)` via `Cslib.Radix.pack` over a polynomial radix `surfRadix`, providing
logspace-computable predicates (`staySurfBool`, `pushPopSurfBool`, `acceptSurfBool`, `startSurfID`,
`surfQueryIdx`), polynomial bounds (`polynomiallyBounded_surfBound`, `rounds_le_mul_log`), and
exact equivalence with the balanced semi-unbounded circuit (`auxPDA_balancedCircuit_iff`,
`auxPDA_balancedCircuitFin_iff`).

Shared between `CslibFrontier.Computability.Circuit.Boolean.UniformNC.LogCFL` (Venkateswaran–Ruzzo
`L`-uniform `NC²`) and `CslibFrontier.Computability.Complexity.Classes.LogCFL.UniformScan`
(Reinhardt–Allender `LogCFL = UAuxPDA = coUAuxPDA`).
-/

public section

namespace Turing.AuxPDA.SurfaceRadix

open Cslib Cslib.Circuits.Boolean
open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
  _root_.Turing.MultiTapeNTM.ConfigurationGraph

/-! ### Compact radix encoding of bounded `AuxPDA` surface configurations -/

section AuxPDASurfaceRadix

/-- Little-endian base-3 encoding of `m` ternary digits. -/
private def encodeBase3 : (m : ℕ) → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | m + 1, d => d 0 + 3 * encodeBase3 m (fun i => d i.succ)

private theorem encodeBase3_lt (m : ℕ) (d : Fin m → ℕ) (hd : ∀ j, d j < 3) :
    encodeBase3 m d < 3 ^ m := by
  induction m with
  | zero => simp [encodeBase3]
  | succ m ih =>
    have h0 := hd 0
    have hrest := ih (fun i => d i.succ) (fun i => hd i.succ)
    simp only [encodeBase3, pow_succ']
    omega

private theorem encodeBase3_digit (m : ℕ) (d : Fin m → ℕ) (hd : ∀ j, d j < 3) (j : Fin m) :
    (encodeBase3 m d / 3 ^ j.val) % 3 = d j := by
  induction m with
  | zero => exact j.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, encodeBase3, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hd 0)]
    · have h0 := hd 0
      simp only [Fin.val_succ, pow_succ', encodeBase3, ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ (by decide : 0 < 3), Nat.div_eq_of_lt h0, Nat.zero_add]
      exact ih (fun k => d k.succ) (fun k => hd k.succ) i

private theorem encodeBase3_injective (m : ℕ) {d₁ d₂ : Fin m → ℕ}
    (h₁ : ∀ j, d₁ j < 3) (h₂ : ∀ j, d₂ j < 3)
    (heq : encodeBase3 m d₁ = encodeBase3 m d₂) : d₁ = d₂ := by
  funext j
  rw [← encodeBase3_digit m d₁ h₁ j, heq, encodeBase3_digit m d₂ h₂ j]

private theorem encodeBase3_surjective (m : ℕ) {T : ℕ} (hT : T < 3 ^ m) :
    encodeBase3 m (fun j => (T / 3 ^ j.val) % 3) = T := by
  induction m generalizing T with
  | zero =>
    simp only [encodeBase3, pow_zero] at hT ⊢
    omega
  | succ m ih =>
    simp only [encodeBase3, Fin.val_zero, pow_zero, Nat.div_one, Fin.val_succ, pow_succ',
      ← Nat.div_div_eq_div_mul]
    rw [ih (T := T / 3) (by
      rw [pow_succ'] at hT
      omega)]
    exact Nat.mod_add_div T 3

/-- Replace ternary digit `p` of `T` with `v < 3` without subtraction. -/
private def setTernaryDigit (T p v : ℕ) : ℕ :=
  let P := 3 ^ p
  (T / (3 * P)) * (3 * P) + v * P + T % P

private theorem ternary_tail_lt {T p v : ℕ} (hv : v < 3) : v * 3 ^ p + T % 3 ^ p < 3 * 3 ^ p := by
  have hmod : T % 3 ^ p < 3 ^ p := Nat.mod_lt T (Nat.pow_pos (by decide))
  have hmul : (v + 1) * 3 ^ p ≤ 3 * 3 ^ p := Nat.mul_le_mul_right _ hv
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private theorem setTernaryDigit_lt {m T p v : ℕ} (hT : T < 3 ^ m) (hp : p < m) (hv : v < 3) :
    setTernaryDigit T p v < 3 ^ m := by
  dsimp only [setTernaryDigit]
  have hsplit : 3 ^ m = 3 ^ (m - p - 1) * (3 * 3 ^ p) := by
    rw [← pow_succ', ← pow_add, show m - p - 1 + (p + 1) = m by omega]
  have hdiv : T / (3 * 3 ^ p) < 3 ^ (m - p - 1) :=
    (Nat.div_lt_iff_lt_mul (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))).mpr (hsplit ▸ hT)
  have hmul : (T / (3 * 3 ^ p) + 1) * (3 * 3 ^ p) ≤ 3 ^ m :=
    (Nat.mul_le_mul_right _ hdiv).trans_eq hsplit.symm
  rw [Nat.add_mul, Nat.one_mul] at hmul
  have htail := ternary_tail_lt (T := T) (p := p) hv
  omega

private theorem setTernaryDigit_digit {T p v j : ℕ} (hv : v < 3) :
    (setTernaryDigit T p v / 3 ^ j) % 3 = if j = p then v else (T / 3 ^ j) % 3 := by
  dsimp only [setTernaryDigit]
  have hJpos : 0 < 3 ^ j := Nat.pow_pos (by decide)
  rcases lt_trichotomy j p with hlt | rfl | hgt
  · rw [ite_eq_right (Nat.ne_of_lt hlt)]
    have hpow : 3 ^ p = 3 ^ (p - j - 1) * (3 * 3 ^ j) := by
      rw [← pow_succ', ← pow_add, show p - j - 1 + (j + 1) = p by omega]
    have hmod3 (q r : ℕ) : ((q * (3 * 3 ^ j) + r) / 3 ^ j) % 3 = (r / 3 ^ j) % 3 := by
      rw [show q * (3 * 3 ^ j) + r = r + (3 * q) * 3 ^ j by ring,
        Nat.add_mul_div_right _ _ hJpos, Nat.add_mul_mod_self_left]
    have h1 := hmod3 (((T / (3 * 3 ^ p)) * 3 + v) * 3 ^ (p - j - 1)) (T % 3 ^ p)
    have h2 := hmod3 ((T / 3 ^ p) * 3 ^ (p - j - 1)) (T % 3 ^ p)
    rw [show (((T / (3 * 3 ^ p)) * 3 + v) * 3 ^ (p - j - 1)) * (3 * 3 ^ j) + T % 3 ^ p =
        (T / (3 * 3 ^ p)) * (3 * 3 ^ p) + v * 3 ^ p + T % 3 ^ p by
      rw [hpow]
      ring] at h1
    rw [show (T / 3 ^ p) * 3 ^ (p - j - 1) * (3 * 3 ^ j) + T % 3 ^ p = T by
        calc _ = 3 ^ p * (T / 3 ^ p) + T % 3 ^ p := by
              rw [hpow]
              ring
          _ = T := Nat.div_add_mod T (3 ^ p)] at h2
    exact h1.trans h2.symm
  · rw [ite_eq_left rfl, show (T / (3 * 3 ^ j)) * (3 * 3 ^ j) + v * 3 ^ j + T % 3 ^ j =
        T % 3 ^ j + ((T / (3 * 3 ^ j)) * 3 + v) * 3 ^ j by ring,
      Nat.add_mul_div_right _ _ hJpos, Nat.div_eq_of_lt (Nat.mod_lt T hJpos), Nat.zero_add,
      Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hv]
  · rw [ite_eq_right (Nat.ne_of_gt hgt)]
    have hpow : 3 ^ j = (3 * 3 ^ p) * 3 ^ (j - p - 1) := by
      rw [← pow_succ', ← pow_add, show p + 1 + (j - p - 1) = j by omega]
    have h3Ppos : 0 < 3 * 3 ^ p := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    rw [hpow, ← Nat.div_div_eq_div_mul _ (3 * 3 ^ p), ← Nat.div_div_eq_div_mul T (3 * 3 ^ p),
      Nat.add_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ h3Ppos,
      Nat.div_eq_of_lt (ternary_tail_lt hv), Nat.zero_add]

private theorem setTernaryDigit_encodeBase3 {m : ℕ} (d : Fin m → ℕ) (hd : ∀ j, d j < 3)
    (p : Fin m) {v : ℕ} (hv : v < 3) :
    setTernaryDigit (encodeBase3 m d) p.val v = encodeBase3 m (Function.update d p v) := by
  have hup (j : Fin m) : Function.update d p v j < 3 := by
    by_cases h : j = p
    · exact h ▸ by simpa using hv
    · simpa [Function.update_of_ne h] using hd j
  rw [← encodeBase3_surjective m (setTernaryDigit_lt (encodeBase3_lt m d hd) p.isLt hv),
    ← encodeBase3_surjective m (encodeBase3_lt m _ hup)]
  congr 1 with j : 1
  rw [setTernaryDigit_digit hv, encodeBase3_digit m d hd j, encodeBase3_digit m _ hup j]
  by_cases h : j = p
  · subst h
    simp
  · simp [show j.val ≠ p.val from fun hv' => h (Fin.ext hv'), Function.update_of_ne h]

/-- Fixed registers of a bounded-space `AuxPDA` surface configuration with `k` work tapes. -/
private inductive SurfReg (k : ℕ)
  | inputPos | state | topSym | output
  | workPos (i : Fin k) | workTape (i : Fin k)
  deriving DecidableEq, Fintype

/-- Common radix base exceeding every bounded-space `AuxPDA` surface-register code. -/
def surfRadix (mState' mStack n s : ℕ) : ℕ :=
  (n + 2) + (mState' + 1) + (mStack + 1) + 3 + 3 ^ (2 * s + 1)

/-- Strict upper bound `surfRadix ^ |SurfReg k|` on radix-packed `AuxPDA` surface IDs. -/
def surfBound (k mState' mStack n s : ℕ) : ℕ :=
  (surfRadix mState' mStack n s) ^ Fintype.card (SurfReg k)

private theorem surfRadix_pos (mState' mStack n s : ℕ) :
    0 < surfRadix mState' mStack n s := by
  unfold surfRadix
  have : 0 < 3 ^ (2 * s + 1) := Nat.pow_pos (by decide)
  omega

theorem surfBound_pos (k mState' mStack n s : ℕ) :
    1 ≤ surfBound k mState' mStack n s :=
  Nat.pow_pos (surfRadix_pos mState' mStack n s)

private def outputSummaryCode : OutputSummary → ℕ
  | .empty => 0
  | .accept => 1
  | .other => 2

private def outputSummaryOfCode : ℕ → OutputSummary
  | 0 => .empty
  | 1 => .accept
  | _ => .other

private theorem outputSummaryCode_lt (o : OutputSummary) : outputSummaryCode o < 3 := by
  cases o <;> decide

private theorem outputSummaryOfCode_code (o : OutputSummary) :
    outputSummaryOfCode (outputSummaryCode o) = o := by
  cases o <;> rfl

private theorem outputSummaryCode_ofCode {m : ℕ} (hm : m < 3) :
    outputSummaryCode (outputSummaryOfCode m) = m := by
  match m with | 0 | 1 | 2 => rfl

private theorem outputSummaryCode_append (o : OutputSummary) (b : Option Bool) :
    outputSummaryCode (o.append b) = outputStep (outputSummaryCode o) b := by
  cases o <;> cases b with
  | none => rfl
  | some b => cases b <;> rfl

private def symbolOfCode : ℕ → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

private theorem symbolCode_ofCode {m : ℕ} (hm : m < 3) : symbolCode (symbolOfCode m) = m := by
  match m with | 0 | 1 | 2 => rfl

private def windowOfFin {s : ℕ} (j : Fin (2 * s + 1)) : Turing.window s :=
  ⟨(j.val : ℤ) - s, Finset.mem_Icc.mpr (by
    have := j.isLt
    omega)⟩

private def finOfWindow {s : ℕ} (z : Turing.window s) : Fin (2 * s + 1) :=
  ⟨(z.val + s).toNat, by
    have hz := Finset.mem_Icc.mp z.property
    omega⟩

private theorem windowOfFin_finOfWindow {s : ℕ} (z : Turing.window s) :
    windowOfFin (finOfWindow z) = z := by
  have hz := Finset.mem_Icc.mp z.property
  exact Subtype.ext (by
    dsimp only [windowOfFin, finOfWindow]
    omega)

private theorem finOfWindow_windowOfFin {s : ℕ} (j : Fin (2 * s + 1)) :
    finOfWindow (windowOfFin j) = j :=
  Fin.ext (by
    dsimp only [windowOfFin, finOfWindow]
    omega)

private def workMoveFits (s p : ℕ) : SignType → Bool
  | .neg => decide (0 < p)
  | .zero => true
  | .pos => decide (p < 2 * s)

private def workMovePos (p : ℕ) : SignType → ℕ
  | .neg => p - 1
  | .zero => p
  | .pos => p + 1

private theorem workMoveFits_iff {s : ℕ} (z : Turing.window s) (d : SignType) :
    workMoveFits s (finOfWindow z).val d = true ↔ z.val + (d : ℤ) ∈ Turing.window s := by
  have hz := Finset.mem_Icc.mp z.property
  simp only [Turing.window, Finset.mem_Icc]
  rcases d with _ | _ | _
  · simp only [workMoveFits, SignType.cast, add_zero, true_iff]
    exact hz
  · rw [workMoveFits, decide_eq_true_eq]
    simp only [finOfWindow, SignType.cast]
    omega
  · rw [workMoveFits, decide_eq_true_eq]
    simp only [finOfWindow, SignType.cast]
    omega

private theorem finOfWindow_move {s : ℕ} (z : Turing.window s) (d : SignType)
    (h : z.val + (d : ℤ) ∈ Turing.window s) :
    (finOfWindow ⟨z.val + (d : ℤ), h⟩).val = workMovePos (finOfWindow z).val d := by
  have hz := Finset.mem_Icc.mp z.property
  have h' := Finset.mem_Icc.mp h
  cases d <;> simp only [finOfWindow, workMovePos, SignType.cast] at * <;> omega

private theorem inputMove_eq_moveInputPos {n : ℕ} (p : Fin (n + 2)) (d : SignType) :
    inputMove n p.val d = (moveInputPos p d).val := by
  have h := val_moveInputPos_eq p d
  have hb := p.isLt
  cases d <;> simp only [inputMove, SignType.cast] at * <;> omega

section WithMachine

variable {k : ℕ} {StackSym State' : Type} [Fintype StackSym] [Fintype State']

private noncomputable def optStateCode (q : Option State') : ℕ :=
  (Fintype.equivFin (Option State') q).val

private noncomputable def optStackCode (t : Option StackSym) : ℕ :=
  (Fintype.equivFin (Option StackSym) t).val

private theorem optStateCode_injective : Function.Injective (optStateCode (State' := State')) :=
  fun _ _ h => (Fintype.equivFin (Option State')).injective (Fin.ext h)

private theorem optStackCode_injective : Function.Injective (optStackCode (StackSym := StackSym)) :=
  fun _ _ h => (Fintype.equivFin (Option StackSym)).injective (Fin.ext h)

private noncomputable def surfRegs {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) : SurfReg k → ℕ
  | .inputPos => b.inputPos.val
  | .state => optStateCode b.state
  | .topSym => optStackCode b.topSym
  | .output => outputSummaryCode b.outputSummary
  | .workPos i => (finOfWindow (b.workTapePos i)).val
  | .workTape i => encodeBase3 (2 * s + 1) (fun j => symbolCode (b.workTapes i (windowOfFin j)))

private theorem surfRegs_lt_radix {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) (r : SurfReg k) :
    surfRegs b r < surfRadix (Fintype.card State') (Fintype.card StackSym) input.length s := by
  have h3p : 0 < 3 ^ (2 * s + 1) := Nat.pow_pos (by decide)
  unfold surfRadix
  cases r with
  | inputPos =>
    have := b.inputPos.isLt
    dsimp only [surfRegs]
    omega
  | state =>
    have := (Fintype.equivFin (Option State') b.state).isLt
    have : Fintype.card (Option State') = Fintype.card State' + 1 := Fintype.card_option
    dsimp only [surfRegs, optStateCode]
    omega
  | topSym =>
    have := (Fintype.equivFin (Option StackSym) b.topSym).isLt
    have : Fintype.card (Option StackSym) = Fintype.card StackSym + 1 := Fintype.card_option
    dsimp only [surfRegs, optStackCode]
    omega
  | output =>
    have := outputSummaryCode_lt b.outputSummary
    dsimp only [surfRegs]
    omega
  | workPos i =>
    have := (finOfWindow (b.workTapePos i)).isLt
    have := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) (2 * s + 1))
    dsimp only [surfRegs]
    omega
  | workTape i =>
    have := encodeBase3_lt (2 * s + 1)
      (fun j => symbolCode (b.workTapes i (windowOfFin j))) (fun _ => symbolCode_lt _)
    dsimp only [surfRegs]
    omega

private noncomputable def surfID {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) : ℕ :=
  Cslib.Radix.pack (surfRadix (Fintype.card State') (Fintype.card StackSym) input.length s)
    (surfRegs b)

private theorem surfID_lt {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) :
    surfID b < surfBound k (Fintype.card State') (Fintype.card StackSym) input.length s :=
  Cslib.Radix.pack_lt (surfRegs_lt_radix b)

private noncomputable def readSurfReg (B u : ℕ) (r : SurfReg k) : ℕ :=
  Cslib.Radix.component B u r

private theorem readSurfReg_surfID {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) (r : SurfReg k) :
    readSurfReg (surfRadix (Fintype.card State') (Fintype.card StackSym) input.length s)
      (surfID b) r = surfRegs b r :=
  Cslib.Radix.component_pack (surfRegs_lt_radix b) r

private theorem surfID_injective {input : List Bool} {s : ℕ} :
    Function.Injective (surfID (k := k) (StackSym := StackSym) (State' := State')
      (input := input) (s := s)) := by
  intro a b hab
  have hreg (r : SurfReg k) : surfRegs a r = surfRegs b r := by
    rw [← readSurfReg_surfID a r, hab, readSurfReg_surfID b r]
  refine BoundedSurfaceCfg.ext (Fin.ext (hreg .inputPos)) (optStateCode_injective (hreg .state))
    (funext fun i => funext fun z => ?_) (funext fun i => ?_)
    (optStackCode_injective (hreg .topSym)) ?_
  · have ht := encodeBase3_injective (2 * s + 1) (fun _ => symbolCode_lt _)
      (fun _ => symbolCode_lt _) (by simpa only [surfRegs] using hreg (.workTape i))
    have hz := congrFun ht (finOfWindow z)
    rw [windowOfFin_finOfWindow] at hz
    exact symbolCode_injective hz
  · rw [← windowOfFin_finOfWindow (a.workTapePos i), ← windowOfFin_finOfWindow (b.workTapePos i)]
    exact congrArg windowOfFin (Fin.ext (hreg (.workPos i)))
  · rw [← outputSummaryOfCode_code a.outputSummary, ← outputSummaryOfCode_code b.outputSummary]
    exact congrArg outputSummaryOfCode (hreg .output)

private noncomputable def validSurface (n s u : ℕ) : Bool :=
  let B := surfRadix (Fintype.card State') (Fintype.card StackSym) n s
  let W := 2 * s + 1
  let P3 := 3 ^ W
  let r := readSurfReg (k := k) B u
  decide (u < surfBound k (Fintype.card State') (Fintype.card StackSym) n s) &&
    decide (r .inputPos < n + 2) &&
    decide (r .state < Fintype.card (Option State')) &&
    decide (r .topSym < Fintype.card (Option StackSym)) &&
    decide (r .output < 3) &&
    (List.ofFn fun i : Fin k => decide (r (.workPos i) < W) && decide (r (.workTape i) < P3)).all id

private theorem validSurface_surfID {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) :
    validSurface (k := k) (StackSym := StackSym) (State' := State') input.length s (surfID b) =
      true := by
  simp only [validSurface, readSurfReg_surfID, surfRegs, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_ofFn, id_eq, forall_exists_index, forall_apply_eq_imp_iff]
  exact ⟨⟨⟨⟨⟨surfID_lt b, b.inputPos.isLt⟩, (Fintype.equivFin _ _).isLt⟩,
    (Fintype.equivFin _ _).isLt⟩, outputSummaryCode_lt _⟩,
    fun i => ⟨(finOfWindow _).isLt, encodeBase3_lt _ _ fun _ => symbolCode_lt _⟩⟩

private theorem pack_component_eq {ι : Type} [Fintype ι] {B u : ℕ}
    (hu : u < B ^ Fintype.card ι) :
    Cslib.Radix.pack B (Cslib.Radix.component (ι := ι) B u) = u := by
  obtain ⟨x, hx, hxv⟩ := Nat.exists_ofDigits_ofFn hu
  have hcomp (i : ι) : Cslib.Radix.component B u i = x (Fintype.equivFin ι i) := by
    rw [← hxv]
    unfold Cslib.Radix.component
    rw [Cslib.Radix.digit_eq_div_pow_mod]
    exact Nat.ofDigits_ofFn_div_mod x hx (Fintype.equivFin ι i)
  unfold Cslib.Radix.pack
  simpa only [hcomp, Equiv.apply_symm_apply] using hxv

private theorem exists_surfID_of_validSurface {input : List Bool} {s u : ℕ}
    (hv : validSurface (k := k) (StackSym := StackSym) (State' := State') input.length s u = true) :
    ∃ b : BoundedSurfaceCfg k StackSym State' input s, surfID b = u := by
  simp only [validSurface, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_ofFn,
    id_eq, forall_exists_index, forall_apply_eq_imp_iff] at hv
  obtain ⟨⟨⟨⟨⟨huLt, hinp⟩, hst⟩, htop⟩, hout⟩, hwork⟩ := hv
  set B := surfRadix (Fintype.card State') (Fintype.card StackSym) input.length s
  set r := readSurfReg (k := k) B u
  let b : BoundedSurfaceCfg k StackSym State' input s :=
    { inputPos := ⟨r .inputPos, hinp⟩
      state := (Fintype.equivFin (Option State')).symm ⟨r .state, hst⟩
      workTapes := fun i z => symbolOfCode ((r (.workTape i) / 3 ^ (finOfWindow z).val) % 3)
      workTapePos := fun i => windowOfFin ⟨r (.workPos i), (hwork i).1⟩
      topSym := (Fintype.equivFin (Option StackSym)).symm ⟨r .topSym, htop⟩
      outputSummary := outputSummaryOfCode (r .output) }
  have hreg : surfRegs b = r := funext fun reg => by
    cases reg with
    | inputPos => rfl
    | state => simp [surfRegs, optStateCode, b]
    | topSym => simp [surfRegs, optStackCode, b]
    | output => exact outputSummaryCode_ofCode hout
    | workPos i => simp [surfRegs, b, finOfWindow_windowOfFin]
    | workTape i =>
      dsimp only [surfRegs, b]
      simp_rw [finOfWindow_windowOfFin, symbolCode_ofCode (Nat.mod_lt _ (by decide))]
      exact encodeBase3_surjective (2 * s + 1) (hwork i).2
  exact ⟨b, by
    rw [surfID, hreg]
    exact pack_component_eq (ι := SurfReg k) huLt⟩

/-- Fixed finite instruction record of an `AuxPDA`. -/
private structure AuxInstruction (k : ℕ) (StackSym State' : Type) where
  state : State'
  inp : Option Bool
  work : Fin k → Option Bool
  top : Option StackSym
  act : AuxPDA.Action k Bool StackSym State'
  deriving DecidableEq

private noncomputable instance : Fintype (AuxInstruction k StackSym State') :=
  Fintype.ofEquiv (State' × Option Bool × (Fin k → Option Bool) × Option StackSym ×
      AuxPDA.Action k Bool StackSym State')
    { toFun := fun ⟨q, i, w, t, a⟩ => ⟨q, i, w, t, a⟩
      invFun := fun ⟨q, i, w, t, a⟩ => ⟨q, i, w, t, a⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private noncomputable def auxInstructions (M : AuxPDA k Bool StackSym State') :
    List (AuxInstruction k StackSym State') :=
  open scoped Classical in
  (Finset.univ.filter fun t : AuxInstruction k StackSym State' =>
    M.Tr t.state t.inp t.work t.top t.act).toList

private theorem mem_auxInstructions (M : AuxPDA k Bool StackSym State')
    (t : AuxInstruction k StackSym State') :
    t ∈ auxInstructions M ↔ M.Tr t.state t.inp t.work t.top t.act := by
  classical
  simp [auxInstructions]

private def readWorkHeadCode (s : ℕ) (r : SurfReg k → ℕ) (i : Fin k) : ℕ :=
  (r (.workTape i) / 3 ^ min (r (.workPos i)) (2 * s + 1)) % 3

private theorem readWorkHeadCode_surfRegs {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) (i : Fin k) :
    readWorkHeadCode s (surfRegs b) i = symbolCode (b.workTapeSymbols i) := by
  unfold readWorkHeadCode
  simp only [surfRegs, Nat.min_eq_left (finOfWindow (b.workTapePos i)).isLt.le]
  rw [encodeBase3_digit (2 * s + 1) _ (fun _ => symbolCode_lt _) (finOfWindow (b.workTapePos i)),
    windowOfFin_finOfWindow]
  rfl

private noncomputable def surfMatches (n s : ℕ) (r : SurfReg k → ℕ) (bIn : Bool)
    (t : AuxInstruction k StackSym State') : Bool :=
  decide (r .state = optStateCode (some t.state)) &&
    decide (inputSymbol n (r .inputPos) (some bIn) = t.inp) &&
    decide (r .topSym = optStackCode t.top) &&
    (List.ofFn fun i : Fin k => decide (readWorkHeadCode s r i = symbolCode (t.work i))).all id

private theorem surfMatches_surfRegs_iff {n s : ℕ} (x : BitString n)
    (b : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s)
    (t : AuxInstruction k StackSym State') :
    surfMatches n s (surfRegs b) ((List.ofFn x).getD (b.inputPos.val - 1) false) t = true ↔
      b.state = some t.state ∧ b.inputSymbol = t.inp ∧ b.topSym = t.top ∧
        b.workTapeSymbols = t.work := by
  have hinp : inputSymbol n b.inputPos.val (some ((List.ofFn x).getD (b.inputPos.val - 1) false)) =
      b.inputSymbol := by
    unfold BoundedSurfaceCfg.inputSymbol SurfaceCfg.inputSymbol inputSymbol
    by_cases h0 : b.toSurface.inputPos = 0
    · rw [dite_eq_left h0, ite_eq_left (.inl (congrArg Fin.val h0))]
    · rw [dite_eq_right h0]
      by_cases hmax : b.toSurface.inputPos.val = (List.ofFn x).length + 1
      · rw [dite_eq_left hmax, ite_eq_left (.inr (by
          simpa only [BoundedSurfaceCfg.toSurface, List.length_ofFn] using hmax))]
      · have hv0 : b.inputPos.val ≠ 0 := fun h => h0 (Fin.ext h)
        have hvn : b.inputPos.val ≠ n + 1 := fun h =>
          hmax (h.trans (congrArg (· + 1) (List.length_ofFn (f := x)).symm))
        have hlt : b.inputPos.val - 1 < (List.ofFn x).length := by
          have := b.inputPos.isLt
          have : b.inputPos.val ≠ (List.ofFn x).length + 1 := hmax
          omega
        rw [dite_eq_right hmax, ite_eq_right (not_or.mpr ⟨hv0, hvn⟩),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        rfl
  simp only [surfMatches, Bool.and_eq_true, List.all_eq_true, List.mem_ofFn, id_eq,
    forall_exists_index, forall_apply_eq_imp_iff, decide_eq_true_eq]
  simp only [surfRegs, readWorkHeadCode_surfRegs, hinp, and_assoc, optStateCode_injective.eq_iff,
    optStackCode_injective.eq_iff, symbolCode_injective.eq_iff]
  exact and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => funext h, fun h i => congrFun h i⟩

private def actionFitsWindow (s : ℕ) (r : SurfReg k → ℕ) (act : Turing.Action k Bool State') :
    Bool :=
  (List.ofFn fun i : Fin k => workMoveFits s (r (.workPos i)) (act.workTapes i).2).all id

private noncomputable def nextSurfRegs (n s : ℕ) (r : SurfReg k → ℕ)
    (act : Turing.Action k Bool State') (newTopCode : ℕ) : SurfReg k → ℕ
  | .inputPos => inputMove n (r .inputPos) act.inputTape
  | .state => optStateCode act.state
  | .topSym => newTopCode
  | .output => outputStep (r .output) act.output
  | .workPos i => workMovePos (r (.workPos i)) (act.workTapes i).2
  | .workTape i =>
    match (act.workTapes i).1 with
    | none => r (.workTape i)
    | some sym =>
      setTernaryDigit (r (.workTape i)) (min (r (.workPos i)) (2 * s + 1)) (symbolCode sym)

private theorem applyBoundedTapes?_eq_some_iff_regs {input : List Bool} {s : ℕ}
    (act : Turing.Action k Bool State')
    (b c : BoundedSurfaceCfg k StackSym State' input s) (newTop : Option StackSym) :
    applyBoundedTapes? act b newTop = some c ↔
      actionFitsWindow s (surfRegs b) act = true ∧
        surfID c = Cslib.Radix.pack
          (surfRadix (Fintype.card State') (Fintype.card StackSym) input.length s)
          (nextSurfRegs input.length s (surfRegs b) act (optStackCode newTop)) := by
  have hfits : actionFitsWindow s (surfRegs b) act = true ↔
      ∀ i : Fin k, (b.workTapePos i).val + (act.workTapes i).2 ∈ Turing.window s := by
    simp only [actionFitsWindow, surfRegs, List.all_eq_true, List.mem_ofFn, id_eq,
      forall_exists_index, forall_apply_eq_imp_iff, workMoveFits_iff]
  unfold applyBoundedTapes?
  split_ifs with hwin
  · simp only [Option.some.injEq, hfits.mpr hwin, true_and]
    let next : BoundedSurfaceCfg k StackSym State' input s :=
      { inputPos := moveInputPos b.inputPos act.inputTape
        state := act.state
        workTapes := fun i z => if z = b.workTapePos i then
          match (act.workTapes i).1 with | none => b.workTapes i z | some sym => sym
          else b.workTapes i z
        workTapePos := fun i => ⟨(b.workTapePos i).val + (act.workTapes i).2, hwin i⟩
        topSym := newTop
        outputSummary := b.outputSummary.append act.output }
    have hreg : surfRegs next =
        nextSurfRegs input.length s (surfRegs b) act (optStackCode newTop) := funext fun reg => by
      cases reg with
      | inputPos => exact (inputMove_eq_moveInputPos b.inputPos act.inputTape).symm
      | state | topSym => rfl
      | output => exact outputSummaryCode_append b.outputSummary act.output
      | workPos i => exact finOfWindow_move (b.workTapePos i) (act.workTapes i).2 (hwin i)
      | workTape i =>
        dsimp only [surfRegs, nextSurfRegs, next]
        cases hw : (act.workTapes i).1 with
        | none =>
          dsimp only
          congr 1 with j : 1
          by_cases h : windowOfFin j = b.workTapePos i <;> simp [h]
        | some sym =>
          dsimp only
          rw [Nat.min_eq_left (finOfWindow (b.workTapePos i)).isLt.le,
            setTernaryDigit_encodeBase3 (fun j => symbolCode (b.workTapes i (windowOfFin j)))
              (fun _ => symbolCode_lt _) (finOfWindow (b.workTapePos i)) (symbolCode_lt sym)]
          congr 1 with j : 1
          by_cases h : j = finOfWindow (b.workTapePos i)
          · subst h
            simp [windowOfFin_finOfWindow]
          · simp [Function.update_of_ne h,
              show windowOfFin j ≠ b.workTapePos i from fun heq =>
                h (by rw [← heq, finOfWindow_windowOfFin])]
    rw [← hreg]
    exact ⟨fun h => h ▸ rfl, fun h => surfID_injective h.symm⟩
  · exact ⟨fun h => (by cases h), fun ⟨hf, _⟩ => absurd (hfits.mp hf) hwin⟩

private noncomputable def surfStepAnyBool (M : AuxPDA k Bool StackSym State') (n s : ℕ)
    (r : SurfReg k → ℕ) (op : StackOp StackSym) (target newTopCode : ℕ) (bIn : Bool) : Bool :=
  open scoped Classical in
  let B := surfRadix (Fintype.card State') (Fintype.card StackSym) n s
  (auxInstructions M).any fun t =>
    decide (t.act.stackOp = op) &&
    surfMatches n s r bIn t &&
    actionFitsWindow s r t.act.tape &&
    decide (target = Cslib.Radix.pack B (nextSurfRegs n s r t.act.tape newTopCode))

/-- Boolean predicate testing whether radix surface `u` transitions to `v` via a stack-stay step
(or halting self-loop) when reading input bit `bIn`. -/
noncomputable def staySurfBool (M : AuxPDA k Bool StackSym State') (n s u v : ℕ)
    (bIn : Bool) : Bool :=
  let B := surfRadix (Fintype.card State') (Fintype.card StackSym) n s
  let r := readSurfReg (k := k) B u
  validSurface (k := k) (StackSym := StackSym) (State' := State') n s u &&
    validSurface (k := k) (StackSym := StackSym) (State' := State') n s v &&
    ((decide (r .state = optStateCode (none : Option State')) && decide (v = u)) ||
      surfStepAnyBool M n s r .stay v (r .topSym) bIn)

private noncomputable def pushSurfBool (M : AuxPDA k Bool StackSym State') (n s u u' : ℕ)
    (γ : StackSym) (bIn : Bool) : Bool :=
  let B := surfRadix (Fintype.card State') (Fintype.card StackSym) n s
  let r := readSurfReg (k := k) B u
  validSurface (k := k) (StackSym := StackSym) (State' := State') n s u &&
    validSurface (k := k) (StackSym := StackSym) (State' := State') n s u' &&
    surfStepAnyBool M n s r (.push γ) u' (optStackCode (some γ)) bIn

private noncomputable def popSurfBool (M : AuxPDA k Bool StackSym State') (n s v' v : ℕ)
    (γ : StackSym) (baseTopCode : ℕ) (bIn : Bool) : Bool :=
  let B := surfRadix (Fintype.card State') (Fintype.card StackSym) n s
  let r := readSurfReg (k := k) B v'
  validSurface (k := k) (StackSym := StackSym) (State' := State') n s v' &&
    validSurface (k := k) (StackSym := StackSym) (State' := State') n s v &&
    decide (r .topSym = optStackCode (some γ)) &&
    surfStepAnyBool M n s r .pop v baseTopCode bIn

/-- Boolean predicate testing whether `(u, u', v', v)` forms a matched push–pop surface transition
under input bits `b1` (at `u`) and `b2` (at `v'`). -/
noncomputable def pushPopSurfBool (M : AuxPDA k Bool StackSym State') (n s u u' v' v : ℕ)
    (b1 b2 : Bool) : Bool :=
  let B := surfRadix (Fintype.card State') (Fintype.card StackSym) n s
  let baseTop := readSurfReg (k := k) B u .topSym
  (Finset.univ.toList : List StackSym).any fun γ =>
    pushSurfBool M n s u u' γ b1 && popSurfBool M n s v' v γ baseTop b2

/-- Boolean predicate testing whether radix surface `v` is a halting, empty-stack accepting
surface. -/
noncomputable def acceptSurfBool (n s v : ℕ) : Bool :=
  let B := surfRadix (Fintype.card State') (Fintype.card StackSym) n s
  let r := readSurfReg (k := k) B v
  validSurface (k := k) (StackSym := StackSym) (State' := State') n s v &&
    decide (r .state = optStateCode (none : Option State')) &&
    decide (r .output = 1) &&
    decide (r .topSym = optStackCode (none : Option StackSym))

/-- Radix-packed surface ID of the initial `AuxPDA` configuration on length-`n` inputs. -/
noncomputable def startSurfID (M : AuxPDA k Bool StackSym State') (n s : ℕ) : ℕ :=
  Cslib.Radix.pack (surfRadix (Fintype.card State') (Fintype.card StackSym) n s)
    fun r : SurfReg k => match r with
      | .inputPos => 1
      | .state => optStateCode (some M.q₀)
      | .topSym => optStackCode (none : Option StackSym)
      | .output => 0
      | .workPos _ => s
      | .workTape _ => 0

private theorem surfID_initBoundedSurface (M : AuxPDA k Bool StackSym State')
    (input : List Bool) (s : ℕ) :
    surfID (initBoundedSurface M input s) = startSurfID M input.length s := by
  unfold surfID startSurfID
  congr 1 with reg : 1
  cases reg with
  | inputPos | state | topSym | output => rfl
  | workPos i => simp [surfRegs, initBoundedSurface, finOfWindow]
  | workTape i =>
    dsimp only [surfRegs, initBoundedSurface]
    have hzero (m : ℕ) : encodeBase3 m (fun _ => 0) = 0 := by
      induction m with
      | zero => rfl
      | succ m ih => simp [encodeBase3, ih]
    exact hzero (2 * s + 1)

theorem startSurfID_lt (M : AuxPDA k Bool StackSym State') (n s : ℕ) :
    startSurfID M n s < surfBound k (Fintype.card State') (Fintype.card StackSym) n s := by
  have h := surfID_lt (initBoundedSurface M (List.replicate n false) s)
  rw [surfID_initBoundedSurface, List.length_replicate] at h
  exact h

private theorem acceptSurfBool_surfID_iff {input : List Bool} {s : ℕ}
    (b : BoundedSurfaceCfg k StackSym State' input s) :
    acceptSurfBool (k := k) (StackSym := StackSym) (State' := State') input.length s (surfID b) =
        true ↔
      b.IsAcceptingEmpty := by
  simp only [acceptSurfBool, validSurface_surfID, readSurfReg_surfID, surfRegs,
    Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, optStateCode_injective.eq_iff,
    optStackCode_injective.eq_iff, BoundedSurfaceCfg.IsAcceptingEmpty,
    BoundedSurfaceCfg.IsAccepting]
  have hout : outputSummaryCode b.outputSummary = 1 ↔ b.outputSummary = .accept := by
    cases b.outputSummary <;> decide
  rw [hout, and_assoc]

private theorem validSurface_surfID_ofFn {n s : ℕ} (x : BitString n)
    (b : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s) :
    validSurface (k := k) (StackSym := StackSym) (State' := State') n s (surfID b) = true := by
  simpa only [List.length_ofFn] using validSurface_surfID b

private theorem readSurfReg_surfID_ofFn {n s : ℕ} (x : BitString n)
    (b : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s) :
    readSurfReg (surfRadix (Fintype.card State') (Fintype.card StackSym) n s) (surfID b) =
      surfRegs b :=
  funext fun r => by simpa only [List.length_ofFn] using readSurfReg_surfID b r

private theorem surfStepAnyBool_surfID_iff (M : AuxPDA k Bool StackSym State') {n s : ℕ}
    (x : BitString n) (u v : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s)
    (op : StackOp StackSym) (newTop : Option StackSym) :
    surfStepAnyBool M n s (surfRegs u) op (surfID v) (optStackCode newTop)
        ((List.ofFn x).getD (u.inputPos.val - 1) false) = true ↔
      ∃ (q : State') (act : AuxPDA.Action k Bool StackSym State'),
        u.state = some q ∧
        M.Tr q u.inputSymbol u.workTapeSymbols u.topSym act ∧
        act.stackOp = op ∧
        applyBoundedTapes? act.tape u newTop = some v := by
  classical
  have happ_iff (act : Turing.Action k Bool State') :=
    show applyBoundedTapes? act u newTop = some v ↔ _ by
      simpa only [List.length_ofFn] using applyBoundedTapes?_eq_some_iff_regs act u v newTop
  simp only [surfStepAnyBool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨t, ht, ⟨⟨⟨hop, hm⟩, hfit⟩, heq⟩⟩
    obtain ⟨hq, hinp, htop, hwork⟩ := (surfMatches_surfRegs_iff x u t).mp hm
    exact ⟨t.state, t.act, hq, hinp.symm ▸ hwork.symm ▸ htop.symm ▸ (mem_auxInstructions M t).mp ht,
      hop, (happ_iff _).mpr ⟨hfit, heq⟩⟩
  · rintro ⟨q, act, hq, htr, hop, happ⟩
    obtain ⟨hfit, heq⟩ := (happ_iff _).mp happ
    exact ⟨⟨q, u.inputSymbol, u.workTapeSymbols, u.topSym, act⟩, (mem_auxInstructions M _).mpr htr,
      ⟨⟨⟨hop, (surfMatches_surfRegs_iff x u _).mpr ⟨hq, rfl, rfl, rfl⟩⟩, hfit⟩, heq⟩⟩

private theorem staySurfBool_surfID_iff (M : AuxPDA k Bool StackSym State') {n s : ℕ}
    (x : BitString n) (u v : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s) :
    staySurfBool M n s (surfID u) (surfID v) ((List.ofFn x).getD (u.inputPos.val - 1) false) =
        true ↔
      M.BoundedStayStep u v := by
  rw [boundedStayStep_iff]
  simp only [staySurfBool, validSurface_surfID_ofFn, readSurfReg_surfID_ofFn, Bool.true_and,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  refine or_congr ?_ (surfStepAnyBool_surfID_iff M x u v .stay u.topSym)
  exact and_congr optStateCode_injective.eq_iff surfID_injective.eq_iff

private theorem pushPopSurfBool_surfID_iff (M : AuxPDA k Bool StackSym State') {n s : ℕ}
    (x : BitString n) (u u' v' v : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s) :
    pushPopSurfBool M n s (surfID u) (surfID u') (surfID v') (surfID v)
        ((List.ofFn x).getD (u.inputPos.val - 1) false)
        ((List.ofFn x).getD (v'.inputPos.val - 1) false) = true ↔
      M.BoundedPushPopStep u u' v' v := by
  simp only [pushPopSurfBool, List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and,
    Bool.and_eq_true, BoundedPushPopStep]
  refine exists_congr fun γ => and_congr ?_ ?_
  · rw [boundedPushStep_iff]
    simpa only [pushSurfBool, validSurface_surfID_ofFn, readSurfReg_surfID_ofFn, Bool.true_and]
      using surfStepAnyBool_surfID_iff M x u u' (.push γ) (some γ)
  · rw [boundedPopStep_iff]
    have htopU : readSurfReg (k := k)
        (surfRadix (Fintype.card State') (Fintype.card StackSym) n s)
        (surfID u) .topSym = optStackCode u.topSym := congrFun (readSurfReg_surfID_ofFn x u) .topSym
    simp only [popSurfBool, validSurface_surfID_ofFn, readSurfReg_surfID_ofFn, htopU, surfRegs,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, optStackCode_injective.eq_iff]
    refine and_congr_right fun hvTop => ?_
    simpa only [hvTop] using surfStepAnyBool_surfID_iff M x v' v .pop u.topSym

/-- Query index of a packed surface ID: `inputPos - 1`. -/
noncomputable def surfQueryIdx (n s u : ℕ) : ℕ :=
  readSurfReg (k := k) (surfRadix (Fintype.card State') (Fintype.card StackSym) n s) u .inputPos - 1

private theorem surfQueryIdx_surfID {n s : ℕ} (x : BitString n)
    (b : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s) :
    surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s (surfID b) =
      b.inputPos.val - 1 := by
  have h := readSurfReg_surfID b .inputPos
  rw [List.length_ofFn] at h
  exact congrArg (· - 1) h

private theorem surfID_lt_ofFn {n s : ℕ} (x : BitString n)
    (b : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s) :
    surfID b < surfBound k (Fintype.card State') (Fintype.card StackSym) n s := by
  have h := surfID_lt b
  rwa [List.length_ofFn] at h

private theorem acceptSurfBool_surfID_ofFn_iff {n s : ℕ} (x : BitString n)
    (b : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s) :
    acceptSurfBool (k := k) (StackSym := StackSym) (State' := State') n s (surfID b) = true ↔
      b.IsAcceptingEmpty := by
  have h := acceptSurfBool_surfID_iff b
  rwa [List.length_ofFn] at h


private abbrev PackedRealTree (M : AuxPDA k Bool StackSym State') {n s : ℕ} (x : BitString n)
    (u v : Fin (surfBound k (Fintype.card State') (Fintype.card StackSym) n s)) :=
  RealTree
    (fun a b => staySurfBool M n s a.val b.val
      ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s
        a.val) false) = true)
    (fun a a' b' b => pushPopSurfBool M n s a.val a'.val b'.val b.val
      ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s
        a.val) false)
      ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := State') n s
        b'.val) false) = true) u v

private abbrev BoundedRealTree (M : AuxPDA k Bool StackSym State') {n s : ℕ} (x : BitString n)
    (u v : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s) :=
  RealTree (M.BoundedStayStep (input := List.ofFn x) (s := s))
    (M.BoundedPushPopStep (input := List.ofFn x) (s := s)) u v

/-- Transfer a `RealTree` on packed valid surface IDs back to `BoundedSurfaceCfg`. -/
private theorem realTree_of_packed {M : AuxPDA k Bool StackSym State'} {n s : ℕ} (x : BitString n) :
    ∀ {u v : Fin (surfBound k (Fintype.card State') (Fintype.card StackSym) n s)},
      PackedRealTree M x u v →
      ∀ (bu : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s),
        surfID bu = u.val →
        ∃ bv : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s,
          surfID bv = v.val ∧ Nonempty (BoundedRealTree M x bu bv) := by
  have hlen : (List.ofFn x).length = n := List.length_ofFn
  intro u v T
  induction T with
  | refl u => exact fun bu hbu => ⟨bu, hbu, ⟨.refl bu⟩⟩
  | @stay u v h =>
    intro bu hbu
    obtain ⟨⟨_, hv⟩, _⟩ := by simpa only [staySurfBool, Bool.and_eq_true] using h
    obtain ⟨bv, hbv⟩ := exists_surfID_of_validSurface (input := List.ofFn x)
      (by simpa only [hlen] using hv)
    rw [← hbu, ← hbv, surfQueryIdx_surfID x bu, staySurfBool_surfID_iff] at h
    exact ⟨bv, hbv, ⟨.stay h⟩⟩
  | @pushPop u u' v' v h sub ih =>
    intro bu hbu
    simp only [pushPopSurfBool, List.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨γ, -, hpush, hpop⟩ := h
    obtain ⟨⟨_, hu'V⟩, _⟩ := by simpa only [pushSurfBool, Bool.and_eq_true] using hpush
    obtain ⟨⟨⟨hv'V, hvV⟩, _⟩, _⟩ := by simpa only [popSurfBool, Bool.and_eq_true] using hpop
    obtain ⟨bu', hbu'⟩ := exists_surfID_of_validSurface (input := List.ofFn x)
      (by simpa only [hlen] using hu'V)
    obtain ⟨bv', hbv'⟩ := exists_surfID_of_validSurface (input := List.ofFn x)
      (by simpa only [hlen] using hv'V)
    obtain ⟨bv, hbv⟩ := exists_surfID_of_validSurface (input := List.ofFn x)
      (by simpa only [hlen] using hvV)
    obtain ⟨bv'', hbv'', ⟨Tsub⟩⟩ := ih bu' hbu'
    obtain rfl := surfID_injective (hbv''.trans hbv'.symm)
    refine ⟨bv, hbv, ⟨.pushPop ((pushPopSurfBool_surfID_iff M x ..).mp ?_) Tsub⟩⟩
    simp only [pushPopSurfBool, List.any_eq_true, Finset.mem_toList, Finset.mem_univ, true_and,
      Bool.and_eq_true]
    exact ⟨γ, by rwa [← hbu, ← hbu', surfQueryIdx_surfID x bu] at hpush,
      by rwa [← hbv'', ← hbv, ← hbu, surfQueryIdx_surfID x bv''] at hpop⟩
  | trans _ _ ihl ihr =>
    intro bu hbu
    obtain ⟨bw, hbw, ⟨Tl⟩⟩ := ihl bu hbu
    obtain ⟨bv, hbv, ⟨Tr⟩⟩ := ihr bw hbw
    exact ⟨bv, hbv, ⟨.trans Tl Tr⟩⟩

/-- Transfer a `RealTree` on `BoundedSurfaceCfg` forward to packed valid surface IDs, preserving
its exact tree size. -/
private noncomputable def realTree_to_packed {M : AuxPDA k Bool StackSym State'} {n s : ℕ}
    (x : BitString n) :
    {u v : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s} →
      BoundedRealTree M x u v →
      PackedRealTree M x ⟨surfID u, surfID_lt_ofFn x u⟩ ⟨surfID v, surfID_lt_ofFn x v⟩
  | _, _, .refl _ => .refl _
  | u, _, .stay h => .stay (by
      rw [surfQueryIdx_surfID x u, staySurfBool_surfID_iff]
      exact h)
  | u, _, .pushPop (v' := v') h sub => .pushPop (by
      rw [surfQueryIdx_surfID x u, surfQueryIdx_surfID x v', pushPopSurfBool_surfID_iff]
      exact h) (realTree_to_packed x sub)
  | _, _, .trans l r => .trans (realTree_to_packed x l) (realTree_to_packed x r)

private theorem realTree_to_packed_size {M : AuxPDA k Bool StackSym State'} {n s : ℕ}
    (x : BitString n) {u v : BoundedSurfaceCfg k StackSym State' (List.ofFn x) s}
    (T : BoundedRealTree M x u v) : (realTree_to_packed x T).size = T.size := by
  induction T with
  | refl | stay => rfl
  | pushPop _ _ ih => exact congrArg (1 + ·) ih
  | trans _ _ ihl ihr => exact congrArg₂ (fun a b => 1 + a + b) ihl ihr

end WithMachine

/-! ### Linear-workspace certificates and polynomial bounds for packed `AuxPDA` surfaces -/

section SurfaceSpace

variable {α : Type} {encIn : α ↪ List Bool} {Bs : α → ℕ}

private theorem all_inSpace {ι : Type} (l : List ι) {f : ι → α → Bool}
    (hf : ∀ i, ComputableInSpaceWithOutput (f i) encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun a => (l.map fun i => f i a).all id) encIn encBool Bs := by
  induction l with
  | nil => exact budget_const true
  | cons i l ih => exact budget_boolAnd (hf i) ih

private theorem any_inSpace {ι : Type} (l : List ι) {f : ι → α → Bool}
    (hf : ∀ i, ComputableInSpaceWithOutput (f i) encIn encBool Bs) :
    ComputableInSpaceWithOutput (fun a => l.any fun i => f i a) encIn encBool Bs := by
  induction l with
  | nil => exact budget_const false
  | cons i l ih => exact budget_boolOr (hf i) ih

private theorem log2_add_one_eq_ite_size (n : ℕ) :
    Nat.log2 n + 1 = if n = 0 then 1 else Nat.size n := by
  rw [Nat.log2_eq_size_sub_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpos : 1 ≤ Nat.size n := Nat.size_pos.mpr hn
    simp only [hn.ne', ↓reduceIte]
    omega

theorem log2_add_one_inSpace {n : α → ℕ} (hn : ComputableInSpaceWithOutput n encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun a => Nat.log2 (n a) + 1) encIn encNat Bs := by
  simp only [log2_add_one_eq_ite_size]
  space

private theorem windowWidth_inSpace (c : ℕ) {n : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun a => 2 * (c * (Nat.log2 (n a) + 1)) + 1) encIn encNat Bs := by
  have := log2_add_one_inSpace hn
  space

private theorem pow3_le_window_inSpace {n e : α → ℕ} (c : ℕ)
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (he : ComputableInSpaceWithOutput e encIn encNat Bs)
    (hle : ∀ a, e a ≤ 2 * (c * (Nat.log2 (n a) + 1)) + 1) :
    ComputableInSpaceWithOutput (fun a => 3 ^ e a) encIn encNat Bs := by
  refine budget_natPow_constBase 3 he ?_
  obtain ⟨K, hK⟩ := hn.length_le
  refine ⟨(2 * c + 1) * K + 2 * c + 2, fun a => ?_⟩
  have hnLen : (encNat (n a)).length ≤ K * Bs a + K := hK a
  have hlogLe : Nat.log2 (n a) + 1 ≤ (encNat (n a)).length + 1 := by
    rw [log2_add_one_eq_ite_size, length_encNat_eq_size]
    split_ifs <;> omega
  have h1 := Nat.mul_le_mul_left (2 * c) (hlogLe.trans (Nat.add_le_add_right hnLen 1))
  rw [Nat.mul_assoc 2 c (Nat.log2 (n a) + 1)] at h1
  have h2 : 2 * c * (K * Bs a + K + 1) + 1 ≤
      ((2 * c + 1) * K + 2 * c + 2) * Bs a + ((2 * c + 1) * K + 2 * c + 2) := by
    have hmul : 2 * c * (K * Bs a + K + 1) = 2 * c * K * Bs a + 2 * c * K + 2 * c := by ring
    have hrhs : ((2 * c + 1) * K + 2 * c + 2) * Bs a + ((2 * c + 1) * K + 2 * c + 2) =
        2 * c * K * Bs a + (K + 2 * c + 2) * Bs a + (2 * c * K + K + 2 * c + 2) := by ring
    omega
  have := hle a
  rw [Nat.mul_add, Nat.mul_one]
  omega

private theorem surfRadix_inSpace (mState' mStack c : ℕ) {n : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun a => surfRadix mState' mStack (n a) (c * (Nat.log2 (n a) + 1)))
      encIn encNat Bs := by
  have := pow3_le_window_inSpace c hn (windowWidth_inSpace c hn) fun _ => le_rfl
  space [surfRadix]

theorem surfBound_inSpace (k mState' mStack c : ℕ) {n : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun a => surfBound k mState' mStack (n a) (c * (Nat.log2 (n a) + 1)))
      encIn encNat Bs :=
  budget_natPow (surfRadix_inSpace mState' mStack c hn) (Fintype.card (SurfReg k))

private theorem setTernaryDigit_inSpace (c : ℕ) {n T p : α → ℕ} (v : ℕ)
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hT : ComputableInSpaceWithOutput T encIn encNat Bs)
    (hp : ComputableInSpaceWithOutput p encIn encNat Bs)
    (hle : ∀ a, p a ≤ 2 * (c * (Nat.log2 (n a) + 1)) + 1) :
    ComputableInSpaceWithOutput (fun a => setTernaryDigit (T a) (p a) v) encIn encNat Bs := by
  have := pow3_le_window_inSpace c hn hp hle
  space [setTernaryDigit]

variable {k : ℕ} {StackSym State' : Type} [Fintype StackSym] [Fintype State']

@[local fun_prop]
private theorem readSurfReg_inSpace {B u : α → ℕ}
    (hB : ComputableInSpaceWithOutput B encIn encNat Bs)
    (hu : ComputableInSpaceWithOutput u encIn encNat Bs) (reg : SurfReg k) :
    ComputableInSpaceWithOutput (fun a => readSurfReg (k := k) (B a) (u a) reg) encIn encNat Bs :=
  budget_comp_linear (component_inSpace reg) (budget_prod hB hu)

private theorem validSurface_inSpace (c : ℕ) {n u : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hu : ComputableInSpaceWithOutput u encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun a => validSurface (k := k) (StackSym := StackSym) (State' := State')
        (n a) (c * (Nat.log2 (n a) + 1)) (u a))
      encIn encBool Bs := by
  have hB := surfRadix_inSpace (Fintype.card State') (Fintype.card StackSym) c hn
  have hW := windowWidth_inSpace c hn
  have hP3 := pow3_le_window_inSpace c hn hW fun _ => le_rfl
  have hr := readSurfReg_inSpace (k := k) hB hu
  have := surfBound_inSpace k (Fintype.card State') (Fintype.card StackSym) c hn
  have hwork := all_inSpace (List.ofFn fun i : Fin k => i) fun i =>
    budget_boolAnd (budget_natLt (hr (.workPos i)) hW) (budget_natLt (hr (.workTape i)) hP3)
  simp only [List.map_ofFn, Function.comp_def] at hwork
  space [validSurface]

private theorem surfMatches_inSpace (c : ℕ) {n : α → ℕ} {r : α → SurfReg k → ℕ} (bIn : Bool)
    (t : AuxInstruction k StackSym State')
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hr : ∀ reg, ComputableInSpaceWithOutput (fun a => r a reg) encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun a => surfMatches (n a) (c * (Nat.log2 (n a) + 1)) (r a) bIn t)
      encIn encBool Bs := by
  have hW := windowWidth_inSpace c hn
  have := hr .state
  have := hr .inputPos
  have := hr .topSym
  have hwork := all_inSpace (List.ofFn fun i : Fin k => i)
    (f := fun i a => decide (readWorkHeadCode (c * (Nat.log2 (n a) + 1)) (r a) i =
      symbolCode (t.work i))) fun i => by
    have := hr (.workTape i)
    have := pow3_le_window_inSpace c hn (budget_natMin (hr (.workPos i)) hW)
      fun _ => Nat.min_le_right _ _
    space [readWorkHeadCode]
  simp only [List.map_ofFn, Function.comp_def] at hwork
  space [surfMatches, inputSymbol]

omit [Fintype StackSym] [Fintype State'] in
private theorem actionFitsWindow_inSpace (c : ℕ) {n : α → ℕ} {r : α → SurfReg k → ℕ}
    (act : Turing.Action k Bool State')
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hr : ∀ reg, ComputableInSpaceWithOutput (fun a => r a reg) encIn encNat Bs) :
    ComputableInSpaceWithOutput (fun a => actionFitsWindow (c * (Nat.log2 (n a) + 1)) (r a) act)
      encIn encBool Bs := by
  have := log2_add_one_inSpace hn
  have hall := all_inSpace (encIn := encIn) (Bs := Bs) (List.ofFn fun i : Fin k => i)
    (f := fun i a => workMoveFits (c * (Nat.log2 (n a) + 1)) (r a (.workPos i))
      (act.workTapes i).2) fun i => by
    have := hr (.workPos i)
    cases (act.workTapes i).2 <;> space [workMoveFits]
  simp only [List.map_ofFn, Function.comp_def] at hall
  simpa only [actionFitsWindow] using hall

private theorem nextSurfRegs_inSpace (c : ℕ) {n newTop : α → ℕ} {r : α → SurfReg k → ℕ}
    (act : Turing.Action k Bool State')
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hr : ∀ reg, ComputableInSpaceWithOutput (fun a => r a reg) encIn encNat Bs)
    (htop : ComputableInSpaceWithOutput newTop encIn encNat Bs) (reg : SurfReg k) :
    ComputableInSpaceWithOutput
      (fun a => nextSurfRegs (n a) (c * (Nat.log2 (n a) + 1)) (r a) act (newTop a) reg)
      encIn encNat Bs := by
  cases reg with
  | inputPos =>
    have := hr .inputPos
    cases h : act.inputTape <;> simp only [nextSurfRegs, h, inputMove, Nat.min_def] <;> space
  | state | topSym => space [nextSurfRegs]
  | output =>
    have := hr .output
    cases h : act.output <;> simp only [nextSurfRegs, h, outputStep] <;> space
  | workPos i =>
    have := hr (.workPos i)
    cases h : (act.workTapes i).2 <;> simp only [nextSurfRegs, h, workMovePos] <;> space
  | workTape i =>
    cases hw : (act.workTapes i).1 with
    | none => simpa only [nextSurfRegs, hw] using hr (.workTape i)
    | some sym =>
      simpa only [nextSurfRegs, hw] using
        setTernaryDigit_inSpace c (symbolCode sym) hn (hr (.workTape i))
          (budget_natMin (hr (.workPos i)) (windowWidth_inSpace c hn)) fun _ => Nat.min_le_right _ _

private theorem surfStepAnyBool_inSpace (M : AuxPDA k Bool StackSym State') (c : ℕ) (bIn : Bool)
    (op : StackOp StackSym) {n target topCode : α → ℕ} {r : α → SurfReg k → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (htarget : ComputableInSpaceWithOutput target encIn encNat Bs)
    (hr : ∀ reg, ComputableInSpaceWithOutput (fun a => r a reg) encIn encNat Bs)
    (htop : ComputableInSpaceWithOutput topCode encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun a => surfStepAnyBool M (n a) (c * (Nat.log2 (n a) + 1)) (r a) op (target a)
        (topCode a) bIn)
      encIn encBool Bs := by
  classical
  have hB := surfRadix_inSpace (Fintype.card State') (Fintype.card StackSym) c hn
  refine any_inSpace (auxInstructions M) fun t => by
    have := surfMatches_inSpace c bIn t hn hr
    have := actionFitsWindow_inSpace c t.act.tape hn hr
    have := pack_inSpace hB (nextSurfRegs_inSpace c t.act.tape hn hr htop)
    space

theorem staySurfBool_inSpace (M : AuxPDA k Bool StackSym State') (c : ℕ) (bIn : Bool)
    {n u v : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hu : ComputableInSpaceWithOutput u encIn encNat Bs)
    (hv : ComputableInSpaceWithOutput v encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun a => staySurfBool M (n a) (c * (Nat.log2 (n a) + 1)) (u a) (v a) bIn)
      encIn encBool Bs := by
  have hB := surfRadix_inSpace (Fintype.card State') (Fintype.card StackSym) c hn
  have hr := readSurfReg_inSpace (k := k) hB hu
  have := validSurface_inSpace (k := k) (StackSym := StackSym) (State' := State') c hn hu
  have := validSurface_inSpace (k := k) (StackSym := StackSym) (State' := State') c hn hv
  have := surfStepAnyBool_inSpace M c bIn .stay hn hv hr (hr .topSym)
  space [staySurfBool]

theorem pushPopSurfBool_inSpace (M : AuxPDA k Bool StackSym State') (c : ℕ) (b1 b2 : Bool)
    {n u u' v' v : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hu : ComputableInSpaceWithOutput u encIn encNat Bs)
    (hu' : ComputableInSpaceWithOutput u' encIn encNat Bs)
    (hv' : ComputableInSpaceWithOutput v' encIn encNat Bs)
    (hv : ComputableInSpaceWithOutput v encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun a => pushPopSurfBool M (n a) (c * (Nat.log2 (n a) + 1)) (u a) (u' a) (v' a) (v a) b1 b2)
      encIn encBool Bs := by
  have hB := surfRadix_inSpace (Fintype.card State') (Fintype.card StackSym) c hn
  have hru := readSurfReg_inSpace (k := k) hB hu
  have hrv' := readSurfReg_inSpace (k := k) hB hv'
  have := validSurface_inSpace (k := k) (StackSym := StackSym) (State' := State') c hn hu
  have := validSurface_inSpace (k := k) (StackSym := StackSym) (State' := State') c hn hu'
  have := validSurface_inSpace (k := k) (StackSym := StackSym) (State' := State') c hn hv'
  have := validSurface_inSpace (k := k) (StackSym := StackSym) (State' := State') c hn hv
  refine any_inSpace (Finset.univ.toList : List StackSym) fun γ => by
    have := surfStepAnyBool_inSpace M c b1 (.push γ) hn hu' hru
      (budget_const (optStackCode (some γ)))
    have := surfStepAnyBool_inSpace M c b2 .pop hn hv hrv' (hru .topSym)
    space [pushSurfBool, popSurfBool]

theorem acceptSurfBool_inSpace (c : ℕ) {n v : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hv : ComputableInSpaceWithOutput v encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun a => acceptSurfBool (k := k) (StackSym := StackSym) (State' := State')
        (n a) (c * (Nat.log2 (n a) + 1)) (v a))
      encIn encBool Bs := by
  have := surfRadix_inSpace (Fintype.card State') (Fintype.card StackSym) c hn
  have := validSurface_inSpace (k := k) (StackSym := StackSym) (State' := State') c hn hv
  space [acceptSurfBool]

theorem startSurfID_inSpace (M : AuxPDA k Bool StackSym State') (c : ℕ) {n : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun a => startSurfID M (n a) (c * (Nat.log2 (n a) + 1)))
      encIn encNat Bs := by
  have hB := surfRadix_inSpace (Fintype.card State') (Fintype.card StackSym) c hn
  have := log2_add_one_inSpace hn
  exact pack_inSpace hB fun reg => by cases reg <;> space

theorem surfQueryIdx_inSpace (c : ℕ) {n u : α → ℕ}
    (hn : ComputableInSpaceWithOutput n encIn encNat Bs)
    (hu : ComputableInSpaceWithOutput u encIn encNat Bs) :
    ComputableInSpaceWithOutput
      (fun a => surfQueryIdx (k := k) (StackSym := StackSym) (State' := State')
        (n a) (c * (Nat.log2 (n a) + 1)) (u a))
      encIn encNat Bs := by
  have := surfRadix_inSpace (Fintype.card State') (Fintype.card StackSym) c hn
  space [surfQueryIdx]

end SurfaceSpace

/-! ### Polynomial size and logarithmic / polylogarithmic depth bounds -/

private theorem polynomiallyBounded_pow3_log (c : ℕ) :
    PolynomiallyBounded fun n => 3 ^ (2 * (c * (Nat.log2 n + 1)) + 1) := by
  have hdom : PolynomiallyBounded fun n => 3 * (4 * (n + 1) ^ 2) ^ (2 * c) := by fun_prop
  refine hdom.mono_of_le fun n => ?_
  have h2 := Nat.two_pow_log2_succ_le n
  calc 3 ^ (2 * (c * (Nat.log2 n + 1)) + 1)
      = 3 * (3 ^ (Nat.log2 n + 1)) ^ (2 * c) := by
          rw [pow_succ', ← pow_mul, show (Nat.log2 n + 1) * (2 * c) = 2 * (c * (Nat.log2 n + 1)) by
            ring]
    _ ≤ 3 * (4 ^ (Nat.log2 n + 1)) ^ (2 * c) :=
          Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide) _) _)
    _ = 3 * ((2 ^ (Nat.log2 n + 1)) ^ 2) ^ (2 * c) := by
          have h4 : 4 ^ (Nat.log2 n + 1) = (2 ^ (Nat.log2 n + 1)) ^ 2 := by
            rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, Nat.mul_comm, pow_mul]
          rw [h4]
    _ ≤ 3 * ((2 * (n + 1)) ^ 2) ^ (2 * c) :=
          Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.pow_le_pow_left h2 2) _)
    _ = 3 * (4 * (n + 1) ^ 2) ^ (2 * c) := by ring

theorem polynomiallyBounded_surfBound (k mState' mStack c : ℕ) :
    PolynomiallyBounded fun n => surfBound k mState' mStack n (c * (Nat.log2 n + 1)) := by
  have h3 := polynomiallyBounded_pow3_log c
  have hB : PolynomiallyBounded fun n => surfRadix mState' mStack n (c * (Nat.log2 n + 1)) := by
    unfold surfRadix
    fun_prop
  exact hB.pow (Fintype.card (SurfReg k))

private theorem mul_pow_lt_two_pow_log {A B D : ℕ} (hA : A < 2 ^ B) (n : ℕ) :
    A * (n + 1) ^ D < 2 ^ (B + D * (Nat.log 2 n + 1)) := by
  have hpow : (n + 1) ^ D ≤ 2 ^ (D * (Nat.log 2 n + 1)) :=
    (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self one_lt_two n) D).trans_eq
      (by rw [← pow_mul, Nat.mul_comm])
  exact (Nat.mul_lt_mul_of_lt_of_le hA hpow (Nat.two_pow_pos _)).trans_eq (pow_add ..).symm

theorem rounds_le_mul_log (At Dt : ℕ) :
    ∃ K : ℕ, ∀ n,
      roundsForSize (4 * (At * (n + 1) ^ Dt) + 3) ≤ K * (Nat.log 2 n + 1) := by
  let B := Nat.log2 (4 * At + 3) + 1
  refine ⟨6 * (B + Dt + 2), fun n => ?_⟩
  set L := Nat.log 2 n + 1
  have h4t : 4 * (At * (n + 1) ^ Dt) + 3 < 2 ^ (B + Dt * L) :=
    ((Nat.add_le_add_left (Nat.le_mul_of_pos_right 3 (Nat.one_le_pow Dt (n + 1) (Nat.succ_pos n)))
      _).trans_eq (by ring)).trans_lt (mul_pow_lt_two_pow_log Nat.lt_log2_self n)
  have hlog : Nat.log2 (4 * (At * (n + 1) ^ Dt) + 3) ≤ B + Dt * L := by
    rw [Nat.log2_eq_log_two]
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) (by
      rw [pow_succ']
      omega))
  have hB : B + 1 ≤ (B + 2) * L := by
    have := Nat.le_mul_of_pos_right (B + 2) (show 1 ≤ L from Nat.succ_pos _)
    omega
  have hsum : B + Dt * L + 1 ≤ (B + Dt + 2) * L := by
    rw [show (B + Dt + 2) * L = (B + 2) * L + Dt * L by ring]
    omega
  exact (Nat.mul_le_mul_left 6 (Nat.add_le_add_right hlog 1)).trans
    (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 6 hsum)

theorem size_poly_le_mul_log {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ K : ℕ, ∀ n, Nat.size (f n) ≤ K * (Nat.log 2 n + 1) := by
  obtain ⟨A, D, hAD⟩ := polynomiallyBounded_iff_le.mp hf
  let B := Nat.size (A + 1)
  refine ⟨B + D + 1, fun n => ?_⟩
  set L := Nat.log 2 n + 1
  have hsize : Nat.size (f n) ≤ B + D * L := Nat.size_le.mpr
    ((hAD n).trans_lt (mul_pow_lt_two_pow_log
      ((Nat.lt_succ_self A).trans (Nat.lt_size_self (A + 1))) n))
  have hB : B ≤ B * L := Nat.le_mul_of_pos_right B (Nat.succ_pos _)
  rw [Nat.add_mul, Nat.add_mul]
  omega

end AuxPDASurfaceRadix

private theorem boundedRealTree_of_packed {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (M : AuxPDA k Bool StackSym State) {n s : ℕ} (x : BitString n)
    {v : Fin (surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n s)}
    (hacc : acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State) n s v.val =
      true)
    (T : PackedRealTree M.withEmptyStackHalt x
      ⟨startSurfID M.withEmptyStackHalt n s, startSurfID_lt M.withEmptyStackHalt n s⟩ v) :
    ∃ bv : BoundedSurfaceCfg k StackSym (Option State) (List.ofFn x) s,
      bv.IsAcceptingEmpty ∧
      Nonempty (BoundedRealTree M.withEmptyStackHalt x
        (initBoundedSurface M.withEmptyStackHalt (List.ofFn x) s) bv) := by
  obtain ⟨bv, hbv, ⟨Tsurf⟩⟩ := realTree_of_packed x T
    (initBoundedSurface M.withEmptyStackHalt (List.ofFn x) s)
    (by rw [surfID_initBoundedSurface, List.length_ofFn])
  exact ⟨bv, (acceptSurfBool_surfID_ofFn_iff x bv).mp (hbv.symm ▸ hacc), ⟨Tsurf⟩⟩

private theorem packedRealTree_of_bounded {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (M : AuxPDA k Bool StackSym State) {n s : ℕ} (x : BitString n)
    {bv : BoundedSurfaceCfg k StackSym (Option State) (List.ofFn x) s}
    (hbvAcc : bv.IsAcceptingEmpty)
    (T : BoundedRealTree M.withEmptyStackHalt x
      (initBoundedSurface M.withEmptyStackHalt (List.ofFn x) s) bv) :
    ∃ (v : Fin (surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n s))
      (Tp : PackedRealTree M.withEmptyStackHalt x
        ⟨startSurfID M.withEmptyStackHalt n s, startSurfID_lt M.withEmptyStackHalt n s⟩ v),
      acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State) n s v.val = true ∧
      Tp.size = T.size := by
  suffices ∀ (st : Fin (surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n s)),
      (⟨surfID (initBoundedSurface M.withEmptyStackHalt (List.ofFn x) s),
        surfID_lt_ofFn x (initBoundedSurface M.withEmptyStackHalt (List.ofFn x) s)⟩ : Fin _) = st →
      ∃ (v : Fin _) (Tp : PackedRealTree M.withEmptyStackHalt x st v),
        acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State) n s v.val = true ∧
        Tp.size = T.size by
    exact this _ (Fin.ext (by simp only [surfID_initBoundedSurface, List.length_ofFn]))
  rintro _ rfl
  exact ⟨⟨surfID bv, surfID_lt_ofFn x bv⟩, realTree_to_packed x T,
    (acceptSurfBool_surfID_ofFn_iff x bv).mpr hbvAcc, realTree_to_packed_size x T⟩

theorem auxPDA_balancedCircuit_iff {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (M : AuxPDA k Bool StackSym State) {n s t : ℕ} (x : BitString n)
    (hs : M.RunsInSpace (List.ofFn x) s) (ht : M.RunsInTime (List.ofFn x) t) :
    let M' := M.withEmptyStackHalt
    let S := surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n s
    let R := roundsForSize (4 * t + 3)
    (balancedCircuit
      (⟨startSurfID M' n s, startSurfID_lt M' n s⟩ : Fin S)
      (fun v => acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State) n s v.val =
        true)
      (fun a b => staySurfBool M' n s a.val b.val
        ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          n s a.val) false) = true)
      (fun a a' b' b => pushPopSurfBool M' n s a.val a'.val b'.val b.val
        ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          n s a.val) false)
        ((List.ofFn x).getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          n s b'.val) false) = true)
      R).Eval .output ↔ M.Accepts (List.ofFn x) := by
  constructor
  · intro hev
    obtain ⟨_, hacc, ⟨T⟩⟩ := balancedCircuit_eval_output_sound hev
    exact (AuxPDACompiler.accepts_iff_exists_boundedRealTree_of_runsInSpace hs).mpr
      (boundedRealTree_of_packed M x hacc T)
  · intro hMacc
    obtain ⟨_, hbvAcc, T, hsz⟩ := (AuxPDACompiler.accepts_iff_exists_boundedRealTree hs ht).mp hMacc
    obtain ⟨_, Tp, hacc, hszEq⟩ := packedRealTree_of_bounded M x hbvAcc T
    exact balancedCircuit_eval_output_complete (sz := 4 * t + 3) le_rfl hacc Tp (hszEq.trans_le hsz)


/-- List-indexed `Fin N` balanced-circuit equivalence for any input word `w : List Bool`. -/
theorem auxPDA_balancedCircuitFin_iff {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (M : AuxPDA k Bool StackSym State) {s t : ℕ} (w : List Bool)
    (hs : M.RunsInSpace w s) (ht : M.RunsInTime w t) :
    let M' := M.withEmptyStackHalt
    let S := surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) w.length s
    let R := roundsForSize (4 * t + 3)
    (balancedCircuitFin
      (⟨startSurfID M' w.length s, startSurfID_lt M' w.length s⟩ : Fin S)
      (fun v => acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State)
        w.length s v.val = true)
      (fun a b => staySurfBool M' w.length s a.val b.val
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          w.length s a.val) false) = true)
      (fun a a' b' b => pushPopSurfBool M' w.length s a.val a'.val b'.val b.val
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          w.length s a.val) false)
        (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
          w.length s b'.val) false) = true)
      R).Eval (balancedOutputGate S R) ↔ M.Accepts w := by
  simpa only [List.ofFn_get, balancedCircuitFin, balancedOutputGate,
    LayeredSemiUnboundedCircuit.reindex_eval_iff] using
    auxPDA_balancedCircuit_iff M w.get
      (by simpa only [List.ofFn_get] using hs) (by simpa only [List.ofFn_get] using ht)

/-- **Unbounded-time packed realizability characterization of `AuxPDA` acceptance**: under work
space `s` (with no time bound), `M` accepts `w` iff there exists an accepting empty-stack packed
surface ID `v < surfBound` and a `RealTree` on packed surface IDs from `startSurfID` to `v`. -/
theorem auxPDA_accepts_iff_exists_packedRealTree {k : ℕ} {StackSym State : Type}
    [Fintype StackSym] [Fintype State]
    (M : AuxPDA k Bool StackSym State) {s : ℕ} (w : List Bool)
    (hs : M.RunsInSpace w s) :
    let M' := M.withEmptyStackHalt
    let S := surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) w.length s
    M.Accepts w ↔
      ∃ v : Fin S,
        acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State)
          w.length s v.val = true ∧
        Nonempty (RealTree
          (fun a b => staySurfBool M' w.length s a.val b.val
            (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
              w.length s a.val) false) = true)
          (fun a a' b' b => pushPopSurfBool M' w.length s a.val a'.val b'.val b.val
            (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
              w.length s a.val) false)
            (w.getD (surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State)
              w.length s b'.val) false) = true)
          ⟨startSurfID M' w.length s, startSurfID_lt M' w.length s⟩ v) := by
  have hs' : M.RunsInSpace (List.ofFn w.get) s := by simpa only [List.ofFn_get] using hs
  have hiff : M.Accepts (List.ofFn w.get) ↔
      ∃ v : Fin (surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) w.length s),
        acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State) w.length s v.val =
          true ∧
        Nonempty (PackedRealTree M.withEmptyStackHalt w.get
          ⟨startSurfID M.withEmptyStackHalt w.length s,
            startSurfID_lt M.withEmptyStackHalt w.length s⟩ v) :=
    (AuxPDACompiler.accepts_iff_exists_boundedRealTree_of_runsInSpace hs').trans
      ⟨fun ⟨_, hbvAcc, ⟨T⟩⟩ =>
          let ⟨v, Tp, hacc, _⟩ := packedRealTree_of_bounded M w.get hbvAcc T
          ⟨v, hacc, ⟨Tp⟩⟩,
        fun ⟨_, hacc, ⟨T⟩⟩ => boundedRealTree_of_packed M w.get hacc T⟩
  simpa only [PackedRealTree, List.ofFn_get] using hiff

/-- Lower bound `n + 2 ≤ surfBound` (at least one radix factor). -/
theorem input_add_two_le_surfBound (k mState' mStack n s : ℕ) :
    n + 2 ≤ surfBound k mState' mStack n s := by
  have hcard : 1 ≤ Fintype.card (SurfReg k) :=
    Fintype.card_pos_iff.mpr ⟨.inputPos⟩
  have hrad : n + 2 ≤ surfRadix mState' mStack n s := by
    unfold surfRadix
    have : 0 < 3 ^ (2 * s + 1) := by positivity
    omega
  exact hrad.trans (Nat.le_self_pow (by omega) _)

end Turing.AuxPDA.SurfaceRadix
