/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.CPrL
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.EulerTour
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.ConfigurationGraph.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.InputAt
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering
import CslibFrontier.Foundations.Data.Nat.Fields
import CslibFrontier.Foundations.Data.Nat.RadixUpdate
import Mathlib.Tactic.Linarith

/-!
# Native catalytic PTM configuration forest and tree-indexed transition matrix

Connects a native `(k + 1)`-tape fair-coin catalytic machine `M : MultiTapePTM (k + 1) Bool State`
to the reversible Euler-tour framework (`LocalCatForest` in `EulerTour.lean`) and exact integer /
`ZMod (2 ^ m)` matrix powering ([KouckyMertzPyneSami2025], arXiv:2504.08444v1):

1. **Mixed-radix clean-configuration codec**: encodes control state, output summary
   (`Turing.OutputSummary`), input head, catalytic head position in `[-1, c]`, and `k` clean work
   tapes on `[-s, s]` into `Fin (ptmWCard k (Fintype.card State) n s c)` using pure integer
   arithmetic directly reusable inside a `CatalyticStepMachine`, reusing `Nat.ofDigits`,
   `Turing.MultiTapeNTM.ConfigurationGraph.{symbolCode,outputStep}`, and
   `Turing.{inputAt,moveInputPosNat}`.
2. **Functional 0-coin forest (`ptmForest`)**: defines the `LocalCatForest` induced by coin `false`
   of `M` (mapping halted configurations to the virtual super-root `(none, τ)`), proves
   forward-reachable containment in `treeFinset τ` (`encodeVertex_mem_treeFinset`), and derives
   pigeonhole halting within `< K` steps on any small tree `|treeFinset τ| < K`.
3. **Bounded-unwind rank oracle and exact tree matrix (`boundedRank`, `ptmTreeMatrix`)**: indexes
   the `(K + 1) × (K + 1)` `{0, 1, 2}`-valued transition matrix by Euler-tour pre-order rank using
   only `≤ 2 * K` backward `tourPrev` steps (restorable globally via `tourNext_iterate_tourPrev`
   even on unreachable rows), giving exact threshold equivalence (`mem_iff_ptmTreeMatrix_threshold`)
   and exact `ZMod (2 ^ bitW)` agreement (`zmod_ptmTreeMatrix_pow_val`).

## Main definitions

* `Cslib.Complexity.CatalyticStep.ptmWCard`, `Cslib.Complexity.CatalyticStep.packW`,
  `Cslib.Complexity.CatalyticStep.encodeCleanCfg`, `Cslib.Complexity.CatalyticStep.encodeVertex`,
  `Cslib.Complexity.CatalyticStep.initCleanCode`: mixed-radix configuration codec.
* `Cslib.Complexity.CatalyticStep.ptmStepCode`, `Cslib.Complexity.CatalyticStep.ptmForest`:
  pure arithmetic step function and induced `LocalCatForest`.
* `Cslib.Complexity.CatalyticStep.boundedRank`, `Cslib.Complexity.CatalyticStep.rankVertex`,
  `Cslib.Complexity.CatalyticStep.ptmStepHitsRank`, `Cslib.Complexity.CatalyticStep.ptmTreeMatrix`,
  `Cslib.Complexity.CatalyticStep.ptmBitWidth`: bounded-unwind rank oracle and augmented tree
  transition matrix.

## Main results

* `Cslib.Complexity.CatalyticStep.encodeVertex_mem_treeFinset`: forward-reachable configurations
  lie inside `treeFinset τ`.
* `Cslib.Complexity.CatalyticStep.boundedRank_eq_some_of_mem`,
  `Cslib.Complexity.CatalyticStep.rankVertex_eq_some_of_tourStep`: bounded-unwind rank correctness.
* `Cslib.Complexity.CatalyticStep.mem_iff_ptmTreeMatrix_threshold`: exact `CPrSPACE` decision via
  `ptmTreeMatrix ^ L` on any small tree `|treeFinset τ| < K`.
* `Cslib.Complexity.CatalyticStep.zmod_ptmTreeMatrix_pow_val`: exact `ZMod (2 ^ ptmBitWidth K)`
  agreement with integer matrix powering.

## References

* [M. Koucký, I. Mertz, E. Pyne, S. Sami, *Collapsing Catalytic Classes*, arXiv:2504.08444v1,
  2025][KouckyMertzPyneSami2025]
-/

public section

namespace Cslib.Complexity.CatalyticStep

open Cslib.Complexity Matrix
open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeMachine
  _root_.Turing.MultiTapeNTM.ConfigurationGraph

/-! ### Base-3 clean-tape and fixed-arity mixed-radix tuple codecs -/

/-- Decode `{0, 1, 2}` to `Option Bool` (inverse of `ConfigurationGraph.symbolCode`). -/
@[expose] def natOptBool : ℕ → Option Bool
  | 0 => none
  | 1 => some false
  | _ => some true

private theorem natOptBool_symbolCode (o : Option Bool) : natOptBool (symbolCode o) = o := by
  rcases o with _ | _ | _ <;> rfl

/-- Number of base-3 clean-tape contents over window `[-s, s]` (`2 * s + 1` cells). -/
@[expose] def pow3Window (s : ℕ) : ℕ :=
  3 ^ (2 * s + 1)

/-- Radix per clean work tape: head position in `[0, 2 * s]` paired with `3 ^ (2 * s + 1)` tape
contents. -/
@[expose] def cleanTapeBase (s : ℕ) : ℕ :=
  (2 * s + 1) * pow3Window s

private theorem pow3Window_pos (s : ℕ) : 0 < pow3Window s :=
  Nat.pow_pos (by decide)

theorem cleanTapeBase_pos (s : ℕ) : 0 < cleanTapeBase s :=
  Nat.mul_pos (Nat.succ_pos _) (pow3Window_pos s)

private theorem two_mul_add_one_le_size_pow3Window (s : ℕ) : 2 * s + 1 < (pow3Window s).size := by
  have h1 : 2 ^ (2 * s + 1) ≤ pow3Window s := Nat.pow_le_pow_left (by decide) _
  have h2 : 2 ^ (2 * s + 1) < 2 ^ (pow3Window s).size :=
    lt_of_le_of_lt h1 (Nat.lt_size_self _)
  exact (Nat.pow_lt_pow_iff_right (by decide)).mp h2

/-- Pack `(pos, content)` of one clean tape into `Fin (cleanTapeBase s)`. -/
@[expose] def packCleanTape (s pos content : ℕ) : ℕ :=
  pos + (2 * s + 1) * content

/-- Unpack clean head position in `0 .. 2 * s`. -/
@[expose] def unpackCleanPos (s code : ℕ) : ℕ :=
  code % (2 * s + 1)

/-- Unpack base-3 tape contents. -/
@[expose] def unpackCleanContent (s code : ℕ) : ℕ :=
  code / (2 * s + 1)

theorem packCleanTape_lt {s pos content : ℕ} (hp : pos < 2 * s + 1) (hc : content < pow3Window s) :
    packCleanTape s pos content < cleanTapeBase s := by
  unfold packCleanTape cleanTapeBase
  nlinarith

private theorem unpackCleanPos_pack {s pos content : ℕ} (hp : pos < 2 * s + 1) :
    unpackCleanPos s (packCleanTape s pos content) = pos :=
  Nat.add_mul_mod_of_lt content hp

private theorem unpackCleanContent_pack {s pos content : ℕ} (hp : pos < 2 * s + 1) :
    unpackCleanContent s (packCleanTape s pos content) = content :=
  Nat.add_mul_div_left_of_lt content hp

/-- Read base-3 digit at position `pos` from `content`. -/
@[expose] def readCleanDigit (content pos : ℕ) : ℕ :=
  (content / 3 ^ pos) % 3

/-- Update base-3 digit at position `pos` of `content` to `newDig` (using `3 ^ pos`). -/
@[expose] def writeCleanDigit (content pos newDig : ℕ) : ℕ :=
  content + newDig * 3 ^ pos - ((content / 3 ^ pos) % 3) * 3 ^ pos

/-- Encode tape contents `t : ℤ → Option Bool` on window `[-s, s]` into a base-3 integer. -/
private def encodeTapeContent (s : ℕ) (t : ℤ → Option Bool) : ℕ :=
  Nat.ofDigits 3 (List.ofFn fun j : Fin (2 * s + 1) => symbolCode (t ((j.val : ℤ) - s)))

private theorem encodeTapeContent_lt (s : ℕ) (t : ℤ → Option Bool) :
    encodeTapeContent s t < pow3Window s :=
  Nat.ofDigits_ofFn_lt _ fun _ => symbolCode_lt _

private theorem readCleanDigit_encodeTapeContent (s : ℕ) (t : ℤ → Option Bool) {p : ℕ}
    (hp : p < 2 * s + 1) :
    readCleanDigit (encodeTapeContent s t) p = symbolCode (t ((p : ℤ) - s)) :=
  Nat.ofDigits_ofFn_div_mod _ (fun _ => symbolCode_lt _) ⟨p, hp⟩

private theorem writeCleanDigit_encodeTapeContent (s : ℕ) (t : ℤ → Option Bool) {p : ℕ}
    (hp : p < 2 * s + 1) (sym : Option Bool) :
    writeCleanDigit (encodeTapeContent s t) p (symbolCode sym) =
      encodeTapeContent s (Function.update t ((p : ℤ) - s) sym) := by
  let f : Fin (2 * s + 1) → Fin 3 := fun j => ⟨symbolCode (t ((j.val : ℤ) - s)), symbolCode_lt _⟩
  have hf : (finFunctionFinEquiv f).val = encodeTapeContent s t := by
    rw [finFunctionFinEquiv_apply, encodeTapeContent, Nat.ofDigits_ofFn_eq_sum]
  have hupd : finFunctionFinEquiv (Function.update f ⟨p, hp⟩ ⟨symbolCode sym, symbolCode_lt _⟩) =
      finFunctionFinEquiv (fun j : Fin (2 * s + 1) =>
        ⟨symbolCode (Function.update t ((p : ℤ) - s) sym ((j.val : ℤ) - s)), symbolCode_lt _⟩) := by
    congr 1
    funext j
    by_cases hj : j = ⟨p, hp⟩
    · subst hj
      simp
    · have hne : ((j.val : ℤ) - s) ≠ ((p : ℤ) - s) :=
        fun h => hj (Fin.ext (Int.ofNat.inj (sub_left_inj.mp h)))
      simp [f, hj, hne]
  have hadd := Nat.finFunctionFinEquiv_update_add f ⟨p, hp⟩ ⟨symbolCode sym, symbolCode_lt _⟩
  rw [hf, hupd, finFunctionFinEquiv_apply, ← Nat.ofDigits_ofFn_eq_sum] at hadd
  unfold writeCleanDigit
  rw [show (encodeTapeContent s t / 3 ^ p) % 3 = symbolCode (t ((p : ℤ) - s)) from
    readCleanDigit_encodeTapeContent s t hp]
  change encodeTapeContent s t + symbolCode sym * 3 ^ p - symbolCode (t ((p : ℤ) - s)) * 3 ^ p =
    encodeTapeContent s (Function.update t ((p : ℤ) - s) sym)
  dsimp only [encodeTapeContent, f] at hadd ⊢
  omega

/-! ### Full clean-configuration mixed-radix codec -/

/-- Cardinality of the mixed-radix clean-configuration space for `k` clean tapes, `cardS` control
states, input length `n`, clean window `s`, and catalytic length `c`. -/
@[expose] def ptmWCard (k cardS n s c : ℕ) : ℕ :=
  (cardS + 1) * 3 * (n + 2) * (c + 2) * (cleanTapeBase s) ^ k

/-- Pack `(stCode, outCode, inPos, catPos, tapesCode)` LSB-first into `Fin (ptmWCard ...)`. -/
@[expose] def packW (cardS n c stCode outCode inPos catPos tapesCode : ℕ) : ℕ :=
  stCode + (cardS + 1) * (outCode + 3 * (inPos + (n + 2) * (catPos + (c + 2) * tapesCode)))

/-- Extract control state code (`0` = halted, `q + 1` = active state `q`). -/
@[expose] def wState (cardS code : ℕ) : ℕ :=
  code % (cardS + 1)

/-- Extract `OutputSummary` code in `{0, 1, 2}` (`1` = `[true]`). -/
@[expose] def wOut (cardS code : ℕ) : ℕ :=
  (code / (cardS + 1)) % 3

/-- Extract input head position in `0 .. n + 1`. -/
@[expose] def wInPos (cardS n code : ℕ) : ℕ :=
  (code / ((cardS + 1) * 3)) % (n + 2)

/-- Extract shifted catalytic head position in `0 .. c + 1` (representing
`catPos - 1 ∈ [-1, c]`). -/
@[expose] def wCatPos (cardS n c code : ℕ) : ℕ :=
  (code / ((cardS + 1) * 3 * (n + 2))) % (c + 2)

/-- Extract packed clean-tapes integer in `0 .. (cleanTapeBase s)^k - 1`. -/
@[expose] def wTapes (cardS n c code : ℕ) : ℕ :=
  code / ((cardS + 1) * 3 * (n + 2) * (c + 2))

theorem packW_lt {k cardS n s c st out ip cp tp : ℕ}
    (hst : st < cardS + 1) (hout : out < 3) (hip : ip < n + 2) (hcp : cp < c + 2)
    (htp : tp < (cleanTapeBase s) ^ k) :
    packW cardS n c st out ip cp tp < ptmWCard k cardS n s c := by
  unfold packW ptmWCard
  have h1 : cp + (c + 2) * tp < (c + 2) * (cleanTapeBase s) ^ k := by nlinarith
  have h2 : ip + (n + 2) * (cp + (c + 2) * tp) <
      (n + 2) * ((c + 2) * (cleanTapeBase s) ^ k) := by nlinarith
  have h3 : out + 3 * (ip + (n + 2) * (cp + (c + 2) * tp)) <
      3 * ((n + 2) * ((c + 2) * (cleanTapeBase s) ^ k)) := by nlinarith
  nlinarith

private theorem wState_packW {cardS n c st out ip cp tp : ℕ} (hst : st < cardS + 1) :
    wState cardS (packW cardS n c st out ip cp tp) = st :=
  Nat.add_mul_mod_of_lt _ hst

private theorem wOut_packW {cardS n c st out ip cp tp : ℕ} (hst : st < cardS + 1) (hout : out < 3) :
    wOut cardS (packW cardS n c st out ip cp tp) = out := by
  rw [wOut, packW, Nat.add_mul_div_left_of_lt _ hst, Nat.add_mul_mod_of_lt _ hout]

private theorem wInPos_packW {cardS n c st out ip cp tp : ℕ}
    (hst : st < cardS + 1) (hout : out < 3) (hip : ip < n + 2) :
    wInPos cardS n (packW cardS n c st out ip cp tp) = ip := by
  rw [wInPos, packW, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left_of_lt _ hst,
    Nat.add_mul_div_left_of_lt _ hout, Nat.add_mul_mod_of_lt _ hip]

private theorem wCatPos_packW {cardS n c st out ip cp tp : ℕ}
    (hst : st < cardS + 1) (hout : out < 3) (hip : ip < n + 2) (hcp : cp < c + 2) :
    wCatPos cardS n c (packW cardS n c st out ip cp tp) = cp := by
  rw [wCatPos, packW, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left_of_lt _ hst, Nat.add_mul_div_left_of_lt _ hout,
    Nat.add_mul_div_left_of_lt _ hip, Nat.add_mul_mod_of_lt _ hcp]

private theorem wTapes_packW {cardS n c st out ip cp tp : ℕ}
    (hst : st < cardS + 1) (hout : out < 3) (hip : ip < n + 2) (hcp : cp < c + 2) :
    wTapes cardS n c (packW cardS n c st out ip cp tp) = tp := by
  rw [wTapes, packW, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left_of_lt _ hst, Nat.add_mul_div_left_of_lt _ hout,
    Nat.add_mul_div_left_of_lt _ hip, Nat.add_mul_div_left_of_lt _ hcp]

/-! ### Pure one-step PTM transition function and `LocalCatForest` -/

/-- Catalytic cell index read/flipped by clean code `wCode`, or `none` when halted or on a
catalytic endmarker. -/
@[expose] def ptmCatCell (cardS n c wCode : ℕ) : Option (Fin c) :=
  if wState cardS wCode = 0 then none
  else
    let cp := wCatPos cardS n c wCode
    if h : 1 ≤ cp ∧ cp ≤ c then some ⟨cp - 1, by omega⟩ else none

/-- Boolean characterization of when `ptmCatCell` points to an active catalytic tape cell. -/
theorem ptmCatCell_isSome_eq (cardS n c wCode : ℕ) :
    (ptmCatCell cardS n c wCode).isSome =
      decide (wState cardS wCode ≠ 0 ∧
        1 ≤ wCatPos cardS n c wCode ∧ wCatPos cardS n c wCode ≤ c) := by
  unfold ptmCatCell
  by_cases h0 : wState cardS wCode = 0
  · simp [h0]
  · by_cases h1 : 1 ≤ wCatPos cardS n c wCode ∧ wCatPos cardS n c wCode ≤ c <;> simp [h0, h1]

/-- Shift a `ℕ` position in `[0, maxPos]` by `SignType`, returning `none` if out of bounds. -/
@[expose] def shiftBounded (pos maxPos : ℕ) : SignType → Option ℕ
  | .neg => if pos = 0 then none else some (pos - 1)
  | .zero => some pos
  | .pos => if pos < maxPos then some (pos + 1) else none

private theorem shiftBounded_toNat {z : ℤ} {lo hi : ℕ} {d : SignType}
    (hz1 : -(lo : ℤ) ≤ z)
    (hz1' : -(lo : ℤ) ≤ z + d) (hz2' : z + d ≤ hi) :
    shiftBounded (z + lo).toNat (lo + hi) d = some ((z + d) + lo).toNat := by
  cases d with
  | neg =>
    have hne : (z + lo).toNat ≠ 0 := by
      simp only [SignType.cast] at hz1'
      omega
    simp only [shiftBounded, hne, ↓reduceIte, SignType.cast]
    congr 1
    omega
  | zero =>
    simp only [shiftBounded, SignType.cast, add_zero]
  | pos =>
    have hlt : (z + lo).toNat < lo + hi := by
      simp only [SignType.cast] at hz2'
      omega
    simp only [shiftBounded, hlt, ↓reduceIte, SignType.cast]
    congr 1
    omega

/-- Update one clean tape code `(pos, content)` under action `(writeOpt, move)`, capping the base-3
exponent by `pow3Size` so `3 ^ (min pos pow3Size)` runs in linear space for all inputs. -/
@[expose] def stepOneCleanTape (s pow3Size : ℕ) (tapeCode : ℕ)
    (act : Option (Option Bool) × SignType) : Option ℕ :=
  let pos := unpackCleanPos s tapeCode
  let content := unpackCleanContent s tapeCode
  let pExp := min pos pow3Size
  let content' := match act.1 with
    | none => content
    | some sym => writeCleanDigit content pExp (symbolCode sym)
  match shiftBounded pos (2 * s) act.2 with
  | none => none
  | some pos' => some (packCleanTape s pos' content')

/-- Update all `k` packed clean tapes given per-tape actions; returns `none` if any clean head
leaves `[-s, s]`. -/
@[expose] def stepCleanTapes (s pow3Size tapeB : ℕ) :
    ∀ k : ℕ, ℕ → (Fin k → Option (Option Bool) × SignType) → Option ℕ
  | 0, _, _ => some 0
  | k + 1, code, acts =>
    match stepOneCleanTape s pow3Size (code % tapeB) (acts 0),
        stepCleanTapes s pow3Size tapeB k (code / tapeB) (fun i => acts i.succ) with
    | some c0, some rest => some (c0 + tapeB * rest)
    | _, _ => none

/-- Read the `k` clean head symbols from packed `tapesCode`, capping base-3 exponents by
`pow3Size`. -/
@[expose] def readCleanSyms (s pow3Size tapeB : ℕ) : ∀ k : ℕ, ℕ → Fin k → Option Bool
  | 0, _, i => i.elim0
  | k + 1, code, i =>
    let c0 := code % tapeB
    let pos := unpackCleanPos s c0
    let content := unpackCleanContent s c0
    let sym0 := natOptBool (readCleanDigit content (min pos pow3Size))
    Fin.cases sym0 (fun j => readCleanSyms s pow3Size tapeB k (code / tapeB) j) i

/-- Determine whether a catalytic cell is flipped (`some flip`) or violates the strictly binary
catalytic invariant (`none`), given whether the head is inside `[0, c)`, the current symbol, and
the optional write action. -/
@[expose] def catFlipOpt (onCell : Bool) (catSym : Option Bool)
    (catWrite : Option (Option Bool)) : Option Bool :=
  if onCell then
    match catSym, catWrite with
    | some _, none => some false
    | some b, some (some b') => some (b != b')
    | _, _ => none
  else
    match catWrite with
    | none => some false
    | some none => some false
    | some (some _) => none

/-- Pure one-step transition on packed clean codes `wCode`.
When `forForest = true`, halted states (`wState = 0`) step to the virtual super-root
`some (none, false)`. When `forForest = false`, halted states self-loop to
`some (some wCode, false)`. Always respects `flip_valid`: `flip = true` only occurs when
`ptmCatCell` is `some _`. -/
@[expose] def ptmStepCode {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (n s c pow3Val : ℕ) (forForest bit : Bool) (wCode : ℕ)
    (inSym catSym : Option Bool) : Option (Option ℕ × Bool) :=
  let cardS := Fintype.card State
  let st := wState cardS wCode
  if st = 0 then
    if forForest then some (none, false) else some (some wCode, false)
  else if hlt : st - 1 < cardS then
    let q := eS.symm ⟨st - 1, hlt⟩
    let outC := wOut cardS wCode
    let ip := wInPos cardS n wCode
    let cp := wCatPos cardS n c wCode
    let tp := wTapes cardS n c wCode
    let pow3Size := pow3Val.size
    let tapeB := (2 * s + 1) * pow3Val
    let cleanSyms := readCleanSyms s pow3Size tapeB k tp
    let workSyms : Fin (k + 1) → Option Bool := Fin.lastCases catSym cleanSyms
    let act := Action.emptyOracleEquiv (M.tr q inSym workSyms Empty.elim bit)
    let catAct := act.workTapes (Fin.last k)
    let onCell : Bool := decide (1 ≤ cp ∧ cp ≤ c)
    let flipOpt : Option Bool := catFlipOpt onCell catSym catAct.1
    match flipOpt, shiftBounded cp (c + 1) catAct.2,
        stepCleanTapes s pow3Size tapeB k tp (fun i => act.workTapes i.castSucc) with
    | some flip, some cp', some tp' =>
      let st' := match act.state with
        | none => 0
        | some q' => (eS q').val + 1
      let out' := outputStep outC act.output
      let ip' := moveInputPosNat n ip act.inputTape
      some (some (packW cardS n c st' out' ip' cp' tp'), flip)
    | _, _, _ => none
  else none

/-- A `ptmStepCode` transition flips a catalytic cell (`flip = true`) only when `ptmCatCell` points
to an active catalytic cell. -/
theorem ptmStepCode_flip_valid {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {n s c pow3Val wCode : ℕ} {forForest bit : Bool} {inSym catSym : Option Bool}
    {nextOpt : Option ℕ}
    (hstep : ptmStepCode M eS n s c pow3Val forForest bit wCode inSym catSym =
      some (nextOpt, true)) :
    (ptmCatCell (Fintype.card State) n c wCode).isSome = true := by
  unfold ptmStepCode at hstep
  dsimp only at hstep
  by_cases h0 : wState (Fintype.card State) wCode = 0
  · simp only [h0, ↓reduceIte] at hstep
    cases forForest <;> simp at hstep
  · simp only [h0, ↓reduceIte] at hstep
    by_cases hlt : wState (Fintype.card State) wCode - 1 < Fintype.card State
    · simp only [hlt, ↓reduceDIte] at hstep
      unfold ptmCatCell
      simp only [h0, ↓reduceIte]
      by_cases hon : 1 ≤ wCatPos (Fintype.card State) n c wCode ∧
          wCatPos (Fintype.card State) n c wCode ≤ c
      · simp only [hon, and_self, ↓reduceDIte, Option.isSome_some]
      · exfalso
        have honf : decide (1 ≤ wCatPos (Fintype.card State) n c wCode ∧
            wCatPos (Fintype.card State) n c wCode ≤ c) = false := decide_eq_false hon
        simp only [catFlipOpt, honf, Bool.false_eq_true, ↓reduceIte] at hstep
        generalize ((Action.emptyOracleEquiv (M.tr
            (eS.symm ⟨wState (Fintype.card State) wCode - 1, hlt⟩) inSym
            (Fin.lastCases catSym _) Empty.elim bit)).workTapes (Fin.last k)).1 = act at hstep
        generalize shiftBounded (wCatPos (Fintype.card State) n c wCode) (c + 1) _ = sh at hstep
        generalize stepCleanTapes s pow3Val.size ((2 * s + 1) * pow3Val) k
          (wTapes (Fintype.card State) n c wCode) _ = tp at hstep
        rcases act with _ | (_ | _) <;> cases sh <;> cases tp <;> simp at hstep
    · simp only [hlt, ↓reduceDIte] at hstep
      cases hstep

/-- The `LocalCatForest` induced by the `false`-coin transitions of `M` on input `w`, clean
window `s`, and catalytic length `c`. Halted configurations point directly to the virtual
super-root `(none, τ)`. -/
@[expose] def ptmForest {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ) :
    LocalCatForest (ptmWCard k (Fintype.card State) w.length s c) c where
  catCell wCode := ptmCatCell (Fintype.card State) w.length c wCode.val
  step wCode catSym :=
    let inSym := Turing.inputAt w (wInPos (Fintype.card State) w.length wCode.val)
    match ptmStepCode M eS w.length s c (pow3Window s) true false wCode.val inSym catSym with
    | none => none
    | some (none, flip) => some (none, flip)
    | some (some next, flip) =>
      if hlt : next < ptmWCard k (Fintype.card State) w.length s c then
        some (some ⟨next, hlt⟩, flip)
      else none
  flip_valid wCode catSym next hstep := by
    dsimp only at hstep
    cases hs : ptmStepCode M eS w.length s c (pow3Window s) true false wCode.val
        (Turing.inputAt w (wInPos (Fintype.card State) w.length wCode.val)) catSym with
    | none => simp [hs] at hstep
    | some p =>
      rcases p with ⟨nextOpt, flip⟩
      have hfl : flip = true := by
        cases nextOpt with
        | none =>
          rw [hs] at hstep
          exact (Prod.mk.inj (Option.some.inj hstep)).2
        | some nx =>
          rw [hs] at hstep
          dsimp only at hstep
          split_ifs at hstep
          exact (Prod.mk.inj (Option.some.inj hstep)).2
      subst hfl
      exact ptmStepCode_flip_valid M eS hs

/-! ### Configuration encoding and tracking lemmas -/

/-- All clean work tapes are blank (`none`) strictly outside `[-s, s]`. -/
private def CleanBlankOutside {k : ℕ} {State : Type*} {w : List Bool} (s : ℕ)
    (cfg : Cfg (k + 1) Bool State w) : Prop :=
  ∀ (i : Fin k) (z : ℤ), s < z.natAbs → cfg.workTapes i.castSucc z = none

/-- Initial catalytic configurations are blank strictly outside any clean window `[-s, s]`. -/
private theorem cleanBlankOutside_init {k : ℕ} {State : Type*}
    (ntm : MultiTapeNTM (k + 1) Bool State) (w τ : List Bool) (s : ℕ) :
    CleanBlankOutside s (catalyticInitNTM ntm w τ) := by
  intro i z _
  simp [catalyticInitNTM, Fin.castSucc_ne_last]

/-- Replaying one additional coin bit steps `(M.withCoin bit).toTM`. -/
theorem stepCoins_snoc {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) {w : List Bool}
    (coins : List Bool) (bit : Bool) (c : Cfg (k + 1) Bool State w) :
    M.stepCoins (coins ++ [bit]) c = (M.withCoin bit).toTM.step (M.stepCoins coins c) := by
  rw [M.stepCoins_append]
  rfl

/-- Staying inside `CleanInWindow s` along a coin prefix keeps clean work tapes blank outside
`[-s, s]`. -/
private theorem cleanBlankOutside_of_prefix {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) {w τ : List Bool} {s : ℕ} {coins : List Bool}
    (hwin : ∀ j ≤ coins.length,
      CleanInWindow s (M.stepCoins (coins.take j) (catalyticInitNTM M.toNTM w τ))) :
    CleanBlankOutside s (M.stepCoins coins (catalyticInitNTM M.toNTM w τ)) := by
  induction coins using List.reverseRecOn with
  | nil => exact cleanBlankOutside_init M.toNTM w τ s
  | append_singleton pref bit ih =>
    have hpre : ∀ j ≤ pref.length,
        CleanInWindow s (M.stepCoins (pref.take j) (catalyticInitNTM M.toNTM w τ)) := fun j hj => by
      simpa [List.take_append_of_le_length hj] using hwin j (by simp; omega)
    have hprefWin : CleanInWindow s (M.stepCoins pref (catalyticInitNTM M.toNTM w τ)) := by
      simpa using hpre pref.length le_rfl
    have hih := ih hpre
    rw [stepCoins_snoc]
    set cfg := M.stepCoins pref (catalyticInitNTM M.toNTM w τ)
    intro i z hz
    cases hst : cfg.state with
    | none =>
      rw [MultiTapeTM.step_of_halt hst]
      exact hih i z hz
    | some q =>
      rw [MultiTapeTM.step_of_state hst]
      simp only [Action.apply]
      have hpos : (cfg.workTapePos i.castSucc).natAbs ≤ s := hprefWin i
      have hne : z ≠ cfg.workTapePos i.castSucc := fun heq => by omega
      cases (((M.withCoin bit).toTM.tr q cfg.inputSymbol cfg.workTapeSymbols).workTapes
          i.castSucc).1 with
      | none => exact hih i z hz
      | some sym =>
        dsimp only
        rw [Function.update_of_ne hne]
        exact hih i z hz

/-- Extract the binary catalytic tape on `[0, c)` as `Fin c → Bool`. -/
@[expose] def encodeCatTape (c : ℕ) (tape : ℤ → Option Bool) : Fin c → Bool :=
  fun p => (tape p.val).getD false

private theorem catalyticTape_eq_of_encodeCatTape_eq {c : ℕ} {t₁ t₂ : ℤ → Option Bool}
    {p₁ p₂ : ℤ} (h1 : IsBinaryCatalytic c t₁ p₁) (h2 : IsBinaryCatalytic c t₂ p₂)
    (heq : encodeCatTape c t₁ = encodeCatTape c t₂) : t₁ = t₂ := by
  funext z
  have hz1 := h1.2.2 z
  have hz2 := h2.2.2 z
  split_ifs at hz1 hz2 with hz
  · have hlt : z.toNat < c := by omega
    have hcast : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz.1
    have hget := congrFun heq ⟨z.toNat, hlt⟩
    simp only [encodeCatTape, hcast] at hget
    cases ht1 : t₁ z with
    | none => simp [ht1] at hz1
    | some b1 =>
      cases ht2 : t₂ z with
      | none => simp [ht2] at hz2
      | some b2 =>
        rw [ht1, ht2] at hget
        exact congrArg some hget
  · rw [hz1, hz2]

/-- Encode the clean part of `cfg` into `ℕ` (`< ptmWCard ...` when valid). -/
def encodeCleanCfg {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) {w : List Bool} (s c : ℕ)
    (cfg : Cfg (k + 1) Bool State w) : ℕ :=
  let st := match cfg.state with | none => 0 | some q => (eS q).val + 1
  let outC := (OutputSummary.equivFin (OutputSummary.ofList cfg.output)).val
  let ip := cfg.inputPos.val
  let cp := (cfg.workTapePos (Fin.last k) + 1).toNat
  let tp := Nat.ofDigits (cleanTapeBase s) (List.ofFn fun i : Fin k =>
    packCleanTape s (cfg.workTapePos i.castSucc + s).toNat
      (encodeTapeContent s (cfg.workTapes i.castSucc)))
  packW (Fintype.card State) w.length c st outC ip cp tp

private theorem encodeCleanCfg_stateCode_lt {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) {w : List Bool} (cfg : Cfg (k + 1) Bool State w) :
    (match cfg.state with | none => 0 | some q => (eS q).val + 1) < Fintype.card State + 1 := by
  cases cfg.state with
  | none => exact Nat.succ_pos _
  | some q => exact Nat.succ_lt_succ (eS q).isLt

/-- Extract control-state code from `encodeCleanCfg`. -/
theorem wState_encodeCleanCfg {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) {w : List Bool} (s c : ℕ)
    (cfg : Cfg (k + 1) Bool State w) :
    wState (Fintype.card State) (encodeCleanCfg eS s c cfg) =
      match cfg.state with | none => 0 | some q => (eS q).val + 1 :=
  wState_packW (encodeCleanCfg_stateCode_lt eS cfg)

/-- Extract `OutputSummary` code from `encodeCleanCfg`. -/
theorem wOut_encodeCleanCfg {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) {w : List Bool} (s c : ℕ)
    (cfg : Cfg (k + 1) Bool State w) :
    wOut (Fintype.card State) (encodeCleanCfg eS s c cfg) =
      (OutputSummary.equivFin (OutputSummary.ofList cfg.output)).val :=
  wOut_packW (encodeCleanCfg_stateCode_lt eS cfg) (OutputSummary.equivFin _).isLt

/-- Extract input head position from `encodeCleanCfg`. -/
theorem wInPos_encodeCleanCfg {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) {w : List Bool} (s c : ℕ)
    (cfg : Cfg (k + 1) Bool State w) :
    wInPos (Fintype.card State) w.length (encodeCleanCfg eS s c cfg) = cfg.inputPos.val :=
  wInPos_packW (encodeCleanCfg_stateCode_lt eS cfg) (OutputSummary.equivFin _).isLt
    cfg.inputPos.isLt

/-- Extract shifted catalytic head position from `encodeCleanCfg`. -/
private theorem wCatPos_encodeCleanCfg {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) {w : List Bool} (s : ℕ) {c : ℕ}
    {cfg : Cfg (k + 1) Bool State w}
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k))) :
    wCatPos (Fintype.card State) w.length c (encodeCleanCfg eS s c cfg) =
      (cfg.workTapePos (Fin.last k) + 1).toNat := by
  have h1 := hcat.1
  have h2 := hcat.2.1
  exact wCatPos_packW (encodeCleanCfg_stateCode_lt eS cfg) (OutputSummary.equivFin _).isLt
    cfg.inputPos.isLt (by omega)

private theorem wTapes_encodeCleanCfg {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) {w : List Bool} (s : ℕ) {c : ℕ}
    {cfg : Cfg (k + 1) Bool State w}
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k))) :
    wTapes (Fintype.card State) w.length c (encodeCleanCfg eS s c cfg) =
      Nat.ofDigits (cleanTapeBase s) (List.ofFn fun i : Fin k =>
        packCleanTape s (cfg.workTapePos i.castSucc + s).toNat
          (encodeTapeContent s (cfg.workTapes i.castSucc))) := by
  have h1 := hcat.1
  have h2 := hcat.2.1
  exact wTapes_packW (encodeCleanCfg_stateCode_lt eS cfg) (OutputSummary.equivFin _).isLt
    cfg.inputPos.isLt (by omega)

theorem encodeCleanCfg_lt {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) {w : List Bool} {s c : ℕ}
    {cfg : Cfg (k + 1) Bool State w}
    (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k))) :
    encodeCleanCfg eS s c cfg < ptmWCard k (Fintype.card State) w.length s c := by
  refine packW_lt (encodeCleanCfg_stateCode_lt eS cfg) (OutputSummary.equivFin _).isLt
    cfg.inputPos.isLt ?_ ?_
  · have := hcat.1
    have := hcat.2.1
    omega
  · refine Nat.ofDigits_ofFn_lt _ fun i => ?_
    have hi := hwin i
    exact packCleanTape_lt (by omega) (encodeTapeContent_lt s _)

/-- Encode a valid configuration as a vertex of `ptmForest`. -/
@[expose] def encodeVertex {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) {w : List Bool} {s c : ℕ}
    (cfg : Cfg (k + 1) Bool State w)
    (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k))) :
    LocalCatForest.Vertex (ptmWCard k (Fintype.card State) w.length s c) c :=
  (some ⟨encodeCleanCfg eS s c cfg, encodeCleanCfg_lt eS hwin hcat⟩,
    encodeCatTape c (cfg.workTapes (Fin.last k)))

/-- Pure code of the initial catalytic configuration `catalyticInitNTM M.toNTM w τ`. -/
@[expose] def initCleanCode {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) (n s c : ℕ) (q₀ : State) : ℕ :=
  packW (Fintype.card State) n c ((eS q₀).val + 1) 0 1 1
    (Nat.ofDigits (cleanTapeBase s) (List.replicate k (packCleanTape s s 0)))

theorem encodeCleanCfg_init {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) (ntm : MultiTapeNTM (k + 1) Bool State)
    (w τ : List Bool) (s c : ℕ) :
    encodeCleanCfg eS s c (catalyticInitNTM ntm w τ) =
      initCleanCode (k := k) eS w.length s c ntm.q₀ := by
  have hblank : encodeTapeContent s (fun _ => none) = 0 := by
    rw [encodeTapeContent, Nat.ofDigits_ofFn_eq_sum]
    simp [symbolCode]
  unfold encodeCleanCfg initCleanCode
  simp only [catalyticInitNTM, Fin.castSucc_ne_last, ↓reduceIte, OutputSummary.ofList_nil,
    OutputSummary.equivFin_apply, Fin.val_one, Int.zero_add, hblank, List.ofFn_const]
  have h1 : (1 : ℤ).toNat = 1 := rfl
  have hs : ((s : ℤ)).toNat = s := Int.toNat_natCast s
  simp only [h1, hs]

private theorem readCleanSyms_ofDigits {s : ℕ} :
    ∀ {k : ℕ} (pos : Fin k → ℕ) (tapes : Fin k → ℤ → Option Bool),
      (∀ i, pos i < 2 * s + 1) →
      readCleanSyms s (pow3Window s).size (cleanTapeBase s) k
        (Nat.ofDigits (cleanTapeBase s) (List.ofFn fun i =>
          packCleanTape s (pos i) (encodeTapeContent s (tapes i)))) =
      fun i => tapes i ((pos i : ℤ) - s)
  | 0, _, _, _ => funext fun i => i.elim0
  | k + 1, pos, tapes, hpos => by
    funext i
    have hp0 := hpos 0
    have hlt0 : packCleanTape s (pos 0) (encodeTapeContent s (tapes 0)) < cleanTapeBase s :=
      packCleanTape_lt hp0 (encodeTapeContent_lt s _)
    have hsize := two_mul_add_one_le_size_pow3Window s
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [readCleanSyms, Nat.ofDigits_ofFn_succ, Fin.cases_zero,
        Nat.add_mul_mod_of_lt _ hlt0, unpackCleanPos_pack hp0, unpackCleanContent_pack hp0,
        Nat.min_eq_left (show pos 0 ≤ (pow3Window s).size by omega),
        readCleanDigit_encodeTapeContent s _ hp0, natOptBool_symbolCode]
    · simp only [readCleanSyms, Nat.ofDigits_ofFn_succ, Fin.cases_succ,
        Nat.add_mul_div_left_of_lt _ hlt0]
      exact congrFun (readCleanSyms_ofDigits (fun l => pos l.succ) (fun l => tapes l.succ)
        (fun l => hpos l.succ)) j

private theorem stepOneCleanTape_tracks {s : ℕ} {z : ℤ} {t : ℤ → Option Bool}
    {act : Option (Option Bool) × SignType}
    (hz : z.natAbs ≤ s) (hz' : (z + act.2).natAbs ≤ s) :
    stepOneCleanTape s (pow3Window s).size
      (packCleanTape s (z + s).toNat (encodeTapeContent s t)) act =
    some (packCleanTape s ((z + act.2) + s).toNat
      (encodeTapeContent s (match act.1 with
        | none => t
        | some sym => Function.update t z sym))) := by
  have hp : (z + s).toNat < 2 * s + 1 := by omega
  have hcast : (((z + s).toNat : ℕ) : ℤ) - s = z := by omega
  have hsize := two_mul_add_one_le_size_pow3Window s
  have hmin : min (z + s).toNat (pow3Window s).size = (z + s).toNat :=
    Nat.min_eq_left (by omega)
  have hsh : shiftBounded (z + s).toNat (2 * s) act.2 = some ((z + act.2) + s).toNat := by
    have := shiftBounded_toNat (z := z) (lo := s) (hi := s) (d := act.2)
      (by omega) (by omega) (by omega)
    simpa [two_mul] using this
  unfold stepOneCleanTape
  simp only [unpackCleanPos_pack hp, unpackCleanContent_pack hp, hmin, hsh]
  cases h1 : act.1 with
  | none => rfl
  | some sym =>
    dsimp only
    rw [writeCleanDigit_encodeTapeContent s t hp sym, hcast]

private theorem stepCleanTapes_tracks {s : ℕ} :
    ∀ {k : ℕ} (z : Fin k → ℤ) (t : Fin k → ℤ → Option Bool)
      (acts : Fin k → Option (Option Bool) × SignType),
      (∀ i, (z i).natAbs ≤ s) →
      (∀ i, (z i + (acts i).2).natAbs ≤ s) →
      stepCleanTapes s (pow3Window s).size (cleanTapeBase s) k
        (Nat.ofDigits (cleanTapeBase s) (List.ofFn fun i =>
          packCleanTape s (z i + s).toNat (encodeTapeContent s (t i)))) acts =
      some (Nat.ofDigits (cleanTapeBase s) (List.ofFn fun i =>
        packCleanTape s ((z i + (acts i).2) + s).toNat
          (encodeTapeContent s (match (acts i).1 with
            | none => t i
            | some sym => Function.update (t i) (z i) sym))))
  | 0, _, _, _, _, _ => rfl
  | k + 1, z, t, acts, hz, hz' => by
    have hlt0 : packCleanTape s (z 0 + s).toNat (encodeTapeContent s (t 0)) < cleanTapeBase s :=
      packCleanTape_lt (by have := hz 0; omega) (encodeTapeContent_lt s _)
    unfold stepCleanTapes
    simp only [Nat.ofDigits_ofFn_succ, Nat.add_mul_mod_of_lt _ hlt0,
      Nat.add_mul_div_left_of_lt _ hlt0]
    rw [stepOneCleanTape_tracks (hz 0) (hz' 0),
      stepCleanTapes_tracks (fun i => z i.succ) (fun i => t i.succ) (fun i => acts i.succ)
        (fun i => hz i.succ) (fun i => hz' i.succ)]

/-- Helper isolating the catalytic-tape update and bit-flip tracking for one active PTM step. -/
private theorem ptmStep_cat_tracks {c : ℕ} {tape : ℤ → Option Bool} {pos : ℤ}
    {catAct : Option (Option Bool) × SignType}
    (hcat : IsBinaryCatalytic c tape pos)
    (hcat' : IsBinaryCatalytic c
      (match catAct.1 with | none => tape | some s => Function.update tape pos s)
      (pos + catAct.2)) :
    let cp := (pos + 1).toNat
    let onCell : Bool := decide (1 ≤ cp ∧ cp ≤ c)
    let catSym := tape pos
    ∃ flip : Bool,
      catFlipOpt onCell catSym catAct.1 = some flip ∧
      shiftBounded cp (c + 1) catAct.2 = some ((pos + catAct.2) + 1).toNat ∧
      encodeCatTape c
          (match catAct.1 with | none => tape | some s => Function.update tape pos s) =
        if flip then flipBitAt (encodeCatTape c tape)
          (if h : 1 ≤ cp ∧ cp ≤ c then some ⟨cp - 1, by omega⟩ else none)
        else encodeCatTape c tape := by
  intro cp onCell catSym
  have hpos1 := hcat.1
  have hpos2 := hcat.2.1
  have hsh : shiftBounded cp (c + 1) catAct.2 = some ((pos + catAct.2) + 1).toNat := by
    have := shiftBounded_toNat (z := pos) (lo := 1) (hi := c) (d := catAct.2)
      (by simpa using hcat.1) (by simpa using hcat'.1) hcat'.2.1
    simpa [cp, Nat.add_comm] using this
  by_cases hon : 1 ≤ cp ∧ cp ≤ c
  · have hon_t : onCell = true := decide_eq_true hon
    have hpin : 0 ≤ pos ∧ pos < c := by omega
    have hsome : (tape pos).isSome = true := by simpa [hpin] using hcat.2.2 pos
    cases hsym : tape pos with
    | none => simp [hsym] at hsome
    | some b =>
      cases hw : catAct.1 with
      | none =>
        refine ⟨false, ?_, hsh, ?_⟩
        · simp [catFlipOpt, hon_t, catSym, hsym]
        · rfl
      | some s =>
        cases s with
        | none =>
          have hbad := hcat'.2.2 pos
          simp [hpin, hw] at hbad
        | some b' =>
          refine ⟨b != b', ?_, hsh, ?_⟩
          · simp [catFlipOpt, hon_t, catSym, hsym]
          · funext p
            have hcell_eq : ((cp - 1 : ℕ) : ℤ) = pos := by omega
            by_cases hpeq : p = ⟨cp - 1, by omega⟩
            · subst hpeq
              cases b <;> cases b' <;>
                simp [encodeCatTape, flipBitAt, hon, hcell_eq, hsym]
            · have hpne : (p.val : ℤ) ≠ pos := by
                intro heq
                exact hpeq (Fin.ext (by change p.val = cp - 1; omega))
              cases b <;> cases b' <;>
                simp [encodeCatTape, flipBitAt, hon, hpeq, hpne]
  · have hon_f : onCell = false := decide_eq_false hon
    have hpout : ¬ (0 ≤ pos ∧ pos < c) := by omega
    cases hw : catAct.1 with
    | none =>
      exact ⟨false, by simp [catFlipOpt, hon_f], hsh, rfl⟩
    | some s =>
      cases s with
      | none =>
        refine ⟨false, by simp [catFlipOpt, hon_f], hsh, ?_⟩
        funext p
        have hpne : (p.val : ℤ) ≠ pos := by
          intro heq
          have hp := p.isLt
          exact hpout ⟨by omega, by omega⟩
        simp [encodeCatTape, hpne]
      | some b' =>
        have hbad := hcat'.2.2 pos
        simp [hpout, hw] at hbad

/-- **Exact one-step tracking**: on any valid non-halted configuration whose `bit`-coin successor
stays valid, `ptmStepCode` produces the exact encoded successor configuration and catalytic flip. -/
theorem ptmStepCode_tracks_stepCoins {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w : List Bool} {s c : ℕ} {cfg : Cfg (k + 1) Bool State w} (forForest bit : Bool)
    (hnh : ¬ cfg.Halted)
    (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k)))
    (hwin' : CleanInWindow s ((M.withCoin bit).toTM.step cfg))
    (hcat' : IsBinaryCatalytic c (((M.withCoin bit).toTM.step cfg).workTapes (Fin.last k))
      (((M.withCoin bit).toTM.step cfg).workTapePos (Fin.last k))) :
    ∃ flip : Bool,
      ptmStepCode M eS w.length s c (pow3Window s) forForest bit
        (encodeCleanCfg eS s c cfg) cfg.inputSymbol (cfg.workTapeSymbols (Fin.last k)) =
      some (some (encodeCleanCfg eS s c ((M.withCoin bit).toTM.step cfg)), flip) ∧
      encodeCatTape c (((M.withCoin bit).toTM.step cfg).workTapes (Fin.last k)) =
        if flip then
          flipBitAt (encodeCatTape c (cfg.workTapes (Fin.last k)))
            (ptmCatCell (Fintype.card State) w.length c (encodeCleanCfg eS s c cfg))
        else encodeCatTape c (cfg.workTapes (Fin.last k)) := by
  cases hq : cfg.state with
  | none => exact absurd hq hnh
  | some q =>
    have hstep_eq : (M.withCoin bit).toTM.step cfg =
        (Action.emptyOracleEquiv (M.tr q cfg.inputSymbol cfg.workTapeSymbols Empty.elim bit)).apply
          cfg := by
      rw [MultiTapeTM.step_of_state hq, withCoin_toTM_tr]
    set act := Action.emptyOracleEquiv (M.tr q cfg.inputSymbol cfg.workTapeSymbols Empty.elim bit)
    have hws : wState (Fintype.card State) (encodeCleanCfg eS s c cfg) = (eS q).val + 1 := by
      rw [wState_encodeCleanCfg, hq]
    have hwo := wOut_encodeCleanCfg eS s c cfg
    have hwi := wInPos_encodeCleanCfg eS s c cfg
    have hwc := wCatPos_encodeCleanCfg eS s hcat
    have hwt := wTapes_encodeCleanCfg eS s hcat
    have hsyms : Fin.lastCases (cfg.workTapeSymbols (Fin.last k))
        (readCleanSyms s (pow3Window s).size (cleanTapeBase s) k
          (wTapes (Fintype.card State) w.length c (encodeCleanCfg eS s c cfg))) =
        cfg.workTapeSymbols := by
      rw [hwt, readCleanSyms_ofDigits (fun i => (cfg.workTapePos i.castSucc + s).toNat)
        (fun i => cfg.workTapes i.castSucc) (fun i => by have := hwin i; omega)]
      funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast j =>
        have hj := hwin j
        have hpos : (((cfg.workTapePos j.castSucc + s).toNat : ℕ) : ℤ) - s =
            cfg.workTapePos j.castSucc := by omega
        simp only [Fin.lastCases_castSucc, hpos, Cfg.workTapeSymbols]
    have hcat'_app : IsBinaryCatalytic c
        (match (act.workTapes (Fin.last k)).1 with
          | none => cfg.workTapes (Fin.last k)
          | some sym => Function.update (cfg.workTapes (Fin.last k))
              (cfg.workTapePos (Fin.last k)) sym)
        (cfg.workTapePos (Fin.last k) + (act.workTapes (Fin.last k)).2) := by
      rw [hstep_eq] at hcat'
      cases hw : (act.workTapes (Fin.last k)).1 <;> simpa only [Action.apply, hw] using hcat'
    obtain ⟨flip, hfl, hsh, hcat_upd⟩ := ptmStep_cat_tracks hcat hcat'_app
    have htp_tr := stepCleanTapes_tracks (s := s)
      (fun i : Fin k => cfg.workTapePos i.castSucc)
      (fun i : Fin k => cfg.workTapes i.castSucc)
      (fun i : Fin k => act.workTapes i.castSucc)
      hwin (fun i => by have h := hwin' i; rwa [hstep_eq] at h)
    refine ⟨flip, ?_, ?_⟩
    · unfold ptmStepCode
      simp only [hws, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel, (eS q).isLt, ↓reduceDIte, hwo, hwi, hwc]
      have hact_eq : Action.emptyOracleEquiv
          (M.tr (eS.symm (eS q)) cfg.inputSymbol (Fin.lastCases (cfg.workTapeSymbols (Fin.last k))
            (readCleanSyms s (pow3Window s).size (cleanTapeBase s) k
              (wTapes (Fintype.card State) w.length c (encodeCleanCfg eS s c cfg))))
            Empty.elim bit) = act := by rw [Equiv.symm_apply_apply, hsyms]
      rw [show (2 * s + 1) * pow3Window s = cleanTapeBase s from rfl, hact_eq, Cfg.workTapeSymbols,
        hfl, hsh, hwt, htp_tr]
      simp only [Option.some.injEq, Prod.mk.injEq, and_true]
      rw [hstep_eq]
      unfold encodeCleanCfg
      simp only [Action.apply, OutputSummary.ofList_append, outputStep_equivFin,
        ← val_moveInputPos_eq_moveInputPosNat]
      congr 3
      funext i
      cases (act.workTapes i.castSucc).1 <;> rfl
    · rw [hstep_eq]
      have hupd_eq : encodeCatTape c ((act.apply cfg).workTapes (Fin.last k)) =
          encodeCatTape c (match (act.workTapes (Fin.last k)).1 with
            | none => cfg.workTapes (Fin.last k)
            | some s => Function.update (cfg.workTapes (Fin.last k))
                (cfg.workTapePos (Fin.last k)) s) := by
        cases hw : (act.workTapes (Fin.last k)).1 <;> simp [Action.apply, hw]
      rw [hupd_eq, hcat_upd]
      simp only [ptmCatCell, hws, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, hwc]

private theorem stepCleanTapes_bounds {s : ℕ} :
    ∀ {k : ℕ} (z : Fin k → ℤ) (t : Fin k → ℤ → Option Bool)
      (acts : Fin k → Option (Option Bool) × SignType),
      (∀ i, (z i).natAbs ≤ s) →
      (stepCleanTapes s (pow3Window s).size (cleanTapeBase s) k
        (Nat.ofDigits (cleanTapeBase s) (List.ofFn fun i =>
          packCleanTape s (z i + s).toNat (encodeTapeContent s (t i)))) acts).isSome = true →
      ∀ i, (z i + (acts i).2).natAbs ≤ s
  | 0, _, _, _, _, _, i => i.elim0
  | k + 1, z, t, acts, hz, hsome, i => by
    have hlt0 : packCleanTape s (z 0 + s).toNat (encodeTapeContent s (t 0)) < cleanTapeBase s :=
      packCleanTape_lt (by have := hz 0; omega) (encodeTapeContent_lt s _)
    unfold stepCleanTapes at hsome
    simp only [Nat.ofDigits_ofFn_succ, Nat.add_mul_mod_of_lt _ hlt0,
      Nat.add_mul_div_left_of_lt _ hlt0] at hsome
    cases h0 : stepOneCleanTape s (pow3Window s).size
        (packCleanTape s (z 0 + s).toNat (encodeTapeContent s (t 0))) (acts 0) with
    | none => simp [h0] at hsome
    | some c0 =>
      cases hr : stepCleanTapes s (pow3Window s).size (cleanTapeBase s) k
          (Nat.ofDigits (cleanTapeBase s) (List.ofFn fun i : Fin k =>
            packCleanTape s (z i.succ + s).toNat (encodeTapeContent s (t i.succ))))
          (fun i => acts i.succ) with
      | none => simp [h0, hr] at hsome
      | some rest =>
        refine Fin.cases ?_ (fun j => stepCleanTapes_bounds (fun l => z l.succ) (fun l => t l.succ)
          (fun l => acts l.succ) (fun l => hz l.succ) (by simp [hr]) j) i
        unfold stepOneCleanTape at h0
        have hp0 : (z 0 + s).toNat < 2 * s + 1 := by have := hz 0; omega
        simp only [unpackCleanPos_pack hp0] at h0
        cases hsh : shiftBounded (z 0 + s).toNat (2 * s) (acts 0).2 with
        | none => simp [hsh] at h0
        | some p' =>
          have hz0 := hz 0
          cases hd : (acts 0).2 <;> simp [shiftBounded, hd, SignType.cast] at hsh ⊢ <;> omega

/-- **Window-containment converse**: if `ptmStepCode` succeeds (does not return `none`) on an
active valid configuration `cfg`, then the `bit`-coin successor stays inside `CleanInWindow s`. -/
theorem cleanInWindow_of_ptmStepCode_isSome {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w : List Bool} {s c : ℕ} {cfg : Cfg (k + 1) Bool State w} {forForest bit : Bool}
    (hnh : ¬ cfg.Halted) (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k)))
    (hsome : (ptmStepCode M eS w.length s c (pow3Window s) forForest bit
      (encodeCleanCfg eS s c cfg) cfg.inputSymbol (cfg.workTapeSymbols (Fin.last k))).isSome =
      true) :
    CleanInWindow s ((M.withCoin bit).toTM.step cfg) := by
  cases hq : cfg.state with
  | none => exact absurd hq hnh
  | some q =>
    have hstep_eq : (M.withCoin bit).toTM.step cfg =
        (Action.emptyOracleEquiv (M.tr q cfg.inputSymbol cfg.workTapeSymbols Empty.elim bit)).apply
          cfg := by
      rw [MultiTapeTM.step_of_state hq, withCoin_toTM_tr]
    set act := Action.emptyOracleEquiv (M.tr q cfg.inputSymbol cfg.workTapeSymbols Empty.elim bit)
    have hws : wState (Fintype.card State) (encodeCleanCfg eS s c cfg) = (eS q).val + 1 := by
      rw [wState_encodeCleanCfg, hq]
    have hwt := wTapes_encodeCleanCfg eS s hcat
    have hsyms : Fin.lastCases (cfg.workTapeSymbols (Fin.last k))
        (readCleanSyms s (pow3Window s).size (cleanTapeBase s) k
          (wTapes (Fintype.card State) w.length c (encodeCleanCfg eS s c cfg))) =
        cfg.workTapeSymbols := by
      rw [hwt, readCleanSyms_ofDigits (fun i => (cfg.workTapePos i.castSucc + s).toNat)
        (fun i => cfg.workTapes i.castSucc) (fun i => by have := hwin i; omega)]
      funext i
      induction i using Fin.lastCases with
      | last => simp
      | cast j =>
        have hj := hwin j
        have hpos : (((cfg.workTapePos j.castSucc + s).toNat : ℕ) : ℤ) - s =
            cfg.workTapePos j.castSucc := by omega
        simp only [Fin.lastCases_castSucc, hpos, Cfg.workTapeSymbols]
    have hact_eq : Action.emptyOracleEquiv
        (M.tr (eS.symm (eS q)) cfg.inputSymbol (Fin.lastCases (cfg.workTapeSymbols (Fin.last k))
          (readCleanSyms s (pow3Window s).size (cleanTapeBase s) k
            (wTapes (Fintype.card State) w.length c (encodeCleanCfg eS s c cfg))))
          Empty.elim bit) = act := by rw [Equiv.symm_apply_apply, hsyms]
    unfold ptmStepCode at hsome
    simp only [hws, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel, (eS q).isLt, ↓reduceDIte] at hsome
    rw [show (2 * s + 1) * pow3Window s = cleanTapeBase s from rfl, hact_eq, hwt] at hsome
    have htpSome : (stepCleanTapes s (pow3Window s).size (cleanTapeBase s) k
        (Nat.ofDigits (cleanTapeBase s) (List.ofFn fun i : Fin k =>
          packCleanTape s (cfg.workTapePos i.castSucc + s).toNat
            (encodeTapeContent s (cfg.workTapes i.castSucc))))
        (fun i => act.workTapes i.castSucc)).isSome = true := by
      cases h3 : stepCleanTapes s (pow3Window s).size (cleanTapeBase s) k
          (Nat.ofDigits (cleanTapeBase s) (List.ofFn fun i : Fin k =>
            packCleanTape s (cfg.workTapePos i.castSucc + s).toNat
              (encodeTapeContent s (cfg.workTapes i.castSucc))))
          (fun i => act.workTapes i.castSucc) with
      | none => simp [h3] at hsome
      | some _ => rfl
    intro i
    rw [hstep_eq]
    exact stepCleanTapes_bounds (fun j => cfg.workTapePos j.castSucc)
      (fun j => cfg.workTapes j.castSucc) (fun j => act.workTapes j.castSucc) hwin htpSome i

/-- The catalytic cell symbol read via `ptmForest.catCell` matches
`cfg.workTapeSymbols (Fin.last k)`. -/
theorem ptmForest_catCell_map {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w : List Bool} {s c : ℕ} {cfg : Cfg (k + 1) Bool State w}
    (hnh : ¬ cfg.Halted)
    (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k))) :
    ((ptmForest M eS w s c).catCell
        ⟨encodeCleanCfg eS s c cfg, encodeCleanCfg_lt eS hwin hcat⟩).map
        (encodeCatTape c (cfg.workTapes (Fin.last k))) = cfg.workTapeSymbols (Fin.last k) := by
  cases hq : cfg.state with
  | none => exact absurd hq hnh
  | some q =>
    have hws : wState (Fintype.card State) (encodeCleanCfg eS s c cfg) = (eS q).val + 1 := by
      rw [wState_encodeCleanCfg, hq]
    have hwc := wCatPos_encodeCleanCfg eS s hcat
    simp only [ptmForest, ptmCatCell, hws, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, hwc]
    split_ifs with hon
    · have hpos : ((cfg.workTapePos (Fin.last k) + 1).toNat - 1 : ℕ) =
          cfg.workTapePos (Fin.last k) := by
        have := hcat.1
        omega
      have hpin : 0 ≤ cfg.workTapePos (Fin.last k) ∧ cfg.workTapePos (Fin.last k) < c := by
        have := hcat.1
        omega
      have hsome := hcat.2.2 (cfg.workTapePos (Fin.last k))
      simp only [hpin, and_self, ↓reduceIte] at hsome
      cases hsy : cfg.workTapes (Fin.last k) (cfg.workTapePos (Fin.last k)) with
      | none => simp [hsy] at hsome
      | some b => simp [encodeCatTape, hpos, Cfg.workTapeSymbols, hsy]
    · have hpout : ¬ (0 ≤ cfg.workTapePos (Fin.last k) ∧ cfg.workTapePos (Fin.last k) < c) := by
        have := hcat.1
        omega
      have hnone := hcat.2.2 (cfg.workTapePos (Fin.last k))
      simp only [hpout, ↓reduceIte] at hnone
      simp [Cfg.workTapeSymbols, hnone]

/-- On any valid configuration, the `ptmForest` parent is `some (encodeVertex next)` if active, or
`some (none, encodeCatTape cfg)` if halted. -/
theorem ptmForest_parent_encodeVertex {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w : List Bool} {s c : ℕ} {cfg : Cfg (k + 1) Bool State w}
    (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k)))
    (hwin' : CleanInWindow s ((M.withCoin false).toTM.step cfg))
    (hcat' : IsBinaryCatalytic c (((M.withCoin false).toTM.step cfg).workTapes (Fin.last k))
      (((M.withCoin false).toTM.step cfg).workTapePos (Fin.last k))) :
    (ptmForest M eS w s c).parent (encodeVertex eS cfg hwin hcat) =
      if cfg.Halted then some (none, encodeCatTape c (cfg.workTapes (Fin.last k)))
      else some (encodeVertex eS ((M.withCoin false).toTM.step cfg) hwin' hcat') := by
  by_cases hh : cfg.Halted
  · simp only [eq_true hh, ↓reduceIte]
    have hst0 : wState (Fintype.card State) (encodeCleanCfg eS s c cfg) = 0 := by
      rw [wState_encodeCleanCfg, hh]
    dsimp only [LocalCatForest.parent, LocalCatForest.parentWithIdx, encodeVertex, ptmForest]
    have hstep0 : ptmStepCode M eS w.length s c (pow3Window s) true false
        (encodeCleanCfg eS s c cfg)
        (Turing.inputAt w (wInPos (Fintype.card State) w.length (encodeCleanCfg eS s c cfg)))
        ((ptmCatCell (Fintype.card State) w.length c (encodeCleanCfg eS s c cfg)).map
          (encodeCatTape c (cfg.workTapes (Fin.last k)))) = some (none, false) := by
      unfold ptmStepCode
      dsimp only
      simp only [hst0, ↓reduceIte]
    rw [hstep0]
    rfl
  · simp only [hh, ↓reduceIte]
    obtain ⟨flip, hstep, hcat_upd⟩ :=
      ptmStepCode_tracks_stepCoins M eS true false hh hwin hcat hwin' hcat'
    have hcatSym := ptmForest_catCell_map M eS hh hwin hcat
    dsimp only [LocalCatForest.parent, LocalCatForest.parentWithIdx, encodeVertex]
    rw [hcatSym]
    dsimp only [ptmForest]
    rw [wInPos_encodeCleanCfg, ← Cfg.inputSymbol_eq_inputAt, hstep]
    have hlt' := encodeCleanCfg_lt eS hwin' hcat'
    simp only [hlt', ↓reduceDIte, Option.map_some, hcat_upd]

/-! ### Forward-reachable tree containment and small-tree halting -/

/-- **Forward-reachable tree containment**: under `CatalyticPTMValid M w τ s c T`,
every coin replay `M.stepCoins coins c0` encodes to a vertex inside
`(ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))`. -/
theorem encodeVertex_mem_treeFinset {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T : ℕ}
    (hval : CatalyticPTMValid M w τ s c T) (coins : List Bool) :
    let c0 := catalyticInitNTM M.toNTM w τ
    encodeVertex eS (M.stepCoins coins c0) (hval.1 coins).1 (hval.1 coins).2 ∈
      (ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ)) := by
  obtain ⟨hinv, hhalt_all, hrest_all⟩ := hval
  intro c0
  rw [LocalCatForest.mem_treeFinset]
  suffices ∀ (rem : ℕ) (cs : List Bool),
      (M.stepCoins (cs ++ List.replicate rem false) c0).Halted →
      (ptmForest M eS w s c).InTree (encodeCatTape c (catalyticTape τ))
        (encodeVertex eS (M.stepCoins cs c0) (hinv cs).1 (hinv cs).2) by
    exact this T coins (hhalt_all _ (by simp))
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro cs hhalt
    by_cases hh : (M.stepCoins cs c0).Halted
    · have hrest : (M.stepCoins cs c0).workTapes (Fin.last k) = catalyticTape τ := hrest_all cs hh
      have hp := ptmForest_parent_encodeVertex M eS (hinv cs).1 (hinv cs).2
        (stepCoins_snoc M cs false c0 ▸ (hinv (cs ++ [false])).1)
        (stepCoins_snoc M cs false c0 ▸ (hinv (cs ++ [false])).2)
      have hp' : (ptmForest M eS w s c).parent
          (encodeVertex eS (M.stepCoins cs c0) (hinv cs).1 (hinv cs).2) =
          some (none, encodeCatTape c (catalyticTape τ)) := by
        refine hp.trans ?_
        dsimp only [c0] at hh hrest
        simp only [eq_true hh, ↓reduceIte, hrest]
      exact (ptmForest M eS w s c).inTree_of_parent hp' ((ptmForest M eS w s c).root_inTree _)
    · cases rem with
      | zero =>
        simp only [List.replicate_zero, List.append_nil] at hhalt
        exact absurd hhalt hh
      | succ rem =>
        have hnext_eq := stepCoins_snoc M cs false c0
        have hhalt' : (M.stepCoins ((cs ++ [false]) ++ List.replicate rem false) c0).Halted := by
          simpa [List.replicate_succ, List.append_assoc] using hhalt
        have hmem' := ih rem (Nat.lt_succ_self _) (cs ++ [false]) hhalt'
        have hp := ptmForest_parent_encodeVertex M eS (hinv cs).1 (hinv cs).2
          (hnext_eq ▸ (hinv (cs ++ [false])).1) (hnext_eq ▸ (hinv (cs ++ [false])).2)
        have hp' : (ptmForest M eS w s c).parent
            (encodeVertex eS (M.stepCoins cs c0) (hinv cs).1 (hinv cs).2) =
            some (encodeVertex eS ((M.withCoin false).toTM.step (M.stepCoins cs c0))
              (hnext_eq ▸ (hinv (cs ++ [false])).1) (hnext_eq ▸ (hinv (cs ++ [false])).2)) := by
          refine hp.trans ?_
          simp only [c0, hh, ↓reduceIte]
        exact (ptmForest M eS w s c).inTree_of_parent hp' (by simpa [hnext_eq] using hmem')

/-- Two configurations agree on everything transitions inspect (all fields except `output`). -/
private def CfgEquiv {k : ℕ} {State : Type} {w : List Bool}
    (c₁ c₂ : Cfg (k + 1) Bool State w) : Prop :=
  c₁.state = c₂.state ∧ c₁.inputPos = c₂.inputPos ∧
    c₁.workTapes = c₂.workTapes ∧ c₁.workTapePos = c₂.workTapePos

/-- Symmetry of `CfgEquiv`. -/
private theorem CfgEquiv.symm {k : ℕ} {State : Type} {w : List Bool}
    {c₁ c₂ : Cfg (k + 1) Bool State w} (h : CfgEquiv c₁ c₂) : CfgEquiv c₂ c₁ :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩

/-- Transitivity of `CfgEquiv`. -/
private theorem CfgEquiv.trans {k : ℕ} {State : Type} {w : List Bool}
    {c₁ c₂ c₃ : Cfg (k + 1) Bool State w} (h₁ : CfgEquiv c₁ c₂) (h₂ : CfgEquiv c₂ c₃) :
    CfgEquiv c₁ c₃ :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, h₁.2.2.2.trans h₂.2.2.2⟩

/-- `stepCoins` preserves `CfgEquiv`. -/
private theorem stepCoins_cfgEquiv {k : ℕ} {State : Type}
    (M : MultiTapePTM (k + 1) Bool State) {w : List Bool}
    {c₁ c₂ : Cfg (k + 1) Bool State w} (h : CfgEquiv c₁ c₂) (coins : List Bool) :
    CfgEquiv (M.stepCoins coins c₁) (M.stepCoins coins c₂) := by
  induction coins generalizing c₁ c₂ with
  | nil => exact h
  | cons bit coins ih =>
    rw [M.stepCoins_cons, M.stepCoins_cons]
    apply ih
    obtain ⟨hs, hip, hwt, hwp⟩ := h
    cases hq : c₁.state with
    | none =>
      have hq2 : c₂.state = none := hs.symm.trans hq
      rw [MultiTapeTM.step_of_halt hq, MultiTapeTM.step_of_halt hq2]
      exact ⟨hs, hip, hwt, hwp⟩
    | some q =>
      have hq2 : c₂.state = some q := hs.symm.trans hq
      rw [MultiTapeTM.step_of_state hq, MultiTapeTM.step_of_state hq2]
      have hsym : c₁.inputSymbol = c₂.inputSymbol := by simp [Cfg.inputSymbol, hip]
      have hws : c₁.workTapeSymbols = c₂.workTapeSymbols := by
        funext i; simp [Cfg.workTapeSymbols, hwt, hwp]
      rw [hsym, hws]
      exact ⟨rfl, by simp [Action.apply, hip], by funext i; simp [Action.apply, hwt, hwp],
        by funext i; simp [Action.apply, hwp]⟩

/-- Equal encoded vertices imply `CfgEquiv` when both configurations are blank outside
`[-s, s]`. -/
private theorem cfgEquiv_of_encodeVertex_eq {k : ℕ} {State : Type} [Fintype State]
    (eS : State ≃ Fin (Fintype.card State)) {w : List Bool} {s c : ℕ}
    {c₁ c₂ : Cfg (k + 1) Bool State w}
    (hwin1 : CleanInWindow s c₁) (hwin2 : CleanInWindow s c₂)
    (hbl1 : CleanBlankOutside s c₁) (hbl2 : CleanBlankOutside s c₂)
    (hcat1 : IsBinaryCatalytic c (c₁.workTapes (Fin.last k)) (c₁.workTapePos (Fin.last k)))
    (hcat2 : IsBinaryCatalytic c (c₂.workTapes (Fin.last k)) (c₂.workTapePos (Fin.last k)))
    (heq : encodeVertex eS c₁ hwin1 hcat1 = encodeVertex eS c₂ hwin2 hcat2) :
    CfgEquiv c₁ c₂ := by
  have hclean : encodeCleanCfg eS s c c₁ = encodeCleanCfg eS s c c₂ :=
    congrArg Fin.val (Option.some.inj (congrArg Prod.fst heq))
  have hct : encodeCatTape c (c₁.workTapes (Fin.last k)) =
      encodeCatTape c (c₂.workTapes (Fin.last k)) := congrArg Prod.snd heq
  have hst : c₁.state = c₂.state := by
    have h := congrArg (wState (Fintype.card State)) hclean
    rw [wState_encodeCleanCfg, wState_encodeCleanCfg] at h
    cases h1 : c₁.state <;> cases h2 : c₂.state <;> simp only [h1, h2] at h
    · rfl
    · omega
    · omega
    · exact congrArg some (eS.injective (Fin.ext (by omega)))
  have hip : c₁.inputPos = c₂.inputPos := Fin.ext <| by
    have h := congrArg (wInPos (Fintype.card State) w.length) hclean
    rwa [wInPos_encodeCleanCfg, wInPos_encodeCleanCfg] at h
  have hcatpos : c₁.workTapePos (Fin.last k) = c₂.workTapePos (Fin.last k) := by
    have h := congrArg (wCatPos (Fintype.card State) w.length c) hclean
    rw [wCatPos_encodeCleanCfg eS s hcat1, wCatPos_encodeCleanCfg eS s hcat2] at h
    have := hcat1.1; have := hcat2.1; omega
  have htp := congrArg (wTapes (Fintype.card State) w.length c) hclean
  rw [wTapes_encodeCleanCfg eS s hcat1, wTapes_encodeCleanCfg eS s hcat2] at htp
  have hpos1 : ∀ i : Fin k, (c₁.workTapePos i.castSucc + s).toNat < 2 * s + 1 := fun i => by
    have := hwin1 i; omega
  have hpos2 : ∀ i : Fin k, (c₂.workTapePos i.castSucc + s).toNat < 2 * s + 1 := fun i => by
    have := hwin2 i; omega
  have htp_i := Nat.ofDigits_ofFn_inj
    (fun i => packCleanTape_lt (hpos1 i) (encodeTapeContent_lt s _))
    (fun i => packCleanTape_lt (hpos2 i) (encodeTapeContent_lt s _)) htp
  refine ⟨hst, hip, funext fun i => ?_, funext fun i => ?_⟩
  · induction i using Fin.lastCases with
    | last => exact catalyticTape_eq_of_encodeCatTape_eq hcat1 hcat2 hct
    | cast j =>
      have hcnt := congrArg (unpackCleanContent s) (congrFun htp_i j)
      rw [unpackCleanContent_pack (hpos1 j), unpackCleanContent_pack (hpos2 j)] at hcnt
      funext z
      by_cases hz : z.natAbs ≤ s
      · have hp : (z + s).toNat < 2 * s + 1 := by omega
        have hd := congrArg (fun x => readCleanDigit x (z + s).toNat) hcnt
        rw [readCleanDigit_encodeTapeContent s _ hp, readCleanDigit_encodeTapeContent s _ hp,
          show (((z + s).toNat : ℕ) : ℤ) - s = z by omega] at hd
        exact symbolCode_injective hd
      · rw [hbl1 j z (by omega), hbl2 j z (by omega)]
  · induction i using Fin.lastCases with
    | last => exact hcatpos
    | cast j =>
      have hp := congrArg (unpackCleanPos s) (congrFun htp_i j)
      rw [unpackCleanPos_pack (hpos1 j), unpackCleanPos_pack (hpos2 j)] at hp
      have := hwin1 j; have := hwin2 j; omega

/-- **Prefix-local pigeonhole halting on small trees**: if all coin sequences of length `≥ T`
halt and every prefix of `coins` (with `K ≤ coins.length`) stays in `CleanInWindow s`,
`IsBinaryCatalytic c`, and `(ptmForest M eS w s c).treeFinset τFn` of cardinality `< K`, then
`M.stepCoins coins c0` is already halted. -/
theorem halted_of_small_tree_prefix {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T K : ℕ} {coins : List Bool}
    (hhalt_all : ∀ cs : List Bool, T ≤ cs.length →
      (M.stepCoins cs (catalyticInitNTM M.toNTM w τ)).Halted)
    (hwin_pref : ∀ j ≤ coins.length,
      CleanInWindow s (M.stepCoins (coins.take j) (catalyticInitNTM M.toNTM w τ)))
    (hcat_pref : ∀ j ≤ coins.length,
      IsBinaryCatalytic c
        ((M.stepCoins (coins.take j) (catalyticInitNTM M.toNTM w τ)).workTapes (Fin.last k))
        ((M.stepCoins (coins.take j) (catalyticInitNTM M.toNTM w τ)).workTapePos (Fin.last k)))
    (hmem_pref : ∀ j (hj : j ≤ coins.length),
      encodeVertex eS (M.stepCoins (coins.take j) (catalyticInitNTM M.toNTM w τ))
        (hwin_pref j hj) (hcat_pref j hj) ∈
        (ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ)))
    (hsmall : ((ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    (hK : K ≤ coins.length) :
    (M.stepCoins coins (catalyticInitNTM M.toNTM w τ)).Halted := by
  by_contra hnh
  set c0 := catalyticInitNTM M.toNTM w τ
  set F := ptmForest M eS w s c
  set τFn := encodeCatTape c (catalyticTape τ)
  let f : Fin (K + 1) → F.treeFinset τFn := fun j =>
    ⟨encodeVertex eS (M.stepCoins (coins.take j.val) c0)
      (hwin_pref j.val (by omega)) (hcat_pref j.val (by omega)),
      hmem_pref j.val (by omega)⟩
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp only [Fintype.card_coe, Fintype.card_fin]; omega)
  wlog hlt_ij : i.val < j.val generalizing i j
  · exact this j i hij.symm hfeq.symm (by omega)
  have hblank (m : ℕ) (hm : m ≤ coins.length) :
      CleanBlankOutside s (M.stepCoins (coins.take m) c0) :=
    cleanBlankOutside_of_prefix M fun r hr => by
      rw [List.take_take, Nat.min_eq_left (by simp at hr; omega)]
      exact hwin_pref r (by simp at hr; omega)
  have heq_ij : CfgEquiv (M.stepCoins (coins.take i.val) c0) (M.stepCoins (coins.take j.val) c0) :=
    cfgEquiv_of_encodeVertex_eq eS (hwin_pref i.val (by omega)) (hwin_pref j.val (by omega))
      (hblank i.val (by omega)) (hblank j.val (by omega))
      (hcat_pref i.val (by omega)) (hcat_pref j.val (by omega)) (congrArg Subtype.val hfeq)
  let pref := coins.take i.val
  let loop := (coins.take j.val).drop i.val
  have htake_eq : coins.take j.val = pref ++ loop := by
    have h1 := List.take_append_drop i.val (coins.take j.val)
    rw [List.take_take, Nat.min_eq_left hlt_ij.le] at h1
    exact h1.symm
  have hiter : ∀ r : ℕ, CfgEquiv
      (M.stepCoins (pref ++ (List.replicate r loop).flatten) c0) (M.stepCoins pref c0) := by
    intro r
    induction r with
    | zero =>
      simp only [List.replicate_zero, List.flatten_nil, List.append_nil]
      exact ⟨rfl, rfl, rfl, rfl⟩
    | succ r ih =>
      rw [show pref ++ (List.replicate (r + 1) loop).flatten =
          (pref ++ (List.replicate r loop).flatten) ++ loop by
          rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, List.append_assoc],
        M.stepCoins_append]
      have hstep := stepCoins_cfgEquiv M ih loop
      have hloop : M.stepCoins loop (M.stepCoins pref c0) = M.stepCoins (coins.take j.val) c0 := by
        rw [htake_eq, M.stepCoins_append]
      rw [hloop] at hstep
      exact hstep.trans heq_ij.symm
  have hbig_halt : (M.stepCoins (pref ++ (List.replicate T loop).flatten) c0).Halted := by
    refine hhalt_all _ ?_
    have hloop_pos : 0 < loop.length := by
      simp only [loop, List.length_drop, List.length_take]
      omega
    simp only [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
    nlinarith
  have hi_halt : (M.stepCoins pref c0).Halted := (hiter T).1.symm.trans hbig_halt
  rw [← List.take_append_drop i.val coins, M.stepCoins_append, M.stepCoins_of_halted hi_halt] at hnh
  exact hnh hi_halt

/-- **Pigeonhole halting on small trees**: under `CatalyticPTMValid M w τ s c T`, if
`|(ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))| < K`, then EVERY coin
sequence of length `≥ K` halts. -/
private theorem halted_of_small_tree {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T K : ℕ}
    (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    (coins : List Bool) (hK : K ≤ coins.length) :
    (M.stepCoins coins (catalyticInitNTM M.toNTM w τ)).Halted :=
  halted_of_small_tree_prefix M eS hval.2.1 (fun _ _ => (hval.1 _).1) (fun _ _ => (hval.1 _).2)
    (fun _ _ => encodeVertex_mem_treeFinset M eS hval _) hsmall hK

/-! ### Bounded-unwind rank oracle and exact tree-indexed transition matrix -/

/-- Bounded backward Euler-tour rank probe: walks `F.tourPrev` for at most `maxSteps` steps from
`(x, true)`, returning `some (F.unwindCount (x, true) s)` at the first `s ≤ maxSteps` hitting a
root-entering state `((none, _), true)`, or `none` if none occurs within `maxSteps` steps. -/
@[expose] def boundedRankAux {W c : ℕ} (F : LocalCatForest W c) :
    ℕ → LocalCatForest.Vertex W c × Bool → ℕ → Option ℕ
  | 0, ((v, _), d), acc => if v = none ∧ d = true then some acc else none
  | rem + 1, ((v, τ), d), acc =>
    if v = none ∧ d = true then some acc
    else boundedRankAux F rem (F.tourPrev ((v, τ), d)) (acc + if d then 1 else 0)

/-- Bounded backward Euler-tour rank probe from `(v, true)` with budget `2 * K`. -/
@[expose] def boundedRank {W c : ℕ} (F : LocalCatForest W c) (K : ℕ)
    (v : LocalCatForest.Vertex W c) : Option ℕ :=
  boundedRankAux F (2 * K) (v, true) 0

/-- Exact evaluation of `boundedRankAux` when the first root-entering state along `tourPrev`
occurs at step `t ≤ rem`. -/
private theorem boundedRankAux_spec {W c : ℕ} (F : LocalCatForest W c) :
    ∀ (rem : ℕ) (x : LocalCatForest.Vertex W c × Bool) (acc t : ℕ),
      t ≤ rem →
      LocalCatForest.tourCode (F.tourPrev^[t] x) = none ∧ (F.tourPrev^[t] x).2 = true →
      (∀ s < t, ¬ (LocalCatForest.tourCode (F.tourPrev^[s] x) = none ∧
        (F.tourPrev^[s] x).2 = true)) →
      boundedRankAux F rem x acc = some (acc + F.unwindCount x t)
  | rem, ((v, τ), d), acc, 0, _, hroot, _ => by
    rw [Function.iterate_zero_apply] at hroot
    dsimp only [LocalCatForest.tourCode] at hroot
    cases rem <;> simp only [boundedRankAux, hroot, and_self, ↓reduceIte,
      LocalCatForest.unwindCount, add_zero]
  | 0, _, _, _ + 1, hle, _, _ => by omega
  | rem + 1, ((v, τ), d), acc, t + 1, hle, hroot, hne => by
    have h0 : ¬ (v = none ∧ d = true) := hne 0 (Nat.succ_pos t)
    unfold boundedRankAux
    simp only [h0, ↓reduceIte]
    have hroot' : LocalCatForest.tourCode (F.tourPrev^[t] (F.tourPrev ((v, τ), d))) = none ∧
        (F.tourPrev^[t] (F.tourPrev ((v, τ), d))).2 = true := by
      simpa only [Function.iterate_succ_apply] using hroot
    have hne' : ∀ s < t, ¬ (LocalCatForest.tourCode
        (F.tourPrev^[s] (F.tourPrev ((v, τ), d))) = none ∧
        (F.tourPrev^[s] (F.tourPrev ((v, τ), d))).2 = true) := fun s hs => by
      simpa only [Function.iterate_succ_apply] using hne (s + 1) (Nat.succ_lt_succ hs)
    rw [boundedRankAux_spec F rem (F.tourPrev ((v, τ), d)) (acc + if d then 1 else 0) t (by omega)
      hroot' hne']
    congr 1
    have hunw : F.unwindCount ((v, τ), d) (t + 1) =
        (if d then 1 else 0) + F.unwindCount (F.tourPrev ((v, τ), d)) t := by
      clear hle hroot hne h0 hroot' hne'
      induction t with
      | zero =>
        simp only [LocalCatForest.unwindCount, Function.iterate_zero_apply, zero_add, add_zero]
        rfl
      | succ t ih =>
        rw [LocalCatForest.unwindCount, ih, LocalCatForest.unwindCount, Function.iterate_succ_apply]
        omega
    rw [hunw]
    omega

/-- For any entering tour step `t < 2 * |treeFinset τ|` with `t ≤ 2 * K`, `boundedRank F K v`
returns the exact pre-order rank of `v`. -/
theorem boundedRank_eq_some_of_mem {W c : ℕ} (F : LocalCatForest W c) {τ : Fin c → Bool}
    {v : LocalCatForest.Vertex W c} {K r t : ℕ}
    (ht : t < 2 * (F.treeFinset τ).card) (htK : t ≤ 2 * K)
    (heq : F.tourNext^[t] ((none, τ), true) = (v, true))
    (hr : F.enterCount ((none, τ), true) t = r) :
    boundedRank F K v = some r := by
  obtain ⟨hback, hne, hunw⟩ := F.tour_unwind_spec τ ht
  rw [heq] at hback hne hunw
  unfold boundedRank
  rw [boundedRankAux_spec F (2 * K) (v, true) 0 t htK (by rw [hback]; exact ⟨rfl, rfl⟩) hne,
    Nat.zero_add, hunw, hr]

/-- The unique vertex of pre-order rank `u` in `F.treeFinset τ` (or `none` if
`u ≥ |treeFinset τ|`). -/
@[expose] noncomputable def rankVertex {W c : ℕ} (F : LocalCatForest W c) (τ : Fin c → Bool)
    (u : ℕ) : Option (LocalCatForest.Vertex W c) :=
  open scoped Classical in
  if hu : u < (F.treeFinset τ).card then
    some (F.tourNext^[Classical.choose (F.existsUnique_tourStep_of_rank τ hu).exists]
      ((none, τ), true)).1
  else none

theorem rankVertex_eq_some_of_tourStep {W c : ℕ} (F : LocalCatForest W c) {τ : Fin c → Bool}
    {u t : ℕ} (ht : t < 2 * (F.treeFinset τ).card)
    (hdir : (F.tourNext^[t] ((none, τ), true)).2 = true)
    (hcnt : F.enterCount ((none, τ), true) t = u) :
    rankVertex F τ u = some (F.tourNext^[t] ((none, τ), true)).1 := by
  classical
  have hNpos : 0 < (F.treeFinset τ).card :=
    Finset.card_pos.mpr ⟨_, F.mem_treeFinset.mpr (F.root_inTree τ)⟩
  have hle := F.enterCount_mono ((none, τ), true)
    (show t ≤ 2 * (F.treeFinset τ).card - 1 by omega)
  rw [F.enterCount_full_tree] at hle
  have hu : u < (F.treeFinset τ).card := by omega
  unfold rankVertex
  simp only [hu, ↓reduceDIte]
  have huniq := F.existsUnique_tourStep_of_rank τ hu
  have hch := Classical.choose_spec huniq.exists
  have hteq : Classical.choose huniq.exists = t :=
    huniq.unique hch ⟨ht, hdir, hcnt⟩
  rw [hteq]

/-- Test whether stepping `M` from clean vertex `x = (some wCode, σ)` with coin `bit` lands on a
vertex whose `boundedRank` equals `v`. -/
@[expose] def ptmStepHitsRank {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c K : ℕ) (bit : Bool)
    (x : LocalCatForest.Vertex (ptmWCard k (Fintype.card State) w.length s c) c)
    (v : ℕ) : Bool :=
  let F := ptmForest M eS w s c
  match x.1 with
  | none => false
  | some wCode =>
    let inSym := Turing.inputAt w (wInPos (Fintype.card State) w.length wCode.val)
    let catSym := (F.catCell wCode).map x.2
    match ptmStepCode M eS w.length s c (pow3Window s) false bit wCode.val inSym catSym with
    | some (some next, flip) =>
      if hlt : next < ptmWCard k (Fintype.card State) w.length s c then
        let σ' := if flip then flipBitAt x.2 (F.catCell wCode) else x.2
        decide (boundedRank F K (some ⟨next, hlt⟩, σ') = some v)
      else false
    | _ => false

/-- The `(K + 1) × (K + 1)` `{0, 1, 2}`-valued augmented matrix of `M` on `treeFinset τ`, indexed
by Euler-tour pre-order rank `0 .. K - 1` with accepting sink column `K`. -/
@[expose] noncomputable def ptmTreeMatrix {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ) (τ : Fin c → Bool) (K : ℕ) :
    Matrix (Fin (K + 1)) (Fin (K + 1)) ℕ :=
  Matrix.of fun u v =>
    if u.val < K then
      match rankVertex (ptmForest M eS w s c) τ u.val with
      | none => 0
      | some x =>
        if v.val < K then
          (ptmStepHitsRank M eS w s c K false x v.val).toNat +
            (ptmStepHitsRank M eS w s c K true x v.val).toNat
        else
          match x.1 with
          | none => 0
          | some wCode =>
            if wState (Fintype.card State) wCode.val = 0 ∧
                wOut (Fintype.card State) wCode.val = 1 then 1 else 0
    else 0

/-- Every entry of `ptmTreeMatrix` is at most `2`. -/
theorem ptmTreeMatrix_le_two {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ) (τ : Fin c → Bool) (K : ℕ) (u v : Fin (K + 1)) :
    ptmTreeMatrix M eS w s c τ K u v ≤ 2 := by
  unfold ptmTreeMatrix
  simp only [Matrix.of_apply]
  by_cases hu : u.val < K
  · simp only [hu, ↓reduceIte]
    cases rankVertex (ptmForest M eS w s c) τ u.val with
    | none => exact Nat.zero_le 2
    | some x =>
      by_cases hv : v.val < K
      · simp only [hv, ↓reduceIte]
        cases ptmStepHitsRank M eS w s c K false x v.val <;>
          cases ptmStepHitsRank M eS w s c K true x v.val <;> decide
      · simp only [hv, ↓reduceIte]
        cases x.1 with
        | none => exact Nat.zero_le 2
        | some wCode =>
          dsimp only
          split_ifs <;> decide
  · simp only [hu, ↓reduceIte]
    exact Nat.zero_le 2

/-- Helper: on any valid configuration `cfg` whose encoded vertex lies in `treeFinset τ`,
`ptmStepHitsRank` with coin `bit` is exact (`true` iff `v` is the rank of the `bit`-successor). -/
private theorem ptmStepHitsRank_exact {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T K : ℕ}
    (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    (coins : List Bool) (bit : Bool) (v : ℕ) :
    let F := ptmForest M eS w s c
    let τFn := encodeCatTape c (catalyticTape τ)
    let c0 := catalyticInitNTM M.toNTM w τ
    let cfg := M.stepCoins coins c0
    let cfg' := M.stepCoins (coins ++ [bit]) c0
    let x := encodeVertex eS cfg (hval.1 coins).1 (hval.1 coins).2
    let x' := encodeVertex eS cfg' (hval.1 (coins ++ [bit])).1 (hval.1 (coins ++ [bit])).2
    ∀ r' t', t' < 2 * (F.treeFinset τFn).card →
      F.tourNext^[t'] ((none, τFn), true) = (x', true) →
      F.enterCount ((none, τFn), true) t' = r' →
      ptmStepHitsRank M eS w s c K bit x v = decide (r' = v) := by
  intro F τFn c0 cfg cfg' x x' r' t' ht' heq' hr'
  have hsmall' : (F.treeFinset τFn).card < K := hsmall
  have hbr := boundedRank_eq_some_of_mem (K := K) F ht' (by omega) heq' hr'
  have hwin := (hval.1 coins).1
  have hcat := (hval.1 coins).2
  have hcfg'_eq : cfg' = (M.withCoin bit).toTM.step cfg := stepCoins_snoc M coins bit c0
  have hwin' : CleanInWindow s ((M.withCoin bit).toTM.step cfg) :=
    hcfg'_eq ▸ (hval.1 (coins ++ [bit])).1
  have hcat' : IsBinaryCatalytic c (((M.withCoin bit).toTM.step cfg).workTapes (Fin.last k))
      (((M.withCoin bit).toTM.step cfg).workTapePos (Fin.last k)) :=
    hcfg'_eq ▸ (hval.1 (coins ++ [bit])).2
  by_cases hh : cfg.Halted
  · have hsame : cfg' = cfg := hcfg'_eq.trans (MultiTapeTM.step_of_halt hh)
    have hx_eq : x' = x := by simp [x', x, hsame]
    have hst0 : wState (Fintype.card State) (encodeCleanCfg eS s c cfg) = 0 := by
      rw [wState_encodeCleanCfg, hh]
    have hlt_cfg := encodeCleanCfg_lt eS hwin hcat
    simp only [ptmStepHitsRank, x, encodeVertex, ptmStepCode, hst0, ↓reduceIte,
      Bool.false_eq_true]
    rw [dite_eq_left hlt_cfg]
    change decide (boundedRank F K x = some v) = decide (r' = v)
    rw [← hx_eq, hbr]
    simp
  · obtain ⟨flip, hstep, hcat_upd⟩ :=
      ptmStepCode_tracks_stepCoins M eS false bit hh hwin hcat hwin' hcat'
    have hcatSym := ptmForest_catCell_map M eS hh hwin hcat
    unfold ptmStepHitsRank
    dsimp only [x, encodeVertex]
    rw [wInPos_encodeCleanCfg, ← Cfg.inputSymbol_eq_inputAt]
    change (match ptmStepCode M eS w.length s c (pow3Window s) false bit
        (encodeCleanCfg eS s c cfg) cfg.inputSymbol
        ((F.catCell ⟨encodeCleanCfg eS s c cfg, encodeCleanCfg_lt eS hwin hcat⟩).map
          (encodeCatTape c (cfg.workTapes (Fin.last k)))) with
      | some (some next, flip) =>
        if hlt : next < ptmWCard k (Fintype.card State) w.length s c then
          decide (boundedRank F K (some ⟨next, hlt⟩,
            if flip then flipBitAt (encodeCatTape c (cfg.workTapes (Fin.last k)))
              (F.catCell ⟨encodeCleanCfg eS s c cfg, encodeCleanCfg_lt eS hwin hcat⟩)
            else encodeCatTape c (cfg.workTapes (Fin.last k))) = some v)
        else false
      | _ => false) = _
    rw [hcatSym, hstep]
    have hlt_next := encodeCleanCfg_lt eS hwin' hcat'
    simp only [hlt_next, ↓reduceDIte]
    have hx'_eq : (some ⟨encodeCleanCfg eS s c ((M.withCoin bit).toTM.step cfg), hlt_next⟩,
        if flip then flipBitAt (encodeCatTape c (cfg.workTapes (Fin.last k)))
          (F.catCell ⟨encodeCleanCfg eS s c cfg, encodeCleanCfg_lt eS hwin hcat⟩)
        else encodeCatTape c (cfg.workTapes (Fin.last k))) = x' := by
      refine Prod.ext ?_ ?_
      · simp [x', encodeVertex, hcfg'_eq]
      · simpa [x', encodeVertex, hcfg'_eq, F, ptmForest] using hcat_upd.symm
    rw [hx'_eq, hbr]
    simp

/-- Exact accepting-indicator evaluation of the last column of `ptmTreeMatrix` at any ranked
vertex in the Euler tour. -/
theorem ptmTreeMatrix_last_eq {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c K : ℕ} {cfg : Cfg (k + 1) Bool State w}
    (hwin : CleanInWindow s cfg)
    (hcat : IsBinaryCatalytic c (cfg.workTapes (Fin.last k)) (cfg.workTapePos (Fin.last k)))
    {u : Fin K} {tu : ℕ}
    (htu : tu < 2 * ((ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))).card)
    (hteq : (ptmForest M eS w s c).tourNext^[tu]
        ((none, encodeCatTape c (catalyticTape τ)), true) =
      (encodeVertex eS cfg hwin hcat, true))
    (hcnt : (ptmForest M eS w s c).enterCount
        ((none, encodeCatTape c (catalyticTape τ)), true) tu = u.val) :
    ptmTreeMatrix M eS w s c (encodeCatTape c (catalyticTape τ)) K u.castSucc (Fin.last K) =
      if cfg.Halted ∧ cfg.output = [true] then 1 else 0 := by
  set F := ptmForest M eS w s c
  set τFn := encodeCatTape c (catalyticTape τ)
  have hrv : rankVertex F τFn u.val = some (encodeVertex eS cfg hwin hcat) := by
    rw [rankVertex_eq_some_of_tourStep F htu (by rw [hteq]) hcnt, hteq]
  have hst_iff : wState (Fintype.card State) (encodeCleanCfg eS s c cfg) = 0 ↔ cfg.Halted := by
    rw [wState_encodeCleanCfg]
    cases hq : cfg.state <;> simp [Cfg.Halted, hq]
  have hout_iff : wOut (Fintype.card State) (encodeCleanCfg eS s c cfg) = 1 ↔
      cfg.output = [true] := by
    rw [wOut_encodeCleanCfg, ← OutputSummary.ofList_eq_accept_iff]
    cases OutputSummary.ofList cfg.output <;> simp
  dsimp only [ptmTreeMatrix]
  simp only [Matrix.of_apply, Fin.val_castSucc, u.isLt, ↓reduceIte, Fin.val_last, lt_self_iff_false]
  change (match rankVertex F τFn u.val with | _ => _) = _
  rw [hrv]
  simp only [encodeVertex, hst_iff, hout_iff]

/-- Helper: inductive step counting accepting `m`-coin strings from any reachable configuration. -/
private theorem ptmTreeMatrix_mulVec_accept {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T K : ℕ}
    (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K) :
    let F := ptmForest M eS w s c
    let τFn := encodeCatTape c (catalyticTape τ)
    let A := ptmTreeMatrix M eS w s c τFn K
    let C : Matrix (Fin K) (Fin K) ℕ := Matrix.of fun u v => A u.castSucc v.castSucc
    let e : Fin K → ℕ := fun u => A u.castSucc (Fin.last K)
    ∀ (m : ℕ) (coins₀ : List Bool) (u : Fin K) (tu : ℕ),
      let cfg := M.stepCoins coins₀ (catalyticInitNTM M.toNTM w τ)
      tu < 2 * (F.treeFinset τFn).card →
      F.tourNext^[tu] ((none, τFn), true) =
        (encodeVertex eS cfg (hval.1 coins₀).1 (hval.1 coins₀).2, true) →
      F.enterCount ((none, τFn), true) tu = u.val →
      (C ^ m *ᵥ e) u = M.acceptCoinsFrom cfg m := by
  classical
  intro F τFn A C e m
  induction m with
  | zero =>
    intro coins₀ u tu cfg htu hteq hucnt
    have heu : e u = if cfg.Halted ∧ cfg.output = [true] then 1 else 0 :=
      ptmTreeMatrix_last_eq M eS (hval.1 coins₀).1 (hval.1 coins₀).2 htu hteq hucnt
    rw [pow_zero, Matrix.one_mulVec, heu]
    unfold MultiTapePTM.acceptCoinsFrom
    split_ifs with h
    · rw [Finset.filter_true_of_mem fun cs _ => by simpa [List.ofFn_zero] using h]
      simp
    · rw [Finset.filter_false_of_mem fun cs _ => by simpa [List.ofFn_zero] using h]
      simp
  | succ m ih =>
    intro coins₀ u tu cfg htu hteq hucnt
    have hrv : rankVertex F τFn u.val =
        some (encodeVertex eS cfg (hval.1 coins₀).1 (hval.1 coins₀).2) := by
      rw [rankVertex_eq_some_of_tourStep F htu (by rw [hteq]) hucnt, hteq]
    obtain ⟨rF, hrFN, tF, htF, hteqF, hcntF⟩ := F.exists_rank_of_mem_treeFinset
      (encodeVertex_mem_treeFinset M eS hval (coins₀ ++ [false]))
    obtain ⟨rT, hrTN, tT, htT, hteqT, hcntT⟩ := F.exists_rank_of_mem_treeFinset
      (encodeVertex_mem_treeFinset M eS hval (coins₀ ++ [true]))
    let vF : Fin K := ⟨rF, hrFN.trans hsmall⟩
    let vT : Fin K := ⟨rT, hrTN.trans hsmall⟩
    have hC_eq : ∀ v : Fin K, C u v = (if v = vF then 1 else 0) + (if v = vT then 1 else 0) := by
      intro v
      have hF := ptmStepHitsRank_exact M eS hval hsmall coins₀ false v.val rF tF htF
        hteqF hcntF
      have hT := ptmStepHitsRank_exact M eS hval hsmall coins₀ true v.val rT tT htT
        hteqT hcntT
      dsimp only [C, A, ptmTreeMatrix]
      simp only [Matrix.of_apply, Fin.val_castSucc, u.isLt, v.isLt, ↓reduceIte]
      change (match rankVertex F τFn u.val with | _ => _) = _
      rw [hrv]
      dsimp only
      rw [hF, hT]
      have htoNat (r : ℕ) (vr : Fin K) (hvr : vr.val = r) :
          (decide (r = v.val)).toNat = if v = vr then 1 else 0 := by
        by_cases hv : v = vr
        · subst hv
          simp [hvr]
        · have : r ≠ v.val := fun h => hv (Fin.ext (hvr.trans h).symm)
          simp [hv, this]
      rw [htoNat rF vF rfl, htoNat rT vT rfl]
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    change ∑ v : Fin K, C u v * (C ^ m *ᵥ e) v = _
    simp only [hC_eq, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [ih (coins₀ ++ [false]) vF tF htF hteqF hcntF,
      ih (coins₀ ++ [true]) vT tT htT hteqT hcntT,
      stepCoins_snoc, stepCoins_snoc, ← M.acceptCoinsFrom_succ cfg m]

/-- **Exact matrix-power acceptance count**: on any small tree `|treeFinset τ| < K` and
`L = 2 ^ Nat.clog 2 (K + 1)`, the `(i_start, K)` entry of `ptmTreeMatrix ^ L` equals
`catalyticAcceptCoins M w τ (L - 1)`. -/
private theorem ptmTreeMatrix_pow_eq_catalyticAcceptCoins {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {w τ : List Bool} {s c T K : ℕ}
    (hval : CatalyticPTMValid M w τ s c T)
    (hsmall : ((ptmForest M eS w s c).treeFinset (encodeCatTape c (catalyticTape τ))).card < K)
    {iStart : Fin K} {tStart : ℕ}
    (htStart : tStart < 2 * ((ptmForest M eS w s c).treeFinset
      (encodeCatTape c (catalyticTape τ))).card)
    (heqStart : (ptmForest M eS w s c).tourNext^[tStart]
        ((none, encodeCatTape c (catalyticTape τ)), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM w τ) (hval.1 []).1 (hval.1 []).2, true))
    (hcntStart : (ptmForest M eS w s c).enterCount
        ((none, encodeCatTape c (catalyticTape τ)), true) tStart = iStart.val) :
    let L := 2 ^ Nat.clog 2 (K + 1)
    ((ptmTreeMatrix M eS w s c (encodeCatTape c (catalyticTape τ)) K) ^ L)
        iStart.castSucc (Fin.last K) =
      catalyticAcceptCoins M w τ (L - 1) := by
  intro L
  have hLpos : 1 ≤ L := Nat.one_le_pow _ _ (by decide)
  have hlast : ∀ v : Fin (K + 1),
      ptmTreeMatrix M eS w s c (encodeCatTape c (catalyticTape τ)) K (Fin.last K) v = 0 := by
    intro v
    simp [ptmTreeMatrix]
  have hblk := (blockMatrix_pow_spec _ hlast L hLpos).2.1 iStart
  rw [hblk]
  exact ptmTreeMatrix_mulVec_accept M eS hval hsmall (L - 1) [] iStart tStart
    htStart heqStart hcntStart

/-- **Exact `CPrSPACE` decision via `ptmTreeMatrix ^ L`**: under `DecidesCatalyticallyPr M enc A s
c`, on ANY catalyst `τ` of length `c a` with `|treeFinset τ| < K` and
`L = 2 ^ Nat.clog 2 (K + 1)`, membership `a ∈ A` is equivalent to
`2 ^ (L - 2) < (ptmTreeMatrix ^ L) iStart K`. -/
theorem mem_iff_ptmTreeMatrix_threshold {α : Type} {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    {enc : α ↪ List Bool} {A : Set α} {s c : α → ℕ}
    (hdec : DecidesCatalyticallyPr M enc A s c)
    (a : α) (τ : List Bool) (hlen : τ.length = c a) {K : ℕ}
    (hsmall : ((ptmForest M eS (enc a) (s a) (c a)).treeFinset
      (encodeCatTape (c a) (catalyticTape τ))).card < K)
    {iStart : Fin K} {tStart : ℕ}
    (htStart : tStart < 2 * ((ptmForest M eS (enc a) (s a) (c a)).treeFinset
      (encodeCatTape (c a) (catalyticTape τ))).card)
    (heqStart : (ptmForest M eS (enc a) (s a) (c a)).tourNext^[tStart]
        ((none, encodeCatTape (c a) (catalyticTape τ)), true) =
      (encodeVertex eS (catalyticInitNTM M.toNTM (enc a) τ)
        ((hdec a τ hlen).choose_spec.1.1 []).1 ((hdec a τ hlen).choose_spec.1.1 []).2, true))
    (hcntStart : (ptmForest M eS (enc a) (s a) (c a)).enterCount
        ((none, encodeCatTape (c a) (catalyticTape τ)), true) tStart = iStart.val) :
    let L := 2 ^ Nat.clog 2 (K + 1)
    a ∈ A ↔ 2 ^ (L - 2) <
      ((ptmTreeMatrix M eS (enc a) (s a) (c a) (encodeCatTape (c a) (catalyticTape τ)) K) ^ L)
        iStart.castSucc (Fin.last K) := by
  intro L
  obtain ⟨hval, hyes, hno⟩ := (hdec a τ hlen).choose_spec
  set T := (hdec a τ hlen).choose
  have hNpos : 0 < ((ptmForest M eS (enc a) (s a) (c a)).treeFinset
      (encodeCatTape (c a) (catalyticTape τ))).card :=
    Finset.card_pos.mpr ⟨_, (ptmForest M eS (enc a) (s a) (c a)).mem_treeFinset.mpr
      ((ptmForest M eS (enc a) (s a) (c a)).root_inTree _)⟩
  have hK_le : K + 1 ≤ L := Nat.le_pow_clog (by decide) (K + 1)
  have hclog2 : 2 ≤ Nat.clog 2 (K + 1) := by
    have h1 : 1 < Nat.clog 2 (K + 1) := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
    omega
  have hL_ge : 4 ≤ L := (show 4 ≤ 2 ^ 2 by decide).trans (Nat.pow_le_pow_right (by decide) hclog2)
  have hhaltL : ∀ coins : List Bool, L - 1 ≤ coins.length →
      (M.stepCoins coins (catalyticInitNTM M.toNTM (enc a) τ)).Halted := fun coins hcl =>
    halted_of_small_tree M eS hval hsmall coins (by omega)
  rw [ptmTreeMatrix_pow_eq_catalyticAcceptCoins M eS hval hsmall htStart heqStart hcntStart]
  have hpow2 : 2 ^ (L - 1) = 2 * 2 ^ (L - 2) := by
    rw [show L - 1 = (L - 2) + 1 by omega, pow_succ, mul_comm]
  have hiff_T : a ∈ A ↔ 2 ^ T < 2 * catalyticAcceptCoins M (enc a) τ T := by
    constructor
    · exact hyes
    · intro hlt
      by_contra hna
      have := hno hna
      omega
  rw [hiff_T, catalyticAcceptCoins_strict_majority_iff M hval.2.1 hhaltL, hpow2]
  exact Nat.mul_lt_mul_left (by decide : 0 < 2)

/-! ### `ZMod (2 ^ bitW)` overflow bound -/

/-- Sufficient bit width for exact `ZMod (2 ^ bitW)` matrix powering of `(K + 1) × (K + 1)`
`{0, 1, 2}` matrices to power `L = 2 ^ Nat.clog 2 (K + 1)`. -/
@[expose] def ptmBitWidth (K : ℕ) : ℕ :=
  let d := Nat.clog 2 (K + 1)
  let L := 2 ^ d
  L * (d + 1) + L + 2

theorem zmod_ptmTreeMatrix_pow_val {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapePTM (k + 1) Bool State) (eS : State ≃ Fin (Fintype.card State))
    (w : List Bool) (s c : ℕ) (τ : Fin c → Bool) (K : ℕ) (u v : Fin (K + 1)) :
    let L := 2 ^ Nat.clog 2 (K + 1)
    let m := ptmBitWidth K
    ((((ptmTreeMatrix M eS w s c τ K).map (Nat.cast : ℕ → ZMod (2 ^ m))) ^ L) u v).val =
      ((ptmTreeMatrix M eS w s c τ K) ^ L) u v := by
  intro L m
  have : NeZero (2 ^ m) := ⟨(Nat.two_pow_pos m).ne'⟩
  have hmap : ((ptmTreeMatrix M eS w s c τ K).map (Nat.cast : ℕ → ZMod (2 ^ m))) ^ L =
      ((ptmTreeMatrix M eS w s c τ K) ^ L).map (Nat.castRingHom (ZMod (2 ^ m))) := by
    change ((ptmTreeMatrix M eS w s c τ K).map (Nat.castRingHom (ZMod (2 ^ m)))) ^ L = _
    exact (Matrix.map_pow (f := Nat.castRingHom (ZMod (2 ^ m)))
      (ptmTreeMatrix M eS w s c τ K) L).symm
  have hlt : ((ptmTreeMatrix M eS w s c τ K) ^ L) u v < 2 ^ m :=
    natMatrix_pow_lt_two_pow _ (ptmTreeMatrix_le_two M eS w s c τ K)
      (Nat.lt_of_le_of_lt (Nat.le_add_right _ L) (Nat.lt_add_of_pos_right (by decide))) u v
  rw [hmap, Matrix.map_apply]
  change (((ptmTreeMatrix M eS w s c τ K ^ L) u v : ℕ) : ZMod (2 ^ m)).val = _
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

end Cslib.Complexity.CatalyticStep
