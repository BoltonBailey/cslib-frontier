/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Alternation.Space
public import CslibFrontier.Computability.Complexity.Classes.AuxPDASpace.Basic
import CslibFrontier.Computability.Machines.AuxPDA.SurfaceRadix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.InSpace.NatSize
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.AlternatingQueryMachine.Compiler
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Space

/-!
# Cook's upper bound: logspace `AuxPDA` recognizers lie in `AL`

Proves the upper bound of Cook's theorem [Cook1971]: every language recognized by a logarithmic-
space auxiliary pushdown automaton (even without a halting bound on non-accepting branches) lies
in alternating logspace `AL`, and hence in `P` via `AL_subset_P`.

## Proof overview

1. By `Turing.AuxPDA.SurfaceRadix.auxPDA_accepts_iff_exists_packedRealTree`, acceptance of a
   space-`O(log n)` `AuxPDA` reduces to the existence of a realizability tree `RealTree` on the
   `S = surfBound = poly(n)` packed surface configurations.
2. A finite fixed-point argument (`nonempty_realTree_iff_realizableInRounds`) shows that `S²`
   rounds of monotone closure over `Fin S × Fin S` already reach the least fixed point of
   `RealTree`.
3. An `O(log n)`-bit `AlternatingQueryMachine` (`cookMachine`) plays the `S²`-round realizability
   game (`pushPop` existentially, `trans` universally), placing every logspace `AuxPDA` recognizer
   in `AL`.

## Main results

* `Cslib.Complexity.mem_AL_of_auxPDA_recognizesInSpace`: every logspace `AuxPDA` recognizer
  (halting not required) lies in `AL`.

## Implementation notes

* The reachable-state invariant `CookInv` is modeled as a `Prop`-valued `structure` with named
  fields rather than a nested conjunction, and `cookRank` provides a strict decreasing measure
  proving uniform halting of `cookMachine`.
* Helper abbreviations (`cookS`, `cookQueryIdx`, `cookAcceptSurf`, `cookStay`, `cookPushPop`)
  carry `M` so `k`, `StackSym`, and `State` are inferred automatically and all statements remain
  free of `let` bindings.

## References

* [S. A. Cook, *Characterizations of Pushdown Machines in Terms of Time-Bounded Computers*,
  JACM 18(1), 1971][Cook1971]
* [A. K. Chandra, D. C. Kozen, L. J. Stockmeyer, *Alternation*][ChandraKozenStockmeyer1981]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.AuxPDA _root_.Turing.AuxPDA.SurfaceRadix
  _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
open Cslib.Circuits Cslib.Circuits.Boolean

/-! ### 1. Finite fixed-point closure for `RealTree` -/

/-- `r`-round monotone closure of `RealTree` on a finite vertex type `V`. -/
private def RealizableInRounds {V : Type*} (stay : V → V → Prop)
    (pp : V → V → V → V → Prop) : ℕ → V → V → Prop
  | 0, u, v => u = v ∨ stay u v
  | r + 1, u, v =>
      RealizableInRounds stay pp r u v ∨
      (∃ u' v', pp u u' v' v ∧ RealizableInRounds stay pp r u' v') ∨
      (∃ m, RealizableInRounds stay pp r u m ∧ RealizableInRounds stay pp r m v)

private theorem realizableInRounds_le {V : Type*} {stay : V → V → Prop}
    {pp : V → V → V → V → Prop} {m n : ℕ} {u v : V} (h : m ≤ n)
    (hm : RealizableInRounds stay pp m u v) : RealizableInRounds stay pp n u v := by
  induction h with
  | refl => exact hm
  | step _ ih => exact Or.inl ih

private theorem realizableInRounds_to_realTree {V : Type*} {stay : V → V → Prop}
    {pp : V → V → V → V → Prop} {r : ℕ} {u v : V}
    (h : RealizableInRounds stay pp r u v) : Nonempty (RealTree stay pp u v) := by
  induction r generalizing u v with
  | zero => exact h.elim (fun h => h ▸ ⟨.refl u⟩) (fun hs => ⟨.stay hs⟩)
  | succ r ih =>
    rcases h with h | ⟨_, _, hpp, hsub⟩ | ⟨_, h₁, h₂⟩
    · exact ih h
    · exact (ih hsub).map (.pushPop hpp)
    · exact ⟨.trans (ih h₁).some (ih h₂).some⟩

/-- **Finite fixed-point theorem for realizability trees**: over any finite vertex type `V`, a
pair `(u, v)` has a `RealTree` (of arbitrary size) iff it appears within `|V|²` monotone rounds. -/
private theorem nonempty_realTree_iff_realizableInRounds {V : Type*} [Fintype V]
    {stay : V → V → Prop} {pp : V → V → V → V → Prop} {u v : V} :
    Nonempty (RealTree stay pp u v) ↔
      RealizableInRounds stay pp (Fintype.card V * Fintype.card V) u v := by
  classical
  refine ⟨fun ⟨T⟩ => ?_, realizableInRounds_to_realTree⟩
  let P (r : ℕ) : Finset (V × V) :=
    Finset.univ.filter fun p => RealizableInRounds stay pp r p.1 p.2
  have hsub (r : ℕ) : P r ⊆ P (r + 1) :=
    Finset.monotone_filter_right _ fun _ _ => Or.inl
  have hstab : ∃ r ≤ Fintype.card V * Fintype.card V, P r = P (r + 1) := by
    by_contra h
    push Not at h
    have hcard : ∀ j ≤ Fintype.card V * Fintype.card V + 1, j ≤ (P j).card := by
      intro j
      induction j with
      | zero => exact fun _ => Nat.zero_le _
      | succ j ih =>
        intro hj
        have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub j, h j (by omega)⟩)
        have := ih (by omega)
        omega
    have := hcard (Fintype.card V * Fintype.card V + 1) le_rfl
    have : (P (Fintype.card V * Fintype.card V + 1)).card ≤ Fintype.card V * Fintype.card V :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_prod V V)
    omega
  obtain ⟨r, hr, heq⟩ := hstab
  have hstep {a b : V} (hab : RealizableInRounds stay pp (r + 1) a b) :
      RealizableInRounds stay pp r a b := by
    have hmem : (a, b) ∈ P r := heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩
    exact (Finset.mem_filter.mp hmem).2
  have htree {a b : V} (T' : RealTree stay pp a b) : RealizableInRounds stay pp r a b := by
    induction T' with
    | refl _ => exact realizableInRounds_le (Nat.zero_le r) (Or.inl rfl)
    | stay hs => exact realizableInRounds_le (Nat.zero_le r) (Or.inr hs)
    | pushPop hpp _ ih => exact hstep (Or.inr (Or.inl ⟨_, _, hpp, ih⟩))
    | trans _ _ ihl ihr => exact hstep (Or.inr (Or.inr ⟨_, ihl, ihr⟩))
  exact realizableInRounds_le hr (htree T)

/-! ### 2. Alternating logspace realizability game -/

/-- Phases of the alternating logspace realizability game for an `AuxPDA`. -/
private inductive CookGamePhase where
  | guessAcc
  | dispatch
  | guessU'
  | guessV'
  | checkPP
  | guessM
  | splitTrans
  | done (ans : Bool)
  deriving DecidableEq

private instance : Fintype CookGamePhase where
  elems := {.guessAcc, .dispatch, .guessU', .guessV', .checkPP, .guessM, .splitTrans,
    .done false, .done true}
  complete x := by cases x with | done b => cases b <;> simp | _ => simp

/-- Abstract state of the alternating logspace realizability game (`O(log n)` bits). -/
private structure CookGameState where
  n : ℕ
  r : ℕ
  u : ℕ
  v : ℕ
  acc1 : ℕ
  acc2 : ℕ
  bitsLeft : ℕ
  phase : CookGamePhase
  savedBit : Bool

noncomputable section

private enc_structure encCookGameState : CookGameState where
  n : encNat, r : encNat, u : encNat, v : encNat, acc1 : encNat, acc2 : encNat,
  bitsLeft : encNat, phase : (encFinite CookGamePhase), savedBit : encBool

end

attribute [local fun_prop] encCookGameState_mk_budget encCookGameState_n_budget
  encCookGameState_r_budget encCookGameState_u_budget encCookGameState_v_budget
  encCookGameState_acc1_budget encCookGameState_acc2_budget encCookGameState_bitsLeft_budget
  encCookGameState_phase_budget encCookGameState_savedBit_budget

section CookGame

variable {k : ℕ} {StackSym State : Type} [Fintype StackSym] [Fintype State]

private noncomputable abbrev cookS (_ : AuxPDA k Bool StackSym State) (c n : ℕ) : ℕ :=
  surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) n (c * (Nat.log2 n + 1))

private noncomputable abbrev cookQueryIdx (_ : AuxPDA k Bool StackSym State) (c n u : ℕ) : ℕ :=
  surfQueryIdx (k := k) (StackSym := StackSym) (State' := Option State) n (c * (Nat.log2 n + 1)) u

private noncomputable abbrev cookAcceptSurf (_ : AuxPDA k Bool StackSym State) (c n u : ℕ) : Bool :=
  acceptSurfBool (k := k) (StackSym := StackSym) (State' := Option State)
    n (c * (Nat.log2 n + 1)) u

variable (M : AuxPDA k Bool StackSym State) (c : ℕ)

private abbrev cookStay (w : List Bool) (a b : Fin (cookS M c w.length)) : Prop :=
  staySurfBool M.withEmptyStackHalt w.length (c * (Nat.log2 w.length + 1)) a.val b.val
    (w.getD (cookQueryIdx M c w.length a.val) false) = true

private abbrev cookPushPop (w : List Bool) (a a' b' b : Fin (cookS M c w.length)) : Prop :=
  pushPopSurfBool M.withEmptyStackHalt w.length (c * (Nat.log2 w.length + 1))
    a.val a'.val b'.val b.val
    (w.getD (cookQueryIdx M c w.length a.val) false)
    (w.getD (cookQueryIdx M c w.length b'.val) false) = true

private noncomputable def cookQuery (st : CookGameState) : ℕ :=
  match st.phase with
  | .dispatch => cookQueryIdx M c st.n st.u
  | .checkPP => cookQueryIdx M c st.n st.acc2
  | _ => 0

private def cookHalted (st : CookGameState) : Bool :=
  match st.phase with
  | .done _ => true
  | _ => false

private def cookAccept (st : CookGameState) : Bool :=
  match st.phase with
  | .done true => true
  | _ => false

private def cookUniversal (st : CookGameState) : Bool :=
  match st.phase with
  | .splitTrans => true
  | _ => false

private noncomputable def cookNext : CookGameState × Option Bool × Bool → CookGameState
  | (st, r, ch) =>
    let bIn := r.getD false
    let s := c * (Nat.log2 st.n + 1)
    let S := cookS M c st.n
    let B := Nat.size S
    let M' := M.withEmptyStackHalt
    match st.phase with
    | .guessAcc =>
      if st.bitsLeft = 0 then
        if st.acc1 < S ∧ cookAcceptSurf M c st.n st.acc1 then
          { st with
            r := S * S
            u := startSurfID M' st.n s
            v := st.acc1
            acc1 := 0
            acc2 := 0
            bitsLeft := 0
            phase := .dispatch
            savedBit := false }
        else
          { st with phase := .done false }
      else
        { st with acc1 := 2 * st.acc1 + ch.toNat, bitsLeft := st.bitsLeft - 1 }
    | .dispatch =>
      if st.u = st.v ∨ staySurfBool M' st.n s st.u st.v bIn then
        { st with phase := .done true }
      else if st.r = 0 then
        { st with phase := .done false }
      else if !ch then
        { st with
          r := st.r - 1
          acc1 := 0
          acc2 := 0
          bitsLeft := B
          phase := .guessU'
          savedBit := bIn }
      else
        { st with
          r := st.r - 1
          acc1 := 0
          acc2 := 0
          bitsLeft := B
          phase := .guessM
          savedBit := false }
    | .guessU' =>
      if st.bitsLeft = 0 then
        { st with acc2 := 0, bitsLeft := B, phase := .guessV' }
      else
        { st with acc1 := 2 * st.acc1 + ch.toNat, bitsLeft := st.bitsLeft - 1 }
    | .guessV' =>
      if st.bitsLeft = 0 then
        { st with phase := .checkPP }
      else
        { st with acc2 := 2 * st.acc2 + ch.toNat, bitsLeft := st.bitsLeft - 1 }
    | .checkPP =>
      if st.acc1 < S ∧ st.acc2 < S ∧
          pushPopSurfBool M' st.n s st.u st.acc1 st.acc2 st.v st.savedBit bIn then
        { st with
          u := st.acc1
          v := st.acc2
          acc1 := 0
          acc2 := 0
          bitsLeft := 0
          phase := .dispatch
          savedBit := false }
      else
        { st with phase := .done false }
    | .guessM =>
      if st.bitsLeft = 0 then
        if st.acc1 < S then
          { st with phase := .splitTrans }
        else
          { st with phase := .done false }
      else
        { st with acc1 := 2 * st.acc1 + ch.toNat, bitsLeft := st.bitsLeft - 1 }
    | .splitTrans =>
      if !ch then
        { st with
          v := st.acc1
          acc1 := 0
          acc2 := 0
          bitsLeft := 0
          phase := .dispatch
          savedBit := false }
      else
        { st with
          u := st.acc1
          acc1 := 0
          acc2 := 0
          bitsLeft := 0
          phase := .dispatch
          savedBit := false }
    | .done ans => { st with phase := .done ans }

private noncomputable def cookStart (n : ℕ) : CookGameState where
  n := n
  r := 0
  u := 0
  v := 0
  acc1 := 0
  acc2 := 0
  bitsLeft := Nat.size (cookS M c n)
  phase := .guessAcc
  savedBit := false

private noncomputable def cookMachine : AlternatingQueryMachine CookGameState where
  init := cookStart M c 0
  query := cookQuery M c
  next := cookNext M c
  halted := cookHalted
  accept := cookAccept
  universal := cookUniversal

private noncomputable def cookRank (st : CookGameState) : ℕ :=
  let S := cookS M c st.n
  let B := Nat.size S
  let C := 2 * B + 5
  match st.phase with
  | .done _ => 0
  | .dispatch => st.r * C + 1
  | .checkPP => st.r * C + 2
  | .splitTrans => st.r * C + 2
  | .guessV' => st.r * C + 3 + st.bitsLeft
  | .guessM => st.r * C + 3 + st.bitsLeft
  | .guessU' => st.r * C + B + 4 + st.bitsLeft
  | .guessAcc => (S * S) * C + 2 + st.bitsLeft

/-! ### 3. State invariant and halting rank -/

/-- Invariant bounding every reachable state of `cookMachine` on inputs of length `n`. -/
private structure CookInv (n : ℕ) (st : CookGameState) : Prop where
  /-- The stored input length matches `n`. -/
  n_eq : st.n = n
  /-- Remaining round budget is at most `S²`. -/
  rounds_le : st.r ≤ cookS M c n * cookS M c n
  /-- Source surface index lies in `Fin S`. -/
  u_lt : st.u < cookS M c n
  /-- Target surface index lies in `Fin S`. -/
  v_lt : st.v < cookS M c n
  /-- Remaining bits to guess are at most `Nat.size S`. -/
  bitsLeft_le : st.bitsLeft ≤ Nat.size (cookS M c n)
  /-- First accumulator fits in `Nat.size S` bits. -/
  acc1_lt : st.acc1 < 2 ^ Nat.size (cookS M c n)
  /-- Second accumulator fits in `Nat.size S` bits. -/
  acc2_lt : st.acc2 < 2 ^ Nat.size (cookS M c n)
  /-- Phase-specific width bound on the active bit-guessing accumulator or midpoint. -/
  phase_inv : match st.phase with
    | .guessAcc | .guessU' | .guessM => st.acc1 < 2 ^ (Nat.size (cookS M c n) - st.bitsLeft)
    | .guessV' => st.acc2 < 2 ^ (Nat.size (cookS M c n) - st.bitsLeft)
    | .splitTrans => st.acc1 < cookS M c n
    | .dispatch | .checkPP | .done _ => True

private theorem cookInv_start (n : ℕ) : CookInv M c n (cookStart M c n) where
  n_eq := rfl
  rounds_le := Nat.zero_le _
  u_lt := surfBound_pos ..
  v_lt := surfBound_pos ..
  bitsLeft_le := le_rfl
  acc1_lt := Nat.two_pow_pos _
  acc2_lt := Nat.two_pow_pos _
  phase_inv := by simp [cookStart]

private theorem cookStep_preserves {w : List Bool} {st : CookGameState}
    (hinv : CookInv M c w.length st) (ch : Bool) :
    CookInv M c w.length ((cookMachine M c).step w st ch) ∧
    (cookHalted st = false →
      cookRank M c ((cookMachine M c).step w st ch) < cookRank M c st) := by
  rcases st with ⟨n, r, u, v, a1, a2, bl, ph, sb⟩
  obtain rfl : n = w.length := hinv.n_eq
  set B := Nat.size (cookS M c w.length)
  have hshift {a : ℕ} (hbl : bl ≠ 0) (ha : a < 2 ^ (B - bl)) :
      2 * a + ch.toNat < 2 ^ (B - (bl - 1)) := by
    have hbl_le : bl ≤ B := hinv.bitsLeft_le
    have hpow : 2 ^ (B - (bl - 1)) = 2 * 2 ^ (B - bl) := by
      rw [show B - (bl - 1) = (B - bl) + 1 by omega, pow_succ']
    have hch : ch.toNat ≤ 1 := by cases ch <;> decide
    omega
  have hdone (ans : Bool) : CookInv M c w.length ⟨w.length, r, u, v, a1, a2, bl, .done ans, sb⟩ :=
    ⟨rfl, hinv.rounds_le, hinv.u_lt, hinv.v_lt, hinv.bitsLeft_le, hinv.acc1_lt, hinv.acc2_lt,
      trivial⟩
  have hdisp {r' u' v' : ℕ} (hr' : r' ≤ cookS M c w.length * cookS M c w.length)
      (hu' : u' < cookS M c w.length) (hv' : v' < cookS M c w.length) :
      CookInv M c w.length ⟨w.length, r', u', v', 0, 0, 0, .dispatch, false⟩ :=
    ⟨rfl, hr', hu', hv', Nat.zero_le _, Nat.two_pow_pos _, Nat.two_pow_pos _, trivial⟩
  have hstep_live (hl : cookHalted ⟨w.length, r, u, v, a1, a2, bl, ph, sb⟩ = false) :
      (cookMachine M c).step w ⟨w.length, r, u, v, a1, a2, bl, ph, sb⟩ ch =
        cookNext M c (⟨w.length, r, u, v, a1, a2, bl, ph, sb⟩,
          w[cookQuery M c ⟨w.length, r, u, v, a1, a2, bl, ph, sb⟩]?, ch) := by
    simp only [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read,
      cookMachine, hl, Bool.false_eq_true, ↓reduceIte]
  refine ⟨?_, fun hl => ?_⟩
  · cases ph with
    | done _ => simpa [NondeterministicQueryMachine.step, cookMachine, cookHalted] using hinv
    | guessV' =>
      rw [hstep_live rfl]
      dsimp only [cookNext]
      split_ifs with hbl
      · exact ⟨rfl, hinv.rounds_le, hinv.u_lt, hinv.v_lt, hinv.bitsLeft_le, hinv.acc1_lt,
          hinv.acc2_lt, trivial⟩
      · have h := hshift hbl hinv.phase_inv
        exact ⟨rfl, hinv.rounds_le, hinv.u_lt, hinv.v_lt, (Nat.sub_le _ _).trans hinv.bitsLeft_le,
          hinv.acc1_lt, h.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)), h⟩
    | _ =>
      rw [hstep_live rfl]
      dsimp only [cookNext]
      split_ifs
      all_goals first
        | exact hdone _
        | exact hdisp le_rfl (startSurfID_lt _ _ _) ‹_ ∧ _›.1
        | exact hdisp hinv.rounds_le ‹_ ∧ _ ∧ _›.1 ‹_ ∧ _ ∧ _›.2.1
        | exact hdisp hinv.rounds_le hinv.u_lt hinv.phase_inv
        | exact hdisp hinv.rounds_le hinv.phase_inv hinv.v_lt
        | exact ⟨rfl, (Nat.sub_le _ _).trans hinv.rounds_le, hinv.u_lt, hinv.v_lt, le_rfl,
            Nat.two_pow_pos _, Nat.two_pow_pos _, by simp⟩
        | exact ⟨rfl, hinv.rounds_le, hinv.u_lt, hinv.v_lt, le_rfl, hinv.acc1_lt,
            Nat.two_pow_pos _, by simp⟩
        | exact ⟨rfl, hinv.rounds_le, hinv.u_lt, hinv.v_lt, hinv.bitsLeft_le, hinv.acc1_lt,
            hinv.acc2_lt, ‹a1 < _›⟩
        | exact (
            let h := hshift ‹bl ≠ 0› hinv.phase_inv
            ⟨rfl, hinv.rounds_le, hinv.u_lt, hinv.v_lt, (Nat.sub_le _ _).trans hinv.bitsLeft_le,
              h.trans_le (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _)), hinv.acc2_lt, h⟩)
  · rw [hstep_live hl]
    have hbl_le : bl ≤ B := hinv.bitsLeft_le
    cases ph with
    | done _ => simp [cookHalted] at hl
    | dispatch =>
      dsimp only [cookNext]
      split_ifs with h1 hr0
      all_goals simp only [cookRank]
      all_goals try omega
      all_goals
        have := Nat.le_mul_of_pos_left (2 * (cookS M c w.length).size + 5) (Nat.pos_of_ne_zero hr0)
        rw [Nat.sub_mul, one_mul]
        omega
    | _ =>
      dsimp only [cookNext]
      split_ifs <;> simp only [cookRank] <;> omega

private theorem cookReplay_inv_and_rank {w : List Bool} (choices : List Bool) (st : CookGameState)
    (hinv : CookInv M c w.length st) :
    CookInv M c w.length ((cookMachine M c).replay w choices st) ∧
    (cookRank M c st ≤ choices.length →
      cookHalted ((cookMachine M c).replay w choices st) = true) := by
  induction choices generalizing st with
  | nil =>
    exact ⟨hinv, fun h0 => by cases hp : st.phase <;> simp [cookRank, cookHalted, hp] at h0 ⊢⟩
  | cons ch rest ih =>
    obtain ⟨hstep_inv, hstep_rank⟩ := cookStep_preserves M c hinv ch
    obtain ⟨hinv', hhalt'⟩ := ih _ hstep_inv
    refine ⟨hinv', fun hle => ?_⟩
    cases hhh : cookHalted st with
    | true => rwa [NondeterministicQueryMachine.replay_of_halted _ _ hhh]
    | false =>
      have := hstep_rank hhh
      exact hhalt' (by simp only [List.length_cons] at hle; omega)

/-! ### 4. Acceptance equivalence between `cookMachine` and `RealizableInRounds` -/

/-- Exact existential bit-guessing equivalence for any phase that shifts `Nat.size S` bits into
a field and checks `< S`. -/
private theorem acceptsFrom_guessFin {w : List Bool} {P : Fin (cookS M c w.length) → Prop}
    (mk : ℕ → ℕ → CookGameState)
    (hlive : ∀ acc bl, (cookMachine M c).halted (mk acc bl) = false)
    (hex : ∀ acc bl, (cookMachine M c).universal (mk acc bl) = false)
    (hstep : ∀ acc bl (ch : Bool),
      (cookMachine M c).step w (mk acc (bl + 1)) ch = mk (2 * acc + ch.toNat) bl)
    (hbase : ∀ a, (cookMachine M c).AcceptsFrom w (mk a 0) ↔
      ∃ h : a < cookS M c w.length, P ⟨a, h⟩) :
    (cookMachine M c).AcceptsFrom w (mk 0 (Nat.size (cookS M c w.length))) ↔
      ∃ x : Fin (cookS M c w.length), P x := by
  have hloop : ∀ bl acc,
      (cookMachine M c).AcceptsFrom w (mk acc bl) ↔
        ∃ bs : List Bool, bs.length = bl ∧
          (cookMachine M c).AcceptsFrom w (mk (bs.foldl (fun v b => 2 * v + b.toNat) acc) 0) := by
    intro bl
    induction bl with
    | zero =>
      exact fun acc => ⟨fun h => ⟨[], rfl, h⟩, fun ⟨_, hl, h⟩ => by
        rw [List.length_eq_zero_iff.mp hl] at h
        exact h⟩
    | succ bl ih =>
      intro acc
      rw [AlternatingQueryMachine.acceptsFrom_iff, hlive, hex]
      simp only [Bool.false_eq_true, ↓reduceIte, hstep]
      refine ⟨fun ⟨ch, hch⟩ => ?_, fun ⟨bs, hlen, hacc⟩ => ?_⟩
      · obtain ⟨bs, hlen, hacc⟩ := (ih _).1 hch
        exact ⟨ch :: bs, by simp [hlen], hacc⟩
      · rcases bs with _ | ⟨ch, rest⟩
        · cases hlen
        · exact ⟨ch, (ih _).2 ⟨rest, Nat.succ.inj hlen, hacc⟩⟩
  rw [hloop]
  refine ⟨fun ⟨bs, _, h⟩ => let ⟨hx, hP⟩ := (hbase _).1 h; ⟨⟨_, hx⟩, hP⟩, fun ⟨x, hP⟩ => ?_⟩
  let bs := Cslib.BitString.binaryWord (Nat.size (cookS M c w.length)) x.val
  have hfb : bs.foldl (fun v b => 2 * v + b.toNat) 0 = x.val :=
    Cslib.BitString.binaryValue_binaryWord _ _
  refine ⟨bs, Cslib.BitString.length_binaryWord (lt_trans x.isLt (Nat.lt_size_self _)),
    (hbase _).2 ⟨hfb ▸ x.isLt, ?_⟩⟩
  simpa only [hfb] using hP

private theorem acceptsFrom_cookMachine_done {w : List Bool}
    (n r' u' v' a1 a2 bl : ℕ) (ans sb : Bool) :
    (cookMachine M c).AcceptsFrom w ⟨n, r', u', v', a1, a2, bl, .done ans, sb⟩ ↔ ans = true := by
  rw [AlternatingQueryMachine.acceptsFrom_iff]
  cases ans <;> simp [cookMachine, cookHalted, cookAccept]

private theorem acceptsFrom_cookMachine_existential {w : List Bool} {st : CookGameState}
    (hlive : cookHalted st = false) (hex : cookUniversal st = false) :
    (cookMachine M c).AcceptsFrom w st ↔
      ∃ ch, (cookMachine M c).AcceptsFrom w (cookNext M c (st, w[cookQuery M c st]?, ch)) := by
  rw [AlternatingQueryMachine.acceptsFrom_iff]
  simp [cookMachine, hlive, hex, NondeterministicQueryMachine.step,
    NondeterministicQueryMachine.read]

private theorem acceptsFrom_cookMachine_universal {w : List Bool} {st : CookGameState}
    (hlive : cookHalted st = false) (huniv : cookUniversal st = true) :
    (cookMachine M c).AcceptsFrom w st ↔
      ∀ ch, (cookMachine M c).AcceptsFrom w (cookNext M c (st, w[cookQuery M c st]?, ch)) := by
  rw [AlternatingQueryMachine.acceptsFrom_iff]
  simp [cookMachine, hlive, huniv, NondeterministicQueryMachine.step,
    NondeterministicQueryMachine.read]

/-- Sub-automaton specification for the `.guessU' → .guessV' → .checkPP` branch of `cookMachine`. -/
private theorem acceptsFrom_cookMachine_pushPop {w : List Bool} {r : ℕ}
    {P : Fin (cookS M c w.length) → Fin (cookS M c w.length) → Prop}
    (hdisp : ∀ a b, (cookMachine M c).AcceptsFrom w
      ⟨w.length, r, a.val, b.val, 0, 0, 0, .dispatch, false⟩ ↔ P a b)
    (u v : Fin (cookS M c w.length)) :
    (cookMachine M c).AcceptsFrom w
      ⟨w.length, r, u.val, v.val, 0, 0, Nat.size (cookS M c w.length), .guessU',
        w.getD (cookQueryIdx M c w.length u.val) false⟩ ↔
      ∃ u' v' : Fin (cookS M c w.length), cookPushPop M c w u u' v' v ∧ P u' v' := by
  let b1 := w.getD (cookQueryIdx M c w.length u.val) false
  have hgetD (q : ℕ) : w[q]?.getD false = w.getD q false := (List.getD_eq_getElem?_getD ..).symm
  refine acceptsFrom_guessFin M c
    (fun acc bl => ⟨w.length, r, u.val, v.val, acc, 0, bl, .guessU', b1⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => by simp [NondeterministicQueryMachine.step, cookMachine, cookHalted, cookNext])
    (fun a1 => ?_)
  rw [acceptsFrom_cookMachine_existential M c rfl rfl]
  simp only [cookNext, ↓reduceIte, exists_const]
  rw [acceptsFrom_guessFin M c
    (P := fun v' =>
      ∃ h1 : a1 < cookS M c w.length, cookPushPop M c w u ⟨a1, h1⟩ v' v ∧ P ⟨a1, h1⟩ v')
    (fun acc bl => ⟨w.length, r, u.val, v.val, a1, acc, bl, .guessV', b1⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => by simp [NondeterministicQueryMachine.step, cookMachine, cookHalted, cookNext])
    (fun a2 => ?_)]
  · exact ⟨fun ⟨v', h1, hpp, hP⟩ => ⟨h1, v', hpp, hP⟩, fun ⟨h1, v', hpp, hP⟩ => ⟨v', h1, hpp, hP⟩⟩
  · rw [acceptsFrom_cookMachine_existential M c rfl rfl]
    simp only [cookNext, ↓reduceIte, exists_const]
    rw [acceptsFrom_cookMachine_existential M c rfl rfl]
    simp only [cookQuery, cookNext, hgetD, exists_const]
    split_ifs with hc
    · obtain ⟨h1, h2, hpp⟩ := hc
      rw [hdisp ⟨a1, h1⟩ ⟨a2, h2⟩]
      exact ⟨fun h => ⟨h2, h1, hpp, h⟩, fun ⟨_, _, _, h⟩ => h⟩
    · rw [acceptsFrom_cookMachine_done]
      exact ⟨by simp, fun ⟨h2, h1, hpp, _⟩ => False.elim (hc ⟨h1, h2, hpp⟩)⟩

/-- Sub-automaton specification for the `.guessM → .splitTrans` branch of `cookMachine`. -/
private theorem acceptsFrom_cookMachine_trans {w : List Bool} {r : ℕ}
    {P : Fin (cookS M c w.length) → Fin (cookS M c w.length) → Prop}
    (hdisp : ∀ a b, (cookMachine M c).AcceptsFrom w
      ⟨w.length, r, a.val, b.val, 0, 0, 0, .dispatch, false⟩ ↔ P a b)
    (u v : Fin (cookS M c w.length)) :
    (cookMachine M c).AcceptsFrom w
      ⟨w.length, r, u.val, v.val, 0, 0, Nat.size (cookS M c w.length), .guessM, false⟩ ↔
      ∃ m : Fin (cookS M c w.length), P u m ∧ P m v := by
  refine acceptsFrom_guessFin M c
    (fun acc bl => ⟨w.length, r, u.val, v.val, acc, 0, bl, .guessM, false⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => by simp [NondeterministicQueryMachine.step, cookMachine, cookHalted, cookNext])
    (fun a1 => ?_)
  rw [acceptsFrom_cookMachine_existential M c rfl rfl]
  simp only [cookNext, ↓reduceIte, exists_const]
  split_ifs with h1
  · rw [acceptsFrom_cookMachine_universal M c rfl rfl]
    simp only [cookNext, Bool.forall_bool, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, hdisp u ⟨a1, h1⟩, hdisp ⟨a1, h1⟩ v]
    exact ⟨fun h => ⟨h1, h⟩, fun ⟨_, h⟩ => h⟩
  · rw [acceptsFrom_cookMachine_done]
    exact ⟨by simp, fun ⟨h1', _⟩ => False.elim (h1 h1')⟩

private theorem acceptsFrom_cookMachine_dispatch_iff {w : List Bool} (r : ℕ)
    (u v : Fin (cookS M c w.length)) :
    (cookMachine M c).AcceptsFrom w
      ⟨w.length, r, u.val, v.val, 0, 0, 0, .dispatch, false⟩ ↔
      RealizableInRounds (cookStay M c w) (cookPushPop M c w) r u v := by
  have hgetD (q : ℕ) : w[q]?.getD false = w.getD q false := (List.getD_eq_getElem?_getD ..).symm
  induction r generalizing u v with
  | zero =>
    rw [acceptsFrom_cookMachine_existential M c rfl rfl]
    by_cases hbase : u.val = v.val ∨ cookStay M c w u v
    · simp only [cookQuery, cookNext, hgetD, hbase, ↓reduceIte, exists_const,
        acceptsFrom_cookMachine_done, RealizableInRounds, hbase.imp Fin.ext id]
    · simp only [cookQuery, cookNext, hgetD, hbase, ↓reduceIte, exists_const,
        acceptsFrom_cookMachine_done, Bool.false_eq_true, false_iff, RealizableInRounds]
      rintro (rfl | hs)
      · exact hbase (Or.inl rfl)
      · exact hbase (Or.inr hs)
  | succ r ih =>
    rw [acceptsFrom_cookMachine_existential M c rfl rfl]
    by_cases hbase : u.val = v.val ∨ cookStay M c w u v
    · simp only [cookQuery, cookNext, hgetD, hbase, ↓reduceIte, exists_const,
        acceptsFrom_cookMachine_done, true_iff]
      exact realizableInRounds_le (Nat.zero_le _) (hbase.imp Fin.ext id)
    · simp only [cookQuery, cookNext, hgetD, hbase, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel, Bool.exists_bool, Bool.not_false, Bool.not_true,
        Bool.false_eq_true, acceptsFrom_cookMachine_pushPop M c ih u v,
        acceptsFrom_cookMachine_trans M c ih u v, RealizableInRounds]
      refine ⟨fun h => Or.inr h, ?_⟩
      rintro (hprev | hpp' | htr')
      · exact Or.inr ⟨u, realizableInRounds_le (Nat.zero_le r) (Or.inl rfl), hprev⟩
      · exact Or.inl hpp'
      · exact Or.inr htr'

private theorem acceptsFrom_cookMachine_iff {w : List Bool}
    (hs : M.RunsInSpace w (c * (Nat.log2 w.length + 1))) :
    M.Accepts w ↔ (cookMachine M c).AcceptsFrom w (cookStart M c w.length) := by
  set S := cookS M c w.length
  set M' := M.withEmptyStackHalt
  set s := c * (Nat.log2 w.length + 1)
  have hrt := auxPDA_accepts_iff_exists_packedRealTree M w hs
  dsimp only at hrt
  rw [hrt]
  refine (acceptsFrom_guessFin M c
    (fun acc bl => ⟨w.length, 0, 0, 0, acc, 0, bl, .guessAcc, false⟩)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ _ => by simp [NondeterministicQueryMachine.step, cookMachine, cookHalted, cookNext])
    (fun a1 => ?_)).symm
  rw [acceptsFrom_cookMachine_existential M c rfl rfl]
  simp only [cookNext, ↓reduceIte, exists_const]
  split_ifs with hc
  · obtain ⟨h1, hacc⟩ := hc
    rw [acceptsFrom_cookMachine_dispatch_iff M c (S * S)
      ⟨startSurfID M' w.length s, startSurfID_lt M' w.length s⟩ ⟨a1, h1⟩,
      show S * S = Fintype.card (Fin S) * Fintype.card (Fin S) by simp,
      ← nonempty_realTree_iff_realizableInRounds]
    exact ⟨fun h => ⟨h1, hacc, h⟩, fun ⟨_, _, h⟩ => h⟩
  · rw [acceptsFrom_cookMachine_done]
    exact ⟨by simp, fun ⟨h1, hacc, _⟩ => False.elim (hc ⟨h1, hacc⟩)⟩

/-! ### 5. Logspace computability of `cookMachine` components -/

private theorem cookQuery_inSpace :
    ComputableInSpaceWithOutput (cookMachine M c).query encCookGameState encNat
      fun st => (encCookGameState st).length := by
  have hid := budget_id (enc := encCookGameState) (.refl _)
  have hn := encCookGameState_n_budget hid
  have := surfQueryIdx_inSpace (k := k) (StackSym := StackSym) (State' := Option State) c hn
    (encCookGameState_u_budget hid)
  have := surfQueryIdx_inSpace (k := k) (StackSym := StackSym) (State' := Option State) c hn
    (encCookGameState_acc2_budget hid)
  clear hid hn
  refine (ComputableInSpaceWithOutput.finite_cases (input := encCookGameState)
    (tag := fun st : CookGameState => st.phase) (by space)
    (branch := fun ph st => cookQuery M c { st with phase := ph }) fun ph => ?_).of_enc_eq
      fun _ => rfl
  cases ph <;> dsimp only [cookQuery, cookQueryIdx] <;> space

private theorem cookHalted_inSpace :
    ComputableInSpaceWithOutput (cookMachine M c).halted encCookGameState encBool
      fun st => (encCookGameState st).length := by
  have hph := encCookGameState_phase_budget (budget_id (enc := encCookGameState) (.refl _))
  exact (budget_finite (encC := encBool) (fun p : CookGamePhase => match p with
    | .done _ => true | _ => false) hph).of_enc_eq fun _ => rfl

private theorem cookAccept_inSpace :
    ComputableInSpaceWithOutput (cookMachine M c).accept encCookGameState encBool
      fun st => (encCookGameState st).length := by
  have hph := encCookGameState_phase_budget (budget_id (enc := encCookGameState) (.refl _))
  exact (budget_finite (encC := encBool) (fun p : CookGamePhase => match p with
    | .done true => true | _ => false) hph).of_enc_eq fun _ => rfl

private theorem cookUniversal_inSpace :
    ComputableInSpaceWithOutput (cookMachine M c).universal encCookGameState encBool
      fun st => (encCookGameState st).length := by
  have hph := encCookGameState_phase_budget (budget_id (enc := encCookGameState) (.refl _))
  exact (budget_finite (encC := encBool) (fun p : CookGamePhase => match p with
    | .splitTrans => true | _ => false) hph).of_enc_eq fun _ => rfl

private theorem cookNext_inSpace :
    ComputableInSpaceWithOutput (cookMachine M c).next
      (encProd encCookGameState NondeterministicQueryMachine.encReadChoice) encCookGameState
      fun p => (encProd encCookGameState NondeterministicQueryMachine.encReadChoice p).length := by
  let E := encProd encCookGameState NondeterministicQueryMachine.encReadChoice
  have hst :=
    ComputableInSpaceWithOutput.fst encCookGameState NondeterministicQueryMachine.encReadChoice
  have hn := encCookGameState_n_budget hst
  have hu := encCookGameState_u_budget hst
  have hv := encCookGameState_v_budget hst
  have ha1 := encCookGameState_acc1_budget hst
  have ha2 := encCookGameState_acc2_budget hst
  have := surfBound_inSpace k (Fintype.card (Option State)) (Fintype.card StackSym) c hn
  have := startSurfID_inSpace M.withEmptyStackHalt c hn
  have := acceptSurfBool_inSpace (k := k) (StackSym := StackSym) (State' := Option State) c hn ha1
  have hbIn : ComputableInSpaceWithOutput (fun ⟨_, r, _⟩ => r.getD false)
      E encBool fun p => (E p).length := by space
  have hstay : ComputableInSpaceWithOutput (fun ⟨st, r, _⟩ =>
      staySurfBool M.withEmptyStackHalt st.n (c * (Nat.log2 st.n + 1))
        st.u st.v (r.getD false)) E encBool fun p => (E p).length :=
    (budget_ite hbIn (staySurfBool_inSpace M.withEmptyStackHalt c true hn hu hv)
      (staySurfBool_inSpace M.withEmptyStackHalt c false hn hu hv)).of_enc_eq fun ⟨_, r, _⟩ => by
        rcases r with _ | _ | _ <;> rfl
  have hpp : ComputableInSpaceWithOutput (fun ⟨st, r, _⟩ =>
      pushPopSurfBool M.withEmptyStackHalt st.n (c * (Nat.log2 st.n + 1))
        st.u st.acc1 st.acc2 st.v st.savedBit (r.getD false))
      E encBool fun p => (E p).length :=
    (budget_ite
      (by space : ComputableInSpaceWithOutput (fun p : CookGameState × Option Bool × Bool =>
        p.1.savedBit) E encBool fun p => (E p).length)
      (budget_ite hbIn (pushPopSurfBool_inSpace M.withEmptyStackHalt c true true hn hu ha1 ha2 hv)
        (pushPopSurfBool_inSpace M.withEmptyStackHalt c true false hn hu ha1 ha2 hv))
      (budget_ite hbIn (pushPopSurfBool_inSpace M.withEmptyStackHalt c false true hn hu ha1 ha2 hv)
        (pushPopSurfBool_inSpace M.withEmptyStackHalt c false false hn hu ha1 ha2 hv))).of_enc_eq
      fun ⟨st, r, _⟩ => by
        dsimp only
        cases st.savedBit <;> rcases r with _ | _ | _ <;> rfl
  clear hst hn hu hv ha1 ha2 hbIn
  refine (ComputableInSpaceWithOutput.finite_cases (input := E)
    (tag := fun p : CookGameState × Option Bool × Bool => p.1.phase) (by space)
    (branch := fun ph p => cookNext M c ({ p.1 with phase := ph }, p.2))
    fun ph => ?_).of_enc_eq fun _ => rfl
  cases ph <;> dsimp only [cookNext, cookS, cookAcceptSurf] <;> space

private theorem cookStart_inSpace {α : Type} (enc : α ↪ List Bool) :
    ComputableInSpaceWithOutput (fun a => cookStart M c (enc a).length)
      enc encCookGameState (fun a => Nat.log2 (enc a).length + 1) := by
  have hn := inputLength_inSpace enc
  have := surfBound_inSpace k (Fintype.card (Option State)) (Fintype.card StackSym) c hn
  space [cookStart, cookS]

end CookGame

/-! ### 6. Main upper bound: `AuxPDA` logspace recognizers lie in `AL` -/

/-- **Every logarithmic-space `AuxPDA` recognizer lies in `AL`** (even without a halting
assumption on non-accepting branches): `S²`-round finite realizability closure on the `poly(n)`
packed surface configurations is played by an `O(log n)`-bit `AlternatingQueryMachine`. -/
theorem mem_AL_of_auxPDA_recognizesInSpace {α : Type} {enc : α ↪ List Bool}
    {k : ℕ} {StackSym State : Type} [Finite StackSym] [Finite State]
    {M : AuxPDA k Bool StackSym State} {A : Set α} {c : ℕ}
    (h : M.RecognizesInSpace enc A fun a => c * (Nat.log2 (enc a).length + 1)) :
    A ∈ AL enc := by
  classical
  let := Fintype.ofFinite StackSym
  let := Fintype.ofFinite State
  obtain ⟨K, hK⟩ := size_poly_le_mul_log
    (polynomiallyBounded_surfBound k (Fintype.card (Option State)) (Fintype.card StackSym) c)
  -- Every reachable `CookGameState` has `O(log n)` encoded bit length.
  have hsize : ∃ C, ∀ a (choices : List Bool),
      (encCookGameState ((cookMachine M c).replay (enc a) choices
        (cookStart M c (enc a).length))).length ≤
        C * (Nat.log2 (enc a).length + 1) := by
    let cPh := Finset.univ.sup fun p : CookGamePhase => (encFinite CookGamePhase p).length
    refine ⟨100 * (K + 2) + 4 * cPh + 64, fun a choices => ?_⟩
    obtain ⟨hinv, -⟩ := cookReplay_inv_and_rank M c choices _ (cookInv_start M c (enc a).length)
    set st := (cookMachine M c).replay (enc a) choices (cookStart M c (enc a).length)
    set n := (enc a).length
    set S := cookS M c n
    set L := Nat.log2 n + 1
    have hL : 1 ≤ L := Nat.succ_pos _
    have hB_le : Nat.size S ≤ K * L := by simpa only [← Nat.log2_eq_log_two] using hK n
    have hsz {x : ℕ} (hx : x < 2 ^ Nat.size S) : (encNat x).length ≤ K * L := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact (Nat.size_le.mpr hx).trans hB_le
    have hsz_n : (encNat st.n).length ≤ L := by
      simpa [hinv.n_eq, encNat_apply, Nat.size_eq_bits_len, Nat.size_le] using
        Nat.lt_log2_self (n := n)
    have hsz_u := hsz (lt_trans hinv.u_lt (Nat.lt_size_self S))
    have hsz_v := hsz (lt_trans hinv.v_lt (Nat.lt_size_self S))
    have hsz_a1 := hsz hinv.acc1_lt
    have hsz_a2 := hsz hinv.acc2_lt
    have hsz_bl :=
      hsz (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right two_pos hinv.bitsLeft_le))
    have hsz_r : (encNat st.r).length ≤ 2 * (K * L) := by
      rw [encNat_apply, Nat.size_eq_bits_len, Nat.size_le]
      have hlt : S * S < 2 ^ (2 * Nat.size S) := by
        rw [Nat.two_mul, pow_add]
        exact Nat.mul_lt_mul'' (Nat.lt_size_self S) (Nat.lt_size_self S)
      exact (lt_of_le_of_lt hinv.rounds_le hlt).trans_le (Nat.pow_le_pow_right two_pos (by omega))
    have hph_len : (encFinite CookGamePhase st.phase).length ≤ cPh :=
      Finset.le_sup (f := fun p => (encFinite CookGamePhase p).length) (Finset.mem_univ st.phase)
    have hlin : 2 * L + 2 * (2 * (K * L)) + 10 * (K * L) + 2 * cPh + 16 ≤
        (100 * (K + 2) + 4 * cPh + 64) * L := by nlinarith
    enc_len [encCookGameState_apply, encBool_apply, List.length_singleton]
  -- Compile `cookMachine` into an alternating logspace machine.
  exact AlternatingQueryMachine.exists_decidesInSpace (cookMachine M c)
    (cookQuery_inSpace M c) (cookNext_inSpace M c) (cookHalted_inSpace M c)
    (cookAccept_inSpace M c) (cookUniversal_inSpace M c)
    (fun a => cookStart M c (enc a).length)
    (fun a => cookRank M c (cookStart M c (enc a).length))
    (fun a choices hlen => (cookReplay_inv_and_rank M c choices _
      (cookInv_start M c (enc a).length)).2 hlen)
    (fun a => (h a).2.trans (acceptsFrom_cookMachine_iff M c (h a).1))
    (fun a => Nat.log2 (enc a).length + 1) (fun _ => le_rfl)
    (cookStart_inSpace M c enc) hsize

end Cslib.Complexity
