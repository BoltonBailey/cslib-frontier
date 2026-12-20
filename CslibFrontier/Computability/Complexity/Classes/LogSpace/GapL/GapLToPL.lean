/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.Basic
import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.BranchSucc
import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.PLToGapL
import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.QueryMachineProb
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Counting.Execution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direction 2 of Allender–Ogihara: `(GapL > 0) ⊆ PL`

Proves that every language defined by a strict inequality `f₂ a < f₁ a` between two `#L`
functions belongs to native unbounded-error probabilistic logarithmic space (`Cslib.Complexity.PL`)
[AllenderOgihara1996].

## Main results

* `Cslib.Complexity.mem_PL_of_exists_SharpL_lt`: if `f₁, f₂ ∈ SharpL enc` and
  `∀ a, a ∈ A ↔ f₂ a < f₁ a`, then `A ∈ PL enc`.

## Implementation notes

* **Compact branch successor**: Each transition occurrence index `idx < 2 ^ b` of a counting
  machine `M` induces a deterministic machine `branchTM M idx` (halting rejecting via
  `rejectAction` when `idx` is out of bounds), whose compact-graph successor `branchSuccID` is
  logspace-computable via `Cslib.findCode`.
* **Uniform polynomial clock**: `acceptCount_polyClock_eq` upgrades any `CountsInLogSpace`
  machine to a uniform polynomial clock `polyClock d |enc a|` matching its accepting count.
* **Bias-comparing query machine (`gapPosNQM`)**: Starting from mode `0`, an initial fair coin
  chooses mode `1` (simulate `M₁` with positive sign `+1` toward `mode = 4`) or mode `2`
  (simulate `M₂` with negative sign `-1` toward `mode = 5`). Each macro-step draws `b` coin bits
  to select an occurrence index `acc < 2 ^ b`; halted accepting states decay by `1 / 2` per
  remaining coin, while rejecting/out-of-bounds branches jump to the fair-coin tie mode `3`
  (acceptance probability `1 / 2`, zero bias).
* **Exact root bias**: `gapPosNQM_root_bias` proves
  `2 * nqmProb - 1 = (f₁ a - f₂ a) / 2 ^ (b * T₀ + 1)`, so strict positivity `0 < f₁ a - f₂ a`
  matches strict-majority acceptance of the compiled native fair-coin machine `Native.table` via
  `table_acceptCoins_ratio`.

## References

* [E. Allender, M. Ogihara, *Relationships among PL, #L, and the determinant*, RAIRO Theoretical
  Informatics and Applications 30(1):1–21, 1996][AllenderOgihara1996]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeCTM _root_.Turing.MultiTapeTM
  _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
    _root_.Turing.MultiTapeNTM.ConfigurationGraph
  _root_.Turing.NondeterministicQueryMachine

/-! ### `GapL`-positivity fair-coin query machine and step invariants -/

/-- Registers of the `GapL`-positivity fair-coin query machine comparing two `#L` machines. -/
private structure GapPosState where
  /-- Mode: `0` start, `1` simulate `M₁`, `2` simulate `M₂`, `3` coin, `4` accept, `5` reject. -/
  mode : ℕ
  /-- Radix for `M₁`. -/
  radix1 : ℕ
  /-- Radix for `M₂`. -/
  radix2 : ℕ
  /-- Input length `n`. -/
  len : ℕ
  /-- Current compact configuration ID (in `M₁` for mode `1`, `M₂` for mode `2`). -/
  id : ℕ
  /-- Remaining binary choices in the `b * T₀` simulation budget. -/
  rem : ℕ
  /-- Current bit index `0 .. b - 1` within the current macro-step. -/
  sub : ℕ
  /-- Accumulated branch index `0 .. 2 ^ b - 1` within the current macro-step. -/
  acc : ℕ

private enc_structure encGapPosState : GapPosState where
  mode : encNat, radix1 : encNat, radix2 : encNat, len : encNat,
  id : encNat, rem : encNat, sub : encNat, acc : encNat

/-- Initial register state of `gapPosNQM` for input length `n` and macro-step budget `T₀`. -/
private noncomputable def gapPosStart (S₁ S₂ : Type) [Fintype S₁] [Fintype S₂]
    (b c₁ c₂ T₀ n : ℕ) : GapPosState :=
  ⟨0, radix (radixExponent S₁ c₁) n, radix (radixExponent S₂ c₂) n, n, 0, b * T₀, 0, 0⟩

/-- Single-machine step helper shared by modes `1` (`doneMode = 4`, positive bias) and `2`
(`doneMode = 5`, negative bias). -/
private noncomputable def gapSimStep {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) (b doneMode B : ℕ)
    (s : GapPosState) (sym : Option Bool) (bit : Bool) : GapPosState :=
  if s.rem = 0 then
    if bad (k := k) (State := State) B s.len s.id then { s with mode := doneMode }
    else { s with mode := 3 }
  else if readRegisters (k := k) B s.id .control = stateCode (none : Option State) then
    if bad (k := k) (State := State) B s.len s.id && !bit then { s with rem := s.rem - 1 }
    else { s with mode := 3 }
  else
    let acc' := 2 * s.acc + bit.toNat
    if s.sub + 1 < b then { s with rem := s.rem - 1, sub := s.sub + 1, acc := acc' }
    else { s with
      id := branchSuccIDBound M (2 ^ b) B s.len s.id sym acc'
      rem := s.rem - 1
      sub := 0
      acc := 0 }

private theorem gapSimStep_budget {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) (b doneMode : ℕ)
    {β : Type} {encB : β ↪ List Bool} {SB : β → ℕ}
    {B : β → ℕ} {s : β → GapPosState} {sym : β → Option Bool} {bit : β → Bool}
    (hB : ComputableInSpaceWithOutput B encB encNat SB)
    (hs : ComputableInSpaceWithOutput s encB encGapPosState SB)
    (hsym : ComputableInSpaceWithOutput sym encB (encSilentOption encBool) SB)
    (hbit : ComputableInSpaceWithOutput bit encB encBool SB) :
    ComputableInSpaceWithOutput (fun x => gapSimStep M b doneMode (B x) (s x) (sym x) (bit x))
      encB encGapPosState SB := by
  have := bad_budget (k := k) (State := State) hB (encGapPosState_len_budget hs)
    (encGapPosState_id_budget hs)
  have := readRegisters_budget (k := k) hB (encGapPosState_id_budget hs) .control
  have hbitNat : ComputableInSpaceWithOutput (fun x => (bit x).toNat) encB encNat SB :=
    budget_finite (encC := encNat) Bool.toNat hbit
  have := branchSuccIDBound_budget M (2 ^ b) hB (encGapPosState_len_budget hs)
    (encGapPosState_id_budget hs) hsym
    (by space : ComputableInSpaceWithOutput (fun x => 2 * (s x).acc + (bit x).toNat) encB encNat SB)
  space [gapSimStep]

/-- Transition function of `gapPosNQM` on unpacked state, read symbol, and coin bit. -/
private noncomputable def gapPosNext {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) (b : ℕ)
    (s : GapPosState) (sym : Option Bool) (bit : Bool) : GapPosState :=
  if s.mode = 0 then
    if bit then { s with mode := 2, id := startID M₂.toNTM s.radix2, sub := 0, acc := 0 }
    else { s with mode := 1, id := startID M₁.toNTM s.radix1, sub := 0, acc := 0 }
  else if s.mode = 1 then gapSimStep M₁ b 4 s.radix1 s sym bit
  else if s.mode = 2 then gapSimStep M₂ b 5 s.radix2 s sym bit
  else if s.mode = 3 then
    if bit then { s with mode := 4 } else { s with mode := 5 }
  else s

/-- Fair-coin binary-choice query machine comparing `f₁` (`M₁`) against `f₂` (`M₂`) with bias
`(f₁(w) - f₂(w)) / 2 ^ (b * T₀ + 1)`. -/
private noncomputable def gapPosNQM {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]
    (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂) (b : ℕ) :
    NondeterministicQueryMachine GapPosState where
  init := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
  query s :=
    if s.mode = 1 then queryIndex (k := k₁) s.radix1 s.id
    else queryIndex (k := k₂) s.radix2 s.id
  next := fun (s, sym, bit) => gapPosNext M₁ M₂ b s sym bit
  halted s := decide (4 ≤ s.mode)
  accept s := decide (s.mode = 4)

/-- Register invariant preserved along every run of `gapPosNQM` from initial state `s`. -/
private structure GapPosInv (k₁ k₂ b : ℕ) (s t : GapPosState) : Prop where
  radix1_eq : t.radix1 = s.radix1
  radix2_eq : t.radix2 = s.radix2
  len_eq : t.len = s.len
  mode_le : t.mode ≤ 5
  id_lt : t.id < max (vertexBound (k := k₁) s.radix1) (vertexBound (k := k₂) s.radix2)
  rem_le : t.rem ≤ s.rem
  sub_le : t.sub ≤ b
  acc_lt : t.acc < 2 ^ t.sub

/-- Outcome classification for one `gapSimStep` mode transition. -/
private def GapSimModeStep (doneMode : ℕ) (s u : GapPosState) : Prop :=
  u.mode = doneMode ∨ u.mode = 3 ∨ (u.mode = s.mode ∧ s.rem ≠ 0 ∧ u.rem = s.rem - 1)

section GapPosInvariants

variable {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]

private theorem gapPosNQM_halts_mode3 (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    (b : ℕ) (w : List Bool) (s : GapPosState) (hm : s.mode = 3) (choices : List Bool)
    (hlen : 1 ≤ choices.length) :
    (gapPosNQM M₁ M₂ b).halted ((gapPosNQM M₁ M₂ b).replay w choices s) = true := by
  cases choices with
  | nil => simp at hlen
  | cons bit rest =>
    rw [NondeterministicQueryMachine.replay_cons]
    have hstep : (gapPosNQM M₁ M₂ b).halted ((gapPosNQM M₁ M₂ b).step w s bit) = true := by
      cases bit <;> simp [NondeterministicQueryMachine.step, gapPosNQM, gapPosNext, hm]
    rw [NondeterministicQueryMachine.replay_of_halted _ _ hstep]
    exact hstep

private theorem gapPosNQM_step_mode1 (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    (b : ℕ) (w : List Bool) {s : GapPosState} (hm : s.mode = 1) (bit : Bool) :
    (gapPosNQM M₁ M₂ b).step w s bit =
      gapSimStep M₁ b 4 s.radix1 s w[queryIndex (k := k₁) s.radix1 s.id]? bit := by
  simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, gapPosNQM,
    gapPosNext, hm]

private theorem gapPosNQM_step_mode2 (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    (b : ℕ) (w : List Bool) {s : GapPosState} (hm : s.mode = 2) (bit : Bool) :
    (gapPosNQM M₁ M₂ b).step w s bit =
      gapSimStep M₂ b 5 s.radix2 s w[queryIndex (k := k₂) s.radix2 s.id]? bit := by
  simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, gapPosNQM,
    gapPosNext, hm]

private theorem gapSimStep_radix {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) (b doneMode B : ℕ) (s : GapPosState) (sym : Option Bool)
    (bit : Bool) :
    (gapSimStep M b doneMode B s sym bit).radix1 = s.radix1 ∧
      (gapSimStep M b doneMode B s sym bit).radix2 = s.radix2 := by
  unfold gapSimStep
  split_ifs <;> exact ⟨rfl, rfl⟩

private theorem gapSimStep_mode {k : ℕ} {State : Type} [Fintype State]
    (M : MultiTapeCTM k Bool State) (b doneMode B : ℕ) (s : GapPosState) (sym : Option Bool)
    (bit : Bool) :
    GapSimModeStep doneMode s (gapSimStep M b doneMode B s sym bit) := by
  unfold gapSimStep GapSimModeStep
  split_ifs <;> simp_all

private theorem gapSimStep_inv {k : ℕ} {S : Type} [Fintype S]
    (M : MultiTapeCTM k Bool S) (b doneMode : ℕ) (hdone : doneMode ≤ 5)
    {s t : GapPosState} (ht : GapPosInv k₁ k₂ b s t)
    (rB : ℕ) (hB : 0 < rB)
    (hvb : vertexBound (k := k) rB ≤
      max (vertexBound (k := k₁) s.radix1) (vertexBound (k := k₂) s.radix2))
    (sym : Option Bool) (bit : Bool) :
    GapPosInv k₁ k₂ b s (gapSimStep M b doneMode rB t sym bit) := by
  unfold gapSimStep
  split_ifs with hr0 _ _ _ hlt
  · exact { ht with mode_le := hdone }
  · exact { ht with mode_le := by simp }
  · exact { ht with rem_le := (Nat.sub_le _ _).trans ht.rem_le }
  · exact { ht with mode_le := by simp }
  · dsimp only
    have hsub_le : t.sub + 1 ≤ b := by omega
    refine { ht with rem_le := (Nat.sub_le _ _).trans ht.rem_le, sub_le := hsub_le, acc_lt := ?_ }
    have hbit : bit.toNat ≤ 1 := by cases bit <;> decide
    have hacc := ht.acc_lt
    simp only
    rw [pow_succ']
    omega
  · exact { ht with
      id_lt := lt_of_lt_of_le (branchSuccIDBound_lt M (2 ^ b) hB _ _ _ _) hvb
      rem_le := (Nat.sub_le _ _).trans ht.rem_le
      sub_le := Nat.zero_le b
      acc_lt := by simp }

private theorem gapPosNQM_halts_sim (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    (b : ℕ) (w : List Bool) (r : ℕ) (s : GapPosState) (hm : s.mode = 1 ∨ s.mode = 2)
    (hr : s.rem ≤ r) :
    ∀ choices : List Bool, r + 2 ≤ choices.length →
      (gapPosNQM M₁ M₂ b).halted ((gapPosNQM M₁ M₂ b).replay w choices s) = true := by
  intro choices hlen
  cases choices with
  | nil => simp at hlen
  | cons bit rest =>
    rw [NondeterministicQueryMachine.replay_cons]
    have hrest : r + 1 ≤ rest.length := by
      simp only [List.length_cons] at hlen
      omega
    have hstep_branch :
        4 ≤ ((gapPosNQM M₁ M₂ b).step w s bit).mode ∨
        ((gapPosNQM M₁ M₂ b).step w s bit).mode = 3 ∨
        ((((gapPosNQM M₁ M₂ b).step w s bit).mode = 1 ∨
            ((gapPosNQM M₁ M₂ b).step w s bit).mode = 2) ∧
          s.rem ≠ 0 ∧ ((gapPosNQM M₁ M₂ b).step w s bit).rem = s.rem - 1) := by
      rcases hm with hm | hm
      · rw [gapPosNQM_step_mode1 M₁ M₂ b w hm]
        rcases gapSimStep_mode M₁ b 4 s.radix1 s _ bit with h | h | ⟨hu, hr0, hsub⟩
        · rw [h]
          exact Or.inl le_rfl
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨Or.inl (hu.trans hm), hr0, hsub⟩)
      · rw [gapPosNQM_step_mode2 M₁ M₂ b w hm]
        rcases gapSimStep_mode M₂ b 5 s.radix2 s _ bit with h | h | ⟨hu, hr0, hsub⟩
        · rw [h]
          exact Or.inl (by decide)
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨Or.inr (hu.trans hm), hr0, hsub⟩)
    rcases hstep_branch with h4 | h3 | ⟨hm', hr0, hrem'⟩
    · have hh : (gapPosNQM M₁ M₂ b).halted ((gapPosNQM M₁ M₂ b).step w s bit) = true :=
        decide_eq_true h4
      rw [NondeterministicQueryMachine.replay_of_halted _ _ hh]
      exact hh
    · exact gapPosNQM_halts_mode3 M₁ M₂ b w _ h3 rest (by omega)
    · cases r with
      | zero => omega
      | succ r' => exact gapPosNQM_halts_sim M₁ M₂ b w r' _ hm' (by omega) rest hrest

private theorem gapPosNQM_step_inv (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    (b : ℕ) (w : List Bool) (s : GapPosState) (hB1 : 0 < s.radix1) (hB2 : 0 < s.radix2)
    (hs1 : startID M₁.toNTM s.radix1 < vertexBound (k := k₁) s.radix1)
    (hs2 : startID M₂.toNTM s.radix2 < vertexBound (k := k₂) s.radix2)
    {t : GapPosState} (ht : GapPosInv k₁ k₂ b s t) (bit : Bool) :
    GapPosInv k₁ k₂ b s ((gapPosNQM M₁ M₂ b).step w t bit) := by
  by_cases h4 : 4 ≤ t.mode
  · rw [NondeterministicQueryMachine.step_of_halted _ _ (decide_eq_true h4)]
    exact ht
  · by_cases hm0 : t.mode = 0
    · rw [show (gapPosNQM M₁ M₂ b).step w t bit =
          if bit then { t with mode := 2, id := startID M₂.toNTM t.radix2, sub := 0, acc := 0 }
          else { t with mode := 1, id := startID M₁.toNTM t.radix1, sub := 0, acc := 0 } by
        simp [NondeterministicQueryMachine.step, gapPosNQM, gapPosNext, hm0]]
      cases bit
      · exact { ht with
          mode_le := by simp
          id_lt := lt_of_lt_of_le (ht.radix1_eq ▸ hs1) (le_max_left _ _)
          sub_le := Nat.zero_le b
          acc_lt := by simp }
      · exact { ht with
          mode_le := by simp
          id_lt := lt_of_lt_of_le (ht.radix2_eq ▸ hs2) (le_max_right _ _)
          sub_le := Nat.zero_le b
          acc_lt := by simp }
    · by_cases hm1 : t.mode = 1
      · rw [gapPosNQM_step_mode1 M₁ M₂ b w hm1]
        exact gapSimStep_inv M₁ b 4 (by decide) ht t.radix1
          (ht.radix1_eq ▸ hB1) (ht.radix1_eq ▸ le_max_left _ _) _ bit
      · by_cases hm2 : t.mode = 2
        · rw [gapPosNQM_step_mode2 M₁ M₂ b w hm2]
          exact gapSimStep_inv M₂ b 5 (by decide) ht t.radix2
            (ht.radix2_eq ▸ hB2) (ht.radix2_eq ▸ le_max_right _ _) _ bit
        · have hm3 : t.mode = 3 := by
            have := ht.mode_le
            omega
          rw [show (gapPosNQM M₁ M₂ b).step w t bit =
              if bit then { t with mode := 4 } else { t with mode := 5 } by
            simp [NondeterministicQueryMachine.step, gapPosNQM, gapPosNext, hm3]]
          cases bit <;> exact { ht with mode_le := by simp }

private theorem gapPosNQM_inv (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    (b : ℕ) (w : List Bool) (s : GapPosState) (hB1 : 0 < s.radix1) (hB2 : 0 < s.radix2)
    (hs1 : startID M₁.toNTM s.radix1 < vertexBound (k := k₁) s.radix1)
    (hs2 : startID M₂.toNTM s.radix2 < vertexBound (k := k₂) s.radix2)
    (hm : s.mode ≤ 5)
    (hid : s.id < max (vertexBound (k := k₁) s.radix1) (vertexBound (k := k₂) s.radix2))
    (hsub : s.sub ≤ b) (hacc : s.acc < 2 ^ s.sub) (choices : List Bool) :
    GapPosInv k₁ k₂ b s ((gapPosNQM M₁ M₂ b).replay w choices s) := by
  suffices ∀ (l : List Bool) (t : GapPosState), GapPosInv k₁ k₂ b s t →
      GapPosInv k₁ k₂ b s ((gapPosNQM M₁ M₂ b).replay w l t) from
    this choices s ⟨rfl, rfl, rfl, hm, hid, le_rfl, hsub, hacc⟩
  intro l
  induction l with
  | nil => exact fun _ ht => ht
  | cons bit rest ih =>
    exact fun t ht => ih _ (gapPosNQM_step_inv M₁ M₂ b w s hB1 hB2 hs1 hs2 ht bit)

private theorem nqmProb_mode3 (M₁ : MultiTapeCTM k₁ Bool S₁) (M₂ : MultiTapeCTM k₂ Bool S₂)
    (b : ℕ) (w : List Bool) (s : GapPosState) (hm : s.mode = 3) (fuel : ℕ) :
    nqmProb (gapPosNQM M₁ M₂ b) w s (fuel + 1) = 1 / 2 := by
  rw [nqmProb_succ_of_not_halted _ _ (by simp [gapPosNQM, hm]),
    show (gapPosNQM M₁ M₂ b).step w s false = { s with mode := 5 } by
      simp [NondeterministicQueryMachine.step, gapPosNQM, gapPosNext, hm],
    show (gapPosNQM M₁ M₂ b).step w s true = { s with mode := 4 } by
      simp [NondeterministicQueryMachine.step, gapPosNQM, gapPosNext, hm],
    nqmProb_of_halted _ _ (by simp [gapPosNQM]),
    nqmProb_of_halted _ _ (by simp [gapPosNQM])]
  norm_num [gapPosNQM]

end GapPosInvariants

/-! ### Exact bias analysis of `gapPosNQM` -/

/-- Transition and probability interface for one simulation mode (`1` for `M₁`, `2` for `M₂`). -/
private structure ModeSim {k : ℕ} {State : Type} [Fintype State]
    (Q : NondeterministicQueryMachine GapPosState)
    (M : MultiTapeCTM k Bool State) (b doneMode mode : ℕ) (sgn : ℚ) (w : List Bool) where
  readB : GapPosState → ℕ
  readB_const : ∀ s, s.mode = mode → ∀ bit, readB (Q.step w s bit) = readB s
  halted_false : ∀ s, s.mode = mode → Q.halted s = false
  step_eq : ∀ s bit, s.mode = mode →
    Q.step w s bit = gapSimStep M b doneMode (readB s) s
      w[queryIndex (k := k) (readB s) s.id]? bit
  mode3_prob : ∀ s fuel, s.mode = 3 → nqmProb Q w s (fuel + 1) = 1 / 2
  done_bias : ∀ s fuel, s.mode = doneMode → 2 * nqmProb Q w s fuel - 1 = sgn

/-- Alignment between a `GapPosState` and a compact-graph view `v` of `M` under `ctx : ModeSim`. -/
private structure ModeAligned {k : ℕ} {State : Type} [Fintype State]
    {Q : NondeterministicQueryMachine GapPosState} {M : MultiTapeCTM k Bool State}
    {b doneMode mode : ℕ} {sgn : ℚ} {w : List Bool}
    (ctx : ModeSim Q M b doneMode mode sgn w) (c : ℕ) (s : GapPosState)
    (v : FiniteCfg k Bool State) : Prop where
  mode_eq : s.mode = mode
  radix_eq : ctx.readB s = radix (radixExponent State c) w.length
  len_eq : s.len = w.length
  id_eq : s.id = vertexID (radix (radixExponent State c) w.length) v

section BiasAnalysis

variable {k : ℕ} {State : Type} [Fintype State]
  {M : MultiTapeCTM k Bool State} {b c doneMode mode : ℕ} {sgn : ℚ} {w : List Bool}

/-- One non-halted fair-coin step averages the signed bias `2 * p - 1` of its two branches. -/
private theorem bias_succ_of_not_halted {Q : NondeterministicQueryMachine GapPosState}
    {s : GapPosState} (hh : Q.halted s = false) (fuel : ℕ) :
    2 * nqmProb Q w s (fuel + 1) - 1 =
      ((2 * nqmProb Q w (Q.step w s false) fuel - 1) +
        (2 * nqmProb Q w (Q.step w s true) fuel - 1)) / 2 := by
  rw [nqmProb_succ_of_not_halted Q w hh]
  ring

private theorem readControl_ne_none_of_some {B : ℕ} {v : FiniteCfg k Bool State} {q : State}
    (hfit : Fits B (registers v)) (hvst : v.state = some q) :
    readRegisters (k := k) B (vertexID B v) .control ≠ stateCode (none : Option State) := by
  rw [readRegisters_vertexID hfit]
  simp only [registers, hvst, ne_eq, stateCode_injective.eq_iff, reduceCtorEq, not_false_eq_true]

private theorem bad_eq_decide_of_vertexID {B : ℕ} {v : FiniteCfg k Bool State}
    (hfit : Fits B (registers v)) (hvin : v.input = w) :
    bad (k := k) (State := State) B w.length (vertexID B v) =
      decide (v.state = none ∧ v.output = [true]) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  have hb := bad_vertexID (k := k) hfit
  rwa [hvin] at hb

/-- Bias for an already-halted configuration `v` over `r` remaining coin flips. -/
private theorem nqmBias_halted {Q : NondeterministicQueryMachine GapPosState}
    (ctx : ModeSim Q M b doneMode mode sgn w) :
    ∀ (r : ℕ) (s : GapPosState) (v : FiniteCfg k Bool State),
      Fits (radix (radixExponent State c) w.length) (registers v) → v.input = w → v.state = none →
      ModeAligned ctx c s v → s.rem = r →
      ∀ fuel, r + 2 ≤ fuel →
        2 * nqmProb Q w s fuel - 1 = if v.output = [true] then sgn / (2 : ℚ) ^ r else 0 := by
  set B := radix (radixExponent State c) w.length
  intro r
  induction r with
  | zero =>
    intro s v hfit hvin hvst halign hrem fuel hfuel
    obtain ⟨fuel', rfl⟩ : ∃ f', fuel = (f' + 1) + 1 := ⟨fuel - 2, by omega⟩
    have hbad : bad (k := k) (State := State) B s.len s.id = decide (v.output = [true]) := by
      rw [halign.len_eq, halign.id_eq, bad_eq_decide_of_vertexID hfit hvin, hvst]
      simp
    rw [bias_succ_of_not_halted (ctx.halted_false s halign.mode_eq),
      ctx.step_eq s false halign.mode_eq, ctx.step_eq s true halign.mode_eq, halign.radix_eq]
    unfold gapSimStep
    rw [ite_eq_left hrem, ite_eq_left hrem, hbad]
    by_cases hout : v.output = [true]
    · simp only [hout, decide_true, ↓reduceIte, pow_zero, div_one,
        ctx.done_bias { s with mode := doneMode } (fuel' + 1) rfl]
      ring
    · simp only [hout, decide_false, Bool.false_eq_true, ↓reduceIte,
        ctx.mode3_prob { s with mode := 3 } fuel' rfl]
      norm_num
  | succ r ih =>
    intro s v hfit hvin hvst halign hrem fuel hfuel
    obtain ⟨fuel', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨fuel'', hfeq⟩ : ∃ f'', fuel' = f'' + 1 := ⟨fuel' - 1, by omega⟩
    have hctrl : readRegisters (k := k) B s.id .control = stateCode (none : Option State) := by
      rw [halign.id_eq, readRegisters_vertexID hfit]
      simp [registers, hvst]
    have hrem_ne : s.rem ≠ 0 := by omega
    have hrem_sub : s.rem - 1 = r := by omega
    have hbad : bad (k := k) (State := State) B s.len s.id = decide (v.output = [true]) := by
      rw [halign.len_eq, halign.id_eq, bad_eq_decide_of_vertexID hfit hvin, hvst]
      simp
    have hright : nqmProb Q w { s with mode := 3 } fuel' = 1 / 2 :=
      hfeq ▸ ctx.mode3_prob _ fuel'' rfl
    rw [bias_succ_of_not_halted (ctx.halted_false s halign.mode_eq),
      ctx.step_eq s false halign.mode_eq, ctx.step_eq s true halign.mode_eq, halign.radix_eq]
    unfold gapSimStep
    rw [ite_eq_right hrem_ne, ite_eq_right hrem_ne, ite_eq_left hctrl, ite_eq_left hctrl, hbad]
    simp only [Bool.not_false, Bool.and_true, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, hrem_sub, hright]
    by_cases hout : v.output = [true]
    · simp only [hout, decide_true, ↓reduceIte]
      have hB' : ctx.readB { s with rem := r } = B := by
        have hconst := ctx.readB_const s halign.mode_eq false
        rw [ctx.step_eq s false halign.mode_eq, halign.radix_eq] at hconst
        unfold gapSimStep at hconst
        rw [ite_eq_right hrem_ne, ite_eq_left hctrl, hbad] at hconst
        simpa only [hout, decide_true, Bool.not_false, Bool.and_true, ↓reduceIte, hrem_sub]
          using hconst
      have hleft := ih { s with rem := r } v hfit hvin hvst
        ⟨halign.mode_eq, hB', halign.len_eq, halign.id_eq⟩ rfl fuel' (by omega)
      simp only [hout, ↓reduceIte] at hleft
      rw [hleft, pow_succ]
      ring
    · simp only [hout, decide_false, Bool.false_eq_true, ↓reduceIte, hright]
      norm_num

/-- Leaf of the `b`-bit branch-selection tree inside `nqmBias_sim_eq`. -/
private theorem nqmBias_branch_leaf {Q : NondeterministicQueryMachine GapPosState}
    (ctx : ModeSim Q M b doneMode mode sgn w)
    (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
    {steps : ℕ} {cfg : Cfg k Bool State w} {v : FiniteCfg k Bool State}
    (hrep : MultiTapeNTM.ViewRep v cfg)
    (hreach : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v)
    {q : State} (hst : cfg.state = some q)
    (ih : ∀ (cfg' : Cfg k Bool State w) (v' : FiniteCfg k Bool State),
      MultiTapeNTM.ViewRep v' cfg' →
      Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v' →
      ∀ (s : GapPosState), ModeAligned ctx c s v' →
        s.rem = b * steps → s.sub = 0 → s.acc = 0 →
        ∀ fuel, b * steps + 2 ≤ fuel →
          2 * nqmProb Q w s fuel - 1 =
            sgn * (M.acceptCount steps cfg' : ℚ) / (2 : ℚ) ^ (b * steps))
    {acc : ℕ} (hacc_lt : acc < 2 ^ (b - 1)) (hb : 1 ≤ b)
    {s' : GapPosState} (halign : ModeAligned ctx c s' v)
    (hrem' : s'.rem = 1 + b * steps) (hsub' : s'.sub = b - 1) (hacc' : s'.acc = acc)
    {f' : ℕ} (hf' : b * steps + 2 ≤ f') (bit : Bool) :
    (2 * nqmProb Q w (Q.step w s' bit) f' - 1) * (2 : ℚ) ^ (b * steps) =
      if hr : 2 * acc + bit.toNat < (M.actions cfg).length then
        sgn * (M.acceptCount steps (((M.actions cfg)[2 * acc + bit.toNat]'hr).apply cfg) : ℚ)
      else 0 := by
  set B := radix (radixExponent State c) w.length
  have hfit := fits_of_runsInSpace c hs hreach
  have hvin := input_of_reachable hreach
  have hvst : v.state = some q := hrep.state.trans hst
  have hctrl := readControl_ne_none_of_some hfit hvst
  have hB_next : ctx.readB (Q.step w s' bit) = B :=
    (ctx.readB_const s' halign.mode_eq bit).trans halign.radix_eq
  have hidx_lt_pow : 2 * acc + bit.toNat < 2 ^ b := by
    have hbit_le : bit.toNat ≤ 1 := by cases bit <;> decide
    have hpow := Nat.two_pow_pred_add_two_pow_pred (by omega : 0 < b)
    omega
  set idx := 2 * acc + bit.toNat
  have hstep_eq : Q.step w s' bit =
      { s' with
        id := branchSuccID M B w.length (vertexID B v)
          w[queryIndex (k := k) B (vertexID B v)]? idx
        rem := b * steps, sub := 0, acc := 0 } := by
    rw [ctx.step_eq s' bit halign.mode_eq, halign.radix_eq]
    unfold gapSimStep
    rw [ite_eq_right (by omega : s'.rem ≠ 0), ite_eq_right (halign.id_eq ▸ hctrl)]
    dsimp only
    rw [ite_eq_right (by omega : ¬s'.sub + 1 < b), (by omega : s'.rem - 1 = b * steps), hacc',
      halign.len_eq, halign.id_eq, branchSuccIDBound_eq M hidx_lt_pow]
  have hsym_eq := hrep.symbols
  have hlen_act : (M.tr q v.inputSymbol v.workTapeSymbols Empty.elim).length =
      (M.actions cfg).length := by
    simp only [MultiTapeCTM.actions, hst, List.length_map, hsym_eq.1, hsym_eq.2]
  rw [hstep_eq] at hB_next ⊢
  by_cases hlt : idx < (M.actions cfg).length
  · have hlt' : idx < (M.tr q v.inputSymbol v.workTapeSymbols Empty.elim).length := by omega
    let a0 := (M.tr q v.inputSymbol v.workTapeSymbols Empty.elim)[idx]'hlt'
    let act := MultiTapeMachine.Action.emptyOracleEquiv a0
    have hact_eq : (M.actions cfg)[idx]'hlt = act := by
      simp only [MultiTapeCTM.actions, hst, List.getElem_map, act, a0, hsym_eq.1, hsym_eq.2]
    let v' := (v.step act).summarizeOutput
    have hreach' : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v' :=
      hreach.tail (by
        simp only [MultiTapeNTM.ViewStep, hvst]
        refine ⟨act, ?_, rfl⟩
        simp only [MultiTapeCTM.toNTM, act, Equiv.symm_apply_apply]
        exact List.getElem_mem hlt')
    have hsucc_eq := branchSuccID_vertexID_of_getElem M hvin hvst hlt' hfit
      (fits_of_runsInSpace c hs hreach')
    have hih := ih (act.apply cfg) v' (hrep.step act) hreach'
      { s' with id := vertexID B v', rem := b * steps, sub := 0, acc := 0 }
      ⟨halign.mode_eq, hsucc_eq ▸ hB_next, halign.len_eq, rfl⟩ rfl rfl rfl f' hf'
    rw [hsucc_eq, hih, dite_eq_left hlt, hact_eq, div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero)]
  · obtain ⟨hfit', hv'out, hsucc_eq⟩ := branchTM_reject_fits M hfit hvin hvst (idx := idx)
      (List.getElem?_eq_none (by omega))
    let vRej := (v.step (rejectAction k State)).summarizeOutput
    have hbias := nqmBias_halted ctx (b * steps)
      { s' with id := vertexID B vRej, rem := b * steps, sub := 0, acc := 0 } vRej
      hfit' hvin rfl ⟨halign.mode_eq, hsucc_eq ▸ hB_next, halign.len_eq, rfl⟩ rfl f' hf'
    rw [hsucc_eq, hbias, ite_eq_right hv'out, dite_eq_right hlt, zero_mul]

/-- Binary-tree aggregation of `d` branch-selection coin flips inside `nqmBias_sim_eq`. -/
private theorem nqmBias_branch_tree {Q : NondeterministicQueryMachine GapPosState}
    (ctx : ModeSim Q M b doneMode mode sgn w)
    (hb : 1 ≤ b) (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1)))
    {steps : ℕ} {cfg : Cfg k Bool State w} {v : FiniteCfg k Bool State}
    (hrep : MultiTapeNTM.ViewRep v cfg)
    (hreach : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v)
    {q : State} (hst : cfg.state = some q)
    (ih : ∀ (cfg' : Cfg k Bool State w) (v' : FiniteCfg k Bool State),
      MultiTapeNTM.ViewRep v' cfg' →
      Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v' →
      ∀ (s : GapPosState), ModeAligned ctx c s v' →
        s.rem = b * steps → s.sub = 0 → s.acc = 0 →
        ∀ fuel, b * steps + 2 ≤ fuel →
          2 * nqmProb Q w s fuel - 1 =
            sgn * (M.acceptCount steps cfg' : ℚ) / (2 : ℚ) ^ (b * steps)) :
    ∀ (d : ℕ), 1 ≤ d → d ≤ b → ∀ (acc : ℕ), acc < 2 ^ (b - d) →
      ∀ (s' : GapPosState), ModeAligned ctx c s' v →
      s'.rem = d + b * steps → s'.sub = b - d → s'.acc = acc →
      ∀ f, d + b * steps + 2 ≤ f →
        (2 * nqmProb Q w s' f - 1) * (2 : ℚ) ^ (d + b * steps) =
          ∑ r ∈ Finset.range (2 ^ d),
            if hr : acc * 2 ^ d + r < (M.actions cfg).length then
              sgn * (M.acceptCount steps (((M.actions cfg)[acc * 2 ^ d + r]'hr).apply cfg) : ℚ)
            else 0 := by
  set B := radix (radixExponent State c) w.length
  have hctrl := readControl_ne_none_of_some (fits_of_runsInSpace c hs hreach) (hrep.state.trans hst)
  intro d
  induction d with
  | zero =>
    intro hd_pos
    omega
  | succ d ihd =>
    intro _ hd acc hacc_lt s' halign hrem' hsub' hacc' f hf
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    -- Evaluate each child bit via the leaf lemma (`d = 0`) or the inner IH (`d > 0`).
    have hbit_bias (bit : Bool) :
        (2 * nqmProb Q w (Q.step w s' bit) f' - 1) * (2 : ℚ) ^ (d + b * steps) =
          ∑ r ∈ Finset.range (2 ^ d),
            if hr : (2 * acc + bit.toNat) * 2 ^ d + r < (M.actions cfg).length then
              sgn * (M.acceptCount steps
                (((M.actions cfg)[(2 * acc + bit.toNat) * 2 ^ d + r]'hr).apply cfg) : ℚ)
            else 0 := by
      by_cases hd0 : d = 0
      · subst hd0
        simpa only [zero_add, pow_zero, Finset.range_one, Finset.sum_singleton, mul_one,
          add_zero] using
          nqmBias_branch_leaf ctx hs hrep hreach hst ih
            (by simpa only [zero_add] using hacc_lt) hb halign
            (by omega) (by omega) hacc' (by omega) bit
      · have hB_next : ctx.readB (Q.step w s' bit) = B :=
          (ctx.readB_const s' halign.mode_eq bit).trans halign.radix_eq
        have hstep_eq : Q.step w s' bit =
            { s' with rem := d + b * steps, sub := b - d, acc := 2 * acc + bit.toNat } := by
          rw [ctx.step_eq s' bit halign.mode_eq, halign.radix_eq]
          unfold gapSimStep
          rw [ite_eq_right (by omega : s'.rem ≠ 0), ite_eq_right (halign.id_eq ▸ hctrl)]
          dsimp only
          rw [ite_eq_left (by omega : s'.sub + 1 < b),
            (by omega : s'.rem - 1 = d + b * steps), (by omega : s'.sub + 1 = b - d), hacc']
        have hacc_next : 2 * acc + bit.toNat < 2 ^ (b - d) := by
          have hbit_le : bit.toNat ≤ 1 := by cases bit <;> decide
          have hpow := Nat.two_pow_pred_add_two_pow_pred (by omega : 0 < b - d)
          rw [show b - d - 1 = b - (d + 1) by omega] at hpow
          omega
        rw [hstep_eq] at hB_next ⊢
        exact ihd (by omega) (by omega) (2 * acc + bit.toNat) hacc_next
          { s' with rem := d + b * steps, sub := b - d, acc := 2 * acc + bit.toNat }
          ⟨halign.mode_eq, hB_next, halign.len_eq, halign.id_eq⟩ rfl rfl rfl f' (by omega)
    -- Combine the `false` and `true` half-ranges into `Finset.range (2 ^ (d + 1))`.
    have hsplit : (2 * nqmProb Q w s' (f' + 1) - 1) * (2 : ℚ) ^ (d + 1 + b * steps) =
        (2 * nqmProb Q w (Q.step w s' false) f' - 1) * (2 : ℚ) ^ (d + b * steps) +
          (2 * nqmProb Q w (Q.step w s' true) f' - 1) * (2 : ℚ) ^ (d + b * steps) := by
      rw [bias_succ_of_not_halted (ctx.halted_false s' halign.mode_eq),
        show d + 1 + b * steps = (d + b * steps) + 1 by omega, pow_succ']
      ring
    rw [hsplit, hbit_bias false, hbit_bias true, pow_succ', two_mul (2 ^ d), Finset.sum_range_add]
    congr 1 <;> refine Finset.sum_congr rfl fun r _ => ?_
    · have heq : (2 * acc + Bool.toNat false) * 2 ^ d + r = acc * (2 ^ d + 2 ^ d) + r := by
        simp only [Bool.toNat_false, add_zero]
        ring
      simp only [heq]
    · have heq : (2 * acc + Bool.toNat true) * 2 ^ d + r = acc * (2 ^ d + 2 ^ d) + (2 ^ d + r) := by
        simp only [Bool.toNat_true]
        ring
      simp only [heq]

/-- Bias `2 * nqmProb - 1` for a single simulated `MultiTapeCTM` inside `gapPosNQM`:
for mode `1` (`sgn = 1`), bias equals `+M.acceptCount steps c / 2 ^ (b * steps)`;
for mode `2` (`sgn = -1`), bias equals `-M.acceptCount steps c / 2 ^ (b * steps)`. -/
private theorem nqmBias_sim_eq {Q : NondeterministicQueryMachine GapPosState}
    (ctx : ModeSim Q M b doneMode mode sgn w)
    (hb : 1 ≤ b) (hbound : ∀ q sym work, (M.tr q sym work Empty.elim).length ≤ 2 ^ b)
    (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) :
    ∀ (steps : ℕ) (cfg : Cfg k Bool State w) (v : FiniteCfg k Bool State),
      MultiTapeNTM.ViewRep v cfg →
      Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v →
      ∀ (s : GapPosState), ModeAligned ctx c s v →
      s.rem = b * steps → s.sub = 0 → s.acc = 0 →
      ∀ fuel, b * steps + 2 ≤ fuel →
        2 * nqmProb Q w s fuel - 1 =
          sgn * (M.acceptCount steps cfg : ℚ) / (2 : ℚ) ^ (b * steps) := by
  set B := radix (radixExponent State c) w.length
  intro steps
  induction steps with
  | zero =>
    intro cfg v hrep hreach s halign hrem _ _ fuel hfuel
    simp only [mul_zero, pow_zero, div_one] at hrem hfuel ⊢
    obtain ⟨fuel', rfl⟩ : ∃ f', fuel = (f' + 1) + 1 := ⟨fuel - 2, by omega⟩
    have hbad : bad (k := k) (State := State) B s.len s.id =
        decide (cfg.state = none ∧ cfg.output = [true]) := by
      rw [halign.len_eq, halign.id_eq,
        bad_eq_decide_of_vertexID (fits_of_runsInSpace c hs hreach) (input_of_reachable hreach)]
      simp only [hrep.state, hrep.output, MultiTapeNTM.outputClass_eq_true_iff]
    rw [bias_succ_of_not_halted (ctx.halted_false s halign.mode_eq),
      ctx.step_eq s false halign.mode_eq, ctx.step_eq s true halign.mode_eq, halign.radix_eq]
    unfold gapSimStep
    rw [ite_eq_left hrem, ite_eq_left hrem, hbad,
      MultiTapeCTM.acceptCount, ← MultiTapeCTM.countP_runList, MultiTapeCTM.runList_zero]
    by_cases ha : cfg.state = none ∧ cfg.output = [true]
    · simp only [ha, and_self, decide_true, ↓reduceIte, List.countP_singleton,
        Option.isNone_iff_eq_none, beq_iff_eq, Bool.and_eq_true, Nat.cast_one, mul_one,
        ctx.done_bias { s with mode := doneMode } (fuel' + 1) rfl]
      ring
    · simp only [ha, decide_false, Bool.false_eq_true, ↓reduceIte, List.countP_singleton,
        Option.isNone_iff_eq_none, beq_iff_eq, Bool.and_eq_true, Nat.cast_zero, mul_zero,
        ctx.mode3_prob { s with mode := 3 } fuel' rfl]
      norm_num
  | succ steps ih =>
    intro cfg v hrep hreach s halign hrem hsub hacc fuel hfuel
    cases hst : cfg.state with
    | none =>
      have hbias := nqmBias_halted ctx (b * (steps + 1)) s v
        (fits_of_runsInSpace c hs hreach) (input_of_reachable hreach)
        (hrep.state.trans hst) halign hrem fuel hfuel
      rw [MultiTapeCTM.acceptCount, ← MultiTapeCTM.countP_runList,
        MultiTapeCTM.runList_halted M hst, hbias]
      have hout_iff : v.output = [true] ↔ cfg.output = [true] := by
        rw [hrep.output, MultiTapeNTM.outputClass_eq_true_iff]
      by_cases ho : cfg.output = [true] <;> simp [hst, ho, hout_iff]
    | some q =>
      have hmul_succ : b + b * steps = b * (steps + 1) := by ring
      have hroot := nqmBias_branch_tree ctx hb hs hrep hreach hst ih b hb le_rfl 0 (by simp)
        s halign (hrem.trans hmul_succ.symm) (by rw [hsub, Nat.sub_self]) hacc fuel
        (hmul_succ.symm ▸ hfuel)
      simp only [zero_mul, zero_add] at hroot
      have hlen_le : (M.actions cfg).length ≤ 2 ^ b := by
        simp only [MultiTapeCTM.actions, hst, List.length_map]
        exact hbound q cfg.inputSymbol cfg.workTapeSymbols
      rw [← Nat.add_sub_of_le hlen_le, Finset.sum_range_add] at hroot
      have htail : ∑ x ∈ Finset.range (2 ^ b - (M.actions cfg).length),
          (if hr : (M.actions cfg).length + x < (M.actions cfg).length then
            sgn * (M.acceptCount steps
              (((M.actions cfg)[(M.actions cfg).length + x]'hr).apply cfg) : ℚ)
          else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => dite_eq_right (by omega)
      rw [htail, add_zero] at hroot
      have hsum_eq : (∑ r ∈ Finset.range (M.actions cfg).length,
          if hr : r < (M.actions cfg).length then
            sgn * (M.acceptCount steps (((M.actions cfg)[r]'hr).apply cfg) : ℚ)
          else 0) = sgn * (M.acceptCount (steps + 1) cfg : ℚ) := by
        rw [MultiTapeCTM.acceptCount, MultiTapeCTM.branchCount_succ _ _ cfg steps q hst,
          Nat.cast_sum, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [i.isLt, ↓reduceDIte]
        rfl
      rw [hsum_eq, hmul_succ] at hroot
      exact (eq_div_iff (pow_ne_zero _ two_ne_zero)).mpr hroot

end BiasAnalysis

/-! ### Logspace compilation of `gapPosNQM` and `(GapL > 0) ⊆ PL` -/

section GapPosCompilation

variable {α : Type} {k₁ k₂ : ℕ} {S₁ S₂ : Type} [Fintype S₁] [Fintype S₂]

/-- Encoded state length bound for `gapPosNQM`. -/
private theorem gapPosNQM_enc_length_le (M₁ : MultiTapeCTM k₁ Bool S₁)
    (M₂ : MultiTapeCTM k₂ Bool S₂) (enc : α ↪ List Bool) (b c₁ c₂ d : ℕ) :
    ∃ K, ∀ a choices,
      (encGapPosState (((gapPosNQM M₁ M₂ b).withInit
        (gapPosStart S₁ S₂ b c₁ c₂ (polyClock d (enc a).length) (enc a).length)).run
          (enc a) choices)).length ≤
        K * (Nat.log2 (enc a).length + 1) := by
  set D₁ := radixExponent S₁ c₁
  set D₂ := radixExponent S₂ c₂
  set E₁ := D₁ * Fintype.card (Register k₁)
  set E₂ := D₂ * Fintype.card (Register k₂)
  set E := max E₁ E₂
  refine ⟨32 * (D₁ + D₂ + E + 2 * d + b + 12), fun a choices => ?_⟩
  set n := (enc a).length
  set B₁ := radix D₁ n
  set B₂ := radix D₂ n
  let s₀ : GapPosState := gapPosStart S₁ S₂ b c₁ c₂ (polyClock d n) n
  have hinv := gapPosNQM_inv M₁ M₂ b (enc a) s₀ (radix_pos D₁ n) (radix_pos D₂ n)
    (startID_lt (card_succ_lt_radix c₁ n)) (startID_lt (card_succ_lt_radix c₂ n))
    (by simp [s₀, gapPosStart])
    (lt_of_lt_of_le (pow_pos (radix_pos D₁ n) _) (le_max_left _ _))
    (Nat.zero_le b) (by simp [s₀, gapPosStart]) choices
  set u := (gapPosNQM M₁ M₂ b).replay (enc a) choices s₀
  change (encGapPosState u).length ≤ _
  -- Bound each encoded register field by `O(log₂ n)`.
  have hmlen : (encNat u.mode).length ≤ 4 :=
    length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hinv.mode_le (by decide))
  have hr1len : (encNat B₁).length ≤ (D₁ + 1) * (Nat.log2 n + 2) :=
    length_encNat_le_of_le_pow_add_two le_rfl
  have hr2len : (encNat B₂).length ≤ (D₂ + 1) * (Nat.log2 n + 2) :=
    length_encNat_le_of_le_pow_add_two le_rfl
  have hnlen : (encNat n).length ≤ 2 * (Nat.log2 n + 2) :=
    length_encNat_le_of_le_pow_add_two (d := 1) (by simp)
  have hidlen : (encNat u.id).length ≤ (E + 1) * (Nat.log2 n + 2) :=
    length_encNat_le_of_le_pow_add_two <| (le_of_lt hinv.id_lt).trans <| max_le
      (vertexBound_eq_pow (k := k₁) D₁ n ▸ Nat.pow_le_pow_right (by omega) (le_max_left E₁ E₂))
      (vertexBound_eq_pow (k := k₂) D₂ n ▸ Nat.pow_le_pow_right (by omega) (le_max_right E₁ E₂))
  have hremlen : (encNat u.rem).length ≤ (b + 2 * d + 2) * (Nat.log2 n + 2) :=
    length_encNat_le_of_le_pow_add_two <| calc
      u.rem ≤ b * polyClock d n := hinv.rem_le
      _ ≤ (n + 2) ^ b * (n + 2) ^ (2 * d + 1) := Nat.mul_le_mul
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) b))
        (polyClock_le_pow_add_two d n)
      _ = (n + 2) ^ (b + 2 * d + 1) := by rw [← pow_add, Nat.add_assoc]
  have hsublen : (encNat u.sub).length ≤ b :=
    length_encNat_le_of_lt_two_pow (lt_of_le_of_lt hinv.sub_le Nat.lt_two_pow_self)
  have hacclen : (encNat u.acc).length ≤ b :=
    length_encNat_le_of_lt_two_pow
      (lt_of_lt_of_le hinv.acc_lt (Nat.pow_le_pow_right two_pos hinv.sub_le))
  have hr1' : u.radix1 = B₁ := hinv.radix1_eq
  have hr2' : u.radix2 = B₂ := hinv.radix2_eq
  have hln' : u.len = n := hinv.len_eq
  simp only [encGapPosState_apply, encGapPosStateFields, length_encProd, hr1', hr2', hln']
  have hlog2 : Nat.log2 n + 2 ≤ 2 * (Nat.log2 n + 1) := by omega
  nlinarith only [hmlen, hr1len, hr2len, hnlen, hidlen, hremlen, hsublen, hacclen, hlog2]

/-- Logspace routines for `gapPosNQM M₁ M₂ b`. -/
private theorem gapPosNQM_exists_routines (M₁ : MultiTapeCTM k₁ Bool S₁)
    (M₂ : MultiTapeCTM k₂ Bool S₂) (enc : α ↪ List Bool) (b c₁ c₂ d : ℕ) :
    Nonempty (Routines (gapPosNQM M₁ M₂ b)
      (fun a => gapPosStart S₁ S₂ b c₁ c₂ (polyClock d (enc a).length) (enc a).length)
      enc (fun a => Nat.log2 (enc a).length + 1)) := by
  let Q := gapPosNQM M₁ M₂ b
  let start : α → GapPosState := fun a =>
    gapPosStart S₁ S₂ b c₁ c₂ (polyClock d (enc a).length) (enc a).length
  have hidS := budget_id (enc := encGapPosState) (.refl _)
  have hquery : ComputableInSpaceWithOutput Q.query encGapPosState encNat
      fun s => (encGapPosState s).length := by
    have := queryIndex_budget (k := k₁) (encGapPosState_radix1_budget hidS)
      (encGapPosState_id_budget hidS)
    have := queryIndex_budget (k := k₂) (encGapPosState_radix2_budget hidS)
      (encGapPosState_id_budget hidS)
    space [Q, gapPosNQM]
  have hnext :
    ComputableInSpaceWithOutput Q.next (encProd encGapPosState encReadChoice) encGapPosState
      fun p => (encProd encGapPosState encReadChoice p).length := by
    have hs := fst encGapPosState encReadChoice
    have hrc := snd encGapPosState encReadChoice
    have hr1 := encGapPosState_radix1_budget hs
    have hr2 := encGapPosState_radix2_budget hs
    have := startID_budget M₁.toNTM hr1
    have := startID_budget M₂.toNTM hr2
    have := gapSimStep_budget M₁ b 4 hr1 hs (fst' hrc) (snd' hrc)
    have := gapSimStep_budget M₂ b 5 hr2 hs (fst' hrc) (snd' hrc)
    exact (by space [gapPosNext] : ComputableInSpaceWithOutput
      (fun p : GapPosState × Option Bool × Bool => gapPosNext M₁ M₂ b p.1 p.2.1 p.2.2)
      (encProd encGapPosState encReadChoice) encGapPosState
      fun p => (encProd encGapPosState encReadChoice p).length).of_enc_eq fun ⟨_, _, _⟩ => rfl
  have hstart : ComputableInSpaceWithOutput start enc encGapPosState
      fun a => Nat.log2 (enc a).length + 1 := by
    have hlen := inputLength_inSpace enc
    have := radix_budget (radixExponent S₁ c₁) hlen
    have := radix_budget (radixExponent S₂ c₂) hlen
    space [start, gapPosStart, polyClock]
  exact Q.exists_routines hquery hnext (by space [Q, gapPosNQM]) (by space [Q, gapPosNQM])
    start (fun a => Nat.log2 (enc a).length + 1) (fun _ => le_rfl) hstart
    (gapPosNQM_enc_length_le M₁ M₂ enc b c₁ c₂ d)

/-- Root bias of `gapPosNQM` equals `(count₁ - count₂) / 2 ^ (b * T₀ + 1)`. -/
private theorem gapPosNQM_root_bias (M₁ : MultiTapeCTM k₁ Bool S₁)
    (M₂ : MultiTapeCTM k₂ Bool S₂) (b c₁ c₂ T₀ : ℕ) (w : List Bool) (hb : 1 ≤ b)
    (hbound₁ : ∀ q sym work, (M₁.tr q sym work Empty.elim).length ≤ 2 ^ b)
    (hbound₂ : ∀ q sym work, (M₂.tr q sym work Empty.elim).length ≤ 2 ^ b)
    (hs₁ : M₁.toNTM.RunsInSpace w (c₁ * (Nat.log2 w.length + 1)))
    (hs₂ : M₂.toNTM.RunsInSpace w (c₂ * (Nat.log2 w.length + 1))) :
    2 * nqmProb (gapPosNQM M₁ M₂ b) w (gapPosStart S₁ S₂ b c₁ c₂ T₀ w.length) (b * T₀ + 3) - 1 =
      ((M₁.acceptCount T₀ (Cfg.init M₁.initial w) : ℚ) -
        (M₂.acceptCount T₀ (Cfg.init M₂.initial w) : ℚ)) / (2 : ℚ) ^ (b * T₀ + 1) := by
  let s₀ := gapPosStart S₁ S₂ b c₁ c₂ T₀ w.length
  let Q := gapPosNQM M₁ M₂ b
  have hstep0_false : Q.step w s₀ false =
      { s₀ with mode := 1, id := startID M₁.toNTM s₀.radix1, sub := 0, acc := 0 } := by
    simp [NondeterministicQueryMachine.step, Q, gapPosNQM, gapPosNext, s₀, gapPosStart]
  have hstep0_true : Q.step w s₀ true =
      { s₀ with mode := 2, id := startID M₂.toNTM s₀.radix2, sub := 0, acc := 0 } := by
    simp [NondeterministicQueryMachine.step, Q, gapPosNQM, gapPosNext, s₀, gapPosStart]
  -- Instantiate `ModeSim` for mode `1` (`M₁`, sign `+1`) and mode `2` (`M₂`, sign `-1`).
  let mkCtx {k : ℕ} {S : Type} [Fintype S] (M : MultiTapeCTM k Bool S)
      (doneMode mode : ℕ) (sgn : ℚ) (readB : GapPosState → ℕ)
      (hstep : ∀ s bit, s.mode = mode →
        Q.step w s bit = gapSimStep M b doneMode (readB s) s
          w[queryIndex (k := k) (readB s) s.id]? bit)
      (hconst : ∀ s, s.mode = mode → ∀ bit, readB (Q.step w s bit) = readB s)
      (hm : mode < 4)
      (hdone : ∀ s fuel, s.mode = doneMode → 2 * nqmProb Q w s fuel - 1 = sgn) :
      ModeSim Q M b doneMode mode sgn w :=
    { readB, readB_const := hconst, halted_false := fun s h => by simp [Q, gapPosNQM, h, hm],
      step_eq := hstep, mode3_prob := fun s fuel hm3 => nqmProb_mode3 M₁ M₂ b w s hm3 fuel,
      done_bias := hdone }
  let ctx₁ := mkCtx M₁ 4 1 1 (·.radix1)
    (fun s bit hm => gapPosNQM_step_mode1 M₁ M₂ b w hm bit)
    (fun s hm bit => (gapPosNQM_step_mode1 M₁ M₂ b w hm bit) ▸
      (gapSimStep_radix M₁ b 4 s.radix1 s _ bit).1) (by decide) fun s fuel hm4 => by
      rw [nqmProb_of_halted Q w (by simp [Q, gapPosNQM, hm4])]
      norm_num [Q, gapPosNQM, hm4]
  let ctx₂ := mkCtx M₂ 5 2 (-1) (·.radix2)
    (fun s bit hm => gapPosNQM_step_mode2 M₁ M₂ b w hm bit)
    (fun s hm bit => (gapPosNQM_step_mode2 M₁ M₂ b w hm bit) ▸
      (gapSimStep_radix M₂ b 5 s.radix2 s _ bit).2) (by decide) fun s fuel hm5 => by
      rw [nqmProb_of_halted Q w (by simp [Q, gapPosNQM, hm5])]
      norm_num [Q, gapPosNQM, hm5]
  have hbias₁ := nqmBias_sim_eq ctx₁ hb hbound₁ hs₁ T₀
    (Cfg.init M₁.initial w) (M₁.toNTM.initView w) (MultiTapeNTM.viewRep_init w) .refl
    { s₀ with mode := 1, id := startID M₁.toNTM s₀.radix1, sub := 0, acc := 0 }
    ⟨rfl, rfl, rfl, (vertexID_init M₁.toNTM s₀.radix1 w).symm⟩ rfl rfl rfl (b * T₀ + 2) le_rfl
  have hbias₂ := nqmBias_sim_eq ctx₂ hb hbound₂ hs₂ T₀
    (Cfg.init M₂.initial w) (M₂.toNTM.initView w) (MultiTapeNTM.viewRep_init w) .refl
    { s₀ with mode := 2, id := startID M₂.toNTM s₀.radix2, sub := 0, acc := 0 }
    ⟨rfl, rfl, rfl, (vertexID_init M₂.toNTM s₀.radix2 w).symm⟩ rfl rfl rfl (b * T₀ + 2) le_rfl
  -- Average the two mode biases across the initial root coin flip.
  change 2 * nqmProb Q w s₀ ((b * T₀ + 2) + 1) - 1 = _
  rw [bias_succ_of_not_halted (by simp [Q, gapPosNQM, s₀, gapPosStart]),
    hstep0_false, hstep0_true, hbias₁, hbias₂, pow_succ]
  ring

end GapPosCompilation

/-- **Direction 2 of Allender–Ogihara (`(GapL > 0) ⊆ PL`)**: any language defined by strict
inequality `f₂ a < f₁ a` of two `#L` functions belongs to native probabilistic logspace `PL`
[AllenderOgihara1996]. -/
theorem mem_PL_of_exists_SharpL_lt {α : Type} {enc : α ↪ List Bool} {A : Set α}
    {f₁ f₂ : α → ℕ} (hf₁ : f₁ ∈ SharpL enc) (hf₂ : f₂ ∈ SharpL enc)
    (hiff : ∀ a, a ∈ A ↔ f₂ a < f₁ a) : A ∈ PL enc := by
  classical
  obtain ⟨k₁, S₁, hfin₁, M₁, c₁, hM₁⟩ := hf₁
  obtain ⟨k₂, S₂, hfin₂, M₂, c₂, hM₂⟩ := hf₂
  let := Fintype.ofFinite S₁
  let := Fintype.ofFinite S₂
  -- Choose a shared branch-width bound `b ≥ 1` and a shared polynomial clock exponent `d`.
  obtain ⟨b₁, hb₁pos, hb₁⟩ := M₁.exists_branchWidth
  obtain ⟨b₂, _, hb₂⟩ := M₂.exists_branchWidth
  let b := max b₁ b₂
  have hb_pos : 1 ≤ b := le_trans hb₁pos (le_max_left b₁ b₂)
  have hbound₁ := tr_length_le_of_branchWidth M₁ (le_max_left b₁ b₂) hb₁
  have hbound₂ := tr_length_le_of_branchWidth M₂ (le_max_right b₁ b₂) hb₂
  obtain ⟨d₁, hd₁⟩ := acceptCount_polyClock_eq M₁ hM₁
  obtain ⟨d₂, hd₂⟩ := acceptCount_polyClock_eq M₂ hM₂
  let d := max d₁ d₂
  have hclock₁ := hd₁ d (le_max_left d₁ d₂)
  have hclock₂ := hd₂ d (le_max_right d₁ d₂)
  -- Compile `gapPosNQM M₁ M₂ b` into a native fair-coin logspace machine `Native.table`.
  let Q := gapPosNQM M₁ M₂ b
  let start : α → GapPosState := fun a =>
    gapPosStart S₁ S₂ b c₁ c₂ (polyClock d (enc a).length) (enc a).length
  obtain ⟨R⟩ := gapPosNQM_exists_routines M₁ M₂ enc b c₁ c₂ d
  have hhalt : ∀ a,
      (Q.withInit (start a)).HaltsWithin (enc a) (b * polyClock d (enc a).length + 3) := by
    intro a choices hlen
    cases choices with
    | nil => simp at hlen
    | cons bit rest =>
      rw [NondeterministicQueryMachine.run, NondeterministicQueryMachine.init_withInit,
        NondeterministicQueryMachine.replay_withInit, NondeterministicQueryMachine.replay_cons]
      have hrest : b * polyClock d (enc a).length + 2 ≤ rest.length := by
        simp only [List.length_cons] at hlen
        omega
      cases bit <;>
        exact gapPosNQM_halts_sim M₁ M₂ b (enc a) (b * polyClock d (enc a).length) _
          (by simp [NondeterministicQueryMachine.step, Q, gapPosNQM, gapPosNext, start,
            gapPosStart])
          (by simp [NondeterministicQueryMachine.step, Q, gapPosNQM, gapPosNext, start,
            gapPosStart])
          rest hrest
  obtain ⟨L, d', hLd'⟩ := R.exists_logSpace_polyClock hhalt
  let : Finite R.SI := R.finiteI
  let : ∀ b', Finite (R.SP b') := R.finiteP
  let : Finite R.SF := R.finiteF
  refine ⟨R.k, Native.State R.SI R.SP R.SF, inferInstance,
    Native.table R.I R.P R.F R.C, L, fun a => ?_⟩
  obtain ⟨hspace, htime⟩ := hLd' a
  refine ⟨hspace, polyClock d' (enc a).length, htime, ?_⟩
  -- Match strict-majority acceptance with positive root bias `f₁ a - f₂ a > 0`.
  have hrat := table_acceptCoins_ratio R a htime (hhalt a)
  set T₀ := polyClock d (enc a).length
  have hprob_root := gapPosNQM_root_bias M₁ M₂ b c₁ c₂ T₀ (enc a) hb_pos hbound₁ hbound₂
    (hM₁ a).1 (hM₂ a).1
  rw [hclock₁ a, hclock₂ a] at hprob_root
  have hgt_iff : 2 ^ polyClock d' (enc a).length <
      2 * (Native.table R.I R.P R.F R.C).acceptCoins (enc a) (polyClock d' (enc a).length) ↔
      0 < 2 * nqmProb Q (enc a) (start a) (b * T₀ + 3) - 1 := by
    rw [← hrat, sub_pos, mul_div_assoc', one_lt_div (by positivity)]
    exact_mod_cast Iff.rfl
  rw [hiff a, hgt_iff, hprob_root, div_pos_iff_of_pos_right (by positivity), sub_pos]
  exact_mod_cast Iff.rfl

end Cslib.Complexity
