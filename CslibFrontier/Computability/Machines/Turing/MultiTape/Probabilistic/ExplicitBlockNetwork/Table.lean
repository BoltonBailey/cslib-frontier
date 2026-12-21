/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ExplicitBlockNetwork.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.IntervalCount
import CslibFrontier.Foundations.Data.Fin.Prod
import CslibFrontier.Foundations.Data.List.IdxOf

/-!
# The tables of an explicit block-counting network, on numbers

The tables of the explicit block-counting network of a schedule
(`Turing.MultiTapePTM.explicitBlockNetwork`) are values of the tensors of the block-counting
network (`Turing.MultiTapePTM.blockNetwork`) at letters read from the bits of a table index. This
module computes them from numbers, the form in which a polynomial-time construction produces
them.

* **Letters from numbers.** A letter is read as its number (`Turing.MultiTapePTM.letterEquiv`),
  and every natural number is decoded to a letter (`Turing.MultiTapePTM.decodeLetter`), inverting
  the numbering (`Turing.MultiTapePTM.decodeLetter_letterEquiv`). The control record of a number
  is computed on plain data by division and remainder (`Turing.MultiTapePTM.decodeControlData`),
  and so are the cells of block contents (`Turing.MultiTapePTM.contentsCellNum`) and the accepting
  weight (`Turing.MultiTapePTM.acceptNum`).
* **The window entering an interval.** The previous appearance of a block in windows is a search
  over the earlier intervals (`Turing.MultiTapePTM.lastBeforeNum_eq`), and its window entry is a
  digit-count difference (`Turing.MultiTapePTM.portOfNum`).
* **The tensors on numbers.** Given the numbers of the letters on all edges, the tensor of an
  interval is an interval count on plain data (`Turing.MultiTapePTM.localIntervalCount`) when the
  letters leaving it have the right kinds, and zero otherwise; the sinks are the accepting weight
  or `1` (`Turing.MultiTapePTM.blockNetwork_tensor_decodeLetter`).

## Main definitions

* `Turing.MultiTapePTM.decodeControlData`, `Turing.MultiTapePTM.decodeLetter`,
  `Turing.MultiTapePTM.contentsCellNum`, `Turing.MultiTapePTM.acceptNum`: decoding letters.
* `Turing.MultiTapePTM.lastBeforeNum`, `Turing.MultiTapePTM.portOfNum`: previous appearances and
  window entries on numbers.
* `Turing.MultiTapePTM.intervalEntryNum`, `Turing.MultiTapePTM.oldEntryNum`: the tensors of the
  block-counting network on numbers.

## Main results

* `Turing.MultiTapePTM.decodeControlData_controlEquiv`,
  `Turing.MultiTapePTM.decodeLetter_letterEquiv`: decoding inverts the numberings.
* `Turing.MultiTapePTM.card_intervalHolds`: the tensor of an interval is an interval count.
* `Turing.MultiTapePTM.blockNetwork_tensor_decodeLetter`: the tensors on numbers.
-/

public section

namespace Turing.MultiTapePTM

open Cslib.Circuits.Frontier
open Cslib.ForMathlib.List (idxOf_map_of_injective)

variable {k q s : ℕ} {State : Type}

/-! ### Products of numberings -/

/-- Digit `r < b` in base `3` of a number is that of its remainder modulo `3 ^ b`. -/
private theorem mod_pow_div_pow_mod (x : ℕ) {r b : ℕ} (hr : r < b) :
    x % 3 ^ b / 3 ^ r % 3 = x / 3 ^ r % 3 := by
  obtain ⟨d, rfl⟩ : ∃ d, b = r + (d + 1) := ⟨b - r - 1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

private theorem equivFin_symm_eq_accept_iff {t : ℕ} (ht : t < 3) :
    OutputSummary.equivFin.symm ⟨t, ht⟩ = .accept ↔ t = 1 := by
  interval_cases t <;> simp [OutputSummary.equivFin]

/-! ### Decoding letters -/

/-- The number of control records, which come first among the letters. -/
@[expose] def controlCount (k s b : ℕ) : ℕ := (s + 1) * (b ^ (k + 1) * 3)

/-- The number of letters. -/
@[expose] def letterCount (k s b : ℕ) : ℕ := controlCount k s b + 3 ^ b

section Decode

variable (e : State ≃ Fin s) (b : ℕ)

/-- The state numbered `i ≤ s`: none for `0`, and the state numbered `i - 1` by `e` otherwise. -/
@[expose] def stateOfFin (i : Fin (s + 1)) : Option State :=
  ((Equiv.optionCongr e).trans (finSuccEquiv s).symm).symm i

/-- **The control record of a number**, on plain data: the state from the quotient by
`b ^ (k + 1) * 3` (capped at `s`), the offsets as digits in base `b` and the output track from the
remainder. -/
@[expose] def decodeControlData (n : ℕ) : ControlData k State where
  state := stateOfFin e ⟨min s (n / (b ^ (k + 1) * 3)) % (s + 1), Nat.mod_lt _ (by omega)⟩
  offsets head := n % (b ^ (k + 1) * 3) / 3 / b ^ ((finSuccEquiv k).symm head : ℕ) % b
  track := OutputSummary.equivFin.symm ⟨n % (b ^ (k + 1) * 3) % 3, Nat.mod_lt _ (by omega)⟩

/-- **Decoding control records inverts their numbering.** -/
theorem decodeControlData_controlEquiv [NeZero b] (c : BlockControl k State b) :
    decodeControlData e b (controlEquiv e c) = controlData c := by
  obtain ⟨st, off, tr⟩ := c
  dsimp only [controlEquiv]
  simp only [decodeControlData, controlData, stateOfFin, Equiv.trans_apply,
    Equiv.symm_trans_apply, Equiv.coe_fn_mk, Equiv.prodCongr_apply, Prod.map_apply,
    finProdFinEquiv_val_mod, finProdFinEquiv_val_div,
    Nat.min_eq_right (Nat.le_of_lt_succ (Fin.isLt _)), Nat.mod_eq_of_lt (Fin.isLt _),
    Fin.eta, Equiv.symm_apply_apply]
  congr 1
  funext head
  simp only [← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply, Equiv.arrowCongr_apply,
    Function.comp_apply, val_zmodEquiv, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- The control record entering an interval from a letter number: the decoded record of a control
letter, and the default record of block contents. -/
@[expose] def controlDataOfNum (n : ℕ) : ControlData k State :=
  if n < controlCount k s b then decodeControlData e b n else ⟨none, fun _ => 0, .empty⟩

/-- The cell `r` of the block contents numbered `n`, blank for a control record. -/
@[expose] def contentsCellNum (k s b n r : ℕ) : Option Bool :=
  if n < controlCount k s b then none
  else cellEquiv.symm ⟨(n - controlCount k s b) / 3 ^ r % 3, Nat.mod_lt _ (by omega)⟩

/-- The accepting weight of the letter numbered `n`: one for a control record with output track
`accept`. -/
@[expose] def acceptNum (k s b n : ℕ) : ℕ :=
  if n < controlCount k s b ∧ n % (b ^ (k + 1) * 3) % 3 = 1 then 1 else 0

variable [NeZero b]

/-- **The letter of a number**: the control record of that number for a number below
`controlCount`, and otherwise the block contents of the remainder of `n - controlCount` modulo
`3 ^ b`. Below `letterCount` this inverts `Turing.MultiTapePTM.letterEquiv`. -/
@[expose] def decodeLetter (n : ℕ) : BlockLetter k State b :=
  if h : n < controlCount k s b then .inl ((controlEquiv e).symm ⟨n, h⟩)
  else .inr ((contentsEquiv b).symm
    ⟨(n - controlCount k s b) % 3 ^ b, Nat.mod_lt _ (by positivity)⟩)

/-- **Decoding letters inverts their numbering.** -/
theorem decodeLetter_letterEquiv (l : BlockLetter k State b) :
    decodeLetter e b (letterEquiv e l) = l := by
  rcases l with c | w
  · simp [letterEquiv, controlCount, decodeLetter, (controlEquiv e c).isLt]
  · simp [letterEquiv, controlCount, decodeLetter, Nat.mod_eq_of_lt (contentsEquiv b w).isLt]

/-- Below `letterCount`, the letter of a number is the numbered letter. -/
theorem decodeLetter_of_lt {n : ℕ} (hn : n < letterCount k s b) :
    decodeLetter e b n = (letterEquiv e).symm ⟨n, hn⟩ := by
  simpa only [Equiv.apply_symm_apply, Fin.val_mk] using
    decodeLetter_letterEquiv e b ((letterEquiv e).symm ⟨n, hn⟩)

/-- The control record of a decoded letter. -/
theorem controlData_control_decodeLetter (n : ℕ) :
    controlData (decodeLetter (k := k) e b n).control = controlDataOfNum e b n := by
  unfold decodeLetter controlDataOfNum
  split_ifs with h
  · simpa only [BlockLetter.control, Equiv.apply_symm_apply] using
      (decodeControlData_controlEquiv e b ((controlEquiv e).symm ⟨n, h⟩)).symm
  · simp only [BlockLetter.control, controlData, Pi.zero_apply, ZMod.val_zero]

/-- The cells of a decoded letter. -/
theorem contents_decodeLetter (n : ℕ) (r : ZMod b) :
    (decodeLetter (k := k) e b n).contents r = contentsCellNum k s b n r.val := by
  unfold decodeLetter contentsCellNum
  split_ifs with h
  · rfl
  · simp only [BlockLetter.contents, contentsEquiv, Equiv.symm_trans_apply, Equiv.arrowCongr_symm,
      Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_symm]
    congr 1
    exact Fin.ext (by simpa only [finFunctionFinEquiv_symm_apply_val, val_zmodEquiv] using
      mod_pow_div_pow_mod _ (ZMod.val_lt r))

/-- The accepting weight of a decoded letter. -/
theorem acceptWeight_decodeLetter (n : ℕ) :
    acceptWeight (decodeLetter (k := k) e b n) = acceptNum k s b n := by
  unfold decodeLetter acceptNum
  by_cases h : n < controlCount k s b
  · have htr := congrArg (·.track)
      (decodeControlData_controlEquiv e b ((controlEquiv e).symm ⟨n, h⟩))
    simp only [Equiv.apply_symm_apply, controlData, decodeControlData] at htr
    simp only [h, ↓reduceDIte, acceptWeight, ← htr, equivFin_symm_eq_accept_iff, true_and]
  · simp only [h, ↓reduceDIte, acceptWeight, false_and, ↓reduceIte]

end Decode

/-! ### The window entering an interval, on numbers -/

/-- The last interval before `i` whose window contains the block `δ` of interval `i`'s window,
for the head with digit offset `c`, found by searching the earlier intervals from the latest. -/
@[expose] def lastBeforeNum (k σ c i δ : ℕ) : Option ℕ :=
  ((List.range i).find? fun j => inWindowNum k σ c i δ (i - 1 - j)).map fun j => i - 1 - j

/-- **Previous appearances on numbers.** -/
theorem lastBeforeNum_eq (σ : ℕ) (i : Fin q) (h : Fin k) (δ : Fin 3) :
    lastBeforeNum k σ (h + 1) i δ =
      (lastBefore (InWindow (scheduleOfNat k q σ) h
        (portBlock (scheduleOfNat k q σ) i h δ)) i).map Fin.val := by
  cases hl : lastBefore (InWindow (scheduleOfNat k q σ) h
      (portBlock (scheduleOfNat k q σ) i h δ)) i with
  | none =>
    simp only [Option.map_none, lastBeforeNum, Option.map_eq_none_iff, List.find?_eq_none,
      List.mem_range]
    exact fun j hj hw => lastBefore_eq_none_iff.mp hl ⟨i - 1 - j, by omega⟩
      (Fin.lt_def.mpr (show (i : ℕ) - 1 - j < i by omega))
      ((inWindowNum_iff σ i ⟨i - 1 - j, by omega⟩ h δ).mp hw)
  | some i' =>
    obtain ⟨hlt, hw, hmax⟩ := lastBefore_eq_some_iff.mp hl
    refine Option.map_eq_some_iff.mpr ⟨(i : ℕ) - 1 - i', List.find?_range_eq_some.mpr
      ⟨by simpa only [show (i : ℕ) - 1 - (i - 1 - i') = i' by omega] using
          (inWindowNum_iff σ i i' h δ).mpr hw,
       List.mem_range.mpr (by omega), fun j hj => by
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
          inWindowNum_iff σ i ⟨i - 1 - j, by omega⟩ h δ]
        exact hmax ⟨i - 1 - j, by omega⟩ (Fin.lt_def.mpr (show (i' : ℕ) < i - 1 - j by omega))
          (Fin.lt_def.mpr (show (i : ℕ) - 1 - j < i by omega))⟩, by omega⟩

/-- The window entry, in the window of interval `i'`, of the block `δ` of interval `i`'s window,
for the head with digit offset `c`: `b(i) + δ - b(i') mod 3` from the digit counts. -/
@[expose] def portOfNum (k σ c i i' δ : ℕ) : ℕ :=
  (digitCount k σ c 2 i + digitCount k σ c 0 i' + δ -
    (digitCount k σ c 0 i + digitCount k σ c 2 i')) % 3

/-- **Window entries on numbers.** -/
theorem val_portOf (σ : ℕ) (i i' : Fin q) (h : Fin k) (δ : Fin 3) :
    (portOf (scheduleOfNat k q σ) i' h (portBlock (scheduleOfNat k q σ) i h δ) : ℕ) =
      portOfNum k σ (h + 1) i i' δ := by
  simp only [portOf, portBlock, scheduleBlock_scheduleOfNat σ i.isLt.le,
    scheduleBlock_scheduleOfNat σ i'.isLt.le, finSuccEquiv_symm_some, Fin.val_succ, portOfNum]
  exact congrArg (· % 3) (by omega)

/-! ### The tensor of an interval -/

section Interval

variable (machine : MultiTapePTM k Bool State) (input : List Bool) (b : ℕ) (σ : Schedule k q)

open scoped Classical in
/-- **The tensor of an interval is an interval count** when the letters leaving it are a control
record and block contents. -/
theorem card_intervalHolds (i : Fin q) {x : BlockEdge k q → BlockLetter k State b}
    {cOut : BlockControl k State b} {wOut : Fin k → Fin 3 → ZMod b → Option Bool}
    (hc : x (.control i) = .inl cOut) (hw : ∀ h d, x (.window i h d) = .inr (wOut h d)) :
    (Finset.univ.filter fun u => machine.IntervalHolds input b σ i x u).card =
      machine.intervalCount b input (scheduleBlock σ i) (σ i) (machine.inControl b i x)
        (inWindow σ i x) cOut wOut := by
  refine congrArg Finset.card (Finset.ext fun u => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, IntervalHolds, hc, hw, Sum.inl.injEq,
    Sum.inr.injEq]
  exact ⟨fun ⟨_, _, hstep, rfl, hw'⟩ => (funext₂ fun h d => (hw' h d).symm) ▸ hstep,
    fun hstep => ⟨cOut, wOut, hstep, rfl, fun _ _ => rfl⟩⟩

open scoped Classical in
/-- The tensor of an interval vanishes when a letter leaving it has the wrong kind. -/
theorem card_intervalHolds_eq_zero (i : Fin q) {x : BlockEdge k q → BlockLetter k State b}
    (hx : ¬ ((∃ cOut, x (.control i) = .inl cOut) ∧
      ∀ h d, ∃ w, x (.window i h d) = .inr w)) :
    (Finset.univ.filter fun u => machine.IntervalHolds input b σ i x u).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro u - ⟨cOut, wOut, -, hc, hw⟩
  exact hx ⟨⟨cOut, hc⟩, fun h d => ⟨_, hw h d⟩⟩

end Interval

/-! ### The tensors on numbers -/

section Tensors

variable (e : State ≃ Fin s) (b : ℕ)

/-- The block indices at the start of interval `i` of the schedule of `σ`, as digit counts. -/
@[expose] def blockIndexNum (k σ i : ℕ) : Option (Fin k) → ℤ := fun head =>
  (digitCount k σ ((finSuccEquiv k).symm head) 2 i : ℤ) -
    digitCount k σ ((finSuccEquiv k).symm head) 0 i

/-- The movements of the blocks in interval `i` of the schedule of `σ`. -/
@[expose] def blockMoveNum (k σ i : ℕ) : Option (Fin k) → SignType := fun head =>
  signEquiv.symm ⟨σ / 3 ^ (((finSuccEquiv k).symm head : ℕ) + (k + 1) * i) % 3,
    Nat.mod_lt _ (by norm_num)⟩

/-- The control record entering interval `i`, from the letter numbers `L` of the edges. -/
@[expose] def inControlNum (initial : State) (L : ℕ → ℕ) (i : ℕ) : ControlData k State :=
  if i = 0 then ⟨some initial, fun _ => 0, .empty⟩ else controlDataOfNum e b (L (i - 1))

/-- The cells of the window of work tape `h` entering interval `i`, from the letter numbers `L`
of the edges of a schedule number `σ` with `q` intervals. -/
@[expose] def inCellsNum (k q s b σ : ℕ) (L : ℕ → ℕ) (i h : ℕ) : List (Option Bool) :=
  (List.range (3 * b)).map fun c =>
    (lastBeforeNum k σ (h + 1) i (c / b)).elim none fun i' =>
      contentsCellNum k s b (L (q + (portOfNum k σ (h + 1) i i' (c / b) + 3 * h + k * 3 * i')))
        (c % b)

/-- The cells of the window of work tape `h` leaving interval `i`, from the letter numbers `L`
of the edges. -/
@[expose] def outCellsNum (k q s b : ℕ) (L : ℕ → ℕ) (i h : ℕ) : List (Option Bool) :=
  (List.range (3 * b)).map fun c =>
    contentsCellNum k s b (L (q + (c / b + 3 * h + k * 3 * i))) (c % b)

variable [DecidableEq State] (machine : MultiTapePTM k Bool State) (input : List Bool)

/-- **The tensor of interval `i` on numbers**, from the letter numbers `L` of the edges: the
interval count on plain data when the control edge leaving `i` carries a control record and its
block edges carry block contents, and zero otherwise. -/
@[expose] def intervalEntryNum (q σ : ℕ) (L : ℕ → ℕ) (i : ℕ) : ℕ :=
  if L i < controlCount k s b ∧
      ∀ h : Fin k, ∀ δ : Fin 3, ¬ L (q + (δ + 3 * h + k * 3 * i)) < controlCount k s b then
    machine.localIntervalCount b input (blockIndexNum k σ i) (blockMoveNum k σ i)
      (inControlNum e b machine.initial L i) (fun h => inCellsNum k q s b σ L i h)
      (decodeControlData e b (L i)) (fun h => outCellsNum k q s b L i h)
  else 0

/-- **The tensor of an old vertex on numbers**: an interval (`v < q`), or the sink of the edge
numbered `v - q`, which accepts the last control record and is `1` otherwise. -/
@[expose] def oldEntryNum (q σ : ℕ) (L : ℕ → ℕ) (v : ℕ) : ℕ :=
  if v < q then intervalEntryNum e b machine input q σ L v
  else if v - q + 1 = q then acceptNum k s b (L (v - q)) else 1

end Tensors

/-! ### The tensors of the block-counting network on numbers -/

section TensorEq

variable (e : State ≃ Fin s) (b : ℕ) [NeZero b]

/-- A decoded letter is a control record exactly below `controlCount`. -/
theorem exists_decodeLetter_eq_inl_iff (n : ℕ) :
    (∃ c, decodeLetter (k := k) e b n = .inl c) ↔ n < controlCount k s b := by
  unfold decodeLetter
  split_ifs with h <;> simp [h]

/-- A decoded letter is block contents exactly from `controlCount` on. -/
theorem exists_decodeLetter_eq_inr_iff (n : ℕ) :
    (∃ w, decodeLetter (k := k) e b n = .inr w) ↔ ¬ n < controlCount k s b := by
  unfold decodeLetter
  split_ifs with h <;> simp [h]

variable [DecidableEq State] (machine : MultiTapePTM k Bool State) (input : List Bool)

/-- **The tensors of the block-counting network on numbers.** At the letters decoded from numbers
`L` of the edges (`Turing.MultiTapePTM.decodeLetter`), the tensor of an old vertex of the explicit
network is `Turing.MultiTapePTM.oldEntryNum` at its number. -/
theorem blockNetwork_tensor_decodeLetter (σ : ℕ) (u : Fin q ⊕ BlockEdge k q) (L : ℕ → ℕ) :
    (machine.blockNetwork input b (scheduleOfNat k q σ)).tensor u
        (fun e' => decodeLetter e b (L (blockEdgeEquiv k q e'))) =
      oldEntryNum e b machine input q σ L
        (explicitVertexEquiv k q (letterBits k s b) (.inl u)) := by
  let x : BlockEdge k q → BlockLetter k State b :=
    fun e' => decodeLetter e b (L (blockEdgeEquiv k q e'))
  have hc3 {c : ℕ} (hc : c ∈ List.range (3 * b)) : c / b < 3 :=
    Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using List.mem_range.mp hc)
  rcases u with i | (i | ⟨i, h₀, d₀⟩)
  · rw [val_explicitVertexEquiv_interval, oldEntryNum, ite_eq_left i.isLt, intervalEntryNum,
      blockNetwork_tensor_interval]
    split_ifs with hcond
    · obtain ⟨hctl, hblk⟩ := hcond
      have hc : x (.control i) = .inl (x (.control i)).control := by
        simp [x, val_blockEdgeEquiv_control, decodeLetter, hctl, BlockLetter.control]
      have hw h d : x (.window i h d) = .inr (x (.window i h d)).contents := by
        simp [x, val_blockEdgeEquiv_window, decodeLetter, hblk h d, BlockLetter.contents]
      rw [card_intervalHolds machine input b _ i hc hw, ← localIntervalCount_eq_intervalCount]
      congr 1
      · exact funext (scheduleBlock_scheduleOfNat σ i.isLt.le)
      · unfold inControl inControlNum
        split_ifs
        · simp only [controlData, Pi.zero_apply, ZMod.val_zero]
        · simp [x, val_blockEdgeEquiv_control, controlData_control_decodeLetter]
      · exact funext fun h => List.map_congr_left fun c hc => by
          rw [dite_eq_left (hc3 hc), inWindow, lastBeforeNum_eq σ i h ⟨c / b, hc3 hc⟩]
          cases lastBefore (InWindow (scheduleOfNat k q σ) h
              (portBlock (scheduleOfNat k q σ) i h ⟨c / b, hc3 hc⟩)) i <;>
            simp [x, val_blockEdgeEquiv_window, contents_decodeLetter, val_portOf]
      · simp [x, val_blockEdgeEquiv_control, controlData_control_decodeLetter, controlDataOfNum,
          hctl]
      · exact funext fun h => List.map_congr_left fun c hc => by
          simp [dite_eq_left (hc3 hc), x, val_blockEdgeEquiv_window, contents_decodeLetter]
    · exact card_intervalHolds_eq_zero machine input b _ i (by
        simpa only [x, val_blockEdgeEquiv_control, val_blockEdgeEquiv_window,
          exists_decodeLetter_eq_inl_iff, exists_decodeLetter_eq_inr_iff] using hcond)
  · simp [val_explicitVertexEquiv_sink, val_blockEdgeEquiv_control, oldEntryNum,
      blockNetwork_tensor_controlSink, acceptWeight_decodeLetter]
  · rw [val_explicitVertexEquiv_sink, val_blockEdgeEquiv_window, oldEntryNum,
      ite_eq_right (by omega), ite_eq_right (by omega), blockNetwork_tensor_blockSink]

end TensorEq

/-! ### Reading letters from table indices -/

section Read

variable (e : State ≃ Fin s) (b : ℕ) [NeZero b]

/-- Bits are the code of a letter exactly when they write its number. -/
theorem letterCode_eq_iff (l : BlockLetter k State b) (bits : Fin (letterBits k s b) → Bool) :
    letterCode e l = bits ↔ (letterEquiv e l : ℕ) = Cslib.BitString.lsbValue (List.ofFn bits) := by
  have hlt : (letterEquiv e l : ℕ) < 2 ^ letterBits k s b :=
    (letterEquiv e l).isLt.trans_le card_letter_le_two_pow
  refine ⟨?_, fun h => funext fun r => by
    simp [letterCode, h, Cslib.BitString.testBit_lsbValue]⟩
  rintro rfl
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Cslib.BitString.testBit_lsbValue]
  by_cases hi : i < letterBits k s b
  · simp [letterCode, hi]
  · simp [hi, Nat.testBit_lt_two_pow (hlt.trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp hi)))]

/-- **Reading a letter code**: bits are the code of a letter exactly when the number they write is
below `letterCount`. -/
theorem mem_range_letterCode_iff (bits : Fin (letterBits k s b) → Bool) :
    bits ∈ Set.range (letterCode (k := k) e) ↔
      Cslib.BitString.lsbValue (List.ofFn bits) < letterCount k s b := by
  refine ⟨fun ⟨l, hl⟩ => (letterCode_eq_iff e b l bits).mp hl ▸ (letterEquiv e l).isLt,
    fun h => ⟨(letterEquiv e).symm ⟨_, h⟩, (letterCode_eq_iff e b _ bits).mpr (by simp)⟩⟩

/-- The letter read from the code `bits` is the decoded letter of their number. -/
theorem invFun_letterCode {bits : Fin (letterBits k s b) → Bool}
    (h : Cslib.BitString.lsbValue (List.ofFn bits) < letterCount k s b) :
    Function.invFun (letterCode (k := k) e) bits =
      decodeLetter e b (Cslib.BitString.lsbValue (List.ofFn bits)) := by
  rw [← (letterCode_eq_iff e b _ bits).mp
    (Function.invFun_eq ((mem_range_letterCode_iff e b bits).mpr h)), decodeLetter_letterEquiv]

end Read

/-! ### The tables on numbers -/

section Tables

/-- The letter number read from the table index `j` at the `m` port numbers `base, …,
base + m - 1` of the port list `P`: its bit `r` is the bit of `j` at the position of port
`base + r` in `P`. -/
@[expose] def readNum (m : ℕ) (P : List ℕ) (j base : ℕ) : ℕ :=
  Cslib.BitString.lsbValue ((List.range m).map fun r => j.testBit (P.idxOf (base + r)))

/-- The first number of the explicit edges of the block edge numbered `n` at the old vertex
numbered `v`: its source halves when `v` is the interval it leaves, and its target halves
otherwise. -/
@[expose] def halfBase (k q m v n : ℕ) : ℕ :=
  if blockSrcNum k q n = v then m * n else q * (3 * k + 1) * m + m * n

/-- The letter numbers of the block edges read at the old vertex numbered `v` from the table
index `j` and the ports `P`. -/
@[expose] def lettersAt (k q m : ℕ) (P : List ℕ) (j v : ℕ) (n : ℕ) : ℕ :=
  readNum m P j (halfBase k q m v n)

/-- Whether every block edge at the old vertex numbered `v` carries a letter number, read from
the table index `j` and the ports `P`, below `letterCount`. -/
@[expose] def validNum (k q s b σ : ℕ) (P : List ℕ) (j v : ℕ) : Bool :=
  (List.range (q * (3 * k + 1))).all fun n =>
    !decide (blockSrcNum k q n = v ∨ edgeTargetNum k q σ n = v) ||
      decide (lettersAt k q (letterBits k s b) P j v n < letterCount k s b)

variable (e : State ≃ Fin s) (b : ℕ) [DecidableEq State] (machine : MultiTapePTM k Bool State)
  (input : List Bool)

/-- **The table entry on numbers** of the vertex numbered `v` with ports `P` at the table index
`j`: for an old vertex, its tensor at the letters read from `j` when they are all valid, and zero
otherwise; for the subdivision vertex of a copy, equality of the bits on its two halves. -/
@[expose] def tableEntryNum (q σ v : ℕ) (P : List ℕ) (j : ℕ) : ℕ :=
  if v < q * (3 * k + 2) then
    if validNum k q s b σ P j v then
      oldEntryNum e b machine input q σ (lettersAt k q (letterBits k s b) P j v) v
    else 0
  else if j.testBit (P.idxOf (v - q * (3 * k + 2))) =
      j.testBit (P.idxOf (q * (3 * k + 1) * letterBits k s b + (v - q * (3 * k + 2)))) then 1
    else 0

/-- **The table on numbers** of the vertex numbered `v`: its entries at all indices below
`2 ^ (number of ports)`. -/
@[expose] def explicitTableNum (q σ v : ℕ) : List ℕ :=
  (List.range (2 ^ (explicitPortsNum k q (letterBits k s b) σ v).length)).map
    (tableEntryNum e b machine input q σ v (explicitPortsNum k q (letterBits k s b) σ v))

/-- **The vertices of the explicit network on numbers**: the ports and the table of every vertex
number. -/
@[expose] def explicitVerticesNum (q σ : ℕ) : List (List ℕ × List ℕ) :=
  (List.range (q * (3 * k + 2) + q * (3 * k + 1) * letterBits k s b)).map fun v =>
    (explicitPortsNum k q (letterBits k s b) σ v, explicitTableNum e b machine input q σ v)

private theorem ofFn_eq_map_range {m : ℕ} (f : ℕ → Bool) :
    List.ofFn (fun r : Fin m => f r) = (List.range m).map f := by
  rw [List.ofFn_eq_map, ← List.map_coe_finRange_eq_range, List.map_map]
  rfl

variable [NeZero b]

/-- **The tables of the explicit network on numbers**: the table of every vertex of the
binarized, subdivided network, with the edges numbered by `explicitEdgeEquiv`, is
`explicitTableNum` at the number of the vertex. -/
theorem explicitTable_eq_explicitTableNum (σ : ℕ)
    (w : (Fin q ⊕ BlockEdge k q) ⊕ BlockEdge k q × Fin (letterBits k s b)) :
    ((machine.blockNetwork input b (scheduleOfNat k q σ)).binarize
        (letterCode e)).subdivide.explicitTable (explicitEdgeEquiv k q (letterBits k s b)) w =
      explicitTableNum e b machine input q σ (explicitVertexEquiv k q (letterBits k s b) w) := by
  set BN := machine.blockNetwork input b (scheduleOfNat k q σ)
  set ee := explicitEdgeEquiv k q (letterBits k s b)
  set ev := explicitVertexEquiv k q (letterBits k s b)
  set P := explicitPortsNum k q (letterBits k s b) σ (ev w)
  have hP : ((BN.binarize (letterCode e)).subdivide.explicitPorts ee w).map Fin.val = P :=
    map_val_explicitPorts machine input b (letterCode e) σ w
  unfold TensorNetwork.explicitTable explicitTableNum
  rw [← List.length_map (f := Fin.val), hP]
  refine List.map_congr_left fun j _ => ?_
  simp only [show ∀ p, ((BN.binarize (letterCode e)).subdivide.explicitPorts ee w).idxOf (ee p) =
      P.idxOf (ee p : ℕ) from fun p => by
    rw [← hP, idxOf_map_of_injective Fin.val_injective]]
  rcases w with u | ⟨e₀, r⟩
  · rw [tableEntryNum, ite_eq_left (explicitVertexEquiv_inl k q _ u),
      TensorNetwork.subdivide_tensor_inl]
    simp only [TensorNetwork.binarize]
    have hsrc e' : BN.src e' = u ↔ blockSrcNum k q (blockEdgeEquiv k q e') = ev (.inl u) := by
      simp [BN, blockNetwork_src, blockSrcNum_blockEdgeEquiv (letterBits k s b), ev, Fin.val_inj]
    have htgt e' : BN.tgt e' = u ↔ edgeTargetNum k q σ (blockEdgeEquiv k q e') = ev (.inl u) := by
      simp [BN, blockNetwork_tgt, edgeTargetNum_blockEdgeEquiv σ (letterBits k s b), ev,
        Fin.val_inj]
    set f : BlockEdge k q × Fin (letterBits k s b) → Bool := fun p =>
      if BN.src p.1 = u then j.testBit (P.idxOf (ee (.inl p) : ℕ))
      else j.testBit (P.idxOf (ee (.inr p) : ℕ))
    have hbits (e' : BlockEdge k q) :
        Cslib.BitString.lsbValue (List.ofFn (TensorNetwork.bitsOn f e')) =
          lettersAt k q (letterBits k s b) P j (ev (.inl u)) (blockEdgeEquiv k q e') := by
      simp only [lettersAt, readNum, halfBase, ← hsrc e', ← ofFn_eq_map_range]
      congr 2
      funext r
      rw [TensorNetwork.bitsOn_apply]
      dsimp only [f]
      split_ifs <;> simp [ee, val_explicitEdgeEquiv_inl, val_explicitEdgeEquiv_inr, add_comm,
        add_left_comm]
    have hcond : (∀ e', BN.src e' = u ∨ BN.tgt e' = u →
        TensorNetwork.bitsOn f e' ∈ Set.range (letterCode e)) ↔
        validNum k q s b σ P j (ev (.inl u)) = true := by
      simp only [validNum, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, ← imp_iff_not_or, mem_range_letterCode_iff,
        hbits, hsrc, htgt]
      exact ⟨fun h n hn => by
        simpa only [Equiv.apply_symm_apply, Fin.val_mk] using h ((blockEdgeEquiv k q).symm ⟨n, hn⟩),
        fun h e' => h _ (blockEdgeEquiv k q e').isLt⟩
    split_ifs with h1 h2 h2
    · rw [← blockNetwork_tensor_decodeLetter]
      refine BN.tensor_congr _ _ _ fun e' he' => ?_
      rw [invFun_letterCode e b ((mem_range_letterCode_iff e b _).mp (h1 e' he'))]
      exact congrArg (decodeLetter e b) (hbits e')
    · exact absurd (hcond.mp h1) h2
    · exact absurd (hcond.mpr h2) h1
    · rfl
  · rw [tableEntryNum, ite_eq_right (Nat.not_lt.mpr (le_explicitVertexEquiv_inr k q _ _)),
      TensorNetwork.subdivide_tensor_inr,
      show (ev (.inr (e₀, r)) : ℕ) - q * (3 * k + 2) =
        r + letterBits k s b * blockEdgeEquiv k q e₀ by
        rw [val_explicitVertexEquiv_inr, Nat.add_sub_cancel_left],
      val_explicitEdgeEquiv_inl, val_explicitEdgeEquiv_inr]

/-- **The explicit block-counting network on numbers**: `2 q (3 k + 1) m` edges and the vertices
`explicitVerticesNum`. -/
@[expose] def explicitNetworkNum (q σ : ℕ) : ExplicitTensorNetwork ℕ where
  numEdges := 2 * (q * (3 * k + 1) * letterBits k s b)
  vertices := explicitVerticesNum e b machine input q σ

/-- **The explicit block-counting network is computed on numbers**: for the schedule of `σ`,
`explicitBlockNetwork` is `explicitNetworkNum`. -/
theorem explicitBlockNetwork_eq_explicitNetworkNum (σ : ℕ) :
    machine.explicitBlockNetwork input b (scheduleOfNat k q σ) e =
      explicitNetworkNum e b machine input q σ := by
  rw [explicitBlockNetwork, TensorNetwork.toExplicit, explicitNetworkNum, explicitVerticesNum,
    ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  congr 1
  exact List.map_congr_left fun v _ => by
    simp only [Function.comp_apply, map_val_explicitPorts, explicitTable_eq_explicitTableNum,
      Equiv.apply_symm_apply]

end Tables

/-! ### Port counts -/

section PortCounts

/-- Every explicit edge starts at an old vertex. -/
theorem explicitSrcNum_lt {m σ j : ℕ} (hj : j < 2 * (q * (3 * k + 1) * m)) :
    explicitSrcNum k q m σ j < q * (3 * k + 2) := by
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hj)
  unfold explicitSrcNum
  split_ifs with hlt
  · simpa only [← blockSrcNum_blockEdgeEquiv m, Equiv.apply_symm_apply] using
      explicitVertexEquiv_inl k q m (.inl ((blockEdgeEquiv k q).symm
        ⟨j / m, (Nat.div_lt_iff_lt_mul hm).mpr hlt⟩).interval)
  · simpa only [← edgeTargetNum_blockEdgeEquiv σ m, Equiv.apply_symm_apply] using
      explicitVertexEquiv_inl k q m (edgeTarget (scheduleOfNat k q σ)
        ((blockEdgeEquiv k q).symm ⟨_, (Nat.div_lt_iff_lt_mul hm).mpr (by omega)⟩))

/-- Every explicit edge ends at a vertex. -/
theorem explicitTgtNum_lt {m j : ℕ} (hj : j < 2 * (q * (3 * k + 1) * m)) :
    explicitTgtNum k q m j < q * (3 * k + 2) + q * (3 * k + 1) * m := by
  unfold explicitTgtNum
  split_ifs <;> omega

/-- A number past the vertices has no ports. -/
theorem explicitPortsNum_eq_nil {m σ v : ℕ}
    (hv : q * (3 * k + 2) + q * (3 * k + 1) * m ≤ v) : explicitPortsNum k q m σ v = [] := by
  rw [explicitPortsNum, List.filter_eq_nil_iff]
  intro j hj
  simp only [decide_eq_true_eq, not_or]
  exact ⟨((explicitSrcNum_lt (σ := σ) (List.mem_range.mp hj)).trans_le (by omega)).ne,
    ((explicitTgtNum_lt (List.mem_range.mp hj)).trans_le hv).ne⟩

/-- **The degree bound on numbers**: every vertex number has at most
`2 (3 k + 1) (letterBits k s b)` ports. -/
theorem length_explicitPortsNum_le {State : Type} (machine : MultiTapePTM k Bool State)
    (b : ℕ) [NeZero b] (e : State ≃ Fin s) (σ v : ℕ) :
    (explicitPortsNum k q (letterBits k s b) σ v).length ≤ 2 * (3 * k + 1) * letterBits k s b := by
  by_cases hv : v < q * (3 * k + 2) + q * (3 * k + 1) * letterBits k s b
  · obtain ⟨⟨p, _⟩, hp, rfl⟩ := List.mem_map.mp
      ((map_fst_vertices_explicitBlockNetwork machine [] b e σ).symm ▸
        List.mem_map_of_mem (List.mem_range.mpr hv))
    exact ((machine.explicitBlockNetwork [] b (scheduleOfNat k q σ) e).length_le_maxDegree
      hp).trans (maxDegree_explicitBlockNetwork_le ..)
  · simp [explicitPortsNum_eq_nil (not_lt.mp hv)]

end PortCounts

end Turing.MultiTapePTM
