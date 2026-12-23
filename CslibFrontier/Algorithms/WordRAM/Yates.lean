/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Yates
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.Computability.WordRAM.Signed.Encoding
public import CslibFrontier.DataStructure.StateTransition
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard
import CslibFrontier.Computability.WordRAM.Realization.Signed
import CslibFrontier.Foundations.Data.BitString.FinFlip
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.ValidProg

/-!
# Yates's fast zeta and Möbius transforms on the word RAM

Checked standard-basis word-RAM (`Cslib.WordRAM.Basis.standard`) implementations of Yates's
algorithm (`CslibFrontier.Algorithms.Lean.Yates`) running in `O((n + 1) · 2 ^ n)` instructions:

* **Unsigned `ℕ` fast zeta transform (`exists_zetaNat_program`)**: transforms an encoded table
  `I : NatInstance` (`I.n :: I.entries.toList`) in place to `(Yates.zeta I.entries).toList` in at
  most `C * ((I.n + 1) * 2 ^ I.n)` instructions (`Program.ComputesListInTime`) at every width `w`
  with `I.FitsWidth w`, using a single uniform width-blind deterministic program
  (`¬prog.ReadsWidth`, `prog.IsRandFree`).
* **Signed `ℤ` fast zeta and Möbius transforms (`exists_zetaInt_program`,
  `exists_mobiusInt_program`)**: transforms an encoded integer table `I : IntInstance`
  (`I.n :: I.entries.toList.map Signed.encode`) in place via `Realization.Signed.signedAddProg`
  and `Realization.Signed.signedSubProg` to `(Yates.zeta I.entries).toList.map Signed.encode` and
  `(Yates.mobius I.entries).toList.map Signed.encode`, each in at most
  `C * ((I.n + 1) * 2 ^ I.n)` instructions (`Program.ComputesListInTime`) at every width `w` with
  `I.FitsWidth w`, using uniform width-blind deterministic programs (`¬prog.ReadsWidth`,
  `prog.IsRandFree`).

All three transforms instantiate one parameterized `Memory.Prog` in-place butterfly
(`butterflyProg`) realized via `realize` and lifted to `Basis.standard`. Each coordinate pass
`0 ≤ i < n` visits the `2 ^ (n - 1)` aligned pairs `(loIdx (2 ^ i) p, hiIdx (2 ^ i) p)` without
bitwise instructions, updating the input buffer starting at address `2` in place, writing the
output length `2 ^ n` to address `1`, and returning `1`. The in-place word-RAM butterfly
realization, memory layout, and word-size envelopes are original to this formalization over
[BjorklundHusfeldtKoivisto2009] and [Williams2014].

## Word-size conditions

* For `NatInstance`, every intermediate and final zeta entry is a sum of distinct entries of
  `I.entries`, hence at most `I.totalSum = ∑ k, I.entries[k]`. The envelope
  `I.wordBound = 4 * (2 ^ I.n + I.totalSum + 16)` covers all table entries, addresses, and loop
  counters (`I.FitsWidth w` means `Fits w I.wordBound`, so `w` of order
  `n + log (I.totalSum + 2)` bits suffices).
* For `IntInstance`, every intermediate and final zeta or Möbius entry is a `(±1)`-weighted sum
  of distinct entries of `I.entries`, hence has magnitude at most
  `I.sumAbs = ∑ k, I.entries[k].natAbs`. The envelope
  `I.wordBound = 8 * (2 ^ I.n + I.sumAbs + 16)` covers all `Signed.encode` words, intermediate
  signed additions and subtractions, addresses, and loop counters (`w` of order
  `n + log (I.sumAbs + 2)` bits suffices).

## Main definitions

* `Cslib.Algorithms.WordRAM.Yates.NatInstance`: unsigned `2 ^ n`-entry `ℕ` table instance with
  `encode`, `totalSum`, `wordBound`, and `FitsWidth`.
* `Cslib.Algorithms.WordRAM.Yates.IntInstance`: signed `2 ^ n`-entry `ℤ` table instance with
  `encode`, `sumAbs`, `wordBound`, and `FitsWidth`.
* `Cslib.Algorithms.WordRAM.Yates.pow2Prog`, `Cslib.Algorithms.WordRAM.Yates.NatZetaAtArgs`,
  `Cslib.Algorithms.WordRAM.Yates.natZetaAtProg`: reusable `Memory.Prog` combinators for computing
  `2 ^ n` and running the in-place unsigned binary Yates butterfly on `2 ^ n` words starting at an
  arbitrary base address.

## Main results

* `Cslib.Algorithms.WordRAM.Yates.pow2Prog_realizes`, `pow2Prog_spec`,
  `natZetaAtProg_realizes`, `natZetaAtProg_spec`: `Realizes` and `FramedTriple` certificates for
  reusable in-place binary Yates butterfly clients.
* `Cslib.Algorithms.WordRAM.Yates.NatInstance.inputFits`,
  `Cslib.Algorithms.WordRAM.Yates.IntInstance.inputFits`: width admissibility implies `InputFits`.
* `Cslib.Algorithms.WordRAM.Yates.exists_zetaNat_program`: uniform width-blind deterministic
  standard-basis Word-RAM program computing the unsigned fast zeta transform in
  `C * ((I.n + 1) * 2 ^ I.n)` instructions.
* `Cslib.Algorithms.WordRAM.Yates.exists_zetaInt_program`: uniform width-blind deterministic
  standard-basis Word-RAM program computing the signed fast zeta transform in
  `C * ((I.n + 1) * 2 ^ I.n)` instructions.
* `Cslib.Algorithms.WordRAM.Yates.exists_mobiusInt_program`: uniform width-blind deterministic
  standard-basis Word-RAM program computing the signed fast Möbius transform in
  `C * ((I.n + 1) * 2 ^ I.n)` instructions.

## References

* [A. Björklund, T. Husfeldt, M. Koivisto, *Set Partitioning via
  Inclusion–Exclusion*][BjorklundHusfeldtKoivisto2009], Section 2.2
* [R. Williams, *Nonuniform ACC Circuit Lower Bounds*][Williams2014], Lemma 4.2
-/

namespace Cslib.Algorithms.WordRAM.Yates

open Cslib.Algorithms.Lean.Yates
open Cslib.BitString
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.WordRAM.Realization.Signed
open Finset

/-! ## Problem instances -/

public section

/-- A table of `2 ^ n` natural numbers for the unsigned fast zeta transform. -/
structure NatInstance where
  /-- Number of coordinates `n`. -/
  n : ℕ
  /-- Table entries indexed by `k < 2 ^ n` (`maskSet n k`). -/
  entries : Vector ℕ (2 ^ n)

namespace NatInstance

/-- Flat Word-RAM input `[n] ++ entries.toList`. -/
@[expose] def encode (I : NatInstance) : List ℕ :=
  I.n :: I.entries.toList

/-- Sum of all table entries, bounding every intermediate and final zeta entry. -/
@[expose] def totalSum (I : NatInstance) : ℕ :=
  ∑ k : Fin (2 ^ I.n), I.entries[k.val]

/-- Word-size envelope covering indices, addresses, and all intermediate zeta sums. -/
@[expose] def wordBound (I : NatInstance) : ℕ :=
  4 * (2 ^ I.n + I.totalSum + 16)

/-- Width admissibility predicate for `NatInstance`. -/
abbrev FitsWidth (I : NatInstance) (w : ℕ) : Prop :=
  Fits w I.wordBound

@[simp] theorem length_encode (I : NatInstance) : I.encode.length = 2 ^ I.n + 1 := by
  simp [encode]

/-- Every table entry is bounded by `I.totalSum`. -/
theorem entry_le_totalSum (I : NatInstance) (k : Fin (2 ^ I.n)) :
    I.entries[k.val] ≤ I.totalSum :=
  Finset.single_le_sum (f := fun j : Fin (2 ^ I.n) => I.entries[j.val])
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

attribute [local wram_arith] wordBound FitsWidth

/-- Every width satisfying `I.FitsWidth w` admits the flat input `I.encode`. -/
theorem inputFits (I : NatInstance) {w : ℕ} (hfit : I.FitsWidth w) : InputFits w I.encode := by
  refine ⟨by wram_omega [I.length_encode], fun x hx => ?_⟩
  simp only [encode, List.mem_cons, Vector.mem_toList_iff] at hx
  rcases hx with rfl | hx
  · wram_omega [Nat.lt_two_pow_self (n := I.n)]
  · obtain ⟨k, hk, rfl⟩ := Vector.mem_iff_getElem.mp hx
    wram_omega [I.entry_le_totalSum ⟨k, hk⟩]

end NatInstance

/-- A table of `2 ^ n` signed integers for the signed fast zeta and Möbius transforms. -/
structure IntInstance where
  /-- Number of coordinates `n`. -/
  n : ℕ
  /-- Integer table entries indexed by `k < 2 ^ n` (`maskSet n k`). -/
  entries : Vector ℤ (2 ^ n)

namespace IntInstance

/-- Flat Word-RAM input `[n] ++ entries.toList.map Signed.encode`. -/
@[expose] def encode (I : IntInstance) : List ℕ :=
  I.n :: I.entries.toList.map Cslib.WordRAM.Signed.encode

/-- Sum of absolute values of all entries, bounding every intermediate zeta or Möbius entry. -/
@[expose] def sumAbs (I : IntInstance) : ℕ :=
  ∑ k : Fin (2 ^ I.n), I.entries[k.val].natAbs

/-- Word-size envelope covering `Signed.encode` words, intermediate signed operations, indices,
and addresses. -/
@[expose] def wordBound (I : IntInstance) : ℕ :=
  8 * (2 ^ I.n + I.sumAbs + 16)

/-- Width admissibility predicate for `IntInstance`. -/
abbrev FitsWidth (I : IntInstance) (w : ℕ) : Prop :=
  Fits w I.wordBound

@[simp] theorem length_encode (I : IntInstance) : I.encode.length = 2 ^ I.n + 1 := by
  simp [encode]

/-- Every entry's magnitude is bounded by `I.sumAbs`. -/
theorem natAbs_le_sumAbs (I : IntInstance) (k : Fin (2 ^ I.n)) :
    I.entries[k.val].natAbs ≤ I.sumAbs :=
  Finset.single_le_sum (f := fun j : Fin (2 ^ I.n) => I.entries[j.val].natAbs)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)

attribute [local wram_arith] wordBound FitsWidth

/-- Every width satisfying `I.FitsWidth w` admits the flat input `I.encode`. -/
theorem inputFits (I : IntInstance) {w : ℕ} (hfit : I.FitsWidth w) : InputFits w I.encode := by
  refine ⟨by wram_omega [I.length_encode], fun x hx => ?_⟩
  simp only [encode, List.mem_cons, List.mem_map, Vector.mem_toList_iff] at hx
  rcases hx with rfl | ⟨z, hz, rfl⟩
  · wram_omega [Nat.lt_two_pow_self (n := I.n)]
  · obtain ⟨k, hk, rfl⟩ := Vector.mem_iff_getElem.mp hz
    wram_omega [Cslib.WordRAM.Signed.encode_le_two_mul_add_one (I.natAbs_le_sumAbs ⟨k, hk⟩)]

end IntInstance

end

attribute [local wram_arith] NatInstance.wordBound NatInstance.FitsWidth
  IntInstance.wordBound IntInstance.FitsWidth

/-! ## Butterfly index arithmetic -/

private def loIdx (step p : ℕ) : ℕ :=
  p + (p / step) * step

private def hiIdx (step p : ℕ) : ℕ :=
  loIdx step p + step

private theorem loIdx_eq_block (step p : ℕ) :
    loIdx step p = step * (2 * (p / step)) + p % step := by
  unfold loIdx
  grind [Nat.div_add_mod p step]

private theorem hiIdx_eq_block (step p : ℕ) :
    hiIdx step p = step * (2 * (p / step) + 1) + p % step := by
  unfold hiIdx
  grind [loIdx_eq_block step p]

private theorem hiIdx_lt_two_pow {n i p : ℕ} (hi : i < n) (hp : p < 2 ^ (n - 1)) :
    hiIdx (2 ^ i) p < 2 ^ n := by
  have hpow_half : 2 ^ (n - 1) = 2 ^ i * 2 ^ (n - 1 - i) := by
    rw [← pow_add, show i + (n - 1 - i) = n - 1 by omega]
  unfold hiIdx loIdx
  stride_omega [hpow_half]

private theorem hiIdx_testBit_true (i p : ℕ) :
    (hiIdx (2 ^ i) p).testBit i = true := by
  rw [hiIdx_eq_block]
  simpa using (testBit_even_odd_block (q := p / 2 ^ i) (Nat.mod_lt _ (Nat.two_pow_pos i)) i).2

private theorem exists_hiIdx_iff_testBit {n i m : ℕ} (hi : i < n) (hm : m < 2 ^ n) :
    (∃ p < 2 ^ (n - 1), hiIdx (2 ^ i) p = m) ↔ m.testBit i = true := by
  refine ⟨fun ⟨p, _, hp⟩ => hp ▸ hiIdx_testBit_true i p, fun hbit => ?_⟩
  have hj : m % 2 ^ i < 2 ^ i := Nat.mod_lt m (Nat.two_pow_pos i)
  have hodd : (m / 2 ^ i) % 2 = 1 := by
    have h := Nat.testBit_two_pow_mul_add (m / 2 ^ i) hj i
    rw [Nat.div_add_mod, hbit] at h
    simpa [Nat.testBit_zero] using h.symm
  have hm_eq : 2 ^ i * (2 * (m / 2 ^ i / 2) + 1) + m % 2 ^ i = m := by
    rw [show 2 * (m / 2 ^ i / 2) + 1 = m / 2 ^ i by omega, Nat.div_add_mod]
  refine ⟨2 ^ i * (m / 2 ^ i / 2) + m % 2 ^ i, ?_, ?_⟩
  · have h2n : 2 * 2 ^ (n - 1) = 2 ^ n := by
      rw [← pow_succ', show n - 1 + 1 = n by omega]
    nlinarith
  · simp only [hiIdx_eq_block, Nat.mul_add_div (Nat.two_pow_pos i), Nat.div_eq_of_lt hj,
      Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, hm_eq]

/-! ## `Memory.Prog` butterfly client and `Realizes` certificates -/

private def pow2Step (x : Unit × ℕ) : Memory.Prog ℕ :=
  pure (Prod.snd x + Prod.snd x)

private abbrev Pow2StepSafe (w : ℕ) (x : Unit × ℕ) (_ : Memory.State) : Prop :=
  Fits w (Prod.snd x + Prod.snd x)

private theorem pow2Step_realizes :
    Realizes .exact pow2Step WordEncoding.encode WordEncoding.encode
      Pow2StepSafe (fun _ _ => 0) := by
  unfold pow2Step
  realize
  exact h

/-- `Memory.Prog` computing `2 ^ n` by repeated doubling without memory accesses. -/
public def pow2Prog (n : ℕ) : Memory.Prog ℕ :=
  iterate pow2Step () n 1

/-- Width-safety precondition for `pow2Prog`. -/
public def Pow2ProgSafe (w n : ℕ) (s : Memory.State) : Prop :=
  Fits w 1 ∧ iterationSafe pow2Step Pow2StepSafe w () n 1 s

/-- Exact Word-RAM realization certificate for `pow2Prog`. -/
public theorem pow2Prog_realizes :
    Realizes .exact pow2Prog wordWords wordWords Pow2ProgSafe (fun n _ => n) := by
  unfold pow2Prog
  realize [pow2Step_realizes]
  · unfold Pow2ProgSafe at h; exact h.1
  · unfold Pow2ProgSafe at h; exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)
  · simp only [iterationWork_zero]
    exact le_rfl

/-- Functional specification for `pow2Prog`: returns `2 ^ n` leaving memory unchanged. -/
public theorem pow2Prog_spec {w : ℕ} (n : ℕ) (s₀ : Memory.State) (hfit : Fits w (2 ^ n)) :
    Pow2ProgSafe w n s₀ ∧
      Memory.FramedTriple w s₀ (pow2Prog n) 0 ∅ fun r t => r = 2 ^ n ∧ t = s₀ := by
  obtain ⟨hsafe, h⟩ := Memory.FramedTriple.iterate (body := pow2Step) (safe := Pow2StepSafe)
    (d := ()) (c := 0) (n := n) (a₀ := 1) (S := ∅) (Q := fun r t => r = 2 ^ n ∧ t = s₀)
    (fun k acc t => acc = 2 ^ k ∧ t = s₀) ⟨rfl, rfl⟩
    (fun k hk acc t ⟨hacc, ht⟩ _ => by
      subst hacc ht
      refine ⟨hfit.of_le ?_, Memory.FramedTriple.pure ⟨?_, rfl⟩⟩
      · rw [← two_mul, ← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hk
      · change 2 ^ k + 2 ^ k = 2 ^ (k + 1); rw [pow_succ', two_mul])
    fun _ _ h _ => h
  exact ⟨⟨hfit.of_le Nat.one_le_two_pow, hsafe⟩, h.mono (by simp) fun _ _ => id⟩

private structure PassArgs where
  base : ℕ
  step : ℕ
  half : ℕ

private word_enc_structure encPassArgs : PassArgs where
  base : wordWords, step : wordWords, half : wordWords

private instance : WordEncoding PassArgs := ⟨3, encPassArgs⟩

private def passBody (opProg : ℕ × ℕ → Memory.Prog ℕ) (x : PassArgs × ℕ) : Memory.Prog Unit := do
  let (env, p) := x
  let lo := env.base + loIdx env.step p
  let hi := env.base + hiIdx env.step p
  let vHi ← Memory.read hi
  let vLo ← Memory.read lo
  let vNew ← opProg (vHi, vLo)
  Memory.write hi vNew

private abbrev PassBodySafe (opSafe : ℕ → ℕ × ℕ → Memory.State → Prop)
    (w : ℕ) (x : PassArgs × ℕ) (s : Memory.State) : Prop :=
  let (env, p) := x
  let lo := env.base + loIdx env.step p
  let hi := env.base + hiIdx env.step p
  env.step ≠ 0 ∧ Fits w hi ∧ opSafe w (s.mem hi, s.mem lo) s

private theorem passBody_realizes {opProg : ℕ × ℕ → Memory.Prog ℕ}
    {opSafe : ℕ → ℕ × ℕ → Memory.State → Prop}
    (hop : Realizes .exact opProg (appendWords wordWords wordWords) wordWords opSafe
      (fun _ _ => 0)) :
    Realizes .exact (passBody opProg) WordEncoding.encode WordEncoding.encode
      (PassBodySafe opSafe) (fun _ _ => 0) := by
  unfold passBody hiIdx loIdx
  realize [hop]
  all_goals
    rcases h with ⟨hstep, hhi, hop'⟩
    first | exact hstep | exact hhi | exact hop' | exact hhi.of_le (by
      unfold hiIdx loIdx
      stride_omega)

private def passProg (opProg : ℕ × ℕ → Memory.Prog ℕ) (a : PassArgs) : Memory.Prog Unit :=
  forRangeProg (passBody opProg) a a.half

private structure OuterArgs where
  base : ℕ
  half : ℕ

private word_enc_structure encOuterArgs : OuterArgs where
  base : wordWords, half : wordWords

private instance : WordEncoding OuterArgs := ⟨2, encOuterArgs⟩

private def outerStep (opProg : ℕ × ℕ → Memory.Prog ℕ) (x : OuterArgs × ℕ) : Memory.Prog ℕ := do
  let env := Prod.fst x
  let step := Prod.snd x
  passProg opProg ⟨env.base, step, env.half⟩
  pure (step + step)

private abbrev OuterStepSafe (opProg : ℕ × ℕ → Memory.Prog ℕ)
    (opSafe : ℕ → ℕ × ℕ → Memory.State → Prop) (w : ℕ) (x : OuterArgs × ℕ)
    (s : Memory.State) : Prop :=
  let env := Prod.fst x
  let step := Prod.snd x
  forRangeSafe (passBody opProg) (PassBodySafe opSafe) w ⟨env.base, step, env.half⟩ env.half s ∧
    Fits w (step + step)

private theorem outerStep_realizes {opProg : ℕ × ℕ → Memory.Prog ℕ}
    {opSafe : ℕ → ℕ × ℕ → Memory.State → Prop}
    (hop : Realizes .exact opProg (appendWords wordWords wordWords) wordWords opSafe
      (fun _ _ => 0)) :
    Realizes .exact (outerStep opProg) (appendWords encOuterArgs wordWords) wordWords
      (OuterStepSafe opProg opSafe) (fun _ _ => 0) := by
  unfold outerStep passProg
  realize [realizes_forRangeProg (passBody_realizes hop) (fun _ _ => by prog_cost [passBody])]
  all_goals first | exact h.1 | exact h.2

private def butterflyProg (opProg : ℕ × ℕ → Memory.Prog ℕ) (n : ℕ) : Memory.Prog ℕ := do
  let sz ← pow2Prog n
  Memory.write 1 sz
  let _ ← iterate (outerStep opProg) ⟨2, sz / 2⟩ n 1
  pure 1

private abbrev ButterflyProgSafe (opProg : ℕ × ℕ → Memory.Prog ℕ)
    (opSafe : ℕ → ℕ × ℕ → Memory.State → Prop) (w n : ℕ) (s : Memory.State) : Prop :=
  let sz := (Memory.spec 0).clientResult s (pow2Prog n)
  let s₁ := (Memory.spec 0).clientState s (pow2Prog n)
  let s₂ : Memory.State := ⟨Function.update s₁.mem 1 sz, s₁.frontier⟩
  Fits w 2 ∧ Pow2ProgSafe w n s ∧
    iterationSafe (outerStep opProg) (OuterStepSafe opProg opSafe) w ⟨2, sz / 2⟩ n 1 s₂

private theorem butterflyProg_realizes {opProg : ℕ × ℕ → Memory.Prog ℕ}
    {opSafe : ℕ → ℕ × ℕ → Memory.State → Prop}
    (hop : Realizes .exact opProg (appendWords wordWords wordWords) wordWords opSafe
      (fun _ _ => 0)) :
    Realizes .exact (butterflyProg opProg) wordWords wordWords
      (ButterflyProgSafe opProg opSafe) (fun n _ => 2 * n) := by
  unfold butterflyProg
  set_option realize.stageLoopEnv true in realize [pow2Prog_realizes, outerStep_realizes hop]
  all_goals first
    | exact h.2.1
    | exact h.2.2
    | exact h.1
    | exact h.1.of_le (by omega)
    | decide
    | (simp only [iterationWork_zero]; omega)

/-! ## Semantic invariant and cost bound for `butterflyProg` -/

private def tablePass {α : Type*} {n : ℕ} (op : α → α → α)
    (t : Fin (2 ^ n) → α) (i : Fin n) (k : Fin (2 ^ n)) : α :=
  if k.val.testBit i.val then
    op (t k) (t (finFlip k i))
  else t k

private theorem tablePass_hom {α β : Type*} {n : ℕ} (f : α → β)
    (op₁ : α → α → α) (op₂ : β → β → β)
    (hop : ∀ x y, op₂ (f x) (f y) = f (op₁ x y))
    (t : Fin (2 ^ n) → α) (i : Fin n) :
    tablePass op₂ (fun k => f (t k)) i = fun k => f (tablePass op₁ t i k) := by
  funext k
  dsimp only [tablePass]
  split_ifs <;> simp [hop]

private theorem passProg_spec {w base n : ℕ}
    {opProg : ℕ × ℕ → Memory.Prog ℕ} {opSafe : ℕ → ℕ × ℕ → Memory.State → Prop}
    (opWord : ℕ → ℕ → ℕ)
    (prev : Fin (2 ^ n) → ℕ)
    (i : Fin n)
    (Pval : ℕ → Prop)
    (hop_exec : ∀ (s : Memory.State) (u v : ℕ), Pval u → Pval v →
      opSafe w (u, v) s ∧ Fits w (opWord u v) ∧
        Memory.FramedTriple w s (opProg (u, v)) 0 ∅ fun r t => r = opWord u v ∧ t = s)
    (hP_prev : ∀ k, Pval (prev k))
    (s₀ : Memory.State)
    (hfr : base + 2 ^ n ≤ s₀.frontier)
    (hfit_addr : Fits w (base + 2 ^ n))
    (harr : ∀ k : Fin (2 ^ n), s₀.mem (base + k.val) = prev k) :
    let a : PassArgs := ⟨base, 2 ^ i.val, 2 ^ (n - 1)⟩
    forRangeSafe (passBody opProg) (PassBodySafe opSafe) w a a.half s₀ ∧
      Memory.FramedTriple w s₀ (passProg opProg a) (3 * 2 ^ (n - 1)) (Set.Ico base (base + 2 ^ n))
        fun () t => t.frontier = s₀.frontier ∧
          ∀ k : Fin (2 ^ n), t.mem (base + k.val) = tablePass opWord prev i k := by
  intro a
  simp only [a, passProg]
  let next := tablePass opWord prev i
  refine forRangeProg_framed
    (fun p t => t.frontier = s₀.frontier ∧
      ∀ k : Fin (2 ^ n),
        t.mem (base + k.val) = if ∃ r < p, hiIdx (2 ^ i.val) r = k.val then next k else prev k)
    ⟨rfl, fun k => by simpa using harr k⟩ (fun p hp s ⟨hs_fr, hs_arr⟩ _ => ?_)
    fun s' ⟨hs'_fr, harr'⟩ _ => ⟨hs'_fr, fun k => ?_⟩
  · have hhi_lt : hiIdx (2 ^ i.val) p < 2 ^ n := hiIdx_lt_two_pow i.isLt hp
    have hlo_lt : loIdx (2 ^ i.val) p < 2 ^ n := lt_of_le_of_lt (Nat.le_add_right _ _) hhi_lt
    let kHi : Fin (2 ^ n) := ⟨hiIdx (2 ^ i.val) p, hhi_lt⟩
    let kLo : Fin (2 ^ n) := ⟨loIdx (2 ^ i.val) p, hlo_lt⟩
    have hnot_hi : ¬∃ r < p, hiIdx (2 ^ i.val) r = kHi.val := fun ⟨r, hr, heq⟩ => by
      dsimp only [kHi] at heq
      unfold hiIdx loIdx at heq
      stride_omega [Nat.div_le_div_right (c := 2 ^ i.val) hr.le]
    have hnot_lo : ¬∃ r < p, hiIdx (2 ^ i.val) r = kLo.val := fun ⟨r, _, heq⟩ => by
      have h2 := (testBit_even_odd_block (q := p / 2 ^ i.val)
        (Nat.mod_lt p (Nat.two_pow_pos i.val)) i.val).1
      dsimp only [kLo] at heq
      rw [← loIdx_eq_block, ← heq, hiIdx_testBit_true] at h2
      simp at h2
    have hmem_hi : s.mem (base + hiIdx (2 ^ i.val) p) = prev kHi := by
      simpa [kHi, hnot_hi] using hs_arr kHi
    have hmem_lo : s.mem (base + loIdx (2 ^ i.val) p) = prev kLo := by
      simpa [kLo, hnot_lo] using hs_arr kLo
    obtain ⟨hop_safe, hop_fit, hop⟩ := hop_exec s _ _
      (hmem_hi ▸ hP_prev kHi) (hmem_lo ▸ hP_prev kLo)
    have hnext_hi : opWord (prev kHi) (prev kLo) = next kHi := by
      simp only [next, tablePass, kHi, hiIdx_testBit_true, ↓reduceIte]
      congr 2
      exact Fin.ext (by
        simpa only [val_finFlip, ← hiIdx_eq_block, ← loIdx_eq_block] using
          (xor_two_pow_of_block (q := p / 2 ^ i.val) (Nat.mod_lt p (Nat.two_pow_pos i.val))).symm)
    refine ⟨⟨Nat.ne_of_gt (Nat.two_pow_pos i.val), by region_omega, hop_safe⟩, ?_⟩
    unfold passBody
    framed_triple
    · refine ⟨hs_fr, fun k => ?_⟩
      simp only [hmem_hi, hmem_lo, hnext_hi]
      by_cases hk : k = kHi
      · subst hk
        rw [Function.update_self, ite_eq_left ⟨p, Nat.lt_succ_self p, rfl⟩]
      · have hne : hiIdx (2 ^ i.val) p ≠ k.val := fun h => hk (Fin.ext h.symm)
        rw [Function.update_of_ne (by omega), hs_arr k]
        simp only [Nat.exists_lt_succ_right, hne, or_false]
  · simp only [harr' k, exists_hiIdx_iff_testBit i.isLt k.isLt, next, tablePass]
    split_ifs <;> rfl

private theorem butterflyLoop_spec {w base n : ℕ}
    {opProg : ℕ × ℕ → Memory.Prog ℕ} {opSafe : ℕ → ℕ × ℕ → Memory.State → Prop}
    (opWord : ℕ → ℕ → ℕ)
    (Pval : ℕ → Prop)
    (t₀ : Fin (2 ^ n) → ℕ)
    (hop_exec : ∀ (s : Memory.State) (u v : ℕ), Pval u → Pval v →
      opSafe w (u, v) s ∧ Fits w (opWord u v) ∧
        Memory.FramedTriple w s (opProg (u, v)) 0 ∅ fun r t => r = opWord u v ∧ t = s)
    (hP_fold : ∀ m ≤ n, ∀ k,
      Pval (((List.finRange n).take m).foldl (tablePass opWord) t₀ k))
    (s₀ : Memory.State)
    (hfr : base + 2 ^ n ≤ s₀.frontier)
    (hfit_addr : Fits w (base + 2 ^ n))
    (harr : ∀ k : Fin (2 ^ n), s₀.mem (base + k.val) = t₀ k) :
    iterationSafe (outerStep opProg) (OuterStepSafe opProg opSafe) w ⟨base, 2 ^ n / 2⟩ n 1 s₀ ∧
      Memory.FramedTriple w s₀ (iterate (outerStep opProg) ⟨base, 2 ^ n / 2⟩ n 1)
        (3 * 2 ^ (n - 1) * n) (Set.Ico base (base + 2 ^ n)) fun _ t =>
          t.frontier = s₀.frontier ∧
          ∀ k : Fin (2 ^ n), t.mem (base + k.val) =
            (List.finRange n).foldl (tablePass opWord) t₀ k := by
  refine Memory.FramedTriple.iterate
    (fun i step t => step = 2 ^ i ∧ t.frontier = s₀.frontier ∧ ∀ k : Fin (2 ^ n),
      t.mem (base + k.val) = ((List.finRange n).take i).foldl (tablePass opWord) t₀ k)
    ⟨rfl, rfl, harr⟩ (fun i hi step s ⟨hstep_eq, hs_fr, hs_arr⟩ _ => ?_)
    fun _ t ⟨_, ht_fr, hs'⟩ _ => ⟨ht_fr, fun k => by rw [hs' k, List.take_of_length_le (by simp)]⟩
  subst hstep_eq
  have hhalf : 2 ^ n / 2 = 2 ^ (n - 1) := by
    simpa only [pow_one] using Nat.pow_div (show 1 ≤ n by omega) (by decide)
  obtain ⟨hpass_safe, hpass⟩ := passProg_spec (w := w) (base := base) opWord _ ⟨i, hi⟩ Pval
    hop_exec (fun k => hP_fold i hi.le k) s (by omega) hfit_addr hs_arr
  refine ⟨⟨by simpa only [hhalf] using hpass_safe, by fits⟩, ?_⟩
  simp only [outerStep, hhalf]
  refine (Memory.FramedTriple.call hpass subset_rfl fun _ t ht _ =>
    Memory.FramedTriple.pure (c := 0)
      ⟨by rw [pow_succ', two_mul], ht.1.trans hs_fr, fun k => ?_⟩).mono
      (Nat.add_zero _).le fun _ _ => id
  rw [ht.2 k, List.take_succ_finRange hi, List.foldl_append]
  rfl

private theorem butterflyProg_spec {w n : ℕ}
    {opProg : ℕ × ℕ → Memory.Prog ℕ} {opSafe : ℕ → ℕ × ℕ → Memory.State → Prop}
    (opWord : ℕ → ℕ → ℕ)
    (Pval : ℕ → Prop)
    (t₀ : Fin (2 ^ n) → ℕ)
    (hop_exec : ∀ (s : Memory.State) (u v : ℕ), Pval u → Pval v →
      opSafe w (u, v) s ∧ Fits w (opWord u v) ∧
        Memory.FramedTriple w s (opProg (u, v)) 0 ∅ fun r t => r = opWord u v ∧ t = s)
    (hP_fold : ∀ m ≤ n, ∀ k,
      Pval (((List.finRange n).take m).foldl (tablePass opWord) t₀ k))
    (s₀ : Memory.State)
    (hfr : 2 + 2 ^ n ≤ s₀.frontier)
    (hfit_addr : Fits w (2 + 2 ^ n))
    (harr : ∀ k : Fin (2 ^ n), s₀.mem (2 + k.val) = t₀ k) :
    let outWords := List.ofFn ((List.finRange n).foldl (tablePass opWord) t₀)
    ButterflyProgSafe opProg opSafe w n s₀ ∧
      Memory.FramedTriple w s₀ (butterflyProg opProg n) (3 * n * 2 ^ n + 1) {x | 1 ≤ x}
        fun r t => outputList t.mem r = outWords ∧ Fits w (r + outWords.length) := by
  obtain ⟨hp_safe, hp⟩ := pow2Prog_spec (w := w) n s₀ (by fits)
  let s₂ : Memory.State := ⟨Function.update s₀.mem 1 (2 ^ n), s₀.frontier⟩
  obtain ⟨hit_safe, hloop⟩ := butterflyLoop_spec (w := w) (base := 2) opWord Pval t₀ hop_exec
    hP_fold s₂ hfr hfit_addr (fun k => (Function.update_of_ne (by omega) _ _).trans (harr k))
  have hp_post := hp.post
  rw [clientResult_width, clientState_width] at hp_post
  refine ⟨⟨by fits, hp_safe, by simpa only [hp_post.1, hp_post.2, s₂] using hit_safe⟩, ?_⟩
  have hmul : 3 * 2 ^ (n - 1) * n ≤ 3 * n * 2 ^ n := by
    nlinarith [Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.sub_le n 1)]
  obtain ⟨_, t, -, -, hloop_eq, hframe, h⟩ := hloop.exists_eq
  unfold butterflyProg
  framed_triple
  have hmem1 : t.mem 1 = 2 ^ n :=
    (hframe.2 1 (by omega : 1 < s₀.frontier) (by simp)).trans
      (Function.update_self 1 (2 ^ n) s₀.mem)
  exact ⟨outputList_eq_iff.mpr ⟨by simp [hmem1], fun k => by
      simpa [Block.read, List.getElem_ofFn, show 1 + 1 + k.val = 2 + k.val by omega] using
        h.2 ⟨k.val, by simpa using k.isLt⟩⟩,
    by
      rw [List.length_ofFn]
      fits⟩

/-! ## Pure Yates intermediate-value bounds -/

private theorem foldl_tablePass_eq {M R : Type*} [AddCommMonoid M] [Monoid R]
    [DistribMulAction R M] {n : ℕ} (c : R) (t : Fin (2 ^ n) → M) :
    ∀ (l : List (Fin n)) (k : Fin (2 ^ n)),
      l.foldl (tablePass (fun a b => a + c • b)) t k =
      yatesTransform c l (fun S => t (maskIndex S)) (maskSet n k.val)
  | [], k => by simp
  | i :: l, k => by
    simp only [List.foldl_cons, yatesTransform_cons]
    rw [foldl_tablePass_eq c _ l k]
    congr 1
    funext S
    simp only [tablePass, yatesPass, ← mem_maskSet, maskSet_maskIndex]
    split_ifs with hS
    · congr 2
      rw [← maskIndex_maskSet (finFlip (maskIndex S) i), val_finFlip,
        maskSet_xor_two_pow (mem_maskSet.mp (by rwa [maskSet_maskIndex])), maskSet_maskIndex]
    · rfl

private theorem sum_powerset_maskIndex_sdiff_le {n k : ℕ} (A : Finset (Fin n))
    (f : Fin (2 ^ n) → ℕ) :
    ∑ U ∈ (maskSet n k ∩ A).powerset, f (maskIndex (maskSet n k \ U)) ≤ ∑ m : Fin (2 ^ n), f m := by
  rw [← Finset.sum_image (f := f)]
  · exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · intro U₁ hU₁ U₂ hU₂ hEq
    have h₁ : U₁ ⊆ maskSet n k := (Finset.mem_powerset.mp hU₁).trans Finset.inter_subset_left
    have h₂ : U₂ ⊆ maskSet n k := (Finset.mem_powerset.mp hU₂).trans Finset.inter_subset_left
    have hset : maskSet n k \ U₁ = maskSet n k \ U₂ := by
      simpa [maskSet_maskIndex] using congrArg (fun x => maskSet n x.val) hEq
    rw [← Finset.sdiff_sdiff_eq_self h₁, hset, Finset.sdiff_sdiff_eq_self h₂]

private theorem nat_yatesTransform_le {n : ℕ} (t : Fin (2 ^ n) → ℕ) {l : List (Fin n)}
    (hl : l.Nodup) (k : Fin (2 ^ n)) :
    yatesTransform (1 : ℕ) l (fun S => t (maskIndex S)) (maskSet n k.val) ≤ ∑ m, t m := by
  rw [yatesTransform_apply (1 : ℕ) hl]
  simpa only [one_pow, one_smul] using sum_powerset_maskIndex_sdiff_le (k := k.val) l.toFinset t

private theorem int_yatesTransform_natAbs_le (I : IntInstance) (c : ℤ) (hc : c.natAbs = 1)
    {l : List (Fin I.n)} (hl : l.Nodup) (k : Fin (2 ^ I.n)) :
    (yatesTransform c l (fun S => I.entries[(maskIndex S).val]) (maskSet I.n k.val)).natAbs ≤
      I.sumAbs := by
  rw [yatesTransform_apply c hl]
  refine ((Int.natAbs_sum_le _ _).trans (Finset.sum_le_sum fun U _ => ?_)).trans
    (sum_powerset_maskIndex_sdiff_le (k := k.val) l.toFinset fun m => I.entries[m.val].natAbs)
  rw [smul_eq_mul, Int.natAbs_mul, Int.natAbs_pow, hc, one_pow, one_mul]

private theorem foldl_nat_eq_zeta (I : NatInstance) :
    List.ofFn ((List.finRange I.n).foldl (tablePass (· + ·))
      (fun m : Fin (2 ^ I.n) => I.entries[m.val])) =
      (Cslib.Algorithms.Lean.Yates.zeta I.entries).toList := by
  refine List.ext_getElem (by simp) fun k hk _ => ?_
  have hk' : k < 2 ^ I.n := by simpa using hk
  rw [List.getElem_ofFn, Vector.getElem_toList]
  have heq := foldl_tablePass_eq (1 : ℕ) (fun m : Fin (2 ^ I.n) => I.entries[m.val])
    (List.finRange I.n) ⟨k, hk'⟩
  simp only [one_smul] at heq
  rw [heq, yatesTransform_one_apply (List.nodup_finRange I.n) _ (by simp),
    ← getElem_zeta I.entries (fun S => I.entries[(maskIndex S).val])
      (getElem_eq_maskIndex_maskSet I.entries) k hk']

private def signedTableOp (c : ℤ) (wa wb : ℕ) : ℕ :=
  Cslib.WordRAM.Signed.encode
    (Cslib.WordRAM.Signed.decode wa + c * Cslib.WordRAM.Signed.decode wb)

private theorem foldl_int_yatesPass_eq {n : ℕ} (c : ℤ) (t : Fin (2 ^ n) → ℤ)
    (l : List (Fin n)) (k : Fin (2 ^ n)) :
    l.foldl (tablePass (signedTableOp c)) (fun m => Cslib.WordRAM.Signed.encode (t m)) k =
      Cslib.WordRAM.Signed.encode
        (yatesTransform c l (fun S => t (maskIndex S)) (maskSet n k.val)) := by
  have hhom := List.foldl_hom
    (fun (u : Fin (2 ^ n) → ℤ) m => Cslib.WordRAM.Signed.encode (u m))
    (g₁ := tablePass (fun a b : ℤ => a + c • b))
    (g₂ := tablePass (signedTableOp c)) (l := l) (init := t) fun u i =>
      tablePass_hom Cslib.WordRAM.Signed.encode _ _
        (fun x y => by simp [signedTableOp, Cslib.WordRAM.Signed.decode_encode]) u i
  exact (congrFun hhom k).trans
    (congrArg Cslib.WordRAM.Signed.encode (foldl_tablePass_eq c t l k))

private theorem foldl_int_eq_transform (isMobius : Bool) (I : IntInstance) :
    List.ofFn ((List.finRange I.n).foldl (tablePass (signedTableOp (if isMobius then -1 else 1)))
      (fun m : Fin (2 ^ I.n) => Cslib.WordRAM.Signed.encode I.entries[m.val])) =
      (if isMobius then Cslib.Algorithms.Lean.Yates.mobius I.entries
       else Cslib.Algorithms.Lean.Yates.zeta I.entries).toList.map
        Cslib.WordRAM.Signed.encode := by
  refine List.ext_getElem (by cases isMobius <;> simp) fun k hk _ => ?_
  have hk' : k < 2 ^ I.n := by simpa using hk
  rw [List.getElem_ofFn, List.getElem_map, Vector.getElem_toList,
    foldl_int_yatesPass_eq (t := fun m : Fin (2 ^ I.n) => I.entries[m.val])]
  congr 1
  cases isMobius
  · simpa only [Bool.false_eq_true, ↓reduceIte, one_pow, one_smul, subsetZeta,
      yatesTransform_apply_of_subset (1 : ℤ) (List.nodup_finRange I.n) _ (by simp)] using
      (getElem_zeta I.entries (fun S => I.entries[(maskIndex S).val])
        (getElem_eq_maskIndex_maskSet I.entries) k hk').symm
  · simpa only [↓reduceIte,
      yatesTransform_neg_one_apply (List.nodup_finRange I.n) _ (by simp)] using
      (getElem_mobius I.entries (fun S => I.entries[(maskIndex S).val])
        (getElem_eq_maskIndex_maskSet I.entries) k hk').symm

/-! ## Lifting to deterministic standard-basis `Program .standard` -/

private theorem exists_yates_program_of_spec {Inst : Type}
    {opProg : ℕ × ℕ → Memory.Prog ℕ} {opSafe : ℕ → ℕ × ℕ → Memory.State → Prop}
    (hop : Realizes .exact opProg (appendWords wordWords wordWords) wordWords opSafe
      (fun _ _ => 0))
    (nOf : Inst → ℕ) (encode : Inst → List ℕ) (FitsW : Inst → ℕ → Prop)
    (expected : Inst → List ℕ)
    (hlayout : ∀ I, (encode I).getD 0 0 = nOf I)
    (hlen : ∀ I, 1 ≤ (encode I).length)
    (hfit_len : ∀ I {w}, FitsW I w → Fits w ((encode I).length + 1))
    (hspec : ∀ (I : Inst) {w : ℕ}, FitsW I w →
      ButterflyProgSafe opProg opSafe w (nOf I) (Memory.State.init (encode I)) ∧
        Memory.FramedTriple w (Memory.State.init (encode I)) (butterflyProg opProg (nOf I))
          (3 * nOf I * 2 ^ nOf I + 1) {x | 1 ≤ x} fun r t =>
            outputList t.mem r = expected I ∧ Fits w (r + (expected I).length)) :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ I => encode I)
        (fun I _ => C * ((nOf I + 1) * 2 ^ nOf I)) FitsW expected := by
  obtain ⟨r, C₁, pc, prog₀, hnw₀, _, _, he⟩ :=
    (butterflyProg_realizes hop).exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, 5 * C₁ + 1, stripRand prog₀, not_readsWidth_stripRand hnw₀,
    isRandFree_stripRand prog₀, fun I w hfw hin_fits => ?_⟩
  have hs := hspec I hfw
  obtain ⟨y, m, hruns, hhalt, hmem, _, hsteps⟩ :=
    he w (nOf I) (encode I)
      (by rintro ⟨_ | _, hj⟩; exacts [hlayout I, by omega])
      (hlen I) (hfit_len I hfw) hin_fits hs.1 hs.2.validHistory
  dsimp only [wordWords] at hhalt
  have hymem : y.mem = ((Memory.spec w).clientState (Memory.State.init (encode I))
      (butterflyProg opProg (nOf I))).mem := congrArg Memory.State.mem hmem
  refine ⟨m + 1, ⟨⟨pc, y⟩, m, _, runs_stripRand hruns, step_stripRand_of_halt hhalt,
    hymem ▸ hs.2.post.1, hs.2.post.2, rfl⟩, ?_⟩
  have ⟨_, hmc, _⟩ := framedTriple_iff_realization.mp hs.2
  nlinarith [Nat.one_le_two_pow (n := nOf I),
    Nat.le_mul_of_pos_right (nOf I) (Nat.two_pow_pos (nOf I))]

private def natAddProg (d : ℕ × ℕ) : Memory.Prog ℕ :=
  pure (Prod.fst d + Prod.snd d)

private theorem natAddProg_realizes :
    Realizes .exact natAddProg (appendWords wordWords wordWords) wordWords
      (fun w d _ => Fits w (Prod.fst d + Prod.snd d)) (fun _ _ => 0) := by
  unfold natAddProg
  realize
  exact h

private theorem init_mem_entry {xs : List ℕ} (n : ℕ) (hxs : xs.length = 2 ^ n)
    (k : Fin (2 ^ n)) :
    (Memory.State.init (n :: xs)).mem (2 + k.val) = xs[k.val]'(by omega) := by
  unfold Memory.State.init
  dsimp only
  rw [show 2 + k.val = (k.val + 1) + 1 by omega, Data.init_mem_succ, List.getD_cons_succ,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

/-! ## Reusable in-place unsigned binary Yates butterfly at an arbitrary base address -/

public section

/-- Arguments for running the in-place unsigned binary Yates butterfly on `2 ^ n` words starting
at `base` with half-size `half = 2 ^ n / 2`. -/
structure NatZetaAtArgs where
  /-- Starting memory address of the `2 ^ n`-word table. -/
  base : ℕ
  /-- Number of binary coordinates `n`. -/
  n : ℕ
  /-- Half table size `2 ^ n / 2`. -/
  half : ℕ

/-- 3-word Word-RAM encoding of `NatZetaAtArgs`. -/
word_enc_structure encNatZetaAtArgs : NatZetaAtArgs where
  base : wordWords, n : wordWords, half : wordWords

instance : WordEncoding NatZetaAtArgs := ⟨3, encNatZetaAtArgs⟩

/-- In-place unsigned `ℕ` binary Yates butterfly transforming `2 ^ a.n` words starting at
`a.base`. -/
def natZetaAtProg (a : NatZetaAtArgs) : Memory.Prog ℕ := do
  let _ ← iterate (outerStep natAddProg) ⟨a.base, a.half⟩ a.n 1
  pure 0

/-- Width-safety precondition for `natZetaAtProg`. -/
def NatZetaAtSafe (w : ℕ) (a : NatZetaAtArgs) (s : Memory.State) : Prop :=
  Fits w 1 ∧
    iterationSafe (outerStep natAddProg)
      (OuterStepSafe natAddProg (fun w d _ => Fits w (Prod.fst d + Prod.snd d)))
      w ⟨a.base, a.half⟩ a.n 1 s

/-- Exact Word-RAM realization certificate for `natZetaAtProg`. -/
theorem natZetaAtProg_realizes :
    Realizes .exact natZetaAtProg encNatZetaAtArgs wordWords NatZetaAtSafe (fun a _ => a.n) := by
  unfold natZetaAtProg
  realize [outerStep_realizes natAddProg_realizes]
  · exact h.1
  · exact iterationSafe_imp h.2 (fun _ => rfl) (fun _ _ hs => hs)
  · simp only [iterationWork_zero]
    exact le_rfl

/-- Functional specification for `natZetaAtProg`: transforms `2 ^ n` words starting at `base` in
place into their subset-zeta sums in `3 * 2 ^ (n - 1) * n` memory operations, leaving all addresses
outside `[base, base + 2 ^ n)` and `frontier` unchanged. -/
theorem natZetaAtProg_spec {w : ℕ} (base n bound : ℕ) (t₀ : Fin (2 ^ n) → ℕ)
    (htotal : ∑ k : Fin (2 ^ n), t₀ k ≤ bound)
    (s₀ : Memory.State) (hfr : base + 2 ^ n ≤ s₀.frontier)
    (hfit_addr : Fits w (base + 2 ^ n)) (hfit_bound : Fits w (2 * bound))
    (harr : ∀ k : Fin (2 ^ n), s₀.mem (base + k.val) = t₀ k) :
    NatZetaAtSafe w ⟨base, n, 2 ^ n / 2⟩ s₀ ∧
      Memory.FramedTriple w s₀ (natZetaAtProg ⟨base, n, 2 ^ n / 2⟩)
        (3 * 2 ^ (n - 1) * n) (Set.Ico base (base + 2 ^ n)) fun _ t =>
          t.frontier = s₀.frontier ∧
          ∀ k : Fin (2 ^ n), t.mem (base + k.val) =
            ∑ S ∈ (maskSet n k.val).powerset, t₀ (maskIndex S) := by
  have hadd : (· + · : ℕ → ℕ → ℕ) = fun a b => a + (1 : ℕ) • b := by simp
  obtain ⟨hsafe, hloop⟩ := butterflyLoop_spec (w := w) (base := base)
    (opProg := natAddProg) (opSafe := fun w d _ => Fits w (Prod.fst d + Prod.snd d)) (· + ·)
    (fun v => v ≤ bound) t₀
    (fun s u v hu hv => ⟨by fits, by fits, Memory.FramedTriple.pure ⟨rfl, rfl⟩⟩)
    (fun m _ k => by
      rw [hadd, foldl_tablePass_eq (1 : ℕ)]
      exact (nat_yatesTransform_le t₀ (List.nodup_finRange n).take k).trans htotal)
    s₀ hfr hfit_addr harr
  refine ⟨⟨by fits, hsafe⟩, ?_⟩
  unfold natZetaAtProg
  refine (Memory.FramedTriple.call hloop subset_rfl fun _ t ht _ =>
    Memory.FramedTriple.pure (c := 0) ⟨ht.1, fun k => ?_⟩).mono (Nat.add_zero _).le fun _ _ => id
  rw [ht.2 k, hadd, foldl_tablePass_eq (1 : ℕ),
    yatesTransform_one_apply (List.nodup_finRange n) _ (by simp)]
  rfl

end

/-! ## Public running-time theorems -/

public section

/-- **Unsigned fast zeta transform on the word RAM (`O((n + 1) · 2 ^ n)`).** There is a uniform
width-blind deterministic standard-basis program (`Program .standard r`, `¬prog.ReadsWidth`,
`prog.IsRandFree`) that computes `(Yates.zeta I.entries).toList` on input `I.encode` within
`C * ((I.n + 1) * 2 ^ I.n)` instructions (`Program.ComputesListInTime`) at every word width `w`
satisfying `I.FitsWidth w`. -/
theorem exists_zetaNat_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ I => I.encode) (fun I _ => C * ((I.n + 1) * 2 ^ I.n))
        NatInstance.FitsWidth (fun I => (Cslib.Algorithms.Lean.Yates.zeta I.entries).toList) := by
  refine exists_yates_program_of_spec natAddProg_realizes NatInstance.n NatInstance.encode
    NatInstance.FitsWidth (fun I => (Cslib.Algorithms.Lean.Yates.zeta I.entries).toList)
    (fun _ => rfl) (fun I => by simp [NatInstance.encode])
    (fun I {w} hfit => by wram_omega [I.length_encode]) fun I {w} hfit => ?_
  have hadd : (· + · : ℕ → ℕ → ℕ) = fun a b => a + (1 : ℕ) • b := by simp
  have hbf := butterflyProg_spec (w := w) (n := I.n) (opProg := natAddProg)
    (opSafe := fun w d _ => Fits w (Prod.fst d + Prod.snd d))
    (· + ·) (fun v => v ≤ I.totalSum) (fun m : Fin (2 ^ I.n) => I.entries[m.val])
    (fun s u v hu hv => ⟨by wram_omega, by wram_omega, Memory.FramedTriple.pure ⟨rfl, rfl⟩⟩)
    (fun m _ k => by
      rw [hadd, foldl_tablePass_eq (1 : ℕ)]
      exact nat_yatesTransform_le (fun j : Fin (2 ^ I.n) => I.entries[j.val])
        (List.nodup_finRange I.n).take k)
    (Memory.State.init I.encode) (by
      simp only [Memory.State.init, NatInstance.length_encode]
      omega) (by wram_omega)
    (fun k => by
      simpa only [NatInstance.encode, Vector.getElem_toList] using
        init_mem_entry I.n (xs := I.entries.toList) (by simp) k)
  rwa [foldl_nat_eq_zeta I] at hbf

end

private theorem signed_butterfly_spec (isMobius : Bool) (I : IntInstance) {w : ℕ}
    (hfit : I.FitsWidth w) :
    let opProg := if isMobius then signedSubProg else signedAddProg
    let opSafe : ℕ → ℕ × ℕ → Memory.State → Prop :=
      if isMobius then
        fun w d _ => Fits w 2 ∧ Fits w (Prod.snd d + 1) ∧
          Fits w (2 * (Prod.fst d / 2 + Prod.snd d / 2) + 1)
      else
        fun w d _ => Fits w 2 ∧ Fits w (2 * (Prod.fst d / 2 + Prod.snd d / 2) + 1)
    let s₀ := Memory.State.init I.encode
    let expected := (if isMobius then Cslib.Algorithms.Lean.Yates.mobius I.entries
      else Cslib.Algorithms.Lean.Yates.zeta I.entries).toList.map Cslib.WordRAM.Signed.encode
    ButterflyProgSafe opProg opSafe w I.n s₀ ∧
      Memory.FramedTriple w s₀ (butterflyProg opProg I.n) (3 * I.n * 2 ^ I.n + 1) {x | 1 ≤ x}
        fun r t => outputList t.mem r = expected ∧ Fits w (r + expected.length) := by
  intro opProg opSafe s₀ expected
  let c : ℤ := if isMobius then -1 else 1
  have hc_abs : c.natAbs = 1 := by cases isMobius <;> decide
  let t₀ : Fin (2 ^ I.n) → ℕ := fun m => Cslib.WordRAM.Signed.encode I.entries[m.val]
  let Pval (u : ℕ) : Prop := ∃ z : ℤ, z.natAbs ≤ I.sumAbs ∧ u = Cslib.WordRAM.Signed.encode z
  have hop_exec : ∀ (s : Memory.State) (u v : ℕ), Pval u → Pval v →
      opSafe w (u, v) s ∧ Fits w (signedTableOp c u v) ∧
        Memory.FramedTriple w s (opProg (u, v)) 0 ∅ fun r t => r = signedTableOp c u v ∧ t = s := by
    rintro s _ _ ⟨za, hza, rfl⟩ ⟨zb, hzb, rfl⟩
    have hdiv : Fits w (2 * (Cslib.WordRAM.Signed.encode za / 2 +
        Cslib.WordRAM.Signed.encode zb / 2) + 1) := by
      simp only [Cslib.WordRAM.Signed.encode_div_two]
      wram_omega
    have hop_w : signedTableOp c (Cslib.WordRAM.Signed.encode za) (Cslib.WordRAM.Signed.encode zb) =
        Cslib.WordRAM.Signed.encode (za + c * zb) := by
      simp [signedTableOp, Cslib.WordRAM.Signed.decode_encode]
    have hfit_res : Fits w (signedTableOp c (Cslib.WordRAM.Signed.encode za)
        (Cslib.WordRAM.Signed.encode zb)) := by
      rw [hop_w]
      wram_omega [Cslib.WordRAM.Signed.encode_le_two_mul_add_one
        (by simpa [Int.natAbs_mul, hc_abs] using Int.natAbs_add_le za (c * zb))]
    cases isMobius
    · exact ⟨⟨by wram_omega, hdiv⟩, hfit_res, Memory.FramedTriple.of_readOnly
        (validHistory_signedAddProg w s _) (clientState_signedAddProg s _)
        ((clientResult_signedAddProg s za zb).trans (by simpa [c] using hop_w.symm))
        (memoryCost_signedAddProg _ s).le⟩
    · exact ⟨⟨by wram_omega, by wram_omega [Cslib.WordRAM.Signed.encode_le_two_mul_add_one hzb],
          hdiv⟩, hfit_res, Memory.FramedTriple.of_readOnly
        (validHistory_signedSubProg w s _) (clientState_signedSubProg s _)
        ((clientResult_signedSubProg s za zb).trans (by simpa [c, sub_eq_add_neg] using hop_w.symm))
        (memoryCost_signedSubProg _ s).le⟩
  simpa only [expected, c, t₀, foldl_int_eq_transform isMobius I] using
    butterflyProg_spec (w := w) (n := I.n) (signedTableOp c) Pval t₀ hop_exec
      (fun m _ k => ⟨_, int_yatesTransform_natAbs_le I c hc_abs (List.nodup_finRange I.n).take k,
        foldl_int_yatesPass_eq c (fun j : Fin (2 ^ I.n) => I.entries[j.val]) _ k⟩)
      s₀ (by
        simp only [s₀, Memory.State.init, IntInstance.length_encode]
        omega) (by wram_omega)
      (fun k => by
        simpa [s₀, IntInstance.encode, t₀] using
          init_mem_entry I.n (xs := I.entries.toList.map Cslib.WordRAM.Signed.encode) (by simp) k)

public section

/-- **Signed fast zeta transform on the word RAM (`O((n + 1) · 2 ^ n)`).** There is a uniform
width-blind deterministic standard-basis program (`Program .standard r`, `¬prog.ReadsWidth`,
`prog.IsRandFree`) that computes `(Yates.zeta I.entries).toList.map Signed.encode` on input
`I.encode` within `C * ((I.n + 1) * 2 ^ I.n)` instructions (`Program.ComputesListInTime`) at every
word width `w` satisfying `I.FitsWidth w`. -/
theorem exists_zetaInt_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ I => I.encode) (fun I _ => C * ((I.n + 1) * 2 ^ I.n))
        IntInstance.FitsWidth
        (fun I => (Cslib.Algorithms.Lean.Yates.zeta I.entries).toList.map
          Cslib.WordRAM.Signed.encode) :=
  exists_yates_program_of_spec signedAddProg_realizes IntInstance.n IntInstance.encode
    IntInstance.FitsWidth
    (fun I => (Cslib.Algorithms.Lean.Yates.zeta I.entries).toList.map Cslib.WordRAM.Signed.encode)
    (fun _ => rfl) (fun I => by simp [IntInstance.encode])
    (fun I {w} hfit => by wram_omega [I.length_encode])
    (fun I {_} hfit => signed_butterfly_spec false I hfit)

/-- **Signed fast Möbius transform on the word RAM (`O((n + 1) · 2 ^ n)`).** There is a uniform
width-blind deterministic standard-basis program (`Program .standard r`, `¬prog.ReadsWidth`,
`prog.IsRandFree`) that computes `(Yates.mobius I.entries).toList.map Signed.encode` on input
`I.encode` within `C * ((I.n + 1) * 2 ^ I.n)` instructions (`Program.ComputesListInTime`) at every
word width `w` satisfying `I.FitsWidth w`. -/
theorem exists_mobiusInt_program :
    ∃ r C : ℕ, ∃ prog : Program .standard r, ¬prog.ReadsWidth ∧ prog.IsRandFree ∧
      prog.ComputesListInTime (fun _ I => I.encode) (fun I _ => C * ((I.n + 1) * 2 ^ I.n))
        IntInstance.FitsWidth
        (fun I => (Cslib.Algorithms.Lean.Yates.mobius I.entries).toList.map
          Cslib.WordRAM.Signed.encode) :=
  exists_yates_program_of_spec signedSubProg_realizes IntInstance.n IntInstance.encode
    IntInstance.FitsWidth
    (fun I => (Cslib.Algorithms.Lean.Yates.mobius I.entries).toList.map
      Cslib.WordRAM.Signed.encode)
    (fun _ => rfl) (fun I => by simp [IntInstance.encode])
    (fun I {w} hfit => by wram_omega [I.length_encode])
    (fun I {_} hfit => signed_butterfly_spec true I hfit)

end

end Cslib.Algorithms.WordRAM.Yates
