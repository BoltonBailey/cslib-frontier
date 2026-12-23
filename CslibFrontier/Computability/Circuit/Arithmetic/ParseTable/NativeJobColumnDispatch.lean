/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeJobColumnGuess
public import CslibFrontier.Computability.WordRAM.Trace.NativeJobMass

/-!
# Weighted public jobs after a checked column guess

## Main definitions

* `entryAt` gives the start of the continuation.
* `dispatchAfter` puts the column sampler and rejection branch between two pieces of code.
* `SuffixWeight` specifies the accepted continuation on the copied input and high registers.

## Main results

* `dispatchAfter_contains_front` and `dispatchAfter_contains_tail` locate both pieces.
* `native_job_column_count` sums the job weights once per valid index and exponent vector.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 17 and 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeJobColumnGuess

open WordRAM WordRAM.GuessFrame WordRAM.RegisterTrace WordRAM.RegisterTrace.BinaryChoice
open Cslib.Probability CartierRow NativeBoundary
open NativeColumnGuess (Raw RawValid words choicesEquiv)

/-- Public address of the job-bearing continuation, after the guess and validation. -/
def entryAt (q pc : ℕ) : ℕ := pc + (code q).size + 1

private def columnAt {q : ℕ} (pc : ℕ) (tail : List (Jobs.Instruction .exact (61 + q))) :
    List (Jobs.Instruction .exact (61 + q)) :=
  ((code q).assemble pc).map Jobs.Instruction.native ++
    (.native (.branch (.eq (accept q) (zero q)) (entryAt q pc + tail.length)) ::
      (tail ++ [.native (.halt (accept q))]))

/-- The absolute-address column code can follow an existing native prologue. -/
def dispatchAfter {q : ℕ} (front tail : List (Jobs.Instruction .exact (61 + q))) :
    List (Jobs.Instruction .exact (61 + q)) := front ++ columnAt front.length tail

/-- The caller-supplied prologue starts at the beginning of the program. -/
theorem dispatchAfter_contains_front {q : ℕ}
    (front tail : List (Jobs.Instruction .exact (61 + q))) :
    Cslib.Program.Contains (dispatchAfter front tail) 0 front :=
  ⟨[], columnAt front.length tail, rfl, rfl⟩

/-- The guess and its conditional jump place the continuation at `entryAt`. -/
theorem dispatchAfter_contains_tail {q : ℕ}
    (front tail : List (Jobs.Instruction .exact (61 + q))) :
    Cslib.Program.Contains (dispatchAfter front tail) (entryAt q front.length) tail := by
  refine ⟨front ++ ((code q).assemble front.length).map Jobs.Instruction.native ++
    [.native (.branch (.eq (accept q) (zero q)) (entryAt q front.length + tail.length))],
    [.native (.halt (accept q))], ?_, ?_⟩
  · simp only [dispatchAfter, columnAt, List.append_assoc, List.cons_append, List.nil_append]
  · simp [entryAt, Nat.add_assoc]

private theorem dispatch_branch {q : ℕ} (front tail : List (Jobs.Instruction .exact (61 + q))) :
    (dispatchAfter front tail)[front.length + (code q).size]? =
      some (.native (.branch (.eq (accept q) (zero q))
        (entryAt q front.length + tail.length))) := by
  rw [dispatchAfter, columnAt, List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,
    List.getElem?_append_right (by simp)]
  simp

private theorem dispatch_reject {q : ℕ} (front tail : List (Jobs.Instruction .exact (61 + q))) :
    (dispatchAfter front tail)[entryAt q front.length + tail.length]? =
      some (.native (.halt (accept q))) := by
  have h : front.length ≤ entryAt q front.length + tail.length := by
    unfold entryAt
    omega
  rw [dispatchAfter, columnAt, List.getElem?_append_right h]
  have he : entryAt q front.length + tail.length - front.length = (code q).size + 1 + tail.length :=
    by unfold entryAt; omega
  rw [he, List.getElem?_append_right
    (by
      simp only [List.length_map, Code.length_assemble]
      omega)]
  simp only [List.length_map, Code.length_assemble]
  rw [show (code q).size + 1 + tail.length - (code q).size = tail.length + 1 by omega,
    List.getElem?_cons_succ, List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

section Count

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] {w h b H L : ℕ}

private noncomputable def contribution (param : ι ≃ Fin h) (hH : 2 * H < 2 ^ w)
    (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (weight : Index ι (Fin b) H → (ι → Fin (L + 1)) → M) (raw : Raw w h) : M :=
  if hr : RawValid b H L raw then
    let pair := choicesEquiv param hH hb hL ⟨raw, hr⟩
    weight pair.1 (fun j => pair.2.val (param j))
  else 0

private theorem sum_contribution {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    {w h b H L : ℕ} (param : ι ≃ Fin h) (hH : 2 * H < 2 ^ w)
    (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (weight : Index ι (Fin b) H → (ι → Fin (L + 1)) → M) :
    (∑ raw, contribution param hH hb hL weight raw) =
      ∑ pair : Index ι (Fin b) H × {m : Fin h → Fin (L + 1) // InDegree m},
        weight pair.1 (fun j => pair.2.val (param j)) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (RawValid b H L)]
  rw [Finset.sum_eq_zero (s := Finset.univ (α := {x : Raw w h // ¬ RawValid b H L x}))
    (fun x _ => dite_eq_right x.property), add_zero]
  refine Fintype.sum_equiv (choicesEquiv param hH hb hL) _ _ fun x => ?_
  exact dite_eq_left x.property

end Count

section Dispatch

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
  {r w dw h b H L q : ℕ}

/-- Exact weighted contribution of the supplied suffix on every physical accepted input.
The suffix may issue private jobs and use every register in the preserved high bank. -/
@[expose] def SuffixWeight (D : Stored r dw) (param : ι ≃ Fin h) (target : Index ι (Fin b) H)
    (src base dest : ℕ) (x : Data q)
    (front tail : List (Jobs.Instruction .exact (61 + q))) (U cap : ℕ)
    (privateWeight : List (List Bool) → M)
    (weight : Index ι (Fin b) H → (ι → Fin (L + 1)) → M)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w) : Prop :=
  ∀ (raw : Raw w h) (good : RawValid b H L raw) (y : Data (61 + q)) fuel,
    let chosen := choicesEquiv param hH hb hL ⟨raw, good⟩
    let m := fun j => chosen.2.val (param j)
    Prepared D param target chosen.1 m (NativeColumnGuessCopy.layout D h src base dest)
      (PackedWords.install x.mem base raw) y.mem →
    (∀ j : Fin q, y.regs (Fin.natAdd 61 j) = x.regs j) →
    U ≤ fuel →
    jobMass w (dispatchAfter front tail)
      (fun o => o.elim 0 (fun z => (z.accepted cap).elim 0 privateWeight))
        fuel (entryAt q front.length) y =
      weight chosen.1 m

/-- The job-bearing branch in a larger controller has the exact weighted sum after the prologue. -/
theorem native_job_column_count {reserved clock U cap : ℕ}
    (D : Stored r dw) (param : ι ≃ Fin h) (target : Index ι (Fin b) H)
    (src base dest : ℕ) (x : Data q)
    (front tail : List (Jobs.Instruction .exact (61 + q)))
    (privateWeight : List (List Bool) → M)
    (weight : Index ι (Fin b) H → (ι → Fin (L + 1)) → M)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (valid : (NativeColumnGuessCopy.layout D h src base dest).Valid w reserved)
    (hMem : ∀ j, Fits w (x.mem j))
    (hOld : src + D.serialize.length + (h + 2) ≤ base)
    (hDesc : ∀ j < (description D param target).length,
      x.mem (src + j) = (description D param target)[j]?.getD 0)
    (hClock : PackedWords.ticks w (words h) +
      NativeColumnGuessCopy.ticks h (NativeColumnGuessCopy.layout D h src base dest) + U + 2 ≤
        clock)
    (hTail : SuffixWeight D param target src base dest x front tail U cap privateWeight
      weight hH hb hL) :
    let start := initial w h b H L base (NativeColumnGuessCopy.layout D h src base dest) x
    jobMass w (dispatchAfter front tail)
      (fun o => o.elim 0 (fun z => (z.accepted cap).elim 0 privateWeight))
        clock front.length start =
      ∑ pair : Index ι (Fin b) H × {m : Fin h → Fin (L + 1) // InDegree m},
        weight pair.1 (fun j => pair.2.val (param j)) := by
  classical
  intro start
  let program := dispatchAfter front tail
  let observe := fun z : JobPath (61 + q) => (z.accepted cap).elim 0 privateWeight
  obtain ⟨draw, state, hExec, hDepth, hLaw, hState⟩ :=
    exact_prefix D param target src base dest x hH hb hL valid hMem hOld hDesc
  have hContains : Cslib.Program.Contains program front.length (((code q).assemble front.length).map
      Jobs.Instruction.native) :=
    ⟨front, .native (.branch (.eq (accept q) (zero q)) (entryAt q front.length + tail.length)) ::
      (tail ++ [.native (.halt (accept q))]),
      by simp only [program, dispatchAfter, columnAt, List.append_assoc], rfl⟩
  have hCard : Fintype.card (Raw w h) = 2 ^ (w * words h) := by
    simp only [Raw, Fintype.card_fun, Fintype.card_fin, BitString, Fintype.card_bool, pow_mul]
  have hBudget : PackedWords.ticks w (words h) +
      NativeColumnGuessCopy.ticks h (NativeColumnGuessCopy.layout D h src base dest) ≤ clock := by
    omega
  refine (jobMass.uniform_prefix_of_eval state hExec hContains
    (fun raw _ => (hState raw).1.trans hBudget) hDepth hLaw hCard (fun o => o.elim 0 observe)
    (contribution param hH hb hL weight) ?_).trans (sum_contribution param hH hb hL weight)
  intro raw
  obtain ⟨hTime, hVerdict, hZero, hRegs, hPrepared⟩ := hState raw
  let left := (state raw).2
  let y := (state raw).1
  have remain : clock - left = (clock - left - 2) + 1 + 1 := by omega
  rw [remain, jobMass.of_emission _ _ (Jobs.Emission.branch _ _ (dispatch_branch front tail))]
  simp only [Cond.holds_eq, hZero, hVerdict, contribution]
  by_cases good : RawValid b H L raw
  · rw [decide_eq_true good, Bool.toNat_true, ite_eq_right (by decide : ¬1 = 0),
      dite_eq_left good]
    exact hTail raw good y _ (hPrepared good) hRegs (by omega)
  · rw [decide_eq_false good, Bool.toNat_false, ite_eq_left rfl, dite_eq_right good,
      jobMass.halt _ y _ (dispatch_reject front tail), hVerdict, decide_eq_false good]
    rfl

end Dispatch

end Cslib.Circuits.Arithmetic.ParseTable.NativeJobColumnGuess
