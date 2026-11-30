/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Bit
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Complexity
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Decode
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Machine
import CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import Mathlib.Data.Nat.Bits

/-!
# NEXP-complete bounded nondeterministic acceptance

`Cslib.Complexity.NEXPBoundedAcceptance` [Arora and Barak, draft, Chapter 2 Exercises
§9][AroraBarak07] is the set of instances `⟨α, x, T⟩`
(`Cslib.Complexity.NEXPBoundedAcceptanceInstance`), with `T` encoded in **binary** (`encNat`), such
that some certificate `c : List Bool` of length `|c| ≤ T` makes the machine described by `α` accept
`⟨x, c⟩ = encPair encBits encBits (x, c)` within `T` steps.

* **Membership in `NE` and `NEXP`** (`Cslib.Complexity.NEXPBoundedAcceptance.mem_NE`,
  `Cslib.Complexity.NEXPBoundedAcceptance.mem_NEXP`): a certificate `c` with `|c| ≤ T` is carried
  inside a fixed-length framed word `w` of length `2 * T + 1` via `undelimit w = c` (padded with
  trailing `false` bits after `frame c`), and the deterministic verifier simulates the machine for
  `min |w| T` steps using `ComputableInPolyTime.binary_min_unary'`. Since `T < 2 ^ |enc a|`,
  `Cslib.Complexity.setOf_exists_mem_NTIME` places the language in `NE`, hence in `NEXP`.
* **`NE`- and `NEXP`-completeness** (`Cslib.Complexity.NEXPBoundedAcceptance.polyTimeComplete_NE`,
  `Cslib.Complexity.NEXPBoundedAcceptance.polyTimeComplete_NEXP`): every language in
  `NTIME enc (fun n => 2 ^ p n)` for a polynomial-time unary bound `p` reduces to
  `NEXPBoundedAcceptance` in polynomial time
  (`Cslib.Complexity.NEXPBoundedAcceptance.polyTimeReducible`) by compiling the nondeterministic
  decider's choice verifier `ntm.checkChoices encBits` into a deterministic linear-time machine and
  setting `T = 2 ^ (p |enc a| + |enc a| + C)`.
* **`NEXP = EXP` collapse criterion**
  (`Cslib.Complexity.NEXPBoundedAcceptance.NEXP_eq_EXP_of_mem_EXP`,
  `Cslib.Complexity.NEXPBoundedAcceptance.NEXP_eq_EXP_iff`): if `NEXPBoundedAcceptance` belongs to
  `EXP`, then `NEXP = EXP` for every instance encoding.

## Main definitions

* `Cslib.Complexity.NEXPBoundedAcceptanceInstance`: instances `⟨α, x, T⟩` with binary `T`.
* `Cslib.Complexity.encNEXPBoundedAcceptanceInstance`: their structured tuple encoding.
* `Cslib.Complexity.NEXPBoundedAcceptanceInstance.decoder`: total polynomial-time decoder for
  `encNEXPBoundedAcceptanceInstance`.
* `Cslib.Complexity.NEXPBoundedAcceptanceInstance.Accepts`: acceptance of a certificate `c` within
  `a.steps` steps.
* `Cslib.Complexity.NEXPBoundedAcceptance`: the language `{⟨α, x, T⟩ | ∃ c, |c| ≤ T ∧ Accepts c}`.
* `Cslib.Complexity.NEXPBoundedAcceptance.verifier`: polynomial-time verifier on framed certificates
  with step budget `min |w| T`.

## Main results

* `Cslib.Complexity.NEXPBoundedAcceptanceInstance.accepts_desc_iff`: acceptance on the description
  of a machine.
* `Cslib.Complexity.NEXPBoundedAcceptance.mem_NE`,
  `Cslib.Complexity.NEXPBoundedAcceptance.mem_NEXP`: membership in `NE` and `NEXP`.
* `Cslib.Complexity.NEXPBoundedAcceptance.exists_instance_of_mem_NTIME`: a language in
  `NTIME enc (fun n => 2 ^ p n)` is decided by a fixed description and constant.
* `Cslib.Complexity.NEXPBoundedAcceptance.polyTimeReducible`: reduction from
  `NTIME enc (fun n => 2 ^ p n)` for polynomial-time `p`.
* `Cslib.Complexity.NEXPBoundedAcceptance.polyTimeHard_NE`,
  `Cslib.Complexity.NEXPBoundedAcceptance.polyTimeHard_NEXP`,
  `Cslib.Complexity.NEXPBoundedAcceptance.polyTimeComplete_NE`,
  `Cslib.Complexity.NEXPBoundedAcceptance.polyTimeComplete_NEXP`: hardness and completeness for
  `NE` and `NEXP`.
* `Cslib.Complexity.NEXPBoundedAcceptance.NEXP_eq_EXP_of_mem_EXP`,
  `Cslib.Complexity.NEXPBoundedAcceptance.NEXP_eq_EXP_iff`: collapse of `NEXP` to `EXP` from
  deterministic exponential-time membership.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, web draft 2007][AroraBarak07]
-/

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

public section

namespace Cslib.Complexity

/-- An instance `⟨α, x, T⟩` of `Cslib.Complexity.NEXPBoundedAcceptance`
[Arora and Barak, draft, Chapter 2 Exercises §9][AroraBarak07], with the step and
certificate-length bound `T` encoded in binary. -/
structure NEXPBoundedAcceptanceInstance where
  /-- The description `α` of the machine. -/
  machine : Desc
  /-- The input `x`. -/
  input : List Bool
  /-- The step and certificate-length bound `T` (encoded in binary). -/
  steps : ℕ

/-- Encoding of `NEXPBoundedAcceptanceInstance` as the tuple of the machine description (`eDesc`),
the input bits (`encBits`), and the step bound in binary (`encNat`). -/
enc_structure encNEXPBoundedAcceptanceInstance : NEXPBoundedAcceptanceInstance where
  machine : eDesc,
  input : encBits,
  steps : encNat

attribute [fun_prop] encNEXPBoundedAcceptanceInstance_machine_polyTime
  encNEXPBoundedAcceptanceInstance_input_polyTime
  encNEXPBoundedAcceptanceInstance_steps_polyTime
  encNEXPBoundedAcceptanceInstance_mk_polyTime
  encNEXPBoundedAcceptanceInstance_steps_inO

namespace NEXPBoundedAcceptanceInstance

/-- Total decoder for `encNEXPBoundedAcceptanceInstance`. -/
def decoder : Decoder encNEXPBoundedAcceptanceInstance :=
  (Decoder.pair descDecoder (.pair .bits .nat)).map
    (fun ⟨m, x, s⟩ => ⟨m, x, s⟩) (fun a => (a.machine, a.input, a.steps))
    (fun _ => rfl) (fun _ => rfl)

/-- The certificate `c` makes the machine of `a` accept `⟨a.input, c⟩ = frame a.input ++ c` within
`a.steps` steps: run by the universal interpreter for `a.steps` steps, it has halted with the
output `[true]`. -/
@[expose] def Accepts (a : NEXPBoundedAcceptanceInstance) (c : List Bool) : Prop :=
  universal (a.machine, (encPair encBits encBits (a.input, c)).map eBit, a.steps) =
    ([eBit true], true)

instance (a : NEXPBoundedAcceptanceInstance) (c : List Bool) :
    Decidable (a.Accepts c) :=
  inferInstanceAs (Decidable
    (universal (a.machine, (encPair encBits encBits (a.input, c)).map eBit, a.steps) =
      ([eBit true], true)))

theorem accepts_iff (a : NEXPBoundedAcceptanceInstance) (c : List Bool) :
    a.Accepts c ↔
      universal (a.machine, (encPair encBits encBits (a.input, c)).map eBit, a.steps) =
        ([eBit true], true) :=
  Iff.rfl

/-- **Acceptance on the description of a machine**: the machine, run on `⟨x, c⟩` for `T` steps,
has halted with output `[true]`. -/
theorem accepts_desc_iff {k : ℕ} {State : Type} [Fintype State] (eS : State ↪ ℕ)
    (tm : MultiTapeTM k Bool State) (x : List Bool) (T : ℕ) (c : List Bool) :
    (⟨desc eS eBit tm, x, T⟩ : NEXPBoundedAcceptanceInstance).Accepts c ↔
      (tm.runFrom (tm.initCfg (encPair encBits encBits (x, c))) T).Halted ∧
        (tm.runFrom (tm.initCfg (encPair encBits encBits (x, c))) T).output = [true] := by
  rw [Accepts, universal_desc, Prod.mk.injEq, Cfg.Halted, Option.isNone_iff_eq_none, and_comm,
    ← List.map_singleton (f := eBit), (List.map_injective_iff.mpr eBit.injective).eq_iff]

end NEXPBoundedAcceptanceInstance

/-- **Bounded nondeterministic acceptance with a binary time bound**
[Arora and Barak, draft, Chapter 2 Exercises §9][AroraBarak07]:
the instances `⟨α, x, T⟩` for which some certificate `c : List Bool` of length `|c| ≤ T` makes the
machine described by `α` accept `⟨x, c⟩` within `T` steps. -/
def NEXPBoundedAcceptance : Set NEXPBoundedAcceptanceInstance :=
  {a | ∃ c : List Bool, c.length ≤ a.steps ∧ a.Accepts c}

namespace NEXPBoundedAcceptance

theorem mem_iff {a : NEXPBoundedAcceptanceInstance} :
    a ∈ NEXPBoundedAcceptance ↔ ∃ c : List Bool, c.length ≤ a.steps ∧ a.Accepts c :=
  Iff.rfl

/-! ### Membership in `NE` and `NEXP` -/

/-- The framed-certificate verifier for `NEXPBoundedAcceptance`: decode `c = undelimit w` from the
certificate word `w` and simulate `a.machine` on `⟨a.input, undelimit w⟩` for `min |w| a.steps`
steps. When `|w| = 2 * a.steps + 1`, `min |w| a.steps = a.steps` and `undelimit` ranges over all
words `c` of length at most `a.steps`. -/
def verifier (q : NEXPBoundedAcceptanceInstance × List Bool) : Bool :=
  decide (universal (q.1.machine, (encPair encBits encBits (q.1.input, undelimit q.2)).map eBit,
    min q.2.length q.1.steps) = ([eBit true], true))

theorem verifier_eq_true_iff (q : NEXPBoundedAcceptanceInstance × List Bool) :
    verifier q = true ↔
      universal (q.1.machine, (encPair encBits encBits (q.1.input, undelimit q.2)).map eBit,
        min q.2.length q.1.steps) = ([eBit true], true) := by
  rw [verifier, decide_eq_true_iff]

/-- An instance `a` belongs to `NEXPBoundedAcceptance` iff some framed certificate `w` of exact
length `2 * a.steps + 1` satisfies `verifier (a, w) = true`. -/
theorem mem_iff_exists_verifier (a : NEXPBoundedAcceptanceInstance) :
    a ∈ NEXPBoundedAcceptance ↔
      ∃ w : List Bool, w.length = 2 * a.steps + 1 ∧ verifier (a, w) = true := by
  rw [mem_iff]
  constructor
  · rintro ⟨c, hc, hacc⟩
    refine ⟨frame c ++ List.replicate (2 * a.steps - 2 * c.length) false,
      by simp only [List.length_append, length_frame, List.length_replicate]; omega, ?_⟩
    simp only [verifier_eq_true_iff, undelimit_delimit_append, List.length_append, length_frame,
      List.length_replicate]
    rwa [Nat.min_eq_right (by omega)]
  · rintro ⟨w, hw, hV⟩
    have hle : a.steps ≤ 2 * a.steps + 1 := by omega
    simp only [verifier_eq_true_iff, hw, Nat.min_eq_right hle] at hV
    have hlen := length_undelimit_add_dropDelimited_le w
    exact ⟨undelimit w, by omega, hV⟩

/-- `NEXPBoundedAcceptance.verifier` is computable in polynomial time because `min |w| a.steps` is
computed in unary in polynomial time from the unary length `|w|` and the binary bound `a.steps`. -/
theorem computableInPolyTime_verifier :
    ComputableInPolyTime verifier (encPair encNEXPBoundedAcceptanceInstance encBits) encBool := by
  have hpair : ComputableInPolyTime (fun p : List Bool × List Bool => encPair encBits encBits p)
      (encPair encBits encBits) encBits :=
    .of_eq fun _ => rfl
  have hinput : ComputableInPolyTime
      (fun q : NEXPBoundedAcceptanceInstance × List Bool =>
        (encPair encBits encBits (q.1.input, undelimit q.2)).map eBit)
      (encPair encNEXPBoundedAcceptanceInstance encBits) (encList encUnary) :=
    computableInPolyTime_map_eBit.comp
      (hpair.comp ((encNEXPBoundedAcceptanceInstance_input_polyTime (.fst _ _)).prod
        (ComputableInPolyTime.undelimit.comp (.snd _ _))))
  have hmin : ComputableInPolyTime
      (fun q : NEXPBoundedAcceptanceInstance × List Bool => min q.2.length q.1.steps)
      (encPair encNEXPBoundedAcceptanceInstance encBits) encUnary :=
    ComputableInPolyTime.binary_min_unary'
      (ComputableInPolyTime.length_bits.comp (.snd _ _))
      (encNEXPBoundedAcceptanceInstance_steps_polyTime (.fst _ _))
  have huniv : ComputableInPolyTime
      (fun q : NEXPBoundedAcceptanceInstance × List Bool =>
        (q.1.machine, (encPair encBits encBits (q.1.input, undelimit q.2)).map eBit,
          min q.2.length q.1.steps))
      (encPair encNEXPBoundedAcceptanceInstance encBits) eInUnary :=
    (encNEXPBoundedAcceptanceInstance_machine_polyTime (.fst _ _)).prod (hinput.prod hmin)
  exact (computableInPolyTime_universal.comp huniv).decide_eq' (.const _)

/-- The binary step bound `a.steps` is strictly below `2 ^ |enc a|`. -/
theorem steps_lt_two_pow_length (a : NEXPBoundedAcceptanceInstance) :
    a.steps < 2 ^ (encNEXPBoundedAcceptanceInstance a).length :=
  (Nat.size_eq_bits_len a.steps ▸ Nat.lt_size_self a.steps).trans_le
    (Nat.pow_le_pow_right (by omega) (encNEXPBoundedAcceptanceInstance_steps_length_le a))

/-- **`NEXPBoundedAcceptance` is in `NE`.** -/
theorem mem_NE : NEXPBoundedAcceptance ∈ NE encNEXPBoundedAcceptanceInstance := by
  rw [NE, Set.mem_iUnion]
  obtain ⟨dC, _, hcert_deg⟩ := (by fun_prop : ComputableInPolyTime
    (fun a : NEXPBoundedAcceptanceInstance => 2 * a.steps + 1)
    encNEXPBoundedAcceptanceInstance encNat).exists_degree
  have hℓ := ComputableInO.comp ComputableInO.natToUnary hcert_deg.inO
  obtain ⟨dV, _, hV_deg⟩ := computableInPolyTime_verifier.exists_degree
  let k := dC + dV + 1
  rw [Set.ext (b := {a | ∃ w, w.length = 2 * a.steps + 1 ∧ verifier (a, w) = true})
    mem_iff_exists_verifier]
  refine ⟨k, setOf_exists_mem_NTIME (t := fun n => 2 ^ (k * n)) hℓ hV_deg.inO (C := 5 + 4 ^ dV)
    fun a w hw => ?_⟩
  set n := (encNEXPBoundedAcceptanceInstance a).length
  have hsteps : a.steps < 2 ^ n := steps_lt_two_pow_length a
  have hn1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have hk1 : 2 ^ n ≤ 2 ^ (k * n) :=
    Nat.pow_le_pow_right (by omega) (by dsimp [k]; nlinarith)
  have hdC : (n + 1) ^ dC ≤ 2 ^ (k * n) := by
    calc (n + 1) ^ dC
      _ ≤ (2 ^ n) ^ dC := Nat.pow_le_pow_left hn1 dC
      _ = 2 ^ (n * dC) := (Nat.pow_mul 2 n dC).symm
      _ ≤ 2 ^ (k * n) := Nat.pow_le_pow_right (by omega) (by dsimp [k]; nlinarith)
  have hpair_le : (encPair encNEXPBoundedAcceptanceInstance encBits (a, w)).length + 1 ≤
      4 * 2 ^ n := by
    simp only [length_encPair, encBits, Function.Embedding.refl_apply, hw]; omega
  have hdV : ((encPair encNEXPBoundedAcceptanceInstance encBits (a, w)).length + 1) ^ dV ≤
      4 ^ dV * 2 ^ (k * n) := by
    calc ((encPair encNEXPBoundedAcceptanceInstance encBits (a, w)).length + 1) ^ dV
      _ ≤ (4 * 2 ^ n) ^ dV := Nat.pow_le_pow_left hpair_le dV
      _ = 4 ^ dV * (2 ^ n) ^ dV := Nat.mul_pow 4 (2 ^ n) dV
      _ = 4 ^ dV * 2 ^ (n * dV) := by rw [← Nat.pow_mul]
      _ ≤ 4 ^ dV * 2 ^ (k * n) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by dsimp [k]; nlinarith))
  calc n + ((n + 1) ^ dC + (2 * a.steps + 1)) +
      ((encPair encNEXPBoundedAcceptanceInstance encBits (a, w)).length + 1) ^ dV
    _ ≤ 2 ^ (k * n) + (2 ^ (k * n) + 2 * 2 ^ (k * n)) + 4 ^ dV * 2 ^ (k * n) :=
      Nat.add_le_add (by omega) hdV
    _ = (4 + 4 ^ dV) * 2 ^ (k * n) := by ring
    _ ≤ (5 + 4 ^ dV) * 2 ^ (k * n) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ (5 + 4 ^ dV) * 2 ^ (k * n) + (5 + 4 ^ dV) := Nat.le_add_right _ _

/-- **`NEXPBoundedAcceptance` is in `NEXP`.** -/
theorem mem_NEXP : NEXPBoundedAcceptance ∈ NEXP encNEXPBoundedAcceptanceInstance :=
  NE_subset_NEXP mem_NE

/-! ### Hardness and completeness for `NE` and `NEXP` -/

/-- **A fixed machine description and constant decide a language in `NTIME (2 ^ p n)`.**
For `A ∈ NTIME enc (fun n => 2 ^ p n)` there are a description `m` and a constant `C`, depending
on `A` only, such that `a ∈ A` exactly when `⟨m, enc a, 2 ^ (p |enc a| + |enc a| + C)⟩` is in
`NEXPBoundedAcceptance`. This is the reduction of `polyTimeReducible`, with its dependence on `A`
isolated: the description and the constant come from a machine deciding `A`. -/
theorem exists_instance_of_mem_NTIME {α : Type} {enc : α ↪ List Bool} {A : Set α} {p : ℕ → ℕ}
    (hA : A ∈ NTIME enc (fun n => 2 ^ p n)) :
    ∃ (m : Desc) (C : ℕ), ∀ a, a ∈ A ↔
      (⟨m, enc a, 2 ^ (p (enc a).length + (enc a).length + C)⟩ :
        NEXPBoundedAcceptanceInstance) ∈ NEXPBoundedAcceptance := by
  obtain ⟨c₁, c₂, k, State, hfinite, ntm, hdec⟩ := hA
  have := Fintype.ofFinite State
  obtain ⟨cV, ⟨kV, StateV, hfinV, tm, htm⟩, -⟩ :=
    MultiTapePTM.computableInO_decide_runClosedCoins ntm.choiceTable
  have := Fintype.ofFinite StateV
  let eSV : StateV ↪ ℕ := (Fintype.equivFin StateV).toEmbedding.trans Fin.valEmbedding
  let M := Nat.card (Turing.Action k Bool State)
  let C := (cV + 1) * (M + 1) * (c₁ + c₂ + 4)
  let stepBound (a : α) : ℕ := 2 ^ (p (enc a).length + (enc a).length + C)
  let tV (q : List Bool × List Bool) : ℕ := cV * ((encPair encBits encBits q).length + 1)
  refine ⟨desc eSV eBit tm, C, fun a => ?_⟩
  rw [NEXPBoundedAcceptance.mem_iff]
  constructor
  · intro ha
    obtain ⟨c, hc_len, hc_acc⟩ :=
      (hdec.mem_iff_exists_checkChoices (a := a)
        (L := M * (c₁ * 2 ^ p (enc a).length + c₂)) le_rfl).mp ha
    set E := 2 ^ (p (enc a).length + (enc a).length) with hE
    have hE1 : 1 ≤ E := Nat.one_le_two_pow
    have hnE : (enc a).length ≤ E :=
      Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    -- `|c| + 2 n + 2 ≤ (M + 1) (c₁ + c₂ + 4) E` and `(cV + 1)` times this is below the clock.
    have h1 : c₁ * 2 ^ p (enc a).length + c₂ ≤ (c₁ + c₂) * E :=
      (Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))
        (Nat.le_mul_of_pos_right _ hE1)).trans_eq (add_mul ..).symm
    have hbound : c.length + 2 * (enc a).length + 2 ≤ (M + 1) * (c₁ + c₂ + 4) * E := by
      rw [hc_len]
      linarith [Nat.mul_le_mul_left M h1, Nat.zero_le (M * E), Nat.zero_le (c₁ * E),
        Nat.zero_le (c₂ * E)]
    have hstep_eq : stepBound a = 2 ^ C * E := by rw [hE, ← Nat.pow_add, Nat.add_comm C]
    have hCE : (cV + 1) * ((M + 1) * (c₁ + c₂ + 4) * E) ≤ stepBound a := by
      rw [hstep_eq, ← mul_assoc, ← mul_assoc]
      exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have hc_step : c.length ≤ stepBound a := (Nat.le_add_right _ _).trans <|
      (Nat.le_add_right _ _).trans <| hbound.trans <|
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos cV)).trans hCE
    have htV_step : tV (enc a, c) ≤ stepBound a := by
      refine (Nat.mul_le_mul (Nat.le_succ cV) ?_).trans hCE
      simp only [length_encPair, encBits, Function.Embedding.refl_apply]; omega
    obtain ⟨hhalt, hout⟩ := (htm (enc a, c)).runFrom_of_le htV_step
    exact ⟨c, hc_step, (NEXPBoundedAcceptanceInstance.accepts_desc_iff eSV tm (enc a)
      (stepBound a) c).mpr ⟨hhalt, hout.trans (congrArg List.singleton hc_acc)⟩⟩
  · rintro ⟨c, -, hacc⟩
    obtain ⟨hhalt, hout⟩ := (NEXPBoundedAcceptanceInstance.accepts_desc_iff _ _ _ _ _).mp hacc
    have hrun_eq := tm.runFrom_eq_of_halt _ (Nat.le_max_left (stepBound a) (tV (enc a, c))) hhalt
    obtain ⟨-, hout'⟩ := (htm (enc a, c)).runFrom_of_le (Nat.le_max_right (stepBound a) _)
    have hout_eq : [true] = [ntm.checkChoices encBits (enc a, c)] :=
      hout.symm.trans ((congrArg Cfg.output hrun_eq).symm.trans hout')
    exact (hdec a).2.mpr (ntm.accepts_of_runClosedCoins_choiceTable
      (of_decide_eq_true (List.singleton_injective hout_eq).symm))

/-- **Nondeterministic exponential-time problems reduce to `NEXPBoundedAcceptance`.**
Every language in `NTIME enc (fun n => 2 ^ p n)` for a polynomial-time unary function `p` reduces
to `NEXPBoundedAcceptance` in polynomial time. -/
theorem polyTimeReducible {α : Type} {enc : α ↪ List Bool} {A : Set α} {p : ℕ → ℕ}
    (hp : ComputableInPolyTime p encUnary encUnary)
    (hA : A ∈ NTIME enc (fun n => 2 ^ p n)) :
    PolyTimeReducible enc encNEXPBoundedAcceptanceInstance A NEXPBoundedAcceptance := by
  obtain ⟨m, C, h⟩ := exists_instance_of_mem_NTIME hA
  refine ⟨fun a => ⟨m, enc a, 2 ^ (p (enc a).length + (enc a).length + C)⟩, ?_, h⟩
  have hp_comp : ComputableInPolyTime (fun a => p (enc a).length) enc encUnary :=
    hp.comp (by fun_prop)
  have hsteps : ComputableInPolyTime (fun a => 2 ^ (p (enc a).length + (enc a).length + C))
      enc encNat :=
    ComputableInPolyTime.binary_two_pow.comp (by fun_prop)
  fun_prop

/-- **`NEXPBoundedAcceptance` is hard for `NE`** under polynomial-time many-one reductions. -/
theorem polyTimeHard_NE : PolyTimeHard @NE encNEXPBoundedAcceptanceInstance NEXPBoundedAcceptance :=
  fun _ _ _ hA =>
    let ⟨k, hk⟩ := Set.mem_iUnion.mp hA
    polyTimeReducible (p := fun n => k * n) (by fun_prop) hk

/-- **`NEXPBoundedAcceptance` is hard for `NEXP`** under polynomial-time many-one reductions. -/
theorem polyTimeHard_NEXP :
    PolyTimeHard @NEXP encNEXPBoundedAcceptanceInstance NEXPBoundedAcceptance :=
  fun _ _ _ hA =>
    let ⟨k, hk⟩ := Set.mem_iUnion.mp hA
    polyTimeReducible (p := fun n => n ^ k) (by fun_prop) hk

/-- **`NEXPBoundedAcceptance` is `NE`-complete** under polynomial-time many-one reductions. -/
theorem polyTimeComplete_NE :
    PolyTimeComplete @NE encNEXPBoundedAcceptanceInstance NEXPBoundedAcceptance :=
  ⟨mem_NE, polyTimeHard_NE⟩

/-- **`NEXPBoundedAcceptance` is `NEXP`-complete** under polynomial-time many-one reductions
[Arora and Barak, draft, Chapter 2 Exercises §9][AroraBarak07]. -/
theorem polyTimeComplete_NEXP :
    PolyTimeComplete @NEXP encNEXPBoundedAcceptanceInstance NEXPBoundedAcceptance :=
  ⟨mem_NEXP, polyTimeHard_NEXP⟩

/-- **If `NEXPBoundedAcceptance` is in `EXP`, then `NEXP = EXP`**
[Arora and Barak, draft, Chapter 2 Exercises §9][AroraBarak07]. -/
theorem NEXP_eq_EXP_of_mem_EXP
    (h : NEXPBoundedAcceptance ∈ EXP encNEXPBoundedAcceptanceInstance)
    {α : Type} (enc : α ↪ List Bool) :
    NEXP enc = EXP enc :=
  Set.Subset.antisymm
    (fun _ hA => (polyTimeHard_NEXP enc _ hA).mem_EXP h)
    EXP_subset_NEXP

/-- **`NEXP = EXP` for every instance encoding iff `NEXPBoundedAcceptance ∈ EXP`.** -/
theorem NEXP_eq_EXP_iff :
    (∀ {α : Type} (enc : α ↪ List Bool), NEXP enc = EXP enc) ↔
      NEXPBoundedAcceptance ∈ EXP encNEXPBoundedAcceptanceInstance :=
  ⟨fun h => h encNEXPBoundedAcceptanceInstance ▸ mem_NEXP,
    fun h _ enc => NEXP_eq_EXP_of_mem_EXP h enc⟩

end NEXPBoundedAcceptance

end Cslib.Complexity
