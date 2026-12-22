/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Digital.FaultLanes
import Mathlib.Data.List.GetD

/-!
# Checking "alert first, or the same boundary trace" for many faults at once

A fault check runs a netlist (`Cslib.Digital.Netlist`) in `L` lanes
(`Cslib.Digital.Netlist.cycleT`): lane `0` is the reference run, every other lane a run with its
own flipped nets, all from the same inputs. It watches, in every cycle:

* the **release**: a list of signals with required values (`Cslib.Digital.Netlist.Watch.rel`);
* the **alert**: a list of signals, any of which raises it;
* the **boundary**: a list of signals, and the part of it that matters in the cycle of a release.

A lane **passes** when, whenever it releases in a cycle `t` and has raised no alert in a cycle up
to `t`, the reference also releases in cycle `t`, the lane's boundary signals equal the
reference's in every cycle before `t`, and its release-cycle boundary signals equal the
reference's in cycle `t` (`Cslib.Digital.Netlist.Passes`).

The check accumulates, as words with one bit per lane (`Cslib.Digital.Netlist.Acc`): the lanes
that have raised the alert, the lanes whose boundary has deviated, and the lanes that have failed;
one cycle is `Cslib.Digital.Netlist.obsStep`, a run of cycles `Cslib.Digital.Netlist.runAcc`. To
bound the memory of each kernel reduction, a long run is cut into segments; between two segments
the accumulated words are replaced by a **checkpoint** that agrees with them on every lane that
has not raised the alert (`Cslib.Digital.Netlist.accept`): a lane that has raised the alert has
passed for good, and its words are no longer needed. The last cycle is checked by
`Cslib.Digital.Netlist.finalOK`: no lane has failed, the reference has not raised the alert, and
every lane that has not raised it is at a **fixed point** (its next state is its state). With
inputs and flips constant from then on, such a lane stays in that state forever, so the check of
finitely many cycles covers every cycle.

## Main definitions

* `Cslib.Digital.Netlist.Watch`, `Cslib.Digital.Netlist.Acc`.
* `Cslib.Digital.Netlist.obsStep`, `Cslib.Digital.Netlist.runAcc`,
  `Cslib.Digital.Netlist.accept`, `Cslib.Digital.Netlist.finalOK`.
* `Cslib.Digital.Netlist.laneTrace`: the run of a lane; `Cslib.Digital.Netlist.Passes`.

## Main results

* `Cslib.Digital.Netlist.passes_of_last`, `Cslib.Digital.Netlist.passes_of_finalOK`: the soundness
  of the check.
-/

@[expose] public section

namespace Cslib.Digital.Netlist

/-- **What a fault check watches.** -/
structure Watch where
  /-- The release: these signals have these values. -/
  rel : List (ℕ × Bool)
  /-- The alert: one of these signals is set. -/
  alert : List ℕ
  /-- The boundary. -/
  bnd : List ℕ
  /-- The boundary signals that matter in the cycle of a release. -/
  bout : List ℕ

/-- **The accumulated words** of a fault check, one bit per lane. -/
structure Acc where
  /-- The words of the flip-flops. -/
  X : List ℕ
  /-- The lanes that have raised the alert. -/
  A : ℕ
  /-- The lanes whose boundary has deviated from the reference's. -/
  D : ℕ
  /-- The lanes that have failed. -/
  Z : ℕ

/-- The word of all lanes set to bit `0` of `v` (the reference's value). -/
def bcast (M v : ℕ) : ℕ := cond (v.testBit 0) M 0

/-- The lanes in which the signals `R` have the required values. -/
def relWord (M : ℕ) (rd : ℕ → ℕ) (R : List (ℕ × Bool)) : ℕ :=
  R.foldl (fun acc p => acc &&& cond p.2 (rd p.1) (M ^^^ rd p.1)) M

/-- The lanes in which one of the signals `S` is set. -/
def anyWord (rd : ℕ → ℕ) (S : List ℕ) : ℕ := S.foldl (fun acc j => acc ||| rd j) 0

/-- The lanes in which one of the signals `S` differs from the reference. -/
def devWord (M : ℕ) (rd : ℕ → ℕ) (S : List ℕ) : ℕ :=
  S.foldl (fun acc j => acc ||| (rd j ^^^ bcast M (rd j))) 0

variable (N : Netlist)

/-- **One cycle of a fault check**: the inputs `U`, the masks `mi` and `mg` (see
`Cslib.Digital.Netlist.cycleT`). -/
noncomputable def obsStep (d L : ℕ) (W : Watch) (U mi mg : List ℕ) (a : Acc) : Acc :=
  let T := N.cycleT d L U a.X mi mg
  let rd := rdT N.signalCount T
  let M := 2 ^ L - 1
  let rel := relWord M rd W.rel
  let A' := a.A ||| anyWord rd W.alert
  ⟨N.nextT T, A',
    a.D ||| devWord M rd W.bnd,
    a.Z ||| (rel &&& (M ^^^ A') &&& (a.D ||| devWord M rd W.bout ||| (M ^^^ bcast M rel)))⟩

/-- **`k` cycles of a fault check** from cycle `t`, with the inputs `U t` and masks `MI t`,
`MG t` of each cycle. -/
noncomputable def runAcc (d L : ℕ) (W : Watch) (U MI MG : ℕ → List ℕ) : ℕ → ℕ → Acc → Acc
  | _, 0, a => a
  | t, k + 1, a => runAcc d L W U MI MG (t + 1) k (obsStep N d L W (U t) (MI t) (MG t) a)

/-- **A checkpoint `c` may replace the words `a`**: no lane has failed, the reference has not
raised the alert, and on the lanes that have not raised it the checkpoint has the same state and
boundary deviations; the alerted lanes are the same. -/
def accept (L : ℕ) (a c : Acc) : Bool :=
  let M := 2 ^ L - 1
  c.A == a.A && a.Z &&& M == 0 && c.Z == 0 && !a.A.testBit 0 && c.X.length == a.X.length &&
    (List.zip a.X c.X).all (fun p => (p.1 ^^^ p.2) &&& (M ^^^ a.A) == 0) &&
    (a.D ^^^ c.D) &&& (M ^^^ a.A) == 0

/-- **The last cycle of a fault check**: run it, then no lane has failed, also counting a
deviation of the boundary in this cycle, the reference has not raised the alert, and every lane
that has not raised it is at a fixed point. -/
noncomputable def finalOK (d L : ℕ) (W : Watch) (U mi mg : List ℕ) (a : Acc) : Bool :=
  let T := N.cycleT d L U a.X mi mg
  let rd := rdT N.signalCount T
  let M := 2 ^ L - 1
  let rel := relWord M rd W.rel
  let A' := a.A ||| anyWord rd W.alert
  let D' := a.D ||| devWord M rd W.bnd
  let X' := N.nextT T
  let fix := (List.zip a.X X').foldl (fun acc p => acc &&& (M ^^^ (p.1 ^^^ p.2))) M
  a.Z &&& M == 0 && rel &&& (M ^^^ A') &&& (D' ||| devWord M rd W.bout ||| (M ^^^ bcast M rel))
    &&& M == 0 && !A'.testBit 0 && (A' ||| fix) &&& M == M

/-! ### The runs of the lanes -/

/-- The flips of lane `ℓ` in each cycle. -/
def laneSched (MI MG : ℕ → List ℕ) (ℓ : ℕ) : ℕ → ℕ → Bool → Bool :=
  fun t => flipMap (N.laneFlips (MI t) (MG t) ℓ)

/-- The inputs of lane `ℓ` in each cycle. -/
def laneInputTrace (U : ℕ → List ℕ) (ℓ : ℕ) : ℕ → BitString N.inputs := fun t => laneOf (U t) ℓ

/-- **The run of lane `ℓ`**: its signals in cycle `t`, from the state of lane `ℓ` of `X₀`. -/
def laneTrace (U MI MG : ℕ → List ℕ) (X₀ : List ℕ) (ℓ t : ℕ) : List Bool :=
  N.faultyTrace (N.laneSched MI MG ℓ) (N.laneInputTrace U ℓ) (laneOf X₀ ℓ) t

/-- The release in a cycle's signals. -/
def relB (W : Watch) (s : List Bool) : Bool := W.rel.all fun p => s.getD p.1 false == p.2

/-- The alert in a cycle's signals. -/
def alertB (W : Watch) (s : List Bool) : Bool := W.alert.any fun j => s.getD j false

/-- Signals of `S` differ between two cycles' signals. -/
def devB (S : List ℕ) (s s₀ : List Bool) : Bool := S.any fun j => s.getD j false != s₀.getD j false

/-- **A lane passes**: whenever it releases with no alert up to then, the reference releases too,
the boundary agreed in every earlier cycle and the release-cycle boundary agrees. -/
def Passes (W : Watch) (tr tr₀ : ℕ → List Bool) : Prop :=
  ∀ t, relB W (tr t) = true → (∀ t' ≤ t, alertB W (tr t') = false) →
    relB W (tr₀ t) = true ∧ (∀ t' < t, devB W.bnd (tr t') (tr₀ t') = false) ∧
      devB W.bout (tr t) (tr₀ t) = false

/-! ### Bits of the words -/

section Bits

variable {L ℓ : ℕ}

theorem testBit_bcast (hℓ : ℓ < L) (v : ℕ) : (bcast (2 ^ L - 1) v).testBit ℓ = v.testBit 0 := by
  unfold bcast
  cases v.testBit 0 <;> simp [Nat.testBit_two_pow_sub_one, hℓ]

theorem testBit_relWord (hℓ : ℓ < L) (rd : ℕ → ℕ) (R : List (ℕ × Bool)) :
    (relWord (2 ^ L - 1) rd R).testBit ℓ = R.all fun p => (rd p.1).testBit ℓ == p.2 := by
  unfold relWord
  suffices ∀ acc, (R.foldl (fun acc p => acc &&& cond p.2 (rd p.1) ((2 ^ L - 1) ^^^ rd p.1))
      acc).testBit ℓ = (acc.testBit ℓ && R.all fun p => (rd p.1).testBit ℓ == p.2) by
    rw [this, Nat.testBit_two_pow_sub_one, decide_eq_true hℓ, Bool.true_and]
  induction R with
  | nil => intro acc; simp
  | cons p R ih =>
    intro acc
    rw [List.foldl_cons, ih, List.all_cons, Nat.testBit_and]
    rcases p with ⟨j, b⟩
    cases b <;> simp [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hℓ, Bool.and_assoc]

theorem testBit_anyWord (rd : ℕ → ℕ) (S : List ℕ) :
    (anyWord rd S).testBit ℓ = S.any fun j => (rd j).testBit ℓ := by
  unfold anyWord
  suffices ∀ acc, (S.foldl (fun acc j => acc ||| rd j) acc).testBit ℓ =
      (acc.testBit ℓ || S.any fun j => (rd j).testBit ℓ) by simp [this]
  induction S with
  | nil => intro acc; simp
  | cons j S ih => intro acc; rw [List.foldl_cons, ih, List.any_cons, Nat.testBit_or, Bool.or_assoc]

theorem testBit_devWord (hℓ : ℓ < L) (rd : ℕ → ℕ) (S : List ℕ) :
    (devWord (2 ^ L - 1) rd S).testBit ℓ = S.any fun j => (rd j).testBit ℓ != (rd j).testBit 0 := by
  unfold devWord
  suffices ∀ acc, (S.foldl (fun acc j => acc ||| (rd j ^^^ bcast (2 ^ L - 1) (rd j))) acc).testBit ℓ
      = (acc.testBit ℓ || S.any fun j => (rd j).testBit ℓ != (rd j).testBit 0) by simp [this]
  induction S with
  | nil => intro acc; simp
  | cons j S ih =>
    intro acc
    rw [List.foldl_cons, ih, List.any_cons, Nat.testBit_or, Nat.testBit_xor, testBit_bcast hℓ,
      Bool.or_assoc]

end Bits

/-! ### Soundness -/

/-- A lane passes up to cycle `t`. -/
def PassesUpTo (W : Watch) (tr tr₀ : ℕ → List Bool) (t : ℕ) : Prop :=
  ∀ t' < t, relB W (tr t') = true → (∀ t'' ≤ t', alertB W (tr t'') = false) →
    relB W (tr₀ t') = true ∧ (∀ t'' < t', devB W.bnd (tr t'') (tr₀ t'') = false) ∧
      devB W.bout (tr t') (tr₀ t') = false

/-- **The invariant of a fault check** at the start of cycle `t`: alerted lanes have raised the
alert, the other lanes hold their run's state and boundary deviations, and lanes not marked
failed have passed so far. -/
def AccInv (L : ℕ) (W : Watch) (U MI MG : ℕ → List ℕ) (X₀ : List ℕ) (t : ℕ) (a : Acc) :
    Prop :=
  a.X.length = N.regs ∧ ∀ ℓ < L,
    (a.A.testBit ℓ = true → ∃ t' < t, alertB W (N.laneTrace U MI MG X₀ ℓ t') = true) ∧
    (a.A.testBit ℓ = false →
      (∀ t' < t, alertB W (N.laneTrace U MI MG X₀ ℓ t') = false) ∧
      laneOf a.X ℓ = N.faultyStates (N.laneSched MI MG ℓ) (N.laneInputTrace U ℓ) (laneOf X₀ ℓ) t ∧
      (a.D.testBit ℓ = true ↔ ∃ t' < t, devB W.bnd (N.laneTrace U MI MG X₀ ℓ t')
        (N.laneTrace U MI MG X₀ 0 t') = true)) ∧
    (a.Z.testBit ℓ = false →
      PassesUpTo W (N.laneTrace U MI MG X₀ ℓ) (N.laneTrace U MI MG X₀ 0) t)

section Sound

variable {N} {d L : ℕ} {W : Watch} {U MI MG : ℕ → List ℕ} {X₀ : List ℕ}

/-- The initial words: no lane has raised the alert, deviated or failed. -/
theorem accInv_zero (hX₀ : X₀.length = N.regs) : N.AccInv L W U MI MG X₀ 0 ⟨X₀, 0, 0, 0⟩ := by
  refine ⟨hX₀, fun ℓ _ => ⟨by simp, fun _ => ⟨by simp, rfl, by simp⟩, fun _ t' ht' => ?_⟩⟩
  omega

/-- The signals of a cycle in lane `ℓ`, read from the tree of the cycle, for a lane that holds
its run's state. -/
theorem testBit_rd_of_state {ℓ t : ℕ} (hℓ : ℓ < L) (hd : N.signalCount ≤ 2 ^ d)
    (hU : (U t).length = N.inputs) {X : List ℕ} (hX : X.length = N.regs)
    (hs : laneOf X ℓ = N.faultyStates (N.laneSched MI MG ℓ) (N.laneInputTrace U ℓ) (laneOf X₀ ℓ) t)
    (j : ℕ) :
    (rdT N.signalCount (N.cycleT d L (U t) X (MI t) (MG t)) j).testBit ℓ =
      (N.laneTrace U MI MG X₀ ℓ t).getD j false := by
  rw [testBit_cycleT N hℓ _ _ hU hX hd, hs]
  rfl

theorem relB_eq {ℓ : ℕ} (hℓ : ℓ < L) (rd : ℕ → ℕ) (s : List Bool)
    (hs : ∀ j, (rd j).testBit ℓ = s.getD j false) :
    (relWord (2 ^ L - 1) rd W.rel).testBit ℓ = relB W s := by
  rw [testBit_relWord hℓ, relB]
  simp only [hs]

theorem alertB_eq {ℓ : ℕ} (rd : ℕ → ℕ) (s : List Bool)
    (hs : ∀ j, (rd j).testBit ℓ = s.getD j false) :
    (anyWord rd W.alert).testBit ℓ = alertB W s := by
  rw [testBit_anyWord, alertB]
  simp only [hs]

theorem devB_eq {ℓ : ℕ} (hℓ : ℓ < L) (rd : ℕ → ℕ) (S : List ℕ) (s s₀ : List Bool)
    (hs : ∀ j, (rd j).testBit ℓ = s.getD j false) (hs₀ : ∀ j, (rd j).testBit 0 = s₀.getD j false) :
    (devWord (2 ^ L - 1) rd S).testBit ℓ = devB S s s₀ := by
  rw [testBit_devWord hℓ, devB]
  simp only [hs, hs₀]

/-- **One cycle keeps the invariant**, while the reference has not raised the alert. -/
theorem accInv_obsStep (hd : N.signalCount ≤ 2 ^ d) {t : ℕ} (hU : (U t).length = N.inputs)
    {a : Acc} (h : N.AccInv L W U MI MG X₀ t a) (h₀ : a.A.testBit 0 = false) :
    N.AccInv L W U MI MG X₀ (t + 1) (N.obsStep d L W (U t) (MI t) (MG t) a) := by
  obtain ⟨hlen, hinv⟩ := h
  set T := N.cycleT d L (U t) a.X (MI t) (MG t) with hT
  set rd := rdT N.signalCount T with hrd
  set tr := N.laneTrace U MI MG X₀ with htr
  refine ⟨by simp [obsStep], fun ℓ hℓ => ?_⟩
  have hL : 0 < L := Nat.zero_lt_of_lt hℓ
  have hs₀ : ∀ j, (rd j).testBit 0 = (tr 0 t).getD j false :=
    testBit_rd_of_state hL hd hU hlen ((hinv 0 hL).2.1 h₀).2.1
  obtain ⟨hA, hnA, hZ⟩ := hinv ℓ hℓ
  simp only [obsStep]
  rw [← hT, ← hrd]
  by_cases hAℓ : a.A.testBit ℓ = true
  · -- an alerted lane stays alerted and keeps its verdict
    obtain ⟨t', ht', hal⟩ := hA hAℓ
    have hA' : (a.A ||| anyWord rd W.alert).testBit ℓ = true := by simp [Nat.testBit_or, hAℓ]
    refine ⟨fun _ => ⟨t', by omega, hal⟩, fun hf => absurd hA' (by simp [hf]), fun hz => ?_⟩
    have hz' : a.Z.testBit ℓ = false := by
      simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hz; exact hz.1
    intro t'' ht'' hrel hna
    rcases Nat.lt_or_ge t'' t with h1 | h1
    · exact hZ hz' t'' h1 hrel hna
    · have := hna t' (by omega)
      simp only [htr] at hal
      rw [hal] at this
      exact absurd this (by simp)
  · have hAℓ : a.A.testBit ℓ = false := by simpa using hAℓ
    obtain ⟨hna, hst, hD⟩ := hnA hAℓ
    have hs : ∀ j, (rd j).testBit ℓ = (tr ℓ t).getD j false :=
      testBit_rd_of_state hℓ hd hU hlen hst
    have hrelℓ := relB_eq (W := W) hℓ rd _ hs
    have hrel₀ :
        (bcast (2 ^ L - 1) (relWord (2 ^ L - 1) rd W.rel)).testBit ℓ = relB W (tr 0 t) := by
      rw [testBit_bcast hℓ]; exact relB_eq hL rd _ hs₀
    have hal := alertB_eq (W := W) rd _ hs
    have hdev := devB_eq hℓ rd W.bnd _ _ hs hs₀
    have hdevo := devB_eq hℓ rd W.bout _ _ hs hs₀
    refine ⟨fun hA' => ?_, fun hA' => ?_, fun hz => ?_⟩
    · rw [Nat.testBit_or, hAℓ, Bool.false_or, hal] at hA'
      exact ⟨t, by omega, hA'⟩
    · rw [Nat.testBit_or, hAℓ, Bool.false_or, hal] at hA'
      refine ⟨fun t' ht' => ?_, ?_, ?_⟩
      · rcases Nat.lt_or_ge t' t with h1 | h1
        · exact hna t' h1
        · rw [show t' = t by omega]; exact hA'
      · funext i
        rw [faultyStates_succ, ← hst]
        exact testBit_nextT N hℓ _ _ hU hlen hd i
      · rw [Nat.testBit_or, hdev, Bool.or_eq_true, hD]
        constructor
        · rintro (⟨t', ht', h'⟩ | h')
          · exact ⟨t', by omega, h'⟩
          · exact ⟨t, by omega, h'⟩
        · rintro ⟨t', ht', h'⟩
          rcases Nat.lt_or_ge t' t with h1 | h1
          · exact Or.inl ⟨t', h1, h'⟩
          · exact Or.inr (by rw [show t' = t by omega] at h'; exact h')
    · simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
        decide_eq_true hℓ, Bool.or_eq_false_iff, hAℓ, Bool.false_or, hal, hrelℓ, hrel₀, hdevo] at hz
      obtain ⟨hz1, hz2⟩ := hz
      intro t' ht' hrel hnal
      rcases Nat.lt_or_ge t' t with h1 | h1
      · exact hZ hz1 t' h1 hrel hnal
      obtain rfl : t' = t := by omega
      have hnal' : alertB W (tr ℓ t') = false := hnal t' le_rfl
      rw [hrel, hnal'] at hz2
      have hD0 : a.D.testBit ℓ = false := by
        cases h : a.D.testBit ℓ <;> simp_all
      have hO : devB W.bout (tr ℓ t') (tr 0 t') = false := by
        cases h : devB W.bout (tr ℓ t') (tr 0 t') <;> simp_all
      have hR : relB W (tr 0 t') = true := by
        cases h : relB W (tr 0 t') <;> simp_all
      refine ⟨hR, fun t'' ht'' => ?_, hO⟩
      cases hdv : devB W.bnd (tr ℓ t'') (tr 0 t'')
      · rfl
      · exact absurd (hD.2 ⟨t'', ht'', hdv⟩) (by simp [hD0])

/-- The alert words only grow. -/
private theorem testBit_A_obsStep (a : Acc) (U' mi mg : List ℕ) {ℓ : ℕ}
    (h : (N.obsStep d L W U' mi mg a).A.testBit ℓ = false) : a.A.testBit ℓ = false := by
  simp only [obsStep, Nat.testBit_or, Bool.or_eq_false_iff] at h
  exact h.1

/-- **A run of cycles keeps the invariant**, if the reference has not raised the alert by its
end. -/
theorem accInv_runAcc (hd : N.signalCount ≤ 2 ^ d) (hU : ∀ t, (U t).length = N.inputs) :
    ∀ (k t : ℕ) (a : Acc), N.AccInv L W U MI MG X₀ t a →
      (N.runAcc d L W U MI MG t k a).A.testBit 0 = false →
      N.AccInv L W U MI MG X₀ (t + k) (N.runAcc d L W U MI MG t k a) := by
  intro k
  induction k with
  | zero => intro t a h _; exact h
  | succ k ih =>
    intro t a h h0
    have h1 := ih (t + 1) _ (accInv_obsStep hd (hU t) h ?_) h0
    · rw [show t + (k + 1) = t + 1 + k by omega]; exact h1
    -- the reference had not raised the alert before the last cycle either
    have : ∀ (k t : ℕ) (a : Acc), (N.runAcc d L W U MI MG t k a).A.testBit 0 = false →
        a.A.testBit 0 = false := by
      intro k
      induction k with
      | zero => intro t a h; exact h
      | succ k ih' => intro t a h; exact testBit_A_obsStep a _ _ _ (ih' (t + 1) _ h)
    exact this (k + 1) t a h0

/-- **A checkpoint keeps the invariant.** -/
theorem accInv_accept {t : ℕ} {a c : Acc} (h : N.AccInv L W U MI MG X₀ t a)
    (hc : accept L a c = true) : N.AccInv L W U MI MG X₀ t c ∧ c.A.testBit 0 = false := by
  simp only [accept, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨hA, hZ⟩, hcZ⟩, h0⟩, hlenc⟩, hXs⟩, hDs⟩ := hc
  obtain ⟨hlen, hinv⟩ := h
  refine ⟨⟨by rw [hlenc, hlen], fun ℓ hℓ => ?_⟩, by rw [hA]; exact h0⟩
  obtain ⟨h1, h2, h3⟩ := hinv ℓ hℓ
  have hzℓ : a.Z.testBit ℓ = false := by
    have := congrArg (Nat.testBit · ℓ) hZ
    simpa [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hℓ] using this
  refine ⟨by rw [hA]; exact h1, fun hcA => ?_, fun _ => h3 hzℓ⟩
  rw [hA] at hcA
  obtain ⟨g1, g2, g3⟩ := h2 hcA
  have hbit : ∀ x y : ℕ, (x ^^^ y) &&& (2 ^ L - 1 ^^^ a.A) = 0 → x.testBit ℓ = y.testBit ℓ := by
    intro x y hxy
    have := congrArg (Nat.testBit · ℓ) hxy
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true hℓ,
      hcA, Nat.zero_testBit] at this
    simpa using this
  refine ⟨g1, ?_, ?_⟩
  · rw [← g2]
    funext i
    simp only [laneOf]
    by_cases hi : i.val < a.X.length
    · have hmem : (a.X.getD i 0, c.X.getD i 0) ∈ List.zip a.X c.X := by
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by omega)]
        exact List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
      exact (hbit _ _ (hXs _ hmem)).symm
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  · rw [← g3, hbit _ _ hDs]

/-- **A segment and a checkpoint keep the invariant.** -/
theorem accInv_segment (hd : N.signalCount ≤ 2 ^ d) (hU : ∀ t, (U t).length = N.inputs)
    {t k : ℕ} {a c : Acc} (h : N.AccInv L W U MI MG X₀ t a)
    (hc : accept L (N.runAcc d L W U MI MG t k a) c = true) :
    N.AccInv L W U MI MG X₀ (t + k) c := by
  have h0 : (N.runAcc d L W U MI MG t k a).A.testBit 0 = false := by
    simp only [accept, Bool.and_eq_true, Bool.not_eq_true'] at hc
    exact hc.1.1.1.2
  exact (accInv_accept (accInv_runAcc hd hU k t a h h0) hc).1

/-- **The lanes at a fixed point**: with the invariant at the start of the last cycle `T`, the check
of that cycle, and inputs and flips that no longer change from `T` on, a lane that has not raised
the alert by cycle `T` reads its run in that cycle and keeps the signals of cycle `T` forever. -/
theorem lane_fixed_of_finalOK (hd : N.signalCount ≤ 2 ^ d) {T : ℕ}
    (hU : (U T).length = N.inputs) {a : Acc} (h : N.AccInv L W U MI MG X₀ T a)
    (hf : N.finalOK d L W (U T) (MI T) (MG T) a = true)
    (hconst : ∀ t, T ≤ t → U t = U T ∧ MI t = MI T ∧ MG t = MG T) :
    ∀ ℓ < L, (a.A ||| anyWord (rdT N.signalCount (N.cycleT d L (U T) a.X (MI T) (MG T)))
        W.alert).testBit ℓ = false →
      (∀ j, ((rdT N.signalCount (N.cycleT d L (U T) a.X (MI T) (MG T))) j).testBit ℓ =
        (N.laneTrace U MI MG X₀ ℓ T).getD j false) ∧
      ∀ t, T ≤ t → N.laneTrace U MI MG X₀ ℓ t = N.laneTrace U MI MG X₀ ℓ T := by
  obtain ⟨hlen, hinv⟩ := h
  set Tr := N.cycleT d L (U T) a.X (MI T) (MG T) with hTr
  set rd := rdT N.signalCount Tr with hrd
  set tr := N.laneTrace U MI MG X₀ with htr
  simp only [finalOK, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hf
  rw [← hTr, ← hrd] at hf
  obtain ⟨-, hfix⟩ := hf
  have hfull : ∀ {ℓ : ℕ}, ℓ < L →
      (a.A ||| anyWord rd W.alert).testBit ℓ = false → ((List.zip a.X (N.nextT Tr)).foldl
        (fun acc (p : ℕ × ℕ) => acc &&& ((2 ^ L - 1) ^^^ (p.1 ^^^ p.2))) (2 ^ L - 1)).testBit ℓ =
          true := by
    intro ℓ hℓ hA
    have := congrArg (Nat.testBit · ℓ) hfix
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_two_pow_sub_one, decide_eq_true hℓ, hA,
      Bool.false_or, Bool.and_true] at this
    exact this
  -- a lane not alerted by the last cycle holds its state and is at a fixed point
  have hlane : ∀ ℓ < L, (a.A ||| anyWord rd W.alert).testBit ℓ = false →
      (∀ j, (rd j).testBit ℓ = (tr ℓ T).getD j false) ∧ ∀ t, T ≤ t → tr ℓ t = tr ℓ T := by
    intro ℓ hℓ hA
    have hAℓ : a.A.testBit ℓ = false := by
      simp only [Nat.testBit_or, Bool.or_eq_false_iff] at hA; exact hA.1
    obtain ⟨-, hst, -⟩ := (hinv ℓ hℓ).2.1 hAℓ
    refine ⟨testBit_rd_of_state hℓ hd hU hlen hst, ?_⟩
    have hfx := hfull hℓ hA
    -- every flip-flop word agrees in lane `ℓ` with the next one
    have hagree : ∀ p ∈ List.zip a.X (N.nextT Tr), p.1.testBit ℓ = p.2.testBit ℓ := by
      have key : ∀ (ps : List (ℕ × ℕ)) (acc : ℕ), (ps.foldl
          (fun acc p => acc &&& ((2 ^ L - 1) ^^^ (p.1 ^^^ p.2))) acc).testBit ℓ = true →
          acc.testBit ℓ = true ∧ ∀ p ∈ ps, p.1.testBit ℓ = p.2.testBit ℓ := by
        intro ps
        induction ps with
        | nil => intro acc h; simpa using h
        | cons p ps ih =>
          intro acc h
          obtain ⟨h1, h2⟩ := ih _ h
          simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
            decide_eq_true hℓ, Bool.and_eq_true] at h1
          refine ⟨h1.1, fun q hq => ?_⟩
          rcases List.mem_cons.1 hq with rfl | hq
          · have := h1.2; revert this; cases q.1.testBit ℓ <;> cases q.2.testBit ℓ <;> simp
          · exact h2 q hq
      exact (key _ _ hfx).2
    have hstep : N.faultyStep (N.laneSched MI MG ℓ T) (N.laneInputTrace U ℓ T)
        (N.faultyStates (N.laneSched MI MG ℓ) (N.laneInputTrace U ℓ) (laneOf X₀ ℓ) T) =
        N.faultyStates (N.laneSched MI MG ℓ) (N.laneInputTrace U ℓ) (laneOf X₀ ℓ) T := by
      rw [← hst]
      funext i
      change N.faultyStep (flipMap (N.laneFlips (MI T) (MG T) ℓ)) (laneOf (U T) ℓ)
        (laneOf a.X ℓ) i = _
      rw [← testBit_nextT N hℓ _ _ hU hlen hd i]
      have hi : i.val < a.X.length := by rw [hlen]; exact i.isLt
      have hmem : (a.X.getD i 0, (N.nextT Tr).getD i 0) ∈ List.zip a.X (N.nextT Tr) := by
        rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ (by simp)]
        exact List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
      exact (hagree _ hmem).symm
    intro t ht
    exact N.faultyTrace_eq_of_fixed (fun t ht => by simp [laneSched, (hconst t ht).2.1,
      (hconst t ht).2.2]) (fun t ht => by simp [laneInputTrace, (hconst t ht).1]) hstep t ht
  exact hlane

/-- **The soundness of a fault check**: with the invariant at the start of the last cycle `T`, the
check of that cycle, and inputs and flips that no longer change from `T` on, every lane passes. -/
theorem passes_of_finalOK (hd : N.signalCount ≤ 2 ^ d) {T : ℕ}
    (hU : (U T).length = N.inputs) {a : Acc} (h : N.AccInv L W U MI MG X₀ T a)
    (hf : N.finalOK d L W (U T) (MI T) (MG T) a = true)
    (hconst : ∀ t, T ≤ t → U t = U T ∧ MI t = MI T ∧ MG t = MG T) :
    ∀ ℓ < L, Passes W (N.laneTrace U MI MG X₀ ℓ) (N.laneTrace U MI MG X₀ 0) := by
  have hlane := lane_fixed_of_finalOK hd hU h hf hconst
  obtain ⟨hlen, hinv⟩ := h
  set Tr := N.cycleT d L (U T) a.X (MI T) (MG T) with hTr
  set rd := rdT N.signalCount Tr with hrd
  set tr := N.laneTrace U MI MG X₀ with htr
  simp only [finalOK, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hf
  rw [← hTr, ← hrd] at hf
  obtain ⟨⟨⟨hZ, hZf⟩, hA0⟩, hfix⟩ := hf
  -- the reference holds its state in the last cycle, and is at a fixed point
  have hbit : ∀ {x : ℕ} {ℓ : ℕ}, ℓ < L → x &&& (2 ^ L - 1) = 0 → x.testBit ℓ = false := by
    intro x ℓ hℓ hx
    have := congrArg (Nat.testBit · ℓ) hx
    simpa [Nat.testBit_and, Nat.testBit_two_pow_sub_one, hℓ] using this
  intro ℓ hℓ t hrel hnal
  have hL : 0 < L := Nat.zero_lt_of_lt hℓ
  obtain ⟨hs₀, hc₀⟩ := hlane 0 hL hA0
  obtain ⟨-, hnA, hZℓ⟩ := hinv ℓ hℓ
  rcases Nat.lt_or_ge t T with h1 | h1
  · exact hZℓ (hbit hℓ hZ) t h1 hrel hnal
  -- not alerted up to `T`: the lane holds its state in the last cycle
  have hAℓ : a.A.testBit ℓ = false := by
    cases h : a.A.testBit ℓ
    · rfl
    · obtain ⟨t', ht', hal⟩ := (hinv ℓ hℓ).1 h
      rw [hnal t' (by omega)] at hal; exact absurd hal (by simp)
  obtain ⟨-, hst, hDℓ⟩ := (hinv ℓ hℓ).2.1 hAℓ
  have hsℓ := testBit_rd_of_state hℓ hd hU hlen hst
  have hA' : (a.A ||| anyWord rd W.alert).testBit ℓ = false := by
    rw [Nat.testBit_or, hAℓ, Bool.false_or, alertB_eq rd _ hsℓ]
    exact hnal T h1
  obtain ⟨-, hcℓ⟩ := hlane ℓ hℓ hA'
  have hzf := hbit hℓ hZf
  have hrelT : relB W (tr ℓ T) = true := by rw [← hcℓ t h1]; exact hrel
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true hℓ, hA', relB_eq hℓ rd _ hsℓ, testBit_bcast hℓ, relB_eq hL rd _ hs₀,
    devB_eq hℓ rd _ _ _ hsℓ hs₀] at hzf
  rw [hrelT] at hzf
  have hzf' : ((a.D.testBit ℓ = false ∧ devB W.bnd (tr ℓ T) (tr 0 T) = false) ∧
      devB W.bout (tr ℓ T) (tr 0 T) = false) ∧ relB W (tr 0 T) = true := by
    simpa using hzf
  obtain ⟨⟨⟨hD0, hB0⟩, hO0⟩, hR0⟩ := hzf'
  refine ⟨by rw [hc₀ t h1]; exact hR0, fun t' ht' => ?_, by rw [hcℓ t h1, hc₀ t h1]; exact hO0⟩
  rcases Nat.lt_or_ge t' T with h2 | h2
  · cases hdv : devB W.bnd (tr ℓ t') (tr 0 t')
    · rfl
    · exact absurd (hDℓ.2 ⟨t', h2, hdv⟩) (by simp [hD0])
  · rw [hcℓ t' h2, hc₀ t' h2]; exact hB0

/-- The last cycle's check says that the reference has not raised the alert before it. -/
theorem testBit_A_of_finalOK {U' mi mg : List ℕ} {a : Acc}
    (hf : N.finalOK d L W U' mi mg a = true) : a.A.testBit 0 = false := by
  simp only [finalOK, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hf
  have := hf.1.2
  simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
  exact this.1

/-- **The soundness of a fault check**, from the invariant at cycle `t` and the last run of `k`
cycles with the check of cycle `t + k`. -/
theorem passes_of_last (hd : N.signalCount ≤ 2 ^ d) (hU : ∀ t, (U t).length = N.inputs)
    {t k : ℕ} {a : Acc} (h : N.AccInv L W U MI MG X₀ t a)
    (hf : N.finalOK d L W (U (t + k)) (MI (t + k)) (MG (t + k))
      (N.runAcc d L W U MI MG t k a) = true)
    (hconst : ∀ t', t + k ≤ t' → U t' = U (t + k) ∧ MI t' = MI (t + k) ∧ MG t' = MG (t + k)) :
    ∀ ℓ < L, Passes W (N.laneTrace U MI MG X₀ ℓ) (N.laneTrace U MI MG X₀ 0) :=
  passes_of_finalOK hd (hU (t + k)) (accInv_runAcc hd hU k t a h (testBit_A_of_finalOK hf)) hf
    hconst

end Sound

/-! ### A client -/

/-- One input, stored by two flip-flops; the alert is the `XOR` of their outputs (signal `3`). -/
private def dup : Netlist := ⟨1, [0, 0], [(.xor, [1, 2])]⟩

/-- Released in every cycle, the alert is signal `3` and the boundary is the first copy. -/
private def dupWatch : Watch := ⟨[], [3], [1], [1]⟩

/-- Lane `1` flips the first copy in cycle `0`; lanes `0` and `2` have no fault. -/
private def dupMI (t : ℕ) : List ℕ := if t = 0 then [0, 0b010] else []

/-- **Every lane passes**: the flipped copy raises the alert in the cycle it deviates, and from
cycle `1` on every lane is at a fixed point. -/
private example : ∀ ℓ < 3, Passes dupWatch
    (dup.laneTrace (fun _ => [0b111]) dupMI (fun _ => []) [0, 0] ℓ)
    (dup.laneTrace (fun _ => [0b111]) dupMI (fun _ => []) [0, 0] 0) :=
  passes_of_last (d := 2) (t := 0) (k := 1) (by decide) (fun _ => rfl)
    (accInv_zero rfl) (by decide +kernel)
    (fun t' ht' => ⟨rfl, by simp [dupMI, show t' ≠ 0 by omega], rfl⟩)

end Cslib.Digital.Netlist
