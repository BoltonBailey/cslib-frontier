/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SharedMemory.Hierarchy.Core
import Mathlib.Data.Fintype.EquivFin

/-!
# Level `2` `TestAndSet` consensus protocol and sharp characterization

This module formalizes the explicit 3-step 2-process `TestAndSet` consensus protocol
(`testAndSetProtocol`, the concrete `test&set` instance of [Herlihy1991], §3.2, Figure 7, p. 134),
proves its wait-free consensus correctness (`solvesWaitFreeConsensus_testAndSetProtocol`,
`solvesWaitFreeConsensus_testAndSet_two`), and pairs it with the Level-2 impossibility theorem
`not_waitFreeConsensus_rmw_of_three_le` to obtain the sharp characterization
`exists_testAndSet_consensus_iff` (`Fintype.card P ≤ 2`).

## Main definitions

* `Cslib.Distributed.SharedMemory.TASRegKind`: descriptor for families combining `TestAndSet`
  objects and atomic registers.
* `Cslib.Distributed.SharedMemory.TASObjId`, `Cslib.Distributed.SharedMemory.TASState`,
  `Cslib.Distributed.SharedMemory.testAndSetProtocol`: 3-step 2-process `TestAndSet` consensus
  protocol.

## Main results

* `Cslib.Distributed.SharedMemory.TASRegKind.isCommutingOrOverwriting_toObjSpec`: every
  `TASRegKind` object is commuting-or-overwriting.
* `Cslib.Distributed.SharedMemory.solvesWaitFreeConsensus_testAndSetProtocol`,
  `Cslib.Distributed.SharedMemory.solvesWaitFreeConsensus_testAndSet_two`: 2-process `TestAndSet`
  consensus sufficiency.
* `Cslib.Distributed.SharedMemory.exists_testAndSet_consensus_iff`: `TestAndSet` + registers
  consensus solvable iff `Fintype.card P ≤ 2`.

## References

* [M. Herlihy, *Wait-Free Synchronization*][Herlihy1991]
-/

public section

namespace Cslib.Distributed.SharedMemory

universe u

/-! ### Explicit 3-step 2-process `TestAndSet` consensus protocol -/

/-- Descriptor for a shared object in a `TestAndSet`-plus-registers system: either an atomic
read/write register of type `α` initialized to `init`, or a `TestAndSet` object. -/
inductive TASRegKind : Type (u + 1) where
  /-- Atomic multi-reader multi-writer read/write register storing `α`. -/
  | reg (α : Type u) (init : α)
  /-- Single-bit `TestAndSet` object initialized to `false`. -/
  | tas

namespace TASRegKind

/-- Operation type of a `TASRegKind` object. -/
abbrev Op (k : TASRegKind.{u}) : Type u :=
  match k with
  | .reg α _ => RegOp α
  | .tas => PUnit

/-- Response type of a `TASRegKind` object. -/
abbrev Resp (k : TASRegKind.{u}) : Type u :=
  match k with
  | .reg α _ => Option α
  | .tas => ULift Bool

/-- State type of a `TASRegKind` object. -/
abbrev State (k : TASRegKind.{u}) : Type u :=
  match k with
  | .reg α _ => α
  | .tas => ULift Bool

/-- `ObjSpec` corresponding to a `TASRegKind` descriptor. -/
@[expose]
def toObjSpec (k : TASRegKind.{u}) : ObjSpec k.Op k.Resp k.State :=
  match k with
  | .reg _ init => registerObj init
  | .tas =>
    { init := ULift.up false
      step := fun _ s => (ULift.up true, s) }

/-- Every `TASRegKind` object (atomic read/write register or `TestAndSet`) is
commuting-or-overwriting. -/
theorem isCommutingOrOverwriting_toObjSpec (k : TASRegKind.{u}) :
    IsCommutingOrOverwriting k.toObjSpec := by
  cases k with
  | reg _ init => exact isCommutingOrOverwriting_registerObj init
  | tas => exact fun _ _ _ => Or.inl rfl

end TASRegKind

/-- Shared-object addresses for the 2-process `TestAndSet` consensus protocol: one atomic
read/write proposal register `propReg r` per register slot `r : R`, plus one shared `TestAndSet`
object `tas`. -/
inductive TASObjId (R : Type*) where
  /-- Proposal register indexed by `r`. -/
  | propReg (r : R)
  /-- Single `TestAndSet` object arbitrating the winning proposer. -/
  | tas
  deriving @[expose] DecidableEq

/-- `TASRegKind` assignment for `TASObjId R`: proposal registers initialized to `v₀` and one
`TestAndSet` object. -/
abbrev tasKind (R : Type*) {V : Type u} (v₀ : V) : TASObjId R → TASRegKind.{u}
  | .propReg _ => .reg V v₀
  | .tas => .tas

/-- Shared-object family for 2-process `TestAndSet` consensus: proposal registers initialized to
`v₀ : V` together with `TestAndSet`. -/
abbrev tasObjFamily (R : Type*) {V : Type u} (v₀ : V)
    (i : TASObjId R) : ObjSpec (tasKind R v₀ i).Op (tasKind R v₀ i).Resp (tasKind R v₀ i).State :=
  (tasKind R v₀ i).toObjSpec

/-- Local control state of a process in the 3-step `TestAndSet` consensus protocol:
1. `writeProp v`: write own input `v` to own proposal register;
2. `invokeTAS`: invoke `TestAndSet` to determine whether this process (`false`) or its peer
   `other p` (`true`) won;
3. `readWinner r`: read the winning process's proposal register `propReg r` and decide;
4. `done`: post-decision terminal state. -/
inductive TASState (R V : Type*) where
  /-- Step 1: write own input `v` into own proposal register. -/
  | writeProp (v : V)
  /-- Step 2: invoke `TestAndSet` to arbitrate the winner. -/
  | invokeTAS
  /-- Step 3: read proposal register `r` of the winning process and decide. -/
  | readWinner (r : R)
  /-- Post-decision local state. -/
  | done
  deriving @[expose] DecidableEq

/-- Explicit 3-step wait-free consensus protocol using one proposal register per process (`regOf`)
and one `TestAndSet` object, parameterized by a peer selector `other : P → P` (`other p` names the
unique other process when `Fintype.card P = 2`). Completely kernel-computable when `regOf` and
`other` are computable. -/
@[expose]
def testAndSetProtocol {P R : Type*} {V : Type u} (regOf : P → R) (v₀ : V) (other : P → P) :
    Protocol P (tasObjFamily R v₀) (TASState R V) V where
  init _ v := .writeProp v
  target p
    | .writeProp _ => .propReg (regOf p)
    | .invokeTAS => .tas
    | .readWinner r => .propReg r
    | .done => .tas
  op _
    | .writeProp v => .write v
    | .invokeTAS => PUnit.unit
    | .readWinner _ => .read
    | .done => PUnit.unit
  next p s resp :=
    match s, resp with
    | .writeProp _, _ => .invokeTAS
    | .invokeTAS, prev => .readWinner (if prev.down then regOf (other p) else regOf p)
    | .readWinner _, _ => .done
    | .done, _ => .done
  decideVal _ s resp :=
    match s, resp with
    | .writeProp _, _ => none
    | .invokeTAS, _ => none
    | .readWinner _, some v => some v
    | .readWinner _, none => some v₀
    | .done, _ => some v₀

private def tasStageRank {R V : Type*} : TASState R V → ℕ
  | .writeProp _ => 3
  | .invokeTAS => 2
  | .readWinner _ => 1
  | .done => 0

private def tasProcRank {R V : Type*} (ps : ProcState (TASState R V) V) : ℕ :=
  match ps.decided with
  | none => tasStageRank ps.state + 1
  | some _ => 0

private theorem waitFree_testAndSetProtocol {P R : Type*} {V : Type u}
    [Finite P] [DecidableEq P] [DecidableEq R] (regOf : P → R) (v₀ : V) (other : P → P) :
    (testAndSetProtocol regOf v₀ other).GloballyTerminating :=
  (testAndSetProtocol regOf v₀ other).waitFree_of_procRank tasProcRank fun c p hact => by
    rw [(testAndSetProtocol regOf v₀ other).step_of_active hact]
    rw [Config.Active] at hact
    simp only [Function.update_self, tasProcRank, hact]
    cases (c.proc p).state <;>
      simp only [testAndSetProtocol, tasStageRank, tasObjFamily, tasKind,
        TASRegKind.toObjSpec, registerObj] <;> omega

private structure TASInv {P R : Type*} {V : Type u} (regOf : P → R) (v₀ : V) (inp : P → V)
    (c : Config P (fun i => (tasKind R v₀ i).State) (TASState R V) V) : Prop where
  writeProp_eq : ∀ p v, (c.proc p).state = .writeProp v → v = inp p
  reg_eq : ∀ p, (∀ v, (c.proc p).state ≠ .writeProp v) → c.mem (.propReg (regOf p)) = inp p
  done_not_active : ∀ p, (c.proc p).state = .done → ¬ c.Active p
  tas_false : (c.mem .tas).down = false →
    ∀ p, (∀ r, (c.proc p).state ≠ .readWinner r) ∧
      (c.proc p).state ≠ .done ∧ (c.proc p).decided = none
  tas_true : (c.mem .tas).down = true →
    ∃ w : P,
      ((c.proc w).state = .readWinner (regOf w) ∨ (c.proc w).state = .done) ∧
      (∀ p r, (c.proc p).state = .readWinner r → r = regOf w) ∧
      (∀ p v, (c.proc p).decided = some v → v = inp w)

private theorem TASInv.of_proc_step {P R : Type*} {V : Type u} [DecidableEq P]
    {regOf : P → R} {v₀ : V} {inp : P → V}
    {c₁ : Config P (fun i => (tasKind R v₀ i).State) (TASState R V) V}
    (hinv : TASInv regOf v₀ inp c₁) (q : P)
    (mem' : ∀ i, (tasKind R v₀ i).State) (ps : ProcState (TASState R V) V)
    (hno_wp : ∀ v, ps.state ≠ .writeProp v)
    (hreg_q : mem' (.propReg (regOf q)) = inp q)
    (hmem_ne : ∀ p, p ≠ q → mem' (.propReg (regOf p)) = c₁.mem (.propReg (regOf p)))
    (hdone_q : ps.state = .done → ps.decided ≠ none)
    (htas_f : (mem' .tas).down = false →
      (c₁.mem .tas).down = false ∧
      (∀ r, ps.state ≠ .readWinner r) ∧ ps.state ≠ .done ∧ ps.decided = none)
    (htas_t : (mem' .tas).down = true →
      ∃ w : P,
        (if w = q then ps.state = .readWinner (regOf w) ∨ ps.state = .done
         else (c₁.proc w).state = .readWinner (regOf w) ∨ (c₁.proc w).state = .done) ∧
        (∀ r, ps.state = .readWinner r → r = regOf w) ∧
        (∀ v, ps.decided = some v → v = inp w) ∧
        (∀ p, p ≠ q → ∀ r, (c₁.proc p).state = .readWinner r → r = regOf w) ∧
        (∀ p, p ≠ q → ∀ v, (c₁.proc p).decided = some v → v = inp w)) :
    TASInv regOf v₀ inp { mem := mem', proc := Function.update c₁.proc q ps } where
  writeProp_eq :=
    (Function.forall_update_iff c₁.proc (fun p (s : ProcState (TASState R V) V) =>
        ∀ v, s.state = .writeProp v → v = inp p)).mpr
      ⟨fun v hv => absurd hv (hno_wp v), fun p _ => hinv.writeProp_eq p⟩
  reg_eq p hno := by
    rcases eq_or_ne p q with rfl | hpq
    · exact hreg_q
    · dsimp only
      rw [hmem_ne p hpq]
      exact hinv.reg_eq p fun v hv => hno v (by simpa only [Function.update_of_ne hpq] using hv)
  done_not_active :=
    (Function.forall_update_iff c₁.proc (fun _ (s : ProcState (TASState R V) V) =>
        s.state = .done → s.decided ≠ none)).mpr
      ⟨hdone_q, fun p _ => hinv.done_not_active p⟩
  tas_false htf :=
    let ⟨htf₁, hps_f⟩ := htas_f htf
    (Function.forall_update_iff c₁.proc (fun _ (s : ProcState (TASState R V) V) =>
        (∀ r, s.state ≠ .readWinner r) ∧ s.state ≠ .done ∧ s.decided = none)).mpr
      ⟨hps_f, fun p _ => hinv.tas_false htf₁ p⟩
  tas_true htt :=
    let ⟨w, hw_st, hps_rw, hps_dec, horw, hodec⟩ := htas_t htt
    ⟨w, by rcases eq_or_ne w q with rfl | hwq
           · simpa only [↓reduceIte, Function.update_self] using hw_st
           · simpa only [hwq, ↓reduceIte, Function.update_of_ne hwq] using hw_st,
      (Function.forall_update_iff c₁.proc (fun _ (s : ProcState (TASState R V) V) =>
          ∀ r, s.state = .readWinner r → r = regOf w)).mpr ⟨hps_rw, horw⟩,
      (Function.forall_update_iff c₁.proc (fun _ (s : ProcState (TASState R V) V) =>
          ∀ v, s.decided = some v → v = inp w)).mpr ⟨hps_dec, hodec⟩⟩

private theorem tasInv_reachable {P R : Type*} {V : Type u}
    [DecidableEq P] [DecidableEq R]
    (regOf : P → R) (hreg : Function.Injective regOf) (v₀ : V) (other : P → P)
    (hother : ∀ p q : P, p ≠ q → other p = q)
    {inp : P → V} {c : Config P (fun i => (tasKind R v₀ i).State) (TASState R V) V}
    (hr : (testAndSetProtocol regOf v₀ other).Reachable inp c) :
    TASInv regOf v₀ inp c := by
  let π := testAndSetProtocol regOf v₀ other
  refine hr.induction ?_ ?_
  · exact
      { writeProp_eq := fun _ _ hv => (TASState.writeProp.inj hv).symm
        reg_eq := fun p hno => absurd rfl (hno (inp p))
        done_not_active := fun _ hd => (nomatch hd)
        tas_false := fun _ _ => ⟨fun _ h => (nomatch h), fun h => (nomatch h), rfl⟩
        tas_true := fun htrue => Bool.noConfusion htrue }
  · intro c₁ q hinit hact_q
    have hne_tas {r : R} : TASObjId.propReg r ≠ .tas := by nofun
    cases hsq : (c₁.proc q).state with
    | writeProp vq =>
      cases hinit.writeProp_eq q vq hsq
      rw [π.step_of_active hact_q, hsq]
      dsimp only [π, testAndSetProtocol, tasObjFamily, tasKind, TASRegKind.toObjSpec, registerObj]
      refine hinit.of_proc_step q _ _ (fun _ h => (nomatch h)) (Function.update_self ..)
        (fun p hpq => Function.update_of_ne (mt TASObjId.propReg.inj (hreg.ne hpq)) ..)
        (fun h => (nomatch h))
        (fun htf => ⟨by rwa [Function.update_of_ne hne_tas.symm] at htf,
          fun _ h => (nomatch h), fun h => (nomatch h), rfl⟩)
        fun htt => ?_
      rw [Function.update_of_ne hne_tas.symm] at htt
      obtain ⟨w, hw_st, hw_rw, hw_dec⟩ := hinit.tas_true htt
      have hwq : w ≠ q := fun e => by simp [e, hsq] at hw_st
      exact ⟨w, ⟨ite_eq_right hwq ▸ hw_st, fun _ h => (nomatch h), fun _ h => (nomatch h),
        fun p _ => hw_rw p, fun p _ => hw_dec p⟩⟩
    | invokeTAS =>
      have hreg_q : c₁.mem (.propReg (regOf q)) = inp q :=
        hinit.reg_eq q fun _ hv => nomatch hsq.symm.trans hv
      rcases htas_cell : c₁.mem .tas with ⟨btas⟩
      rw [π.step_of_active hact_q, hsq]
      dsimp only [π, testAndSetProtocol, tasObjFamily, tasKind, TASRegKind.toObjSpec]
      rw [htas_cell]
      refine hinit.of_proc_step q _ _ (fun _ h => (nomatch h))
        ((Function.update_of_ne hne_tas ..).trans hreg_q)
        (fun _ _ => Function.update_of_ne hne_tas ..) (fun h => (nomatch h))
        (fun htf => by rw [Function.update_self] at htf; exact Bool.noConfusion htf) fun _ => ?_
      cases btas with
      | false =>
        have hprev_f := hinit.tas_false (congrArg ULift.down htas_cell)
        exact ⟨q, ⟨ite_eq_left rfl ▸ Or.inl rfl, fun _ h => (TASState.readWinner.inj h).symm,
          fun _ h => (nomatch h), fun p _ r h => absurd h ((hprev_f p).1 r), fun p _ _ h => by
            obtain ⟨-, -, hn⟩ := hprev_f p
            exact nomatch hn.symm.trans h⟩⟩
      | true =>
        obtain ⟨w, hw_st, hw_rw, hw_dec⟩ := hinit.tas_true (congrArg ULift.down htas_cell)
        have hwq : w ≠ q := fun e => by simp [e, hsq] at hw_st
        exact ⟨w, ⟨ite_eq_right hwq ▸ hw_st,
          fun _ h => (TASState.readWinner.inj h).symm.trans (by simp [hother q w hwq.symm]),
          fun _ h => (nomatch h), fun p _ => hw_rw p, fun p _ => hw_dec p⟩⟩
    | readWinner r =>
      have htas_true_eq : (c₁.mem .tas).down = true :=
        Bool.eq_true_of_not_eq_false fun ht => (hinit.tas_false ht q).1 r hsq
      obtain ⟨w, hw_st, hw_rw, hw_dec⟩ := hinit.tas_true htas_true_eq
      cases hw_rw q r hsq
      have hmem_w : c₁.mem (.propReg (regOf w)) = inp w :=
        hinit.reg_eq w fun _ hv => by simp [hv] at hw_st
      rw [π.step_of_active hact_q, hsq]
      dsimp only [π, testAndSetProtocol, tasObjFamily, tasKind, TASRegKind.toObjSpec, registerObj]
      rw [Function.update_eq_self, hmem_w]
      refine hinit.of_proc_step q _ _ (fun _ h => (nomatch h))
        (hinit.reg_eq q fun _ hv => nomatch hsq.symm.trans hv)
        (fun _ _ => rfl) (fun _ h => (nomatch h))
        (fun htf => Bool.noConfusion (htas_true_eq.symm.trans htf)) fun _ =>
        ⟨w, ⟨by
          split_ifs
          exacts [Or.inr rfl, hw_st],
          fun _ h => (nomatch h), fun _ h => (Option.some.inj h).symm,
          fun p _ => hw_rw p, fun p _ => hw_dec p⟩⟩
    | done =>
      exact absurd hact_q (hinit.done_not_active q hsq)

/-- **Correctness of `testAndSetProtocol`:** whenever `regOf : P → R` is injective and `other p`
names the unique peer `q ≠ p` (`∀ p q, p ≠ q → other p = q`, which holds whenever
`Fintype.card P ≤ 2`), `testAndSetProtocol` solves wait-free consensus. -/
theorem solvesWaitFreeConsensus_testAndSetProtocol {P R : Type*} {V : Type u}
    [Finite P] [DecidableEq P] [DecidableEq R]
    (regOf : P → R) (hreg : Function.Injective regOf) (v₀ : V) (other : P → P)
    (hother : ∀ p q : P, p ≠ q → other p = q) :
    (testAndSetProtocol regOf v₀ other).SolvesWaitFreeConsensus := by
  let π := testAndSetProtocol regOf v₀ other
  have hwf : π.GloballyTerminating := waitFree_testAndSetProtocol regOf v₀ other
  have htas_true {inp c p v} (hr : π.Reachable inp c) (hp : (c.proc p).decided = some v) :
      ∃ w, inp w = v ∧ ∀ q u, (c.proc q).decided = some u → u = inp w := by
    have hinv := tasInv_reachable regOf hreg v₀ other hother hr
    obtain ⟨w, -, -, hw⟩ := hinv.tas_true
      (Bool.eq_true_of_not_eq_false fun ht => by
        obtain ⟨-, -, hn⟩ := hinv.tas_false ht p
        exact nomatch hn.symm.trans hp)
    exact ⟨w, (hw p v hp).symm, hw⟩
  exact ⟨hwf, fun inp c hr v₁ v₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ =>
      (htas_true hr hp₁).elim fun _ ⟨h₁, hw⟩ => h₁.symm.trans (hw p₂ v₂ hp₂).symm,
    fun inp c v hr ⟨p, hp⟩ => (htas_true hr hp).elim fun w ⟨h₁, _⟩ => ⟨w, h₁⟩⟩

private theorem exists_other_of_card_le_two {P : Type*} [Fintype P]
    (hcard : Fintype.card P ≤ 2) : ∃ other : P → P, ∀ p q : P, p ≠ q → other p = q := by
  classical
  refine ⟨fun p => if h : ∃ q : P, q ≠ p then Classical.choose h else p, fun p q hpq => ?_⟩
  have hex : ∃ r : P, r ≠ p := ⟨q, hpq.symm⟩
  simp only [hex, ↓reduceDIte]
  by_contra hrq
  have := (Finset.card_eq_three.mpr ⟨p, q, _, hpq, (Classical.choose_spec hex).symm,
    Ne.symm hrq, rfl⟩).symm.trans_le (Finset.card_le_univ _)
  omega

/-- **2-process `TestAndSet` sufficiency (`test&set` instance of [Herlihy1991], §3.2, Figure 7,
p. 134):** whenever `Fintype.card P ≤ 2`, there is a 3-step `testAndSetProtocol` solving wait-free
consensus over `P` and `V` (Theorem 3's general 2-process lower bound over arbitrary nontrivial RMW
functions is outside this module). -/
theorem solvesWaitFreeConsensus_testAndSet_two {P : Type*} {V : Type u} [Fintype P] [DecidableEq P]
    (v₀ : V) (hcard : Fintype.card P ≤ 2) :
    ∃ other : P → P, (testAndSetProtocol (id : P → P) v₀ other).SolvesWaitFreeConsensus := by
  obtain ⟨other, hother⟩ := exists_other_of_card_le_two hcard
  exact ⟨other, solvesWaitFreeConsensus_testAndSetProtocol id Function.injective_id v₀ other hother⟩

/-- **Sharp Level-2 `TestAndSet` consensus characterization ([Herlihy1991], §3.2, Figure 7 &
Theorem 4, p. 134):** wait-free binary consensus (`SolvesWaitFreeConsensus`) is solvable using
`TestAndSet` objects and atomic read/write registers if and only if `Fintype.card P ≤ 2` (solvable
for `0`, `1`, or `2` processes via `testAndSetProtocol`, and impossible for `3 ≤ Fintype.card P` by
`not_waitFreeConsensus_rmw_of_three_le`). -/
theorem exists_testAndSet_consensus_iff {P : Type*} [Fintype P] [DecidableEq P] :
    (∃ (I : Type) (_ : DecidableEq I) (kind : I → TASRegKind.{0}) (S : Type)
      (π : Protocol P (fun i => (kind i).toObjSpec) S Bool),
      π.SolvesWaitFreeConsensus) ↔ Fintype.card P ≤ 2 := by
  refine ⟨fun ⟨_, _, kind, _, π, hcons⟩ => not_lt.mp fun hgt =>
      not_waitFreeConsensus_rmw_of_three_le
        (fun i => (kind i).isCommutingOrOverwriting_toObjSpec) π hgt hcons, fun hle => ?_⟩
  obtain ⟨other, hother⟩ := exists_other_of_card_le_two hle
  exact ⟨TASObjId (Fin (Fintype.card P)), inferInstance,
    tasKind (Fin (Fintype.card P)) false, TASState (Fin (Fintype.card P)) Bool,
    testAndSetProtocol (Fintype.equivFin P) false other,
    solvesWaitFreeConsensus_testAndSetProtocol _ (Fintype.equivFin P).injective false other hother⟩

end Cslib.Distributed.SharedMemory
