/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.SharedMemory.Basic
public import Mathlib.Algebra.Group.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Core levels (`1`, `≤ 2` obstruction, and `∞`) of Herlihy's consensus hierarchy

Building on the bivalence and critical-configuration engine in
`CslibFrontier/Computability/Distributed/SharedMemory/Basic.lean`, this module establishes the core
levels of Herlihy's wait-free shared-memory consensus hierarchy ([Herlihy1991], §3, pp. 130–135;
see also [LouiAbuAmara1987] cited in [Herlihy1991], §3.1, p. 132):

* **Wait-freedom via per-process rank (`Protocol.waitFree_of_procRank`):** any protocol whose
  active steps strictly decrease a natural-number per-process rank is wait-free.
* **Level `1` — Atomic read/write registers ([Herlihy1991], §3.1, Theorem 2, pp. 131–133):**
  `oneProcProtocol` / `solvesWaitFreeConsensus_one`, `not_waitFreeConsensus_registers`, and the
  sharp characterization `exists_register_consensus_iff` (`Fintype.card P ≤ 1`).
* **Level `2` obstruction — Commuting-or-overwriting RMW objects ([Herlihy1991], §3.2, Theorem 4,
  p. 134):** `IsCommutingOrOverwriting` (exposed for downstream clients), proofs for `registerObj`,
  `testAndSetObj`, `swapObj`, and `fetchAndAddObj`, and the 3-process impossibility
  `not_waitFreeConsensus_rmw_of_three_le`.
* **Level `∞` — `CompareAndSwap` ([Herlihy1991], §3.2, Theorem 5 & Figures 8–9, p. 135):**
  `not_isCommutingOrOverwriting_casObj` / `not_isCommutingOrOverwriting_casObj_option` and the
  1-step `n`-process protocol `casConsensusProtocol` / `solvesWaitFreeConsensus_cas`.

## Main definitions

* `Cslib.Distributed.SharedMemory.RegOp`, `Cslib.Distributed.SharedMemory.registerObj`: atomic
  multi-reader multi-writer read/write register specification.
* `Cslib.Distributed.SharedMemory.oneProcProtocol`: 1-step consensus protocol for `|P| ≤ 1`.
* `Cslib.Distributed.SharedMemory.IsCommutingOrOverwriting`: algebraic commuting-or-overwriting
  property of a deterministic shared object.
* `Cslib.Distributed.SharedMemory.testAndSetObj`, `Cslib.Distributed.SharedMemory.swapObj`,
  `Cslib.Distributed.SharedMemory.fetchAndAddObj`: commuting-or-overwriting RMW objects.
* `Cslib.Distributed.SharedMemory.CASOp`, `Cslib.Distributed.SharedMemory.casObj`,
  `Cslib.Distributed.SharedMemory.casConsensusProtocol`: `CompareAndSwap` object and 1-step
  `n`-process wait-free consensus protocol.

## Main results

* `Cslib.Distributed.SharedMemory.Protocol.waitFree_of_procRank`: generic wait-freedom from a
  strictly decreasing per-process rank.
* `Cslib.Distributed.SharedMemory.solvesWaitFreeConsensus_one`: 1-process consensus sufficiency.
* `Cslib.Distributed.SharedMemory.not_waitFreeConsensus_registers`: 2-process impossibility for
  atomic read/write registers ([Herlihy1991], §3.1, Theorem 2).
* `Cslib.Distributed.SharedMemory.exists_register_consensus_iff`: register consensus solvable iff
  `Fintype.card P ≤ 1`.
* `Cslib.Distributed.SharedMemory.isCommutingOrOverwriting_registerObj`,
  `Cslib.Distributed.SharedMemory.isCommutingOrOverwriting_testAndSetObj`,
  `Cslib.Distributed.SharedMemory.isCommutingOrOverwriting_swapObj`,
  `Cslib.Distributed.SharedMemory.isCommutingOrOverwriting_fetchAndAddObj`: commuting-or-overwriting
  proofs for registers, `TestAndSet`, `Swap`, and `FetchAndAdd`.
* `Cslib.Distributed.SharedMemory.not_waitFreeConsensus_rmw_of_three_le`: 3-process impossibility
  for any family of commuting-or-overwriting objects ([Herlihy1991]).
* `Cslib.Distributed.SharedMemory.not_isCommutingOrOverwriting_casObj`,
  `Cslib.Distributed.SharedMemory.not_isCommutingOrOverwriting_casObj_option`: `casObj` escapes
  the commuting-or-overwriting barrier on domains of size at least `3`.
* `Cslib.Distributed.SharedMemory.solvesWaitFreeConsensus_cas`: `n`-process wait-free consensus
  from a single `CompareAndSwap` object ([Herlihy1991]).

## References

* [M. Herlihy, *Wait-Free Synchronization*][Herlihy1991]
* [M. C. Loui, H. H. Abu-Amara, *Memory Requirements for Agreement Among Unreliable Asynchronous
  Processes*][LouiAbuAmara1987]
-/

public section

namespace Cslib.Distributed.SharedMemory

/-! ### Shared helpers for critical-step analysis and bounded-step termination -/

section Helpers

variable {P I S V : Type*} {Op Resp ObjState : I → Type*}
  [DecidableEq P] [DecidableEq I]

/-- Apply a concrete active invocation by process `p` on object `i` to configuration `c`.
Factoring `Protocol.step` through free object indices `i` avoids dependent casts when comparing two
processes targeting the same object `i₁ = i₂`. -/
private def applyAt (objs : ∀ i, ObjSpec (Op i) (Resp i) (ObjState i))
    (p : P) (i : I) (op : Op i) (next : Resp i → S) (dec : Resp i → Option V)
    (c : Config P ObjState S V) : Config P ObjState S V :=
  let res := (objs i).step op (c.mem i)
  { mem := Function.update c.mem i res.1
    proc := Function.update c.proc p { state := next res.2, decided := dec res.2 } }

private theorem step_eq_applyAt {objs : ∀ i, ObjSpec (Op i) (Resp i) (ObjState i)}
    (π : Protocol P objs S V) {p : P} {c : Config P ObjState S V} (h : c.Active p) :
    π.step p c = applyAt objs p (π.target p (c.proc p).state) (π.op p (c.proc p).state)
      (π.next p (c.proc p).state) (π.decideVal p (c.proc p).state) c :=
  π.step_of_active h

/-- Eliminate a critical bivalent configuration by reducing to the same-object `applyAt` case:
when `p ≠ q` target distinct objects, `Protocol.step_comm_of_ne_target` immediately contradicts
opposite univalence via `p`'s solo run. -/
private theorem false_of_same_object_critical [Fintype P]
    {objs : ∀ i, ObjSpec (Op i) (Resp i) (ObjState i)}
    (π : Protocol P objs S Bool) (hcons : π.SolvesWaitFreeConsensus)
    (hcard : 2 ≤ Fintype.card P)
    (hsame : ∀ (cstar : Config P ObjState S Bool) (p q : P) (_hpq : p ≠ q)
      (i : I) (op_p : Op i) (next_p : Resp i → S) (dec_p : Resp i → Option Bool)
      (op_q : Op i) (next_q : Resp i → S) (dec_q : Resp i → Option Bool),
      Acc π.StepRel (applyAt objs p i op_p next_p dec_p cstar) →
      Acc π.StepRel (applyAt objs q i op_q next_q dec_q cstar) →
      π.IsUnivalent (applyAt objs p i op_p next_p dec_p cstar) false →
      π.IsUnivalent (applyAt objs q i op_q next_q dec_q cstar) true →
      π.lts.CanReach (applyAt objs p i op_p next_p dec_p cstar)
        (applyAt objs q i op_q next_q dec_q (applyAt objs p i op_p next_p dec_p cstar)) →
      π.lts.CanReach (applyAt objs q i op_q next_q dec_q cstar)
        (applyAt objs p i op_p next_p dec_p (applyAt objs q i op_q next_q dec_q cstar)) →
      False) : False := by
  obtain ⟨inp, hbiv_init⟩ := π.exists_bivalent_init hcons hcard
  obtain ⟨cstar, p, q, hreach_star, _, hall_act, hpq, hup, huq⟩ :=
    π.exists_critical_config hcons (π.reachable_initConfig inp) hbiv_init
  have ha_star : Acc π.StepRel cstar :=
    ((π.reachable_initConfig inp).trans hreach_star).acc hcons.waitFree
  have hp_act : cstar.Active p := hall_act p
  have hq_act : cstar.Active q := hall_act q
  have ha_p : Acc π.StepRel (π.step p cstar) := ha_star.inv ⟨p, hp_act, rfl⟩
  have ha_q : Acc π.StepRel (π.step q cstar) := ha_star.inv ⟨q, hq_act, rfl⟩
  have hqp : q ≠ p := hpq.symm
  by_cases htarget : π.target p (cstar.proc p).state = π.target q (cstar.proc q).state
  · have htwo {a b : P} (ha : cstar.Active a) (hb : cstar.Active b) (hba : b ≠ a) :
        π.step b (π.step a cstar) =
          applyAt objs b (π.target b (cstar.proc b).state) (π.op b (cstar.proc b).state)
            (π.next b (cstar.proc b).state) (π.decideVal b (cstar.proc b).state)
            (applyAt objs a (π.target a (cstar.proc a).state) (π.op a (cstar.proc a).state)
              (π.next a (cstar.proc a).state) (π.decideVal a (cstar.proc a).state) cstar) := by
      have hb' : (π.step a cstar).Active b := (π.active_step_of_ne hba).mpr hb
      rw [step_eq_applyAt π hb', π.step_proc_of_ne cstar hba, ← step_eq_applyAt π ha]
    have hr_pq := π.canReach_step q (π.step p cstar)
    have hr_qp := π.canReach_step p (π.step q cstar)
    rw [htwo hp_act hq_act hqp, step_eq_applyAt π hp_act] at hr_pq
    rw [htwo hq_act hp_act hpq, step_eq_applyAt π hq_act] at hr_qp
    rw [step_eq_applyAt π hp_act] at ha_p hup
    rw [step_eq_applyAt π hq_act] at ha_q huq
    generalize π.target p (cstar.proc p).state = i₁, π.op p (cstar.proc p).state = op_p,
      π.next p (cstar.proc p).state = next_p, π.decideVal p (cstar.proc p).state = dec_p,
      π.target q (cstar.proc q).state = i₂, π.op q (cstar.proc q).state = op_q,
      π.next q (cstar.proc q).state = next_q, π.decideVal q (cstar.proc q).state = dec_q
      at htarget ha_p ha_q hup huq hr_pq hr_qp
    subst htarget
    exact hsame cstar p q hpq i₁ op_p next_p dec_p op_q next_q dec_q ha_p ha_q hup huq hr_pq hr_qp
  · have hcomm := π.step_comm_of_ne_target hp_act hq_act hpq htarget
    exact Protocol.not_univalent_of_indistinguishable p ha_p ha_q hup huq
      (π.canReach_step q (π.step p cstar)) (π.canReach_step p (π.step q cstar))
      (congrArg Config.mem hcomm) (congrFun (congrArg Config.proc hcomm) p)

/-- Any protocol admitting a per-process natural-number rank `rank` that strictly decreases
whenever an active process `p` takes a step is wait-free. -/
theorem Protocol.waitFree_of_procRank [Finite P]
    {objs : ∀ i, ObjSpec (Op i) (Resp i) (ObjState i)} (π : Protocol P objs S V)
    (rank : ProcState S V → ℕ)
    (hdec : ∀ c p, c.Active p → rank ((π.step p c).proc p) < rank (c.proc p)) :
    π.GloballyTerminating := by
  let _ : Fintype P := Fintype.ofFinite P
  have hacc : ∀ s : Finset P, ∀ c,
      Acc (fun c' c => ∃ p ∈ s, c.Active p ∧ π.step p c = c') c := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun c => ⟨c, fun _ ⟨_, hp, _⟩ => (Finset.notMem_empty _ hp).elim⟩
    | @insert a s ha ihs =>
      suffices ∀ n c, rank (c.proc a) = n →
          Acc (fun c' c => ∃ p ∈ insert a s, c.Active p ∧ π.step p c = c') c from
        fun c => this (rank (c.proc a)) c rfl
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ihn =>
        intro c
        induction ihs c with
        | intro c _ ihc =>
          intro hrank
          refine ⟨c, ?_⟩
          rintro c' ⟨p, hp, hact, rfl⟩
          rcases Finset.mem_insert.mp hp with rfl | hps
          · exact ihn _ (hrank ▸ hdec c p hact) _ rfl
          · have hne : a ≠ p := fun h => ha (h ▸ hps)
            exact ihc _ ⟨p, hps, hact, rfl⟩ (by rw [π.step_proc_of_ne c hne, hrank])
  exact Protocol.GloballyTerminating.of_wellFounded ⟨fun c => by
    simpa only [Finset.mem_univ, true_and] using hacc Finset.univ c⟩

private theorem waitFree_of_decides_in_one_step [Finite P]
    {objs : ∀ i, ObjSpec (Op i) (Resp i) (ObjState i)} (π : Protocol P objs S V)
    (hdec : ∀ p s r, (π.decideVal p s r).isSome = true) : π.GloballyTerminating :=
  π.waitFree_of_procRank (fun ps => if ps.decided.isNone then 1 else 0) fun c p hact => by
    rw [π.step_of_active hact]
    rw [Config.Active] at hact
    simp only [Function.update_self, hact, Option.isNone_none, ↓reduceIte,
      Option.isNone_eq_false_iff.mpr (hdec p (c.proc p).state _), Bool.false_eq_true]
    exact Nat.zero_lt_one

end Helpers

/-! ### Level 1: Atomic read/write registers -/

/-- Operations on an atomic multi-reader multi-writer read/write register storing values of type
`α`: either `read` the current value or `write` a new value (returning no information about the
overwritten state). -/
inductive RegOp (α : Type*) where
  /-- Read the register's current value. -/
  | read
  /-- Overwrite the register with `v`. -/
  | write (v : α)
  deriving @[expose] DecidableEq

/-- Specification of an atomic multi-reader multi-writer read/write register initialized to `init`:
`read` leaves the state unchanged and returns `some s`; `write v` sets the state to `v` and returns
`none`. -/
@[expose]
def registerObj {α : Type*} (init : α) : ObjSpec (RegOp α) (Option α) α where
  init := init
  step
    | .read, s => (s, some s)
    | .write v, _ => (v, none)

/-- Trivial 1-step protocol for at most one process (`Fintype.card P ≤ 1`): each process stores its
own initial input in local state, performs one dummy invocation `op₀` on `i₀`, and decides its own
input. -/
@[expose]
def oneProcProtocol {P I V : Type*} {Op Resp ObjState : I → Type*}
    (objs : ∀ i, ObjSpec (Op i) (Resp i) (ObjState i)) (i₀ : I) (op₀ : Op i₀) :
    Protocol P objs V V where
  init _ v := v
  target _ _ := i₀
  op _ _ := op₀
  next _ s _ := s
  decideVal _ s _ := some s

/-- **1-process baseline:** when `Fintype.card P ≤ 1`, `oneProcProtocol` solves wait-free consensus
over any value type `V` and any nonempty shared-object family. -/
theorem solvesWaitFreeConsensus_one {P I V : Type*} {Op Resp ObjState : I → Type*}
    [Fintype P] [DecidableEq P] [DecidableEq I]
    (objs : ∀ i, ObjSpec (Op i) (Resp i) (ObjState i)) (i₀ : I) (op₀ : Op i₀)
    (hcard : Fintype.card P ≤ 1) :
    (oneProcProtocol (P := P) (V := V) objs i₀ op₀).SolvesWaitFreeConsensus := by
  let π := oneProcProtocol (P := P) (V := V) objs i₀ op₀
  have hsub : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp hcard
  have hwf : π.GloballyTerminating := waitFree_of_decides_in_one_step π fun _ _ _ => rfl
  let Inv (inp : P → V) (c : Config P ObjState V V) : Prop :=
    ∀ p, (c.proc p).state = inp p ∧ ∀ v, (c.proc p).decided = some v → v = inp p
  have hinv (inp c) (hr : π.Reachable inp c) : Inv inp c := by
    refine hr.induction ?_ ?_
    · exact fun _ => ⟨rfl, fun _ hv => by simp only [Protocol.initConfig, reduceCtorEq] at hv⟩
    · intro c₁ q hinit hact_q p
      rcases eq_or_ne p q with rfl | hpq
      · rw [π.step_of_active hact_q]
        simp only [π, oneProcProtocol, Function.update_self, Option.some.injEq]
        exact ⟨(hinit p).1, fun v hv => hv.symm.trans (hinit p).1⟩
      · simpa only [π.step_proc_of_ne c₁ hpq] using hinit p
  refine ⟨hwf, fun inp c hr v₁ v₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ => ?_,
    fun inp c v hr ⟨p, hp⟩ => ⟨p, ((hinv inp c hr p).2 v hp).symm⟩⟩
  rw [(hinv inp c hr p₁).2 v₁ hp₁, (hinv inp c hr p₂).2 v₂ hp₂, Subsingleton.elim p₁ p₂]

/-- **Herlihy Level-1 register impossibility ([Herlihy1991], §3.1, Theorem 2 & Figures 3–5,
pp. 131–133):** no wait-free deterministic shared-memory protocol using only atomic multi-reader
multi-writer read/write registers solves binary consensus for `2 ≤ Fintype.card P` processes. -/
theorem not_waitFreeConsensus_registers {P I S : Type*} {Val : I → Type*}
    [Fintype P] [DecidableEq P] [DecidableEq I]
    {init : ∀ i, Val i}
    (π : Protocol P (fun i => registerObj (init i)) S Bool)
    (hcard : 2 ≤ Fintype.card P) :
    ¬ π.SolvesWaitFreeConsensus := by
  intro hcons
  refine false_of_same_object_critical π hcons hcard ?_
  intro cstar p q hpq i op_p next_p dec_p op_q next_q dec_q ha_p ha_q huf hut hr_pq hr_qp
  cases op_q
  · cases op_p
    · exact Protocol.not_univalent_of_indistinguishable q ha_p ha_q huf hut hr_pq hr_qp
        (by simp only [applyAt, registerObj, Function.update_eq_self])
        (by simp only [applyAt, registerObj, Function.update_eq_self, Function.update_self,
          Function.update_of_ne hpq.symm])
    · exact Protocol.not_univalent_of_indistinguishable p ha_p ha_q huf hut (.refl _ _) hr_qp
        (by simp only [applyAt, registerObj, Function.update_eq_self])
        (by simp only [applyAt, registerObj, Function.update_self])
  · exact Protocol.not_univalent_of_indistinguishable q ha_p ha_q huf hut hr_pq (.refl _ _)
      (by cases op_p <;>
        simp only [applyAt, registerObj, Function.update_eq_self, Function.update_idem])
      (by cases op_p <;> simp only [applyAt, registerObj, Function.update_self])

/-- **Sharp Level-1 consensus characterization:** wait-free binary consensus
(`SolvesWaitFreeConsensus`) is solvable using atomic multi-reader multi-writer read/write registers
if and only if `Fintype.card P ≤ 1` (trivially solvable for `0` or `1` processes via
`oneProcProtocol`, and impossible for `2 ≤ Fintype.card P` by `not_waitFreeConsensus_registers`). -/
theorem exists_register_consensus_iff {P : Type*} [Fintype P] [DecidableEq P] :
    (∃ (I : Type) (_ : DecidableEq I) (Val : I → Type) (init : ∀ i, Val i) (S : Type)
      (π : Protocol P (fun i => registerObj (init i)) S Bool),
      π.SolvesWaitFreeConsensus) ↔ Fintype.card P ≤ 1 := by
  refine ⟨fun ⟨_, _, _, _, _, π, hcons⟩ => not_lt.mp fun hgt =>
      not_waitFreeConsensus_registers π hgt hcons, fun hle =>
    ⟨Unit, inferInstance, fun _ => Bool, fun _ => false, Bool,
      oneProcProtocol (fun _ : Unit => registerObj false) () .read,
      solvesWaitFreeConsensus_one (fun _ : Unit => registerObj false) () .read hle⟩⟩

/-! ### Level 2: Commuting-or-overwriting read-modify-write objects -/

/-- A deterministic shared object `obj` is *commuting-or-overwriting* ("interfering" in
[Herlihy1991], §3.2, p. 134) if for every pair of operations `op₁, op₂` and every object state `s`,
either `op₁` and `op₂` drive `s` to the same object state in both orders, `op₂` overwrites `op₁`'s
effect on the object state, or `op₁` overwrites `op₂`'s effect on the object state. Formulated
pointwise on `(obj.step _ _).1` for arbitrary `ObjSpec`s, this uniformly covers both
read-modify-write primitives (`testAndSetObj`, `swapObj`, `fetchAndAddObj`) and atomic read/write
registers (`registerObj`). -/
@[expose]
def IsCommutingOrOverwriting {Op Resp ObjState : Type*}
    (obj : ObjSpec Op Resp ObjState) : Prop :=
  ∀ op₁ op₂ s,
    (obj.step op₂ (obj.step op₁ s).1).1 = (obj.step op₁ (obj.step op₂ s).1).1 ∨
    (obj.step op₂ (obj.step op₁ s).1).1 = (obj.step op₂ s).1 ∨
    (obj.step op₁ (obj.step op₂ s).1).1 = (obj.step op₁ s).1

/-- Every atomic read/write register is commuting-or-overwriting. -/
theorem isCommutingOrOverwriting_registerObj {α : Type*} (init : α) :
    IsCommutingOrOverwriting (registerObj init) := by
  intro op₁ op₂ s
  cases op₁ <;> cases op₂ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl)

/-- Atomic `TestAndSet` object: starts at `false`; every invocation sets the state to `true` and
returns the previous boolean value (`false` for the unique winner, `true` for all subsequent
callers). -/
@[expose]
def testAndSetObj : ObjSpec Unit Bool Bool where
  init := false
  step _ s := (true, s)

/-- `testAndSetObj` is commuting-or-overwriting. -/
theorem isCommutingOrOverwriting_testAndSetObj :
    IsCommutingOrOverwriting testAndSetObj := fun _ _ _ => Or.inl rfl

/-- Atomic `Swap` (read-and-write / exchange) object: starts at `init`; `step v s` atomically
replaces the state with `v` and returns the previous state `s`. -/
@[expose]
def swapObj {α : Type*} (init : α) : ObjSpec α α α where
  init := init
  step v s := (v, s)

/-- `swapObj` is commuting-or-overwriting (every operation overwrites the object state). -/
theorem isCommutingOrOverwriting_swapObj {α : Type*} (init : α) :
    IsCommutingOrOverwriting (swapObj init) := fun _ _ _ => Or.inr (Or.inl rfl)

/-- Atomic `FetchAndAdd` object over an additive type `G`: starts at `init`; `step d s` atomically
updates the state to `s + d` and returns the previous state `s`. -/
@[expose]
def fetchAndAddObj {G : Type*} [Add G] (init : G) : ObjSpec G G G where
  init := init
  step d s := (s + d, s)

/-- `fetchAndAddObj` over any `AddCommSemigroup` (such as `ℕ`, `ℤ`, or `ZMod n`) is
commuting-or-overwriting because increments commute on the object state. -/
theorem isCommutingOrOverwriting_fetchAndAddObj {G : Type*} [AddCommSemigroup G] (init : G) :
    IsCommutingOrOverwriting (fetchAndAddObj init) :=
  fun d₁ d₂ s =>
    Or.inl <| (add_assoc s d₁ d₂).trans <|
      (congrArg (s + ·) (add_comm d₁ d₂)).trans (add_assoc s d₂ d₁).symm

/-- **Herlihy's Level-2 impossibility ([Herlihy1991], §3.2, Theorem 4, p. 134):** when
`3 ≤ Fintype.card P`, no wait-free deterministic shared-memory protocol over any indexed family of
commuting-or-overwriting shared objects (including any combination of atomic read/write registers,
`testAndSetObj`, `swapObj`, and `fetchAndAddObj`) solves binary consensus. -/
theorem not_waitFreeConsensus_rmw_of_three_le {P I S : Type*} {Op Resp ObjState : I → Type*}
    [Fintype P] [DecidableEq P] [DecidableEq I]
    {objs : ∀ i, ObjSpec (Op i) (Resp i) (ObjState i)}
    (hobj : ∀ i, IsCommutingOrOverwriting (objs i))
    (π : Protocol P objs S Bool)
    (hcard : 3 ≤ Fintype.card P) :
    ¬ π.SolvesWaitFreeConsensus := by
  intro hcons
  refine false_of_same_object_critical π hcons (by omega) ?_
  intro cstar p q _ i op_p next_p dec_p op_q next_q dec_q ha_p ha_q huf hut hr_pq hr_qp
  obtain ⟨w, hwp, hwq⟩ : ∃ w : P, w ≠ p ∧ w ≠ q := by
    obtain ⟨w, -, hw_notin⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := Finset.univ)
      (s := {p, q}) (Finset.card_le_two.trans_lt (by rw [Finset.card_univ]; omega))
    exact ⟨w, by simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hw_notin⟩
  rcases hobj i op_p op_q (cstar.mem i) with h | h | h
  · exact Protocol.not_univalent_of_indistinguishable w ha_p ha_q huf hut hr_pq hr_qp
      (by simp [applyAt, h]) (by simp [applyAt, hwp, hwq])
  · exact Protocol.not_univalent_of_indistinguishable w ha_p ha_q huf hut hr_pq (.refl _ _)
      (by simp [applyAt, h]) (by simp [applyAt, hwp, hwq])
  · exact Protocol.not_univalent_of_indistinguishable w ha_p ha_q huf hut (.refl _ _) hr_qp
      (by simp [applyAt, h]) (by simp [applyAt, hwp, hwq])

/-! ### Level `∞`: `CompareAndSwap` -/

/-- Operation of an atomic `CompareAndSwap` (`CAS`) object over values of type `α`: compare the
current state against `expected`, and if equal replace it with `desired`. -/
structure CASOp (α : Type*) where
  /-- Expected current value required for the update to take effect. -/
  expected : α
  /-- Desired replacement value written when the state equals `expected`. -/
  desired : α
  deriving @[expose] DecidableEq

/-- Atomic value-returning `CompareAndSwap` (`compare&swap` in [Herlihy1991]): starts at `init`;
`step ⟨expected, desired⟩ s` replaces `s` with `desired` iff `s = expected`, and returns the
previous value `s`. -/
@[expose]
def casObj {α : Type*} [DecidableEq α] (init : α) : ObjSpec (CASOp α) α α where
  init := init
  step op s := (if s = op.expected then op.desired else s, s)

/-- On any state domain containing three pairwise distinct values `a, b, c`, `casObj` is **not**
commuting-or-overwriting: from state `a`, `CAS(a, b)` and `CAS(a, c)` neither commute (`b ≠ c`)
nor overwrite one another (`b ≠ c`). -/
theorem not_isCommutingOrOverwriting_casObj {α : Type*} [DecidableEq α] (init : α)
    {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ IsCommutingOrOverwriting (casObj init) := by
  intro hco
  have h := hco ⟨a, b⟩ ⟨a, c⟩ a
  simp [casObj, hab.symm, hac.symm, hbc, hbc.symm] at h

/-- `casObj` over `Option V` (for any `[Nontrivial V]`, including `Option Bool`) is not
commuting-or-overwriting. -/
theorem not_isCommutingOrOverwriting_casObj_option {V : Type*} [DecidableEq V] [Nontrivial V] :
    ¬ IsCommutingOrOverwriting (casObj (none : Option V)) := by
  obtain ⟨v₀, v₁, hv⟩ := exists_pair_ne V
  exact not_isCommutingOrOverwriting_casObj (a := none) (b := some v₀) (c := some v₁) none
    (fun h => nomatch h) (fun h => nomatch h) (fun h => hv (Option.some.inj h))

/-- Herlihy's 1-step `n`-process wait-free consensus protocol using a single `CompareAndSwap`
object initialized to `none : Option V`: each process `p` stores its input `s = inp p` and invokes
`CAS(none, some s)`. If `CAS` returns `none`, `p` won and decides `s`; if `CAS` returns `some w`,
`p` adopts and decides the winner's value `w`. -/
@[expose]
def casConsensusProtocol (P V : Type*) [DecidableEq V] :
    Protocol P (fun _ : Unit => casObj (none : Option V)) V V where
  init _ v := v
  target _ _ := ()
  op _ s := { expected := none, desired := some s }
  next _ s _ := s
  decideVal _ s resp :=
    match resp with
    | none => some s
    | some w => some w

/-- **`n`-process `CompareAndSwap` consensus ([Herlihy1991], §3.2, Theorem 5 & Figures 8–9,
p. 135):** `casConsensusProtocol` solves wait-free consensus for **every** finite process set `P`
(`consensus number = ∞`) and every decidable value type `V`. -/
theorem solvesWaitFreeConsensus_cas {P V : Type*} [Finite P] [DecidableEq P] [DecidableEq V] :
    (casConsensusProtocol P V).SolvesWaitFreeConsensus := by
  let π := casConsensusProtocol P V
  have hwf : π.GloballyTerminating :=
    waitFree_of_decides_in_one_step π fun _ _ r => by cases r <;> rfl
  let Inv (inp : P → V) (c : Config P (fun _ : Unit => Option V) V V) : Prop :=
    (∀ p, (c.proc p).state = inp p) ∧
      (c.mem () = none → ∀ p, (c.proc p).decided = none) ∧
      ∀ w, c.mem () = some w → (∃ q, inp q = w) ∧ ∀ p v, (c.proc p).decided = some v → v = w
  have hinv (inp c) (hr : π.Reachable inp c) : Inv inp c := by
    refine hr.induction ?_ ?_
    · exact ⟨fun _ => rfl, fun _ _ => rfl,
        fun _ hw => by simp only [Protocol.initConfig, casObj, reduceCtorEq] at hw⟩
    · intro c₁ q ⟨hst, hnone, hsome⟩ hact_q
      -- Both `CAS` outcomes install some winner `w'` and let `q` decide it.
      let w' := (c₁.mem ()).getD (inp q)
      have hw_spec : (∃ r, inp r = w') ∧ ∀ p v, (c₁.proc p).decided = some v → v = w' := by
        cases hm : c₁.mem () with
        | none =>
          simpa only [w', hm, Option.getD_none] using
            ⟨⟨q, rfl⟩, fun p v hpv => nomatch (hnone hm p).symm.trans hpv⟩
        | some w₀ => simpa only [w', hm, Option.getD_some] using hsome w₀ hm
      have hstep_c : π.step q c₁ =
          { mem := Function.update c₁.mem () (some w')
            proc := Function.update c₁.proc q { state := inp q, decided := some w' } } := by
        rw [π.step_of_active hact_q]
        dsimp only [w']
        cases c₁.mem () <;>
          simp only [π, casConsensusProtocol, casObj, hst q, Option.getD, reduceCtorEq, ↓reduceIte]
      rw [hstep_c]
      refine ⟨fun p => ?_, fun hn => by simp only [Function.update_self, reduceCtorEq] at hn,
        fun w hw => ?_⟩
      · rcases eq_or_ne p q with rfl | hpq
        · simp only [Function.update_self]
        · simpa only [Function.update_of_ne hpq] using hst p
      · obtain rfl : w' = w := by simpa only [Function.update_self, Option.some.injEq] using hw
        refine ⟨hw_spec.1, fun p v hpv => ?_⟩
        rcases eq_or_ne p q with rfl | hpq
        · simpa only [Function.update_self, Option.some.injEq] using hpv.symm
        · exact hw_spec.2 p v (by simpa only [Function.update_of_ne hpq] using hpv)
  have hdec_of {inp c p v} (hr : π.Reachable inp c) (hp : (c.proc p).decided = some v) :
      c.mem () = some v ∧ ∃ q, inp q = v := by
    obtain ⟨_, hnone, hsome⟩ := hinv inp c hr
    cases hm : c.mem () with
    | none => exact nomatch (hnone hm p).symm.trans hp
    | some w =>
      obtain ⟨hq, hdec⟩ := hsome w hm
      exact (hdec p v hp).symm ▸ ⟨rfl, hq⟩
  exact ⟨hwf, fun inp c hr v₁ v₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ =>
      Option.some.inj ((hdec_of hr hp₁).1.symm.trans (hdec_of hr hp₂).1),
    fun inp c v hr ⟨p, hp⟩ => (hdec_of hr hp).2⟩

end Cslib.Distributed.SharedMemory
