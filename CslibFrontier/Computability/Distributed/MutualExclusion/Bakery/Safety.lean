/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.MutualExclusion.Bakery.Defs

/-!
# Safety, Doorway Ordering, and First-Come-First-Served for Lamport's Bakery Algorithm

This module establishes the inductive safety invariants, mutual exclusion, doorway ticket ordering,
and First-Come-First-Served (FCFS) entry property for Lamport's Bakery algorithm over safe
overlapping registers ([Lamport1974], Assertions 1–2, pp. 454–455).

## Main definitions

* `Cslib.Distributed.MutualExclusion.BakeryStepShape`: canonical case decomposition of
  `bakeryStep? s μ = some s'`.
* `Cslib.Distributed.MutualExclusion.LocalInv`: per-process register/phase consistency invariant.
* `Cslib.Distributed.MutualExclusion.doorwayScan`,
  `Cslib.Distributed.MutualExclusion.doorwayAfter`: doorway ticket-ordering invariants.

## Main results

* `Cslib.Distributed.MutualExclusion.bakery_cs_lt`: Critical-Section Ticket Ordering ([Lamport1974],
  Assertion 2, pp. 454–455).
* `Cslib.Distributed.MutualExclusion.bakery_mutualExclusion`: Mutual Exclusion ([Lamport1974],
  p. 455).
* `Cslib.Distributed.MutualExclusion.bakery_doorway_lt`: Lexicographic Doorway Ordering (variant of
  [Lamport1974], Assertion 1, p. 454).
* `Cslib.Distributed.MutualExclusion.bakery_fcfs`: First-Come-First-Served ([Lamport1974], p. 455).

## References

* [L. Lamport, *A New Solution of Dijkstra's Concurrent Programming Problem*][Lamport1974]
-/

public section

namespace Cslib.Distributed.MutualExclusion

open Cslib

/-! ### Transition case decomposition and local/global invariants -/

variable {P : Type*}

/-- Canonical case decomposition of `bakeryStep? s μ = some s'`, indexed by `μ.actor`. -/
inductive BakeryStepShape [Fintype P] [LinearOrder P] (s : BakeryState P) :
    Option P → BakeryAction P → BakeryState P → Prop where
  /-- Process `p` enters the doorway from `.remainder`. -/
  | enter (p : P) :
      s.phase p = .remainder →
      BakeryStepShape s (some p) (.enterDoorway p)
        { s with phase := Function.update s.phase p .writeChoosingTrue }
  /-- Process `p` finishes setting `choosing[p] := true`. -/
  | finishChTrue (p : P) :
      s.phase p = .writeChoosingTrue →
      BakeryStepShape s (some p) (.finishChoosingTrue p)
        { s with
          phase := Function.update s.phase p (.readMax ∅ 0)
          choosing := Function.update s.choosing p true }
  /-- Process `p` reads `number[j]` (observing `val`) during the doorway scan. -/
  | readTk (p j : P) (val : ℕ) (sc : Finset P) (ac : ℕ) :
      s.phase p = .readMax sc ac → j ∉ sc → s.SafeReadNumber j val →
      BakeryStepShape s (some p) (.readTicket p j val)
        { s with phase := Function.update s.phase p (.readMax (insert j sc) (max ac val)) }
  /-- Process `p` finishes scanning all tickets and starts writing `number[p] := ac + 1`. -/
  | beginNum (p : P) (sc : Finset P) (ac : ℕ) :
      s.phase p = .readMax sc ac → sc = Finset.univ →
      BakeryStepShape s (some p) (.beginWriteNumber p)
        { s with phase := Function.update s.phase p (.writeNumber (ac + 1)) }
  /-- Process `p` completes writing `number[p] := nt`. -/
  | finishNum (p : P) (nt : ℕ) :
      s.phase p = .writeNumber nt →
      BakeryStepShape s (some p) (.finishWriteNumber p)
        { s with
          phase := Function.update s.phase p .writeChoosingFalse
          number := Function.update s.number p nt }
  /-- Process `p` completes setting `choosing[p] := false` and enters `waitL2`. -/
  | finishChFalse (p tg : P) :
      s.phase p = .writeChoosingFalse →
      BakeryStepShape s (some p) (.finishChoosingFalse p)
        { s with
          phase := Function.update s.phase p (.waitL2 ∅ tg)
          choosing := Function.update s.choosing p false }
  /-- Process `p` spins at `L2` after reading `choosing[tg] = true`. -/
  | pollChSpin (p : P) (ch : Finset P) (tg : P) :
      s.phase p = .waitL2 ch tg → s.SafeReadChoosing tg true →
      BakeryStepShape s (some p) (.pollChoosing p true) s
  /-- Process `p` advances from `L2` to `L3` after reading `choosing[tg] = false`. -/
  | pollChPass (p : P) (ch : Finset P) (tg : P) :
      s.phase p = .waitL2 ch tg → s.SafeReadChoosing tg false →
      BakeryStepShape s (some p) (.pollChoosing p false)
        { s with phase := Function.update s.phase p (.waitL3 ch tg) }
  /-- Process `p` spins at `L3` after observing a smaller nonzero ticket at `tg`. -/
  | pollNumSpin (p : P) (val : ℕ) (ch : Finset P) (tg : P) :
      s.phase p = .waitL3 ch tg → s.SafeReadNumber tg val →
      val ≠ 0 ∧ toLex (val, tg) < s.ticket p →
      BakeryStepShape s (some p) (.pollNumber p val) s
  /-- Process `p` clears `tg` at `L3` and advances to the next unchecked target `tg'`. -/
  | pollNumNext (p : P) (val : ℕ) (ch : Finset P) (tg tg' : P) :
      s.phase p = .waitL3 ch tg → s.SafeReadNumber tg val →
      ¬ (val ≠ 0 ∧ toLex (val, tg) < s.ticket p) → tg' ∉ insert tg ch →
      BakeryStepShape s (some p) (.pollNumber p val)
        { s with phase := Function.update s.phase p (.waitL2 (insert tg ch) tg') }
  /-- Process `p` clears the final target at `L3` and enters `.cs`. -/
  | pollNumCS (p : P) (val : ℕ) (ch : Finset P) (tg : P) :
      s.phase p = .waitL3 ch tg → s.SafeReadNumber tg val →
      ¬ (val ≠ 0 ∧ toLex (val, tg) < s.ticket p) → (∀ x, x ∈ insert tg ch) →
      BakeryStepShape s (some p) (.pollNumber p val)
        { s with phase := Function.update s.phase p .cs }
  /-- Process `p` exits `.cs` into `.writeNumberZero`. -/
  | exit (p : P) :
      s.phase p = .cs →
      BakeryStepShape s (some p) (.exitCS p)
        { s with phase := Function.update s.phase p .writeNumberZero }
  /-- Process `p` finishes resetting `number[p] := 0` and returns to `.remainder`. -/
  | finishReset (p : P) :
      s.phase p = .writeNumberZero →
      BakeryStepShape s (some p) (.finishResetNumber p)
        { s with
          phase := Function.update s.phase p .remainder
          number := Function.update s.number p 0 }
  /-- Process `p` transitions into transient `.failed`. -/
  | fail (p : P) :
      BakeryStepShape s (some p) (.fail p) { s with phase := Function.update s.phase p .failed }
  /-- Process `p` recovers from `.failed` to `.remainder` with zeroed registers. -/
  | recover (p : P) :
      s.phase p = .failed →
      BakeryStepShape s (some p) (.recover p)
        { s with
          phase := Function.update s.phase p .remainder
          choosing := Function.update s.choosing p false
          number := Function.update s.number p 0 }
  /-- Stuttering transition leaving `s` unchanged. -/
  | stutter :
      BakeryStepShape s none .stutter s

private theorem bakeryStepShape_of_step [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P}
    (htr : bakeryStep? s μ = some s') : BakeryStepShape s μ.actor μ s' := by
  cases μ <;> dsimp only [bakeryStep?, BakeryAction.actor] at htr ⊢ <;>
    (try split at htr) <;> (try split_ifs at htr) <;> cases htr
  all_goals try first | (cases ‹_ = true›) | (cases Bool.eq_false_iff.mpr ‹¬ _ = true›)
  all_goals first
    | (constructor <;> grind)
    | exact .beginNum _ _ _ ‹_› ‹_›
    | exact .pollChSpin _ _ _ ‹_› ‹_›
    | exact .pollNumSpin _ _ _ _ ‹_› ‹_› ‹_›
    | exact .pollNumNext _ _ _ _ _ ‹_› ‹_› ‹_› (Finset.mem_sdiff.mp (Finset.min'_mem _ ‹_›)).2
    | exact .pollNumCS _ _ _ _ ‹_› ‹_› ‹_› fun x => by
        have := Finset.not_nonempty_iff_eq_empty.mp ‹¬ (Finset.univ \ _).Nonempty›
        grind

/-- Case decomposition of a step whose acting process is `q`. -/
theorem bakeryActorStep_of_step [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P} {q : P}
    (htr : bakeryStep? s μ = some s') (hact : μ.actor = some q) :
    BakeryStepShape s (some q) μ s' :=
  hact ▸ bakeryStepShape_of_step htr

/-- Frame rule: a transition whose actor is not `q` leaves `q`'s phase and registers unchanged. -/
theorem step_actor_frame [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P} (htr : bakeryStep? s μ = some s')
    {q : P} (hq : μ.actor ≠ some q) :
    s'.phase q = s.phase q ∧ s'.choosing q = s.choosing q ∧ s'.number q = s.number q := by
  have hsh := bakeryStepShape_of_step htr
  generalize μ.actor = oa at hsh hq
  cases hsh <;> grind

private def BakeryPhase.passedL2 (k : P) : BakeryPhase P → Prop
  | .waitL2 checked _ => k ∈ checked
  | .waitL3 checked target => k ∈ checked ∨ target = k
  | .cs => True
  | _ => False

private def BakeryPhase.passedL3 (k : P) : BakeryPhase P → Prop
  | .waitL2 checked _ | .waitL3 checked _ => k ∈ checked
  | .cs => True
  | _ => False

/-- Per-process local consistency invariant relating `phase i` to `choosing i` and `number i`. -/
@[expose]
def LocalInv (s : BakeryState P) (i : P) : Prop :=
  match s.phase i with
  | .remainder => s.choosing i = false ∧ s.number i = 0
  | .readMax _ _ => s.choosing i = true
  | .writeNumber nextTicket => s.choosing i = true ∧ 0 < nextTicket
  | .writeChoosingFalse => 0 < s.number i
  | .waitL2 checked target | .waitL3 checked target =>
      s.choosing i = false ∧ 0 < s.number i ∧ target ∉ checked
  | .cs => s.choosing i = false ∧ 0 < s.number i
  | .writeNumberZero => s.choosing i = false
  | .writeChoosingTrue | .failed => True

attribute [local grind =] BakeryPhase.passedL2 BakeryPhase.passedL3
  BakeryPhase.isWaiting BakeryPhase.isBeforeDoorwayScan
  BakeryState.inWaiting BakeryState.inCS BakeryState.inBakery BakeryState.beforeDoorwayScan
  BakeryState.isWritingNumber BakeryState.isWritingChoosing
  BakeryState.SafeReadChoosing BakeryState.SafeReadNumber BakeryState.ticket
  BakeryState.ticket_lt_iff Prod.Lex.lt_iff

/-- Under `LocalInv`, any waiting process has `choosing = false`. -/
theorem localInv_choosing_false_of_inWaiting {s : BakeryState P} {i : P}
    (hl : LocalInv s i) (hw : s.inWaiting i) : s.choosing i = false := by
  cases hph : s.phase i <;> simp only [LocalInv, hph] at hl <;> grind

/-- A process in the bakery is not mid-write on `number`. -/
theorem isWritingNumber_false_of_inBakery {s : BakeryState P} {i : P}
    (hb : s.inBakery i) : s.isWritingNumber i = false := by
  cases hph : s.phase i <;> grind

/-- A process in the waiting loop is not mid-write on `choosing`. -/
theorem isWritingChoosing_false_of_inWaiting {s : BakeryState P} {i : P}
    (hw : s.inWaiting i) : s.isWritingChoosing i = false := by
  cases hph : s.phase i <;> grind

/-- Shared doorway-scan ordering invariant: once `p` holds a stable number `n_p` while `q` scans
the doorway, any scan by `q` that includes `p` records at least `n_p`, and any ticket `q` writes
strictly exceeds `n_p`. -/
@[expose]
def doorwayScan (n_p : ℕ) (p q : P) (s : BakeryState P) : Prop :=
  (∀ scanned acc, s.phase q = .readMax scanned acc → p ∈ scanned → n_p ≤ acc) ∧
  (∀ nextTicket, s.phase q = .writeNumber nextTicket → n_p < nextTicket)

attribute [local grind =] doorwayScan

private structure BakeryInv [Fintype P] [LinearOrder P] (s : BakeryState P) : Prop where
  local_inv : ∀ i, LocalInv s i
  l2_scan : ∀ i k, i ≠ k → (s.phase i).passedL2 k → doorwayScan (s.number i) i k s
  l3_ticket : ∀ i k, i ≠ k → (s.phase i).passedL3 k →
    (s.phase k = .writeChoosingFalse ∨ s.inBakery k) → s.ticket i < s.ticket k

private theorem bakeryInv_init [Fintype P] [LinearOrder P] :
    BakeryInv (BakeryState.init P) where
  local_inv _ := by simp [LocalInv, BakeryState.init]
  l2_scan _ _ _ h := by grind [BakeryState.init]
  l3_ticket _ _ _ h := by grind [BakeryState.init]

/-- `inBakery k` depends only on `phase k`. -/
theorem inBakery_congr {s s' : BakeryState P} {k : P} (hph : s'.phase k = s.phase k) :
    s'.inBakery k ↔ s.inBakery k := by
  grind

private theorem doorwayScan_step_actor [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P} {p q : P}
    (htr : bakeryStep? s μ = some s') (hact : μ.actor = some q)
    (hp_bak : s.inBakery p) (hscan : doorwayScan (s.number p) p q s) :
    doorwayScan (s.number p) p q s' := by
  have := isWritingNumber_false_of_inBakery hp_bak
  cases bakeryActorStep_of_step htr hact with
  | readTk _ _ _ sc ac hph _ _ | beginNum _ sc ac hph _ =>
    have := hscan.1 sc ac hph
    grind
  | _ => grind

private theorem doorwayTail_step_actor [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P} {p q : P} {n_p : ℕ} {R : ℕ → Prop}
    (htr : bakeryStep? s μ = some s') (hact : μ.actor = some q)
    (hscan : doorwayScan n_p p q s)
    (hR_lt : ∀ n, n_p < n → R n)
    (hR_old : (s.phase q = .writeChoosingFalse ∨ s.inBakery q) → R (s.number q)) :
    (s'.phase q = .writeChoosingFalse ∨ s'.inBakery q) → R (s'.number q) := by
  intro hq'
  cases bakeryActorStep_of_step htr hact with
  | finishNum _ nt h1 => simpa only [Function.update_self] using hR_lt nt (hscan.2 nt h1)
  | _ => grind

private theorem bakeryInv_step [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P}
    (hinv : BakeryInv s) (htr : bakeryStep? s μ = some s') : BakeryInv s' := by
  refine ⟨fun i => ?_, fun i k hik hp2' => ?_, fun i k hik hp3' hk_in' => ?_⟩
  · by_cases hact : μ.actor = some i
    · have hl := hinv.local_inv i
      cases bakeryActorStep_of_step htr hact <;> simp_all [LocalInv]
    · obtain ⟨hph, hch, hnum⟩ := step_actor_frame htr hact
      simpa only [LocalInv, hph, hch, hnum] using hinv.local_inv i
  · by_cases hact_i : μ.actor = some i
    · have hsc := hinv.l2_scan i k hik
      cases bakeryActorStep_of_step htr hact_i with
      | pollChPass _ ch tg hph hsafe =>
        have hlt := hinv.local_inv tg
        cases htg : s.phase tg <;> simp only [LocalInv, htg] at hlt <;> grind
      | pollNumCS _ _ _ _ hph _ _ hall =>
        have := hall k
        grind
      | _ => grind
    · obtain ⟨hph_i, _, hnum_i⟩ := step_actor_frame htr hact_i
      by_cases hact_k : μ.actor = some k
      · exact hnum_i ▸ doorwayScan_step_actor htr hact_k (by cases hph : s.phase i <;> grind)
          (hinv.l2_scan i k hik (hph_i ▸ hp2'))
      · obtain ⟨hph_k, _, _⟩ := step_actor_frame htr hact_k
        have := hinv.l2_scan i k hik (hph_i ▸ hp2')
        grind
  · by_cases hact_i : μ.actor = some i
    · obtain ⟨hph_k, _, _⟩ := step_actor_frame (q := k) htr (by simp [hact_i, hik])
      have hl3 := hinv.l3_ticket i k hik
      have hlk := hinv.local_inv k
      cases bakeryActorStep_of_step htr hact_i with
      | pollNumNext _ val ch tg _ hph hsafe hpass _
      | pollNumCS _ val ch tg hph hsafe hpass _ =>
        have hkm : k ∈ insert tg ch := by grind
        rcases Finset.mem_insert.mp hkm with rfl | hmem
        · have hpos : 0 < s.number k ∧ s.isWritingNumber k = false := by
            cases hpk : s.phase k <;> simp only [LocalInv, hpk] at hlk <;> grind
          have := lt_trichotomy i k
          grind
        · exact hl3 (by grind) (by grind)
      | _ => grind
    · obtain ⟨hph_i, _, hnum_i⟩ := step_actor_frame htr hact_i
      by_cases hact_k : μ.actor = some k
      · simp only [BakeryState.ticket, hnum_i]
        exact doorwayTail_step_actor (R := fun n => toLex (s.number i, i) < toLex (n, k)) htr hact_k
          (hinv.l2_scan i k hik (by cases hph : s.phase i <;> grind))
          (fun _ hlt => Prod.Lex.left _ _ hlt) (hinv.l3_ticket i k hik (hph_i ▸ hp3')) hk_in'
      · obtain ⟨hph_k, _, hnum_k⟩ := step_actor_frame htr hact_k
        have := hinv.l3_ticket i k hik (hph_i ▸ hp3') (by grind)
        grind

private theorem BakeryState.Reachable.bakeryInv [Fintype P] [LinearOrder P] {s : BakeryState P}
    (hr : s.Reachable) : BakeryInv s :=
  hr.elim fun _ hmtr => LTS.mtrInv_of_trInv (lts := bakeryLTS P)
    (fun _ _ _ htr hi => bakeryInv_step hi htr) _ _ _ hmtr bakeryInv_init

/-- Every reachable `BakeryState` satisfies `LocalInv` at every process. -/
theorem BakeryState.Reachable.localInv [Fintype P] [LinearOrder P] {s : BakeryState P}
    (hr : s.Reachable) : ∀ i, LocalInv s i :=
  hr.bakeryInv.local_inv

/-! ### Main safety and ordering theorems -/

/-- **Critical-Section Ticket Ordering** ([Lamport1974], Assertion 2, pp. 454–455): in any
reachable state `s`, if `p` is in its critical section, `q` is in the bakery, and `p ≠ q`, then
`p`'s ticket strictly precedes `q`'s ticket lexicographically. -/
theorem bakery_cs_lt [Fintype P] [LinearOrder P] {s : BakeryState P}
    (hr : s.Reachable) {p q : P} (hcs : s.inCS p) (hbak : s.inBakery q) (hne : p ≠ q) :
    s.ticket p < s.ticket q :=
  hr.bakeryInv.l3_ticket p q hne (by grind) (Or.inr hbak)

/-- **Mutual Exclusion** ([Lamport1974], p. 455): in every reachable state of Lamport's Bakery
algorithm — even under arbitrary nondeterministic safe-register overlapping reads and mid-entry
failures or halts — at most one process is in `CriticalSection`. -/
theorem bakery_mutualExclusion [Fintype P] [LinearOrder P] {s : BakeryState P}
    (hr : s.Reachable) {p q : P} (hp : s.inCS p) (hq : s.inCS q) : p = q := by
  by_contra hne
  exact lt_asymm (bakery_cs_lt hr hp (.inr hq) hne) (bakery_cs_lt hr hq (.inr hp) (Ne.symm hne))

/-! ### Doorway ordering and First-Come-First-Served -/

/-- Full doorway ordering invariant: `q` scans at least `n_p`, and once `q` writes its ticket it
strictly exceeds `n_p`. -/
@[expose]
def doorwayAfter (n_p : ℕ) (p q : P) (s : BakeryState P) : Prop :=
  doorwayScan n_p p q s ∧ ((s.phase q = .writeChoosingFalse ∨ s.inBakery q) → n_p < s.number q)

/-- Any state where `q` has not yet begun its doorway scan satisfies `doorwayAfter`. -/
theorem doorwayAfter_of_beforeDoorwayScan {n_p : ℕ} {p q : P} {s : BakeryState P}
    (hbef : s.beforeDoorwayScan q) : doorwayAfter n_p p q s := by
  cases hph : s.phase q <;> grind [doorwayAfter]

/-- A process in the bakery keeps its `number` unchanged across any single step. -/
theorem inBakery_number_preserved [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P} {p : P}
    (htr : bakeryStep? s μ = some s') (hb : s.inBakery p) :
    s'.number p = s.number p := by
  by_cases hact : μ.actor = some p
  · cases bakeryActorStep_of_step htr hact <;> grind
  · exact (step_actor_frame htr hact).2.2

/-- `doorwayAfter` is preserved across any step from a state where `p` is in the bakery. -/
theorem doorwayAfter_step [Fintype P] [LinearOrder P]
    {s s' : BakeryState P} {μ : BakeryAction P} {p q : P}
    (htr : bakeryStep? s μ = some s') (hb : s.inBakery p)
    (hda : doorwayAfter (s.number p) p q s) :
    doorwayAfter (s'.number p) p q s' := by
  rw [inBakery_number_preserved htr hb]
  by_cases hact : μ.actor = some q
  · exact ⟨doorwayScan_step_actor htr hact hb hda.1,
      doorwayTail_step_actor htr hact hda.1 (fun _ => id) hda.2⟩
  · obtain ⟨hph_q, _, hnum_q⟩ := step_actor_frame htr hact
    simpa only [doorwayAfter, doorwayScan, hph_q, inBakery_congr hph_q, hnum_q] using hda

private theorem doorwayAfter_execution [Fintype P] [LinearOrder P]
    {s₁ s₂ : BakeryState P} {μs : List (BakeryAction P)} {sl : List (BakeryState P)}
    (hex : (bakeryLTS P).Execution s₁ μs s₂ sl)
    {p q : P} (hstay : ∀ s ∈ sl, s.inBakery p)
    (hda : doorwayAfter (s₁.number p) p q s₁) :
    doorwayAfter (s₂.number p) p q s₂ ∧ s₂.number p = s₁.number p := by
  induction hex with
  | refl => exact ⟨hda, rfl⟩
  | @stepL r s t μ μs ss htr hex' ih =>
    have hr_bak : r.inBakery p := hstay r List.mem_cons_self
    obtain ⟨hda_t, hnum_st⟩ := ih (fun x hx => hstay x (List.mem_cons_of_mem r hx))
      (doorwayAfter_step htr hr_bak hda)
    exact ⟨hda_t, hnum_st.trans (inBakery_number_preserved htr hr_bak)⟩

/-- **Doorway Ordering Lemma** (lexicographic variant of [Lamport1974], Assertion 1, p. 454): if `p`
has entered the bakery (`s₁.inBakery p`) before `q` begins its doorway ticket scan
(`s₁.beforeDoorwayScan q`, in particular when `s₁.phase q = .remainder`), and `p` remains in the
bakery throughout an execution to `s₂` where `q` is also in the bakery (`s₂.inBakery q`), then
`s₂.ticket p < s₂.ticket q`.

Whereas Assertion 1 in [Lamport1974] (p. 454) starts before `q` enters the doorway and states the
numeric ticket inequality `number[p] < number[q]`, this lemma starts before `q`'s ticket scan and
states the induced lexicographic inequality `s₂.ticket p < s₂.ticket q`. -/
theorem bakery_doorway_lt [Fintype P] [LinearOrder P]
    {s₁ s₂ : BakeryState P} {μs : List (BakeryAction P)} {sl : List (BakeryState P)}
    (hex : (bakeryLTS P).Execution s₁ μs s₂ sl)
    {p q : P} (hstay : ∀ s ∈ sl, s.inBakery p)
    (hbef : s₁.beforeDoorwayScan q) (hq_bak : s₂.inBakery q) :
    s₂.ticket p < s₂.ticket q := by
  obtain ⟨hda, _⟩ := doorwayAfter_execution hex hstay (doorwayAfter_of_beforeDoorwayScan hbef)
  exact (BakeryState.ticket_lt_iff s₂ s₂ p q).mpr (Or.inl (hda.2 (Or.inr hq_bak)))

/-- **First-Come-First-Served** ([Lamport1974], p. 455): if `p` has completed its doorway and
remains in its waiting section throughout a reachable execution starting before `q` begins its
doorway scan (`s₁.beforeDoorwayScan q`), then `q` cannot enter `CriticalSection`. -/
theorem bakery_fcfs [Fintype P] [LinearOrder P]
    {s₁ s₂ : BakeryState P} {μs : List (BakeryAction P)} {sl : List (BakeryState P)}
    (hr₁ : s₁.Reachable) (hex : (bakeryLTS P).Execution s₁ μs s₂ sl)
    {p q : P} (hwait : ∀ s ∈ sl, s.inWaiting p)
    (hbef : s₁.beforeDoorwayScan q) :
    ¬ s₂.inCS q := by
  intro hcs_q
  have hstay : ∀ s ∈ sl, s.inBakery p := fun s hs => BakeryState.inBakery_of_inWaiting (hwait s hs)
  have hlt₁ := bakery_doorway_lt hex hstay hbef (BakeryState.inBakery_of_inCS hcs_q)
  have hp_bak := hstay s₂ (hex.getLast ▸ List.getLast_mem hex.ss_ne_nil)
  exact lt_asymm hlt₁ (bakery_cs_lt (hr₁.mTr hex.to_mTr) hcs_q hp_bak
    (fun heq => lt_irrefl _ (heq ▸ hlt₁)))

end Cslib.Distributed.MutualExclusion
