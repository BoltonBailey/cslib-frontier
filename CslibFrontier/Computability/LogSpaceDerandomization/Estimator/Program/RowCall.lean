/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.CallData

/-!
# Row calls passed in registers

A procedure that answers something about a row call (`RowCallData`: a task, a budget, an
environment and a port) receives the call in two parts: small arguments, and global registers
shared by all procedures.

* The arguments are the fields of the task (`RowTaskArgs`: the roles with the preparation bit,
  the exponents, the stage, the code of the kind and the lengths of the two suffixes), the budget
  `M` and the port. Each field is one number, so that a caller computes the fields of a child task
  from those of its task by expressions of a counter program.
* The global registers (`RowCallIdx`) hold the environment, one channel per register
  (`RowCall.channelCode`, three levels of `Nat.pair`), the cursor, and the two suffix stacks, one
  register each (`RowCall.suffixCode`: base-`(m + 2)` numbers whose lowest digit is the last
  pushed symbol, so that a push and a pop are expressions).

The suffixes of a task are the top symbols of the stacks, as many as the lengths in its arguments. A
child task that drops a suffix (the factors `RowTaskData.left` and `RowTaskData.right`) gets
length zero, and a copy pushes one symbol on each stack, so the stacks are only pushed and popped.

`RowCall.ofArgs` decodes the arguments and the registers into the call. All codes are total and
invert the encodings (`RowCall.ofArgs_of_stores`).

## Main definitions

* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.RowCallIdx`: the global
  registers of a row call.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.RowTaskArgs`: the fields of a
  task without its suffixes.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.RowCall.ofArgs`: the row call
  of task arguments, a budget and a port at the global registers.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.RowCallIdx.Stores`: the global
  registers store an environment and the suffixes of a task.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.RowArgIdx.call`: the row call
  of arguments that a caller has put into registers.

## Main results

* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.RowCall.ofArgs_of_stores`: the
  call decoded from the arguments of a task at registers that store it is the call of the task;
  `RowArgIdx.call_of_stores` for arguments in registers.
* `Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment.RowCall.ofArgs_congr`: the call
  depends only on the environment and suffix registers.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

namespace RowCall

/-! ### Environments -/

/-- The code of a vector of four naturals. -/
@[expose] def vecCode (v : VecData) : ℕ :=
  Nat.pair (Nat.pair (v 0) (v 1)) (Nat.pair (v 2) (v 3))

/-- The vector of a code. -/
@[expose] def vecOfCode (n : ℕ) : VecData :=
  ![n.unpair.1.unpair.1, n.unpair.1.unpair.2, n.unpair.2.unpair.1, n.unpair.2.unpair.2]

@[simp] theorem vecOfCode_vecCode (v : VecData) : vecOfCode (vecCode v) = v := by
  funext i
  fin_cases i <;> simp [vecOfCode, vecCode]

/-- The code of a channel: the codes of its offset and frame vectors. -/
@[expose] def channelCode (c : ChannelData) : ℕ :=
  Nat.pair (vecCode c.offset) (vecCode c.frame)

/-- The channel of a code. -/
@[expose] def channelOfCode (n : ℕ) : ChannelData :=
  ⟨vecOfCode n.unpair.1, vecOfCode n.unpair.2⟩

@[simp] theorem channelOfCode_channelCode (c : ChannelData) :
    channelOfCode (channelCode c) = c := by
  simp [channelOfCode, channelCode]

/-! ### Suffix stacks -/

/-- The code of a stack of symbols at most `m`, the head lowest: the base-`(m + 2)` number
with digits `s + 1`. Pushing `s` onto the stack of code `c` gives the code
`s + 1 + (m + 2) * c` (`Nat.ofDigits_cons`). -/
@[expose] def suffixCode (m : ℕ) (l : List ℕ) : ℕ :=
  Nat.ofDigits (m + 2) (l.map (· + 1))

/-- The stack of a code: its base-`(m + 2)` digits, each lowered by one. -/
@[expose] def suffixOfCode (m n : ℕ) : List ℕ :=
  (Nat.digits (m + 2) n).map (· - 1)

theorem suffixOfCode_suffixCode {m : ℕ} {l : List ℕ} (h : ∀ s ∈ l, s ≤ m) :
    suffixOfCode m (suffixCode m l) = l := by
  rw [suffixOfCode, suffixCode, Nat.digits_ofDigits _ (by omega), List.map_map]
  · exact List.map_id'' (fun s => Nat.add_sub_cancel s 1) l
  · simp only [List.mem_map]
    rintro _ ⟨s, hs, rfl⟩
    have := h s hs
    omega
  · intro hl
    simp [List.getLast_map]

/-! ### Kinds and tasks -/

/-- The code of a kind: the constructor modulo `5`, the payload above. -/
@[expose] def kindCode {m : ℕ} : RowKind (Fin (m + 1)) → ℕ
  | .bin => 0
  | .copyBin j => 1 + 5 * j
  | .pilotCorr i => 2 + 5 * i
  | .corr i => 3 + 5 * i
  | .score i => 4 + 5 * i

/-- The kind of a code. -/
@[expose] def kindOfCode (m n : ℕ) : RowKind (Fin (m + 1)) :=
  match n % 5 with
  | 0 => .bin
  | 1 => .copyBin (Fin.ofNat (m + 1) (n / 5))
  | 2 => .pilotCorr (n / 5)
  | 3 => .corr (n / 5)
  | _ => .score (n / 5)

@[simp] theorem kindOfCode_kindCode {m : ℕ} (κ : RowKind (Fin (m + 1))) :
    kindOfCode m (kindCode κ) = κ := by
  have h5 : ∀ r i, r < 5 → (r + 5 * i) % 5 = r ∧ (r + 5 * i) / 5 = i := fun r i hr =>
    ⟨by omega, by omega⟩
  cases κ with
  | bin => rfl
  | copyBin j =>
    obtain ⟨h1, h2⟩ := h5 1 j (by omega)
    simp only [kindOfCode, kindCode, h1, h2, Fin.ofNat_val_eq_self]
  | pilotCorr i =>
    obtain ⟨h1, h2⟩ := h5 2 i (by omega)
    simp only [kindOfCode, kindCode, h1, h2]
  | corr i =>
    obtain ⟨h1, h2⟩ := h5 3 i (by omega)
    simp only [kindOfCode, kindCode, h1, h2]
  | score i =>
    obtain ⟨h1, h2⟩ := h5 4 i (by omega)
    simp only [kindOfCode, kindCode, h1, h2]

end RowCall

/-- The arguments of a row task without its suffixes, one number per field, so that a counter
program reads and changes each field by an expression: the roles with the preparation bit, the
exponents, the stage, the code of the kind (`RowCall.kindCode`) and the lengths of the two
suffixes. The fields are numbers (`RowTaskArgs ℕ`), the registers that hold them, or the
expressions that compute them. -/
structure RowTaskArgs (α : Type) where
  /-- The source role, plus three times the terminal role, plus nine times the preparation bit. -/
  roles : α
  /-- The source exponent. -/
  u : α
  /-- The terminal exponent. -/
  a : α
  /-- The usage exponent. -/
  t : α
  /-- The stage. -/
  stage : α
  /-- The code of the kind. -/
  kind : α
  /-- The length of the source suffix. -/
  sourceLength : α
  /-- The length of the terminal suffix. -/
  terminalLength : α

namespace RowTaskArgs

variable {α β : Type}

/-- Apply a function to every field, for example read the registers of the fields. -/
@[expose] def map (f : α → β) (x : RowTaskArgs α) : RowTaskArgs β :=
  ⟨f x.roles, f x.u, f x.a, f x.t, f x.stage, f x.kind, f x.sourceLength, f x.terminalLength⟩

/-- The fields in order. -/
@[expose] def toList (x : RowTaskArgs α) : List α :=
  [x.roles, x.u, x.a, x.t, x.stage, x.kind, x.sourceLength, x.terminalLength]

theorem map_congr {f f' : α → β} {x : RowTaskArgs α} (h : ∀ r ∈ x.toList, f r = f' r) :
    x.map f = x.map f' := by
  simp only [toList, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  simp only [map, h1, h2, h3, h4, h5, h6, h7, h8]

/-- The arguments of a task. -/
@[expose] def ofTask {m : ℕ} (τ : RowTaskData m) : RowTaskArgs ℕ :=
  ⟨τ.frame.source + 3 * τ.frame.terminal + 9 * τ.prep.toNat, τ.frame.u, τ.frame.a, τ.frame.t,
    τ.stage, RowCall.kindCode τ.kind, τ.frame.ss.length, τ.frame.st.length⟩

/-- The task of the arguments whose suffixes are the tops of the stacks `ss` and `st`. -/
@[expose] def task (m : ℕ) (x : RowTaskArgs ℕ) (ss st : List ℕ) : RowTaskData m :=
  ⟨⟨Fin.ofNat 3 x.roles, Fin.ofNat 3 (x.roles / 3), x.u, x.a, x.t, ss.take x.sourceLength,
      st.take x.terminalLength⟩,
    x.stage, RowCall.kindOfCode m x.kind, decide (x.roles / 9 = 1)⟩

theorem task_ofTask {m : ℕ} (τ : RowTaskData m) (ss' st' : List ℕ) :
    (ofTask τ).task m (τ.frame.ss ++ ss') (τ.frame.st ++ st') = τ := by
  obtain ⟨⟨s, t, u, a, t', ss, st⟩, stage, κ, prep⟩ := τ
  have hs := s.isLt
  have ht := t.isLt
  have hp : prep.toNat ≤ 1 := Bool.toNat_le prep
  have h1 : Fin.ofNat 3 (s + 3 * t + 9 * prep.toNat) = s := Fin.ext <| by
    simp only [Fin.val_ofNat]; omega
  have h2 : Fin.ofNat 3 ((s + 3 * t + 9 * prep.toNat) / 3) = t := Fin.ext <| by
    simp only [Fin.val_ofNat]; omega
  have h3 : decide ((s + 3 * t + 9 * prep.toNat : ℕ) / 9 = 1) = prep := by
    cases prep <;> simp <;> omega
  simp only [task, ofTask, List.take_left', RowCall.kindOfCode_kindCode, h1, h2]
  congr 1

end RowTaskArgs

/-- The global registers of a row call: the three channels of the environment, the cursor and the
two suffix stacks. -/
structure RowCallIdx where
  /-- The register of each channel of the environment. -/
  env : Fin 3 → ℕ
  /-- The cursor. -/
  cur : ℕ
  /-- The source suffix stack (`RowCall.suffixCode`). -/
  sourceStack : ℕ
  /-- The terminal suffix stack (`RowCall.suffixCode`). -/
  terminalStack : ℕ

namespace RowCallIdx

/-- The environment in the global registers. -/
@[expose] def envAt (Y : RowCallIdx) (g : List ℕ) : EnvData 3 :=
  fun j => RowCall.channelOfCode (g.getD (Y.env j) 0)

/-- The registers of the two suffix stacks. -/
@[expose] def stackRegs (Y : RowCallIdx) : List ℕ := [Y.sourceStack, Y.terminalStack]

/-- The cursor in the global registers. -/
@[expose] def curAt (Y : RowCallIdx) (g : List ℕ) : ℕ :=
  g.getD Y.cur 0

/-- The global registers store the environment `σ` and stacks whose tops are the suffixes of the
task `τ`, with symbols at most `m`. -/
@[expose] def Stores {m : ℕ} (Y : RowCallIdx) (τ : RowTaskData m) (σ : EnvData 3)
    (g : List ℕ) : Prop :=
  (∀ j, g.getD (Y.env j) 0 = RowCall.channelCode (σ j)) ∧
    ∃ ss st : List ℕ, (∀ s ∈ τ.frame.ss ++ ss, s ≤ m) ∧ (∀ s ∈ τ.frame.st ++ st, s ≤ m) ∧
      g.getD Y.sourceStack 0 = RowCall.suffixCode m (τ.frame.ss ++ ss) ∧
      g.getD Y.terminalStack 0 = RowCall.suffixCode m (τ.frame.st ++ st)

theorem envAt_of_stores {m : ℕ} {Y : RowCallIdx} {τ : RowTaskData m} {σ : EnvData 3}
    {g : List ℕ} (h : Y.Stores τ σ g) : Y.envAt g = σ :=
  funext fun j => by rw [envAt, h.1 j, RowCall.channelOfCode_channelCode]

end RowCallIdx

namespace RowCall

/-- **The row call of the arguments.** The task of the code `task` with suffixes on top of the
stacks in the registers `Y.stackRegs`, the budget `M`, the environment in the registers `Y.env`
and the port `port`. -/
@[expose] def ofArgs (m : ℕ) (Y : RowCallIdx) (task : RowTaskArgs ℕ) (M port : ℕ)
    (g : List ℕ) : RowCallData m :=
  ⟨task.task m (suffixOfCode m (g.getD Y.sourceStack 0))
    (suffixOfCode m (g.getD Y.terminalStack 0)), M, Y.envAt g, port⟩

/-- At registers that store a task and an environment, the call of the task's code is the call of
the task. -/
theorem ofArgs_of_stores {m : ℕ} {Y : RowCallIdx} {τ : RowTaskData m} {σ : EnvData 3}
    {g : List ℕ} (h : Y.Stores τ σ g) (M port : ℕ) :
    ofArgs m Y (.ofTask τ) M port g = ⟨τ, M, σ, port⟩ := by
  have he := RowCallIdx.envAt_of_stores h
  obtain ⟨-, ss, st, hss, hst, hgs, hgt⟩ := h
  simp only [ofArgs]
  rw [he, hgs, hgt, suffixOfCode_suffixCode hss, suffixOfCode_suffixCode hst,
    RowTaskArgs.task_ofTask]

/-- The call depends only on the registers of the environment and of the suffix stacks. -/
theorem ofArgs_congr {m : ℕ} {Y : RowCallIdx} {task : RowTaskArgs ℕ} {M port : ℕ}
    {g g' : List ℕ}
    (henv : ∀ j, g.getD (Y.env j) 0 = g'.getD (Y.env j) 0)
    (hsfx : ∀ r ∈ Y.stackRegs, g.getD r 0 = g'.getD r 0) :
    ofArgs m Y task M port g = ofArgs m Y task M port g' := by
  have he : Y.envAt g = Y.envAt g' := funext fun j => by rw [RowCallIdx.envAt, henv j]; rfl
  rw [ofArgs, ofArgs, hsfx _ (by simp [RowCallIdx.stackRegs]),
    hsfx _ (by simp [RowCallIdx.stackRegs]), he]

end RowCall

/-- Registers that hold the arguments of a row call: the task, the budget and the port. -/
structure RowArgIdx where
  /-- The registers of the fields of the task. -/
  task : RowTaskArgs ℕ
  /-- The budget. -/
  budget : ℕ
  /-- The port. -/
  port : ℕ

namespace RowArgIdx

/-- The row call of the arguments in the registers `A` at the global registers `Y`. -/
@[expose] def call (A : RowArgIdx) (m : ℕ) (Y : RowCallIdx) (g : List ℕ) : RowCallData m :=
  RowCall.ofArgs m Y (A.task.map fun r => g.getD r 0) (g.getD A.budget 0) (g.getD A.port 0) g

/-- The registers the call reads. -/
@[expose] def regs (A : RowArgIdx) (Y : RowCallIdx) : List ℕ :=
  A.task.toList ++ [A.budget, A.port, Y.sourceStack, Y.terminalStack, Y.env 0, Y.env 1, Y.env 2]

/-- The call depends only on the registers it reads. -/
theorem call_congr {A : RowArgIdx} {m : ℕ} {Y : RowCallIdx} {g g' : List ℕ}
    (h : ∀ r ∈ A.regs Y, g'.getD r 0 = g.getD r 0) : A.call m Y g' = A.call m Y g := by
  have ht : (A.task.map fun r => g'.getD r 0) = A.task.map fun r => g.getD r 0 :=
    RowTaskArgs.map_congr fun r hr => h r (List.mem_append_left _ hr)
  have h' : ∀ r ∈ [A.budget, A.port, Y.sourceStack, Y.terminalStack, Y.env 0, Y.env 1,
      Y.env 2], g'.getD r 0 = g.getD r 0 := fun r hr => h r (List.mem_append_right _ hr)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h'
  obtain ⟨h2, h3, h4s, h4t, h5, h6, h7⟩ := h'
  rw [call, call, ht, h2, h3]
  refine RowCall.ofArgs_congr (fun j => ?_) (fun r hr => ?_)
  rotate_left
  · simp only [RowCallIdx.stackRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h4s
    · exact h4t
  fin_cases j
  · exact h5
  · exact h6
  · exact h7

/-- **The call of stored arguments.** If the registers `A` hold the arguments of the task `τ`,
the budget `M` and the port, and the global registers store `τ` and the environment `σ`, the call
of the arguments is the call of the task. -/
theorem call_of_stores {A : RowArgIdx} {m : ℕ} {Y : RowCallIdx} {τ : RowTaskData m}
    {σ : EnvData 3} {g : List ℕ} {M port : ℕ}
    (ht : (A.task.map fun r => g.getD r 0) = .ofTask τ) (hM : g.getD A.budget 0 = M)
    (hp : g.getD A.port 0 = port) (h : Y.Stores τ σ g) : A.call m Y g = ⟨τ, M, σ, port⟩ := by
  rw [call, ht, hM, hp, RowCall.ofArgs_of_stores h]

end RowArgIdx

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
