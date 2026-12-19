/-
Copyright (c) 2026 Renfei Zhou, Stefan Langerman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Stefan Langerman
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Program.Assemble
public import CslibFrontier.Computability.Program.Map
public import CslibFrontier.Languages.Probabilistic.QueryCount.Support
import CslibFrontier.Tactic.SuppCases

/-!
# Randomized structured programs

The structured control flow of `Code` can interpret machine operations as probabilistic
computations. `ExecRand` describes successful executions on every path and pairs each resulting
data state with its exact instruction count. The operation interpretation returns `none` when
an operation faults and `some` computation for an operation that always returns a data state.
Deterministic successful operations can return pure computations. Sampling costs one instruction
when the flat machine implements the sampling operation as a primitive instruction.

## Main definitions

* `ExecRand`: randomized execution with exact per-path instruction counts.
* `RandomizedFlatMachine`: a flat machine's probabilistic step laws.

## Main results

* `ExecRand.unique`: two successful executions have the same computation.
* `ExecRand.map`: translate operations, tests and states while preserving every path and its cost.
* `ExecRand.runRand_assemble`: equality of the clocked flat and structured computations.

The structured semantics and assembly proof generalize those in
`CslibFrontier.Computability.WordRAM.Randomized.Structured`.
-/

public section

namespace Cslib.Program

universe u v w i

variable {I : InstructionSet.{u, v, w}}

-- The probabilistic evaluation returns none for a fault.
variable (evalRand : I.Op → I.Data → Option (ProbComp I.Data))

/-- Exact randomized execution of structured code, with every branch of the computation
terminating successfully. Each primitive operation costs one flat instruction. -/
inductive ExecRand : Code I.Op I.Test → I.Data → ProbComp (I.Data × ℕ) → Prop where
  /-- Empty code costs zero instructions. -/
  | skip {x : I.Data} : ExecRand .skip x (pure (x, 0))
  /-- An operation returns a probabilistic data state and uses one instruction. -/
  | op {o : I.Op} {x : I.Data} {m : ProbComp I.Data} (h : evalRand o x = some m) :
      ExecRand (.op o) x ((fun y => (y, 1)) <$> m)
  /-- Sequencing composes the two computations and adds their instruction counts. -/
  | seq {c₁ c₂ : Code I.Op I.Test} {x : I.Data} {m₁ : ProbComp (I.Data × ℕ)}
      {m₂ : I.Data → ProbComp (I.Data × ℕ)}
      (h₁ : ExecRand c₁ x m₁)
      (h₂ : ∀ z ∈ m₁.support, ExecRand c₂ z.1 (m₂ z.1)) :
      ExecRand (.seq c₁ c₂) x (do
        let z₁ ← m₁
        let z₂ ← m₂ z₁.1
        pure (z₂.1, z₁.2 + z₂.2))
  /-- Taking the positive branch adds `1` instruction for the branch test. -/
  | branch_pos {c : I.Test} {pos neg : Code I.Op I.Test} {x : I.Data} {m : ProbComp (I.Data × ℕ)}
      (hc : I.Holds c x) (h : ExecRand pos x m) :
      ExecRand (.branch c pos neg) x ((fun z => (z.1, z.2 + 1)) <$> m)
  /-- Taking the negative branch adds `2` instructions (branch test and jump past `pos`). -/
  | branch_neg {c : I.Test} {pos neg : Code I.Op I.Test} {x : I.Data} {m : ProbComp (I.Data × ℕ)}
      (hc : I.Rejects c x) (h : ExecRand neg x m) :
      ExecRand (.branch c pos neg) x ((fun z => (z.1, z.2 + 2)) <$> m)
  /-- Exiting a loop when the test returns false takes `2` instructions (test and exit jump). -/
  | loop_exit {c : I.Test} {body : Code I.Op I.Test} {x : I.Data} (hc : I.Rejects c x) :
      ExecRand (.loop c body) x (pure (x, 2))
  /-- Entering a loop executes `body`, jumps back to the header, and continues the loop, adding `2`
  instructions for the branch test and back-jump. -/
  | loop_iter {c : I.Test} {body : Code I.Op I.Test} {x : I.Data} {mb : ProbComp (I.Data × ℕ)}
      {ml : I.Data → ProbComp (I.Data × ℕ)}
      (hc : I.Holds c x)
      (hb : ExecRand body x mb)
      (hl : ∀ z ∈ mb.support, ExecRand (.loop c body) z.1 (ml z.1)) :
      ExecRand (.loop c body) x (do
        let z₁ ← mb
        let z₂ ← ml z₁.1
        pure (z₂.1, z₁.2 + z₂.2 + 2))
  /-- Exiting a repeat-until loop takes its successful test. -/
  | loopUntil_exit {c : I.Test} {body : Code I.Op I.Test} {x : I.Data} (hc : I.Holds c x) :
      ExecRand (.loopUntil c body) x (pure (x, 1))
  /-- A false test, body execution and back-jump continue the repeat-until loop. -/
  | loopUntil_iter {c : I.Test} {body : Code I.Op I.Test} {x : I.Data}
      {mb : ProbComp (I.Data × ℕ)} {ml : I.Data → ProbComp (I.Data × ℕ)}
      (hc : I.Rejects c x) (hb : ExecRand body x mb)
      (hl : ∀ z ∈ mb.support, ExecRand (.loopUntil c body) z.1 (ml z.1)) :
      ExecRand (.loopUntil c body) x (do
        let z₁ ← mb
        let z₂ ← ml z₁.1
        pure (z₂.1, z₁.2 + z₂.2 + 2))

/-- A supported path costs zero instructions exactly when the program assembles to an empty list. -/
theorem ExecRand.steps_eq_zero_iff {evalRand} {c : Code I.Op I.Test} {x : I.Data}
    {m : ProbComp (I.Data × ℕ)} (h : ExecRand (I := I) evalRand c x m)
    {z : I.Data × ℕ} (hz : z ∈ m.support) : z.2 = 0 ↔ c.size = 0 := by
  induction h generalizing z with
  | skip | op _ | branch_pos _ _ _ | branch_neg _ _ _
  | loop_exit _ | loop_iter _ _ _ _ _ | loopUntil_exit _ | loopUntil_iter _ _ _ _ _ =>
    supp_cases hz
    simp
  | seq _ _ ih₁ ih₂ =>
    supp_cases hz with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    simp [ih₁ hz₁, ih₂ z₁ hz₁ hz₂]

/-- A successful randomized execution uniquely determines its computation, including all
instruction counts and random queries. -/
theorem ExecRand.unique {evalRand} {c : Code I.Op I.Test} {x : I.Data}
    {m m' : ProbComp (I.Data × ℕ)} (h : ExecRand (I := I) evalRand c x m)
    (h' : ExecRand (I := I) evalRand c x m') : m = m' := by
  induction h generalizing m' with
  | skip => cases h'; rfl
  | op ho =>
    cases h' with
    | op ho' => rw [ho] at ho'; cases ho'; rfl
  | seq _ _ ih₁ ih₂ =>
    cases h' with
    | seq h₁' h₂' =>
      obtain rfl := ih₁ h₁'
      exact OracleComp.bind_congr_on_support fun z hz => by rw [ih₂ z hz (h₂' z hz)]
  | branch_pos ht _ ih | branch_neg hf _ ih =>
    cases h' <;> first
      | exact (I.rejects_not_holds _ _ ‹I.Rejects _ _› ‹I.Holds _ _›).elim
      | rw [ih ‹_›]
  | loop_exit hf | loopUntil_exit ht =>
    cases h' <;> first | rfl | exact (I.rejects_not_holds _ _ ‹I.Rejects _ _› ‹I.Holds _ _›).elim
  | loop_iter _ _ _ ihb ihl | loopUntil_iter _ _ _ ihb ihl =>
    cases h' <;>
      try exact (I.rejects_not_holds _ _ ‹I.Rejects _ _› ‹I.Holds _ _›).elim
    rename_i hl' _ hb'
    obtain rfl := ihb hb'
    exact OracleComp.bind_congr_on_support fun z hz => by rw [ihl z hz (hl' z hz)]

/-- The unique successful randomized computation, or the unchanged state at zero cost when
there is no successful execution. -/
noncomputable def codeComp (c : Code I.Op I.Test) (x : I.Data) : ProbComp (I.Data × ℕ) :=
  open Classical in
  if h : ∃ m, ExecRand evalRand c x m then h.choose else pure (x, 0)

/-- A successful execution determines the canonical computation. -/
theorem ExecRand.codeComp_eq {evalRand} {c : Code I.Op I.Test} {x : I.Data}
    {m : ProbComp (I.Data × ℕ)} (h : ExecRand evalRand c x m) : codeComp evalRand c x = m := by
  classical
  have hex : ∃ m', ExecRand evalRand c x m' := ⟨m, h⟩
  unfold codeComp
  simpa only [hex, ↓reduceDIte] using hex.choose_spec.unique h

/-- Without a successful execution, the canonical computation returns the input at zero cost. -/
theorem codeComp_eq_of_not_exists {evalRand} {c : Code I.Op I.Test} {x : I.Data}
    (h : ¬ ∃ m, ExecRand evalRand c x m) : codeComp evalRand c x = pure (x, 0) := by
  unfold codeComp
  simp only [h, ↓reduceDIte]

private theorem ExecRand.map_bind {I J : InstructionSet} {evalJ} {state : I.Data → J.Data}
    {c : Code J.Op J.Test} {m₁ : ProbComp (I.Data × ℕ)} {m₂ : I.Data → ProbComp (I.Data × ℕ)}
    (extra : ℕ) (ih : ∀ z ∈ m₁.support,
      ExecRand (I := J) evalJ c (state z.1) ((fun z : I.Data × ℕ => (state z.1, z.2)) <$> m₂ z.1)) :
    (∀ z ∈ ((fun z : I.Data × ℕ => (state z.1, z.2)) <$> m₁).support,
      ExecRand evalJ c z.1 (codeComp evalJ c z.1)) ∧
    (fun z : I.Data × ℕ => (state z.1, z.2)) <$> (do
      let z₁ ← m₁
      let z₂ ← m₂ z₁.1
      pure (z₂.1, z₁.2 + z₂.2 + extra)) = (do
      let z₁ ← (fun z : I.Data × ℕ => (state z.1, z.2)) <$> m₁
      let z₂ ← codeComp evalJ c z₁.1
      pure (z₂.1, z₁.2 + z₂.2 + extra)) := by
  constructor
  · intro z hz
    supp_cases hz with ⟨a, ha, rfl⟩
    exact (ih a ha).codeComp_eq ▸ ih a ha
  · simp only [← bind_pure_comp, bind_assoc, pure_bind]
    refine OracleComp.bind_congr_on_support fun z hz => ?_
    rw [(ih z hz).codeComp_eq]
    simp only [← bind_pure_comp, bind_assoc, pure_bind]

/-- Mapping operations, tests and states transports the entire randomized computation, preserving
its random queries and the exact instruction count of every path. -/
theorem ExecRand.map {I J : InstructionSet} {op : I.Op → J.Op} {test : I.Test → J.Test}
    {state : I.Data → J.Data} {evalI evalJ}
    (hop : ∀ o x m, evalI o x = some m → evalJ (op o) (state x) = some (state <$> m))
    (htest : ∀ t x, J.Holds (test t) (state x) ↔ I.Holds t x)
    {c : Code I.Op I.Test} {x : I.Data} {m : ProbComp (I.Data × ℕ)}
    (h : ExecRand (I := I) evalI c x m)
    (hrejects : (∀ t x, J.Holds (test t) (state x) ↔ I.Holds t x) →
        ∀ t x, I.Rejects t x → J.Rejects (test t) (state x) := by
      intro ht t x h hf
      exact h ((ht t x).1 hf)) :
    ExecRand (I := J) evalJ (c.map op test) (state x) ((fun z => (state z.1, z.2)) <$> m) := by
  induction h with
  | skip =>
    simpa only [Code.map, map_pure] using ExecRand.skip (I := J) (evalRand := evalJ) (x := _)
  | op ho =>
    simpa only [Code.map, Functor.map_map] using ExecRand.op (hop _ _ _ ho)
  | @seq _ c₂ _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨hc, he⟩ := map_bind (c := c₂.map op test) 0 ih₂
    simp only [Nat.add_zero] at he
    simpa only [Code.map, he] using ExecRand.seq ih₁ hc
  | branch_pos hc _ ih =>
    simpa only [Code.map, Functor.map_map] using
      ExecRand.branch_pos (neg := Code.map op test _) ((htest _ _).mpr hc) ih
  | branch_neg hc _ ih =>
    simpa only [Code.map, Functor.map_map] using
      ExecRand.branch_neg (pos := Code.map op test _) (hrejects htest _ _ hc) ih
  | loop_exit hc =>
    simpa only [Code.map, map_pure] using
      ExecRand.loop_exit (body := Code.map op test _) (hrejects htest _ _ hc)
  | loopUntil_exit hc =>
    simpa only [Code.map, map_pure] using
      ExecRand.loopUntil_exit (body := Code.map op test _) ((htest _ _).mpr hc)
  | loop_iter hc _ _ ihb ihl =>
    obtain ⟨hcont, he⟩ := map_bind 2 ihl
    simpa only [Code.map, he] using ExecRand.loop_iter ((htest _ _).mpr hc) ihb hcont
  | loopUntil_iter hc _ _ ihb ihl =>
    obtain ⟨hcont, he⟩ := map_bind 2 ihl
    simpa only [Code.map, he] using
      ExecRand.loopUntil_iter (hrejects htest _ _ hc) ihb hcont

namespace ExecRand

variable {evalRand : I.Op → I.Data → Option (ProbComp I.Data)} {x : I.Data}
  {m first : ProbComp (I.Data × ℕ)} {c₁ c₂ body : Code I.Op I.Test} {t : I.Test}

/-- Decompose the computation of a successful sequence into the prefix and its continuations. -/
theorem seq_inv (h : ExecRand evalRand (.seq c₁ c₂) x m) :
    ∃ (m₁ : ProbComp (I.Data × ℕ)) (m₂ : I.Data → ProbComp (I.Data × ℕ)),
      ExecRand evalRand c₁ x m₁ ∧ (∀ z ∈ m₁.support, ExecRand evalRand c₂ z.1 (m₂ z.1)) ∧
      m = (do let z₁ ← m₁; let z₂ ← m₂ z₁.1; pure (z₂.1, z₁.2 + z₂.2)) := by
  cases h with
  | seq h₁ h₂ => exact ⟨_, _, h₁, h₂, rfl⟩

/-- A successful branch executes its positive arm when the test holds. -/
theorem exists_branch_pos (h : ExecRand evalRand (.branch t c₁ c₂) x m) (ht : I.Holds t x) :
    ∃ arm, ExecRand evalRand c₁ x arm := by
  cases h with
  | branch_pos _ h => exact ⟨_, h⟩
  | branch_neg hn _ => exact (I.rejects_not_holds _ _ hn ht).elim

/-- A successful branch executes its negative arm when the test fails. -/
theorem exists_branch_neg (h : ExecRand evalRand (.branch t c₁ c₂) x m) (ht : ¬I.Holds t x) :
    ∃ arm, ExecRand evalRand c₂ x arm := by
  cases h with
  | branch_pos hp _ => contradiction
  | branch_neg _ h => exact ⟨_, h⟩

/-- When the loop test holds, the loop continues from every supported outcome of its body. -/
theorem loop_continuation (h : ExecRand evalRand (.loop t body) x m) (ht : I.Holds t x)
    (hb : ExecRand evalRand body x first) {z} (hz : z ∈ first.support) :
    ∃ next, ExecRand evalRand (.loop t body) z.1 next := by
  cases h with
  | loop_exit hn => exact (I.rejects_not_holds _ _ hn ht).elim
  | loop_iter _ hb' hl => obtain rfl := hb.unique hb'; exact ⟨_, hl z hz⟩

end ExecRand

/-- A deterministic execution gives a pure randomized computation when every successful
deterministic operation has that pure interpretation. -/
theorem Exec.execRand {evalRand} {c : Code I.Op I.Test} {x y : I.Data} {n : ℕ}
    (h : Exec I c x y n)
    (det : ∀ o a b, I.eval o a = some b → evalRand o a = some (pure b)) :
    ExecRand (I := I) evalRand c x (pure (y, n)) := by
  induction h with
  | skip => exact ExecRand.skip
  | @op o a b ho =>
    simpa only [map_pure] using ExecRand.op (I := I) (evalRand := evalRand) (det o a b ho)
  | @seq c₁ c₂ x y z m n _ _ ih₁ ih₂ =>
    simpa only [pure_bind] using ExecRand.seq ih₁ (m₂ := fun _ => pure (z, n)) fun _ hz' =>
      (OracleComp.eq_of_mem_supportWith_pure hz').symm ▸ ih₂
  | branch_pos hc _ ih =>
    simpa only [map_pure] using ExecRand.branch_pos hc ih
  | branch_neg hc _ ih =>
    simpa only [map_pure] using ExecRand.branch_neg hc ih
  | loop_exit hc => exact ExecRand.loop_exit hc
  | loopUntil_exit hc => exact ExecRand.loopUntil_exit hc
  | @loop_iter c body x y z m n hc _ _ ihb ihl =>
    simpa only [pure_bind] using ExecRand.loop_iter hc ihb (ml := fun _ => pure (z, n))
      fun _ hz' => (OracleComp.eq_of_mem_supportWith_pure hz').symm ▸ ihl
  | @loopUntil_iter c body x y z m n hc _ _ ihb ihl =>
    simpa only [pure_bind] using
      ExecRand.loopUntil_iter hc ihb (ml := fun _ => pure (z, n))
        fun _ hz' => (OracleComp.eq_of_mem_supportWith_pure hz').symm ▸ ihl

/-- A randomized interpretation of a flat machine. The running configurations use the
flat program counter and data. A machine may also have halted or faulted configurations. -/
structure RandomizedFlatMachine (F : FlatMachine.{u, v, w, i} I) where
  /-- Full configuration type, including any terminal configurations. -/
  Config : Type u
  /-- Configuration at the given instruction label and data state. -/
  running : ℕ → I.Data → Config
  /-- One probabilistic step. -/
  step : List F.Instr → Config → ProbComp Config
  /-- A successful data operation falls through with its sampled result. -/
  step_op {p : List F.Instr} {pc : ℕ} {o : I.Op} {x : I.Data} {m : ProbComp I.Data} :
    p[pc]? = some (F.op o) → evalRand o x = some m →
      step p (running pc x) = running (pc + 1) <$> m
  /-- An unconditional jump changes only the program counter. -/
  step_goto {p : List F.Instr} {pc label : ℕ} {x : I.Data} :
    p[pc]? = some (F.goto label) → step p (running pc x) = pure (running label x)
  /-- A satisfied test jumps to its target. -/
  step_jumpIf_pos {p : List F.Instr} {pc label : ℕ} {t : I.Test} {x : I.Data} :
    p[pc]? = some (F.jumpIf t label) → I.Holds t x →
      step p (running pc x) = pure (running label x)
  /-- A test that returns false falls through. -/
  step_jumpIf_neg {p : List F.Instr} {pc label : ℕ} {t : I.Test} {x : I.Data} :
    p[pc]? = some (F.jumpIf t label) → I.Rejects t x →
      step p (running pc x) = pure (running (pc + 1) x)

namespace RandomizedFlatMachine

variable {evalRand} {F : FlatMachine.{u, v, w, i} I}
  (R : RandomizedFlatMachine.{u, v, w, i} evalRand F)

/-- Run the flat program for the given instruction budget. -/
def run (p : List F.Instr) : ℕ → R.Config → ProbComp R.Config
  | 0, cfg => pure cfg
  | n + 1, cfg => R.step p cfg >>= run p n

/-- A zero budget returns the initial configuration. -/
theorem run_zero (p : List F.Instr) (cfg : R.Config) : R.run p 0 cfg = pure cfg := by
  rw [run]

/-- A positive budget takes one step and runs the remaining budget. -/
theorem run_succ (p : List F.Instr) (n : ℕ) (cfg : R.Config) :
    R.run p (n + 1) cfg = (R.step p cfg >>= R.run p n) := by
  rw [run]

variable {p : List F.Instr} {pc label k : ℕ} {x : I.Data} {t : I.Test}

private theorem runRand_step_jump (hp : p[pc]? = some (F.goto label)) :
    R.run p (k + 1) (R.running pc x) = R.run p k (R.running label x) := by
  rw [run, R.step_goto hp, pure_bind]

private theorem runRand_step_jumpIf_pos (hp : p[pc]? = some (F.jumpIf t label))
    (ht : I.Holds t x) :
    R.run p (k + 1) (R.running pc x) = R.run p k (R.running label x) := by
  rw [run, R.step_jumpIf_pos hp ht, pure_bind]

private theorem runRand_step_jumpIf_neg (hp : p[pc]? = some (F.jumpIf t label))
    (ht : I.Rejects t x) :
    R.run p (k + 1) (R.running pc x) = R.run p k (R.running (pc + 1) x) := by
  rw [run, R.step_jumpIf_neg hp ht, pure_bind]

private theorem bound_map {m : ProbComp (I.Data × ℕ)} {extra T : ℕ}
    (hT : ∀ z ∈ ((fun z => (z.1, z.2 + extra)) <$> m).support, z.2 ≤ T) :
    extra ≤ T ∧ ∀ z ∈ m.support, z.2 + extra ≤ T := by
  have hm : ∀ z ∈ m.support, z.2 + extra ≤ T := fun z hz =>
    hT (z.1, z.2 + extra) (OracleComp.mem_supportWith_map_iff.mpr ⟨z, hz, rfl⟩)
  obtain ⟨z₀, hz₀⟩ := ProbComp.support_nonempty m
  exact ⟨(Nat.le_add_left _ _).trans (hm z₀ hz₀), hm⟩

private theorem bound_seq {m₁ : ProbComp (I.Data × ℕ)} {m₂ : I.Data → ProbComp (I.Data × ℕ)}
    {extra T : ℕ} (bound : ∀ z ∈ (do
      let z₁ ← m₁
      let z₂ ← m₂ z₁.1
      pure (z₂.1, z₁.2 + z₂.2 + extra) : ProbComp (I.Data × ℕ)).support, z.2 ≤ T)
    {z₁ z₂ : I.Data × ℕ} (h₁ : z₁ ∈ m₁.support) (h₂ : z₂ ∈ (m₂ z₁.1).support) :
    z₁.2 + z₂.2 + extra ≤ T :=
  bound _ (OracleComp.mem_supportWith_bind_iff.mpr
    ⟨z₁, h₁, OracleComp.mem_supportWith_bind_iff.mpr ⟨z₂, h₂, rfl⟩⟩)

private theorem run_loop_iter {p : List F.Instr} {pc bodyPC exitPC T : ℕ} {x : I.Data}
    {body : Code I.Op I.Test} {mb : ProbComp (I.Data × ℕ)} {ml : I.Data → ProbComp (I.Data × ℕ)}
    (hstep : ∀ {k}, R.run p (k + 1) (R.running pc x) = R.run p k (R.running bodyPC x))
    (hbody : Contains p bodyPC (body.assemble F bodyPC))
    (back : p[bodyPC + body.size]? = some (F.goto pc))
    (runBody : ∀ {T}, Contains p bodyPC (body.assemble F bodyPC) →
      (∀ z ∈ mb.support, z.2 ≤ T) → R.run p T (R.running bodyPC x) = (do
        let z ← mb
        R.run p (T - z.2) (R.running (bodyPC + body.size) z.1)))
    (runRest : ∀ y ∈ mb.support, ∀ {T}, (∀ z ∈ (ml y.1).support, z.2 ≤ T) →
      R.run p T (R.running pc y.1) = (do
        let z ← ml y.1
        R.run p (T - z.2) (R.running exitPC z.1)))
    (hT : ∀ z ∈ (do
      let z₁ ← mb
      let z₂ ← ml z₁.1
      pure (z₂.1, z₁.2 + z₂.2 + 2) : ProbComp (I.Data × ℕ)).support, z.2 ≤ T) :
    R.run p T (R.running pc x) =
      ((do
        let z₁ ← mb
        let z₂ ← ml z₁.1
        pure (z₂.1, z₁.2 + z₂.2 + 2)) >>= fun z =>
          R.run p (T - z.2) (R.running exitPC z.1)) := by
  have bound := @bound_seq I mb ml 2 T hT
  obtain ⟨y₀, hy₀⟩ := ProbComp.support_nonempty mb
  obtain ⟨z₀, hz₀⟩ := ProbComp.support_nonempty (ml y₀.1)
  have := bound hy₀ hz₀
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  rw [hstep]
  simp only [bind_assoc, pure_bind]
  have room : ∀ y ∈ mb.support, y.2 + 1 ≤ k := fun y hy => by
    obtain ⟨z, hz⟩ := ProbComp.support_nonempty (ml y.1)
    have := bound hy hz
    omega
  rw [runBody hbody (fun y hy => Nat.le_of_succ_le (room y hy))]
  refine OracleComp.bind_congr_on_support fun y hy => ?_
  have := room y hy
  rw [show k - y.2 = (k - y.2 - 1) + 1 by omega, runRand_step_jump R back]
  have hRest : ∀ z ∈ (ml y.1).support, z.2 ≤ k - y.2 - 1 := fun z hz => by
    have := bound hy hz; omega
  rw [runRest y hy hRest]
  refine OracleComp.bind_congr_on_support fun z hz => ?_
  have := bound hy hz
  congr 1
  omega

end RandomizedFlatMachine

open RandomizedFlatMachine in
/-- Running a contained compiled program agrees with performing the structured computation
and then continuing after its block for the remaining budget on each path. -/
theorem ExecRand.runRand_assemble {evalRand} {F : FlatMachine.{u, v, w, i} I}
    (R : RandomizedFlatMachine.{u, v, w, i} evalRand F) {p : List F.Instr}
    {c : Code I.Op I.Test} {x : I.Data} {m : ProbComp (I.Data × ℕ)} {pc T : ℕ}
    (h : ExecRand evalRand c x m) (hp : Contains p pc (c.assemble F pc))
    (hT : ∀ z ∈ m.support, z.2 ≤ T) :
    R.run p T (R.running pc x) = (do
      let z ← m
      R.run p (T - z.2) (R.running (pc + c.size) z.1)) := by
  induction h generalizing pc T with
  | skip => simp [Code.size]
  | @op o x m ho =>
    obtain ⟨y, hy⟩ := ProbComp.support_nonempty m
    have h1 := hT (y, 1) (OracleComp.mem_supportWith_map_iff.mpr ⟨y, hy, rfl⟩)
    obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
    rw [run, R.step_op hp.head ho, ← bind_pure_comp, bind_assoc, ← bind_pure_comp, bind_assoc]
    simp only [pure_bind, Code.size, Nat.add_sub_cancel]
  | @seq c₁ c₂ x m₁ m₂ _ _ ih₁ ih₂ =>
    have bound := @bound_seq I m₁ m₂ 0 T hT
    have hT₁ : ∀ z₁ ∈ m₁.support, z₁.2 ≤ T := fun z₁ hz₁ => by
      obtain ⟨z₂, hz₂⟩ := ProbComp.support_nonempty (m₂ z₁.1)
      have := bound hz₁ hz₂
      omega
    rw [ih₁ hp.append_left hT₁, bind_assoc]
    refine OracleComp.bind_congr_on_support fun z₁ hz₁ => ?_
    have hT₂ : ∀ z₂ ∈ (m₂ z₁.1).support, z₂.2 ≤ T - z₁.2 := fun z₂ hz₂ => by
      have := bound hz₁ hz₂; omega
    rw [ih₂ z₁ hz₁ (by simpa using hp.append_right) hT₂, bind_assoc]
    refine OracleComp.bind_congr_on_support fun z₂ _ => ?_
    simp only [pure_bind, Code.size, Nat.sub_sub, Nat.add_assoc]
  | @branch_pos cond pos neg x m hc _ ih =>
    obtain ⟨h1, hm⟩ := bound_map hT
    obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
    rw [runRand_step_jumpIf_pos R hp.head hc]
    have hc' := (hp.cons_tail.append_right (q₁ := neg.assemble F (pc + 1))).cons_tail
    rw [Code.length_assemble, show pc + 1 + neg.size + 1 = pc + neg.size + 2 by omega] at hc'
    rw [ih hc' (fun z hz => Nat.le_of_add_le_add_right (hm z hz)), ← bind_pure_comp, bind_assoc]
    refine OracleComp.bind_congr_on_support fun z _ => ?_
    simp only [pure_bind, Code.size, Nat.add_sub_add_right]
    rw [show pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) by omega]
  | @branch_neg cond pos neg x m hc _ ih =>
    obtain ⟨h2, hm⟩ := bound_map hT
    obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
    rw [runRand_step_jumpIf_neg R hp.head hc]
    have hTm : ∀ z ∈ m.support, z.2 ≤ k := fun z hz => by have := hm z hz; omega
    rw [ih hp.cons_tail.append_left hTm, ← bind_pure_comp, bind_assoc]
    refine OracleComp.bind_congr_on_support fun z hz => ?_
    have := hm z hz
    have hj : p[pc + 1 + neg.size]? = some (F.goto (pc + neg.size + pos.size + 2)) := by
      simpa using (hp.cons_tail.append_right (q₁ := neg.assemble F (pc + 1))).head
    simp only [pure_bind, Code.size]
    rw [show k - z.2 = (k + 1 - (z.2 + 2)) + 1 by omega, runRand_step_jump R hj,
      show pc + neg.size + pos.size + 2 = pc + (neg.size + pos.size + 2) by omega]
  | @loop_exit cond body x hc =>
    obtain ⟨k, rfl⟩ : ∃ k, T = k + 2 := ⟨T - 2, by have := hT (x, 2) rfl; omega⟩
    rw [show k + 2 = (k + 1) + 1 by omega, runRand_step_jumpIf_neg R hp.head hc,
      runRand_step_jump R hp.cons_tail.head]
    simp only [pure_bind, Code.size, show k + 1 + 1 - 2 = k by omega, Nat.add_assoc]
  | @loop_iter cond body x mb ml hc _ _ ihb ihl =>
    exact run_loop_iter R (runRand_step_jumpIf_pos R hp.head hc)
      (by simpa [Nat.add_assoc] using hp.cons_tail.cons_tail.append_left)
      (by simpa using hp.cons_tail.cons_tail.append_right.head)
      (fun h hT => ihb h hT) (fun y hy {_} hT => ihl y hy hp hT) hT
  | @loopUntil_exit cond body x hc =>
    obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by have := hT (x, 1) rfl; omega⟩
    rw [runRand_step_jumpIf_pos R hp.head hc]
    simp only [pure_bind, Code.size, Nat.add_sub_cancel, Nat.add_assoc]
  | @loopUntil_iter cond body x mb ml hc _ _ ihb ihl =>
    exact run_loop_iter R (runRand_step_jumpIf_neg R hp.head hc)
      (by simpa using hp.cons_tail.append_left)
      (by simpa using hp.cons_tail.append_right.head)
      (fun h hT => ihb h hT) (fun y hy {_} hT => ihl y hy hp hT) hT

end Cslib.Program
