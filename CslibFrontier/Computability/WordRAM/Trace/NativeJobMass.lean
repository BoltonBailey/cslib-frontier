/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.BinaryPathCount
public import CslibFrontier.Computability.WordRAM.Trace.JobEmission

/-!
# Total weights of native job paths

Each occurrence of an oracle answer contributes a separate path. A deterministic
prefix that emits no commands preserves the path sum, while a binary request adds
the two continuation sums. A path weight can depend on the final register result
and all emitted commands, and can assign a weight to failure.

## Main results

* `jobMass.of_emission` skips an output-free deterministic segment of any length.
* `jobMass.coin` splits the sum at a binary request.
* `jobMass.coin_branch` follows the two continuations through a register test.
* `jobMass.uniform_prefix_of_eval` sums continuations once per assignment of a uniform draw.
* `nativeJobs_halt` gives the last register value and empty output at a native halt.
* `jobMass.halt` evaluates the path sum at a halt with any remaining clock.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

open Jobs Cslib.Probability

private theorem getElem?_erase_native {B : Basis} {r : ℕ}
    {p : List (Instruction B r)} {pc : ℕ} {i : Instr B r}
    (h : p[pc]? = some (.native i)) : (erase p)[pc]? = some i := by
  simp only [getElem?_erase, h, Option.map_some, Instruction.erase_native]

private theorem nativeJobs_native_bind {B : Basis} {r w pc length : ℕ}
    {p : List (Jobs.Instruction B r)}
    {x : Data r} {i : Instr B r} (hi : p[pc]? = some (.native i)) :
    nativeJobs w p (length + 1) (.running ⟨pc, x⟩) =
      (stepRand w (Jobs.erase p) (.running ⟨pc, x⟩) >>= nativeJobs w p length) := by
  simp only [nativeJobs, view, emitAt, Jobs.emit, hi, bind_pure_comp]
  have he : Option.map (@prepend r []) = id := by
    funext z
    cases z with
    | none => rfl
    | some x => cases x; rfl
  rw [he]
  simp only [id_map]

/-- A native instruction with a deterministic successor consumes one tick without
issuing any commands. The successor may have halted. -/
theorem nativeJobs_native_pure {B : Basis} {r w pc length : ℕ}
    {p : List (Jobs.Instruction B r)}
    {x : Data r} {i : Instr B r} {next : RandCfg r} (hi : p[pc]? = some (.native i))
    (hn : stepRand w (Jobs.erase p) (.running ⟨pc, x⟩) = pure next) :
    nativeJobs w p (length + 1) (.running ⟨pc, x⟩) = nativeJobs w p length next := by
  rw [nativeJobs_native_bind hi, hn, pure_bind]

private theorem nativeJobs_halted_empty {B : Basis} {r : ℕ} (w : ℕ)
    (p : List (Jobs.Instruction B r)) (length result : ℕ) (data : Data r) :
    nativeJobs w p length (.halted result data) = pure (some ⟨.halt result, []⟩) := by
  induction length with
  | zero => rfl
  | succ length ih =>
    simp only [nativeJobs, view, emitAt, stepRand_halted, pure_bind, ih, Option.map_some,
      prepend, List.nil_append]

variable {B : Basis} {r w pc entry : ℕ} {program : List (Instruction B r)}
  {draw one zero : Fin r} {M : Type*} [AddMonoid M]

/-- The total weight of all paths from a running native job program. -/
@[expose] noncomputable def jobMass (w : ℕ) (p : List (Instruction B r))
    (f : Option (JobPath r) → M) (t pc : ℕ) (x : Data r) : M :=
  ((OracleComp.interpret (spec := unifSpec) answers
    (nativeJobs w p t (.running ⟨pc, x⟩))).map f).sum

/-- A native halt returns its register value and issues no commands, even with spare ticks. -/
theorem nativeJobs_halt (x : Data r) (t : ℕ) {i : Fin r}
    (h : program[pc]? = some (.native (.halt i))) :
    nativeJobs w program (t + 1) (.running ⟨pc, x⟩) =
      pure (some ⟨.halt (x.regs i), []⟩) := by
  rw [nativeJobs_native_pure h (stepRand_halt (s := ⟨pc, x⟩) (getElem?_erase_native h)),
    nativeJobs_halted_empty]

namespace jobMass

/-- Skipping a deterministic prefix with no output preserves all continuation weights. -/
theorem of_emission (f : Option (JobPath r) → M) (t : ℕ) {s v : State r} {n : ℕ}
    (h : Emission w program s v n []) :
    jobMass w program f (t + n) s.pc s.data = jobMass w program f t v.pc v.data := by
  unfold jobMass
  rw [Nat.add_comm t n, h.nativeJobs_eq_of_nil]

/-- Skip an exact binary operation when the computed result fits the machine word. -/
theorem exactBin {program : List (Instruction .exact r)}
    (f : Option (JobPath r) → M) (x : Data r) (t : ℕ)
    {bin : BinOp} {dst i j : Fin r} {a : ℕ}
    (h : program[pc]? = some (.native (.op (.exactBin bin dst i j))))
    (he : bin.evalExact (x.regs i) (x.regs j) = some a) (hf : Fits w a) :
    jobMass w program f (t + 1) pc x = jobMass w program f t (pc + 1) (x.set dst a) := by
  have eval : (Op.exactBin bin dst i j).eval w x = some (x.set dst a) := by
    rw [Op.eval_exactBin, he]
    exact Data.put_of_fits hf
  exact jobMass.of_emission f t (Emission.op h eval)

/-- Each answer of the binary request contributes one continuation sum. -/
theorem coin (f : Option (JobPath r) → M) (x : Data r) (t : ℕ)
    (h : program[pc]? = some (.native (.rand draw one)))
    (hu : x.regs one = 1) (hw : Fits w 1) :
    jobMass w program f (t + 1) pc x =
      jobMass w program f t (pc + 1) (x.set draw 0) +
      jobMass w program f t (pc + 1) (x.set draw 1) := by
  have hc : stepRand w (erase program) (.running ⟨pc, x⟩) = (do
      let b ← ProbComp.unifFin 1
      pure (.running ⟨pc + 1, x.set draw b.val⟩)) := by
    rw [stepRand_rand_of_fits (s := ⟨pc, x⟩) (getElem?_erase_native h) (hu.symm ▸ hw)]
    generalize he : x.regs one = upper
    rw [he.symm.trans hu]
  unfold jobMass
  rw [nativeJobs_native_bind h, hc]
  simp only [bind_assoc, pure_bind, OracleComp.interpret_bind, ProbComp.unifFin,
    OracleComp.interpret_query, answers_one, List.bind_eq_flatMap, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_append, List.sum_append]
  rfl

/-- Draw a bit and branch on it. The zero path falls through and the one path jumps. -/
theorem coin_branch (f : Option (JobPath r) → M) (x : Data r) (t : ℕ)
    (h : program[pc]? = some (.native (.rand draw one)))
    (hb : program[pc + 1]? = some (.native (.branch (.lt zero draw) entry)))
    (hu : x.regs one = 1) (hz : x.regs zero = 0) (hzd : zero ≠ draw) (hw : Fits w 1) :
    jobMass w program f (t + 2) pc x =
      jobMass w program f t (pc + 2) (x.set draw 0) +
      jobMass w program f t entry (x.set draw 1) := by
  rw [coin _ _ _ h hu hw, of_emission _ _ (Emission.branch _ _ hb),
    of_emission _ _ (Emission.branch _ _ hb)]
  simp only [Cond.holds_lt, Data.set_regs, Function.update_self, Function.update_of_ne hzd, hz,
    lt_self_iff_false, ↓reduceIte, Nat.zero_lt_one]

/-- Halting produces one path carrying the returned register and no commands. -/
theorem halt (f : Option (JobPath r) → M) (x : Data r) (t : ℕ) {i : Fin r}
    (h : program[pc]? = some (.native (.halt i))) :
    jobMass w program f (t + 1) pc x = f (some ⟨.halt (x.regs i), []⟩) := by
  unfold jobMass
  rw [nativeJobs_halt x t h]
  simp [OracleComp.interpret_pure]

/-- A native prefix making a fixed number of binary choices and returning each
assignment with the mass of one path contributes once per assignment. The suffix
keeps its own path weights and runs for the clock left by that assignment. -/
private theorem uniform_prefix {α : Type} [Fintype α] {N : Type*} [AddCommMonoid N]
    {T d : ℕ} {c : Code B r} {x : Data r} {draw : ProbComp α}
    (state : α → Data r × ℕ) (h : ExecRand w c x (state <$> draw))
    (hp : Cslib.Program.Contains program pc ((c.assemble pc).map Instruction.native))
    (hT : ∀ a ∈ draw.support, (state a).2 ≤ T)
    (hd : AtDepth d draw) (hlaw : ∀ a, draw.eval a = (2 ^ d)⁻¹)
    (f : Option (JobPath r) → N) :
    jobMass w program f T pc x =
      ∑ a, jobMass w program f (T - (state a).2) (pc + c.size) (state a).1 := by
  have hTime : ∀ z ∈ (state <$> draw).support, z.2 ≤ T := by
    intro z hz
    obtain ⟨a, ha, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hz
    exact hT a ha
  unfold jobMass
  rw [nativeJobs_assemble_prefix h hp hTime]
  simp only [← bind_pure_comp, bind_assoc, OracleComp.interpret_bind, OracleComp.interpret_pure,
    List.pure_def, List.map_cons, List.map_nil, List.sum_singleton, List.bind_eq_flatMap,
    List.flatMap_def, List.map_flatten, List.map_map, List.sum_flatten, Function.comp_def]
  exact hd.sum_map_interpret_eq_sum hlaw _

/-- A uniform draw of the full binary box visits each assignment once. This form lets
the caller evaluate the continuation at its actual remaining clock, with any weight
on failed paths. -/
theorem uniform_prefix_of_eval {α : Type} [Fintype α] [Nonempty α] {N : Type*}
    [AddCommMonoid N] {T d : ℕ} {c : Code B r} {x : Data r} {draw : ProbComp α}
    (state : α → Data r × ℕ) (h : ExecRand w c x (state <$> draw))
    (hp : Cslib.Program.Contains program pc ((c.assemble pc).map Instruction.native))
    (hT : ∀ a ∈ draw.support, (state a).2 ≤ T) (hd : AtDepth d draw)
    (hlaw : draw.eval = PMF.uniformOfFintype α) (hc : Fintype.card α = 2 ^ d)
    (f : Option (JobPath r) → N) (weight : α → N)
    (hTail : ∀ a, jobMass w program f (T - (state a).2) (pc + c.size) (state a).1 = weight a) :
    jobMass w program f T pc x = ∑ a, weight a := by
  refine (uniform_prefix state h hp hT hd (fun a => by
    rw [hlaw, PMF.uniformOfFintype_apply, hc, Nat.cast_pow, Nat.cast_ofNat]) f).trans ?_
  exact Finset.sum_congr rfl fun a _ => hTail a

end jobMass

end Cslib.WordRAM.RegisterTrace.BinaryChoice

end
