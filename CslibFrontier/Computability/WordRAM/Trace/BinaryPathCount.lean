/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Randomized.Law
public import CslibFrontier.Computability.WordRAM.Trace.BinaryChoice
import Cslib.Foundations.Data.Fin.Tuple
import CslibFrontier.Computability.WordRAM.Randomized.Expected
import CslibFrontier.Computability.WordRAM.RegisterFrame

/-!
# Exact uniform mass of completed binary paths

A randomized computation that makes the same number `n` of fair binary requests on every
branch gives each completed branch mass `2⁻ⁿ`. So the probability of a terminal value times
`2 ^ n` is the number of branches that end at it, counted with multiplicity as the binary list
interpreter `BinaryChoice.answers` lists them. Branches with coincident terminal values are
counted separately.

The depth is tracked through structured word-RAM code: it is zero for a run with a `rand`
budget of zero, one for a `rand` on the word one, adds under sequencing and survives register
renaming.
For a compiled program with an exact law, the count of its clocked binary paths (`paths`) that
reach a terminal observation is the law's mass there times `2 ^ n`.

## Main definitions

* `Cslib.WordRAM.RegisterTrace.BinaryChoice.AtDepth`: every leaf of a `ProbComp` occurs after
  exactly `n` fair binary requests.

## Main results

* `Cslib.WordRAM.RegisterTrace.BinaryChoice.AtDepth.isQueryBounded`: a computation at depth `n`
  makes at most `n` requests on every path.
* `Cslib.WordRAM.RegisterTrace.BinaryChoice.AtDepth.eval_mul_eq_count`: at depth `n`, the mass
  of a value times `2 ^ n` is the number of branches ending at it.
* `Cslib.WordRAM.RegisterTrace.BinaryChoice.AtDepth.sum_map_interpret_eq_sum`: when every value
  has mass `2⁻ⁿ`, a weight summed over the branches is its sum over all values.
* `Cslib.WordRAM.ExecRand.atDepth_rand_one`, `Cslib.WordRAM.ExecRandWithin.atDepth_zero`,
  `Cslib.WordRAM.ExecRandWithin.atDepth_seq`, `Cslib.WordRAM.ExecRandWithin.atDepth_rename`:
  the depth of structured code.
* `Cslib.WordRAM.ExecRandLaw.rename_high_mem`: running a sampler in the high registers keeps its
  law, read back through an injective memory frame, and its depth.
* `Cslib.WordRAM.ExecRandLaw.program_count`: the path count of a compiled program.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.BinaryChoice

open Cslib.Probability

/-- Every leaf occurs after exactly the indicated number of fair binary requests. -/
inductive AtDepth {α : Type} : ℕ → ProbComp α → Prop where
  /-- Returning consumes no request. -/
  | pure (a : α) : AtDepth 0 (pure a)
  /-- A binary request adds one to the depth of both continuations. -/
  | bit {n : ℕ} (k : Fin 2 → ProbComp α) (h : ∀ b, AtDepth n (k b)) :
      AtDepth (n + 1) (ProbComp.unifFin 1 >>= k)

namespace AtDepth

/-- Sequencing fixed-depth computations adds their depths. -/
private theorem bind {α β : Type} {n m : ℕ} {p : ProbComp α} {k : α → ProbComp β}
    (h : AtDepth n p) (hk : ∀ a ∈ p.support, AtDepth m (k a)) :
    AtDepth (n + m) (p >>= k) := by
  induction h with
  | pure a =>
    simpa only [Nat.zero_add, pure_bind] using hk a (by simp)
  | @bit n next _ ih =>
    rw [bind_assoc, Nat.add_right_comm]
    refine .bit _ fun b => ih b fun a ha => ?_
    apply hk a
    exact OracleComp.mem_supportWith_bind_iff.mpr ⟨b, ProbComp.mem_support_unifFin .., ha⟩

/-- Relabeling leaves keeps all binary requests. -/
theorem map {α β : Type} {n : ℕ} {p : ProbComp α} (h : AtDepth n p) (f : α → β) :
    AtDepth n (f <$> p) := by
  simpa only [Nat.add_zero, bind_pure_comp] using h.bind (m := 0) (fun a _ => .pure (f a))

/-- Sequencing fixed-depth computations adds their depths, and returning a function of both
results issues no further request. -/
theorem bindMap {α β γ : Type} {n m : ℕ} {p : ProbComp α} {k : α → ProbComp β}
    (h : AtDepth n p) (hk : ∀ a ∈ p.support, AtDepth m (k a)) (f : α → β → γ) :
    AtDepth (n + m) (do
      let a ← p
      let b ← k a
      Pure.pure (f a b)) := by
  refine h.bind fun a ha => ?_
  simpa only [← bind_pure_comp, Function.comp_apply] using (hk a ha).map (f a)

/-- A computation at depth `n` makes at most `n` fair binary requests on every path. -/
theorem isQueryBounded {α : Type} {n : ℕ} {p : ProbComp α} (h : AtDepth n p) :
    p.IsQueryBounded n := by
  induction h with
  | pure a => exact .pure a 0
  | @bit n next _ ih =>
    simpa only [Nat.add_comm] using (ProbComp.isQueryBounded_unifFin 1).bind ih

/-- On a fixed-depth binary computation, terminal mass times the full binary box size
is the integer count of matching completed occurrences. -/
theorem eval_mul_eq_count {α : Type} [DecidableEq α] {n : ℕ} {p : ProbComp α}
    (h : AtDepth n p) (a : α) :
    p.eval a * 2 ^ n = (OracleComp.interpret (spec := unifSpec) answers p).count a := by
  induction h with
  | pure b =>
    by_cases e : a = b <;> simp [PMF.pure_apply, e, eq_comm]
  | @bit n next _ ih =>
    have e : ((2 : ENNReal)⁻¹ * 2) = 1 :=
      ENNReal.inv_mul_cancel (by norm_num) (by simp)
    rw [ProbComp.eval_bind, ProbComp.eval_unifFin, PMF.bind_apply, tsum_fintype, Fin.sum_univ_two]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, one_add_one_eq_two,
      OracleComp.interpret_bind, ProbComp.unifFin, OracleComp.interpret_query, answers_one,
      List.bind_eq_flatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.count_append, Nat.cast_add, ← ih]
    rw [pow_succ', ← mul_add]
    calc
      _ = (2⁻¹ * 2) * (((next 0).eval a + (next 1).eval a) * 2 ^ n) := by ac_rfl
      _ = _ := by rw [e, one_mul, add_mul]

/-- If every value has mass `2⁻ⁿ` under a depth-`n` computation, the binary interpreter lists
each value once. So any weight summed over the listed results is the weight summed over all
values. -/
theorem sum_map_interpret_eq_sum {α : Type} {M : Type*} [Fintype α] [AddCommMonoid M]
    {n : ℕ} {p : ProbComp α} (h : AtDepth n p) (hp : ∀ a, p.eval a = (2 ^ n)⁻¹)
    (weight : α → M) :
    ((OracleComp.interpret (spec := unifSpec) answers p).map weight).sum = ∑ a, weight a := by
  classical
  have hcount (a : α) : (OracleComp.interpret (spec := unifSpec) answers p).count a = 1 := by
    have e := h.eval_mul_eq_count a
    rw [hp a, ENNReal.inv_mul_cancel (by simp) (by simp)] at e
    exact_mod_cast e.symm
  have huniv : (OracleComp.interpret (spec := unifSpec) answers p).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun a =>
      List.mem_toFinset.mpr (List.count_pos_iff.mp (by simp [hcount]))
  simp [Finset.sum_list_map_count, huniv, hcount]

end AtDepth

end Cslib.WordRAM.RegisterTrace.BinaryChoice

namespace Cslib.WordRAM

open RegisterTrace.BinaryChoice

/-- A native random instruction with source word one issues exactly one fair bit request. -/
theorem ExecRand.atDepth_rand_one {B : Basis} {r w : ℕ} {dst src : Fin r} {x : Data r}
    {m : ProbComp (Data r × ℕ)} (h : ExecRand (B := B) w (.rand dst src) x m)
    (hsrc : x.regs src = 1) : AtDepth 1 m := by
  generalize he : (Code.rand dst src : Code B r) = c at h
  induction h with
  | @rand d s x hf =>
    simp only [Code.rand, Program.Code.op.injEq, Sum.inr.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [hsrc]
    exact .bit _ fun _ => .pure _
  | op _ => simp [Code.rand, Code.op] at he
  | _ => contradiction

namespace ExecRandWithin

variable {B : Basis} {r w : ℕ} {c c₁ c₂ : Code B r} {x : Data r} {P Q : Data r → Prop}
  {T R T' R' : ℕ}

/-- A run with a `rand` budget of zero has exact depth zero. -/
theorem atDepth_zero (h : ExecRandWithin w c x P T 0) : AtDepth 0 (codeComp w c x) := by
  obtain ⟨m, hm, hq, _⟩ := h
  rw [hm.codeComp_eq]
  cases hq
  exact .pure _

/-- The exact depths of successful structured calls add under sequencing. -/
theorem atDepth_seq {n m : ℕ} (h : ExecRandWithin w c₁ x P T R)
    (h₁ : AtDepth n (codeComp w c₁ x)) (h₂ : ∀ y, P y → ExecRandWithin w c₂ y Q T' R')
    (hd₂ : ∀ y, P y → AtDepth m (codeComp w c₂ y)) :
    AtDepth (n + m) (codeComp w (.seq c₁ c₂) x) := by
  obtain ⟨p, hp, _, hP⟩ := h
  have hRun (z : Data r × ℕ) (hz : z ∈ p.support) : ExecRand w c₂ z.1 (codeComp w c₂ z.1) :=
    codeComp_execRand ((h₂ z.1 (hP z hz).1).imp fun _ hq => hq.1)
  rw [hp.codeComp_eq] at h₁
  rw [(ExecRand.seq hp hRun).codeComp_eq]
  exact h₁.bindMap (fun z hz => hd₂ z.1 (hP z hz).1) (fun a b => (b.1, a.2 + b.2))

/-- Moving a computation into an injectively renamed bank preserves its exact depth. -/
theorem atDepth_rename {s d : ℕ} {ρ : Fin r → Fin s} {y : Data s}
    (h : ExecRandWithin w c (y.comap ρ) P T R) (hi : ρ.Injective)
    (hd : AtDepth d (codeComp w c (y.comap ρ))) :
    AtDepth d (codeComp w (c.rename ρ) y) := by
  obtain ⟨m, hm, _⟩ := h
  rw [(hm.rename hi).codeComp_eq]
  exact (hm.codeComp_eq ▸ hd).map _

end ExecRandWithin

namespace ExecRandLaw

variable {B : Basis} {r w : ℕ} {c : Code B r} {x : Data r} {α : Type} {P : Data r → Prop}
  {T R T' : ℕ} {f : Data r → α} {μ : PMF α}

/-- Run a sampler in the high registers, leaving the low registers for a continuation.
When its memory image encodes the sample injectively, the low bank sees the decoded
sample's exact memory and the original law, at the same fair depth. -/
theorem rename_high_mem {s d : ℕ} [Nonempty α] {frame : α → ℕ → ℕ}
    (h : ExecRandLaw w c x P T R (·.mem) (μ.map frame)) (hd : AtDepth d (codeComp w c x))
    (hinj : Function.Injective frame) (low : Fin s → ℕ) :
    let start : Data (s + r) := ⟨Fin.append low x.regs, x.mem⟩
    let read (y : Data (s + r)) := Function.invFun frame y.mem
    ExecRandLaw w (c.rename (Fin.natAdd s)) start
        (fun y => y.comap (Fin.castAdd r) = ⟨low, frame (read y)⟩) T R read μ ∧
      AtDepth d (codeComp w (c.rename (Fin.natAdd s)) start) := by
  intro start read
  have init : start.comap (Fin.natAdd s) = x := by
    apply Data.ext
    · exact funext (Fin.append_right low x.regs)
    · rfl
  rw [← init] at h hd
  refine ⟨?_, h.execRandWithin.atDepth_rename (Fin.natAdd_injective r s) hd⟩
  have draw := (h.withSupport.rename (Fin.natAdd_injective r s)).map (Function.invFun frame)
  rw [PMF.map_comp, Function.invFun_comp hinj, PMF.map_id] at draw
  refine draw.mono ?_ le_rfl le_rfl
  rintro _ ⟨z, hz, rfl⟩
  apply Data.ext
  · funext i
    refine (Data.extend_regs_of_forall_ne z start (Fin.castAdd r i)
      (fun k => (Fin.castAdd_ne_natAdd i k).symm)).trans ?_
    exact Fin.append_left low x.regs i
  · obtain ⟨a, _, ha⟩ := (PMF.mem_support_map_iff _ _ _).mp hz.2
    change z.mem = frame (Function.invFun frame z.mem)
    rw [← ha, Function.leftInverse_invFun hinj]

/-- Compilation and canonical clock padding preserve the number of fair requests per path.
The count at any observed terminal value is its probability times the full guess box size. -/
theorem program_count {n : ℕ} [DecidableEq α] (h : ExecRandLaw w c x P T R f μ)
    (hdepth : AtDepth n (codeComp w c x)) (out : Fin r) (ht : T + 1 ≤ T')
    (F : RandCfg r → α) (hF : ∀ y, P y → F (.halted (y.regs out) y) = f y) (a : α) :
    (((paths w (c.program out) T' (.running ⟨0, x⟩)).map F).count a : ENNReal) =
      μ a * 2 ^ n := by
  have hlaw := (h.program out ht F hF).2.2.2
  obtain ⟨m, hm, _, hsup, _⟩ := h
  rw [hm.codeComp_eq] at hdepth
  have hFlat : AtDepth n (runRand w (c.program out) T' (.running ⟨0, x⟩)) := by
    rw [hm.runRand_program out (T := T') fun z hz =>
      (Nat.add_le_add_right (hsup z hz).2 1).trans ht]
    exact hdepth.map _
  have hCount := (hFlat.map F).eval_mul_eq_count a
  rw [ProbComp.eval_map, OracleComp.interpret_map] at hCount
  change ((evalRand w (c.program out) T' ⟨0, x⟩).map F) a * 2 ^ n = _ at hCount
  rw [hlaw] at hCount
  exact hCount.symm

end ExecRandLaw

end Cslib.WordRAM

end
