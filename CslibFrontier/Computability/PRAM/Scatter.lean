/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PRAM.Stage

/-!
# Scatter to addresses read from memory

Lane `p` reads a destination and a payload from two specified cells. These cells may
alias each other or the destinations. All reads see the original values, so an in-place
permutation needs no disjoint scratch region.

`scatter_run` gives the least submitted word at each destination under minimum combining,
and the unique submitted word in CREW. `scatter_crew_fails_iff` characterizes collisions
when the input contains valid addresses.
-/

public section

namespace Cslib.PRAM

variable {P M w : ℕ}

/-- One store per lane, with both destination and payload read from the snapshot. -/
def scatter (targets payloads : Fin P → Fin M) : Stage P where
  lane p := .store (.readAt (targets p)) (.readAt (payloads p))

private def submission (dest : Fin P → Fin M) (values : Fin P → Word w) (p : Fin P) :
    LocalResult (Option (Write M w)) :=
  ⟨some ⟨dest p, values p⟩, 5, 2⟩

private theorem scatter_eval (targets payloads dest : Fin P → Fin M) (memory : Memory M w)
    (width : M ≤ 2 ^ w) (read : ∀ p, (memory (targets p)).val = (dest p).val) (p : Fin P) :
    ((scatter targets payloads).lane p).eval memory =
      some (submission dest (memory ∘ payloads) p) := by
  have fits (a : Fin M) : WordRAM.Fits w a.val := a.isLt.trans_le width
  have addr : (memory (targets p)).val < M := (read p).trans_lt (dest p).isLt
  have store := Lane.eval_store_of_eval (Expr.eval_readAt memory _ (fits (targets p)))
    (Expr.eval_readAt memory _ (fits (payloads p))) addr
  have eq : (⟨(memory (targets p)).val, addr⟩ : Fin M) = dest p := Fin.ext (read p)
  rw [eq] at store
  exact store

private theorem exclusive_iff (dest : Fin P → Fin M) (values : Fin P → Word w) :
    Stage.Exclusive (submission dest values) ↔ Function.Injective dest := by
  constructor
  · exact fun h p q eq => h (p := p) (q := q) rfl rfl eq
  · rintro h p q a b ha hb
    cases Option.some.inj ha
    cases Option.some.inj hb
    exact fun eq => h eq

private theorem scatter_usage (dest : Fin P → Fin M) (values : Fin P → Word w) :
    Stage.usageOf M (submission dest values) =
      ⟨if P = 0 then 1 else 6, 1 + P * 5, M + P * 2⟩ := by
  have longest :
      (0 :: List.replicate P 5).max (by simp) = if P = 0 then 0 else 5 := by
    cases P with
    | zero => rfl
    | succ n =>
      apply (List.max_eq_iff _).mpr
      simp [List.mem_replicate]
  simp only [Stage.usageOf, Usage.ofLanes, List.map_map, Function.comp_def, submission,
    List.map_const', List.length_finRange, List.sum_replicate_nat, longest]
  split <;> rfl

/-- Scatter using the addresses stored in the input. Each destination receives the least
payload sent there, and all other cells are unchanged. The program only uses `targets`
and `payloads` to locate the inputs. The actual destination map `dest` is a specification
parameter. Five instructions per processor are followed by one barrier. -/
theorem scatter_run {rule : WriteRule} (targets payloads dest : Fin P → Fin M)
    (memory : Memory M w) (width : M ≤ 2 ^ w)
    (read : ∀ p, (memory (targets p)).val = (dest p).val)
    (exclusive : rule = .crew → Function.Injective dest) :
    ∃ out, (scatter targets payloads).run rule memory = some out ∧
      (∀ p, IsLeast ((memory ∘ payloads) '' {q | dest q = dest p}) (out.memory (dest p))) ∧
      (∀ a ∉ Set.range dest, out.memory a = memory a) ∧
      out.usage = ⟨if P = 0 then 1 else 6, 1 + P * 5, M + P * 2⟩ := by
  obtain ⟨out, run, spec, usage⟩ := Stage.run_spec (rule := rule) _
    (scatter_eval targets payloads dest memory width read)
    (fun h => (exclusive_iff _ _).mpr (exclusive h))
  have sent (p : Fin P) :
      (submission dest (memory ∘ payloads) p).value =
        some ⟨dest p, memory (payloads p)⟩ := rfl
  refine ⟨out, run, ?_, ?_, usage.trans (scatter_usage _ _)⟩
  · intro p
    obtain ⟨⟨q, winner, hq, addr, eq⟩, _⟩ := spec.minimum (sent p)
    cases Option.some.inj ((sent q).symm.trans hq)
    refine ⟨⟨q, addr, eq.symm⟩, ?_⟩
    rintro _ ⟨i, hi, rfl⟩
    change dest i = dest p at hi
    rw [← hi]
    exact (spec.minimum (sent i)).2
  · intro a outside
    apply spec.untouched
    intro p wr hp addr
    cases Option.some.inj ((sent p).symm.trans hp)
    exact outside ⟨p, addr⟩

/-- For addressable inputs containing valid destinations, CREW fails precisely
when two distinct processors target the same cell. -/
theorem scatter_crew_fails_iff (targets payloads dest : Fin P → Fin M) (memory : Memory M w)
    (width : M ≤ 2 ^ w) (read : ∀ p, (memory (targets p)).val = (dest p).val) :
    (scatter targets payloads).run .crew memory = none ↔ ¬Function.Injective dest := by
  constructor
  · intro failed unique
    obtain ⟨_, run, _⟩ := scatter_run (rule := .crew) targets payloads dest memory width read
      (fun _ => unique)
    simp [failed] at run
  · exact fun h => Stage.run_none_of_conflict _
      (scatter_eval targets payloads dest memory width read) (mt (exclusive_iff _ _).mp h)

end Cslib.PRAM
