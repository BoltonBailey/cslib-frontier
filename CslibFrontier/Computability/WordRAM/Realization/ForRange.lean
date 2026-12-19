/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.Wire

/-!
# Verified indexed `for`-range loop combinator (`forRangeProg`)

This module provides a parameterized indexed `for`-loop combinator `forRangeProg body env n`
running `body (env, k)` for `k = 0, 1, …, n - 1` on the `Memory.Prog` monad, together with its
opaque step-safety domain `forRangeSafe`, a paired `Memory.FramedTriple` induction rule
(`forRangeProg_framed`) that establishes both `forRangeSafe` and the loop's framed triple in a
single pass without counter-equality boilerplate, and uniform `Realizes .exact` (`work = 0`)
realization certificates (`realizes_forRangeProg` and `realizes_forRangeProg_stateless`).

All constructions and specifications are original Word-RAM realization infrastructure over
`Memory.Prog`, `Memory.FramedTriple`, and `Realizes`.

## Main definitions

* `Cslib.WordRAM.Realization.forRangeProg`: indexed `for`-range loop combinator over
  `0, …, n - 1`.
* `Cslib.WordRAM.Realization.forRangeSafe`: step-by-step safety domain for `forRangeProg`.

## Main results

* `Cslib.WordRAM.Realization.forRangeProg_framed`: single-pass paired safety and framed triple
  specification for `forRangeProg` with uniform per-step cost `c` and modifies-region `S`.
* `Cslib.WordRAM.Realization.forRangeProg_framed_triple`: framed triple specification for
  `forRangeProg` without a realization safety predicate (for stateless loops).
* `Cslib.WordRAM.Realization.realizes_forRangeProg`: uniform `Realizes .exact` (`work = 0`)
  certificate for `forRangeProg` over `forRangeSafe`.
* `Cslib.WordRAM.Realization.realizes_forRangeProg_stateless`: one-step `Realizes .exact`
  corollary when the body's safety predicate is independent of mutable memory state.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure
open scoped Wire

/-! ## Indexed `for`-range loop (`forRangeProg`) -/

private def forRangeStep {Env : Type} (body : Env × ℕ → Memory.Prog Unit)
    (x : Env × ℕ) : Memory.Prog ℕ := do
  body x
  pure (x.2 + 1)

/-- Execute `body (env, k)` sequentially for `k = 0, 1, …, n - 1`. -/
def forRangeProg {Env : Type} (body : Env × ℕ → Memory.Prog Unit)
    (env : Env) (n : ℕ) : Memory.Prog Unit := do
  let _ ← iterate (forRangeStep body) env n 0
  pure ()

/-- Step-by-step word-width safety domain for `forRangeProg body env n`: each reached step `k < n`
satisfies `bodySafe w (env, k)`. Counter increments `k + 1 ≤ n` are guaranteed to fit from the
word-encoded input bound `n` inside `realizes_forRangeProg`. -/
def forRangeSafe {Env : Type} (body : Env × ℕ → Memory.Prog Unit)
    (bodySafe : ℕ → Env × ℕ → Memory.State → Prop)
    (w : ℕ) (env : Env) (n : ℕ) (s : Memory.State) : Prop :=
  iterationSafe (forRangeStep body) bodySafe w env n 0 s

/-- Paired safety and framed triple specification for `forRangeProg body env n`: each step `k < n`
receives the invariant `inv k t` and cumulative frame `Memory.Modifies S s t`, discharges
`bodySafe w (env, k) t`, costs at most `c`, and establishes `inv (k + 1) t'`; the full loop
establishes both `forRangeSafe` and a framed triple of cost `c * n` with modifies-region `S`. -/
theorem forRangeProg_framed {Env : Type} {body : Env × ℕ → Memory.Prog Unit}
    {bodySafe : ℕ → Env × ℕ → Memory.State → Prop}
    {w c : ℕ} {S : Set ℕ} {env : Env} {n : ℕ} {s : Memory.State} {Q : Memory.State → Prop}
    (inv : ℕ → Memory.State → Prop) (h₀ : inv 0 s)
    (hstep : ∀ k < n, ∀ t, inv k t → Memory.Modifies S s t →
      bodySafe w (env, k) t ∧
        Memory.FramedTriple w t (body (env, k)) c S fun () t' => inv (k + 1) t')
    (hpost : ∀ t, inv n t → Memory.Modifies S s t → Q t) :
    forRangeSafe body bodySafe w env n s ∧
      Memory.FramedTriple w s (forRangeProg body env n) (c * n) S fun () t => Q t := by
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate (w := w) (s := s) (c := c) (S := S)
    (body := forRangeStep body) (safe := bodySafe)
    (d := env) (n := n) (a₀ := 0) (Q := fun _ t => Q t)
    (fun k idx t => idx = k ∧ inv k t) ⟨rfl, h₀⟩
    (fun k hk idx t ⟨hidx, hinv⟩ hmod => by
      subst hidx
      obtain ⟨hbs, hs⟩ := hstep idx hk t hinv hmod
      refine ⟨hbs, ?_⟩
      dsimp only [forRangeStep]
      framed_triple
      exact ⟨rfl, clientState_width _ _ _ ▸ hs.post⟩)
    fun _ t h hmod => hpost t h.2 hmod
  refine ⟨hsafe, ?_⟩
  unfold forRangeProg
  framed_triple
  exact clientState_width _ _ _ ▸ hloop.post

/-- Framed triple specification for `forRangeProg body env n` without a realization safety
predicate, for stateless loops whose realization is proved separately via
`realizes_forRangeProg_stateless`. -/
theorem forRangeProg_framed_triple {Env : Type} {body : Env × ℕ → Memory.Prog Unit}
    {w c : ℕ} {S : Set ℕ} {env : Env} {n : ℕ} {s : Memory.State} {Q : Memory.State → Prop}
    (inv : ℕ → Memory.State → Prop) (h₀ : inv 0 s)
    (hstep : ∀ k < n, ∀ t, inv k t → Memory.Modifies S s t →
      Memory.FramedTriple w t (body (env, k)) c S fun () t' => inv (k + 1) t')
    (hpost : ∀ t, inv n t → Memory.Modifies S s t → Q t) :
    Memory.FramedTriple w s (forRangeProg body env n) (c * n) S fun () t => Q t :=
  (forRangeProg_framed (bodySafe := fun _ _ _ => True) inv h₀
    (fun k hk t hi hm => ⟨trivial, hstep k hk t hi hm⟩) hpost).2

private theorem realizes_forRangeStep {Env : Type} [WordEncoding Env]
    {body : Env × ℕ → Memory.Prog Unit}
    {bodySafe : ℕ → Env × ℕ → Memory.State → Prop}
    (hbody : Realizes .exact body WordEncoding.encode WordEncoding.encode
      bodySafe (fun _ _ => 0)) :
    Realizes .exact (forRangeStep body) WordEncoding.encode WordEncoding.encode
      (fun w (e, idx) t => bodySafe w (e, idx) t ∧ Fits w (idx + 1)) (fun _ _ => 0) :=
  (hbody.bind₀ (Wire.addConst (Wire.snd.comp Wire.fst) 1)).consequence_valid
    fun _ _ _ _ _ _ h => h

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `forRangeProg body` over its
`forRangeSafe` domain. -/
theorem realizes_forRangeProg {Env : Type} [WordEncoding Env]
    {body : Env × ℕ → Memory.Prog Unit}
    {bodySafe : ℕ → Env × ℕ → Memory.State → Prop}
    (hbody : Realizes .exact body WordEncoding.encode WordEncoding.encode bodySafe (fun _ _ => 0))
    (hquery : ∀ x t, 1 ≤ memoryCost (body x) t) :
    Realizes .exact (fun (env, n) => forRangeProg body env n)
      WordEncoding.encode WordEncoding.encode
      (fun w (env, n) s => forRangeSafe body bodySafe w env n s) (fun _ _ => 0) := by
  have hloop := Realizes.iterate₀ WordEncoding.encode WordEncoding.encode
    (realizes_forRangeStep hbody) fun x s => by
      rw [forRangeStep, memoryCost_bind', memoryCost_pure, Nat.add_zero]
      exact hquery x s
  have hLoop := (((Wire.fst.comp Wire.fst).prod Wire.snd).prod (Wire.snd.comp Wire.fst)).realizes
    hloop
  have hComb := ((Wire.pureConst 0).bind₀ (hLoop.bind₀ Wire.pureUnit)).congr fun _ => rfl
  refine hComb.consequence_valid fun w (env, n) s hwords _ _ hsafe =>
    ⟨fits_zero w, ?_, trivial⟩
  have hfit : Fits w n := by
    have := hwords (Wire.snd.ix 0)
    grind
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem idx t => idx + rem = n ∧ iterationSafe (forRangeStep body) bodySafe w env rem idx t)
    (fun rem idx t ⟨hsum, hbs, hnext⟩ => ?_) ⟨Nat.zero_add n, hsafe⟩
  have hres : (Memory.spec 0).clientResult t (forRangeStep body (env, idx)) = idx + 1 := by
    simp [forRangeStep, client_simps]
  exact ⟨⟨hbs, by fits⟩, by grind, hnext⟩

/-- Stateless specialization of `realizes_forRangeProg`: when `bodySafe` holds for all indices
`k < n` independently of mutable memory state, `forRangeSafe` is discharged once and for all. -/
theorem realizes_forRangeProg_stateless {Env : Type} [WordEncoding Env]
    {body : Env × ℕ → Memory.Prog Unit}
    {bodySafe : ℕ → Env × ℕ → Memory.State → Prop}
    {pre : ℕ → Env × ℕ → Memory.State → Prop}
    (hbody : Realizes .exact body WordEncoding.encode WordEncoding.encode bodySafe (fun _ _ => 0))
    (hquery : ∀ x t, 1 ≤ memoryCost (body x) t)
    (hsafe : ∀ w env n s, Memory.WellFormed w s → pre w (env, n) s →
      ∀ k < n, ∀ t, bodySafe w (env, k) t) :
    Realizes .exact (fun (env, n) => forRangeProg body env n)
      WordEncoding.encode WordEncoding.encode pre (fun _ _ => 0) :=
  (realizes_forRangeProg hbody hquery).consequence_valid fun w (env, n) s _ hwf _ hpre => by
    refine iterationSafe_of_stepInv _ _ w _ (fun rem idx _ => idx + rem = n) ?_ (Nat.zero_add n)
    intro rem idx t hsum
    have hres : (Memory.spec 0).clientResult t (forRangeStep body (env, idx)) = idx + 1 := by
      simp [forRangeStep, client_simps]
    exact ⟨hsafe w env n s hwf hpre idx (by omega) t, by grind⟩

end Cslib.WordRAM.Realization
