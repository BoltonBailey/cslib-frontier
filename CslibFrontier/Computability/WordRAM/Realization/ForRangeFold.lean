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
# Verified indexed accumulator fold combinator (`forRangeFoldProg`)

This module provides a parameterized indexed monadic fold `forRangeFoldProg body env n init`
running `acc ← body ((env, k), acc)` for `k = 0, 1, …, n - 1` on the `Memory.Prog` monad, together
with its opaque step-safety domain `forRangeFoldSafe`, total-interpreter state/invariant/cost/
validity lemmas (`forRangeFoldProg_state`, `forRangeFoldProg_inv`, `memoryCost_forRangeFoldProg_eq`,
`memoryCost_forRangeFoldProg_le`, `validHistory_forRangeFoldProg`), forward safety induction
(`forRangeFoldSafe_of_inv`), single-pass paired and standalone `Memory.FramedTriple` induction rules
(`forRangeFoldProg_framed`, `forRangeFoldProg_framed_triple`), and uniform `Realizes .exact`
(`work = 0`) certificate (`realizes_forRangeFoldProg`).

All constructions and specifications are original Word-RAM realization infrastructure over
`Memory.Prog`, `Memory.FramedTriple`, and `Realizes`.

## Main definitions

* `Cslib.WordRAM.Realization.forRangeFoldProg`: indexed monadic fold over `0, …, n - 1` carrying a
  typed accumulator `Acc`.
* `Cslib.WordRAM.Realization.forRangeFoldSafe`: step-by-step safety domain for `forRangeFoldProg`.

## Main results

* `Cslib.WordRAM.Realization.forRangeFoldProg_inv`: total-interpreter invariant induction for
  `forRangeFoldProg` (without frontier or admissibility preconditions).
* `Cslib.WordRAM.Realization.forRangeFoldProg_state`: memory preservation when `body` is read-only.
* `Cslib.WordRAM.Realization.memoryCost_forRangeFoldProg_eq`: exact total-interpreter memory cost
  when every step costs `c`.
* `Cslib.WordRAM.Realization.memoryCost_forRangeFoldProg_le`: total-interpreter cost bound under an
  invariant capping each step's memory cost by `c`.
* `Cslib.WordRAM.Realization.validHistory_forRangeFoldProg`: standalone `ValidHistory` induction
  for `forRangeFoldProg` without a uniform step-cost bound.
* `Cslib.WordRAM.Realization.forRangeFoldSafe_of_inv`: forward `k < n` invariant induction for
  `forRangeFoldSafe`.
* `Cslib.WordRAM.Realization.forRangeFoldProg_framed`: single-pass paired safety and framed triple
  specification for `forRangeFoldProg` with uniform per-step cost `c` and modifies-region `S`.
* `Cslib.WordRAM.Realization.forRangeFoldProg_framed_triple`: standalone framed triple
  specification for `forRangeFoldProg` without a realization safety predicate.
* `Cslib.WordRAM.Realization.realizes_forRangeFoldProg`: uniform `Realizes .exact` (`work = 0`)
  certificate for `forRangeFoldProg` over `forRangeFoldSafe`.
-/

public section

namespace Cslib.WordRAM.Realization

open Cslib.DataStructure
open scoped Wire

/-! ## Indexed monadic fold (`forRangeFoldProg`) -/

private def forRangeFoldStep {Env Acc : Type} (body : (Env × ℕ) × Acc → Memory.Prog Acc)
    (x : Env × (ℕ × Acc)) : Memory.Prog (ℕ × Acc) := do
  let (env, (idx, acc)) := x
  let acc' ← body ((env, idx), acc)
  pure (idx + 1, acc')

@[local grind =]
private theorem clientResult_forRangeFoldStep {Env Acc : Type}
    (body : (Env × ℕ) × Acc → Memory.Prog Acc) (env : Env) (idx : ℕ) (acc : Acc)
    (s : Memory.State) :
    (Memory.spec 0).clientResult s (forRangeFoldStep body (env, (idx, acc))) =
      (idx + 1, (Memory.spec 0).clientResult s (body ((env, idx), acc))) := by
  simp [forRangeFoldStep, client_simps]

@[local grind =]
private theorem clientState_forRangeFoldStep {Env Acc : Type}
    (body : (Env × ℕ) × Acc → Memory.Prog Acc) (env : Env) (idx : ℕ) (acc : Acc)
    (s : Memory.State) :
    (Memory.spec 0).clientState s (forRangeFoldStep body (env, (idx, acc))) =
      (Memory.spec 0).clientState s (body ((env, idx), acc)) := by
  simp [forRangeFoldStep, client_simps]

@[local simp, local grind =]
private theorem memoryCost_forRangeFoldStep {Env Acc : Type}
    (body : (Env × ℕ) × Acc → Memory.Prog Acc) (env : Env) (idx : ℕ) (acc : Acc)
    (s : Memory.State) :
    memoryCost (forRangeFoldStep body (env, (idx, acc))) s =
      memoryCost (body ((env, idx), acc)) s := by
  simp [forRangeFoldStep, client_simps]

/-- Execute `acc ← body ((env, k), acc)` sequentially for `k = 0, 1, …, n - 1`, starting from `init`
and returning the final accumulator. -/
def forRangeFoldProg {Env Acc : Type} (body : (Env × ℕ) × Acc → Memory.Prog Acc)
    (env : Env) (n : ℕ) (init : Acc) : Memory.Prog Acc := do
  let res ← iterate (forRangeFoldStep body) env n (0, init)
  pure res.2

/-- Step-by-step word-width safety domain for `forRangeFoldProg body env n init`: each reached step
`(k, acc)` for `k < n` satisfies `bodySafe w ((env, k), acc)`. Counter increments `k + 1 ≤ n` are
guaranteed to fit from the word-encoded input bound `n` inside `realizes_forRangeFoldProg`. -/
def forRangeFoldSafe {Env Acc : Type} (body : (Env × ℕ) × Acc → Memory.Prog Acc)
    (bodySafe : ℕ → (Env × ℕ) × Acc → Memory.State → Prop)
    (w : ℕ) (env : Env) (n : ℕ) (init : Acc) (s : Memory.State) : Prop :=
  iterationSafe (forRangeFoldStep body)
    (fun w (e, (idx, acc)) t => bodySafe w ((e, idx), acc) t) w env n (0, init) s

/-- Total-interpreter invariant induction for `forRangeFoldProg`: if `inv k acc t` holds at
`k = 0` and is preserved across each step `k < n`, then `inv n` holds on the final accumulator
and state without frontier or admissibility preconditions. -/
theorem forRangeFoldProg_inv {Env Acc : Type}
    {body : (Env × ℕ) × Acc → Memory.Prog Acc} {env : Env} {n : ℕ} {init : Acc} {s : Memory.State}
    (inv : ℕ → Acc → Memory.State → Prop) (h₀ : inv 0 init s)
    (hstep : ∀ k < n, ∀ acc t, inv k acc t →
      inv (k + 1) ((Memory.spec 0).clientResult t (body ((env, k), acc)))
        ((Memory.spec 0).clientState t (body ((env, k), acc)))) :
    inv n ((Memory.spec 0).clientResult s (forRangeFoldProg body env n init))
      ((Memory.spec 0).clientState s (forRangeFoldProg body env n init)) := by
  unfold forRangeFoldProg
  rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
    StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  exact (iterate_fst_inv (forRangeFoldStep body) env n inv
    (fun k hk acc t hi => by
      have := hstep k hk acc t hi
      grind)
    init s h₀).2

/-- When `body` leaves memory unchanged, `forRangeFoldProg body` leaves memory unchanged in the
total interpreter. -/
theorem forRangeFoldProg_state {Env Acc : Type} {body : (Env × ℕ) × Acc → Memory.Prog Acc}
    {env : Env} (hro : ∀ k acc t, (Memory.spec 0).clientState t (body ((env, k), acc)) = t)
    (n : ℕ) (init : Acc) (s : Memory.State) :
    (Memory.spec 0).clientState s (forRangeFoldProg body env n init) = s :=
  forRangeFoldProg_inv (fun _ _ t => t = s) rfl fun k _ acc t ht => ht ▸ hro k acc t

/-- Exact memory cost of `forRangeFoldProg body env n init` when every step costs `c`. -/
theorem memoryCost_forRangeFoldProg_eq {Env Acc : Type}
    {body : (Env × ℕ) × Acc → Memory.Prog Acc} {env : Env} {c : ℕ}
    (hstep : ∀ k acc t, memoryCost (body ((env, k), acc)) t = c)
    (n : ℕ) (init : Acc) (s : Memory.State) :
    memoryCost (forRangeFoldProg body env n init) s = c * n := by
  unfold forRangeFoldProg
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  exact memoryCost_iterate_eq_of (forRangeFoldStep body) c env
    (fun ⟨idx, acc⟩ t => by simp [hstep])
    n (0, init) s

/-- Total-interpreter memory cost bound for `forRangeFoldProg body`: at most `c * n` when an
invariant `inv k acc t` holds along the run and caps each step `k < n` by `c`. -/
theorem memoryCost_forRangeFoldProg_le {Env Acc : Type}
    {body : (Env × ℕ) × Acc → Memory.Prog Acc} {env : Env} {c : ℕ}
    {n : ℕ} {init : Acc} {s : Memory.State}
    (inv : ℕ → Acc → Memory.State → Prop) (h₀ : inv 0 init s)
    (hstep : ∀ k < n, ∀ acc t, inv k acc t →
      memoryCost (body ((env, k), acc)) t ≤ c ∧
        inv (k + 1) ((Memory.spec 0).clientResult t (body ((env, k), acc)))
          ((Memory.spec 0).clientState t (body ((env, k), acc)))) :
    memoryCost (forRangeFoldProg body env n init) s ≤ c * n := by
  unfold forRangeFoldProg
  rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
  simpa only [Nat.add_zero] using memoryCost_iterate_le_potential (forRangeFoldStep body) env
    (fun rem (st : ℕ × Acc) t => st.1 + rem = n ∧ inv st.1 st.2 t) (fun _ _ => 0) c
    (fun rem ⟨idx, acc⟩ t ⟨hsum, hi⟩ => by
      obtain ⟨hc, hi'⟩ := hstep idx (by omega) acc t hi
      grind)
    n (0, init) s ⟨Nat.zero_add n, h₀⟩

/-- Standalone `ValidHistory` induction for `forRangeFoldProg body env n init`: if `inv k acc t`
holds at `k = 0` and implies both `ValidHistory` and invariant preservation at every step `k < n`,
the full loop has a valid memory history without requiring a uniform step-cost bound. -/
theorem validHistory_forRangeFoldProg {Env Acc : Type}
    {body : (Env × ℕ) × Acc → Memory.Prog Acc} {w : ℕ} {env : Env} {n : ℕ} {init : Acc}
    {s : Memory.State} (inv : ℕ → Acc → Memory.State → Prop) (h₀ : inv 0 init s)
    (hstep : ∀ k < n, ∀ acc t, inv k acc t →
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (body ((env, k), acc))) ∧
        inv (k + 1) ((Memory.spec 0).clientResult t (body ((env, k), acc)))
          ((Memory.spec 0).clientState t (body ((env, k), acc)))) :
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (forRangeFoldProg body env n init)) := by
  unfold forRangeFoldProg
  refine validHistory_bind_step ?_ (validHistory_pure w _ _)
  suffices ∀ rem idx acc t, idx + rem = n → inv idx acc t →
      (Memory.spec w).ValidHistory t
        ((Memory.spec w).clientHistory t (iterate (forRangeFoldStep body) env rem (idx, acc))) from
    this n 0 init s (Nat.zero_add n) h₀
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _; exact validHistory_pure w _ _
  | succ rem ih =>
    intro idx acc t hsum hi
    obtain ⟨hvh, hi'⟩ := hstep idx (by omega) acc t hi
    refine validHistory_bind_step (validHistory_bind_step hvh (validHistory_pure w _ _)) ?_
    rw [clientResult_forRangeFoldStep, clientState_forRangeFoldStep]
    exact ih (idx + 1) _ _ (by omega) hi'

/-- Forward invariant induction for `forRangeFoldSafe`: given an invariant `inv k acc t` holding at
`k = 0` that implies `bodySafe w ((env, k), acc) t` and is preserved across each step `k < n`, the
full loop is step-safe. -/
theorem forRangeFoldSafe_of_inv {Env Acc : Type}
    {body : (Env × ℕ) × Acc → Memory.Prog Acc}
    {bodySafe : ℕ → (Env × ℕ) × Acc → Memory.State → Prop}
    {w : ℕ} {env : Env} {n : ℕ} {init : Acc} {s : Memory.State}
    (inv : ℕ → Acc → Memory.State → Prop) (h₀ : inv 0 init s)
    (hstep : ∀ k < n, ∀ acc t, inv k acc t →
      bodySafe w ((env, k), acc) t ∧
        inv (k + 1) ((Memory.spec 0).clientResult t (body ((env, k), acc)))
          ((Memory.spec 0).clientState t (body ((env, k), acc)))) :
    forRangeFoldSafe body bodySafe w env n init s := by
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : ℕ × Acc) t => st.1 + rem = n ∧ inv st.1 st.2 t)
    (fun rem ⟨idx, acc⟩ t ⟨hsum, hinv⟩ => ?_) ⟨Nat.zero_add n, h₀⟩
  obtain ⟨hbs, hinv'⟩ := hstep idx (by omega) acc t hinv
  grind

/-- Paired safety and framed triple specification for `forRangeFoldProg body env n init`: each step
`k < n` receives the invariant `inv k acc t` and cumulative frame `Memory.Modifies S s t`,
discharges `bodySafe w ((env, k), acc) t`, costs at most `c`, and establishes `inv (k + 1) acc' t'`;
the full loop establishes both `forRangeFoldSafe` and a framed triple of cost `c * n` with
modifies-region `S`. -/
theorem forRangeFoldProg_framed {Env Acc : Type}
    {body : (Env × ℕ) × Acc → Memory.Prog Acc}
    {bodySafe : ℕ → (Env × ℕ) × Acc → Memory.State → Prop}
    {w c : ℕ} {S : Set ℕ} {env : Env} {n : ℕ} {init : Acc} {s : Memory.State}
    {Q : Acc → Memory.State → Prop}
    (inv : ℕ → Acc → Memory.State → Prop) (h₀ : inv 0 init s)
    (hstep : ∀ k < n, ∀ acc t, inv k acc t → Memory.Modifies S s t →
      bodySafe w ((env, k), acc) t ∧
        Memory.FramedTriple w t (body ((env, k), acc)) c S (inv (k + 1)))
    (hpost : ∀ acc t, inv n acc t → Memory.Modifies S s t → Q acc t) :
    forRangeFoldSafe body bodySafe w env n init s ∧
      Memory.FramedTriple w s (forRangeFoldProg body env n init) (c * n) S Q := by
  obtain ⟨hsafe, hloop⟩ := Memory.FramedTriple.iterate (w := w) (s := s) (c := c) (S := S)
    (body := forRangeFoldStep body)
    (safe := fun w (e, (idx, acc)) t => bodySafe w ((e, idx), acc) t)
    (d := env) (n := n) (a₀ := (0, init)) (Q := fun st t => Q st.2 t)
    (fun k st t => st.1 = k ∧ inv k st.2 t) ⟨rfl, h₀⟩
    (fun k hk ⟨idx, acc⟩ t ⟨hidx, hinv⟩ hmod => by
      dsimp only at hidx hinv
      subst hidx
      obtain ⟨hbs, hs⟩ := hstep idx hk acc t hinv hmod
      refine ⟨hbs, ?_⟩
      dsimp only [forRangeFoldStep]
      framed_triple
      exact ⟨rfl, clientResult_width _ _ _ ▸ clientState_width _ _ _ ▸ hs.post⟩)
    fun _ t h hmod => hpost _ t h.2 hmod
  refine ⟨hsafe, ?_⟩
  unfold forRangeFoldProg
  framed_triple
  exact clientResult_width _ _ _ ▸ clientState_width _ _ _ ▸ hloop.post

/-- Standalone framed triple specification for `forRangeFoldProg body env n init` without a
realization safety predicate, for loops whose realization is proved separately via
`forRangeFoldSafe_of_inv`. -/
theorem forRangeFoldProg_framed_triple {Env Acc : Type}
    {body : (Env × ℕ) × Acc → Memory.Prog Acc}
    {w c : ℕ} {S : Set ℕ} {env : Env} {n : ℕ} {init : Acc} {s : Memory.State}
    {Q : Acc → Memory.State → Prop}
    (inv : ℕ → Acc → Memory.State → Prop) (h₀ : inv 0 init s)
    (hstep : ∀ k < n, ∀ acc t, inv k acc t → Memory.Modifies S s t →
      Memory.FramedTriple w t (body ((env, k), acc)) c S (inv (k + 1)))
    (hpost : ∀ acc t, inv n acc t → Memory.Modifies S s t → Q acc t) :
    Memory.FramedTriple w s (forRangeFoldProg body env n init) (c * n) S Q :=
  (forRangeFoldProg_framed (bodySafe := fun _ _ _ => True) inv h₀
    (fun k hk acc t hi hm => ⟨trivial, hstep k hk acc t hi hm⟩) hpost).2

private theorem realizes_forRangeFoldStep {Env Acc : Type} [WordEncoding Env] [WordEncoding Acc]
    {body : (Env × ℕ) × Acc → Memory.Prog Acc}
    {bodySafe : ℕ → (Env × ℕ) × Acc → Memory.State → Prop}
    (hbody : Realizes .exact body WordEncoding.encode WordEncoding.encode
      bodySafe (fun _ _ => 0)) :
    Realizes .exact (forRangeFoldStep body) WordEncoding.encode WordEncoding.encode
      (fun w (e, (idx, acc)) t => bodySafe w ((e, idx), acc) t ∧ Fits w (idx + 1))
      (fun _ _ => 0) := by
  have hBody := ((Wire.fst.prod (Wire.fst.comp Wire.snd)).prod (Wire.snd.comp Wire.snd)).realizes
    hbody
  have hAdv := ((Wire.addConst (ε := (Env × ℕ × Acc) × Acc)
      (Wire.fst.comp (Wire.snd.comp Wire.fst)) 1).bind₀
    (Wire.pureWire (Wire.snd.prod (Wire.snd.comp Wire.fst)))).congr fun _ => rfl
  exact (hBody.bind₀ hAdv).consequence_valid fun _ _ _ _ _ _ h => ⟨h.1, h.2, trivial⟩

/-- Uniform `Realizes .exact` certificate (`work = 0`) for `forRangeFoldProg body` over its
`forRangeFoldSafe` domain. -/
theorem realizes_forRangeFoldProg {Env Acc : Type} [WordEncoding Env] [WordEncoding Acc]
    {body : (Env × ℕ) × Acc → Memory.Prog Acc}
    {bodySafe : ℕ → (Env × ℕ) × Acc → Memory.State → Prop}
    (hbody : Realizes .exact body WordEncoding.encode WordEncoding.encode bodySafe (fun _ _ => 0))
    (hquery : ∀ x t, 1 ≤ memoryCost (body x) t) :
    Realizes .exact (fun ((env, n), init) => forRangeFoldProg body env n init)
      WordEncoding.encode WordEncoding.encode
      (fun w ((env, n), init) s => forRangeFoldSafe body bodySafe w env n init s)
      (fun _ _ => 0) := by
  have hloop := Realizes.iterate₀ WordEncoding.encode WordEncoding.encode
    (realizes_forRangeFoldStep hbody) fun ⟨_, (_, _)⟩ s => by
      simpa using hquery _ s
  have hLoop := (((Wire.fst.comp (Wire.fst.comp Wire.fst)).prod
    (Wire.snd.prod (Wire.snd.comp Wire.fst))).prod
    (Wire.snd.comp (Wire.fst.comp Wire.fst))).realizes hloop
  have hComb := ((Wire.pureConst 0).bind₀
    (hLoop.bind₀ (Wire.pureWire (Wire.snd.comp Wire.snd)))).congr fun _ => rfl
  refine hComb.consequence_valid fun w ((env, n), init) s hwords _ _ hsafe =>
    ⟨fits_zero w, ?_, trivial⟩
  have hfit : Fits w n := by
    have := hwords ((Wire.snd.comp Wire.fst).ix 0)
    grind
  refine iterationSafe_of_stepInv _ _ w _
    (fun rem (st : ℕ × Acc) t => st.1 + rem = n ∧
      iterationSafe (forRangeFoldStep body)
        (fun w (e, (idx, acc)) t => bodySafe w ((e, idx), acc) t) w env rem st t)
    (fun rem ⟨idx, acc⟩ t ⟨hsum, hbs, hnext⟩ => ⟨⟨hbs, by fits⟩, by grind, hnext⟩)
    ⟨Nat.zero_add n, hsafe⟩

end Cslib.WordRAM.Realization
