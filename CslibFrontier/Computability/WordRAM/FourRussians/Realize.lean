/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.FourRussians.Lowering
public import CslibFrontier.Computability.WordRAM.Realization.Absorb
public import CslibFrontier.DataStructure.Memory.TripleFrame
import Mathlib.Tactic.FinCases

/-!
# `Memory.Prog` Intrinsic Realization for Four-Russians Bit Operations

Original Word-RAM infrastructure connecting `Memory.Prog` clients to `extendBitOps` and
`MixedOpFamily` bases. A pure bit operation `f : BitOp` is wrapped as a non-exposed named
`Memory.Prog` primitive `bitOpProg f` (returning `0` outside `x < 2 ^ k` with zero memory cost and
empty modification frame) so that `realize` matches its `RealizesBounded` certificate as a method
call rather than unfolding it as a bare `pure`.

Because `RealizesBounded` quantifies its code emitter before the word width `w`, a fixed-cap basis
`F.toBasis .standard (some Lc) (some Lf)` suffices when `Lc` and `Lf` are fixed, whereas
width-dependent caps such as `Lf = w` are packaged into `MixedOpFamily.toWidthBasis` using
monotone cap functions `Lc Lf : ℕ → ℕ`. A single `RealizesBounded` certificate over `toWidthBasis`
then transfers via `MixedOpFamily.uncapWidthSim` and
`MixedOpFamily.execBounded_capMixedCode_of_widthBasis` to one fixed uncapped program running under
`capMixedCode (Lc w) (Lf w)` at every word width `w`. Callers needing unbounded `Realizes` apply
`RealizesBounded.toRealizes`.

## Main definitions

* `Cslib.WordRAM.FourRussians.bitOpProg`: zero-memory-cost `Memory.Prog` wrapper for a `BitOp`,
  with `Memory.spec` interface `clientResult_bitOpProg`, `clientState_bitOpProg`,
  `memoryCost_bitOpProg`, `validHistory_bitOpProg`, and `bitOpProg_spec`.
* `Cslib.WordRAM.FourRussians.BitOpPre`: minimal entry precondition (optional width cap,
  `x < 2 ^ k`, and output word fit) for emitting a single `extendBitOps` ALU instruction.
* `Cslib.WordRAM.FourRussians.MixedOpFamily.baseHom`: canonical inclusion homomorphism from `B`
  into `F.toBasis B capC? capF?`.
* `Cslib.WordRAM.FourRussians.MixedOpFamily.toWidthBasis`,
  `Cslib.WordRAM.FourRussians.MixedOpFamily.baseHomWidth`,
  `Cslib.WordRAM.FourRussians.MixedOpFamily.uncapWidthSim`: monotone width-indexed cap basis for a
  `MixedOpFamily`, its base-basis inclusion, and its cap-forgetting simulation into
  `F.toBasis B none none`.

## Main results

* `Cslib.WordRAM.FourRussians.realizesBounded_bitOp`: width-blind frontier-bounded realization
  (`work = 0`) of `bitOpProg (ops i)` in `extendBitOps B ops caps?`, witnessed by one `.alu`
  instruction.
* `Cslib.WordRAM.FourRussians.MixedOpFamily.realizesBounded_compat`,
  `Cslib.WordRAM.FourRussians.MixedOpFamily.realizesBounded_friendly`: specializations of
  `realizesBounded_bitOp` to compatible and friendly entries of `F.toBasis B capC? capF?`.
* `Cslib.WordRAM.FourRussians.MixedOpFamily.realizesBounded_widthCompat`,
  `Cslib.WordRAM.FourRussians.MixedOpFamily.realizesBounded_widthFriendly`: frontier-bounded
  realizations of compatible and friendly entries in `F.toWidthBasis`.
* `Cslib.WordRAM.FourRussians.MixedOpFamily.execBounded_capMixedCode_of_widthBasis`: transfers a
  frontier-bounded execution in `F.toWidthBasis` to `capMixedCode (Lc w) (Lf w)` applied to the
  single width-independent uncapped program.

## Implementation notes

`clientState_bitOpProg` intentionally omits `@[simp]` because `StateTransitionSpec.clientState`
unfolds to a `match` on `runClient` (see `CslibFrontier/DataStructure/StateTransition.lean`),
matching `CslibFrontier/Computability/WordRAM/Realization/SubSatProg.lean`.
-/

public section

namespace Cslib.WordRAM.FourRussians

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure

/-! ## Pure `Memory.Prog` intrinsic and `Memory.spec` interface -/

/-- Pure zero-memory-cost `Memory.Prog` intrinsic evaluating `f` on `(k, x)` when `x < 2 ^ k`, and
returning `0` otherwise. Kept as a non-exposed `def` so `realize` matches its realization
certificate instead of treating it as a bare `pure`. -/
def bitOpProg (f : BitOp) (p : ℕ × ℕ) : Memory.Prog ℕ :=
  pure (if h : p.2 < 2 ^ p.1 then f p.1 ⟨p.2, h⟩ else 0)

/-- `bitOpProg f (k, x)` returns `f k ⟨x, h⟩` when `x < 2 ^ k`, and `0` otherwise. -/
@[simp, client_simps] theorem clientResult_bitOpProg (f : BitOp) (w k x : ℕ) (s : Memory.State) :
    (Memory.spec w).clientResult s (bitOpProg f (k, x)) =
      if h : x < 2 ^ k then f k ⟨x, h⟩ else 0 :=
  Eq.trans rfl rfl

/-- `bitOpProg` leaves the memory state unchanged. -/
theorem clientState_bitOpProg (f : BitOp) (w : ℕ) (p : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec w).clientState s (bitOpProg f p) = s :=
  Eq.trans rfl rfl

/-- `bitOpProg` issues zero memory operations. -/
@[simp, client_simps] theorem memoryCost_bitOpProg (f : BitOp) (p : ℕ × ℕ) (s : Memory.State) :
    memoryCost (bitOpProg f p) s = 0 :=
  Eq.trans rfl rfl

/-- `bitOpProg` is unconditionally history-admissible at every word width `w`. -/
theorem validHistory_bitOpProg (f : BitOp) {w : ℕ} (p : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (bitOpProg f p)) :=
  trivial

/-- Framed specification for `bitOpProg`: zero memory cost, empty modification set, result
`f k ⟨x, h⟩` when `x < 2 ^ k` (else `0`), and unchanged memory state, ordered result-first to match
`Memory.FramedTriple.call_eq`. -/
theorem bitOpProg_spec (f : BitOp) (w k x : ℕ) (s : Memory.State) :
    Memory.FramedTriple w s (bitOpProg f (k, x)) 0 ∅ fun res s' =>
      res = (if h : x < 2 ^ k then f k ⟨x, h⟩ else 0) ∧ s' = s :=
  Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-! ## Entry precondition and single-instruction realization -/

/-- Entry precondition for realizing `bitOpProg f` via a single `extendBitOps` ALU instruction with
optional width cap `cap?`: `p.1` satisfies `cap?`, `p.2 < 2 ^ p.1`, and the result fits in `w`
bits. Input-word fits and `Memory.WellFormed` are omitted because `RealizesBounded` supplies them
from the bounded entry state. -/
@[expose] def BitOpPre (f : BitOp) (cap? : Option ℕ) (w : ℕ) (p : ℕ × ℕ) : Prop :=
  (∀ kMax, cap? = some kMax → p.1 ≤ kMax) ∧
    ∃ hx : p.2 < 2 ^ p.1, Fits w (f p.1 ⟨p.2, hx⟩)

private theorem realizesBounded_bitOp_of_interp {B : Basis} (op : B.Op)
    (har : B.Arity op = 2) (hnw : ¬B.ReadsWidth op)
    (f : BitOp) (cap? : ℕ → Option ℕ)
    (hinterp : ∀ w k x, (∀ kMax, cap? w = some kMax → k ≤ kMax) →
      ∀ hx : x < 2 ^ k,
        B.interp w op (fun j => (![k, x] : Fin 2 → ℕ) (Fin.cast har j)) = some (f k ⟨x, hx⟩)) :
    RealizesBounded B (bitOpProg f)
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w p _ => BitOpPre f (cap? w) w p) (fun _ _ => 0) := by
  refine ⟨0, 1, fun _ src tmp => .op (.alu op (tmp 0) fun j => src (Fin.cast har j)), ?_⟩
  intro r frontier src tmp _ _ hf _
  refine ⟨hnw, fun w d x _ hin hsafe _ => ?_⟩
  rcases d with ⟨k, v⟩
  obtain ⟨hcap, hv, hfit⟩ := hsafe
  have hargs : (x.regs ∘ fun j => src (Fin.cast har j)) =
      fun j => (![k, v] : Fin 2 → ℕ) (Fin.cast har j) := by
    funext j
    have hj := congrFun hin (Fin.cast har j)
    simp only [Function.comp_apply] at hj ⊢
    generalize Fin.cast har j = u at hj ⊢
    fin_cases u <;> exact hj
  let y := x.set (tmp 0) (f k ⟨v, hv⟩)
  have he : ExecBounded w (y.regs frontier)
      (.op (.alu op (tmp 0) fun j => src (Fin.cast har j))) x y 1 :=
    ExecBounded.alu (hargs.symm ▸ hinterp w k v hcap hv) hfit
  refine ⟨y, he.mono (by simp), ?_, ?_, fun j _ htmp => Function.update_of_ne (htmp 0).symm _ _⟩
  · rw [clientState_bitOpProg]
    exact Memory.State.ext rfl (Function.update_of_ne (hf 0).symm _ _)
  · intro j
    rw [Fin.eq_zero j, clientResult_bitOpProg, dite_eq_left_of_eq_true (eq_true hv)]
    exact Function.update_self _ _ _

/-- Width-blind frontier-bounded realization (`work = 0`) of `bitOpProg (ops i)` in
`extendBitOps B ops caps?`, witnessed by a single `.alu (.inr i)` instruction with zero auxiliary
scratch (`n = 0`, `C = 1`). Apply `RealizesBounded.toRealizes` when only `Realizes` is needed. -/
theorem realizesBounded_bitOp (B : Basis) {q : ℕ} (ops : Fin q → BitOp) (i : Fin q)
    (caps? : Fin q → Option ℕ := fun _ => none) :
    RealizesBounded (extendBitOps B ops caps?) (bitOpProg (ops i))
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w p _ => BitOpPre (ops i) (caps? i) w p) (fun _ _ => 0) :=
  realizesBounded_bitOp_of_interp (B := extendBitOps B ops caps?) (.inr i) rfl id
    (ops i) (fun _ => caps? i) fun _ _ _ hcap hx => extendBitOps_interp_inr_eq hcap hx

/-! ## `MixedOpFamily.toBasis` helpers -/

namespace MixedOpFamily

/-- Canonical inclusion homomorphism from `B` into `F.toBasis B capC? capF?`. -/
abbrev baseHom (F : MixedOpFamily) (B : Basis := .standard)
    (capC? capF? : Option ℕ := none) : B.Hom (F.toBasis B capC? capF?) :=
  baseHomExtendBitOps B (Fin.addCases F.compat F.friendly)
    (Fin.addCases (fun _ => capC?) (fun _ => capF?))

/-- Frontier-bounded realization of compatible operation `F.compat i` in
`F.toBasis B capC? capF?`. -/
theorem realizesBounded_compat (F : MixedOpFamily) (i : Fin F.qCompat)
    (B : Basis := .standard) (capC? capF? : Option ℕ := none) :
    RealizesBounded (F.toBasis B capC? capF?) (bitOpProg (F.compat i))
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w p _ => BitOpPre (F.compat i) capC? w p) (fun _ _ => 0) := by
  have h := realizesBounded_bitOp B (Fin.addCases F.compat F.friendly)
    (Fin.castAdd F.qFriendly i) (Fin.addCases (fun _ => capC?) (fun _ => capF?))
  simpa only [Fin.addCases_left] using h

/-- Frontier-bounded realization of friendly operation `F.friendly j` in
`F.toBasis B capC? capF?`. -/
theorem realizesBounded_friendly (F : MixedOpFamily) (j : Fin F.qFriendly)
    (B : Basis := .standard) (capC? capF? : Option ℕ := none) :
    RealizesBounded (F.toBasis B capC? capF?) (bitOpProg (F.friendly j))
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w p _ => BitOpPre (F.friendly j) capF? w p) (fun _ _ => 0) := by
  have h := realizesBounded_bitOp B (Fin.addCases F.compat F.friendly)
    (Fin.natAdd F.qCompat j) (Fin.addCases (fun _ => capC?) (fun _ => capF?))
  simpa only [Fin.addCases_right] using h

/-! ## Monotone width-indexed cap basis for uniform lowering -/

/-- Basis extending `B` with `F`'s compatible and friendly operations capped at `(Lc w, Lf w)` at
each word width `w`. Monotonicity of `Lc` and `Lf` preserves `Basis.interp_mono_of_not_readsWidth`,
so a single `RealizesBounded` certificate over `toWidthBasis` fixes one emitter before `w` (for
example `Lc = fun _ => 0`, `Lf = id` for full-word friendly lowering). Constant caps
`fun _ => lc`, `fun _ => lf` agree definitionally with `F.toBasis B (some lc) (some lf)`. -/
@[expose] def toWidthBasis (F : MixedOpFamily) (Lc Lf : ℕ → ℕ)
    (hLc : Monotone Lc) (hLf : Monotone Lf) (B : Basis := .standard) : Basis where
  Op := (F.toBasis B none none).Op
  Arity := (F.toBasis B none none).Arity
  decEq := (F.toBasis B none none).decEq
  ReadsWidth := (F.toBasis B none none).ReadsWidth
  decReadsWidth := (F.toBasis B none none).decReadsWidth
  interp w := (F.toBasis B (some (Lc w)) (some (Lf w))).interp w
  interp_mono_of_not_readsWidth f hf {w w'} hw {args v} h hv := by
    cases f with
    | inl g => exact B.interp_mono_of_not_readsWidth g hf hw h hv
    | inr i =>
      obtain ⟨hcap, hx, rfl⟩ := extendBitOps_interp_inr_eq_some.mp h
      refine extendBitOps_interp_inr_eq_some.mpr ⟨fun kMax hk => ?_, hx, rfl⟩
      cases i using Fin.addCases with
      | left _ =>
        exact (hcap (Lc w) (by simp)).trans (Option.some.inj (by simpa using hk) ▸ hLc hw)
      | right _ =>
        exact (hcap (Lf w) (by simp)).trans (Option.some.inj (by simpa using hk) ▸ hLf hw)

/-- Canonical inclusion homomorphism from `B` into `F.toWidthBasis Lc Lf hLc hLf B`. -/
@[expose] def baseHomWidth (F : MixedOpFamily) (Lc Lf : ℕ → ℕ)
    (hLc : Monotone Lc) (hLf : Monotone Lf) (B : Basis := .standard) :
    B.Hom (F.toWidthBasis Lc Lf hLc hLf B) where
  toFun := Sum.inl
  arity_eq _ := rfl
  preserves _ _ _ := rfl
  readsWidth_of_map _ h := h

private theorem realizesBounded_widthOp (F : MixedOpFamily)
    (i : Fin (F.qCompat + F.qFriendly)) (Lc Lf : ℕ → ℕ)
    (hLc : Monotone Lc) (hLf : Monotone Lf) (B : Basis) :
    RealizesBounded (F.toWidthBasis Lc Lf hLc hLf B)
      (bitOpProg (Fin.addCases F.compat F.friendly i))
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w p _ => BitOpPre (Fin.addCases F.compat F.friendly i)
        (Fin.addCases (fun _ => some (Lc w)) (fun _ => some (Lf w)) i) w p)
      (fun _ _ => 0) :=
  realizesBounded_bitOp_of_interp (B := F.toWidthBasis Lc Lf hLc hLf B)
    (.inr i) rfl id _ _ fun w k x hcap hx => by
      change (extendBitOps B (Fin.addCases F.compat F.friendly)
        (Fin.addCases (fun _ => some (Lc w)) (fun _ => some (Lf w)))).interp
        w (.inr i) ![k, x] = _
      exact extendBitOps_interp_inr_eq hcap hx

/-- Frontier-bounded realization of compatible operation `F.compat i` in
`F.toWidthBasis Lc Lf hLc hLf B`, enforcing `k ≤ Lc w` at each word width `w`. -/
theorem realizesBounded_widthCompat (F : MixedOpFamily) (i : Fin F.qCompat)
    (Lc Lf : ℕ → ℕ) (hLc : Monotone Lc) (hLf : Monotone Lf) (B : Basis := .standard) :
    RealizesBounded (F.toWidthBasis Lc Lf hLc hLf B) (bitOpProg (F.compat i))
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w p _ => BitOpPre (F.compat i) (some (Lc w)) w p) (fun _ _ => 0) := by
  simpa only [Fin.addCases_left] using
    F.realizesBounded_widthOp (Fin.castAdd F.qFriendly i) Lc Lf hLc hLf B

/-- Frontier-bounded realization of friendly operation `F.friendly j` in
`F.toWidthBasis Lc Lf hLc hLf B`, enforcing `k ≤ Lf w` at each word width `w`. -/
theorem realizesBounded_widthFriendly (F : MixedOpFamily) (j : Fin F.qFriendly)
    (Lc Lf : ℕ → ℕ) (hLc : Monotone Lc) (hLf : Monotone Lf) (B : Basis := .standard) :
    RealizesBounded (F.toWidthBasis Lc Lf hLc hLf B) (bitOpProg (F.friendly j))
      (WordEncoding.encode (α := ℕ × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w p _ => BitOpPre (F.friendly j) (some (Lf w)) w p) (fun _ _ => 0) := by
  simpa only [Fin.addCases_right] using
    F.realizesBounded_widthOp (Fin.natAdd F.qCompat j) Lc Lf hLc hLf B

/-- Cap-forgetting simulation sending `F.toWidthBasis Lc Lf hLc hLf B` into the uncapped basis
`F.toBasis B none none` without changing operation symbols, preserving `¬ReadsWidth` and
`IsRandFree` via `Code.mapSimulates`. -/
@[expose] def uncapWidthSim (F : MixedOpFamily) (Lc Lf : ℕ → ℕ)
    (hLc : Monotone Lc) (hLf : Monotone Lf) (B : Basis := .standard) :
    (F.toWidthBasis Lc Lf hLc hLf B).Simulates (F.toBasis B none none) where
  toFun := id
  arity_eq _ := rfl
  eval_some w f args {v} h := by
    cases f with
    | inl _ => exact h
    | inr i =>
      dsimp only [toWidthBasis, MixedOpFamily.toBasis] at h ⊢
      obtain ⟨_, hx, rfl⟩ := extendBitOps_interp_inr_eq_some.mp h
      exact extendBitOps_interp_inr_eq_some.mpr
        ⟨fun _ hc => by cases i using Fin.addCases <;> simp at hc, hx, rfl⟩
  readsWidth_of_map _ h := h

/-- A frontier-bounded execution at width `w` in `F.toWidthBasis Lc Lf hLc hLf B` transfers with
the same bound and step count to `capMixedCode (Lc w) (Lf w)` applied to the width-independent
uncapped program `c.mapSimulates (F.uncapWidthSim ...)`. -/
theorem execBounded_capMixedCode_of_widthBasis (F : MixedOpFamily)
    {Lc Lf : ℕ → ℕ} {hLc : Monotone Lc} {hLf : Monotone Lf} {B : Basis}
    {r w M T : ℕ} {c : Code (F.toWidthBasis Lc Lf hLc hLf B) r} {x y : Data r}
    (h : ExecBounded w M c x y T) :
    ExecBounded w M
      (capMixedCode (Lc w) (Lf w) (c.mapSimulates (F.uncapWidthSim Lc Lf hLc hLf B))) x y T := by
  obtain ⟨n, hn, he⟩ := h
  refine ⟨n, hn, ?_⟩
  clear hn
  induction he with
  | skip => exact .skip
  | @op o _ _ hb ho =>
    cases o with
    | const _ _ | copy _ _ | load _ _ | store _ _ => exact .op hb ho
    | alu f _ _ =>
      cases f with
      | inl _ => exact .op hb ho
      | inr _ => exact .op hb ho
  | seq _ _ ih₁ ih₂ => exact ih₁.seq ih₂
  | branch_pos hc _ ih => exact .branch_pos hc ih
  | branch_neg hc _ ih => exact .branch_neg hc ih
  | loop_exit hc => exact .loop_exit hc
  | loop_iter hc _ _ ihb ihl => exact .loop_iter hc ihb ihl
  | loopUntil_exit hc => exact .loopUntil_exit hc
  | loopUntil_iter hc _ _ ihb ihl => exact .loopUntil_iter hc ihb ihl

end MixedOpFamily

end Cslib.WordRAM.FourRussians

end
