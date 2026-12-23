/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.Scan
import CslibFrontier.Computability.WordRAM.Realization.ArrayScan
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Tactic.Realize

/-!
# Bit-mask bag projection and restriction scans (`keyMaskProg`, `restrictMaskProg`)

This module certifies the Word-RAM bit-mask transfer scans between a child bag `LB` and parent bag
`LP`, with no dependency on `MWISInstance`:

* `selMemBagProg` (private): tests selected membership `selMemMask` in a masked bag slice.
* `keyMaskProg`: computes `keyMask LB LP mask` (the parent-bag mask of a child subset) in
  `bagPLen * (bagBLen + 1)` memory operations.
* `restrictMaskProg`: computes `restrictMask LB LP mask` (the restriction of a parent mask to
  vertices also in `LB`) in `bagPLen * (bagBLen + 1)` memory operations.

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.MaskTransArgs`: register arguments shared by
  `keyMaskProg` and `restrictMaskProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.keyMaskProg`: child-to-parent mask transfer scan.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.restrictMaskProg`: parent-to-child mask restriction
  scan.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.keyMask_lt_two_pow`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.restrictMask_lt_two_pow`: `2 ^ |LP|` range bounds.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.keyMaskProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.keyMaskProg_realizes`: correctness and realization of
  `keyMaskProg`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.restrictMaskProg_spec`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.restrictMaskProg_realizes`: correctness and
  realization of `restrictMaskProg`.
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-! ### `2 ^ |LP|` range bounds for `keyMask` and `restrictMask` -/

/-- `keyMask LB LP t` always lies in `0 .. 2 ^ LP.length - 1`. -/
theorem keyMask_lt_two_pow (LB LP : List ℕ) (t : ℕ) : keyMask LB LP t < 2 ^ LP.length :=
  keyMask_eq_toMask LB LP t ▸ toMask_lt LP (ofMask LB t)

/-- `restrictMask LB LP s` always lies in `0 .. 2 ^ LP.length - 1`
(without requiring `LP.Nodup`). -/
theorem restrictMask_lt_two_pow (LB LP : List ℕ) (s : ℕ) :
    restrictMask LB LP s < 2 ^ LP.length := by
  induction LP generalizing s with
  | nil => simp [restrictMask]
  | cons u rest ih =>
    have hrec := ih (s / 2)
    simp only [restrictMask, List.length_cons, Nat.pow_succ]
    by_cases hbit : s % 2 = 1 <;> by_cases hin : u ∈ LB <;> simp [hbit, hin] <;> omega

/-! ### Selected-membership scan (`selMemBagProg`) -/

private structure SelMemArgs where
  target : ℕ
  ptr : ℕ
  len : ℕ
  mask : ℕ

private word_enc_structure encSelMemArgs : SelMemArgs where
  target : wordWords, ptr : wordWords, len : wordWords, mask : wordWords

private instance : WordEncoding SelMemArgs := ⟨4, encSelMemArgs⟩

private def selMemFoldFn (target : ℕ) (st : ℕ × ℕ) (u : ℕ) : ℕ × ℕ :=
  (st.1 / 2, if st.1 % 2 = 1 then (if target = u then 1 else st.2) else st.2)

private def selMemStep (p : (ℕ × (ℕ × ℕ)) × ℕ) : Memory.Prog (ℕ × ℕ) :=
  pure (selMemFoldFn p.1.1 p.1.2 p.2)

private def selMemBagProg (args : SelMemArgs) : Memory.Prog ℕ := do
  let res ← arrayFoldProg selMemStep args.target args.ptr args.len (args.mask, 0)
  pure res.2

private theorem selMemBagProg_state (args : SelMemArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (selMemBagProg args) = s := by
  unfold selMemBagProg
  rw [StateTransitionSpec.clientState_bind, arrayFoldProg_state (fun _ _ => rfl),
    StateTransitionSpec.clientState_pure]

private theorem selMemBagProg_spec {w : ℕ} (args : SelMemArgs) {xs : List ℕ} {s : Memory.State}
    (hxs : HoldsIn args.ptr xs s) (hlen : xs.length = args.len) :
    Memory.FramedTriple w s (selMemBagProg args) args.len ∅ fun r t =>
      r = (if selMemMask args.target xs args.mask then 1 else 0) ∧ t = s := by
  have hfold := arrayFoldProg_framed (w := w) (c := 0) (step := selMemStep) (env := args.target)
    (base := args.ptr) (len := args.len) (init := (args.mask, 0)) (s := s)
    (fun k st => (st.2 = 0 ∨ st.2 = 1) ∧
      (st.2 = 1 ∨ selMemMask args.target (xs.drop k) st.1 = true ↔
        selMemMask args.target xs args.mask = true))
    (hlen ▸ hxs.1) ⟨.inl rfl, by simp⟩ fun k hk ⟨curM, found⟩ ⟨hfd, hiff⟩ =>
      Memory.FramedTriple.pure ⟨⟨by
        dsimp only [selMemFoldFn]
        split_ifs <;> omega, by
        dsimp only [selMemFoldFn]
        rw [hxs.get k (by omega), ← hiff, List.drop_eq_getElem_cons (i := k) (by omega)]
        dsimp only [selMemMask]
        rcases hfd with rfl | rfl <;> by_cases hb : curM % 2 = 1 <;>
          by_cases he : args.target = xs[k] <;> simp [hb, he, -selMemMask_eq_decide]⟩, rfl⟩
  unfold selMemBagProg
  refine Memory.FramedTriple.mono (Memory.FramedTriple.call (c₂ := 0) hfold subset_rfl
    fun st t ⟨⟨hfd, hiff⟩, ht⟩ _ => Memory.FramedTriple.pure ⟨?_, ht⟩) (by omega) fun _ _ => id
  rw [← hlen, List.drop_length] at hiff
  rcases hfd with h | h <;> simp [h, selMemMask, -selMemMask_eq_decide] at hiff ⊢ <;>
    simp [hiff, -selMemMask_eq_decide]

private theorem selMemBagProg_realizes :
    Realizes .exact selMemBagProg WordEncoding.encode WordEncoding.encode
      (fun w args _ => Fits w 2 ∧ Fits w (args.ptr + args.len))
      (fun _ _ => 0) := by
  have hstep : Realizes .exact selMemStep WordEncoding.encode WordEncoding.encode
      (fun w _ _ => Fits w 2) (fun _ _ => 0) := by
    unfold selMemStep selMemFoldFn
    realize
    all_goals first | decide | fits
  have hfold := realizes_arrayFoldProg (Env := ℕ) (Acc := ℕ × ℕ)
    (pre := fun w (((_, base), len), _) _ => Fits w 2 ∧ Fits w (base + len))
    hstep fun _ _ _ _ _ _ _ ⟨h2, hfit⟩ =>
      ⟨hfit, fun _ _ => True, trivial, fun _ _ _ _ => ⟨h2, rfl, trivial⟩⟩
  unfold selMemBagProg
  realize [hfold]
  · exact h.1
  · exact h.2

/-! ### Parent-bag mask (`keyMaskProg`) -/

/-- Register arguments `(bagBPtr, bagBLen, bagPPtr, bagPLen, mask)` for `keyMaskProg` and
`restrictMaskProg`. -/
structure MaskTransArgs where
  /-- Base memory address of child bag `LB`. -/
  bagBPtr : ℕ
  /-- Length of child bag `LB`. -/
  bagBLen : ℕ
  /-- Base memory address of parent bag `LP`. -/
  bagPPtr : ℕ
  /-- Length of parent bag `LP`. -/
  bagPLen : ℕ
  /-- Input subset bit mask (`t` over `LB` for `keyMaskProg`; `s` over `LP` for
  `restrictMaskProg`). -/
  mask : ℕ

/-- Faithful five-word encoding of `MaskTransArgs`. -/
word_enc_structure encMaskTransArgs : MaskTransArgs where
  bagBPtr : wordWords, bagBLen : wordWords, bagPPtr : wordWords, bagPLen : wordWords,
  mask : wordWords

instance : WordEncoding MaskTransArgs := ⟨5, encMaskTransArgs⟩

private structure KeyMaskEnv where
  bagBPtr : ℕ
  bagBLen : ℕ
  mask : ℕ

private word_enc_structure encKeyMaskEnv : KeyMaskEnv where
  bagBPtr : wordWords, bagBLen : wordWords, mask : wordWords

private instance : WordEncoding KeyMaskEnv := ⟨3, encKeyMaskEnv⟩

private def keyMaskStep (p : (KeyMaskEnv × (ℕ × ℕ)) × ℕ) : Memory.Prog (ℕ × ℕ) := do
  let env := p.1.1
  let (pow2, acc) := p.1.2
  let sel ← selMemBagProg ⟨p.2, env.bagBPtr, env.bagBLen, env.mask⟩
  let addTerm := if sel = 1 then pow2 else 0
  pure (2 * pow2, acc + addTerm)

/-- Compute `keyMask LB LP args.mask` across materialized bag slices `LB` and `LP`. -/
def keyMaskProg (args : MaskTransArgs) : Memory.Prog ℕ := do
  let res ← arrayFoldProg keyMaskStep ⟨args.bagBPtr, args.bagBLen, args.mask⟩
    args.bagPPtr args.bagPLen (1, 0)
  pure res.2

private theorem maskFoldProg_spec {Env Acc : Type} {w : ℕ}
    {step : (Env × Acc) × ℕ → Memory.Prog Acc} {env : Env} {accOf : Acc → ℕ} {init : Acc}
    {args : MaskTransArgs} {LP : List ℕ} {s : Memory.State}
    (hLP : HoldsIn args.bagPPtr LP s) (hlenP : LP.length = args.bagPLen)
    {target : ℕ} {inv : ℕ → Acc → Prop}
    (hinit : inv 0 init)
    (hstep : ∀ k < args.bagPLen, ∀ st, inv k st →
      Memory.FramedTriple w s (step ((env, st), s.mem (args.bagPPtr + k))) args.bagBLen ∅
        fun st' t => inv (k + 1) st' ∧ t = s)
    (hend : ∀ st, inv args.bagPLen st → accOf st = target) :
    let prog : Memory.Prog ℕ := do
      let st ← arrayFoldProg step env args.bagPPtr args.bagPLen init
      pure (accOf st)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    (Memory.spec 0).clientState s prog = s ∧
    (Memory.spec 0).clientResult s prog = target ∧
    memoryCost prog s ≤ args.bagPLen * (args.bagBLen + 1) := by
  have hfold := arrayFoldProg_framed (w := w) (c := args.bagBLen) (step := step)
    (env := env) (base := args.bagPPtr) (len := args.bagPLen) (init := init) (s := s)
    inv (hlenP ▸ hLP.1) hinit hstep
  have hft : Memory.FramedTriple w s
      (do let st ← arrayFoldProg step env args.bagPPtr args.bagPLen init; pure (accOf st))
      (args.bagPLen * (args.bagBLen + 1)) ∅ fun r t => r = target ∧ t = s := by
    framed_triple
    · obtain ⟨h, ht⟩ := (framedTriple_iff_realization.mp hfold).2.2.2
      exact ⟨hend _ h, ht⟩
    · simp only [Nat.add_zero, Nat.mul_comm, le_refl]
  obtain ⟨hv, hc, -, hres, hst⟩ := framedTriple_iff_realization.mp hft
  exact ⟨hv, hst, hres, hc⟩

private theorem keyMaskStep_state (x : (KeyMaskEnv × (ℕ × ℕ)) × ℕ) (t : Memory.State) :
    (Memory.spec 0).clientState t (keyMaskStep x) = t := by
  dsimp only [keyMaskStep]
  rw [StateTransitionSpec.clientState_bind, selMemBagProg_state,
    StateTransitionSpec.clientState_pure]

/-- `keyMaskProg` is read-only and leaves memory unchanged. -/
theorem keyMaskProg_state (args : MaskTransArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (keyMaskProg args) = s := by
  unfold keyMaskProg
  rw [StateTransitionSpec.clientState_bind, arrayFoldProg_state keyMaskStep_state,
    StateTransitionSpec.clientState_pure]

/-- Correctness and `bagPLen * (bagBLen + 1)` memory-cost bound for `keyMaskProg`. -/
theorem keyMaskProg_spec {w : ℕ} (args : MaskTransArgs) {LB LP : List ℕ}
    {s : Memory.State}
    (hLB : HoldsIn args.bagBPtr LB s) (hlenB : LB.length = args.bagBLen)
    (hLP : HoldsIn args.bagPPtr LP s) (hlenP : LP.length = args.bagPLen) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (keyMaskProg args)) ∧
    (Memory.spec 0).clientState s (keyMaskProg args) = s ∧
    (Memory.spec 0).clientResult s (keyMaskProg args) = keyMask LB LP args.mask ∧
    memoryCost (keyMaskProg args) s ≤ args.bagPLen * (args.bagBLen + 1) :=
  maskFoldProg_spec (step := keyMaskStep) (env := ⟨args.bagBPtr, args.bagBLen, args.mask⟩)
    (accOf := Prod.snd) (init := (1, 0)) hLP hlenP
    (inv := fun k st => st.2 + st.1 * keyMask LB (LP.drop k) args.mask = keyMask LB LP args.mask)
    (by simp)
    (fun k hk ⟨pow2, acc⟩ hacc => by
      have hsel := selMemBagProg_spec (w := w)
        ⟨s.mem (args.bagPPtr + k), args.bagBPtr, args.bagBLen, args.mask⟩ hLB hlenB
      dsimp only [keyMaskStep]
      framed_triple
      refine ⟨?_, rfl⟩
      dsimp only
      rw [← hacc, hLP.get k (by omega), List.drop_eq_getElem_cons (i := k) (by omega)]
      dsimp only [keyMask]
      cases selMemMask LP[k] LB args.mask <;>
        simp only [Bool.false_eq_true, Nat.zero_ne_one, ↓reduceIte] <;> ring)
    (fun _ h => by
      rw [List.drop_of_length_le hlenP.le] at h
      simpa only [keyMask, Nat.mul_zero, Nat.add_zero] using h)

private theorem realizes_pow2AccFold {Env Acc : Type} [WordEncoding Env] [WordEncoding Acc]
    {step : (Env × Acc) × ℕ → Memory.Prog Acc}
    {bagFit : Env → ℕ} {powOf accOf : Acc → ℕ}
    (hstep : Realizes .exact step WordEncoding.encode WordEncoding.encode
      (fun w ((env, st), _) _ =>
        Fits w 2 ∧ Fits w (bagFit env) ∧
        Fits w (2 * powOf st) ∧ Fits w (accOf st + powOf st)) (fun _ _ => 0))
    (hro : ∀ x t, (Memory.spec 0).clientState t (step x) = t)
    (hupd : ∀ env st v t,
      let st' := (Memory.spec 0).clientResult t (step ((env, st), v))
      powOf st' = 2 * powOf st ∧ accOf st' ≤ accOf st + powOf st) :
    Realizes .exact
      (fun (((env, base), len), init) => arrayFoldProg step env base len init)
      WordEncoding.encode WordEncoding.encode
      (fun w (((env, base), len), init) _ =>
        powOf init = 1 ∧ accOf init = 0 ∧ Fits w 2 ∧ Fits w (bagFit env) ∧
        Fits w (base + len) ∧ Fits w (2 ^ len))
      (fun _ _ => 0) :=
  realizes_arrayFoldProg hstep fun w env base len init s _ ⟨hp0, ha0, h2, hfitB, hfitP, hpow⟩ => by
    refine ⟨hfitP, fun k st => powOf st = 2 ^ k ∧ accOf st < powOf st,
      ⟨hp0, by omega⟩, fun k hk st ⟨hp2, hacc⟩ => ?_⟩
    have hp2_next : 2 * powOf st = 2 ^ (k + 1) := by rw [hp2, Nat.pow_succ']
    have hp2_fit : Fits w (2 * powOf st) :=
      hpow.of_le (hp2_next ▸ Nat.pow_le_pow_right (by decide) hk)
    obtain ⟨hp', ha'⟩ := hupd env st (s.mem (base + k)) s
    exact ⟨⟨h2, hfitB, hp2_fit, by fits⟩, hro _ _,
      hp'.trans hp2_next, by omega⟩

/-- Exact-basis Word-RAM realization certificate for `keyMaskProg`. -/
theorem keyMaskProg_realizes :
    Realizes .exact keyMaskProg WordEncoding.encode WordEncoding.encode
      (fun w args _ =>
        Fits w 2 ∧ Fits w (args.bagBPtr + args.bagBLen) ∧ Fits w (args.bagPPtr + args.bagPLen) ∧
        Fits w (2 ^ args.bagPLen))
      (fun _ _ => 0) := by
  have hfold := realizes_pow2AccFold (Env := KeyMaskEnv) (Acc := ℕ × ℕ) (step := keyMaskStep)
    (bagFit := fun env => env.bagBPtr + env.bagBLen) (powOf := Prod.fst) (accOf := Prod.snd)
    (by
      unfold keyMaskStep
      realize [selMemBagProg_realizes]
      all_goals fits)
    keyMaskStep_state
    (fun env ⟨pow2, acc⟩ v t => by
      dsimp only [keyMaskStep]
      rw [StateTransitionSpec.clientResult_bind, selMemBagProg_state,
        StateTransitionSpec.clientResult_pure]
      refine ⟨rfl, ?_⟩
      split_ifs <;> omega)
  unfold keyMaskProg
  realize [hfold]
  all_goals first | exact h.1.of_le (by decide) | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2

/-! ### Parent-mask restriction (`restrictMaskProg`) -/

private def restrictStep (p : ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) × ℕ) : Memory.Prog (ℕ × (ℕ × ℕ)) := do
  let (bagBPtr, bagBLen) := p.1.1
  let (curS, (pow2, acc)) := p.1.2
  let inB ← bagMemProg ⟨p.2, bagBPtr, bagBLen⟩
  let bit := curS % 2
  let addTerm := if bit = 1 then (if inB = 1 then pow2 else 0) else 0
  pure (curS / 2, (2 * pow2, acc + addTerm))

/-- Compute `restrictMask LB LP args.mask` across materialized bag slices `LB` and `LP`. -/
def restrictMaskProg (args : MaskTransArgs) : Memory.Prog ℕ := do
  let (_, (_, acc)) ← arrayFoldProg restrictStep (args.bagBPtr, args.bagBLen)
    args.bagPPtr args.bagPLen (args.mask, (1, 0))
  pure acc

private theorem restrictStep_state (x : ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) × ℕ) (t : Memory.State) :
    (Memory.spec 0).clientState t (restrictStep x) = t := by
  dsimp only [restrictStep]
  rw [StateTransitionSpec.clientState_bind, bagMemProg_state,
    StateTransitionSpec.clientState_pure]

/-- `restrictMaskProg` is read-only and leaves memory unchanged. -/
theorem restrictMaskProg_state (args : MaskTransArgs) (s : Memory.State) :
    (Memory.spec 0).clientState s (restrictMaskProg args) = s := by
  unfold restrictMaskProg
  rw [StateTransitionSpec.clientState_bind, arrayFoldProg_state restrictStep_state,
    StateTransitionSpec.clientState_pure]

/-- Correctness and `bagPLen * (bagBLen + 1)` memory-cost bound for `restrictMaskProg`. -/
theorem restrictMaskProg_spec {w : ℕ} (args : MaskTransArgs) {LB LP : List ℕ}
    {s : Memory.State}
    (hLB : HoldsIn args.bagBPtr LB s) (hlenB : LB.length = args.bagBLen)
    (hLP : HoldsIn args.bagPPtr LP s) (hlenP : LP.length = args.bagPLen) :
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (restrictMaskProg args)) ∧
    (Memory.spec 0).clientState s (restrictMaskProg args) = s ∧
    (Memory.spec 0).clientResult s (restrictMaskProg args) = restrictMask LB LP args.mask ∧
    memoryCost (restrictMaskProg args) s ≤ args.bagPLen * (args.bagBLen + 1) :=
  maskFoldProg_spec (step := restrictStep) (env := (args.bagBPtr, args.bagBLen))
    (accOf := fun st => st.2.2) (init := (args.mask, (1, 0))) hLP hlenP
    (inv := fun k st => st.2.2 + st.2.1 * restrictMask LB (LP.drop k) st.1 =
      restrictMask LB LP args.mask)
    (by simp)
    (fun k hk ⟨curS, pow2, acc⟩ hacc => by
      have hbm := bagMemProg_framed (w := w)
        ⟨s.mem (args.bagPPtr + k), args.bagBPtr, args.bagBLen⟩ hLB hlenB
      dsimp only [restrictStep]
      framed_triple
      refine ⟨?_, rfl⟩
      dsimp only
      rw [← hacc, hLP.get k (by omega), List.drop_eq_getElem_cons (i := k) (by omega)]
      dsimp only [restrictMask]
      by_cases hbit : curS % 2 = 1 <;> cases memBag LP[k] LB <;>
        simp only [hbit, Bool.false_eq_true, Nat.zero_ne_one, and_true, and_false, ↓reduceIte] <;>
        ring)
    (fun _ h => by
      rw [List.drop_of_length_le hlenP.le] at h
      simpa only [restrictMask, Nat.mul_zero, Nat.add_zero] using h)

/-- Exact-basis Word-RAM realization certificate for `restrictMaskProg`. -/
theorem restrictMaskProg_realizes :
    Realizes .exact restrictMaskProg WordEncoding.encode WordEncoding.encode
      (fun w args _ =>
        Fits w 2 ∧ Fits w (args.bagBPtr + args.bagBLen) ∧ Fits w (args.bagPPtr + args.bagPLen) ∧
        Fits w (2 ^ args.bagPLen))
      (fun _ _ => 0) := by
  have hfold := realizes_pow2AccFold (Env := ℕ × ℕ) (Acc := ℕ × (ℕ × ℕ)) (step := restrictStep)
    (bagFit := fun env => env.1 + env.2) (powOf := fun st => st.2.1) (accOf := fun st => st.2.2)
    (by
      unfold restrictStep
      realize [bagMemProg_realizes]
      all_goals
        obtain ⟨h2, hfitB, hp2, hacc⟩ := h
        first | decide | fits)
    restrictStep_state
    (fun _ ⟨curS, pow2, acc⟩ _ _ => by
      dsimp only [restrictStep]
      rw [StateTransitionSpec.clientResult_bind, bagMemProg_state,
        StateTransitionSpec.clientResult_pure]
      dsimp only
      refine ⟨rfl, ?_⟩
      split_ifs <;> omega)
  unfold restrictMaskProg
  realize [hfold]
  all_goals first | exact h.1.of_le (by decide) | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2

end Cslib.Algorithms.WordRAM.TreeDecomposition
