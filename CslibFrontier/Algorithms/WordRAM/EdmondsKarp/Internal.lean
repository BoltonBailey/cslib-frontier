/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.EdmondsKarp.Core
public import CslibFrontier.Algorithms.WordRAM.ResidualBfs
public import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.Realize

/-!
# Internal subroutines, realization, frames, and distance relation for Edmonds–Karp

Cross-submodule internal subroutines (`capAddr`, `flowAddr`, `readResCap`,
`bfsInnerStep`..`cutOuterStep`), exact-basis realization proofs, state-preservation lemmas, and
the `DistRel` distance invariant for `Cslib.Algorithms.WordRAM.EdmondsKarp`. Imported by `Bounds`
and privately by `Spec` so none of these helpers enter
`CslibFrontier.Algorithms.WordRAM.EdmondsKarp`'s public API.
-/

public section

namespace Cslib.Algorithms.WordRAM.EdmondsKarp.Internal

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization

attribute [local client_simps] runClient_read runClient_write runClient_ite

/-! ### Internal addresses and subroutines -/

/-- Address of the capacity `W u v`. -/
abbrev capAddr (c : Ctx) (u v : ℕ) : ℕ := c.matBase + u * c.n + v

/-- Address of the flow on the arc `(u, v)`. -/
abbrev flowAddr (c : Ctx) (u v : ℕ) : ℕ := c.scratchBase + u * c.n + v

/-- Any capacity cell `(u, v)` with `u, v < c.n` lies strictly below `c.scratchBase` when the
capacity matrix precedes the scratch area. -/
theorem capAddr_lt_scratchBase {c : Ctx} {u v : ℕ}
    (hlay : c.matBase + c.n * c.n ≤ c.scratchBase) (hu : u < c.n) (hv : v < c.n) :
    capAddr c u v < c.scratchBase := by
  have := List.mul_add_lt_sq hu hv
  dsimp only [capAddr]
  omega

/-- Any flow cell `(u, v)` with `u, v < c.n` lies strictly below `distAddr c 0`. -/
theorem flowAddr_lt_distAddr {c : Ctx} {u v : ℕ} (hu : u < c.n) (hv : v < c.n) :
    flowAddr c u v < distAddr c 0 := by
  have := List.mul_add_lt_sq hu hv
  dsimp only [flowAddr, distAddr]
  omega

/-- `omega` after unfolding the layout abbreviations and reducing projections. -/
scoped macro (name := ekOmega) "ek_omega" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [CtxFits, ekScratch, ekBound, capAddr, flowAddr, distAddr,
    predAddr, Prod.fst, Prod.snd] at *
  omega))

/-- Close the arithmetic side goals of `realize` for the solver's programs. -/
local macro "ek_side" : tactic => `(tactic| (
  dsimp -failIfUnchanged only [CtxFits, ekScratch, ekBound, capAddr, flowAddr, distAddr,
    predAddr, Prod.fst, Prod.snd] at *
  first
  | assumption
  | omega
  | (constructor <;> first | assumption | (constructor <;> assumption))
  | (apply Fits.of_le ‹Fits _ (_ + (_ * _ + 2 * _))›
     omega)
  | (apply Fits.of_le ‹Fits _ (_ * _ * _ + _ * _ * _ + 3 * _ + 1)›
     omega)))

/-- Residual capacity `W u v - f u v + f v u` of the arc `(u, v)` (`d = ((c, u), v)`), guarded to
be at most `2 * B`. -/
@[expose] def readResCap (d : (Ctx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((c, u), v) := d
  let cap ← Memory.read (capAddr c u v)
  let fuv ← Memory.read (flowAddr c u v)
  let fvu ← Memory.read (flowAddr c v u)
  if cap ≤ c.capBound ∧ fuv ≤ cap ∧ fvu ≤ c.capBound then pure (cap - fuv + fvu) else pure 0

/-- Innermost step of the search (`d = (((c, layer), u), v)`): reach `v` from `u` at distance
`layer + 1` when `v` is unreached and `(u, v)` has residual capacity. -/
@[expose] def bfsInnerStep (d : ((Ctx × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ :=
  ResidualBfs.visitNeighbor Ctx.n distAddr predAddr readResCap d

/-- Middle step of the search (`d = ((c, layer), u)`): expand `u` if it lies in layer `layer`. -/
@[expose] def bfsMidStep (d : (Ctx × ℕ) × ℕ) : Memory.Prog ℕ :=
  ResidualBfs.visitVertex Ctx.n distAddr bfsInnerStep d

/-- One layer of the search (`d = (c, layer)`). -/
@[expose] def bfsLayerStep (d : Ctx × ℕ) : Memory.Prog ℕ :=
  ResidualBfs.visitLayer Ctx.n bfsMidStep d

/-- Layered breadth-first search from `s` (`d = (c, s)`) on the residual graph of the stored
flow. -/
@[expose] def bfsProg (d : Ctx × ℕ) : Memory.Prog Unit :=
  ResidualBfs.search Ctx.n distAddr predAddr
    bfsLayerStep d

/-- One step of the bottleneck walk (`d = (c, (cur, δ))`): move to the parent `p` of `cur` and
take the minimum of `δ` and the residual capacity of `(p, cur)`. -/
@[expose] def bnStep (d : Ctx × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (c, (cur, δ)) := d
  let _ ← Memory.read 0
  if cur < c.n then
    let p ← Memory.read (predAddr c cur)
    if p < c.n then
      let rc ← readResCap ((c, p), cur)
      if rc ≤ δ then pure (p, rc) else pure (p, δ)
    else pure (0, δ)
  else pure (0, δ)

/-- One step of the augmentation walk (`d = ((c, δ), cur)`): push `δ` units along the arc
`(p, cur)` from the parent `p` of `cur`, cancelling flow on `(cur, p)` first. -/
@[expose] def augStep (d : (Ctx × ℕ) × ℕ) : Memory.Prog ℕ := do
  let ((c, δ), cur) := d
  let _ ← Memory.read 0
  if cur < c.n then
    let p ← Memory.read (predAddr c cur)
    if p < c.n then
      let fcp ← Memory.read (flowAddr c cur p)
      let fpc ← Memory.read (flowAddr c p cur)
      if fpc ≤ c.capBound ∧ δ ≤ 2 * c.capBound then
        let r := if δ ≤ fcp then δ else fcp
        Memory.write (flowAddr c cur p) (fcp - r)
        Memory.write (flowAddr c p cur) (fpc + (δ - r))
        pure p
      else pure p
    else pure 0
  else pure 0

/-- One round (`d = ((c, (s, t)), flag)`, `flag = 0` while running): search, and if `t` is reached,
compute the bottleneck of the found path and push it. Returns `1` once `t` is not reached. -/
@[expose] def roundStep (d : (Ctx × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ := do
  let ((c, (s, t)), flag) := d
  let _ ← Memory.read 0
  if flag = 0 then
    bfsProg (c, s)
    let dt ← Memory.read (distAddr c t)
    if 0 < dt ∧ dt < c.n then
      let r ← iterate bnStep c dt (t, 2 * c.capBound)
      let _ ← iterate augStep (c, r.2) dt t
      pure 0
    else pure 1
  else pure 1

/-- Inner step of the cut sum (`d = ((c, u), (v, acc))`): add `W u v` when `v` is unreached. -/
@[expose] def cutInnerStep (d : (Ctx × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let ((c, u), (v, acc)) := d
  let dv ← Memory.read (distAddr c v)
  let x ← Memory.read (capAddr c u v)
  if dv = c.n ∧ x ≤ c.capBound ∧ acc ≤ c.n * c.n * c.capBound then
    pure (v + 1, acc + x)
  else
    pure (v + 1, acc)

/-- Outer step of the cut sum (`d = (c, (u, acc))`): add the capacities from `u` to the unreached
vertices when `u` is reached. -/
@[expose] def cutOuterStep (d : Ctx × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let (c, (u, acc)) := d
  let du ← Memory.read (distAddr c u)
  if du < c.n then
    let r ← iterate cutInnerStep (c, u) c.n (0, acc)
    pure (u + 1, r.2)
  else
    pure (u + 1, acc)

/-! ### Client result equations -/

@[simp]
theorem clientResult_bfsInnerStep (d : ((Ctx × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (bfsInnerStep d) = d.2 + 1 := by
  simp only [bfsInnerStep, ResidualBfs.visitNeighbor, client_simps, ite_self]

@[simp]
theorem clientResult_bfsMidStep (d : (Ctx × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (bfsMidStep d) = d.2 + 1 := by
  simp only [bfsMidStep, ResidualBfs.visitVertex, client_simps, ite_self]

/-- One layer of the residual search advances the layer index by one. -/
@[simp]
theorem clientResult_bfsLayerStep (d : Ctx × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (bfsLayerStep d) = d.2 + 1 := by
  simp only [bfsLayerStep, ResidualBfs.visitLayer, client_simps]

@[simp, scoped grind =]
theorem clientResult_cutInnerStep_fst (cu : Ctx × ℕ) (va : ℕ × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientResult s (cutInnerStep (cu, va))).1 = va.1 + 1 := by
  simp only [cutInnerStep, client_simps]
  split_ifs <;> rfl

@[simp, scoped grind =]
theorem clientResult_cutOuterStep_fst (c : Ctx) (ua : ℕ × ℕ) (s : Memory.State) :
    ((Memory.spec 0).clientResult s (cutOuterStep (c, ua))).1 = ua.1 + 1 := by
  simp only [cutOuterStep, client_simps]
  split_ifs <;> simp only [client_simps]

/-! ### Realization (`Realizes`) for internal subroutines -/

private theorem readResCap_realizes :
    Realizes .exact readResCap (WordEncoding.encode (α := (Ctx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => CtxFits w d.1.1 ∧ d.1.2 < d.1.1.n ∧ d.2 < d.1.1.n) (fun _ _ => 0) := by
  unfold readResCap
  realize
  all_goals
    obtain ⟨⟨hlay, hws, hwb⟩, hu, hv⟩ := h
    rcases d with ⟨⟨c, u⟩, v⟩
    have := capAddr_lt_scratchBase hlay hu hv
    have := flowAddr_lt_distAddr hu hv
    have := flowAddr_lt_distAddr hv hu
    ek_side

private theorem bfsInnerStep_realizes :
    Realizes .exact bfsInnerStep (WordEncoding.encode (α := ((Ctx × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => CtxFits w d.1.1.1 ∧ d.1.1.2 < d.1.1.1.n ∧ d.1.2 < d.1.1.1.n ∧
        d.2 < d.1.1.1.n) (fun _ _ => 0) := by
  unfold bfsInnerStep ResidualBfs.visitNeighbor
  realize [readResCap_realizes]
  all_goals
    obtain ⟨⟨hlay, hws, hwb⟩, hl, hu, hv⟩ := h
    ek_side

private theorem bfsMidStep_realizes :
    Realizes .exact bfsMidStep (WordEncoding.encode (α := (Ctx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => CtxFits w d.1.1 ∧ d.1.2 < d.1.1.n ∧ d.2 < d.1.1.n) (fun _ _ => 0) := by
  unfold bfsMidStep ResidualBfs.visitVertex
  realize [bfsInnerStep_realizes]
  all_goals
    obtain ⟨⟨hlay, hws, hwb⟩, hl, hu⟩ := h
    try ek_side
  exact iterationSafe_of_stateless_step _ _ (fun _ hv _ => ⟨⟨hlay, hws, hwb⟩, hl, hu, hv⟩)
    (fun _ _ _ => clientResult_bfsInnerStep _ _) _ _ _ (Nat.zero_add _).le

private theorem bfsLayerStep_realizes :
    Realizes .exact bfsLayerStep (WordEncoding.encode (α := Ctx × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => CtxFits w d.1 ∧ d.2 < d.1.n) (fun _ _ => 0) := by
  unfold bfsLayerStep ResidualBfs.visitLayer
  realize [bfsMidStep_realizes]
  all_goals
    obtain ⟨⟨hlay, hws, hwb⟩, hl⟩ := h
    try ek_side
  exact iterationSafe_of_stateless_step _ _ (fun _ hu _ => ⟨⟨hlay, hws, hwb⟩, hl, hu⟩)
    (fun _ _ _ => clientResult_bfsMidStep _ _) _ _ _ (Nat.zero_add _).le

/-- The dense residual search compiles to exact-basis RAM code with zero extra work grade. -/
theorem bfsProg_realizes :
    Realizes .exact bfsProg (WordEncoding.encode (α := Ctx × ℕ))
      (WordEncoding.encode (α := Unit))
      (fun w d _ => CtxFits w d.1 ∧ d.2 < d.1.n) (fun _ _ => 0) := by
  unfold bfsProg ResidualBfs.search
  realize [realizes_fillConstProg_of_fits, bfsLayerStep_realizes]
  all_goals
    obtain ⟨⟨hlay, hws, hwb⟩, hs⟩ := h
    try ek_side
  exact iterationSafe_of_stateless_step _ _
    (fun _ hl _ => ⟨⟨hlay, hws, hwb⟩, by ek_omega⟩)
    (fun _ _ _ => clientResult_bfsLayerStep _ _) _ _ _ (Nat.zero_add _).le

private theorem bnStep_realizes :
    Realizes .exact bnStep (WordEncoding.encode (α := Ctx × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => CtxFits w d.1) (fun _ _ => 0) := by
  unfold bnStep
  realize [readResCap_realizes]
  all_goals
    obtain ⟨hlay, hws, hwb⟩ := h
    ek_side

private theorem augStep_realizes :
    Realizes .exact augStep (WordEncoding.encode (α := (Ctx × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => CtxFits w d.1.1) (fun _ _ => 0) := by
  unfold augStep
  realize
  all_goals
    obtain ⟨hlay, hws, hwb⟩ := h
    rcases d with ⟨⟨c, δ⟩, cur⟩
    first
    | ek_side
    | (have := flowAddr_lt_distAddr (c := c) (u := cur) ‹cur < c.n› ‹_ < c.n›
       have := flowAddr_lt_distAddr (c := c) (v := cur) ‹_ < c.n› ‹cur < c.n›
       ek_side)

theorem roundStep_realizes :
    Realizes .exact roundStep (WordEncoding.encode (α := (Ctx × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ => let ((c, (s, t)), _) := d; CtxFits w c ∧ s < c.n ∧ t < c.n)
      (fun _ _ => 0) := by
  unfold roundStep
  realize [bfsProg_realizes, bnStep_realizes, augStep_realizes]
  all_goals
    obtain ⟨⟨hlay, hws, hwb⟩, hs, ht⟩ := h
    rcases d with ⟨⟨c, ⟨s, t⟩⟩, flag⟩
    try ek_side
  all_goals
    exact iterationSafe_of_stepInv _ _ w _ (fun _ _ _ => True)
      (fun _ _ _ _ => ⟨⟨hlay, hws, hwb⟩, trivial⟩) trivial

private theorem cutInnerStep_realizes :
    Realizes .exact cutInnerStep (WordEncoding.encode (α := (Ctx × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => CtxFits w d.1.1 ∧ d.1.2 < d.1.1.n ∧ d.2.1 < d.1.1.n) (fun _ _ => 0) := by
  unfold cutInnerStep
  realize
  all_goals
    obtain ⟨⟨hlay, hws, hwb⟩, hu, hv⟩ := h
    have := capAddr_lt_scratchBase hlay hu hv
    ek_side

theorem cutOuterStep_realizes :
    Realizes .exact cutOuterStep (WordEncoding.encode (α := Ctx × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d _ => let (c, (u, _)) := d; CtxFits w c ∧ u < c.n) (fun _ _ => 0) := by
  unfold cutOuterStep
  realize [cutInnerStep_realizes]
  all_goals
    obtain ⟨⟨hlay, hws, hwb⟩, hu⟩ := h
    try ek_side
  exact iterationSafe_of_stepInv _ _ w _ (fun rem (va : ℕ × ℕ) _ => va.1 + rem = d.1.n)
    (fun _ _ _ h => ⟨⟨⟨hlay, hws, hwb⟩, hu, by grind⟩, by grind⟩) (Nat.zero_add _)

/-! ### State preservation and distance-monotonicity relation -/

theorem readResCap_state (d : (Ctx × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readResCap d) = s := by
  simp only [readResCap, client_simps]
  split_ifs <;> rfl

theorem bnStep_state (d : Ctx × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (bnStep d) = s := by
  rw [bnStep]
  repeat (first | rfl | split_ifs | rw [clientState_bind_read] |
    rw [StateTransitionSpec.clientState_bind, readResCap_state])

theorem cutInnerStep_state (d : (Ctx × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (cutInnerStep d) = s := by
  simp only [cutInnerStep, client_simps]
  split_ifs <;> rfl

theorem cutOuterStep_state (d : Ctx × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (cutOuterStep d) = s := by
  simp only [cutOuterStep, client_simps]
  split_ifs
  · simpa only [client_simps] using
      clientState_iterate_eq_of _ _ (fun _ => cutInnerStep_state _) d.1.n (0, d.2.2) s
  · rfl

theorem preservesAt_bfsProg {a : ℕ} {d : Ctx × ℕ} (hs : d.2 < d.1.n)
    (ha : a < distAddr d.1 0 ∨ predAddr d.1 d.1.n ≤ a) : PreservesAt a (bfsProg d) := by
  obtain ⟨c, src⟩ := d
  refine preservesAt_bind (fun s => (fillConstProg_state _ _ _ s).2 _ (by ek_omega)) fun _ =>
    preservesAt_bind (preservesAt_write _ (by ek_omega)) fun _ =>
    preservesAt_bind (preservesAt_write _ (by ek_omega)) fun _ =>
    preservesAt_bind (preservesAt_iterate (fun _ => ?_) _ _) fun _ => preservesAt_pure _ _
  refine preservesAt_bind (preservesAt_read _ _) fun _ =>
    preservesAt_bind (preservesAt_iterate_nat fun _ _ => ⟨?_, clientResult_bfsMidStep _⟩)
      fun _ => preservesAt_pure _ _
  refine preservesAt_bind (preservesAt_read _ _) fun _ =>
    preservesAt_ite _ ?_ (preservesAt_pure _ _)
  refine preservesAt_bind
    (preservesAt_iterate_nat fun _ _ => ⟨?_, clientResult_bfsInnerStep _⟩)
    fun _ => preservesAt_pure _ _
  refine preservesAt_bind (preservesAt_read _ _) fun _ =>
    preservesAt_bind (fun t => congrArg (fun st => st.mem a) (readResCap_state _ t)) fun _ =>
    preservesAt_ite _ ?_ (preservesAt_pure _ _)
  exact preservesAt_bind (preservesAt_write _ (by ek_omega)) fun _ =>
    preservesAt_map _ (preservesAt_write _ (by ek_omega))

/-- Between `t` and `t'`, every distance below `n` either is unchanged or went from `n` (unreached)
to `layer + 1`. -/
@[expose] def DistRel (c : Ctx) (layer : ℕ) (t t' : Memory.State) : Prop :=
  ∀ x < c.n, t'.mem (distAddr c x) = t.mem (distAddr c x) ∨
    (t.mem (distAddr c x) = c.n ∧ t'.mem (distAddr c x) = layer + 1)

theorem DistRel.refl (c : Ctx) (layer : ℕ) (t : Memory.State) : DistRel c layer t t :=
  fun _ _ => Or.inl rfl

theorem DistRel.trans {c : Ctx} {layer : ℕ}
    {t₁ t₂ t₃ : Memory.State} (h₁ : DistRel c layer t₁ t₂) (h₂ : DistRel c layer t₂ t₃) :
    DistRel c layer t₁ t₃ := fun x hx => by
  have := h₁ x hx
  have := h₂ x hx
  grind

private theorem bfsInnerStep_rel (d : ((Ctx × ℕ) × ℕ) × ℕ) (t : Memory.State) :
    DistRel d.1.1.1 d.1.1.2 t ((Memory.spec 0).clientState t (bfsInnerStep d)) := by
  rcases d with ⟨⟨⟨c, layer⟩, u⟩, v⟩
  intro x hx
  have hrc := readResCap_state ((c, u), v) t
  simp only [bfsInnerStep, ResidualBfs.visitNeighbor, client_simps, hrc]
  split_ifs with hc
  · simp only [client_simps, Function.update_apply]
    grind
  · exact Or.inl rfl

private theorem bfsInner_iterate_rel (c : Ctx) (layer u : ℕ)
    (m v₀ : ℕ) (t : Memory.State) :
    DistRel c layer t
      ((Memory.spec 0).clientState t (iterate bfsInnerStep ((c, layer), u) m v₀)) :=
  iterate_invariant_of bfsInnerStep ((c, layer), u) (fun _ _ t' => DistRel c layer t t')
    (fun _ v t' h => h.trans (bfsInnerStep_rel (((c, layer), u), v) t'))
    (DistRel.refl c layer t)

theorem bfsMidStep_rel (c : Ctx) (layer u : ℕ)
    (t : Memory.State) :
    DistRel c layer t ((Memory.spec 0).clientState t (bfsMidStep ((c, layer), u))) := by
  simp only [bfsMidStep, ResidualBfs.visitVertex, client_simps]
  split_ifs
  · simpa only [client_simps] using bfsInner_iterate_rel c layer u _ _ t
  · exact DistRel.refl c layer t

theorem bfsMid_iterate_rel (c : Ctx) (layer : ℕ)
    (m u₀ : ℕ) (t : Memory.State) :
    DistRel c layer t
      ((Memory.spec 0).clientState t (iterate bfsMidStep (c, layer) m u₀)) :=
  iterate_invariant_of bfsMidStep (c, layer) (fun _ _ t' => DistRel c layer t t')
    (fun _ u t' h => h.trans (bfsMidStep_rel c layer u t'))
    (DistRel.refl c layer t)

/-- One layer of the residual search satisfies `DistRel`. -/
theorem bfsLayerStep_rel (c : Ctx) (layer : ℕ) (t : Memory.State) :
    DistRel c layer t ((Memory.spec 0).clientState t (bfsLayerStep (c, layer))) := by
  simpa only [bfsLayerStep, ResidualBfs.visitLayer, client_simps] using
    bfsMid_iterate_rel c layer _ _ t

end Cslib.Algorithms.WordRAM.EdmondsKarp.Internal
