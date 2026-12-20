/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.GateStep
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Depth

/-!
# Bottom-up `SignedPairDNF` circuit approximation state and deterministic step

This module defines the width schedule, parameter bundle (`ApproxParams`, `ParamsStepOK`),
approximator state (`ApproxState`, `baseApproxState`, `stepApproxState`), structural and semantic
invariants (`StateValid`, `StepGood`, `AllAgree`, `AllSmall`), and single-layer bad events
(`RawBadEval`, `RestrBadEval`, `RawBadSmall`, `RestrBadSmall`) for Rossman's `k`-clique
constant-depth circuit approximation [Rossman2008].

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.rRaw`, `widthAt`, `rPosMax`, `sizeThresh`: layer-by-layer
  width and vertex-size threshold schedules.
* `Cslib.Circuits.Boolean.RossmanClique.ApproxParams`, `ParamsStepOK`: parameter bundle and
  one-step numeric invariants, together with layer-`ℓ` width and spread abbreviations.
* `Cslib.Circuits.Boolean.RossmanClique.ApproxState`, `baseApproxState`, `stepApproxState`,
  `rawGateAt`: per-wire `SignedPairDNF` approximator state and one-layer transition across
  `.and`/`.or`/`.not` gates.
* `Cslib.Circuits.Boolean.RossmanClique.StateValid`, `StepGood`, `AllAgree`, `AllSmall`:
  structural well-formedness, per-step shrinkage/size event, semantic agreement, and smallness
  invariants.
* `Cslib.Circuits.Boolean.RossmanClique.RawBadEval`, `RestrBadEval`, `RawBadSmall`,
  `RestrBadSmall`: deterministic single-layer failure events.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.baseApproxState_valid`, `baseApproxState_allAgree`,
  `baseApproxState_allSmall`: layer-`0` base invariants.
* `Cslib.Circuits.Boolean.RossmanClique.rawGateAt_wellFormed`, `stepApproxState_valid`:
  preservation of `StateValid` under `stepApproxState`.
* `Cslib.Circuits.Boolean.RossmanClique.step_allAgree_of_not_bad`,
  `step_allSmall_of_not_bad`: deterministic one-step preservation of `AllAgree` and `AllSmall`
  outside the single-layer bad events.

## Implementation notes

* `StateValid`, `StepGood`, and `AllSmall` are `Prop`-valued `structure`s with named fields so
  downstream proofs in `ShrinkBatch`, `MultiStep`, and `LowerBound` access components directly
  rather than chaining positional projections.
* Layer-`ℓ` width and spread expressions (`rPosAt`, `rRawAt`, `cleanBound`, `d0Weight`,
  `rawDomSpread`, `rawNegSpread`, `shrunkStepSpread`) are defined as transparent `abbrev`s on
  `ApproxParams` so statements stay concise while remaining definitionally transparent for
  asymptotic instantiations.
* Negation gates (`.not`) have zero AND/OR depth cost and are propagated topologically by
  `extendNot` using `SignedPairDNF.not`, which preserves the underlying `PairDNF` body.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph Cslib.Circuits Cslib.Circuits.Boolean

variable {n : ℕ}

/-! ### Section 1: Width schedule, `ApproxParams`, and layer-`ℓ` parameter abbreviations -/

/-- Raw width after `approxAndRaw` with branching depth `s` and child width `r`. -/
@[expose] def rRaw (s r : ℕ) : ℕ :=
  s * r + s * ((s + 1) * r + r)

/-- `rRaw s r` is monotone in the input width `r`. -/
theorem rRaw_mono {s r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : rRaw s r₁ ≤ rRaw s r₂ := by
  unfold rRaw
  exact Nat.add_le_add (Nat.mul_le_mul_left s h)
    (Nat.mul_le_mul_left s (Nat.add_le_add (Nat.mul_le_mul_left (s + 1) h) h))

/-- Width schedule across depth layers `ℓ = 0, 1, ..., d`. -/
@[expose] def widthAt (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | ℓ + 1 => (s + 1) * (s * rRaw s (widthAt s ℓ))

theorem widthAt_pos {s : ℕ} (hs : 1 ≤ s) (ℓ : ℕ) : 1 ≤ widthAt s ℓ := by
  induction ℓ with
  | zero => exact le_rfl
  | succ ℓ ih =>
    unfold widthAt rRaw
    have h1 : 1 ≤ s * widthAt s ℓ := Nat.mul_pos hs ih
    have h2 : 1 ≤ s * (s * widthAt s ℓ + s * ((s + 1) * widthAt s ℓ + widthAt s ℓ)) :=
      Nat.mul_pos hs (by omega)
    exact Nat.mul_pos (Nat.succ_pos s) h2

/-- Raw width `rRaw s r` dominates the input width `r` whenever `1 ≤ s`. -/
private theorem r_le_rRaw {s r : ℕ} (hs : 1 ≤ s) : r ≤ rRaw s r := by
  unfold rRaw
  have hsr : r ≤ s * r := Nat.le_mul_of_pos_left r hs
  omega

theorem widthAt_mono {s : ℕ} (hs : 1 ≤ s) {a b : ℕ} (h : a ≤ b) :
    widthAt s a ≤ widthAt s b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    rename_i m _
    refine ih.trans ?_
    change widthAt s m ≤ (s + 1) * (s * rRaw s (widthAt s m))
    have h1 : widthAt s m ≤ rRaw s (widthAt s m) := r_le_rRaw hs
    have h2 : rRaw s (widthAt s m) ≤ s * rRaw s (widthAt s m) :=
      Nat.le_mul_of_pos_left _ hs
    have h3 : s * rRaw s (widthAt s m) ≤ (s + 1) * (s * rRaw s (widthAt s m)) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
    omega

/-- Maximum `rPos` across all layers `0 .. d`. -/
@[expose] def rPosMax (s d : ℕ) : ℕ :=
  (s + 1) * widthAt s d

/-- `rPosMax s d` is at least `1` whenever `1 ≤ s`. -/
theorem rPosMax_pos {s d : ℕ} (hs : 1 ≤ s) : 1 ≤ rPosMax s d :=
  Nat.mul_pos (Nat.succ_pos s) (widthAt_pos hs d)

/-- Parameter bundle for a `d`-layer bottom-up approximation run on `n` vertices. -/
structure ApproxParams where
  /-- Clique size `k ≥ 3`. -/
  k : ℕ
  /-- Circuit AND/OR depth bound `d`. -/
  d : ℕ
  /-- Branching depth `s ≥ 1`. -/
  s : ℕ
  /-- Edge threshold probability `p = n ^ (-cliqueAlpha k)`. -/
  p : ℝ
  /-- Per-layer vertex retention probability `q = n ^ (-βStep)`. -/
  q : ℝ
  /-- Layer invariant spread `γ = n ^ (-ε_γ)`. -/
  γ : ℝ
  /-- Post-shrink spread `γShrunk = n ^ (-ε_sh)`. -/
  γShrunk : ℝ
  /-- Heavy-term fraction `τ = n ^ (-δ / 2)`. -/
  τ : ℝ
  /-- Threshold ratio `L = n ^ δ`. -/
  L : ℝ
  /-- Per-layer vertex subsampling exponent `βStep`. -/
  βStep : ℝ
  /-- Moment parameter `m`. -/
  m : ℕ

/-- Geometric `greedyClean` threshold schedule `thresh t = L ^ (rPosMax s d - t)`. -/
@[expose] def ApproxParams.thresh (P : ApproxParams) (t : ℕ) : ℝ :=
  P.L ^ (rPosMax P.s P.d - t)

/-- Vertex-size lower bound at layer `ℓ`: `(1 / 4) ^ ℓ * n ^ (1 - ℓ * βStep)`. -/
@[expose] noncomputable def sizeThresh (n : ℕ) (βStep : ℝ) (ℓ : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ ℓ * (n : ℝ) ^ (1 - (ℓ : ℝ) * βStep)

/-- Positive-item width `(s + 1) * widthAt s ℓ` at layer `ℓ`. -/
abbrev ApproxParams.rPosAt (P : ApproxParams) (ℓ : ℕ) : ℕ :=
  (P.s + 1) * widthAt P.s ℓ

/-- Raw output width `rRaw s (widthAt s ℓ)` at layer `ℓ`. -/
abbrev ApproxParams.rRawAt (P : ApproxParams) (ℓ : ℕ) : ℕ :=
  rRaw P.s (widthAt P.s ℓ)

/-- Clean-spread constant `cleanSpreadBound (rPosAt ℓ) (thresh 0 + 1)` at layer `ℓ`. -/
abbrev ApproxParams.cleanBound (P : ApproxParams) (ℓ : ℕ) : ℝ :=
  cleanSpreadBound (P.rPosAt ℓ) (P.thresh 0 + 1)

/-- Weight bound `D0W` on the initial positive DNF passed into `approxAndRaw` at layer `ℓ`. -/
abbrev ApproxParams.d0Weight (P : ApproxParams) (ℓ : ℕ) : ℝ :=
  1 + P.γ * ((2 : ℝ) ^ (2 * P.s * widthAt P.s ℓ + 1)) ^ P.s

/-- Domain spread bound `M_dom` for `rawGateAt` at layer `ℓ`. -/
abbrev ApproxParams.rawDomSpread (P : ApproxParams) (ℓ : ℕ) : ℝ :=
  max P.γ (((2 : ℝ) ^ (2 * (2 * P.rRawAt ℓ) + 2) * (1 + P.cleanBound ℓ)) ^ P.s *
    ((2 : ℝ) ^ P.rRawAt ℓ * P.d0Weight ℓ))

/-- Negative-clause spread bound `M_neg` for `rawGateAt` at layer `ℓ`. -/
abbrev ApproxParams.rawNegSpread (P : ApproxParams) (ℓ : ℕ) : ℝ :=
  max P.γ (P.cleanBound ℓ)

/-- Intermediate spread parameter `γ₁` after shrinking a raw gate at layer `ℓ`. -/
abbrev ApproxParams.shrunkStepSpread (P : ApproxParams) (ℓ : ℕ) : ℝ :=
  P.γShrunk * ((2 : ℝ) ^ (2 * P.s * P.rRawAt ℓ + 1)) ^ P.s

theorem ApproxParams.thresh_antitone {P : ApproxParams} (hL : 1 ≤ P.L) :
    Antitone P.thresh :=
  fun _ _ hab => pow_le_pow_right₀ hL (Nat.sub_le_sub_left hab _)

theorem ApproxParams.thresh_one_le {P : ApproxParams} (hL : 1 ≤ P.L) (t : ℕ) :
    1 ≤ P.thresh t :=
  one_le_pow₀ hL

theorem ApproxParams.thresh_nonneg {P : ApproxParams} (hL : 1 ≤ P.L) (t : ℕ) :
    0 ≤ P.thresh t :=
  le_trans zero_le_one (one_le_pow₀ hL)

/-! ### Section 2: `extendNot`, `ApproxState`, and `stepApproxState` -/

section ProgramTransition

variable {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)

/-- Extend values on input wires and non-`.not` gates across `.not` gates in topological order. -/
private def extendNot (inVal : Fin (edgeCount n) → SignedPairDNF n)
    (gateVal : Fin g → SignedPairDNF n) : Wire (edgeCount n) g → SignedPairDNF n :=
  let gateRec : ∀ j : ℕ, j < g → SignedPairDNF n :=
    Nat.strongRec fun j ih hj =>
      let k : Fin g := ⟨j, hj⟩
      if hop : (prog.lines k).op = .not then
        match hw : (prog.lines k).wires ⟨0, by simp [hop]⟩ with
        | .input i => (inVal i).not
        | .gate j' => (ih j'.val (prog.lt_of_lines_wires_eq_gate k _ j' hw) j'.isLt).not
      else
        gateVal k
  Wire.elim inVal fun k => gateRec k.val k.isLt

private theorem extendNot_input (inVal : Fin (edgeCount n) → SignedPairDNF n)
    (gateVal : Fin g → SignedPairDNF n) (i : Fin (edgeCount n)) :
    extendNot prog inVal gateVal (.input i) = inVal i :=
  rfl

private theorem extendNot_gate_not (inVal : Fin (edgeCount n) → SignedPairDNF n)
    (gateVal : Fin g → SignedPairDNF n) (k : Fin g) (hop : (prog.lines k).op = .not) :
    extendNot prog inVal gateVal (.gate k) =
      (extendNot prog inVal gateVal ((prog.lines k).wires ⟨0, by simp [hop]⟩)).not := by
  unfold extendNot
  dsimp only [Wire.elim]
  rw [Nat.strongRec]
  simp only [hop, ↓reduceDIte]
  cases hw : (prog.lines k).wires ⟨0, by simp [hop]⟩ with
  | input i => rfl
  | gate j' => rfl

private theorem extendNot_gate_ne_not (inVal : Fin (edgeCount n) → SignedPairDNF n)
    (gateVal : Fin g → SignedPairDNF n) (k : Fin g) (hop : (prog.lines k).op ≠ .not) :
    extendNot prog inVal gateVal (.gate k) = gateVal k := by
  unfold extendNot
  dsimp only [Wire.elim]
  rw [Nat.strongRec]
  simp only [hop, ↓reduceDIte]

/-- Approximator state threaded through `layerExpect`. -/
structure ApproxState (n g : ℕ) where
  /-- Current depth layer `ℓ`. -/
  level : ℕ
  /-- Current `SignedPairDNF` approximator on every wire of depth `≤ level`. -/
  wireApprox : Wire (edgeCount n) g → SignedPairDNF n
  /-- Whether all subsampling/shrink invariants held up through `level`. -/
  allGood : Bool

/-- Initial layer-0 approximator state on `(univ, ∅)`: exact on all depth-0 wires. -/
noncomputable def baseApproxState : ApproxState n g where
  level := 0
  wireApprox := extendNot prog (fun i => SignedPairDNF.edgeLit ((edgeEquiv n).symm i))
    (fun _ => SignedPairDNF.const false)
  allGood := true

@[simp] theorem baseApproxState_level : (baseApproxState prog).level = 0 := by
  unfold baseApproxState
  rfl

@[simp] theorem baseApproxState_allGood : (baseApproxState prog).allGood = true := by
  unfold baseApproxState
  rfl

@[simp] theorem baseApproxState_wireApprox_input (i : Fin (edgeCount n)) :
    (baseApproxState prog).wireApprox (.input i) =
      SignedPairDNF.edgeLit ((edgeEquiv n).symm i) := by
  unfold baseApproxState
  rfl

theorem baseApproxState_wireApprox_gate_not (k : Fin g) (hop : (prog.lines k).op = .not) :
    (baseApproxState prog).wireApprox (.gate k) =
      ((baseApproxState prog).wireApprox ((prog.lines k).wires ⟨0, by simp [hop]⟩)).not := by
  unfold baseApproxState
  dsimp only
  exact extendNot_gate_not prog _ _ k hop

theorem baseApproxState_wireApprox_gate_ne_not (k : Fin g) (hop : (prog.lines k).op ≠ .not) :
    (baseApproxState prog).wireApprox (.gate k) = SignedPairDNF.const false := by
  unfold baseApproxState
  dsimp only
  exact extendNot_gate_ne_not prog _ _ k hop

/-- Normalized child list for one line of a program (negating children for `.or`). -/
private def gateChildrenLine (prev : Wire (edgeCount n) g → SignedPairDNF n)
    (l : Line Unbounded.signature (edgeCount n) g) : List (SignedPairDNF n) :=
  match l with
  | ⟨.and _, wires⟩ => List.ofFn fun a => prev (wires a)
  | ⟨.or _, wires⟩ => List.ofFn fun a => (prev (wires a)).not
  | ⟨.not, _⟩ => []

/-- Normalized child list for an `.and` or `.or` gate (negating children for `.or`). -/
@[expose] def gateChildren (prev : Wire (edgeCount n) g → SignedPairDNF n) (k : Fin g) :
    List (SignedPairDNF n) :=
  match prog.lines k with
  | ⟨.and _, wires⟩ => List.ofFn fun a => prev (wires a)
  | ⟨.or _, wires⟩ => List.ofFn fun a => (prev (wires a)).not
  | ⟨.not, _⟩ => []

private theorem gateChildren_eq_line (prev : Wire (edgeCount n) g → SignedPairDNF n) (k : Fin g) :
    gateChildren prog prev k = gateChildrenLine prev (prog.lines k) := rfl

private theorem mem_gateChildrenLine_exists (prev : Wire (edgeCount n) g → SignedPairDNF n)
    (l : Line Unbounded.signature (edgeCount n) g) {S : SignedPairDNF n}
    (hS : S ∈ gateChildrenLine prev l) :
    ∃ a : Fin (Unbounded.signature.Arity l.op),
      S = prev (l.wires a) ∨ S = (prev (l.wires a)).not := by
  rcases l with ⟨op, wires⟩
  cases op with
  | not => cases hS
  | and m =>
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hS
    exact ⟨a, Or.inl rfl⟩
  | or m =>
    obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hS
    exact ⟨a, Or.inr rfl⟩

private theorem mem_gateChildren_exists (prev : Wire (edgeCount n) g → SignedPairDNF n)
    (k : Fin g) {S : SignedPairDNF n} (hS : S ∈ gateChildren prog prev k) :
    ∃ a : Fin (Unbounded.signature.Arity (prog.lines k).op),
      S = prev ((prog.lines k).wires a) ∨ S = (prev ((prog.lines k).wires a)).not :=
  mem_gateChildrenLine_exists prev (prog.lines k) hS

private theorem gateChildrenLine_eval_and (prev : Wire (edgeCount n) g → SignedPairDNF n)
    {l : Line Unbounded.signature (edgeCount n) g} {m : ℕ} (hop : l.op = .and m)
    (G : Finset (Edge n)) :
    (∀ S ∈ gateChildrenLine prev l, S.eval G = true) ↔
      ∀ a, (prev (l.wires a)).eval G = true := by
  rcases l with ⟨op, wires⟩
  cases hop
  simp only [gateChildrenLine, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff]

private theorem gateChildrenLine_eval_or (prev : Wire (edgeCount n) g → SignedPairDNF n)
    {l : Line Unbounded.signature (edgeCount n) g} {m : ℕ} (hop : l.op = .or m)
    (G : Finset (Edge n)) :
    (∀ S ∈ gateChildrenLine prev l, S.eval G = true) ↔
      ∀ a, (prev (l.wires a)).eval G = false := by
  rcases l with ⟨op, wires⟩
  cases hop
  simp [gateChildrenLine, SignedPairDNF.eval_not]

/-- Unshrunk raw `SignedPairDNF` for a non-`.not` gate `k` at layer `ℓ → ℓ + 1`. -/
@[expose] noncomputable def rawGateAt (P : ApproxParams) (U : Finset (Fin n)) (st : ApproxState n g)
    (k : Fin g) : SignedPairDNF n :=
  if prog.depthsWith Unbounded.andOrCost k ≤ st.level then
    st.wireApprox (.gate k)
  else if prog.depthsWith Unbounded.andOrCost k = st.level + 1 then
    match (prog.lines k).op with
    | .and _ =>
      ⟨false, approxAndRaw (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
        (gateChildren prog st.wireApprox k)⟩
    | .or _ =>
      ⟨true, approxAndRaw (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
        (gateChildren prog st.wireApprox k)⟩
    | .not => SignedPairDNF.const false
  else
    SignedPairDNF.const false

theorem rawGateAt_of_le (P : ApproxParams) (U : Finset (Fin n)) (st : ApproxState n g) (k : Fin g)
    (hk : prog.depthsWith Unbounded.andOrCost k ≤ st.level) :
    rawGateAt prog P U st k = st.wireApprox (.gate k) := by
  unfold rawGateAt
  simp [hk]

theorem rawGateAt_of_eq_succ_and (P : ApproxParams) (U : Finset (Fin n)) (st : ApproxState n g)
    (k : Fin g) {m : ℕ} (hk : prog.depthsWith Unbounded.andOrCost k = st.level + 1)
    (hop : (prog.lines k).op = .and m) :
    rawGateAt prog P U st k =
      ⟨false, approxAndRaw (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
        (List.ofFn fun a => st.wireApprox ((prog.lines k).wires a))⟩ := by
  unfold rawGateAt gateChildren
  simp only [eq_false (by omega : ¬ prog.depthsWith Unbounded.andOrCost k ≤ st.level),
    eq_true hk, ↓reduceIte]
  generalize prog.lines k = l at hop ⊢
  rcases l with ⟨op, wires⟩
  cases hop
  rfl

theorem rawGateAt_of_eq_succ_or (P : ApproxParams) (U : Finset (Fin n)) (st : ApproxState n g)
    (k : Fin g) {m : ℕ} (hk : prog.depthsWith Unbounded.andOrCost k = st.level + 1)
    (hop : (prog.lines k).op = .or m) :
    rawGateAt prog P U st k =
      ⟨true, approxAndRaw (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
        (List.ofFn fun a => (st.wireApprox ((prog.lines k).wires a)).not)⟩ := by
  unfold rawGateAt gateChildren
  simp only [eq_false (by omega : ¬ prog.depthsWith Unbounded.andOrCost k ≤ st.level),
    eq_true hk, ↓reduceIte]
  generalize prog.lines k = l at hop ⊢
  rcases l with ⟨op, wires⟩
  cases hop
  rfl

@[simp] theorem rawGateAt_of_eq_succ_not (P : ApproxParams) (U : Finset (Fin n))
    (st : ApproxState n g) (k : Fin g)
    (hk : prog.depthsWith Unbounded.andOrCost k = st.level + 1)
    (hop : (prog.lines k).op = .not) :
    rawGateAt prog P U st k = SignedPairDNF.const false := by
  unfold rawGateAt
  simp [hk, hop]

@[simp] theorem rawGateAt_of_gt (P : ApproxParams) (U : Finset (Fin n)) (st : ApproxState n g)
    (k : Fin g) (hk : st.level + 1 < prog.depthsWith Unbounded.andOrCost k) :
    rawGateAt prog P U st k = SignedPairDNF.const false := by
  have hk_not : ¬ prog.depthsWith Unbounded.andOrCost k ≤ st.level := by omega
  have hk_ne : prog.depthsWith Unbounded.andOrCost k ≠ st.level + 1 := by omega
  unfold rawGateAt
  simp [hk_not, hk_ne]

/-- Good subsampling/shrink event for stepping `(U, st) → (U', G_step)`. -/
structure StepGood (P : ApproxParams) (U U' : Finset (Fin n)) (G_step : Finset (Edge n))
    (st : ApproxState n g) : Prop where
  /-- The subsampled vertex set `U'` meets the layer-`(ℓ + 1)` size threshold. -/
  size_ge : sizeThresh n P.βStep (st.level + 1) ≤ (U'.card : ℝ)
  /-- The subsampled vertex set `U'` still has at least `P.k` vertices. -/
  k_le_card : P.k ≤ U'.card
  /-- Every active non-`.not` gate's raw `PairDNF` shrinks cleanly on `(U', G_step)`. -/
  shrinkGood : ∀ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 →
    (prog.lines k).op ≠ .not →
    ShrinkGoodFor U' G_step P.p P.γShrunk (rawGateAt prog P U st k).body

/-- One-layer state transition `stepApproxState`. -/
noncomputable def stepApproxState (P : ApproxParams) (U U' : Finset (Fin n))
    (G_ext G_step : Finset (Edge n)) (st : ApproxState n g) : ApproxState n g :=
  open scoped Classical in
  let inVal' : Fin (edgeCount n) → SignedPairDNF n := fun i =>
    let e := (edgeEquiv n).symm i
    if e ∈ cliqueEdges U' then SignedPairDNF.edgeLit e
    else SignedPairDNF.const (decide (e ∈ G_ext ∪ G_step))
  let gateVal' : Fin g → SignedPairDNF n := fun k =>
    if prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 then
      restrictRawSigned U' G_step P.s (rawGateAt prog P U st k)
    else SignedPairDNF.const false
  ⟨st.level + 1, extendNot prog inVal' gateVal',
   st.allGood && decide (StepGood prog P U U' G_step st)⟩

@[simp, scoped grind =] theorem stepApproxState_level (P : ApproxParams) (U U' : Finset (Fin n))
    (G_ext G_step : Finset (Edge n)) (st : ApproxState n g) :
    (stepApproxState prog P U U' G_ext G_step st).level = st.level + 1 := by
  unfold stepApproxState
  rfl

@[simp] theorem stepApproxState_allGood_eq_true_iff (P : ApproxParams) (U U' : Finset (Fin n))
    (G_ext G_step : Finset (Edge n)) (st : ApproxState n g) :
    (stepApproxState prog P U U' G_ext G_step st).allGood = true ↔
      st.allGood = true ∧ StepGood prog P U U' G_step st := by
  open scoped Classical in
  unfold stepApproxState
  simp [Bool.and_eq_true]

@[simp] theorem stepApproxState_allGood_of_false (P : ApproxParams) (U U' : Finset (Fin n))
    (G_ext G_step : Finset (Edge n)) {st : ApproxState n g} (h : st.allGood = false) :
    (stepApproxState prog P U U' G_ext G_step st).allGood = false := by
  unfold stepApproxState
  simp [h]

@[simp] theorem stepApproxState_wireApprox_input (P : ApproxParams) (U U' : Finset (Fin n))
    (G_ext G_step : Finset (Edge n)) (st : ApproxState n g) (i : Fin (edgeCount n)) :
    (stepApproxState prog P U U' G_ext G_step st).wireApprox (.input i) =
      open scoped Classical in
      if (edgeEquiv n).symm i ∈ cliqueEdges U' then SignedPairDNF.edgeLit ((edgeEquiv n).symm i)
      else SignedPairDNF.const (decide ((edgeEquiv n).symm i ∈ G_ext ∪ G_step)) := by
  unfold stepApproxState
  rfl

theorem stepApproxState_wireApprox_gate_not (P : ApproxParams) (U U' : Finset (Fin n))
    (G_ext G_step : Finset (Edge n)) (st : ApproxState n g) (k : Fin g)
    (hop : (prog.lines k).op = .not) :
    (stepApproxState prog P U U' G_ext G_step st).wireApprox (.gate k) =
      ((stepApproxState prog P U U' G_ext G_step st).wireApprox
        ((prog.lines k).wires ⟨0, by simp [hop]⟩)).not := by
  unfold stepApproxState
  dsimp only
  exact extendNot_gate_not prog _ _ k hop

theorem stepApproxState_wireApprox_gate_ne_not (P : ApproxParams) (U U' : Finset (Fin n))
    (G_ext G_step : Finset (Edge n)) (st : ApproxState n g) (k : Fin g)
    (hop : (prog.lines k).op ≠ .not) :
    (stepApproxState prog P U U' G_ext G_step st).wireApprox (.gate k) =
      if prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 then
        restrictRawSigned U' G_step P.s (rawGateAt prog P U st k)
      else SignedPairDNF.const false := by
  unfold stepApproxState
  dsimp only
  exact extendNot_gate_ne_not prog _ _ k hop

/-! ### Section 3: Structural and semantic invariants (`StateValid`, `AllAgree`, `AllSmall`) -/

/-- Structural well-formedness invariant on `(U, G_ext, st)`. -/
structure StateValid (P : ApproxParams) (U : Finset (Fin n)) (G_ext : Finset (Edge n))
    (st : ApproxState n g) : Prop where
  /-- Current layer index does not exceed the target depth `P.d`. -/
  level_le : st.level ≤ P.d
  /-- Exterior sampled edges are disjoint from the active clique `cliqueEdges U`. -/
  disjoint_ext : Disjoint G_ext (cliqueEdges U)
  /-- Input-wire approximators never have negative clauses. -/
  input_hasNeg_false : ∀ i : Fin (edgeCount n), (st.wireApprox (.input i)).body.hasNeg = false
  /-- Negation gates preserve the underlying `PairDNF` body of their input wire. -/
  not_body_eq : ∀ (k : Fin g) (hop : (prog.lines k).op = .not),
    (st.wireApprox (.gate k)).body = (st.wireApprox ((prog.lines k).wires ⟨0, by simp [hop]⟩)).body
  /-- When `allGood` holds, `U` meets the layer vertex-size threshold. -/
  size_ge : st.allGood = true → sizeThresh n P.βStep st.level ≤ (U.card : ℝ)
  /-- When `allGood` holds, `U` still contains at least `P.k` vertices. -/
  k_le_card : st.allGood = true → P.k ≤ U.card
  /-- When `allGood` holds, every wire of depth `≤ st.level` is well-formed on `cliqueEdges U`. -/
  wellFormed : st.allGood = true →
    ∀ w : Wire (edgeCount n) g, prog.wireDepthsWith Unbounded.andOrCost w ≤ st.level →
      (st.wireApprox w).body.WellFormed (cliqueEdges U) P.p P.γ (widthAt P.s st.level)

/-- Semantic agreement on every wire of depth `≤ st.level`. -/
@[expose] def AllAgree (G_ext G_in E_X : Finset (Edge n)) (st : ApproxState n g) : Prop :=
  ∀ w : Wire (edgeCount n) g, prog.wireDepthsWith Unbounded.andOrCost w ≤ st.level →
    (st.wireApprox w).eval (G_in ∪ E_X) =
      prog.trace Unbounded.interpretation (toBitString (G_ext ∪ G_in ∪ E_X)) w

/-- `SmallOn` invariant across all wires of depth `≤ st.level`: `ChildSmallOrLit` on depth `0`,
and full `PairDNF.SmallOn` on every wire of depth `≥ 1`. -/
structure AllSmall (k : ℕ) (G_in E_X : Finset (Edge n)) (st : ApproxState n g) : Prop where
  /-- Every wire at depth `≤ st.level` is either small on `(G_in, E_X)` or an edge literal. -/
  childSmallOrLit : ∀ w : Wire (edgeCount n) g,
    prog.wireDepthsWith Unbounded.andOrCost w ≤ st.level →
      ChildSmallOrLit k G_in E_X (st.wireApprox w)
  /-- Every wire of positive AND/OR depth `≤ st.level` satisfies full `PairDNF.SmallOn`. -/
  bodySmallOn : ∀ w : Wire (edgeCount n) g,
    prog.wireDepthsWith Unbounded.andOrCost w ≤ st.level →
      1 ≤ prog.wireDepthsWith Unbounded.andOrCost w →
        (st.wireApprox w).body.SmallOn k G_in E_X

end ProgramTransition

/-- Numeric conditions on `ApproxParams` guaranteeing `StateValid` preservation and clean bounds. -/
structure ParamsStepOK (n : ℕ) (P : ApproxParams) : Prop where
  hk : 3 ≤ P.k
  hs : 1 ≤ P.s
  hn : P.k ≤ n
  hp0 : 0 ≤ P.p
  hp1 : P.p ≤ 1
  hq0 : 0 ≤ P.q
  hq1 : P.q ≤ 1
  hγ0 : 0 ≤ P.γ
  hγ1 : P.γ ≤ 1
  hpγ : P.p ≤ P.γ
  hγsh0 : 0 < P.γShrunk
  hτ0 : 0 < P.τ
  hτ1 : P.τ ≤ 1
  hL1 : 1 ≤ P.L
  hβ0 : 0 ≤ P.βStep
  hγ_clean : ∀ ℓ < P.d,
    (2 : ℝ) ^ (P.s * widthAt P.s ℓ + P.s * (P.rPosAt ℓ + widthAt P.s ℓ) + P.rPosAt ℓ) * P.γ *
      P.τ⁻¹ ^ P.rPosAt ℓ ≤ 1
  hγ_sh_sm : ∀ ℓ < P.d, P.shrunkStepSpread ℓ ≤ 1
  hγ_sh_out : ∀ ℓ < P.d,
    P.shrunkStepSpread ℓ * ((2 : ℝ) ^ (2 * widthAt P.s (ℓ + 1) + 2)) ^ (P.s + 1) ≤ P.γ

theorem ParamsStepOK.one_le_n {P : ApproxParams} (hP : ParamsStepOK n P) : 1 ≤ n := by
  have hk := hP.hk
  have hn := hP.hn
  omega

theorem ParamsStepOK.two_le_k {P : ApproxParams} (hP : ParamsStepOK n P) : 2 ≤ P.k := by
  have hk := hP.hk
  omega

section WellFormedHelpers

/-- Lift a `PairDNF.WellFormed` certificate to `RawPairDNF.WellFormed` with weaker width and
spread bounds. -/
private theorem pairDNF_wellFormed_toRaw {V : Finset (Edge n)} {p γ M_dom M_neg : ℝ}
    {r rOut : ℕ} {F : PairDNF n} (hwf : F.WellFormed V p γ r)
    (hr : r ≤ rOut) (hM_dom : γ ≤ M_dom) (hM_neg : γ ≤ M_neg) :
    RawPairDNF.WellFormed V p M_dom M_neg rOut F := by
  obtain ⟨hdom_wf, hdom_sp, hneg_wf⟩ := hwf
  refine ⟨fun A hA => ?_, hdom_sp.mono_gamma hM_dom, fun A hA => ?_⟩
  · obtain ⟨_, hcard, hsub⟩ := hdom_wf A hA
    exact ⟨hcard.trans hr, hsub⟩
  · obtain ⟨hneg_terms, hneg_sp, hneg_disj⟩ := hneg_wf A hA
    refine ⟨fun B hB => ?_, hneg_sp.mono_gamma hM_neg, hneg_disj⟩
    obtain ⟨hne, hcard, hsub⟩ := hneg_terms B hB
    exact ⟨hne, hcard.trans hr, hsub⟩

/-- Monotonicity of `RawPairDNF.WellFormed` in the domain and negative spread bounds. -/
private theorem rawPairDNF_wellFormed_mono {V : Finset (Edge n)} {p M₁ M₂ N₁ N₂ : ℝ}
    {rOut : ℕ} {F : PairDNF n} (hraw : RawPairDNF.WellFormed V p M₁ N₁ rOut F)
    (hM : M₁ ≤ M₂) (hN : N₁ ≤ N₂) :
    RawPairDNF.WellFormed V p M₂ N₂ rOut F := by
  obtain ⟨hdom_raw, hdom_sp, hneg_raw⟩ := hraw
  refine ⟨hdom_raw, hdom_sp.mono_gamma hM, fun A hA => ?_⟩
  obtain ⟨hneg_terms, hneg_sp, hneg_disj⟩ := hneg_raw A hA
  exact ⟨hneg_terms, hneg_sp.mono_gamma hN, hneg_disj⟩

/-- Monotonicity of `PairDNF.WellFormed` in the spread parameter `γ`. -/
private theorem pairDNF_wellFormed_mono_gamma {V : Finset (Edge n)} {p γ₁ γ₂ : ℝ}
    {r : ℕ} {F : PairDNF n} (hwf : F.WellFormed V p γ₁ r) (hγ : γ₁ ≤ γ₂) :
    F.WellFormed V p γ₂ r := by
  obtain ⟨hdom_wf, hdom_sp, hneg_wf⟩ := hwf
  refine ⟨hdom_wf, hdom_sp.mono_gamma hγ, fun A hA => ?_⟩
  obtain ⟨hneg_terms, hneg_sp, hneg_disj⟩ := hneg_wf A hA
  exact ⟨hneg_terms, hneg_sp.mono_gamma hγ, hneg_disj⟩

private theorem edgeLit_wellFormed {P : ApproxParams} (hP : ParamsStepOK n P)
    {V : Finset (Edge n)} {r : ℕ} (hr : 1 ≤ r) {e : Edge n} (he : e ∈ V) :
    (SignedPairDNF.edgeLit e).body.WellFormed V P.p P.γ r := by
  refine ⟨fun A hA => ?_, isSpread_singleton hP.hp0 hP.hp1 hP.hpγ {e},
    fun _ _ => ⟨fun _ h => absurd h (notMem_empty _), isSpread_empty hP.hγ0,
      fun _ h => absurd h (notMem_empty _)⟩⟩
  obtain rfl := mem_singleton.mp hA
  exact ⟨singleton_nonempty e, by simpa using hr, singleton_subset_iff.mpr he⟩

end WellFormedHelpers

section StateInvariants

variable {g : ℕ} (prog : Program Unbounded.signature (edgeCount n) g)

private theorem not_gate_depth_eq (k : Fin g) (hop : (prog.lines k).op = .not) :
    prog.depthsWith Unbounded.andOrCost k =
      prog.wireDepthsWith Unbounded.andOrCost ((prog.lines k).wires ⟨0, by simp [hop]⟩) := by
  have hcost : Unbounded.andOrCost (prog.lines k).op = 0 := by
    simp [hop]
  rw [prog.depthsWith_eq_depthWith_lines, Line.depthWith_eq_sup, hcost, add_zero]
  have h0 : ∀ a : Fin (Unbounded.signature.Arity (prog.lines k).op), a = ⟨0, by simp [hop]⟩ := by
    intro a
    have ha : a.val < Unbounded.Op.arity (prog.lines k).op := a.isLt
    have h1 : Unbounded.Op.arity (prog.lines k).op = 1 := by
      simp [hop]
    apply Fin.ext
    change a.val = 0
    omega
  have huniv : (univ : Finset (Fin (Unbounded.signature.Arity (prog.lines k).op))) =
      {⟨0, by simp [hop]⟩} := by
    ext a
    simp [h0 a]
  rw [huniv, Finset.sup_singleton]

private theorem gate_child_depth_le {k : Fin g} {ℓ : ℕ}
    (heq : prog.depthsWith Unbounded.andOrCost k = ℓ + 1)
    (hne : (prog.lines k).op ≠ .not) (a : Fin (Unbounded.signature.Arity (prog.lines k).op)) :
    prog.wireDepthsWith Unbounded.andOrCost ((prog.lines k).wires a) ≤ ℓ := by
  have hc := prog.wireDepthsWith_lines_add_le Unbounded.andOrCost k a
  rw [Unbounded.andOrCost_eq_one_of_ne_not hne] at hc
  omega

private theorem wire_induction_depth_zero {Q : Wire (edgeCount n) g → Prop}
    (hin : ∀ i, Q (.input i))
    (hnot : ∀ k (hop : (prog.lines k).op = .not),
      Q ((prog.lines k).wires ⟨0, by simp [hop]⟩) → Q (.gate k))
    {w : Wire (edgeCount n) g} (hw : prog.wireDepthsWith Unbounded.andOrCost w ≤ 0) : Q w := by
  refine prog.wire_induction
    (P := fun w => prog.wireDepthsWith Unbounded.andOrCost w ≤ 0 → Q w) ?_ ?_ w hw
  · intro i _
    exact hin i
  · intro k ih hk0
    by_cases hop : (prog.lines k).op = .not
    · exact hnot k hop (ih ⟨0, by simp [hop]⟩ ((not_gate_depth_eq prog k hop).symm.le.trans hk0))
    · have hc := prog.cost_le_depthsWith Unbounded.andOrCost k
      rw [Unbounded.andOrCost_eq_one_of_ne_not hop] at hc
      have hk0' : prog.depthsWith Unbounded.andOrCost k ≤ 0 := hk0
      omega

/-- Lift a negation-invariant property of wires at depth `≤ ℓ` to every child in `gateChildren`. -/
private theorem gateChildren_forall {prev : Wire (edgeCount n) g → SignedPairDNF n} {ℓ : ℕ}
    {Q : SignedPairDNF n → Prop} (hQ_not : ∀ {S}, Q S → Q S.not)
    (hQ_prev : ∀ w, prog.wireDepthsWith Unbounded.andOrCost w ≤ ℓ → Q (prev w))
    {k : Fin g} (heq : prog.depthsWith Unbounded.andOrCost k = ℓ + 1)
    (hne : (prog.lines k).op ≠ .not) :
    ∀ S ∈ gateChildren prog prev k, Q S := by
  intro S hS
  obtain ⟨a, rfl | rfl⟩ := mem_gateChildren_exists prog prev k hS
  · exact hQ_prev _ (gate_child_depth_le prog heq hne a)
  · exact hQ_not (hQ_prev _ (gate_child_depth_le prog heq hne a))

/-- Every child of a depth-`(ℓ + 1)` non-`.not` gate is well-formed on `cliqueEdges U`. -/
theorem gateChildren_wellFormed {P : ApproxParams} {U : Finset (Fin n)} {G_ext : Finset (Edge n)}
    {st : ApproxState n g} (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true)
    {k : Fin g} (heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1)
    (hne : (prog.lines k).op ≠ .not) :
    ∀ S ∈ gateChildren prog st.wireApprox k,
      S.body.WellFormed (cliqueEdges U) P.p P.γ (widthAt P.s st.level) :=
  gateChildren_forall prog id (hval.wellFormed hgood) heq hne

private theorem rawGateAt_body_eq_approxAndRaw (P : ApproxParams) (U : Finset (Fin n))
    (st : ApproxState n g) {k : Fin g} (heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1)
    (hne : (prog.lines k).op ≠ .not) :
    (rawGateAt prog P U st k).body =
      approxAndRaw (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
        (gateChildren prog st.wireApprox k) := by
  cases hop' : (prog.lines k).op with
  | not => exact absurd hop' hne
  | and _ => simp [rawGateAt, heq, hop']
  | or _ => simp [rawGateAt, heq, hop']

/-- Base layer `0` satisfies `StateValid` deterministically on `(univ, ∅)`. -/
theorem baseApproxState_valid {P : ApproxParams} (hP : ParamsStepOK n P) :
    StateValid prog P univ ∅ (baseApproxState prog) where
  level_le := Nat.zero_le _
  disjoint_ext := disjoint_empty_left _
  input_hasNeg_false := fun _ => PairDNF.hasNeg_eq_false_iff.mpr fun _ _ => rfl
  not_body_eq := fun k hop => by
    rw [baseApproxState_wireApprox_gate_not prog k hop]
    rfl
  size_ge := fun _ => by simp [sizeThresh, baseApproxState]
  k_le_card := fun _ => by simpa using hP.hn
  wellFormed := fun _ w hw =>
    wire_induction_depth_zero prog
      (Q := fun w => ((baseApproxState prog).wireApprox w).body.WellFormed (cliqueEdges univ)
        P.p P.γ (widthAt P.s 0))
      (fun _ => edgeLit_wellFormed hP (by simp [widthAt]) (by simp))
      (fun k hop ih => by
        dsimp only [baseApproxState]
        rwa [extendNot_gate_not prog _ _ k hop])
      hw

/-- Base layer `0` satisfies `AllAgree` on every interior edge set `G_in` and planted set `E_X`. -/
theorem baseApproxState_allAgree (G_in E_X : Finset (Edge n)) :
    AllAgree prog ∅ G_in E_X (baseApproxState prog) := by
  intro w hw
  refine wire_induction_depth_zero prog
    (Q := fun w => ((baseApproxState prog).wireApprox w).eval (G_in ∪ E_X) =
      prog.trace Unbounded.interpretation (toBitString (∅ ∪ G_in ∪ E_X)) w)
    ?_ ?_ hw
  · intro i
    dsimp only [baseApproxState]
    have hi : i = edgeEquiv n ((edgeEquiv n).symm i) := ((edgeEquiv n).apply_symm_apply i).symm
    rw [extendNot_input, Program.trace_input, SignedPairDNF.eval_edgeLit]
    conv_rhs => rw [hi]
    rw [toBitString_edgeEquiv, empty_union]
  · intro k hop ih
    dsimp only [baseApproxState]
    rw [extendNot_gate_not prog _ _ k hop, SignedPairDNF.eval_not,
      prog.trace_gate, Unbounded.interpretation_of_op_eq_not hop]
    exact congrArg (!·) ih

/-- Base layer `0` satisfies `AllSmall` on every interior edge set `G_in` and planted set `E_X`. -/
theorem baseApproxState_allSmall (k : ℕ) (G_in E_X : Finset (Edge n)) :
    AllSmall prog k G_in E_X (baseApproxState prog) where
  childSmallOrLit := fun w hw =>
    wire_induction_depth_zero prog
      (Q := fun w => ChildSmallOrLit k G_in E_X ((baseApproxState prog).wireApprox w))
      (fun i => Or.inr fun _ hA => ⟨⟨(edgeEquiv n).symm i, mem_singleton.mp hA⟩, rfl⟩)
      (fun j hop ih => by
        dsimp only [baseApproxState]
        rwa [extendNot_gate_not prog _ _ j hop])
      hw
  bodySmallOn := fun w hw hge => by
    have hw0 : prog.wireDepthsWith Unbounded.andOrCost w ≤ 0 := hw
    omega

/-- Raw well-formedness of `rawGateAt` for every non-`.not` gate of depth `≤ st.level + 1`. -/
theorem rawGateAt_wellFormed {P : ApproxParams} (hP : ParamsStepOK n P)
    {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) (hgood : st.allGood = true)
    (k : Fin g) (hkd : prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1)
    (hop : (prog.lines k).op ≠ .not) :
    RawPairDNF.WellFormed (cliqueEdges U) P.p (P.rawDomSpread st.level) (P.rawNegSpread st.level)
      (P.rRawAt st.level) (rawGateAt prog P U st k).body := by
  by_cases hle : prog.depthsWith Unbounded.andOrCost k ≤ st.level
  · -- Gate `k` was already approximated at layer `≤ st.level`; lift its existing `WellFormed`.
    have hReq : (rawGateAt prog P U st k).body = (st.wireApprox (.gate k)).body := by
      simp [rawGateAt, hle]
    rw [hReq]
    exact pairDNF_wellFormed_toRaw (hval.wellFormed hgood (.gate k) hle)
      (r_le_rRaw hP.hs) (le_max_left _ _) (le_max_left _ _)
  · -- Gate `k` is newly approximated at layer `st.level + 1` via `approxAndRaw`.
    have heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1 := by omega
    rw [rawGateAt_body_eq_approxAndRaw prog P U st heq hop]
    have hraw := approxAndRaw_wellFormed (V := cliqueEdges U) (p := P.p) (γ := P.γ) (τ := P.τ)
      (s := P.s) (r := widthAt P.s st.level) (thresh := P.thresh)
      (children := gateChildren prog st.wireApprox k)
      hP.hp0 hP.hp1 hP.hγ0 hP.hγ1 hP.hτ0 hP.hτ1 (widthAt_pos hP.hs st.level)
      (P.thresh_antitone hP.hL1) (fun t _ => P.thresh_one_le hP.hL1 t)
      (P.thresh_nonneg hP.hL1) (gateChildren_wellFormed prog hval hgood heq hop)
      (hP.hγ_clean st.level hlt)
    exact rawPairDNF_wellFormed_mono hraw (le_max_right _ _) (le_max_right _ _)

/-- `stepApproxState` preserves `StateValid`. -/
theorem stepApproxState_valid {P : ApproxParams} (hP : ParamsStepOK n P)
    {U U' : Finset (Fin n)} {G_ext G_step : Finset (Edge n)} {st : ApproxState n g}
    (hU' : U' ⊆ U) (hGstep : G_step ⊆ cliqueEdges U \ cliqueEdges U')
    (hval : StateValid prog P U G_ext st) (hlt : st.level < P.d) :
    StateValid prog P U' (G_ext ∪ G_step) (stepApproxState prog P U U' G_ext G_step st) := by
  have hdisj : Disjoint (G_ext ∪ G_step) (cliqueEdges U') :=
    disjoint_union_left.mpr ⟨disjoint_of_subset_right (cliqueEdges_mono hU') hval.disjoint_ext,
      disjoint_of_subset_left hGstep disjoint_sdiff_self_left⟩
  refine ⟨(stepApproxState_level prog P U U' G_ext G_step st).trans_le (Nat.succ_le_of_lt hlt),
    hdisj, fun i => ?_,
    fun k hop => by
      rw [stepApproxState_wireApprox_gate_not prog P U U' G_ext G_step st k hop]
      rfl,
    fun hgood' =>
      ((stepApproxState_allGood_eq_true_iff prog P U U' G_ext G_step st).mp hgood').2.size_ge,
    fun hgood' =>
      ((stepApproxState_allGood_eq_true_iff prog P U U' G_ext G_step st).mp hgood').2.k_le_card,
    fun hgood' w hw => ?_⟩
  · -- Input wires map to either a single positive literal or a constant, neither having negatives.
    dsimp only [stepApproxState]
    rw [extendNot_input]
    split_ifs <;> exact PairDNF.hasNeg_eq_false_iff.mpr fun _ _ => rfl
  · -- Wire induction establishing `PairDNF.WellFormed` on `cliqueEdges U'` at width `ℓ + 1`.
    obtain ⟨hgood, hstep⟩ :=
      (stepApproxState_allGood_eq_true_iff prog P U U' G_ext G_step st).mp hgood'
    refine prog.wire_induction
        (P := fun w => prog.wireDepthsWith Unbounded.andOrCost w ≤ st.level + 1 →
          ((stepApproxState prog P U U' G_ext G_step st).wireApprox w).body.WellFormed
            (cliqueEdges U') P.p P.γ (widthAt P.s (st.level + 1))) ?_ ?_ w hw
    · intro i _
      dsimp only [stepApproxState]
      rw [extendNot_input]
      split_ifs with he
      · exact edgeLit_wellFormed hP (widthAt_pos hP.hs (st.level + 1)) he
      · exact PairDNF.wellFormed_empty _ hP.hγ0 _
    · intro k ih hkd
      have hkd' : prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 := hkd
      by_cases hop : (prog.lines k).op = .not
      · dsimp only [stepApproxState]
        rw [extendNot_gate_not prog _ _ k hop]
        exact ih ⟨0, by simp [hop]⟩ ((not_gate_depth_eq prog k hop).symm.le.trans hkd')
      · dsimp only [stepApproxState]
        rw [extendNot_gate_ne_not prog _ _ k hop]
        simp only [hkd', ↓reduceIte, restrictRawSigned]
        have hraw := rawGateAt_wellFormed prog hP hval hlt hgood k hkd' hop
        have hres := restrictRawPairDNF_wellFormed (U := U) (U' := U') (G_step := G_step)
          (p := P.p) (γ' := P.γShrunk) (s := P.s) (r := P.rRawAt st.level)
          hP.hp0 hP.hγsh0.le hP.hs (hP.hγ_sh_sm st.level hlt) hraw (hstep.shrinkGood k hkd' hop)
        exact pairDNF_wellFormed_mono_gamma hres (hP.hγ_sh_out st.level hlt)

/-! ### Section 4: Single-layer bad events and deterministic step reduction -/

/-- Bad evaluation events on `U` during `approxAndRaw` at layer `ℓ → ℓ + 1`. -/
@[expose] def RawBadEval (P : ApproxParams) (U : Finset (Fin n)) (st : ApproxState n g)
    (G E_X : Finset (Edge n)) : Prop :=
  (∃ j : Fin g, prog.depthsWith Unbounded.andOrCost j ≤ st.level ∧
      (prog.lines j).op ≠ .not ∧
      (st.wireApprox (.gate j)).body.hasNeg = true ∧
      (diffExpand P.s (st.wireApprox (.gate j)).body.dom
        (st.wireApprox (.gate j)).body ∅).trunc.eval (G ∪ E_X)) ∨
  (∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 ∧
      (prog.lines k).op ≠ .not ∧
      ((andRawPosList (gateChildren prog st.wireApprox k) ≠ [] ∧
          (posBranch P.s (andRawPosList (gateChildren prog st.wireApprox k))).trunc.eval
            (G ∪ E_X)) ∨
        (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
          (gateChildren prog st.wireApprox k)).trunc.eval (G ∪ E_X) ∨
        (∃ x ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
            (gateChildren prog st.wireApprox k)).nodes,
          ∃ b ∈ (cleanAt (cliqueEdges U) P.p P.τ (P.rPosAt st.level) P.thresh
            (andRawItems P.s (gateChildren prog st.wireApprox k)) x).batches,
            ¬b.GoodOn G E_X)))

/-- Bad evaluation events on `(U', G_step)` during `restrictRawSigned` at layer `ℓ → ℓ + 1`. -/
@[expose] def RestrBadEval (P : ApproxParams) (U U' : Finset (Fin n)) (G_step : Finset (Edge n))
    (st : ApproxState n g) (G_in E_X : Finset (Edge n)) : Prop :=
  ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
    (prog.lines k).op ≠ .not ∧
    ((restrictFiberTrunc U' G_step P.s (rawGateAt prog P U st k).body).eval (G_in ∪ E_X) ∨
      (restrictZeroA U' G_step (rawGateAt prog P U st k).body ≠ ∅ ∧
        (posBranch P.s (restrictZeroList U' G_step (rawGateAt prog P U st k).body)).trunc.eval
          (G_in ∪ E_X)) ∨
      (restrictZeroA U' G_step (rawGateAt prog P U st k).body ≠ ∅ ∧
        (diffExpand P.s (restrictDZero U' G_step P.s (rawGateAt prog P U st k).body)
          (restrictPosPair U' G_step P.s (rawGateAt prog P U st k).body) ∅).trunc.eval
          (G_in ∪ E_X)))

/-- Bad high-potential `SmallOn` witness events on `U` during `approxAndRaw` at layer
`ℓ → ℓ + 1`. -/
@[expose] def RawBadSmall (P : ApproxParams) (U : Finset (Fin n)) (st : ApproxState n g)
    (G E_X : Finset (Edge n)) : Prop :=
  (∃ j : Fin g, prog.depthsWith Unbounded.andOrCost j ≤ st.level ∧
      (prog.lines j).op ≠ .not ∧
      (st.wireApprox (.gate j)).body.hasNeg = true ∧
      ∃ y ∈ (diffExpand P.s (st.wireApprox (.gate j)).body.dom
        (st.wireApprox (.gate j)).body ∅).nodes,
        y ⊆ G ∪ E_X ∧ ((P.k : ℝ) + 1) / 4 ≤ potential P.k (y ∩ E_X)) ∨
  (∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k = st.level + 1 ∧
      (prog.lines k).op ≠ .not ∧
      ((andRawPosList (gateChildren prog st.wireApprox k) ≠ [] ∧
          ∃ y ∈ (posBranch P.s (andRawPosList (gateChildren prog st.wireApprox k))).nodes,
            y ⊆ G ∪ E_X ∧ ((P.k : ℝ) + 1) / 4 ≤ potential P.k (y ∩ E_X)) ∨
        (∃ y ∈ (approxAndRawOut (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level) P.thresh
            (gateChildren prog st.wireApprox k)).nodes,
          y ⊆ G ∪ E_X ∧ ((P.k : ℝ) + 1) / 4 ≤ potential P.k (y ∩ E_X))))

/-- Bad high-potential `SmallOn` witness events on `(U', G_step)` during `restrictRawSigned`. -/
@[expose] def RestrBadSmall (P : ApproxParams) (U U' : Finset (Fin n)) (G_step : Finset (Edge n))
    (st : ApproxState n g) (G_in E_X : Finset (Edge n)) : Prop :=
  ∃ k : Fin g, prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 ∧
    (prog.lines k).op ≠ .not ∧
    ((∃ y ∈ restrictFiberNodes U' G_step P.s (rawGateAt prog P U st k).body,
        y ⊆ G_in ∪ E_X ∧ ((P.k : ℝ) + 1) / 4 ≤ potential P.k (y ∩ E_X)) ∨
      (restrictZeroA U' G_step (rawGateAt prog P U st k).body ≠ ∅ ∧
        ∃ y ∈ (posBranch P.s (restrictZeroList U' G_step (rawGateAt prog P U st k).body)).nodes,
          y ⊆ G_in ∪ E_X ∧ ((P.k : ℝ) + 1) / 4 ≤ potential P.k (y ∩ E_X)) ∨
      (restrictZeroA U' G_step (rawGateAt prog P U st k).body ≠ ∅ ∧
        ∃ y ∈ (diffExpand P.s (restrictDZero U' G_step P.s (rawGateAt prog P U st k).body)
          (restrictPosPair U' G_step P.s (rawGateAt prog P U st k).body) ∅).nodes,
          y ⊆ G_in ∪ E_X ∧ ((P.k : ℝ) + 1) / 4 ≤ potential P.k (y ∩ E_X)))

/-- Any child of a depth-`(ℓ + 1)` non-`.not` gate with `hasNeg = true` inherits its body from a
non-`.not` gate wire at depth `≤ ℓ`. -/
private theorem exists_gate_of_mem_gateChildren_hasNeg
    {P : ApproxParams} {U : Finset (Fin n)} {G_ext : Finset (Edge n)} {st : ApproxState n g}
    (hval : StateValid prog P U G_ext st) {k : Fin g}
    (heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1)
    (hne : (prog.lines k).op ≠ .not) {S : SignedPairDNF n}
    (hS : S ∈ gateChildren prog st.wireApprox k) (hneg : S.body.hasNeg = true) :
    ∃ j : Fin g, prog.depthsWith Unbounded.andOrCost j ≤ st.level ∧
      (prog.lines j).op ≠ .not ∧
      S.body = (st.wireApprox (.gate j)).body := by
  obtain ⟨a, hSa⟩ := mem_gateChildren_exists prog st.wireApprox k hS
  have hbody_eq : S.body = (st.wireApprox ((prog.lines k).wires a)).body := by
    rcases hSa with rfl | rfl <;> rfl
  have hdep := gate_child_depth_le prog heq hne a
  rw [hbody_eq] at hneg ⊢
  refine prog.wire_induction
    (P := fun w => prog.wireDepthsWith Unbounded.andOrCost w ≤ st.level →
      (st.wireApprox w).body.hasNeg = true →
      ∃ j : Fin g, prog.depthsWith Unbounded.andOrCost j ≤ st.level ∧
        (prog.lines j).op ≠ .not ∧
        (st.wireApprox w).body = (st.wireApprox (.gate j)).body)
    ?_ ?_ ((prog.lines k).wires a) hdep hneg
  · intro i _ hni
    rw [hval.input_hasNeg_false i] at hni
    cases hni
  · intro j ih hjd hnj
    by_cases hop : (prog.lines j).op = .not
    · have hbe := hval.not_body_eq j hop
      rw [hbe] at hnj ⊢
      exact ih ⟨0, by simp [hop]⟩ ((not_gate_depth_eq prog j hop).symm.le.trans hjd) hnj
    · exact ⟨j, hjd, hop, rfl⟩

/-- Input-wire case of `step_allAgree_of_not_bad`. -/
private theorem step_allAgree_input {U' : Finset (Fin n)} {G_ext G_step G_in E_X : Finset (Edge n)}
    (hGin : G_in ⊆ cliqueEdges U') (hEX : E_X ⊆ cliqueEdges U')
    (hdisj_ext : Disjoint (G_ext ∪ G_step) (cliqueEdges U')) (i : Fin (edgeCount n)) :
    (if (edgeEquiv n).symm i ∈ cliqueEdges U' then SignedPairDNF.edgeLit ((edgeEquiv n).symm i)
      else SignedPairDNF.const (decide ((edgeEquiv n).symm i ∈ G_ext ∪ G_step))).eval (G_in ∪ E_X) =
      toBitString (G_ext ∪ G_step ∪ G_in ∪ E_X) i := by
  set e := (edgeEquiv n).symm i
  have hi : i = edgeEquiv n e := ((edgeEquiv n).apply_symm_apply i).symm
  conv_rhs => rw [hi]
  rw [toBitString_edgeEquiv]
  split_ifs with he
  · simp only [SignedPairDNF.eval_edgeLit]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_iff, mem_union]
    refine ⟨fun h => h.elim (fun hg => Or.inl (Or.inr hg)) Or.inr, fun h => ?_⟩
    have h1 : e ∉ G_ext ∪ G_step := fun hmem => disjoint_left.mp hdisj_ext hmem he
    simp only [mem_union, not_or] at h1
    rcases h with ((hext | hst) | hg) | hex
    · exact absurd hext h1.1
    · exact absurd hst h1.2
    · exact Or.inl hg
    · exact Or.inr hex
  · simp only [SignedPairDNF.eval_const]
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_iff, mem_union]
    refine ⟨fun h => Or.inl (Or.inl h), fun h => ?_⟩
    rcases h with ((hext | hst) | hg) | hex
    · exact Or.inl hext
    · exact Or.inr hst
    · exact absurd (hGin hg) he
    · exact absurd (hEX hex) he

/-- Deterministic one-step preservation of `AllAgree` outside `RawBadEval` and `RestrBadEval`. -/
theorem step_allAgree_of_not_bad {P : ApproxParams} (hP : ParamsStepOK n P)
    {U U' : Finset (Fin n)} {G_ext G_step G_in E_X : Finset (Edge n)} {st : ApproxState n g}
    (hU' : U' ⊆ U) (hGstep : G_step ⊆ cliqueEdges U \ cliqueEdges U')
    (hGin : G_in ⊆ cliqueEdges U') (hEX : E_X ⊆ cliqueEdges U')
    (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true)
    (hagree : AllAgree prog G_ext (G_step ∪ G_in) E_X st)
    (hnRaw : ¬RawBadEval prog P U st (G_step ∪ G_in) E_X)
    (hnRestr : ¬RestrBadEval prog P U U' G_step st G_in E_X) :
    AllAgree prog (G_ext ∪ G_step) G_in E_X (stepApproxState prog P U U' G_ext G_step st) := by
  have hdisj_step : Disjoint G_step (cliqueEdges U') :=
    disjoint_of_subset_left hGstep disjoint_sdiff_self_left
  have hdisj_ext : Disjoint (G_ext ∪ G_step) (cliqueEdges U') :=
    disjoint_union_left.mpr
      ⟨disjoint_of_subset_right (cliqueEdges_mono hU') hval.disjoint_ext, hdisj_step⟩
  have hGinEX : G_in ∪ E_X ⊆ cliqueEdges U' := union_subset hGin hEX
  have htot_eq : G_ext ∪ G_step ∪ G_in ∪ E_X = G_ext ∪ (G_step ∪ G_in) ∪ E_X := by
    simp only [union_assoc]
  have hr_pos : 1 ≤ widthAt P.s st.level := widthAt_pos hP.hs st.level
  intro w hw
  refine prog.wire_induction
      (P := fun w => prog.wireDepthsWith Unbounded.andOrCost w ≤ st.level + 1 →
        ((stepApproxState prog P U U' G_ext G_step st).wireApprox w).eval (G_in ∪ E_X) =
          prog.trace Unbounded.interpretation (toBitString (G_ext ∪ G_step ∪ G_in ∪ E_X)) w)
      ?_ ?_ w hw
  · -- Input wire: agree via `step_allAgree_input`.
    intro i _
    dsimp only [stepApproxState]
    rw [extendNot_input, Program.trace_input]
    exact step_allAgree_input hGin hEX hdisj_ext i
  · -- Gate wire: dispatch `.not` vs. non-`.not` gates.
    intro k ih hkd
    have hkd' : prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 := hkd
    by_cases hop : (prog.lines k).op = .not
    · dsimp only [stepApproxState]
      rw [extendNot_gate_not prog _ _ k hop, SignedPairDNF.eval_not, prog.trace_gate,
        Unbounded.interpretation_of_op_eq_not hop]
      exact congrArg (!·)
        (ih ⟨0, by simp [hop]⟩ ((not_gate_depth_eq prog k hop).symm.le.trans hkd'))
    · have hne : (prog.lines k).op ≠ .not := hop
      dsimp only [stepApproxState]
      rw [extendNot_gate_ne_not prog _ _ k hne]
      simp only [hkd', ↓reduceIte]
      set R := rawGateAt prog P U st k
      -- First undo vertex restriction using `¬RestrBadEval`.
      have hrestr : (restrictRawSigned U' G_step P.s R).eval (G_in ∪ E_X) =
          R.eval ((G_step ∪ G_in) ∪ E_X) := by
        rw [restrictRawSigned_eval_eq hGinEX hdisj_step
          (fun A' hA' hA'G ⟨B, hB, hBG⟩ => hnRestr ⟨k, hkd', hne, Or.inl ⟨A' ∪ B,
            mem_biUnion.mpr ⟨A', hA', mem_image.mpr ⟨B, hB, rfl⟩⟩, union_subset hA'G hBG⟩⟩)
          (fun hz htr => hnRestr ⟨k, hkd', hne, Or.inr (Or.inl ⟨hz, htr⟩)⟩)
          (fun hz htr => hnRestr ⟨k, hkd', hne, Or.inr (Or.inr ⟨hz, htr⟩)⟩), union_assoc]
      rw [hrestr, htot_eq]
      -- Next evaluate `R`: either inherited from layer `≤ st.level` or built by `approxAndRaw`.
      by_cases hle : prog.depthsWith Unbounded.andOrCost k ≤ st.level
      · have hReq : R = st.wireApprox (.gate k) := by simp [R, rawGateAt, hle]
        rw [hReq]
        exact hagree (.gate k) hle
      · have heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1 := by omega
        have hev := approxAndRaw_eval_iff (V := cliqueEdges U) (p := P.p) (γ := P.γ) (τ := P.τ)
          (s := P.s) (r := widthAt P.s st.level) (thresh := P.thresh)
          hP.hp0 hP.hp1 hP.hγ0 hP.hτ0 hP.hτ1 hr_pos (P.thresh_antitone hP.hL1)
          (fun t _ => P.thresh_one_le hP.hL1 t) (P.thresh_nonneg hP.hL1)
          (gateChildren_wellFormed prog hval hgood heq hne)
          (fun S hS _ hneg htr => by
            obtain ⟨j, hjd, hjne, hbe⟩ :=
              exists_gate_of_mem_gateChildren_hasNeg prog hval heq hne hS hneg
            exact hnRaw (Or.inl ⟨j, hjd, hjne, hbe ▸ hneg, hbe ▸ htr⟩))
          (fun hne' htr => hnRaw (Or.inr ⟨k, heq, hne, Or.inl ⟨hne', htr⟩⟩))
          (fun htr => hnRaw (Or.inr ⟨k, heq, hne, Or.inr (Or.inl htr)⟩))
          (fun x hx b hb => not_not.mp fun hnb =>
            hnRaw (Or.inr ⟨k, heq, hne, Or.inr (Or.inr ⟨x, hx, b, hb, hnb⟩)⟩))
        have hch_agree : ∀ a,
            (st.wireApprox ((prog.lines k).wires a)).eval ((G_step ∪ G_in) ∪ E_X) =
              prog.trace Unbounded.interpretation (toBitString (G_ext ∪ (G_step ∪ G_in) ∪ E_X))
                ((prog.lines k).wires a) :=
          fun a => hagree _ (gate_child_depth_le prog heq hne a)
        cases hop' : (prog.lines k).op with
        | not => exact absurd hop' hne
        | and m =>
          have hReq : R = ⟨false, approxAndRaw (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level)
              P.thresh (gateChildren prog st.wireApprox k)⟩ := by simp [R, rawGateAt, heq, hop']
          rw [hReq, SignedPairDNF.eval, Bool.xor_false, prog.trace_gate, Bool.eq_iff_iff,
            decide_eq_true_iff, hev, Unbounded.interpretation_of_op_eq_and hop',
            gateChildren_eq_line, gateChildrenLine_eval_and st.wireApprox hop']
          exact forall_congr' fun a => by rw [hch_agree a]
        | or m =>
          have hReq : R = ⟨true, approxAndRaw (cliqueEdges U) P.p P.τ P.s (widthAt P.s st.level)
              P.thresh (gateChildren prog st.wireApprox k)⟩ := by simp [R, rawGateAt, heq, hop']
          rw [hReq, SignedPairDNF.eval, Bool.xor_true, prog.trace_gate, Bool.eq_iff_iff,
            Bool.not_eq_true', decide_eq_false_iff_not, hev,
            Unbounded.interpretation_of_op_eq_or hop',
            gateChildren_eq_line, gateChildrenLine_eval_or st.wireApprox hop']
          push Not
          exact exists_congr fun a => by rw [hch_agree a, Bool.ne_false_iff]

/-- Deterministic one-step preservation of `AllSmall` outside `RawBadEval`, `RawBadSmall`, and
`RestrBadSmall`. -/
theorem step_allSmall_of_not_bad {P : ApproxParams} (hP : ParamsStepOK n P)
    {U U' : Finset (Fin n)} {G_ext G_step G_in E_X : Finset (Edge n)} {st : ApproxState n g}
    (hEX : E_X ⊆ cliqueEdges U')
    (hval : StateValid prog P U G_ext st) (hgood : st.allGood = true)
    (hsmall : AllSmall prog P.k (G_step ∪ G_in) E_X st)
    (hnRaw : ¬RawBadEval prog P U st (G_step ∪ G_in) E_X)
    (hnRawSm : ¬RawBadSmall prog P U st (G_step ∪ G_in) E_X)
    (hnRestrSm : ¬RestrBadSmall prog P U U' G_step st G_in E_X) :
    AllSmall prog P.k G_in E_X (stepApproxState prog P U U' G_ext G_step st) := by
  have hr_pos : 1 ≤ widthAt P.s st.level := widthAt_pos hP.hs st.level
  have hmain : ∀ w : Wire (edgeCount n) g,
      prog.wireDepthsWith Unbounded.andOrCost w ≤ st.level + 1 →
        ChildSmallOrLit P.k G_in E_X
          ((stepApproxState prog P U U' G_ext G_step st).wireApprox w) ∧
        (1 ≤ prog.wireDepthsWith Unbounded.andOrCost w →
          ((stepApproxState prog P U U' G_ext G_step st).wireApprox w).body.SmallOn
            P.k G_in E_X) := by
    intro w hw
    refine prog.wire_induction
        (P := fun w => prog.wireDepthsWith Unbounded.andOrCost w ≤ st.level + 1 →
          ChildSmallOrLit P.k G_in E_X
            ((stepApproxState prog P U U' G_ext G_step st).wireApprox w) ∧
          (1 ≤ prog.wireDepthsWith Unbounded.andOrCost w →
            ((stepApproxState prog P U U' G_ext G_step st).wireApprox w).body.SmallOn P.k G_in E_X))
        ?_ ?_ w hw
    · -- Input wires become single edge literals or constants.
      intro i _
      refine ⟨?_, fun h => by simp at h⟩
      dsimp only [stepApproxState]
      rw [extendNot_input]
      split_ifs with he
      · exact Or.inr fun _ hA => ⟨⟨(edgeEquiv n).symm i, mem_singleton.mp hA⟩, rfl⟩
      · exact Or.inl ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩
    · -- Gate wires: preserve through `.not`, or apply `approxAndRaw_smallOn` + restriction.
      intro k ih hkd
      have hkd' : prog.depthsWith Unbounded.andOrCost k ≤ st.level + 1 := hkd
      by_cases hop : (prog.lines k).op = .not
      · dsimp only [stepApproxState]
        rw [extendNot_gate_not prog _ _ k hop]
        have hdep := not_gate_depth_eq prog k hop
        obtain ⟨hcs, hbs⟩ := ih ⟨0, by simp [hop]⟩ (hdep.symm.le.trans hkd')
        exact ⟨hcs, fun hge => hbs (hdep ▸ hge)⟩
      · have hne : (prog.lines k).op ≠ .not := hop
        have hsm_k : ((stepApproxState prog P U U' G_ext G_step st).wireApprox
            (.gate k)).body.SmallOn P.k G_in E_X := by
          dsimp only [stepApproxState]
          rw [extendNot_gate_ne_not prog _ _ k hne]
          simp only [hkd', ↓reduceIte, restrictRawSigned]
          -- First establish `SmallOn` for the unshrunk raw gate on `(G_step ∪ G_in, E_X)`.
          have hRsm : (rawGateAt prog P U st k).body.SmallOn P.k (G_step ∪ G_in) E_X := by
            by_cases hle : prog.depthsWith Unbounded.andOrCost k ≤ st.level
            · simp only [rawGateAt, hle, ↓reduceIte]
              have hge1 : 1 ≤ prog.depthsWith Unbounded.andOrCost k :=
                Unbounded.andOrCost_eq_one_of_ne_not hne ▸
                  prog.cost_le_depthsWith Unbounded.andOrCost k
              exact hsmall.bodySmallOn (.gate k) hle hge1
            · have heq : prog.depthsWith Unbounded.andOrCost k = st.level + 1 := by omega
              rw [rawGateAt_body_eq_approxAndRaw prog P U st heq hne]
              exact approxAndRaw_smallOn hP.hk hP.hp0 hP.hp1 hP.hγ0 hP.hτ0 hP.hτ1 hr_pos
                (P.thresh_antitone hP.hL1) (fun t _ => P.thresh_one_le hP.hL1 t)
                (P.thresh_nonneg hP.hL1) (gateChildren_wellFormed prog hval hgood heq hne)
                (gateChildren_forall prog id (fun w hw' => hsmall.childSmallOrLit w hw') heq hne)
                (fun x hx b hb => not_not.mp fun hnb =>
                  hnRaw (Or.inr ⟨k, heq, hne, Or.inr (Or.inr ⟨x, hx, b, hb, hnb⟩)⟩))
                (fun S hS _ hneg y hy hyG => lt_of_not_ge fun hge => by
                  obtain ⟨j, hjd, hjne, hbe⟩ :=
                    exists_gate_of_mem_gateChildren_hasNeg prog hval heq hne hS hneg
                  exact hnRawSm (Or.inl ⟨j, hjd, hjne, hbe ▸ hneg, y, hbe ▸ hy, hyG, hge⟩))
                (fun hne' y hy hyG => lt_of_not_ge fun hge =>
                  hnRawSm (Or.inr ⟨k, heq, hne, Or.inl ⟨hne', y, hy, hyG, hge⟩⟩))
                (fun y hy hyG => lt_of_not_ge fun hge =>
                  hnRawSm (Or.inr ⟨k, heq, hne, Or.inr ⟨y, hy, hyG, hge⟩⟩))
          -- Then restrict to `(U', G_step)` using `¬RestrBadSmall`.
          exact restrictRawPairDNF_smallOn hP.hk hEX hRsm
            (fun y hy hyG => lt_of_not_ge fun hge =>
              hnRestrSm ⟨k, hkd', hne, Or.inl ⟨y, hy, hyG, hge⟩⟩)
            (fun hz y hy hyG => lt_of_not_ge fun hge =>
              hnRestrSm ⟨k, hkd', hne, Or.inr (Or.inl ⟨hz, y, hy, hyG, hge⟩)⟩)
            (fun hz y hy hyG => lt_of_not_ge fun hge =>
              hnRestrSm ⟨k, hkd', hne, Or.inr (Or.inr ⟨hz, y, hy, hyG, hge⟩)⟩)
        exact ⟨Or.inl hsm_k, fun _ => hsm_k⟩
  exact ⟨fun w hw => (hmain w hw).1, fun w hw hge => (hmain w hw).2 hge⟩

end StateInvariants

end Cslib.Circuits.Boolean.RossmanClique
