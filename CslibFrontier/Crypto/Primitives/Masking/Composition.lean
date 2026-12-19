/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.Masking.Basic

import CslibFrontier.Tactic.FinsetCard

/-!
# Non-Adaptive Compositional Wiring Steps for Masking Gadgets

This module proves intermediate compositional wiring theorems for the **non-adaptive, glitch-free,
distribution-level (`PMF`)** probing-security abstractions (`IsTNI`, `IsTSNI`, `IsTPINI`) defined in
`CslibFrontier.Crypto.Primitives.Masking.Basic`, explicitly exposing all intermediate wires passed
between composed gadgets to adversarial probes. These results are intermediate non-adaptive steps
rather than registered published adaptive or hardware-glitch-extended endpoints (adaptive and
glitch-extended extensions and endpoint registration are tracked in `#18294`):

* **Sequential unary composition (`UnaryGadget.seq`)**:
  - `comp_tNI_tNI_isTNI`: composing two non-adaptive `t`-NI unary gadgets yields a `t`-NI gadget.
  - `comp_tNI_tSNI_isTSNI`: non-adaptive step motivated by Barthe et al. showing that composing a
    `t`-SNI gadget at the output of a `t`-NI gadget yields a `t`-SNI gadget.
  - `comp_tSNI_tNI_isTSNI`: composing a `t`-NI gadget at the output of a `t`-SNI gadget also yields
    a `t`-SNI gadget (and hence `t`-NI).
  - `comp_tPINI`: non-adaptive step motivated by Cassiers and Standaert showing that sequential
    composition of `t`-PINI gadgets is `t`-PINI.
* **Refresh-protected fan-out (`BinaryGadget.fanoutWithRefresh`)**:
  - `fanoutWithRefresh_isTSNI`: non-adaptive step motivated by Barthe et al. showing that wiring a
    `t`-SNI refresh gadget on one input branch of a `t`-SNI binary gadget eliminates input-share
    amplification, yielding a `t`-SNI unary gadget `a ↦ G(a, R(a))`.
* **Diagonal fan-out and parallel binary wiring (`BinaryGadget.diag`, `wireBinary`)**:
  - `BinaryGadget.IsTPINI.diag`: non-adaptive step motivated by Cassiers and Standaert showing that
    fanning a single input into both inputs of a `t`-PINI binary gadget requires zero refresh
    gadgets and remains `t`-PINI.
  - `wire_tPINI`: non-adaptive step motivated by Cassiers and Standaert showing that feeding two
    `t`-PINI unary gadgets into a `t`-PINI binary gadget is `t`-PINI with zero extra refresh
    gadgets.
  - `wire_tSNI`: feeding two `t`-NI unary gadgets into a `t`-SNI binary gadget is `t`-SNI.

## Main definitions

* `Cslib.Crypto.Primitives.Masking.SeqWire`, `Cslib.Crypto.Primitives.Masking.SeqWire.eval`,
  `Cslib.Crypto.Primitives.Masking.UnaryGadget.seq`: sequential composition of unary gadgets with
  probeable intermediate shares.
* `Cslib.Crypto.Primitives.Masking.BinaryGadget.fanoutWithRefresh`: feeding one input sharing
  directly and one refreshed copy into a binary gadget.
* `Cslib.Crypto.Primitives.Masking.BinaryGadget.diag`: diagonal fan-out `a ↦ G(a, a)`.
* `Cslib.Crypto.Primitives.Masking.WireBinaryWire`,
  `Cslib.Crypto.Primitives.Masking.WireBinaryWire.eval`,
  `Cslib.Crypto.Primitives.Masking.wireBinary`: parallel unary-into-binary gadget wiring with
  probeable intermediate shares.

## Main results

* `Cslib.Crypto.Primitives.Masking.comp_tNI_tNI_isTNI`,
  `Cslib.Crypto.Primitives.Masking.comp_tNI_tSNI_isTSNI`,
  `Cslib.Crypto.Primitives.Masking.comp_tSNI_tNI_isTSNI`,
  `Cslib.Crypto.Primitives.Masking.comp_tPINI`: non-adaptive sequential unary composition steps.
* `Cslib.Crypto.Primitives.Masking.fanoutWithRefresh_isTSNI`: non-adaptive `t`-SNI refresh step
  breaking input-share amplification on fan-out into a `t`-SNI binary gadget.
* `Cslib.Crypto.Primitives.Masking.BinaryGadget.IsTPINI.diag`,
  `Cslib.Crypto.Primitives.Masking.wire_tPINI`,
  `Cslib.Crypto.Primitives.Masking.wire_tSNI`: non-adaptive fan-out and binary wiring steps.

## Background

The theorems in this module formalize intermediate non-adaptive, glitch-free compositional steps
motivated by the following literature, rather than registered published endpoints (adaptive and
glitch-extended extensions are tracked in `#18294`):

* G. Barthe, S. Belaïd, F. Dupressoir, P.-A. Fouque, B. Grégoire, P.-Y. Strub, R. Zucchini,
  *Strong Non-Interference and Type-Directed Higher-Order Masking*, ACM CCS 2016.
* G. Cassiers, F.-X. Standaert, *Trivially and Efficiently Composing Masked Gadgets with Probe
  Isolating Non-Interference*, IACR TCHES 2020(2).
-/

public section

namespace Cslib.Crypto.Primitives.Masking

private theorem card_preimage_eq_card_filter {α β γ : Type*} [DecidableEq γ]
    (O : Finset β) (f : α → β) (hf : Function.Injective f) (tag : β → γ) (k : γ)
    (htag : ∀ b, tag b = k ↔ ∃ a, f a = b) :
    (O.preimage f fun _ _ _ _ h => hf h).card = (O.filter fun b => tag b = k).card := by
  refine Finset.card_bij (fun a _ => f a) ?_ (fun _ _ _ _ h => hf h) ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_preimage.mp ha, (htag (f a)).mpr ⟨a, rfl⟩⟩
  · intro b hb
    rcases Finset.mem_filter.mp hb with ⟨hbO, hbk⟩
    rcases (htag b).mp hbk with ⟨a, rfl⟩
    exact ⟨a, Finset.mem_preimage.mpr hbO, rfl⟩

/-! ### Sequential composition and refresh-protected fan-out -/

/-- Probeable internal wires of a two-stage wiring whose first stage has wires `W₁`, passes an
intermediate `(d + 1)`-sharing across `mid`, and feeds a second stage with wires `W₂`. -/
inductive SeqWire (W₁ W₂ : Type*) (d : ℕ) where
  /-- Internal wire belonging to the first gadget. -/
  | first : W₁ → SeqWire W₁ W₂ d
  /-- Intermediate share passed from the first gadget to the second gadget. -/
  | mid : Fin (d + 1) → SeqWire W₁ W₂ d
  /-- Internal wire belonging to the second gadget. -/
  | second : W₂ → SeqWire W₁ W₂ d

/-- Evaluate a `SeqWire` from the execution traces of the two composed stages. -/
@[expose] def SeqWire.eval {F : Type*} {W₁ W₂ : Type*} {d : ℕ}
    (tr₁ : GadgetTrace F d W₁) (tr₂ : GadgetTrace F d W₂) : SeqWire W₁ W₂ d → F
  | .first w₁ => tr₁.wires w₁
  | .mid i => tr₁.output i
  | .second w₂ => tr₂.wires w₂

/-- Sequential composition of unary gadgets `G₁` followed by `G₂`: executes `G₁`, passes its
output sharing as the input of `G₂`, and exposes `G₁`'s wires, the intermediate sharing, and
`G₂`'s wires as internal probes. -/
@[expose] noncomputable def UnaryGadget.seq {F : Type*} {d : ℕ} {W₁ W₂ : Type*}
    (G₁ : UnaryGadget F d W₁) (G₂ : UnaryGadget F d W₂) :
    UnaryGadget F d (SeqWire W₁ W₂ d) where
  eval a :=
    (G₁.eval a).bind fun tr₁ =>
      (G₂.eval tr₁.output).map fun tr₂ =>
        ⟨SeqWire.eval tr₁ tr₂, tr₂.output⟩

/-- Output distribution of sequential composition `G₁.seq G₂`. -/
@[simp]
theorem UnaryGadget.outputDist_seq {F : Type*} {d : ℕ} {W₁ W₂ : Type*}
    (G₁ : UnaryGadget F d W₁) (G₂ : UnaryGadget F d W₂) (a : Sharing F d) :
    (G₁.seq G₂).outputDist a = (G₁.outputDist a).bind G₂.outputDist := by
  simp only [UnaryGadget.outputDist, UnaryGadget.seq, PMF.map_bind, PMF.map_comp, PMF.bind_map]
  rfl

/-- Refresh-protected fan-out: passes input `a` directly as the first argument of a binary gadget
`G` and a refreshed copy `R(a)` as the second argument, exposing all wires of `R`, the refreshed
intermediate sharing, and all wires of `G`. -/
@[expose] noncomputable def BinaryGadget.fanoutWithRefresh {F : Type*} {d : ℕ} {W_R W_G : Type*}
    (R : UnaryGadget F d W_R) (G : BinaryGadget F d W_G) :
    UnaryGadget F d (SeqWire W_R W_G d) where
  eval a :=
    (R.eval a).bind fun tr₁ =>
      (G.eval a tr₁.output).map fun tr₂ =>
        ⟨SeqWire.eval tr₁ tr₂, tr₂.output⟩

/-- Output distribution of refresh-protected fan-out `fanoutWithRefresh R G`. -/
@[simp]
theorem BinaryGadget.outputDist_fanoutWithRefresh {F : Type*} {d : ℕ} {W_R W_G : Type*}
    (R : UnaryGadget F d W_R) (G : BinaryGadget F d W_G) (a : Sharing F d) :
    (G.fanoutWithRefresh R).outputDist a = (R.outputDist a).bind (G.outputDist a) := by
  simp only [UnaryGadget.outputDist, BinaryGadget.fanoutWithRefresh, PMF.map_bind, PMF.map_comp,
    PMF.bind_map]
  rfl

private noncomputable def seqFirst {W₁ W₂ : Type*} {d : ℕ} (O : Finset (SeqWire W₁ W₂ d)) :
    Finset W₁ :=
  O.preimage SeqWire.first fun _ _ _ _ h => SeqWire.first.inj h

private noncomputable def seqMid {W₁ W₂ : Type*} {d : ℕ} (O : Finset (SeqWire W₁ W₂ d)) :
    Finset (Fin (d + 1)) :=
  O.preimage SeqWire.mid fun _ _ _ _ h => SeqWire.mid.inj h

private noncomputable def seqSecond {W₁ W₂ : Type*} {d : ℕ} (O : Finset (SeqWire W₁ W₂ d)) :
    Finset W₂ :=
  O.preimage SeqWire.second fun _ _ _ _ h => SeqWire.second.inj h

private theorem card_seqWire_split {W₁ W₂ : Type*} {d : ℕ} (O : Finset (SeqWire W₁ W₂ d)) :
    (seqFirst O).card + (seqMid O).card + (seqSecond O).card = O.card := by
  let tag : SeqWire W₁ W₂ d → Fin 3
    | .first _ => 0
    | .mid _ => 1
    | .second _ => 2
  have hpart : ∑ k : Fin 3, (O.filter fun w => tag w = k).card = O.card :=
    (Finset.sum_card_fiberwise_eq_card_filter (s := O) (t := Finset.univ) (g := tag)).trans
      (by simp)
  rw [Fin.sum_univ_three] at hpart
  dsimp only [seqFirst, seqMid, seqSecond]
  rw [card_preimage_eq_card_filter O SeqWire.first (fun _ _ h => SeqWire.first.inj h) tag 0
      (fun w => by cases w <;> simp [tag]),
    card_preimage_eq_card_filter O SeqWire.mid (fun _ _ h => SeqWire.mid.inj h) tag 1
      (fun w => by cases w <;> simp [tag]),
    card_preimage_eq_card_filter O SeqWire.second (fun _ _ h => SeqWire.second.inj h) tag 2
      (fun w => by cases w <;> simp [tag])]
  exact hpart

private def combineSeqView {F : Type*} {W₁ W₂ : Type*} {d : ℕ}
    {O_int : Finset (SeqWire W₁ W₂ d)} {O_out J : Finset (Fin (d + 1))}
    (v₁ : ProbeView F (seqFirst O_int) (seqMid O_int ∪ J))
    (v₂ : ProbeView F (seqSecond O_int) O_out) :
    ProbeView F O_int O_out where
  internal w :=
    match hw : w.val with
    | .first w₁ => v₁.internal ⟨w₁, Finset.mem_preimage.mpr (hw ▸ w.property)⟩
    | .mid i => v₁.output ⟨i, Finset.mem_union_left J (Finset.mem_preimage.mpr (hw ▸ w.property))⟩
    | .second w₂ => v₂.internal ⟨w₂, Finset.mem_preimage.mpr (hw ▸ w.property)⟩
  output := v₂.output

private theorem combineSeqView_observe {F : Type*} {W₁ W₂ : Type*} {d : ℕ}
    (O_int : Finset (SeqWire W₁ W₂ d)) (O_out J : Finset (Fin (d + 1)))
    (tr₁ : GadgetTrace F d W₁) (tr₂ : GadgetTrace F d W₂) :
    combineSeqView (J := J)
      (tr₁.observe (seqFirst O_int) (seqMid O_int ∪ J))
      (tr₂.observe (seqSecond O_int) O_out) =
      GadgetTrace.observe O_int O_out ⟨SeqWire.eval tr₁ tr₂, tr₂.output⟩ := by
  ext ⟨w, hw⟩
  · cases w with
    | first _ => rfl
    | mid _ => rfl
    | second _ => rfl
  · rfl

private theorem observe_twoStage_eq {F : Type*} {d : ℕ} {W₁ W₂ : Type*}
    (p₁ : PMF (GadgetTrace F d W₁)) (step₂ : Sharing F d → PMF (GadgetTrace F d W₂))
    (O_int : Finset (SeqWire W₁ W₂ d)) (O_out J : Finset (Fin (d + 1)))
    (sim₂ : (↥J → F) → PMF (ProbeView F (seqSecond O_int) O_out))
    (hsim₂ : ∀ y, (step₂ y).map (GadgetTrace.observe (seqSecond O_int) O_out) =
      sim₂ (J.restrict y)) :
    (p₁.bind fun tr₁ => (step₂ tr₁.output).map fun tr₂ =>
        ⟨SeqWire.eval tr₁ tr₂, tr₂.output⟩).map (GadgetTrace.observe O_int O_out) =
      (p₁.map (GadgetTrace.observe (seqFirst O_int) (seqMid O_int ∪ J))).bind fun v₁ =>
        (sim₂ (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right v₁.output)).map
          (combineSeqView v₁) := by
  simp only [PMF.map_bind, PMF.map_comp]
  have hinner : ∀ tr₁ : GadgetTrace F d W₁,
      (step₂ tr₁.output).map
          (GadgetTrace.observe O_int O_out ∘ fun tr₂ => ⟨SeqWire.eval tr₁ tr₂, tr₂.output⟩) =
        (sim₂ (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right
            (tr₁.observe (seqFirst O_int) (seqMid O_int ∪ J)).output)).map
          (combineSeqView (tr₁.observe (seqFirst O_int) (seqMid O_int ∪ J))) := by
    intro tr₁
    have hfun : (GadgetTrace.observe O_int O_out ∘ fun tr₂ => ⟨SeqWire.eval tr₁ tr₂, tr₂.output⟩) =
        combineSeqView (J := J) (tr₁.observe (seqFirst O_int) (seqMid O_int ∪ J)) ∘
          GadgetTrace.observe (seqSecond O_int) O_out := by
      funext tr₂
      exact (combineSeqView_observe O_int O_out J tr₁ tr₂).symm
    rw [hfun, ← PMF.map_comp]
    exact congrArg (PMF.map (combineSeqView (tr₁.observe (seqFirst O_int) (seqMid O_int ∪ J))))
      (hsim₂ tr₁.output)
  simp_rw [hinner]
  exact (PMF.bind_map p₁ (GadgetTrace.observe (seqFirst O_int) (seqMid O_int ∪ J))
    (fun v₁ => (sim₂ (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right v₁.output)).map
      (combineSeqView v₁))).symm

/-- Intermediate non-adaptive, glitch-free composition step: sequential composition of two `t`-NI
unary gadgets is `t`-NI. -/
theorem comp_tNI_tNI_isTNI {F : Type*} {d t : ℕ} {W₁ W₂ : Type*}
    {G₁ : UnaryGadget F d W₁} {G₂ : UnaryGadget F d W₂}
    (h₁ : G₁.IsTNI t) (h₂ : G₂.IsTNI t) : (G₁.seq G₂).IsTNI t := by
  intro O_int O_out hle
  have hsplit := card_seqWire_split O_int
  obtain ⟨J, sim₂, hJ, hsim₂⟩ := h₂ (seqSecond O_int) O_out (by omega)
  have h1le : (seqFirst O_int).card + (seqMid O_int ∪ J).card ≤ O_int.card + O_out.card := by
    have hu := Finset.card_union_le (seqMid O_int) J
    omega
  obtain ⟨I, sim₁, hI, hsim₁⟩ := h₁ (seqFirst O_int) (seqMid O_int ∪ J) (h1le.trans hle)
  refine ⟨I, fun aI => (sim₁ aI).bind fun v₁ =>
    (sim₂ (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right v₁.output)).map
      (combineSeqView v₁),
    hI.trans h1le, fun a => ?_⟩
  refine (observe_twoStage_eq (G₁.eval a) G₂.eval O_int O_out J sim₂ hsim₂).trans ?_
  change (G₁.observe _ _ a).bind _ = _
  rw [hsim₁ a]

/-- Intermediate non-adaptive, glitch-free composition step (motivated by Barthe et al.; not a
registered adaptive or glitch-extended endpoint, tracked in `#18294`): composing a `t`-SNI gadget
at the output of a `t`-NI gadget yields a `t`-SNI gadget. -/
theorem comp_tNI_tSNI_isTSNI {F : Type*} {d t : ℕ} {W₁ W₂ : Type*}
    {G₁ : UnaryGadget F d W₁} {G₂ : UnaryGadget F d W₂}
    (h₁ : G₁.IsTNI t) (h₂ : G₂.IsTSNI t) : (G₁.seq G₂).IsTSNI t := by
  intro O_int O_out hle
  have hsplit := card_seqWire_split O_int
  obtain ⟨J, sim₂, hJ, hsim₂⟩ := h₂ (seqSecond O_int) O_out (by omega)
  have h1le : (seqFirst O_int).card + (seqMid O_int ∪ J).card ≤ O_int.card := by
    have hu := Finset.card_union_le (seqMid O_int) J
    omega
  obtain ⟨I, sim₁, hI, hsim₁⟩ := h₁ (seqFirst O_int) (seqMid O_int ∪ J) (by omega)
  refine ⟨I, fun aI => (sim₁ aI).bind fun v₁ =>
    (sim₂ (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right v₁.output)).map
      (combineSeqView v₁),
    hI.trans h1le, fun a => ?_⟩
  refine (observe_twoStage_eq (G₁.eval a) G₂.eval O_int O_out J sim₂ hsim₂).trans ?_
  change (G₁.observe _ _ a).bind _ = _
  rw [hsim₁ a]

/-- Intermediate non-adaptive, glitch-free composition step: composing a `t`-NI gadget at the output
of a `t`-SNI gadget yields a `t`-SNI gadget (and hence also `t`-NI via
`UnaryGadget.IsTSNI.toIsTNI`). -/
theorem comp_tSNI_tNI_isTSNI {F : Type*} {d t : ℕ} {W₁ W₂ : Type*}
    {G₁ : UnaryGadget F d W₁} {G₂ : UnaryGadget F d W₂}
    (h₁ : G₁.IsTSNI t) (h₂ : G₂.IsTNI t) : (G₁.seq G₂).IsTSNI t := by
  intro O_int O_out hle
  have hsplit := card_seqWire_split O_int
  obtain ⟨J, sim₂, hJ, hsim₂⟩ := h₂ (seqSecond O_int) O_out (by omega)
  have h1le : (seqFirst O_int).card + (seqMid O_int ∪ J).card ≤ t := by
    have hu := Finset.card_union_le (seqMid O_int) J
    omega
  obtain ⟨I, sim₁, hI, hsim₁⟩ := h₁ (seqFirst O_int) (seqMid O_int ∪ J) h1le
  refine ⟨I, fun aI => (sim₁ aI).bind fun v₁ =>
    (sim₂ (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right v₁.output)).map
      (combineSeqView v₁),
    by omega, fun a => ?_⟩
  refine (observe_twoStage_eq (G₁.eval a) G₂.eval O_int O_out J sim₂ hsim₂).trans ?_
  change (G₁.observe _ _ a).bind _ = _
  rw [hsim₁ a]

/-- Intermediate non-adaptive, glitch-free sequential `t`-PINI composition step (motivated by
Cassiers and Standaert; not a registered adaptive or glitch-extended endpoint, tracked in `#18294`):
the sequential composition of two `t`-PINI unary gadgets is `t`-PINI with zero extra refresh
gadgets. -/
theorem comp_tPINI {F : Type*} {d t : ℕ} {W₁ W₂ : Type*}
    {G₁ : UnaryGadget F d W₁} {G₂ : UnaryGadget F d W₂}
    (h₁ : G₁.IsTPINI t) (h₂ : G₂.IsTPINI t) : (G₁.seq G₂).IsTPINI t := by
  intro O_int O_out hle
  have hsplit := card_seqWire_split O_int
  obtain ⟨S₂, sim₂, hS₂, hsim₂⟩ := h₂ (seqSecond O_int) O_out (by omega)
  have h1le : (seqFirst O_int).card + (seqMid O_int ∪ (S₂ ∪ O_out)).card ≤ t := by
    finset_card
  obtain ⟨S₁, sim₁, hS₁, hsim₁⟩ := h₁ (seqFirst O_int) (seqMid O_int ∪ (S₂ ∪ O_out)) h1le
  have hsub : S₁ ∪ (seqMid O_int ∪ (S₂ ∪ O_out)) ⊆ (S₁ ∪ seqMid O_int ∪ S₂) ∪ O_out := by
    intro i hi
    simp only [Finset.mem_union] at hi ⊢
    tauto
  have hS : (S₁ ∪ seqMid O_int ∪ S₂).card ≤ O_int.card := by
    finset_card
  refine ⟨S₁ ∪ seqMid O_int ∪ S₂, fun aS =>
    (sim₁ (Finset.restrict₂ (π := fun _ => F) hsub aS)).bind fun v₁ =>
      (sim₂ (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right v₁.output)).map
        (combineSeqView v₁),
    hS, fun a => ?_⟩
  refine (observe_twoStage_eq (G₁.eval a) G₂.eval O_int O_out (S₂ ∪ O_out) sim₂ hsim₂).trans ?_
  dsimp only
  change (G₁.observe _ _ a).bind _ = _
  rw [hsim₁ a]
  rfl

/-- Intermediate non-adaptive, glitch-free fan-out composition step (motivated by Barthe et al.;
not a registered adaptive or glitch-extended endpoint, tracked in `#18294`): placing a `t`-SNI
refresh `R` on one branch of a `t`-SNI binary gadget `G` produces a `t`-SNI unary gadget
`a ↦ G(a, R(a))`. -/
theorem fanoutWithRefresh_isTSNI {F : Type*} {d t : ℕ} {W_R W_G : Type*}
    {R : UnaryGadget F d W_R} {G : BinaryGadget F d W_G}
    (hR : R.IsTSNI t) (hG : G.IsTSNI t) : (G.fanoutWithRefresh R).IsTSNI t := by
  intro O_int O_out hle
  have hsplit := card_seqWire_split O_int
  obtain ⟨I_a, I_b, sim_G, hIa, hIb, hsim_G⟩ := hG (seqSecond O_int) O_out (by omega)
  have hRle : (seqFirst O_int).card + (seqMid O_int ∪ I_b).card ≤ t := by
    have hu := Finset.card_union_le (seqMid O_int) I_b
    omega
  obtain ⟨I_R, sim_R, hIR, hsim_R⟩ := hR (seqFirst O_int) (seqMid O_int ∪ I_b) hRle
  have hcard : (I_a ∪ I_R).card ≤ O_int.card := by
    have hu := Finset.card_union_le I_a I_R
    omega
  refine ⟨I_a ∪ I_R, fun aI =>
    (sim_R (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right aI)).bind fun v₁ =>
      (sim_G (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_left aI)
        (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right v₁.output)).map
        (combineSeqView v₁),
    hcard, fun a => ?_⟩
  refine (observe_twoStage_eq (R.eval a) (G.eval a) O_int O_out I_b (sim_G (I_a.restrict a))
    (fun y => hsim_G a y)).trans ?_
  dsimp only
  change (R.observe _ _ a).bind _ = _
  rw [hsim_R a]
  rfl

/-! ### Diagonal fan-out and parallel binary wiring (`t`-PINI and `t`-SNI) -/

/-- Diagonal fan-out of a binary gadget `G`, passing the same input sharing `a` to both inputs. -/
@[expose] def BinaryGadget.diag {F : Type*} {d : ℕ} {Wire : Type*}
    (G : BinaryGadget F d Wire) : UnaryGadget F d Wire where
  eval a := G.eval a a

/-- Output distribution of `G.diag`. -/
@[simp]
theorem BinaryGadget.outputDist_diag {F : Type*} {d : ℕ} {Wire : Type*}
    (G : BinaryGadget F d Wire) (a : Sharing F d) :
    G.diag.outputDist a = G.outputDist a a := rfl

/-- Intermediate non-adaptive, glitch-free diagonal fan-out step (motivated by Cassiers and
Standaert; not a registered adaptive or glitch-extended endpoint, tracked in `#18294`): wiring a
single input sharing into both inputs of a `t`-PINI binary gadget stays `t`-PINI without any
refresh gadget. -/
theorem BinaryGadget.IsTPINI.diag {F : Type*} {d t : ℕ} {Wire : Type*}
    {G : BinaryGadget F d Wire} (h : G.IsTPINI t) : G.diag.IsTPINI t := by
  intro O_int O_out hle
  obtain ⟨S, sim, hS, hsim⟩ := h O_int O_out hle
  exact ⟨S, fun x => sim x x, hS, fun a => hsim a a⟩

/-- Probeable internal wires of `wireBinary G_a G_b G`: internal wires of `G_a`, its output shares
fed to `G`, internal wires of `G_b`, its output shares fed to `G`, and internal wires of `G`. -/
inductive WireBinaryWire (W_a W_b W_G : Type*) (d : ℕ) where
  /-- Internal wire of the left input gadget `G_a`. -/
  | left : W_a → WireBinaryWire W_a W_b W_G d
  /-- Intermediate share passed from `G_a` into `G`. -/
  | midLeft : Fin (d + 1) → WireBinaryWire W_a W_b W_G d
  /-- Internal wire of the right input gadget `G_b`. -/
  | right : W_b → WireBinaryWire W_a W_b W_G d
  /-- Intermediate share passed from `G_b` into `G`. -/
  | midRight : Fin (d + 1) → WireBinaryWire W_a W_b W_G d
  /-- Internal wire of the combining binary gadget `G`. -/
  | top : W_G → WireBinaryWire W_a W_b W_G d

/-- Evaluate a `WireBinaryWire` from the execution traces of the three composed gadgets. -/
@[expose] def WireBinaryWire.eval {F : Type*} {W_a W_b W_G : Type*} {d : ℕ}
    (tr_a : GadgetTrace F d W_a) (tr_b : GadgetTrace F d W_b) (tr_g : GadgetTrace F d W_G) :
    WireBinaryWire W_a W_b W_G d → F
  | .left w => tr_a.wires w
  | .midLeft i => tr_a.output i
  | .right w => tr_b.wires w
  | .midRight i => tr_b.output i
  | .top w => tr_g.wires w

/-- Parallel unary-into-binary gadget wiring: evaluates `G_a` on `a` and `G_b` on `b`
independently, then passes their output sharings into the binary gadget `G`. -/
@[expose] noncomputable def wireBinary {F : Type*} {d : ℕ} {W_a W_b W_G : Type*}
    (G_a : UnaryGadget F d W_a) (G_b : UnaryGadget F d W_b) (G : BinaryGadget F d W_G) :
    BinaryGadget F d (WireBinaryWire W_a W_b W_G d) where
  eval a b :=
    (G_a.eval a).bind fun tr_a =>
      (G_b.eval b).bind fun tr_b =>
        (G.eval tr_a.output tr_b.output).map fun tr_g =>
          ⟨WireBinaryWire.eval tr_a tr_b tr_g, tr_g.output⟩

/-- Output distribution of `wireBinary G_a G_b G`. -/
@[simp]
theorem outputDist_wireBinary {F : Type*} {d : ℕ} {W_a W_b W_G : Type*}
    (G_a : UnaryGadget F d W_a) (G_b : UnaryGadget F d W_b) (G : BinaryGadget F d W_G)
    (a b : Sharing F d) :
    (wireBinary G_a G_b G).outputDist a b =
      (G_a.outputDist a).bind fun ya =>
        (G_b.outputDist b).bind fun yb =>
          G.outputDist ya yb := by
  simp only [UnaryGadget.outputDist, BinaryGadget.outputDist, wireBinary, PMF.map_bind,
    PMF.map_comp, PMF.bind_map]
  rfl

private noncomputable def wbLeft {W_a W_b W_G : Type*} {d : ℕ}
    (O : Finset (WireBinaryWire W_a W_b W_G d)) : Finset W_a :=
  O.preimage WireBinaryWire.left fun _ _ _ _ h => WireBinaryWire.left.inj h

private noncomputable def wbMidLeft {W_a W_b W_G : Type*} {d : ℕ}
    (O : Finset (WireBinaryWire W_a W_b W_G d)) : Finset (Fin (d + 1)) :=
  O.preimage WireBinaryWire.midLeft fun _ _ _ _ h => WireBinaryWire.midLeft.inj h

private noncomputable def wbRight {W_a W_b W_G : Type*} {d : ℕ}
    (O : Finset (WireBinaryWire W_a W_b W_G d)) : Finset W_b :=
  O.preimage WireBinaryWire.right fun _ _ _ _ h => WireBinaryWire.right.inj h

private noncomputable def wbMidRight {W_a W_b W_G : Type*} {d : ℕ}
    (O : Finset (WireBinaryWire W_a W_b W_G d)) : Finset (Fin (d + 1)) :=
  O.preimage WireBinaryWire.midRight fun _ _ _ _ h => WireBinaryWire.midRight.inj h

private noncomputable def wbTop {W_a W_b W_G : Type*} {d : ℕ}
    (O : Finset (WireBinaryWire W_a W_b W_G d)) : Finset W_G :=
  O.preimage WireBinaryWire.top fun _ _ _ _ h => WireBinaryWire.top.inj h

private theorem card_wireBinary_split {W_a W_b W_G : Type*} {d : ℕ}
    (O : Finset (WireBinaryWire W_a W_b W_G d)) :
    (wbLeft O).card + (wbMidLeft O).card + (wbRight O).card + (wbMidRight O).card +
      (wbTop O).card = O.card := by
  let tag : WireBinaryWire W_a W_b W_G d → Fin 5
    | .left _ => 0
    | .midLeft _ => 1
    | .right _ => 2
    | .midRight _ => 3
    | .top _ => 4
  have hpart : ∑ k : Fin 5, (O.filter fun w => tag w = k).card = O.card :=
    (Finset.sum_card_fiberwise_eq_card_filter (s := O) (t := Finset.univ) (g := tag)).trans
      (by simp)
  rw [Fin.sum_univ_five] at hpart
  dsimp only [wbLeft, wbMidLeft, wbRight, wbMidRight, wbTop]
  rw [card_preimage_eq_card_filter O WireBinaryWire.left (fun _ _ h => WireBinaryWire.left.inj h)
      tag 0 (fun w => by cases w <;> simp [tag]),
    card_preimage_eq_card_filter O WireBinaryWire.midLeft
      (fun _ _ h => WireBinaryWire.midLeft.inj h) tag 1 (fun w => by cases w <;> simp [tag]),
    card_preimage_eq_card_filter O WireBinaryWire.right (fun _ _ h => WireBinaryWire.right.inj h)
      tag 2 (fun w => by cases w <;> simp [tag]),
    card_preimage_eq_card_filter O WireBinaryWire.midRight
      (fun _ _ h => WireBinaryWire.midRight.inj h) tag 3 (fun w => by cases w <;> simp [tag]),
    card_preimage_eq_card_filter O WireBinaryWire.top (fun _ _ h => WireBinaryWire.top.inj h)
      tag 4 (fun w => by cases w <;> simp [tag])]
  exact hpart

private def combineWireBinaryView {F : Type*} {W_a W_b W_G : Type*} {d : ℕ}
    {O_int : Finset (WireBinaryWire W_a W_b W_G d)} {O_out J_a J_b : Finset (Fin (d + 1))}
    (v_a : ProbeView F (wbLeft O_int) (wbMidLeft O_int ∪ J_a))
    (v_b : ProbeView F (wbRight O_int) (wbMidRight O_int ∪ J_b))
    (v_g : ProbeView F (wbTop O_int) O_out) :
    ProbeView F O_int O_out where
  internal w :=
    match hw : w.val with
    | .left wl => v_a.internal ⟨wl, Finset.mem_preimage.mpr (hw ▸ w.property)⟩
    | .midLeft i =>
      v_a.output ⟨i, Finset.mem_union_left J_a (Finset.mem_preimage.mpr (hw ▸ w.property))⟩
    | .right wr => v_b.internal ⟨wr, Finset.mem_preimage.mpr (hw ▸ w.property)⟩
    | .midRight i =>
      v_b.output ⟨i, Finset.mem_union_left J_b (Finset.mem_preimage.mpr (hw ▸ w.property))⟩
    | .top wt => v_g.internal ⟨wt, Finset.mem_preimage.mpr (hw ▸ w.property)⟩
  output := v_g.output

private theorem combineWireBinaryView_observe {F : Type*} {W_a W_b W_G : Type*} {d : ℕ}
    (O_int : Finset (WireBinaryWire W_a W_b W_G d)) (O_out J_a J_b : Finset (Fin (d + 1)))
    (tr_a : GadgetTrace F d W_a) (tr_b : GadgetTrace F d W_b) (tr_g : GadgetTrace F d W_G) :
    combineWireBinaryView (J_a := J_a) (J_b := J_b)
      (tr_a.observe (wbLeft O_int) (wbMidLeft O_int ∪ J_a))
      (tr_b.observe (wbRight O_int) (wbMidRight O_int ∪ J_b))
      (tr_g.observe (wbTop O_int) O_out) =
      GadgetTrace.observe O_int O_out ⟨WireBinaryWire.eval tr_a tr_b tr_g, tr_g.output⟩ := by
  ext ⟨w, hw⟩
  · cases w with
    | left _ => rfl
    | midLeft _ => rfl
    | right _ => rfl
    | midRight _ => rfl
    | top _ => rfl
  · rfl

private theorem observe_wireBinary_eq {F : Type*} {d : ℕ} {W_a W_b W_G : Type*}
    (G_a : UnaryGadget F d W_a) (G_b : UnaryGadget F d W_b) (G : BinaryGadget F d W_G)
    (O_int : Finset (WireBinaryWire W_a W_b W_G d)) (O_out J_a J_b : Finset (Fin (d + 1)))
    (sim_g : (↥J_a → F) → (↥J_b → F) → PMF (ProbeView F (wbTop O_int) O_out))
    (hsim_g : ∀ ya yb, G.observe (wbTop O_int) O_out ya yb =
      sim_g (J_a.restrict ya) (J_b.restrict yb))
    (a b : Sharing F d) :
    (wireBinary G_a G_b G).observe O_int O_out a b =
      (G_a.observe (wbLeft O_int) (wbMidLeft O_int ∪ J_a) a).bind fun v_a =>
        (G_b.observe (wbRight O_int) (wbMidRight O_int ∪ J_b) b).bind fun v_b =>
          (sim_g (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right v_a.output)
            (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right v_b.output)).map
            (combineWireBinaryView v_a v_b) := by
  let obsA := GadgetTrace.observe (F := F) (wbLeft O_int) (wbMidLeft O_int ∪ J_a)
  let obsB := GadgetTrace.observe (F := F) (wbRight O_int) (wbMidRight O_int ∪ J_b)
  let cont : ProbeView F (wbLeft O_int) (wbMidLeft O_int ∪ J_a) →
      ProbeView F (wbRight O_int) (wbMidRight O_int ∪ J_b) →
      PMF (ProbeView F O_int O_out) := fun v_a v_b =>
    (sim_g (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right v_a.output)
      (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right v_b.output)).map
      (combineWireBinaryView v_a v_b)
  simp only [UnaryGadget.observe, BinaryGadget.observe, wireBinary, PMF.map_bind, PMF.map_comp]
  have hinner : ∀ (tr_a : GadgetTrace F d W_a) (tr_b : GadgetTrace F d W_b),
      (G.eval tr_a.output tr_b.output).map
          (GadgetTrace.observe O_int O_out ∘ fun tr_g =>
            ⟨WireBinaryWire.eval tr_a tr_b tr_g, tr_g.output⟩) =
        cont (obsA tr_a) (obsB tr_b) := by
    intro tr_a tr_b
    have hfun : (GadgetTrace.observe O_int O_out ∘ fun tr_g =>
          ⟨WireBinaryWire.eval tr_a tr_b tr_g, tr_g.output⟩) =
        combineWireBinaryView (J_a := J_a) (J_b := J_b) (obsA tr_a) (obsB tr_b) ∘
          GadgetTrace.observe (wbTop O_int) O_out := by
      funext tr_g
      exact (combineWireBinaryView_observe O_int O_out J_a J_b tr_a tr_b tr_g).symm
    rw [hfun, ← PMF.map_comp]
    exact congrArg (PMF.map (combineWireBinaryView (obsA tr_a) (obsB tr_b)))
      (hsim_g tr_a.output tr_b.output)
  simp_rw [hinner]
  have hmid : ∀ tr_a : GadgetTrace F d W_a,
      (G_b.eval b).bind (fun tr_b => cont (obsA tr_a) (obsB tr_b)) =
        ((G_b.eval b).map obsB).bind (cont (obsA tr_a)) := fun tr_a =>
    (PMF.bind_map (G_b.eval b) obsB (cont (obsA tr_a))).symm
  simp_rw [hmid]
  exact (PMF.bind_map (G_a.eval a) obsA (fun v_a => ((G_b.eval b).map obsB).bind (cont v_a))).symm

/-- Intermediate non-adaptive, glitch-free parallel binary `t`-PINI wiring step (motivated by
Cassiers and Standaert; not a registered adaptive or glitch-extended endpoint, tracked in `#18294`):
feeding two `t`-PINI unary gadgets into a `t`-PINI binary gadget is `t`-PINI with zero extra refresh
gadgets. Combined with `BinaryGadget.IsTPINI.diag`, arbitrary DAGs of `t`-PINI gadgets compose
without refresh insertions in the non-adaptive `PMF` model. -/
theorem wire_tPINI {F : Type*} {d t : ℕ} {W_a W_b W_G : Type*}
    {G_a : UnaryGadget F d W_a} {G_b : UnaryGadget F d W_b} {G : BinaryGadget F d W_G}
    (ha : G_a.IsTPINI t) (hb : G_b.IsTPINI t) (hg : G.IsTPINI t) :
    (wireBinary G_a G_b G).IsTPINI t := by
  intro O_int O_out hle
  have hsplit := card_wireBinary_split O_int
  obtain ⟨S_g, sim_g, hSg, hsim_g⟩ := hg (wbTop O_int) O_out (by omega)
  have hale : (wbLeft O_int).card + (wbMidLeft O_int ∪ (S_g ∪ O_out)).card ≤ t := by
    finset_card
  have hble : (wbRight O_int).card + (wbMidRight O_int ∪ (S_g ∪ O_out)).card ≤ t := by
    finset_card
  obtain ⟨S_a, sim_a, hSa, hsim_a⟩ := ha (wbLeft O_int) (wbMidLeft O_int ∪ (S_g ∪ O_out)) hale
  obtain ⟨S_b, sim_b, hSb, hsim_b⟩ := hb (wbRight O_int) (wbMidRight O_int ∪ (S_g ∪ O_out)) hble
  have hsub_a : S_a ∪ (wbMidLeft O_int ∪ (S_g ∪ O_out)) ⊆
      (S_a ∪ wbMidLeft O_int ∪ S_b ∪ wbMidRight O_int ∪ S_g) ∪ O_out := by
    intro i hi
    simp only [Finset.mem_union] at hi ⊢
    tauto
  have hsub_b : S_b ∪ (wbMidRight O_int ∪ (S_g ∪ O_out)) ⊆
      (S_a ∪ wbMidLeft O_int ∪ S_b ∪ wbMidRight O_int ∪ S_g) ∪ O_out := by
    intro i hi
    simp only [Finset.mem_union] at hi ⊢
    tauto
  have hS : (S_a ∪ wbMidLeft O_int ∪ S_b ∪ wbMidRight O_int ∪ S_g).card ≤ O_int.card := by
    finset_card [S_a, wbMidLeft O_int, S_b, wbMidRight O_int, S_g]
  refine ⟨S_a ∪ wbMidLeft O_int ∪ S_b ∪ wbMidRight O_int ∪ S_g, fun aS bS =>
    (sim_a (Finset.restrict₂ (π := fun _ => F) hsub_a aS)).bind fun v_a =>
      (sim_b (Finset.restrict₂ (π := fun _ => F) hsub_b bS)).bind fun v_b =>
        (sim_g (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right v_a.output)
          (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right v_b.output)).map
          (combineWireBinaryView v_a v_b),
    hS, fun a b => ?_⟩
  dsimp only
  rw [observe_wireBinary_eq G_a G_b G O_int O_out (S_g ∪ O_out) (S_g ∪ O_out) sim_g hsim_g a b,
    hsim_a a, hsim_b b]
  rfl

/-- Intermediate non-adaptive, glitch-free parallel binary `t`-SNI wiring step: feeding two `t`-NI
unary gadgets into a `t`-SNI binary gadget yields a `t`-SNI binary gadget. -/
theorem wire_tSNI {F : Type*} {d t : ℕ} {W_a W_b W_G : Type*}
    {G_a : UnaryGadget F d W_a} {G_b : UnaryGadget F d W_b} {G : BinaryGadget F d W_G}
    (ha : G_a.IsTNI t) (hb : G_b.IsTNI t) (hg : G.IsTSNI t) :
    (wireBinary G_a G_b G).IsTSNI t := by
  intro O_int O_out hle
  have hsplit := card_wireBinary_split O_int
  obtain ⟨J_a, J_b, sim_g, hJa, hJb, hsim_g⟩ := hg (wbTop O_int) O_out (by omega)
  have hale : (wbLeft O_int).card + (wbMidLeft O_int ∪ J_a).card ≤ O_int.card := by
    finset_card
  have hble : (wbRight O_int).card + (wbMidRight O_int ∪ J_b).card ≤ O_int.card := by
    finset_card
  obtain ⟨I_a, sim_a, hIa, hsim_a⟩ := ha (wbLeft O_int) (wbMidLeft O_int ∪ J_a) (by omega)
  obtain ⟨I_b, sim_b, hIb, hsim_b⟩ := hb (wbRight O_int) (wbMidRight O_int ∪ J_b) (by omega)
  refine ⟨I_a, I_b, fun aI bI =>
    (sim_a aI).bind fun v_a =>
      (sim_b bI).bind fun v_b =>
        (sim_g (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right v_a.output)
          (Finset.restrict₂ (π := fun _ => F) Finset.subset_union_right v_b.output)).map
          (combineWireBinaryView v_a v_b),
    hIa.trans hale, hIb.trans hble, fun a b => ?_⟩
  rw [observe_wireBinary_eq G_a G_b G O_int O_out J_a J_b sim_g hsim_g a b, hsim_a a, hsim_b b]

end Cslib.Crypto.Primitives.Masking
