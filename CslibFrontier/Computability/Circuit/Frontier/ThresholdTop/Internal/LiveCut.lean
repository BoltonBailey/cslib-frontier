/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.Ledger.Sweep
public import CslibFrontier.Computability.Circuit.Frontier.ThresholdTop.HalfspaceComb

/-!
# Internal live-network and cut-splicing helpers for threshold tops

Shared cross-submodule helpers for the unconstrained live circuit `liveCirc p` and its trivial
`Unit`-monoid ledger `unitLedger`, used by both `ThresholdTop.AverageCase` and
`ThresholdTop.SingleCut`.

## Main definitions

* `Cslib.Circuits.Frontier.ThresholdTop.Internal.liveCirc`,
  `Cslib.Circuits.Frontier.ThresholdTop.Internal.liveNet`,
  `Cslib.Circuits.Frontier.ThresholdTop.Internal.unitLedger`: unconstrained live circuit, live
  network, and trivial `Unit` ledger.

## Main results

* `Cslib.Circuits.Frontier.ThresholdTop.Internal.fanInAtMost_liveCircuit`,
  `Cslib.Circuits.Frontier.ThresholdTop.Internal.card_vertex_liveCircuit_le`,
  `Cslib.Circuits.Frontier.ThresholdTop.Internal.connectedRankOn_component_add_ncard_readIn_le`:
  fan-in, vertex-count, and component cycle-rank bounds.
* `Cslib.Circuits.Frontier.ThresholdTop.Internal.exists_scores_on_cut`,
  `Cslib.Circuits.Frontier.ThresholdTop.Internal.exists_isHalfspaceComb_on_cut`: wire-score
  splitting across an edge-cut transcript.
-/

public section

namespace Cslib.Circuits.Frontier.ThresholdTop.Internal

open Set

universe u v w

variable {σ : Signature.{v}} {U : Type u} {n g : ℕ}

/-- The unconstrained live circuit (no gates erased). -/
noncomputable abbrev liveCirc (p : Program σ n g) := liveCircuit p (fun _ => False)

/-- The unconstrained live network (no gates erased). -/
noncomputable abbrev liveNet (p : Program σ n g) (U : Type u) :=
  liveNetwork p (fun _ => False) U

/-- Trivial `Unit`-monoid ledger when no gates are marked special. -/
@[expose]
def unitLedger (p : Program σ n g) (I : Interpretation σ U) :
    Ledger (fun _ : Fin g => False) p I Unit where
  contribution _ _ := ()
  readout _ h := h.property.elim
  readout_prod _ h := h.property.elim

/-- The live circuit of a fan-in-two program (no special gates) has fan-in two. -/
theorem fanInAtMost_liveCircuit {p : Program σ n g} (hfan : p.FanInAtMost 2) :
    (liveCirc p).FanInAtMost 2 :=
  (Program.fanInAtMost_eraseGates_iff (special := fun _ => False)).2 fun k _ =>
    Program.fanInAtMost_iff.mp hfan k

private theorem innerSize_liveCircuit_false (p : Program σ n g) :
    (liveCirc p).innerSize = p.innerGates.card := by
  simp [liveCirc, innerSize_liveCircuit]

/-- The live circuit of a fan-in-two program with `se` inner gates has `≤ 7 se + 3 n` vertices. -/
theorem card_vertex_liveCircuit_le {p : Program σ n g} (hfan : p.FanInAtMost 2) :
    Nat.card (Compiler.Vertex (liveCirc p)) ≤ 7 * p.innerGates.card + 3 * n := by
  have h := Compiler.card_vertex_le (fanInAtMost_liveCircuit hfan)
  have hlive := card_live_le (p := p) (special := fun _ => False)
  rw [innerSize_liveCircuit_false] at h hlive
  omega

/-- A component `W` of the live network of a fan-in-two program with `se` inner gates has
`connectedRankOn W + |readIn W| ≤ se + 1`. -/
theorem connectedRankOn_component_add_ncard_readIn_le {p : Program σ n g}
    (I : Interpretation σ U) (hfan : p.FanInAtMost 2) (v : Compiler.Vertex (liveCirc p)) :
    (Compiler.graph (liveCirc p)).connectedRankOn ((liveNet p U).component v) +
      ((liveNet p U).readIn ((liveNet p U).component v)).ncard ≤ p.innerGates.card + 1 :=
  (Compiler.connectedRankOn_add_ncard_readIn_le (I.withConstants ((unitLedger p I).readout ()))
    (fun _ => univ) (fanInAtMost_liveCircuit hfan)
    ((liveNet p U).edgeCut_component v)
    ((liveNet p U).ncard_component_le_ncard_touching_add_one v)).trans_eq
    (by simp [innerSize_liveCircuit_false])

open Classical in
/-- Split all additive wire scores across a fixed edge-cut transcript `τ : edgeCut P → U` into
left and right potentials on `(readIn P, (readIn P)ᶜ)`. -/
theorem exists_scores_on_cut {Q : Type w} (weight : Q → Wire n g → U → ℝ) (bias : Q → ℝ)
    (p : Program σ n g) (I : Interpretation σ U)
    (P : Set (Compiler.Vertex (liveCirc p))) (τ : (liveNet p U).edgeCut P → U) :
    ∃ (φ : Q → ((liveNet p U).readIn P → U) → ℝ) (ψ : Q → (↥((liveNet p U).readIn P)ᶜ → U) → ℝ),
      ∀ z : Fin n → U, (fun e => p.trace I z e.val.signal.val) = τ →
        ∀ q, bias q + ∑ w : Wire n g, weight q w (p.trace I z w) =
          φ q (((liveNet p U).readIn P).domRestrict z) +
          ψ q (((liveNet p U).readIn P)ᶜ.domRestrict z) := by
  set X := (liveNet p U).readIn P
  let matchesCut (x : Fin n → U) : Prop := (fun e => p.trace I x e.val.signal.val) = τ
  let φ : Q → (X → U) → ℝ := fun r a =>
    if ha : ∃ x : Fin n → U, matchesCut x ∧ X.domRestrict x = a then
      bias r + ∑ w ∈ Finset.univ.filter (· ∈ wiresIn P),
        weight r w (p.trace I (Classical.choose ha) w)
    else 0
  let ψ : Q → (↥Xᶜ → U) → ℝ := fun r b =>
    if hb : ∃ y : Fin n → U, matchesCut y ∧ Xᶜ.domRestrict y = b then
      ∑ w ∈ Finset.univ.filter (· ∉ wiresIn P), weight r w (p.trace I (Classical.choose hb) w)
    else 0
  refine ⟨φ, ψ, fun z hz r => ?_⟩
  have ha : ∃ x : Fin n → U, matchesCut x ∧ X.domRestrict x = X.domRestrict z := ⟨z, hz, rfl⟩
  have hb : ∃ y : Fin n → U, matchesCut y ∧ Xᶜ.domRestrict y = Xᶜ.domRestrict z := ⟨z, hz, rfl⟩
  obtain ⟨hax_cut, hax_dom⟩ := Classical.choose_spec ha
  obtain ⟨hby_cut, hby_dom⟩ := Classical.choose_spec hb
  have hsplit := (unitLedger p I).trace_of_splice
    (x := Classical.choose ha) (y := Classical.choose hb) rfl rfl
    (fun e he => (congrFun hax_cut ⟨e, he⟩).trans (congrFun hby_cut ⟨e, he⟩).symm)
    (domRestrict_eq_domRestrict_iff.mp hax_dom.symm)
    (domRestrict_eq_domRestrict_iff.mp hby_dom.symm)
  simp only [φ, ψ, ha, hb, ↓reduceDIte, add_assoc]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ wiresIn P)]
  congr 2 <;> refine Finset.sum_congr rfl fun w hw => congrArg (weight r w) ?_
  · exact (hsplit w).1 (Finset.mem_filter.mp hw).2
  · exact (hsplit w).2 (Finset.mem_filter.mp hw).2

open Classical in
/-- On any fiber sharing the same edge-cut transcript `τ : edgeCut P → U`, `T.eval p I` restricts
to a `t`-halfspace combination across `(readIn P, (readIn P)ᶜ)`. -/
theorem exists_isHalfspaceComb_on_cut {t : ℕ} (T : ThresholdTop U n g t) (p : Program σ n g)
    (I : Interpretation σ U) (P : Set (Compiler.Vertex (liveCirc p)))
    (τ : (liveNet p U).edgeCut P → U) :
    ∃ f : ((liveNet p U).readIn P → U) → (↥((liveNet p U).readIn P)ᶜ → U) → Bool,
      IsHalfspaceComb t f ∧ ∀ z : Fin n → U, (fun e => p.trace I z e.val.signal.val) = τ →
        T.eval p I z = f (((liveNet p U).readIn P).domRestrict z)
          (((liveNet p U).readIn P)ᶜ.domRestrict z) := by
  obtain ⟨φ, ψ, h⟩ := exists_scores_on_cut T.weight T.bias p I P τ
  exact ⟨fun a b => T.combine fun r => decide (φ r a + ψ r b < 0),
    ⟨T.combine, φ, ψ, fun _ _ => rfl⟩, fun z hz => by simp only [ThresholdTop.eval, h z hz]⟩

end Cslib.Circuits.Frontier.ThresholdTop.Internal
