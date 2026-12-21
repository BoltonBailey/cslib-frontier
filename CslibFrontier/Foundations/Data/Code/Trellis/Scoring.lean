/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.TrellisEncoder
public import CslibFrontier.Foundations.Data.Code.Trellis.Viterbi

/-!
# Scoring tagged encoders on finite trellises

A branch records the *input tag*. Its cost compares the emitted label with the observation.
A path through the scored layers recovers the tags in order, reaches an accepted endpoint
and records exactly the costs of re-encoding those tags. With complete state and tag lists
every word of the right length ending at an accepted state gives such a path.

These are original connections between the tagged encoder and the finite Viterbi decoder.
-/

public section

namespace Cslib.Code.Trellis

variable {σ α C : Type*}

/-- Score a finite-state encoder against one received symbol. The encoder returns a
destination state and a predicted output. The input becomes the decoded label. -/
@[expose] def encoderLayer {β γ : Type*} (states : List σ) (inputs : List α)
    (encode : Encoder σ α β) (metric : β → γ → C) (rx : γ) : Layer σ α C :=
  states.flatMap fun s => inputs.map fun a =>
    ⟨s, encode.tr s a, a, metric (encode.label s a) rx⟩

/-- The layer contains precisely the scored transitions of the specified encoder. -/
theorem mem_encoderLayer {β γ : Type*} {states : List σ} {inputs : List α}
    {encode : Encoder σ α β} {metric : β → γ → C} {rx : γ} {e : Branch σ α C} :
    e ∈ encoderLayer states inputs encode metric rx ↔
      e.src ∈ states ∧ e.label ∈ inputs ∧ e.dst = encode.tr e.src e.label ∧
        e.cost = metric (encode.label e.src e.label) rx := by
  obtain ⟨s, t, a, c⟩ := e
  simp [encoderLayer, eq_comm]

variable {accept : σ → Bool} {s : σ} {es : List (Branch σ α C)}
  {β γ : Type*} {states : List σ} {inputs : List α}
  {G : Encoder σ α β} {metric : β → γ → C} {ys : List γ}

/-- Reading the tags of a valid scored path reconstructs its accepted endpoint and each cost. -/
theorem Valid.encoder
    (h : Valid accept s (ys.map (encoderLayer states inputs G metric)) es) :
    accept (G.mtr s (es.map Branch.label)) = true ∧
    es.map Branch.cost = List.zipWith metric (G.encode s (es.map Branch.label)) ys := by
  induction ys generalizing s es with
  | nil =>
    cases h with
    | nil ha => exact ⟨ha, rfl⟩
  | cons y ys ih =>
    cases h with
    | @cons _ _ _ e es he hs ht =>
      obtain ⟨_, _, hd, hc⟩ := mem_encoderLayer.mp he
      rw [hs] at hd hc
      rw [hd] at ht
      obtain ⟨hf, hcost⟩ := ih ht
      refine ⟨hf, ?_⟩
      simp only [List.map_cons, hc, hcost, Encoder.encode, List.zipWith_cons_cons]

/-- For full enumerations of states and tags, a matching-length tag word traces a
valid path exactly when the endpoint of its walk is accepted. -/
theorem Encoder.exists_valid_iff (G : Encoder σ α β) (metric : β → γ → C)
    (hs : ∀ s, s ∈ states) (hi : ∀ i, i ∈ inputs) {u : List α} :
    (∃ es, Valid accept s (ys.map (encoderLayer states inputs G metric)) es ∧
      es.map Branch.label = u) ↔ u.length = ys.length ∧ accept (G.mtr s u) = true := by
  constructor
  · rintro ⟨es, h, rfl⟩
    exact ⟨by rw [List.length_map, h.length, List.length_map], h.encoder.1⟩
  · rintro ⟨hl, ha⟩
    induction u generalizing s ys with
    | nil =>
      cases ys with
      | nil => exact ⟨[], .nil ha, rfl⟩
      | cons => simp at hl
    | cons i u ih =>
      cases ys with
      | nil => simp at hl
      | cons y ys =>
        obtain ⟨es, hv, he⟩ := ih (s := G.tr s i) (ys := ys) (Nat.succ.inj hl) ha
        let e : Branch σ α C := ⟨s, G.tr s i, i, metric (G.label s i) y⟩
        have hm : e ∈ encoderLayer states inputs G metric y :=
          mem_encoderLayer.mpr ⟨hs _, hi _, rfl, rfl⟩
        exact ⟨e :: es, .cons hm rfl hv, congrArg (List.cons i) he⟩

end Cslib.Code.Trellis
