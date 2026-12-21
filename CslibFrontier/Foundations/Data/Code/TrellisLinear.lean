/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.LinearStateMachine
public import CslibFrontier.Foundations.Data.Code.TrellisEncoder

/-!
# Linear state machines as tagged trellis encoders

A finite tag word specifies the same path as a prefix of a stream, including the
terminal state and every edge label. Thus the losslessness used in the rank criterion
is exactly losslessness of the tagged encoder ([Roth2006], pp. 456, 472 and 476).
-/

public section

namespace Cslib.Code.LinearStateMachine

open Matrix Trellis

variable {F : Type*} {k n m : ℕ} (G : LinearStateMachine F k n m)

/-- The tagged encoder with transition and label given by (14.15) and (14.16). -/
@[expose] def encoder [Semiring F] : Encoder (Fin m → F) (Fin k → F) (Fin n → F) where
  tr s a := s ᵥ* G.P + a ᵥ* G.B
  label s a := s ᵥ* G.Q + a ᵥ* G.D

/-- The endpoint and label word of a prefix agree with the stream semantics. -/
theorem encoder_prefix [Semiring F] (s : Fin m → F) (u : ℕ → Fin k → F) (l : ℕ) :
    let w := List.ofFn fun i : Fin l => u i
    G.encoder.mtr s w = G.state s u l ∧
      G.encoder.encode s w = List.ofFn fun i : Fin l => G.output s u i := by
  induction l generalizing s u with
  | zero => exact ⟨rfl, rfl⟩
  | succ l ih =>
    have hs (i : ℕ) :
        G.state (G.encoder.tr s (u 0)) (u ∘ Nat.succ) i = G.state s u (i + 1) := by
      induction i with
      | zero => rfl
      | succ i hi =>
        rw [state, state, hi]
        rfl
    obtain ⟨hr, he⟩ := ih (G.encoder.tr s (u 0)) (u ∘ Nat.succ)
    dsimp only
    rw [List.ofFn_succ, List.ofFn_succ, Encoder.encode]
    refine ⟨hr.trans (hs l), congrArg (_ :: ·) (he.trans ?_)⟩
    congr 1
    funext i
    rw [output, hs, output]
    rfl

private theorem exists_stream [Zero F] (w : List (Fin k → F)) {l : ℕ} (h : w.length = l) :
    ∃ u : ℕ → Fin k → F, w = List.ofFn fun i : Fin l => u i := by
  subst l
  refine ⟨fun i => if hi : i < w.length then w[i] else 0, ?_⟩
  simp

/-- Two paths with the same endpoints and labels must have identical tags.
Only the length-`l` input prefixes belong to these paths. -/
theorem encoder_lossless_iff [Semiring F] :
    G.encoder.Lossless ↔
      ∀ (s : Fin m → F) (u v : ℕ → Fin k → F) (l : ℕ),
        G.state s u l = G.state s v l → (∀ t < l, G.output s u t = G.output s v t) →
          ∀ t < l, u t = v t := by
  constructor
  · intro h s u v l hs he t ht
    obtain ⟨hu, eu⟩ := G.encoder_prefix s u l
    obtain ⟨hv, ev⟩ := G.encoder_prefix s v l
    have e := h s _ _ (hu.trans (hs.trans hv.symm))
      (eu.trans ((congrArg List.ofFn (funext fun i => he i i.isLt)).trans ev.symm))
    exact congrFun (List.ofFn_injective e) ⟨t, ht⟩
  intro h s a b hs he
  have hl : b.length = a.length := by simpa using congrArg List.length he.symm
  generalize ha : a.length = l at hl
  obtain ⟨u, rfl⟩ := exists_stream a ha
  obtain ⟨v, rfl⟩ := exists_stream b hl
  rw [(G.encoder_prefix s u l).1, (G.encoder_prefix s v l).1] at hs
  rw [(G.encoder_prefix s u l).2, (G.encoder_prefix s v l).2] at he
  exact congrArg List.ofFn (funext fun i => h s u v l hs
    (fun j hj => congrFun (List.ofFn_injective he) ⟨j, hj⟩) i i.isLt)

end Cslib.Code.LinearStateMachine
