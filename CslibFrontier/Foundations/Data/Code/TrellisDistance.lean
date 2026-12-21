/-
Copyright (c) 2026 Sam McGuire, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.TrellisEncoder

/-!
# Distance of terminated trellis paths

This original certificate works for nonlinear encoders. A potential at a pair of states
lower-bounds the remaining distance until two paths meet. At the first different tag,
the branch distance plus the new potential must reach the design distance. The proof
uses only local comparisons, so a single finite table certifies all termination lengths.
-/

public section

namespace Cslib.Code.Trellis.Encoder

variable {σ α β : Type*} [DecidableEq σ] [DecidableEq α]

/-- A local distance certificate for two walks ending in the same state. For unequal
current states the potential can drop by at most the branch cost. For equal states
and distinct tags the same inequality starts with `d` instead of the potential. -/
theorem distance_le_of_potential (G : Encoder σ α β) (cost : β → β → ℕ)
    (d : ℕ) (V : σ → σ → ℕ) (hz : ∀ s, V s s = 0)
    (step : ∀ s t a b, (if s = t then if a = b then 0 else d else V s t) ≤
      cost (G.label s a) (G.label t b) + V (G.tr s a) (G.tr t b))
    {s : σ} {u v : List α} (hlen : u.length = v.length) (hterm : G.mtr s u = G.mtr s v)
    (hne : u ≠ v) : d ≤ (List.zipWith cost (G.encode s u) (G.encode s v)).sum := by
  suffices h : ∀ (s t : σ) (x y : List α), x.length = y.length → G.mtr s x = G.mtr t y →
      (if s = t then if x = y then 0 else d else V s t) ≤
        (List.zipWith cost (G.encode s x) (G.encode t y)).sum by
    simpa [hne] using h s s u v hlen hterm
  intro s t x
  induction x generalizing s t with
  | nil =>
    rintro (_ | ⟨b, y⟩) hl ht
    · change s = t at ht
      simp [ht]
    · contradiction
  | cons a x ih =>
    rintro (_ | ⟨b, y⟩) hl ht
    · contradiction
    have h := ih (G.tr s a) (G.tr t b) y (Nat.succ.inj hl) ht
    rw [encode, encode, List.zipWith_cons_cons, List.sum_cons]
    by_cases hs : s = t ∧ a = b
    · obtain ⟨rfl, rfl⟩ := hs
      simp only [ite_true, List.cons.injEq, true_and] at h ⊢
      exact h.trans (Nat.le_add_left _ _)
    have hv : V (G.tr s a) (G.tr t b) ≤
        (List.zipWith cost (G.encode (G.tr s a) x) (G.encode (G.tr t b) y)).sum := by
      split at h
      · next he => rw [he, hz]; exact Nat.zero_le _
      · exact h
    have he := (step s t a b).trans (Nat.add_le_add_left hv _)
    by_cases heq : s = t
    · have hab : a ≠ b := fun e => hs ⟨heq, e⟩
      simpa [heq, hab] using he
    · simpa [heq] using he

end Cslib.Code.Trellis.Encoder
