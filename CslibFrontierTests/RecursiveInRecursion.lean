/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module

public import CslibFrontier.Foundations.Computability.RecursiveInRecursion
public import CslibFrontier.Foundations.Computability.RecursiveInSmn
public import CslibFrontier.Foundations.Computability.RecursiveInUniversalPartial

/-! Clients of the universal code for partial oracles, the relativized recursion theorem and
composition on codes.

* The universal code converges relative to the nowhere-defined oracle on a code that never
  queries it, where the stage search of the total-oracle universal code would read the oracle; it
  diverges on a code that does query it, and it follows the oracle on the oracle code.
* A fixed point of `c ↦ const (encode c)` is a code that outputs its own index relative to every
  oracle.
* Composition is a primitive recursive operation on codes whose evaluation, relative to every
  oracle, is sequential composition. -/

public section

namespace CslibFrontierTests.RecursiveInRecursion

open Encodable Denumerable Nat.RecursiveIn.Code

/-- The nowhere-defined oracle. -/
def bottom : ℕ →. ℕ := fun _ => Part.none

-- The universal code runs `zero` relative to the nowhere-defined oracle.
example : ∃ u : Nat.RecursiveIn.Code, ∀ n,
    eval bottom u (Nat.pair (encode Nat.RecursiveIn.Code.zero) n) = Part.some 0 := by
  obtain ⟨u, hu⟩ := exists_universal_partial
  exact ⟨u, fun n => by rw [hu, ofNat_encode]; rfl⟩

-- It diverges relative to that oracle on the oracle code, and follows any oracle there.
example : ∃ u : Nat.RecursiveIn.Code, (∀ n, ¬(eval bottom u (Nat.pair (encode oracle) n)).Dom) ∧
    ∀ (g : ℕ →. ℕ) n, eval g u (Nat.pair (encode oracle) n) = g n := by
  obtain ⟨u, hu⟩ := exists_universal_partial
  refine ⟨u, fun n => ?_, fun g n => ?_⟩ <;> rw [hu, ofNat_encode]
  · exact Part.not_none_dom
  · rfl

/-- A sparse partial oracle: `0 ↦ 2`, `2 ↦ 7`, undefined elsewhere (in particular at `1`). -/
def sparse : ℕ →. ℕ := fun n =>
  if n = 0 then Part.some 2 else if n = 2 then Part.some 7 else Part.none

-- Two dependent queries through the universal code: `comp oracle oracle` at `0` asks `0`, gets
-- `2`, then asks `2` and returns `7`, although the oracle is undefined at `1`.
example : ∃ u : Nat.RecursiveIn.Code,
    eval sparse u (Nat.pair (encode (comp oracle oracle)) 0) = Part.some 7 ∧
      ¬(eval sparse u (Nat.pair (encode oracle) 1)).Dom := by
  obtain ⟨u, hu⟩ := exists_universal_partial
  refine ⟨u, ?_, ?_⟩ <;> rw [hu, ofNat_encode]
  · simp only [eval]
    exact (Part.bind_some 2 sparse).trans (by simp [sparse])
  · simp [eval, sparse]

/-- A code that outputs its own index relative to every oracle. -/
theorem exists_self_index :
    ∃ c : Nat.RecursiveIn.Code, ∀ (g : ℕ →. ℕ) n, eval g c n = Part.some (encode c) := by
  have hf : Computable fun c : Nat.RecursiveIn.Code =>
      ofPartrec (Nat.Partrec.Code.const (encode c)) :=
    (primrec_ofPartrec.comp (Nat.Partrec.Code.primrec_const.comp Primrec.encode)).to_comp
  obtain ⟨c, hc⟩ := fixed_point hf
  exact ⟨c, fun g n => by rw [← hc g, eval_ofPartrec, Nat.Partrec.Code.eval_const]⟩

-- The parameterized form: a code that pairs its own index with its input.
example : ∃ c : Nat.RecursiveIn.Code, ∀ (g : ℕ →. ℕ) n,
    eval g c n = Part.some (Nat.pair (encode c) n) := by
  obtain ⟨c, hc⟩ := fixed_point₂ (pair left right)
  refine ⟨c, fun g n => ?_⟩
  rw [hc]
  simp [eval, Seq.seq]

-- Composition is primitive recursive on codes, and on indices it composes the evaluations
-- relative to every oracle.
example : ∃ s : ℕ → ℕ → ℕ, Primrec₂ s ∧ ∀ (g : ℕ →. ℕ) (e₁ e₂ n : ℕ),
    eval g (ofNat Nat.RecursiveIn.Code (s e₁ e₂)) n =
      (eval g (ofNat Nat.RecursiveIn.Code e₂) n).bind (eval g (ofNat Nat.RecursiveIn.Code e₁)) :=
  ⟨fun e₁ e₂ => encode (comp (ofNat _ e₁) (ofNat _ e₂)),
    Primrec.encode.comp (primrec₂_comp.comp ((Primrec.ofNat _).comp Primrec.fst)
      ((Primrec.ofNat _).comp Primrec.snd)),
    fun g e₁ e₂ n => by rw [ofNat_encode]; rfl⟩

end CslibFrontierTests.RecursiveInRecursion
