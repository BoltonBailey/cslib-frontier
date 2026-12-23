/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.ConditionalMachine

/-!
# Case analysis on a component, within given bounds

Case analysis on the second component of a pair, when that component is a tagged sum
(`Turing.MultiTapeTM.encSum`) or an option (`Turing.MultiTapeTM.encSilentOption`). Each branch need
only be computable on its own case, and only the branch taken is charged, plus the length of the
encoded input. No default values of the component types are needed: the branches run on the
inputs of their case only.

## Main results

* `Turing.MultiTapeTM.ComputableInOWithOutput.sumElimSnd`: case analysis on a sum component.
* `Turing.MultiTapeTM.ComputableInOWithOutput.optionElimSnd`: case analysis on an option component.
-/

public section

namespace Turing.MultiTapeTM.ComputableInOWithOutput

variable {π α β ε : Type} {encP : π ↪ List Bool} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
  {encE : ε ↪ List Bool}

/-- A function whose encoded value is obtained from the encoded input by keeping its leading frame
and dropping `k` symbols after it, in linear time. -/
private lemma keepFrame_drop {σ : Type} {encS : σ ↪ List Bool} {h : σ → π × α} (k : ℕ)
    (hh : ∀ s, ∃ u, encS s = delimit (encP (h s).1) ++ u ∧ encA (h s).2 = u.drop k) :
    ComputableInOWithOutput h encS (encProd encP encA) (fun s => (encS s).length)
      (fun s => (encS s).length) := by
  have hlen : ∀ s, (encP (h s).1).length + (encA (h s).2).length ≤ (encS s).length := fun s => by
    obtain ⟨u, hs, hu⟩ := hh s
    rw [hs, hu, List.length_append, length_delimit, List.length_drop]
    omega
  have h₁ : ComputableInOWithOutput (fun s => (h s).1) encS (encDelimited encP)
      (fun s => (encS s).length) (fun s => (encS s).length) := by
    have hu : ComputableInOWithOutput (fun s => (h s).1) encS encP (fun s => (encS s).length)
        (fun s => (encS s).length) :=
      of_linear (.of_undelimit fun s => by
        obtain ⟨u, hs, -⟩ := hh s
        rw [hs, undelimit_delimit_append])
    refine ((of_linear (.of_delimit (f := fun x : π => x) (encIn := encP)
      (encMid := encDelimited encP) fun _ => rfl)).comp hu).mono 2 (fun s => ?_) (fun s => ?_) <;>
    · have := hlen s
      omega
  -- the word after the frame, then `k` symbols dropped
  have hd : ComputableInOWithOutput (fun s => dropDelimited (encS s)) encS encBits
      (fun s => (encS s).length) (fun s => (encS s).length) :=
    of_linear (.of_dropDelimited fun s => rfl)
  have hdrop : ∀ k : ℕ,
    ComputableInOWithOutput (fun s => (dropDelimited (encS s)).drop k) encS encBits
      (fun s => (encS s).length) (fun s => (encS s).length) := by
    intro k
    induction k with
    | zero => simpa using hd
    | succ k ih =>
      refine (((of_linear (.of_tail (f := List.tail) (encIn := encBits) (encMid := encBits)
        fun _ => rfl)).comp ih).of_enc_eq (g := fun s => (dropDelimited (encS s)).drop (k + 1))
        fun s => by simp).mono 2 (fun s => ?_) (fun s => ?_) <;>
      · have : ((dropDelimited (encS s)).drop k).length ≤ (encS s).length := by
          obtain ⟨u, hs, -⟩ := hh s
          rw [hs, dropDelimited_delimit_append, List.length_drop, List.length_append]
          omega
        simp only [encBits_apply]
        omega
  have h₂ : ComputableInOWithOutput (fun s => (h s).2) encS encA (fun s => (encS s).length)
      (fun s => (encS s).length) :=
    (hdrop k).of_enc_eq fun s => by
      obtain ⟨u, hs, hu⟩ := hh s
      rw [hu, hs, dropDelimited_delimit_append]
      rfl
  exact (h₁.append h₂ fun s => rfl).mono 2 (fun s => by omega) (fun s => by omega)

/-- A linear test selects which restricted certificate to run. Both branch certificates use the
global bounds restricted to their inputs, so only the chosen branch's bound is needed there. -/
private theorem of_linear_cases {γ : Type} {enc : γ ↪ List Bool} {test : γ → Bool}
    {f : γ → ε} {T S : γ → ℕ}
    (htest :
      ComputableInOWithOutput test enc encBool (fun x => (enc x).length) (fun x => (enc x).length))
    (htrue : ComputableInOWithOutput (fun x : {x // test x = true} => f x)
      ((Function.Embedding.subtype _).trans enc) encE
      (fun x => (enc x).length + T x) (fun x => (enc x).length + S x))
    (hfalse : ComputableInOWithOutput (fun x : {x // test x = false} => f x)
      ((Function.Embedding.subtype _).trans enc) encE
      (fun x => (enc x).length + T x) (fun x => (enc x).length + S x)) :
    ComputableInOWithOutput f enc encE (fun x => (enc x).length + T x)
      (fun x => (enc x).length + S x) := by
  obtain ⟨c₀, ⟨k₀, Q₀, _, tm₀, h₀⟩, -⟩ := Internal.NormalForm.inO htest
  obtain ⟨c₁, ⟨k₁, Q₁, _, tm₁, h₁⟩, l₁⟩ := Internal.NormalForm.inO htrue
  obtain ⟨c₂, ⟨k₂, Q₂, _, tm₂, h₂⟩, l₂⟩ := Internal.NormalForm.inO hfalse
  let charge (x : γ) := if test x then c₁ else c₂
  let bound (B : γ → ℕ) (x : γ) := charge x * ((enc x).length + B x + 1)
  obtain ⟨k, K, Q, _, tm, h⟩ := Internal.conditional h₀ (f := f) (g := f)
    (tf := bound T) (sf := bound S) (tg := bound T) (sg := bound S)
    (fun x => by
      simpa only [bound, charge, x.property, ↓reduceIte, Function.Embedding.trans_apply,
        Function.Embedding.subtype_apply] using h₁ x)
    (fun x => by
      simpa only [bound, charge, x.property, Bool.false_eq_true, ↓reduceIte,
        Function.Embedding.trans_apply, Function.Embedding.subtype_apply] using h₂ x)
  simp only [ite_self] at h
  have hcharge (x : γ) : charge x ≤ c₁ + c₂ := by
    dsimp only [charge]
    split <;> lia
  have hbound (B : γ → ℕ) (x : γ) :
      c₀ * ((enc x).length + 1) + bound B x + k ≤
        (c₀ + c₁ + c₂ + k) * ((enc x).length + B x + 1) := by
    have htestCost := Nat.mul_le_mul_left c₀
      (show (enc x).length + 1 ≤ (enc x).length + B x + 1 by lia)
    refine Internal.NormalForm.le_mul_succ (A := c₀ + charge x) (B := k) ?_ ?_
    · rw [Nat.add_mul]
      dsimp only [bound]
      lia
    · have := hcharge x
      lia
  refine of_bounds ⟨K, Q, inferInstance, tm, fun x => (h x).computesInTimeAndSpace⟩
    (c₀ + c₁ + c₂ + k) (hbound T) (hbound S) fun x => ?_
  have hlen : (encE (f x)).length ≤ bound S x := by
    cases hx : test x with
    | false => simpa only [bound, charge, hx, Bool.false_eq_true, ↓reduceIte] using l₂ ⟨x, hx⟩
    | true => simpa only [bound, charge, hx, ↓reduceIte] using l₁ ⟨x, hx⟩
  exact hlen.trans ((show bound S x ≤ _ by lia).trans (hbound S x))

/-- **Case analysis on a sum component.** If `f` is computable on the left case and `g` on the
right case, so is the case analysis, within the bounds of the branch taken plus the length of the
encoded input. -/
theorem sumElimSnd {f : π × α → ε} {g : π × β → ε} {Tf Sf : π × α → ℕ}
    {Tg Sg : π × β → ℕ}
    (hf : ComputableInOWithOutput f (encProd encP encA) encE Tf Sf)
    (hg : ComputableInOWithOutput g (encProd encP encB) encE Tg Sg) :
    ComputableInOWithOutput
      (fun p : π × (α ⊕ β) => p.2.elim (fun a => f (p.1, a)) (fun b => g (p.1, b)))
      (encProd encP (encSum encA encB)) encE
      (fun p => (encProd encP (encSum encA encB) p).length +
        p.2.elim (fun a => Tf (p.1, a)) (fun b => Tg (p.1, b)))
      (fun p => (encProd encP (encSum encA encB) p).length +
        p.2.elim (fun a => Sf (p.1, a)) (fun b => Sg (p.1, b))) := by
  set enc := encProd encP (encSum encA encB)
  -- the test
  have htest : ComputableInOWithOutput (fun p : π × (α ⊕ β) => p.2.isLeft) enc encBool
      (fun p => (enc p).length) (fun p => (enc p).length) :=
    (ComputableInOWithOutput.isLeft_deg encA encB).inO_one.comp_linear (snd encP (encSum encA encB))
  -- the two branches, on their cases
  let L : {p : π × (α ⊕ β) // p.2.isLeft = true} → π × α :=
    fun p => (p.val.1, p.val.2.getLeft (by simpa using p.property))
  let R : {p : π × (α ⊕ β) // p.2.isLeft = false} → π × β :=
    fun p => (p.val.1, p.val.2.getRight (by simpa using p.property))
  have hL := keepFrame_drop (encP := encP) (encA := encA)
    (encS := (Function.Embedding.subtype _).trans enc) (h := L) 1
    fun ⟨⟨x, s⟩, hs⟩ => by
      cases s with
      | inl a => exact ⟨false :: encA a, by simp [enc, L], rfl⟩
      | inr b => simp at hs
  have hR := keepFrame_drop (encP := encP) (encA := encB)
    (encS := (Function.Embedding.subtype _).trans enc) (h := R) 1
    fun ⟨⟨x, s⟩, hs⟩ => by
      cases s with
      | inl a => simp at hs
      | inr b => exact ⟨true :: encB b, by simp [enc, R], rfl⟩
  refine of_linear_cases htest ?_ ?_
  · convert hf.comp hL using 1 <;> funext p <;>
      rcases p with ⟨⟨x, _ | _⟩, hp⟩ <;> first | rfl | cases hp
  · convert hg.comp hR using 1 <;> funext p <;>
      rcases p with ⟨⟨x, _ | _⟩, hp⟩ <;> first | rfl | cases hp

/-- **Case analysis on an option component.** If `f` is computable on the first component in the
`none` case and `g` on the pair in the `some` case, so is the case analysis, within the bounds of
the branch taken plus the length of the encoded input. -/
theorem optionElimSnd {f : π → ε} {g : π × α → ε} {Tf Sf : π → ℕ} {Tg Sg : π × α → ℕ}
    (hf : ComputableInOWithOutput f encP encE Tf Sf)
    (hg : ComputableInOWithOutput g (encProd encP encA) encE Tg Sg) :
    ComputableInOWithOutput (fun p : π × Option α => p.2.elim (f p.1) (fun a => g (p.1, a)))
      (encProd encP (encSilentOption encA)) encE
      (fun p => (encProd encP (encSilentOption encA) p).length +
        p.2.elim (Tf p.1) (fun a => Tg (p.1, a)))
      (fun p => (encProd encP (encSilentOption encA) p).length +
        p.2.elim (Sf p.1) (fun a => Sg (p.1, a))) := by
  set enc := encProd encP (encSilentOption encA)
  -- the test
  have htest : ComputableInOWithOutput (fun p : π × Option α => p.2.isSome) enc encBool
      (fun p => (enc p).length) (fun p => (enc p).length) :=
    (ComputableInDegree.isSome encA).inO_one.comp_linear (snd encP (encSilentOption encA))
  -- the two branches, on their cases
  let N : {p : π × Option α // p.2.isSome = false} → π := fun p => p.val.1
  let S : {p : π × Option α // p.2.isSome = true} → π × α :=
    fun p => (p.val.1, p.val.2.get p.property)
  have hN : ComputableInOWithOutput N ((Function.Embedding.subtype _).trans enc) encP
      (fun s => ((Function.Embedding.subtype _).trans enc s).length)
      (fun s => ((Function.Embedding.subtype _).trans enc s).length) :=
    of_linear (.of_undelimit fun ⟨⟨x, o⟩, _⟩ => by simp [enc, N, undelimit_delimit_append])
  have hS := keepFrame_drop (encP := encP) (encA := encA)
    (encS := (Function.Embedding.subtype _).trans enc) (h := S) 1
    fun ⟨⟨x, o⟩, ho⟩ => by
      cases o with
      | none => simp at ho
      | some a => exact ⟨true :: encA a, by simp [enc, S], rfl⟩
  refine of_linear_cases htest ?_ ?_
  · convert hg.comp hS using 1 <;> funext p <;>
      rcases p with ⟨⟨x, _ | _⟩, hp⟩ <;> first | rfl | cases hp
  · convert hf.comp hN using 1 <;> funext p <;>
      rcases p with ⟨⟨x, _ | _⟩, hp⟩ <;> first | rfl | cases hp

end Turing.MultiTapeTM.ComputableInOWithOutput
