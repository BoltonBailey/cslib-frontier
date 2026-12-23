/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Sigma
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Polynomial-time views of dependent pairs

The polynomial-time forms of the degree-one views in
`CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.Sigma`: a dependent
pair under a uniform family `enc i = e ∘ code i` read as the plain pair of its index and code
(`sigmaView`), after which the pair projections read either part, and the index under any family
(`sigmaFst`).

## Main definitions

* `Turing.MultiTapeTM.sigmaOptionToOptionSigma`: pull `Option` out of the second component of a
  dependent pair.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.sigmaView`: a dependent pair as the plain pair of its
  index and code.
* `Turing.MultiTapeTM.ComputableInPolyTime.sigmaFst`, `.sigmaSnd`: the index and encoded fiber
  value of a dependent pair.
* `Turing.MultiTapeTM.ComputableInPolyTime.encProd_mk`, `.encProd_fst`, `.encProd_snd`:
  dependent-fiber pair construction and projections through `encBits`.
* `Turing.MultiTapeTM.ComputableInPolyTime.encSilentOption_none`, `.encSilentOption_some`:
  dependent-fiber option constructors through `encBits`.
* `Turing.MultiTapeTM.ComputableInPolyTime.decide_eq_of_enc`, `.decide_ne_of_enc`: dependent-fiber
  equality and inequality decisions via injective encodings.
* `Turing.MultiTapeTM.ComputableInPolyTime.sigmaOptionToOptionSigma`: polynomial-time certificate
  for `sigmaOptionToOptionSigma`.
-/

public section

namespace Turing.MultiTapeTM

/-- Pull `Option` out of the fiber of a dependent pair. -/
@[expose] def sigmaOptionToOptionSigma {α : Type} {β : α → Type} :
    (Σ a, Option (β a)) → Option (Σ a, β a)
  | ⟨_, none⟩ => none
  | ⟨a, some b⟩ => some ⟨a, b⟩

namespace ComputableInPolyTime

variable {ι γ : Type} {β : ι → Type} {enc : ∀ i, β i ↪ List Bool}

/-- Read a dependent pair, encoded by a uniform family `enc i = e ∘ code i`, as the plain pair of
its index and code. The encoded words are the same. -/
theorem sigmaView (encI : ι ↪ List Bool) (e : γ ↪ List Bool) (code : ∀ i, β i → γ)
    (h : ∀ i b, enc i b = e (code i b)) :
    ComputableInPolyTime (fun x : Σ i, β i => (x.1, code x.1 x.2)) (encSigma encI enc)
      (encProd encI e) :=
  (ComputableInDegree.sigmaView encI e code h).computableInPolyTime

/-- The index of a dependent pair, under any family of encodings. -/
@[fun_prop]
theorem sigmaFst (encI : ι ↪ List Bool) (enc : ∀ i, β i ↪ List Bool) :
    ComputableInPolyTime (Sigma.fst (β := β)) (encSigma encI enc) encI :=
  (ComputableInDegree.sigmaFst encI enc).computableInPolyTime

/-- The encoded fiber value of a dependent pair, under any family of encodings. -/
@[fun_prop]
theorem sigmaSnd {encI : ι ↪ List Bool} {enc : ∀ i, β i ↪ List Bool} :
    ComputableInPolyTime (fun x : Σ i, β i => enc x.1 x.2) (encSigma encI enc) encBits :=
  (sigmaView encI encBits (fun i b => enc i b) fun _ _ => rfl).snd'

/-- Construct an encoded pair of dependent-fiber values in polynomial time. -/
theorem encProd_mk {α : Type} {A B : α → Type} {enc : α ↪ List Bool}
    {encA : ∀ a, A a ↪ List Bool} {encB : ∀ a, B a ↪ List Bool}
    {u : ∀ a, A a} {v : ∀ a, B a}
    (hu : ComputableInPolyTime (fun a => encA a (u a)) enc encBits)
    (hv : ComputableInPolyTime (fun a => encB a (v a)) enc encBits) :
    ComputableInPolyTime (fun a => encProd (encA a) (encB a) (u a, v a)) enc encBits :=
  (hu.prod hv).of_enc_eq fun _ => rfl

/-- Project the encoded first component of a dependent-fiber pair in polynomial time. -/
theorem encProd_fst {α : Type} {A B : α → Type} {enc : α ↪ List Bool}
    {encA : ∀ a, A a ↪ List Bool} {encB : ∀ a, B a ↪ List Bool} {f : ∀ a, A a × B a}
    (hf : ComputableInPolyTime (fun a => encProd (encA a) (encB a) (f a)) enc encBits) :
    ComputableInPolyTime (fun a => encA a (f a).1) enc encBits :=
  (fst encBits encBits).comp (hf.of_enc_eq (encD := encProd encBits encBits)
    (g := fun a => (encA a (f a).1, encB a (f a).2)) fun _ => rfl)

/-- Project the encoded second component of a dependent-fiber pair in polynomial time. -/
theorem encProd_snd {α : Type} {A B : α → Type} {enc : α ↪ List Bool}
    {encA : ∀ a, A a ↪ List Bool} {encB : ∀ a, B a ↪ List Bool} {f : ∀ a, A a × B a}
    (hf : ComputableInPolyTime (fun a => encProd (encA a) (encB a) (f a)) enc encBits) :
    ComputableInPolyTime (fun a => encB a (f a).2) enc encBits :=
  (snd encBits encBits).comp (hf.of_enc_eq (encD := encProd encBits encBits)
    (g := fun a => (encA a (f a).1, encB a (f a).2)) fun _ => rfl)

/-- Construct the encoded `none` value of a dependent-fiber option in polynomial time. -/
protected theorem encSilentOption_none {α : Type} {A : α → Type} {enc : α ↪ List Bool}
    {encA : ∀ a, A a ↪ List Bool} :
    ComputableInPolyTime (fun a => encSilentOption (encA a) none) enc encBits :=
  (const (encSilentOption encBits none)).of_enc_eq fun _ => rfl

/-- Construct the encoded `some` value of a dependent-fiber option in polynomial time. -/
protected theorem encSilentOption_some {α : Type} {A : α → Type} {enc : α ↪ List Bool}
    {encA : ∀ a, A a ↪ List Bool} {u : ∀ a, A a}
    (hu : ComputableInPolyTime (fun a => encA a (u a)) enc encBits) :
    ComputableInPolyTime (fun a => encSilentOption (encA a) (some (u a))) enc encBits :=
  ((optionSome encBits).comp hu).of_enc_eq fun _ => rfl

/-- Decide equality of two dependent-fiber values in polynomial time via their injective
encodings. -/
theorem decide_eq_of_enc {α : Type} {A : α → Type} {enc : α ↪ List Bool}
    [∀ a, DecidableEq (A a)] {encA : ∀ a, A a ↪ List Bool} {u v : ∀ a, A a}
    (hu : ComputableInPolyTime (fun a => encA a (u a)) enc encBits)
    (hv : ComputableInPolyTime (fun a => encA a (v a)) enc encBits) :
    ComputableInPolyTime (fun a => decide (u a = v a)) enc encBool :=
  (hu.decide_eq' hv).of_enc_eq fun a =>
    congrArg encBool (decide_eq_decide.mpr (encA a).injective.eq_iff.symm)

/-- Decide inequality of two dependent-fiber values in polynomial time via their injective
encodings. -/
theorem decide_ne_of_enc {α : Type} {A : α → Type} {enc : α ↪ List Bool}
    [∀ a, DecidableEq (A a)] {encA : ∀ a, A a ↪ List Bool} {u v : ∀ a, A a}
    (hu : ComputableInPolyTime (fun a => encA a (u a)) enc encBits)
    (hv : ComputableInPolyTime (fun a => encA a (v a)) enc encBits) :
    ComputableInPolyTime (fun a => decide (u a ≠ v a)) enc encBool :=
  (hu.decide_ne hv).of_enc_eq fun a =>
    congrArg encBool (decide_eq_decide.mpr (not_congr (encA a).injective.eq_iff.symm))

/-- Pulling `Option` out of a dependent pair is computable in polynomial time. -/
theorem sigmaOptionToOptionSigma {α : Type} {β : α → Type}
    {encA : α ↪ List Bool} {encB : ∀ a, β a ↪ List Bool} :
    ComputableInPolyTime (Turing.MultiTapeTM.sigmaOptionToOptionSigma (α := α) (β := β))
      (encSigma encA (fun a => encSilentOption (encB a)))
      (encSilentOption (encSigma encA encB)) := by
  have hview : ComputableInPolyTime
      (fun x : Σ a, Option (β a) => (x.1, x.2.map (encB x.1)))
      (encSigma encA (fun a => encSilentOption (encB a)))
      (encProd encA (encSilentOption encBits)) :=
    sigmaView (β := fun a => Option (β a)) (enc := fun a => encSilentOption (encB a))
      encA (encSilentOption encBits) (fun a o => o.map (encB a)) fun a o => by cases o <;> rfl
  have hmap : ComputableInPolyTime
      (fun p : α × Option (List Bool) => p.2.map fun w => (p.1, w))
      (encProd encA (encSilentOption encBits)) (encSilentOption (encProd encA encBits)) :=
    (snd encA (encSilentOption encBits)).optionMapWithInput
      (((fst encA (encSilentOption encBits)).comp (fst _ encBits)).prod (snd _ encBits))
  exact (hmap.comp hview).of_enc_eq fun ⟨a, o⟩ => by cases o <;> rfl

end ComputableInPolyTime

end Turing.MultiTapeTM
