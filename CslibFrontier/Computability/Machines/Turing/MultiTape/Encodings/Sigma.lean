/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair

/-!
# The framed encoding of dependent pairs

`encSigma encI enc` encodes `⟨i, b⟩ : Σ i, β i` as the framed index `encI i` followed by
`enc i b`, the encoding of the second component chosen by the index. It is the dependent version of
`Turing.MultiTapeTM.encPair`, with the same layout.

A family of encodings is usually *uniform*: each `enc i` is a fixed encoding `e` of a common type
after an index-dependent map `code i`. Then `encSigma encI enc ⟨i, b⟩` is the word of the plain
pair `(i, code i b)` under `encPair encI e` (`encSigma_eq_encPair`), so the polynomial-time
certificates for pairs apply to its view as a pair
(`Turing.MultiTapeTM.ComputableInPolyTime.sigmaView`). Conversely, a plain pair is a dependent
pair with a constant family (`encPair_eq_encSigma`).

The encoding itself is `Cslib.Encoding.encSigma`; this module adds the length bounds and the view
as a plain pair that machines use.

## Main definitions

* `Cslib.Encoding.encSigma`: the framed encoding of dependent pairs.

## Main results

* `Turing.MultiTapeTM.encSigma_eq_encPair`: a uniform family encodes a dependent pair as the plain
  pair of its index and code.
* `Turing.MultiTapeTM.encPair_eq_encSigma`: a plain pair is a dependent pair with a constant family.
-/

attribute [simp low] Cslib.Encoding.encSigma_apply

namespace Turing.MultiTapeTM

universe u v w

variable {ι : Type u} {β : ι → Type v}

export Cslib.Encoding (encSigma length_encSigma)

variable {encI : ι ↪ List Bool} {enc : ∀ i, β i ↪ List Bool}

@[simp, nolint simpNF]
public lemma encSigma_apply (x : Σ i, β i) :
    encSigma encI enc x = frame (encI x.1) ++ enc x.1 x.2 :=
  rfl

public lemma length_le_encSigma_fst (encI : ι ↪ List Bool) (enc : ∀ i, β i ↪ List Bool)
    (x : Σ i, β i) : (encI x.1).length ≤ (encSigma encI enc x).length := by
  rw [length_encSigma]; omega

public lemma length_le_encSigma_snd (encI : ι ↪ List Bool) (enc : ∀ i, β i ↪ List Bool)
    (x : Σ i, β i) : (enc x.1 x.2).length ≤ (encSigma encI enc x).length := by
  rw [length_encSigma]; omega

/-- A uniform family of encodings, `enc i = e ∘ code i`, encodes a dependent pair as the plain pair
of its index and code. -/
public theorem encSigma_eq_encPair {γ : Type w} (e : γ ↪ List Bool) (code : ∀ i, β i → γ)
    (h : ∀ i b, enc i b = e (code i b)) (x : Σ i, β i) :
    encSigma encI enc x = encPair encI e (x.1, code x.1 x.2) := by
  simp [h]

/-- A plain pair is a dependent pair with a constant family of encodings. -/
public theorem encPair_eq_encSigma {γ : Type v} (encI : ι ↪ List Bool) (e : γ ↪ List Bool)
    (p : ι × γ) : encPair encI e p = encSigma encI (fun _ => e) ⟨p.1, p.2⟩ :=
  rfl

end Turing.MultiTapeTM
