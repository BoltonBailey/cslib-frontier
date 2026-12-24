/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.GaussianInt
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Ring

/-!
# Polynomial-time primitives and arithmetic on Gaussian integers

Polynomial-time certificates for `Turing.MultiTapeTM.encGaussianInt`: extracting real and imaginary
parts, constructing Gaussian integers from signed binary components, casting binary naturals, ring
arithmetic (`-`, `star`, `+`, `-`, `*`, `•`), and componentwise truncation-toward-zero division by
a signed binary integer.

## Main results

* `Turing.MultiTapeTM.ComputableInPolyTime.gaussianInt_re`, `.gaussianInt_im`: extracting the real
  and imaginary parts.
* `Turing.MultiTapeTM.ComputableInPolyTime.gaussianInt_mk`: building a `GaussianInt` from
  polynomial-time signed binary components.
* `Turing.MultiTapeTM.ComputableInPolyTime.gaussianInt_natCast`: casting binary `ℕ → GaussianInt`.
* `Turing.MultiTapeTM.ComputableInPolyTime.gaussianInt_neg`, `.gaussianInt_star`,
  `.gaussianInt_add`, `.gaussianInt_sub`, `.gaussianInt_mul`, `.gaussianInt_zsmul`,
  `.gaussianInt_tdiv` (and primed composition rules): Gaussian-integer arithmetic and componentwise
  `Int.tdiv`.
-/

public section

namespace Turing.MultiTapeTM.ComputableInPolyTime

private abbrev encIntPair : ℤ × ℤ ↪ List Bool :=
  encProd encIntBin encIntBin

private theorem gaussianInt_pair :
    ComputableInPolyTime (fun z : GaussianInt => (z.re, z.im)) encGaussianInt encIntPair :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- Projecting the real part of a binary-encoded Gaussian integer is polynomial time. -/
@[fun_prop]
theorem gaussianInt_re : ComputableInPolyTime (fun z : GaussianInt => z.re)
    encGaussianInt encIntBin :=
  gaussianInt_pair.fst'

/-- Projecting the imaginary part of a binary-encoded Gaussian integer is polynomial time. -/
@[fun_prop]
theorem gaussianInt_im : ComputableInPolyTime (fun z : GaussianInt => z.im)
    encGaussianInt encIntBin :=
  gaussianInt_pair.snd'

/-- Constructing a Gaussian integer from polynomial-time real and imaginary parts is polynomial
time. -/
@[fun_prop]
theorem gaussianInt_mk {α : Type} {encA : α ↪ List Bool} {r i : α → ℤ}
    (hr : ComputableInPolyTime r encA encIntBin) (hi : ComputableInPolyTime i encA encIntBin) :
    ComputableInPolyTime (fun a => (⟨r a, i a⟩ : GaussianInt)) encA encGaussianInt :=
  (hr.prod hi).of_enc_eq fun _ => rfl

/-- Casting a binary natural number to a binary-encoded Gaussian integer is polynomial time. -/
@[fun_prop]
theorem gaussianInt_natCast :
    ComputableInPolyTime (fun n : ℕ => (n : GaussianInt)) encNat encGaussianInt := by
  refine (gaussianInt_mk intBin_natCast (const 0)).of_enc_eq fun n => ?_
  apply congrArg encGaussianInt
  apply Zsqrtd.ext <;> simp

/-- Negation of a binary-encoded Gaussian integer is polynomial time. -/
@[fun_prop]
theorem gaussianInt_neg : ComputableInPolyTime (fun z : GaussianInt => -z)
    encGaussianInt encGaussianInt :=
  gaussianInt_mk (intBin_neg.comp gaussianInt_re) (intBin_neg.comp gaussianInt_im)

/-- Negation of a computed Gaussian integer. -/
@[fun_prop]
theorem gaussianInt_neg' {α : Type} {encA : α ↪ List Bool} {f : α → GaussianInt}
    (hf : ComputableInPolyTime f encA encGaussianInt) :
    ComputableInPolyTime (fun a => -f a) encA encGaussianInt :=
  gaussianInt_neg.comp hf

/-- Conjugation of a binary-encoded Gaussian integer is polynomial time. -/
@[fun_prop]
theorem gaussianInt_star : ComputableInPolyTime (fun z : GaussianInt => star z)
    encGaussianInt encGaussianInt :=
  gaussianInt_mk gaussianInt_re (intBin_neg.comp gaussianInt_im)

/-- Conjugation of a computed Gaussian integer. -/
@[fun_prop]
theorem gaussianInt_star' {α : Type} {encA : α ↪ List Bool} {f : α → GaussianInt}
    (hf : ComputableInPolyTime f encA encGaussianInt) :
    ComputableInPolyTime (fun a => star (f a)) encA encGaussianInt :=
  gaussianInt_star.comp hf

/-- Addition of binary-encoded Gaussian integers is polynomial time. -/
@[fun_prop]
theorem gaussianInt_add :
    ComputableInPolyTime (fun p : GaussianInt × GaussianInt => p.1 + p.2)
      (encProd encGaussianInt encGaussianInt) encGaussianInt :=
  (gaussianInt_mk (r := fun p : GaussianInt × GaussianInt => p.1.re + p.2.re)
    (i := fun p : GaussianInt × GaussianInt => p.1.im + p.2.im)
    (by polytime) (by polytime)).of_enc_eq fun _ => rfl

/-- Addition of computed Gaussian integers. -/
@[fun_prop]
theorem gaussianInt_add' {α : Type} {encA : α ↪ List Bool} {f g : α → GaussianInt}
    (hf : ComputableInPolyTime f encA encGaussianInt)
    (hg : ComputableInPolyTime g encA encGaussianInt) :
    ComputableInPolyTime (fun a => f a + g a) encA encGaussianInt :=
  gaussianInt_add.comp (hf.prod hg)

/-- Subtraction of binary-encoded Gaussian integers is polynomial time. -/
@[fun_prop]
theorem gaussianInt_sub :
    ComputableInPolyTime (fun p : GaussianInt × GaussianInt => p.1 - p.2)
      (encProd encGaussianInt encGaussianInt) encGaussianInt :=
  (gaussianInt_mk (r := fun p : GaussianInt × GaussianInt => p.1.re - p.2.re)
    (i := fun p : GaussianInt × GaussianInt => p.1.im - p.2.im)
    (by polytime) (by polytime)).of_enc_eq fun _ => rfl

/-- Subtraction of computed Gaussian integers. -/
@[fun_prop]
theorem gaussianInt_sub' {α : Type} {encA : α ↪ List Bool} {f g : α → GaussianInt}
    (hf : ComputableInPolyTime f encA encGaussianInt)
    (hg : ComputableInPolyTime g encA encGaussianInt) :
    ComputableInPolyTime (fun a => f a - g a) encA encGaussianInt :=
  gaussianInt_sub.comp (hf.prod hg)

/-- Multiplication of binary-encoded Gaussian integers is polynomial time. -/
@[fun_prop]
theorem gaussianInt_mul :
    ComputableInPolyTime (fun p : GaussianInt × GaussianInt => p.1 * p.2)
      (encProd encGaussianInt encGaussianInt) encGaussianInt := by
  refine (gaussianInt_mk
    (r := fun p => p.1.re * p.2.re - p.1.im * p.2.im)
    (i := fun p => p.1.re * p.2.im + p.1.im * p.2.re)
    (by polytime) (by polytime)).of_enc_eq fun ⟨x, y⟩ => ?_
  apply congrArg encGaussianInt
  apply Zsqrtd.ext
  · simp only [Zsqrtd.re_mul]; ring
  · simp only [Zsqrtd.im_mul]

/-- Multiplication of computed Gaussian integers. -/
@[fun_prop]
theorem gaussianInt_mul' {α : Type} {encA : α ↪ List Bool} {f g : α → GaussianInt}
    (hf : ComputableInPolyTime f encA encGaussianInt)
    (hg : ComputableInPolyTime g encA encGaussianInt) :
    ComputableInPolyTime (fun a => f a * g a) encA encGaussianInt :=
  gaussianInt_mul.comp (hf.prod hg)

/-- Integer scalar multiplication of a binary-encoded Gaussian integer is polynomial time. -/
@[fun_prop]
theorem gaussianInt_zsmul :
    ComputableInPolyTime (fun p : ℤ × GaussianInt => p.1 • p.2)
      (encProd encIntBin encGaussianInt) encGaussianInt := by
  refine (gaussianInt_mk (r := fun p => p.1 * p.2.re) (i := fun p => p.1 * p.2.im)
    (by polytime) (by polytime)).of_enc_eq fun ⟨k, z⟩ => ?_
  apply congrArg encGaussianInt
  apply Zsqrtd.ext <;> simp [zsmul_eq_mul]

/-- Integer scalar multiplication of a computed Gaussian integer. -/
@[fun_prop]
theorem gaussianInt_zsmul' {α : Type} {encA : α ↪ List Bool} {k : α → ℤ} {f : α → GaussianInt}
    (hk : ComputableInPolyTime k encA encIntBin)
    (hf : ComputableInPolyTime f encA encGaussianInt) :
    ComputableInPolyTime (fun a => k a • f a) encA encGaussianInt :=
  gaussianInt_zsmul.comp (hk.prod hf)

/-- Componentwise truncation-toward-zero division of a binary-encoded Gaussian integer by a signed
binary integer is polynomial time. -/
@[fun_prop]
theorem gaussianInt_tdiv :
    ComputableInPolyTime
      (fun p : GaussianInt × ℤ => (⟨p.1.re.tdiv p.2, p.1.im.tdiv p.2⟩ : GaussianInt))
      (encProd encGaussianInt encIntBin) encGaussianInt :=
  gaussianInt_mk (by polytime) (by polytime)

end Turing.MultiTapeTM.ComputableInPolyTime
