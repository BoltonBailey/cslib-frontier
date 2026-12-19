/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Logic.Equiv.Defs

/-!
# Algebraic Feistel permutations

A Feistel round ([BonehShoup2023], Section 4.5; [LubyRackoff1988]) turns an arbitrary function
`f : G → G` on an additive group `G` into a bijection `feistelRoundEquiv f : G × G ≃ G × G` mapping
`(L, R)` to `(R, L + f R)` with explicit inverse `(L', R') ↦ (R' - f L', L')` requiring no
invertibility of `f`. Composing a list of round functions yields the multi-round Feistel cipher
`feistelNetwork`, specialized to the three-round (`feistel3`) and four-round (`feistel4`) networks.
Over any group of exponent two (`∀ x : G, -x = x`, including `BitString n`), swapping the two
halves (`Equiv.prodComm G G`) conjugates `feistelNetwork fs.reverse` to the inverse cipher
`(feistelNetwork fs).symm`.

## Main definitions

* `Cslib.Crypto.LubyRackoff.feistelRound`, `Cslib.Crypto.LubyRackoff.feistelInvRound`,
  `Cslib.Crypto.LubyRackoff.feistelRoundEquiv`: single Feistel round and its bundled equivalence
  over `[AddGroup G]`.
* `Cslib.Crypto.LubyRackoff.feistelNetwork`, `Cslib.Crypto.LubyRackoff.feistel3`,
  `Cslib.Crypto.LubyRackoff.feistel4`: multi-round, 3-round, and 4-round Feistel permutations.

## Main results

* `Cslib.Crypto.LubyRackoff.feistelNetwork_cons`,
  `Cslib.Crypto.LubyRackoff.feistelNetwork_append`: recursive and compositional laws for
  `feistelNetwork`.
* `Cslib.Crypto.LubyRackoff.prodComm_trans_feistelRoundEquiv_trans_prodComm`,
  `Cslib.Crypto.LubyRackoff.prodComm_trans_feistelNetwork_reverse_trans_prodComm`: swap-reversal
  conjugation identities for Feistel decryption over groups of exponent two.
* `Cslib.Crypto.LubyRackoff.feistel3_symm_eq_conj`: swap-negation conjugation identity for
  3-round Feistel decryption over any additive group.

## Implementation notes

Multi-round composition `feistelNetwork` folds left-to-right via `List.foldl`, so the first element
of `fs` is the first round applied to the plaintext. The 3-round (`feistel3`) and 4-round
(`feistel4`) networks are defined directly as explicit `Equiv.trans` compositions so their
application and inverse equations hold definitionally (`rfl`), with `feistelNetwork_three` and
`feistelNetwork_four` identifying them with `feistelNetwork`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 4.5.
* [M. Luby, C. Rackoff, *How to Construct Pseudorandom Permutations from Pseudorandom
  Functions*][LubyRackoff1988].
-/

@[expose] public section

namespace Cslib.Crypto.LubyRackoff

section Algebraic

variable {G : Type*} [AddGroup G]

/-- One Feistel round `(L, R) ↦ (R, L + f R)` over an additive group `G`. -/
def feistelRound (f : G → G) (p : G × G) : G × G :=
  (p.2, p.1 + f p.2)

/-- The inverse of one Feistel round `(L', R') ↦ (R' - f L', L')`, requiring no invertibility of
`f`. -/
def feistelInvRound (f : G → G) (p : G × G) : G × G :=
  (p.2 - f p.1, p.1)

@[simp]
theorem feistelRound_fst (f : G → G) (p : G × G) : (feistelRound f p).1 = p.2 := rfl

@[simp]
theorem feistelRound_snd (f : G → G) (p : G × G) : (feistelRound f p).2 = p.1 + f p.2 := rfl

@[simp]
theorem feistelInvRound_fst (f : G → G) (p : G × G) : (feistelInvRound f p).1 = p.2 - f p.1 :=
  rfl

@[simp]
theorem feistelInvRound_snd (f : G → G) (p : G × G) : (feistelInvRound f p).2 = p.1 := rfl

@[simp]
theorem feistelInvRound_feistelRound (f : G → G) (p : G × G) :
    feistelInvRound f (feistelRound f p) = p := by
  ext <;> simp [feistelRound, feistelInvRound]

@[simp]
theorem feistelRound_feistelInvRound (f : G → G) (p : G × G) :
    feistelRound f (feistelInvRound f p) = p := by
  ext <;> simp [feistelRound, feistelInvRound]

/-- A single Feistel round as a permutation of `G × G`. -/
def feistelRoundEquiv (f : G → G) : G × G ≃ G × G where
  toFun := feistelRound f
  invFun := feistelInvRound f
  left_inv := feistelInvRound_feistelRound f
  right_inv := feistelRound_feistelInvRound f

@[simp]
theorem feistelRoundEquiv_apply (f : G → G) (p : G × G) :
    feistelRoundEquiv f p = feistelRound f p := rfl

@[simp]
theorem feistelRoundEquiv_symm_apply (f : G → G) (p : G × G) :
    (feistelRoundEquiv f).symm p = feistelInvRound f p := rfl

/-- Multi-round Feistel network composing a list of round functions from left to right. -/
def feistelNetwork (fs : List (G → G)) : G × G ≃ G × G :=
  fs.foldl (fun e f => e.trans (feistelRoundEquiv f)) (Equiv.refl (G × G))

@[simp]
theorem feistelNetwork_nil : feistelNetwork ([] : List (G → G)) = Equiv.refl (G × G) := rfl

@[simp]
theorem feistelNetwork_singleton (f : G → G) :
    feistelNetwork [f] = feistelRoundEquiv f := rfl

private theorem foldl_feistelRoundEquiv (e : G × G ≃ G × G) (fs : List (G → G)) :
    fs.foldl (fun acc f => acc.trans (feistelRoundEquiv f)) e =
      e.trans (feistelNetwork fs) := by
  induction fs generalizing e with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.foldl_cons, feistelNetwork, Equiv.refl_trans]
    rw [ih (e.trans (feistelRoundEquiv f)), ih (feistelRoundEquiv f)]
    rfl

@[simp]
theorem feistelNetwork_cons (f : G → G) (fs : List (G → G)) :
    feistelNetwork (f :: fs) = (feistelRoundEquiv f).trans (feistelNetwork fs) := by
  simp only [feistelNetwork, List.foldl_cons, Equiv.refl_trans]
  exact foldl_feistelRoundEquiv (feistelRoundEquiv f) fs

theorem feistelNetwork_append (fs₁ fs₂ : List (G → G)) :
    feistelNetwork (fs₁ ++ fs₂) = (feistelNetwork fs₁).trans (feistelNetwork fs₂) := by
  induction fs₁ with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.cons_append, feistelNetwork_cons, ih]
    rfl

/-- Over any group of exponent two (`∀ x : G, -x = x`), swapping the two halves conjugates one
Feistel round to its inverse. -/
theorem prodComm_trans_feistelRoundEquiv_trans_prodComm
    (hneg : ∀ x : G, -x = x) (f : G → G) :
    (Equiv.prodComm G G).trans ((feistelRoundEquiv f).trans (Equiv.prodComm G G)) =
      (feistelRoundEquiv f).symm := by
  ext ⟨a, b⟩ <;> simp [feistelRound, feistelInvRound, sub_eq_add_neg, hneg]

/-- Over any group of exponent two (`∀ x : G, -x = x`), Feistel decryption is Feistel encryption
with the round functions in reverse order, conjugated by swapping the two halves. -/
theorem prodComm_trans_feistelNetwork_reverse_trans_prodComm
    (hneg : ∀ x : G, -x = x) (fs : List (G → G)) :
    (Equiv.prodComm G G).trans ((feistelNetwork fs.reverse).trans (Equiv.prodComm G G)) =
      (feistelNetwork fs).symm := by
  induction fs with
  | nil =>
    ext ⟨a, b⟩ <;> rfl
  | cons f rest ih =>
    rw [List.reverse_cons, feistelNetwork_append, feistelNetwork_singleton, feistelNetwork_cons]
    refine Equiv.ext fun p => ?_
    have hround := Equiv.congr_fun (prodComm_trans_feistelRoundEquiv_trans_prodComm hneg f)
      ((feistelNetwork rest).symm p)
    have hrest := Equiv.congr_fun ih p
    simp only [Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.prodComm_apply] at hround hrest ⊢
    rw [← hround, ← hrest, Prod.swap_swap]

/-- The three-round Feistel permutation `(feistelRoundEquiv f₁).trans ((feistelRoundEquiv f₂).trans
(feistelRoundEquiv f₃))`. -/
def feistel3 (f₁ f₂ f₃ : G → G) : G × G ≃ G × G :=
  (feistelRoundEquiv f₁).trans ((feistelRoundEquiv f₂).trans (feistelRoundEquiv f₃))

/-- The four-round Feistel permutation `(feistel3 f₁ f₂ f₃).trans (feistelRoundEquiv f₄)`. -/
def feistel4 (f₁ f₂ f₃ f₄ : G → G) : G × G ≃ G × G :=
  (feistel3 f₁ f₂ f₃).trans (feistelRoundEquiv f₄)

theorem feistelNetwork_three (f₁ f₂ f₃ : G → G) :
    feistelNetwork [f₁, f₂, f₃] = feistel3 f₁ f₂ f₃ := rfl

theorem feistelNetwork_four (f₁ f₂ f₃ f₄ : G → G) :
    feistelNetwork [f₁, f₂, f₃, f₄] = feistel4 f₁ f₂ f₃ f₄ := rfl

theorem feistel3_apply (f₁ f₂ f₃ : G → G) (p : G × G) :
    feistel3 f₁ f₂ f₃ p =
      (p.2 + f₂ (p.1 + f₁ p.2), (p.1 + f₁ p.2) + f₃ (p.2 + f₂ (p.1 + f₁ p.2))) := rfl

theorem feistel3_symm_apply (f₁ f₂ f₃ : G → G) (vw : G × G) :
    (feistel3 f₁ f₂ f₃).symm vw =
      ((vw.2 - f₃ vw.1) - f₁ (vw.1 - f₂ (vw.2 - f₃ vw.1)),
        vw.1 - f₂ (vw.2 - f₃ vw.1)) := rfl

/-- **3-round Feistel inverse symmetry:** over any additive group `G`, the inverse of
`feistel3 f₁ f₂ f₃` equals `feistel3 (fun x => -f₃ x) (fun x => -f₂ x) (fun x => -f₁ x)`
conjugated by `Equiv.prodComm`. -/
theorem feistel3_symm_eq_conj (f₁ f₂ f₃ : G → G) :
    (feistel3 f₁ f₂ f₃).symm =
      (Equiv.prodComm G G).trans
        ((feistel3 (fun x => -f₃ x) (fun x => -f₂ x) (fun x => -f₁ x)).trans
          (Equiv.prodComm G G)) := by
  ext ⟨v, w⟩ <;> simp [feistel3_apply, feistel3_symm_apply, sub_eq_add_neg]

theorem feistel4_apply (f₁ f₂ f₃ f₄ : G → G) (p : G × G) :
    feistel4 f₁ f₂ f₃ f₄ p = feistelRound f₄ (feistel3 f₁ f₂ f₃ p) := rfl

theorem feistel4_symm_apply (f₁ f₂ f₃ f₄ : G → G) (wz : G × G) :
    (feistel4 f₁ f₂ f₃ f₄).symm wz = (feistel3 f₁ f₂ f₃).symm (feistelInvRound f₄ wz) := rfl

end Algebraic

end Cslib.Crypto.LubyRackoff
