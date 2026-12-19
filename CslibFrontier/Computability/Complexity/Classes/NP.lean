/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.PolyBalanced
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# The class NP

`NP` is the class of projections of polynomially balanced witness sets in `P`
[Papadimitriou, Proposition 9.1][Papadimitriou94]: `A ∈ NP enc` when there is a set `W` of
instance–witness pairs whose witnesses are at most polynomially long in the encoded instance
(`Cslib.Complexity.PolyBalanced`), decided in polynomial time on inputs
`encProd enc encBits (a, w) = delimit (enc a) ++ w`, such that `A = Prod.fst '' W`.

The witnesses can be taken to have length exactly `p (enc a).length` for a polynomial `p`
(`Cslib.Complexity.mem_NP_iff_exists_length_eq`, by the self-delimiting padding of
`Cslib.Complexity.PolyBalanced.exists_exact_length`). This normal form matters for reductions and
enumerations: the length of a witness is a function of the instance alone, and a reduction can
compute where it ends. Equivalently (`Cslib.Complexity.mem_NP`), `A` has a polynomial-time verifier
[Arora and Barak, Definition 2.1][AroraBarak09]: a polynomial `p` and a function
`V : α × List Bool → Bool` such that `a ∈ A` exactly when some certificate `w` of length exactly
`p (enc a).length` makes `V (a, w)` true.

`NP` is exactly the class of problems decided in polynomial time by nondeterministic machines
with a binary alphabet and finitely many states (`Cslib.Complexity.mem_NP_iff_decidableInPolyTime`
in `CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic`): such a machine guesses a
certificate and verifies it, and conversely a verifier checks an encoded accepting computation.

Verifiers are usually built from short certificates padded with `false` to the prescribed length
(`Cslib.Complexity.mem_iff_exists_certificate_of_padding`);
`CslibFrontier.Computability.Complexity.Classes.NP.Witness`
builds them from polynomial-time witness relations.

The verifier's efficiency can equally be stated in upstream terms: some machine computes it, in the
sense of `Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength`, within time and space bounded by
polynomially bounded functions of the length of its encoded input, which pairs the instance with
the certificate (`Cslib.Complexity.mem_NP_iff_exists_computableInTimeAndSpaceOfLength`).

## Main definitions

* `Cslib.Complexity.NP`, `Cslib.Complexity.coNP`.

## Main results

* `Cslib.Complexity.mem_NP_iff_exists_length_eq`: `NP` by witness sets in `P` whose witnesses have
  exactly polynomial length.
* `Cslib.Complexity.mem_NP`: `NP` by verifiers with certificates of exactly polynomial length.
* `Cslib.Complexity.mem_NP_iff_exists_computableInTimeAndSpaceOfLength`: `NP` with verifiers
  computed in the sense of upstream `Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength`.
* `Cslib.Complexity.mem_iff_exists_certificate_of_padding`: a verifier that accepts certificates
  of exactly the prescribed length only for members, and accepts for every member some short prefix
  whatever padding by `false` follows it, verifies with certificates of exactly that length.
* `Cslib.Complexity.mem_iff_exists_certificate_guard`: guarding a verifier by a test on instances
  verifies the members that pass the test.
* `Cslib.Complexity.NP_eq_coNP_iff_coNP_subset_NP`: `NP = coNP` exactly when `coNP ⊆ NP`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
* [C. H. Papadimitriou, *Computational Complexity*][Papadimitriou94]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type*}

/-- The problems that are projections of polynomially balanced witness sets in `P`, with respect
to the encoding `enc` of instances [Papadimitriou, Proposition 9.1][Papadimitriou94]: `A ∈ NP enc`
when `A` is the set of instances having a witness in a polynomially balanced set `W` of
instance–witness pairs decided in polynomial time. Verifiers with certificates of a prescribed
polynomial length [Arora and Barak, Definition 2.1][AroraBarak09] are the normal form `mem_NP`. -/
def NP (enc : α ↪ List Bool) : Set (Set α) :=
  {A | ∃ W : Set (α × List Bool), PolyBalanced enc W ∧ W ∈ P (encProd enc encBits) ∧
    Prod.fst '' W = A}

theorem mem_NP_iff_polyBalanced {enc : α ↪ List Bool} {A : Set α} :
    A ∈ NP enc ↔ ∃ W : Set (α × List Bool), PolyBalanced enc W ∧ W ∈ P (encProd enc encBits) ∧
      Prod.fst '' W = A :=
  Iff.rfl

/-- **`NP` by witness sets of polynomial length**: `A ∈ NP enc` exactly when `A` is the projection
of a witness set in `P` whose witnesses have length exactly `p (enc a).length` for a polynomial `p`.
Witnesses are padded to this length by `PolyBalanced.exists_exact_length`. This is the form for
consumers that enumerate or count the witnesses of one length. -/
theorem mem_NP_iff_exists_length_eq {enc : α ↪ List Bool} {A : Set α} :
    A ∈ NP enc ↔ ∃ (p : Polynomial ℕ) (W : Set (α × List Bool)), W ∈ P (encProd enc encBits) ∧
      (∀ x ∈ W, x.2.length = p.eval (enc x.1).length) ∧ Prod.fst '' W = A := by
  constructor
  · rintro ⟨W, hW, hWP, rfl⟩
    obtain ⟨p, W', hW'P, hlen, hW', -⟩ := hW.exists_exact_length (padWitnesses_mem_P hWP)
    exact ⟨p, W', hW'P, hlen, hW'⟩
  · rintro ⟨p, W, hWP, hlen, rfl⟩
    exact ⟨W, polyBalanced_of_length_eq hlen, hWP, rfl⟩

/-- **`NP` by verifiers** [Arora and Barak, Definition 2.1][AroraBarak09]: `A ∈ NP enc` exactly
when, for a polynomial `p` and a polynomial-time verifier `V`, an instance `a` is in `A` exactly
when `V` accepts `(a, w)` for some certificate `w` of length exactly `p (enc a).length`. -/
theorem mem_NP {enc : α ↪ List Bool} {A : Set α} :
    A ∈ NP enc ↔ ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool),
      ComputableInPolyTime V (encProd enc encBits) encBool ∧
        ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true := by
  rw [mem_NP_iff_exists_length_eq]
  constructor
  · rintro ⟨p, W, ⟨f, hf, hfW⟩, hlen, rfl⟩
    exact ⟨p, f, hf, fun a => by simp only [mem_image_fst_iff_of_length_eq hlen, hfW]⟩
  · rintro ⟨p, V, hV, hA⟩
    let W : Set (α × List Bool) := {x | x.2.length = p.eval (enc x.1).length ∧ V x = true}
    have hlen : ∀ x ∈ W, x.2.length = p.eval (enc x.1).length := fun _ hx => hx.1
    refine ⟨p, W, ⟨fun x => decide (x.2.length = p.eval (enc x.1).length) && V x, by fun_prop,
      fun x => by simp [W]⟩, hlen, Set.ext fun a => ?_⟩
    rw [mem_image_fst_iff_of_length_eq hlen, hA]
    simp [W]

/-- **`NP` in upstream terms:** `A ∈ NP enc` exactly when, for a polynomial `p`, some verifier for
`A` with certificates of length `p` is computed by a machine with a binary alphabet and finitely
many states within time and space bounded by polynomially bounded functions of the length of the
encoded pair of an instance and a certificate. -/
theorem mem_NP_iff_exists_computableInTimeAndSpaceOfLength {enc : α ↪ List Bool} {A : Set α} :
    A ∈ NP enc ↔ ∃ (p : Polynomial ℕ) (V : α × List Bool → Bool) (t s : ℕ → ℕ),
      PolynomiallyBounded t ∧ PolynomiallyBounded s ∧
        ComputableInTimeAndSpaceOfLength V (encProd enc encBits) encBool t s ∧
          ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true :=
  mem_NP.trans ⟨fun ⟨p, V, ⟨t, s, ht, hs, hV⟩, hA⟩ => ⟨p, V, t, s, ht, hs, hV, hA⟩,
    fun ⟨p, V, t, s, ht, hs, hV, hA⟩ => ⟨p, V, ⟨t, s, ht, hs, hV⟩, hA⟩⟩

/-! ### Padded certificates -/

section Padding

variable {enc : α ↪ List Bool} {p : Polynomial ℕ} {V : α × List Bool → Bool} {A : Set α}

/-- **Padded certificates.** A verifier `V` accepts some certificate of length exactly
`p (enc a).length` exactly for the members `a` of `A` if it accepts certificates of that length only
for members of `A`, and every member has a prefix `u` of at most that length which is accepted
whatever padding by `false` follows it. -/
theorem mem_iff_exists_certificate_of_padding
    (sound : ∀ a w, w.length = p.eval (enc a).length → V (a, w) = true → a ∈ A)
    (complete : ∀ a ∈ A, ∃ u : List Bool, u.length ≤ p.eval (enc a).length ∧
      ∀ k, V (a, u ++ List.replicate k false) = true) :
    ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true := fun a =>
  ⟨fun ha =>
    let ⟨u, hu, hV⟩ := complete a ha
    ⟨u ++ List.replicate (p.eval (enc a).length - u.length) false, by
      rw [List.length_append, List.length_replicate, Nat.add_sub_cancel' hu], hV _⟩,
    fun ⟨w, hw, hV⟩ => sound a w hw hV⟩

/-- Guarding a verifier by a test `c` on instances verifies the members of `A` that pass the
test. -/
theorem mem_iff_exists_certificate_guard (c : α → Bool)
    (h : ∀ a, a ∈ A ↔ ∃ w : List Bool, w.length = p.eval (enc a).length ∧ V (a, w) = true) :
    ∀ a, a ∈ {a | c a = true ∧ a ∈ A} ↔
      ∃ w : List Bool, w.length = p.eval (enc a).length ∧ (c a && V (a, w)) = true := fun a => by
  simp only [Set.mem_ofPred_eq, Bool.and_eq_true, h a]
  exact ⟨fun ⟨hc, w, hw, hV⟩ => ⟨w, hw, hc, hV⟩, fun ⟨w, hw, hc, hV⟩ => ⟨hc, w, hw, hV⟩⟩

end Padding

/-- The problems whose complements are in `NP` [Arora and Barak, Section 2.6][AroraBarak09]. -/
def coNP (enc : α ↪ List Bool) : Set (Set α) := {A | Aᶜ ∈ NP enc}

theorem mem_coNP {enc : α ↪ List Bool} {A : Set α} : A ∈ coNP enc ↔ Aᶜ ∈ NP enc := Iff.rfl

theorem coNP_eq_preimage_compl_NP (enc : α ↪ List Bool) : coNP enc = compl ⁻¹' NP enc := rfl

/-- `NP = coNP`, for problems with every encoding of their instances, exactly when `coNP ⊆ NP`
for all of them. -/
theorem NP_eq_coNP_iff_coNP_subset_NP.{u} :
    (∀ {γ : Type u} (encC : γ ↪ List Bool), NP encC = coNP encC) ↔
      ∀ {γ : Type u} (encC : γ ↪ List Bool), coNP encC ⊆ NP encC := by
  refine ⟨fun h _ encC => (h encC).ge, fun h _ encC => ?_⟩
  refine Set.Subset.antisymm (fun A hA => ?_) (h encC)
  rw [mem_coNP]
  exact h encC (by rwa [mem_coNP, compl_compl])

end Cslib.Complexity
