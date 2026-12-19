/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonal
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import CslibFrontier.Computability.Complexity.Classes.Hierarchy.LazyDiagonalBounds
import CslibFrontier.Computability.Complexity.Classes.Time.BoundedExists
import Mathlib.Tactic.Ring
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame

/-!
# Resource certificates for lazy-diagonal verifiers

Assemble the common input decoding, simulation, negated exhaustive search and conditional
branches of a lazy-diagonal verifier. Clock construction and its estimates belong to callers:
the polynomial and exponential hierarchies use different clocks. The resulting time bound
charges only the branch taken; the space witness is independent of that time bound.

## Main results

* `Cslib.Complexity.Diagonal.exists_computableInO_lazyAccepts`: construct acceptance
  from a binary clock.
* `Cslib.Complexity.Diagonal.exists_computableInO_lazyBrute`: search with polynomial-time
  acceptance and parameter selection, including a separately supplied unary length.
* `Cslib.Complexity.Diagonal.exists_computableInO_sizeLength_le`: construct a horizon comparison
  from an independently bounded unary clock.
* `Cslib.Complexity.Diagonal.exists_computableInO_lazyTests`: construct the three tests together.
* `Cslib.Complexity.Diagonal.exists_computableInO_lazyBranch`: assemble a branch-sensitive
  lazy-diagonal verifier for an arbitrary end-of-interval decision `endBranch`.
* `Cslib.Complexity.Diagonal.exists_computableInO_lazyVerifier`: assemble a verifier from
  certificates for its tests, acceptance simulation and exhaustive search.
-/

public section

namespace Cslib.Complexity.Diagonal

open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal

/-- Description, input and certificate encoding for lazy acceptance simulation.
The word is `delimit description ++ delimit input ++ certificate`. -/
abbrev encLazyAcceptsInput : (List Bool × List Bool × List Bool) ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

-- Compose through the named decoder, encoding and coarse simulator resource contracts.
attribute [local irreducible] ComputableInOWithOutput Universal.decodeDesc Universal.eDesc in
/-- Construct the acceptance simulation with an arbitrary binary clock. Its time and space
budgets include input access; positivity and a linear binary-length bound suffice for the
shared universal-simulation estimate. The clock may depend on both input and certificate. -/
theorem exists_computableInO_lazyAccepts
    (β : List Bool → List Bool → ℕ) (a : ℕ)
    (hclock : ComputableInOWithOutput (fun q : List Bool × List Bool × List Bool => β q.2.1 q.2.2)
      (encLazyAcceptsInput) encNat
      (fun q => (encLazyAcceptsInput q).length + β q.2.1 q.2.2)
      (fun q => (encLazyAcceptsInput q).length + β q.2.1 q.2.2))
    (hlen : ∀ y v, (encNat (β y v)).length ≤ (a + 4) * (y.length + v.length + 1))
    (hpos : ∀ y v, 1 ≤ β y v) :
    ∃ D, ComputableInOWithOutput (fun q : List Bool × List Bool × List Bool =>
      lazyAccepts β q.1 q.2.1 q.2.2)
      (encLazyAcceptsInput) encBool
      (fun q => ((q.1.length + 1) ^ D + q.2.1.length + q.2.2.length + 1) ^ 4 *
        (β q.2.1 q.2.2) ^ 2)
      (fun q => ((q.1.length + 1) ^ D + q.2.1.length + q.2.2.length + 1) ^ 4 *
        (β q.2.1 q.2.2) ^ 2) := by
  obtain ⟨dd, ed, hdec⟩ := exists_computableInDegree_decodeDesc
  set enc := encLazyAcceptsInput
  have hdesc := hdec.inO.comp (ComputableInOWithOutput.fst encBits (encProd encBits encBits))
  have hword :
    ComputableInOWithOutput (fun q : List Bool × List Bool × List Bool => delimit q.2.1 ++ q.2.2)
      enc encBits (fun q => (enc q).length) (fun q => (enc q).length) :=
    (ComputableInOWithOutput.snd encBits (encProd encBits encBits)).of_enc_eq fun _ => rfl
  have hsym := Universal.computableInO_map_eBit.comp hword
  have hpre : ComputableInOWithOutput
      (fun q : List Bool × List Bool × List Bool =>
        (decodeDesc q.1, (delimit q.2.1 ++ q.2.2).map eBit, β q.2.1 q.2.2))
      enc eIn _ _ := hdesc.prod (hsym.prod hclock)
  have hU := computableInO_universal_polynomialBound.comp (f := universal)
    (g := fun q : List Bool × List Bool × List Bool =>
      (decodeDesc q.1, (delimit q.2.1 ++ q.2.2).map eBit, β q.2.1 q.2.2)) hpre
  have hv := Diagonal.computableInO_verdict.comp hU
  have hnot := (ComputableInDegree.of_finite (encIn := encBool) (encMid := encBool)
    (fun b : Bool => !b)).inO_one.comp hv
  obtain ⟨cD, hcD⟩ := hdesc.length_le
  obtain ⟨cO, hcO⟩ := hU.length_le
  obtain ⟨K, hK⟩ := LazyDiagonal.accBound_aux a cD cO
  have hbounds (q : List Bool × List Bool × List Bool) := by
    have hD := hcD q
    have hE := hcO q
    have hNl := length_encList_map_eBit_le (delimit q.2.1 ++ q.2.2)
    have hc : q.1.length + 1 ≤ (q.1.length + 1) ^ (dd + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero _) _
    have hA : (q.1.length + 1) ^ dd ≤ (q.1.length + 1) ^ (dd + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ _)
    simp only [Function.comp_apply, encBits_apply, enc, encLazyAcceptsInput, length_encProd,
      List.length_append,
      length_delimit] at hD hE hNl ⊢
    exact hK (X := (q.1.length + 1) ^ (dd + 1) + q.2.1.length + q.2.2.length + 1)
      (by omega) (by omega) (by omega) hD hNl
      ((hlen q.2.1 q.2.2).trans (Nat.mul_le_mul_left (a + 4) (by omega)))
      (by omega) (hpos q.2.1 q.2.2) hE
  have hb (b : Bool) : (encBool b).length = 1 := rfl
  refine ⟨dd + 1, (hnot.mono K (fun q => ?_) fun q => ?_).of_enc_eq fun q => rfl⟩
  all_goals
    refine le_trans ?_ (Nat.mul_le_mul_left K (Nat.le_succ _))
    have ⟨h₁, h₂⟩ := hbounds q
    enc_len [Function.comp_apply, enc, encLazyAcceptsInput, hb] at h₁ h₂ ⊢

/-- Exhaustive acceptance search after polynomial-time parameter selection. The parameter
may include a unary certificate length, so the same construction covers both directly
constructible lengths and lengths supplied by a separate, more expensive preprocessing step.
The bound charges the entire encoded parameter, preserving that preprocessing interface. -/
theorem exists_computableInO_lazyBrute
    {α : Type} {encA : α ↪ List Bool} {β : List Bool → List Bool → ℕ}
    {param : α → List Bool × List Bool} {ℓ : α → ℕ}
    (hacc : ComputableInPolyTime (fun q : List Bool × List Bool × List Bool =>
      lazyAccepts β q.1 q.2.1 q.2.2) (encLazyAcceptsInput) encBool)
    (hparam : ComputableInPolyTime param encA (encProd encBits encBits))
    (hℓ : ComputableInPolyTime ℓ encA encUnary) :
    ∃ K, ComputableInOWithOutput (fun x => (Cslib.BitString.enumList (ℓ x)).any
      (lazyAccepts β (param x).1 (param x).2)) encA encBool
      (fun x => 2 ^ (K * ((encA x).length + ℓ x)))
      (fun x => 2 ^ (K * ((encA x).length + ℓ x))) := by
  have hp := hparam.comp (ComputableInPolyTime.fst encA encBits)
  have hre := hp.fst'.prod (hp.snd'.prod (ComputableInPolyTime.snd encA encBits))
  obtain ⟨T, S, hT, hS, hf⟩ := (hacc.comp hre).exists_computableInO
  exact exists_computableInO_any_enumList hf hT hS hℓ

/-- Construct a horizon comparison from a unary clock certificate. The tested word may
be the input or its one-bit extension. Only its time and length bounds are needed; its
space bound and the clock's space bound remain independent. -/
theorem exists_computableInO_sizeLength_le
    {z : List Bool × List Bool → List Bool} {E C T S Sz : List Bool × List Bool → ℕ}
    {M K : ℕ}
    (hz : ComputableInOWithOutput z (encProd encBits encBits) encBits
      (fun p => 2 * (encProd encBits encBits p).length) Sz)
    (hE : ComputableInOWithOutput E (encProd encBits encBits) encUnary T S)
    (hzlen : ∀ p, (z p).length ≤ p.1.length + 1)
    (hC : ∀ p, (encProd encBits encBits p).length + 1 ≤ C p)
    (hQ : ∀ p, (2 * (encProd encBits encBits p).length + 4 + E p) ^ 2 ≤ M * C p)
    (hT : ∀ p, T p ≤ K * C p) :
    ∃ S', ComputableInOWithOutput (fun p => decide (Nat.size (z p).length ≤ E p))
      (encProd encBits encBits) encBool C S' := by
  have hsz : ComputableInOWithOutput (fun z : List Bool => Nat.size z.length) encBits encUnary
      (fun z => (z.length + 1) ^ 2 + (encNat z.length).length)
      (fun z => z.length + 1 + (encNat z.length).length) :=
    (ComputableInOWithOutput.lengthUnary.comp ((ComputableInOWithOutput.lengthNat.mono 1
      (T' := fun z : List Bool => (z.length + 1) ^ 2) (S' := fun z => z.length + 1)
      (fun z => by nlinarith) fun z => by omega).of_enc_eq (encC := encBits)
      (g := fun z : List Bool => encNat z.length) fun _ => rfl)).of_enc_eq fun z => by
        simp [encNat_apply, Nat.size_eq_bits_len]
  have h := ComputableInOWithOutput.unaryLe.comp ((hsz.comp hz).prod hE)
  refine ⟨_, h.mono_time (T' := C) (8 + 4 * M + K) (fun p => ?_)⟩
  have hn : p.1.length ≤ (encProd encBits encBits p).length := by enc_len
  have hl := hzlen p
  have hc := hC p
  have hq := hQ p
  have ht := hT p
  have hs := Nat.size_le.mpr (Nat.lt_two_pow_self (n := (z p).length))
  have he := length_encNat_le_self (z p).length
  have hsquare : ((z p).length + 1) ^ 2 ≤
      (2 * (encProd encBits encBits p).length + 4 + E p) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hcompare : (2 * Nat.size (z p).length + 1 + E p + 1) ^ 2 ≤
      (2 * (encProd encBits encBits p).length + 4 + E p) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  have hscale : (8 + 4 * M + K) * (C p + 1) =
      8 * C p + 4 * (M * C p) + K * C p + (8 + 4 * M + K) := by ring
  enc_len [Function.comp_apply] at hc ⊢

/-- Construct all three lazy-verifier tests from a unary horizon certificate. The common
time budget covers input access and the comparison square; each test keeps its own space
witness, independently of the clock's space budget. -/
theorem exists_computableInO_lazyTests
    {H : ℕ → ℕ} {C SE : List Bool × List Bool → ℕ} {M : ℕ}
    (hE : ComputableInOWithOutput (fun p : List Bool × List Bool =>
      H (2 * (undelimit p.1).length + 1)) (encProd encBits encBits) encUnary C SE)
    (hC : ∀ p, (encProd encBits encBits p).length + 1 ≤ C p)
    (hQ : ∀ p, (2 * (encProd encBits encBits p).length + 4 +
      H (2 * (undelimit p.1).length + 1)) ^ 2 ≤ M * C p) :
    ∃ S₀ S₁ S₂,
      ComputableInOWithOutput (fun p : List Bool × List Bool => shortDesc (undelimit p.1))
        (encProd encBits encBits) encBool C S₀ ∧
      ComputableInOWithOutput (fun p : List Bool × List Bool =>
        decide (Nat.size (p.1.length + 1) ≤ H (2 * (undelimit p.1).length + 1)))
        (encProd encBits encBits) encBool C S₁ ∧
      ComputableInOWithOutput (fun p : List Bool × List Bool =>
        decide (Nat.size p.1.length ≤ H (2 * (undelimit p.1).length + 1)))
        (encProd encBits encBits) encBool C S₂ := by
  have hx := ComputableInOWithOutput.fst encBits encBits
  have hc₀ := (computableInO_shortDesc.comp
      (by fun_prop : ComputableInOWithOutput (fun p : List Bool × List Bool => undelimit p.1)
        (encProd encBits encBits) encBits _ _)).mono_time (T' := C) 3 fun p => by
    have hu := length_undelimit_le p.1
    have hn : p.1.length ≤ (encProd encBits encBits p).length := by enc_len
    have := hC p; omega
  obtain ⟨S₁, hc₁⟩ := exists_computableInO_sizeLength_le
    (ComputableInOWithOutput.mono_le (f := fun p : List Bool × List Bool => p.1 ++ [false])
      (by fun_prop)
      (fun p => by omega) (fun p => le_rfl)) hE
    (fun p => by simp) hC hQ (K := 1) (fun p => by omega)
  obtain ⟨S₂, hc₂⟩ := exists_computableInO_sizeLength_le
    (hx.mono_le (fun p => by omega) (fun p => le_rfl)) hE
    (fun p => by omega) hC hQ (K := 1) (fun p => by omega)
  refine ⟨_, S₁, S₂, hc₀, ?_, ?_⟩
  · simpa only [List.length_append, List.length_singleton] using hc₁
  · simpa only [Function.comp_apply] using hc₂

/-- Compose a branch-sensitive lazy-diagonal verifier for an arbitrary end-of-interval decision
`endBranch` without replacing branch costs by their worst case. The caller supplies three tests at
cost `C`, an acceptance simulation at cost `B`, and the end-of-interval decision at cost `R`. Test
space bounds may differ from each other and from time. -/
theorem exists_computableInO_lazyBranch
    {β : List Bool → List Bool → ℕ} {H : ℕ → ℕ}
    {endBranch : List Bool × List Bool → Bool}
    {C S₀ S₁ S₂ : List Bool × List Bool → ℕ}
    {B SB : List Bool × List Bool × List Bool → ℕ}
    {R SR : List Bool × List Bool → ℕ}
    (hacc : ComputableInOWithOutput (fun q : List Bool × List Bool × List Bool =>
      lazyAccepts β q.1 q.2.1 q.2.2) (encLazyAcceptsInput) encBool B SB)
    (hend : ComputableInOWithOutput endBranch (encProd encBits encBits) encBool R SR)
    (hc₀ : ComputableInOWithOutput (fun p : List Bool × List Bool => shortDesc (undelimit p.1))
      (encProd encBits encBits) encBool C S₀)
    (hc₁' : ComputableInOWithOutput (fun p : List Bool × List Bool =>
      decide (Nat.size (p.1.length + 1) ≤ H (2 * (undelimit p.1).length + 1)))
      (encProd encBits encBits) encBool C S₁)
    (hc₂' : ComputableInOWithOutput (fun p : List Bool × List Bool =>
      decide (Nat.size p.1.length ≤ H (2 * (undelimit p.1).length + 1)))
      (encProd encBits encBits) encBool C S₂)
    (hC : ∀ p, (encProd encBits encBits p).length + 1 ≤ C p) :
    ∃ S, ComputableInOWithOutput (fun p : List Bool × List Bool =>
      if shortDesc (undelimit p.1) then
        if Nat.size (p.1.length + 1) ≤ H (2 * (undelimit p.1).length + 1) then
          lazyAccepts β (undelimit (undelimit p.1)) (p.1 ++ [false]) p.2
        else if Nat.size p.1.length ≤ H (2 * (undelimit p.1).length + 1) then
          endBranch (undelimit (undelimit p.1), delimit (undelimit p.1))
        else false
      else false) (encProd encBits encBits) encBool
      (fun p => C p + if shortDesc (undelimit p.1) then
        (C p + if Nat.size (p.1.length + 1) ≤ H (2 * (undelimit p.1).length + 1) then
          C p + B (undelimit (undelimit p.1), p.1 ++ [false], p.2)
        else (C p + if Nat.size p.1.length ≤ H (2 * (undelimit p.1).length + 1) then
          C p + R (undelimit (undelimit p.1), delimit (undelimit p.1))
          else C p))
        else C p) S := by
  have hf₁ := ComputableInOWithOutput.mono_time
      (hacc.comp
        (by fun_prop : ComputableInOWithOutput
          (fun p : List Bool × List Bool => (undelimit (undelimit p.1), p.1 ++ [false], p.2))
          (encProd encBits encBits) (encProd encBits (encProd encBits encBits)) _ _))
      (T' := fun p => C p + B (undelimit (undelimit p.1), p.1 ++ [false], p.2)) 7
      fun p => by
    have := hC p; omega
  have hf₂ := ComputableInOWithOutput.mono_time (hend.comp
    (by fun_prop : ComputableInOWithOutput
      (fun p : List Bool × List Bool => (undelimit (undelimit p.1), delimit (undelimit p.1)))
      (encProd encBits encBits) (encProd encBits encBits) _ _))
      (T' := fun p => C p + R (undelimit (undelimit p.1), delimit (undelimit p.1))) 7
      fun p => by
    have := hC p; omega
  have hfalse :=
    ComputableInOWithOutput.mono_time
    (ComputableInOWithOutput.const (encIn := encProd encBits encBits)
    (encMid := encBool) false) (T' := C) 1 fun p => by
    have h₁ := hC p; omega
  have h := hc₀.ite (hc₁'.ite hf₁ (hc₂'.ite hf₂ hfalse)) hfalse
  refine ⟨_, (h.of_enc_eq fun p => ?_).mono_le (fun p => le_of_eq ?_) fun p => le_rfl⟩
  · congr 1
    simp only [Function.comp_apply, decide_eq_true_eq]
  · simp only [decide_eq_true_eq]

/-- Compose the lazy verifier without replacing branch costs by their worst case.
The caller supplies three tests at cost `C`, an acceptance simulation at cost `B`, and
exhaustive search at cost `R`. Test space bounds may differ from each other and from time. -/
theorem exists_computableInO_lazyVerifier
    {β : List Bool → List Bool → ℕ} {L H : ℕ → ℕ}
    {C S₀ S₁ S₂ : List Bool × List Bool → ℕ}
    {B SB : List Bool × List Bool × List Bool → ℕ}
    {R SR : List Bool × List Bool → ℕ}
    (hacc : ComputableInOWithOutput (fun q : List Bool × List Bool × List Bool =>
      lazyAccepts β q.1 q.2.1 q.2.2) (encLazyAcceptsInput) encBool B SB)
    (hbrute : ComputableInOWithOutput (fun q : List Bool × List Bool =>
      (Cslib.BitString.enumList (L q.2.length)).any (lazyAccepts β q.1 q.2))
      (encProd encBits encBits) encBool R SR)
    (hc₀ : ComputableInOWithOutput (fun p : List Bool × List Bool => shortDesc (undelimit p.1))
      (encProd encBits encBits) encBool C S₀)
    (hc₁' : ComputableInOWithOutput (fun p : List Bool × List Bool =>
      decide (Nat.size (p.1.length + 1) ≤ H (2 * (undelimit p.1).length + 1)))
      (encProd encBits encBits) encBool C S₁)
    (hc₂' : ComputableInOWithOutput (fun p : List Bool × List Bool =>
      decide (Nat.size p.1.length ≤ H (2 * (undelimit p.1).length + 1)))
      (encProd encBits encBits) encBool C S₂)
    (hC : ∀ p, (encProd encBits encBits p).length + 1 ≤ C p) :
    ∃ S, ComputableInOWithOutput (lazyVerifier β L H) (encProd encBits encBits) encBool
      (fun p => C p + if shortDesc (undelimit p.1) then
        (C p + if Nat.size (p.1.length + 1) ≤ H (2 * (undelimit p.1).length + 1) then
          C p + B (undelimit (undelimit p.1), p.1 ++ [false], p.2)
        else (C p + if Nat.size p.1.length ≤ H (2 * (undelimit p.1).length + 1) then
          C p + R (undelimit (undelimit p.1), delimit (undelimit p.1))
          else C p))
        else C p) S := by
  obtain ⟨S, h⟩ := exists_computableInO_lazyBranch (H := H)
    (endBranch := fun q => !(Cslib.BitString.enumList (L q.2.length)).any (lazyAccepts β q.1 q.2))
    hacc (ComputableInOWithOutput.not' hbrute) hc₀ hc₁' hc₂' hC
  exact ⟨S, h.of_enc_eq fun p => congrArg encBool <| by
    simp only [Diagonal.lazyVerifier, length_delimit]⟩

end Cslib.Complexity.Diagonal
