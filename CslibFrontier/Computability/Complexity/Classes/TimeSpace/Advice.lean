/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Computability.Complexity.Classes.TimeSpace.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Computable
import CslibFrontier.Computability.Complexity.Classes.Advice.OneBit
import CslibFrontier.Computability.Complexity.Classes.NP.Nondeterministic
import CslibFrontier.Computability.Complexity.Classes.TimeSpace.WindowedSpeedup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.LinearClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.SublinearPrefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Plumbing.DelimitedInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.PrefixLocality
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayVerdict
import CslibFrontier.Foundations.Data.Nat.AffineBound
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith

/-!
# Advice-bounded simultaneous time–space and alternating time classes

Input-length-clocked advice-bounded complexity classes over `Turing.MultiTapeTM` and
`Turing.MultiTapeNTM`: `TISPWithAdvice`, `DTIMEWithBoundedAdvice`, `NTIMEWithAdvice`, and
`SigmaTwoTIMEWithAdvice`.

Following Karp–Lipton's bounded-length advice convention `(adv n).length ≤ a n` [KarpLipton1980]
(in contrast to exact-length advice `α_n ∈ {0, 1}^{a(n)}` as in
[Arora and Barak, Chapter 6][AroraBarak09]), bounding advice length yields unconditional
monotonicity in `a` (cf. `CslibFrontier.Computability.Complexity.Classes.Advice.LengthComparison`)
while agreeing with exact-length advice at `a = 0`. (Compare `Cslib.Complexity.DTIMEWithAdvice` in
`CslibFrontier.Computability.Complexity.Classes.Hierarchy.AdviceTime`, which uses exact-length
advice on `List Bool`.) Every class places the framed instance (or instance-certificate triple)
**before** the unframed advice string (`encAdvicePair`, `encAdviceCertTriple`), clocking resources
strictly in the instance length `|enc x|` (or `|encCertTriple enc (x, (u, v))|`) so dummy or large
advice never inflates bounds, matching `Cslib.Complexity.PWithInputClockedAdvice` and
`Cslib.Complexity.MAWithAdvice`.

## Main definitions

* `Cslib.Complexity.encAdvicePair`, `Cslib.Complexity.encAdviceCertTriple`: canonical input-first
  advice encodings.
* `Cslib.Complexity.TISPWithAdvice`, `Cslib.Complexity.DTIMEWithBoundedAdvice`,
  `Cslib.Complexity.NTIMEWithAdvice`, `Cslib.Complexity.SigmaTwoTIMEWithAdvice`: input-length-
  clocked advice-bounded classes.

## Main results

* `Cslib.Complexity.TISPWithAdvice_zero_eq_TISP`,
  `Cslib.Complexity.DTIMEWithBoundedAdvice_zero_eq_DTIME`,
  `Cslib.Complexity.NTIMEWithAdvice_zero_eq_NTIME`,
  `Cslib.Complexity.SigmaTwoTIMEWithAdvice_zero_eq_SigmaTwoTIME`: exact zero-advice recovery.
* `Cslib.Complexity.TISPWithAdvice_mono`, `Cslib.Complexity.DTIMEWithBoundedAdvice_mono`,
  `Cslib.Complexity.NTIMEWithAdvice_mono`, `Cslib.Complexity.SigmaTwoTIMEWithAdvice_mono`,
  `Cslib.Complexity.compl_mem_TISPWithAdvice`, `Cslib.Complexity.TISP_subset_TISPWithAdvice`,
  `Cslib.Complexity.TISPWithAdvice_subset_DTIMEWithBoundedAdvice`,
  `Cslib.Complexity.DTIMEWithBoundedAdvice_subset_NTIMEWithAdvice`,
  `Cslib.Complexity.NTIMEWithAdvice_subset_SigmaTwoTIMEWithAdvice`,
  `Cslib.Complexity.compl_mem_SigmaTwoTIMEWithAdvice_of_mem_NTIMEWithAdvice`: structural closure
  and class inclusions.
* `Cslib.Complexity.TISPWithAdvice_subset_SigmaTwoTIMEWithAdvice_of_split`,
  `Cslib.Complexity.TISPWithAdvice_subset_SigmaTwoTIMEWithAdvice_windowed`: advice-preserving
  windowed speedup preserving the exact advice family `adv`.
* `Cslib.Complexity.length_preimage_mem_TISPWithAdvice`,
  `Cslib.Complexity.exists_mem_TISPWithAdvice_one_not_isDecidable`,
  `Cslib.Complexity.TISP_ssubset_TISPWithAdvice`: 1-bit advice universality in linear time and
  `O(1)` space, separating uniform `TISP` strictly from `TISPWithAdvice`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*,
  §5.4 & Chapter 6][AroraBarak09]
* [R. M. Karp, R. J. Lipton, *Some connections between nonuniform and uniform complexity
  classes*][KarpLipton1980]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM

/-! ### 1. Canonical input-first advice encodings -/

/-- Input-first advice pairing encoding: the instance `a` (encoded under `enc`) is framed before
the unframed advice string `w`, producing `delimit (enc a) ++ w`. Clocking a machine in
`(enc a).length` keeps time and space independent of `w.length`, matching
`Cslib.Complexity.PWithInputClockedAdvice`. -/
abbrev encAdvicePair {α : Type*} (enc : α ↪ List Bool) : α × List Bool ↪ List Bool :=
  encProd enc encBits

/-- Input-first encoding of an instance-certificate triple paired before an unframed advice string:
`((a, (u, v)), w)` maps to `delimit (encCertTriple enc (a, (u, v))) ++ w` (where `a` is framed
before `(u, v)` and `u` before `v`). Clocking the verifier in
`(encCertTriple enc (a, (u, v))).length` keeps verification time and space linear in
`|enc a| + |u| + |v|`, independent of `w.length`. -/
abbrev encAdviceCertTriple {α : Type} (enc : α ↪ List Bool) :
    (α × (List Bool × List Bool)) × List Bool ↪ List Bool :=
  encProd (encCertTriple enc) encBits

/-! ### 2. Input-length-clocked advice-bounded complexity classes -/

section Definitions

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-- **Simultaneous deterministic time and space with bounded nonuniform advice** `TISP(t, s) / a`:
problems `A` admitting an arbitrary advice family `adv : ℕ → List Bool` with `(adv n).length ≤ a n`
and a pair problem `B` decided on `encAdvicePair enc` by one finite-state binary `MultiTapeTM`
within time `c₁ * t |enc x| + c₂` and simultaneously space `c₁ * s |enc x| + c₂` (clocked strictly
in the instance length `|enc x|`, independent of advice length), such that
`x ∈ A ↔ (x, adv |enc x|) ∈ B`. -/
def TISPWithAdvice (enc : α ↪ List Bool) (t s a : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ adv : ℕ → List Bool, (∀ n, (adv n).length ≤ a n) ∧
    ∃ (c₁ c₂ : ℕ) (B : Set (α × List Bool)),
      DecidableInTimeAndSpace B (encAdvicePair enc)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => c₁ * s (enc p.1).length + c₂) ∧
      ∀ x, x ∈ A ↔ (x, adv (enc x).length) ∈ B}

/-- **Deterministic time with bounded nonuniform advice** `DTIME(t) / a`: problems `A` decided on
`encAdvicePair enc` with advice of length at most `a |enc x|` within time and space
`c₁ * t |enc x| + c₂`, clocked strictly in the encoded instance length `|enc x|`. (Compare
`Cslib.Complexity.DTIMEWithAdvice` in `Hierarchy.AdviceTime`, which requires exact advice length
`length n` on `List Bool`.) -/
def DTIMEWithBoundedAdvice (enc : α ↪ List Bool) (t a : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ adv : ℕ → List Bool, (∀ n, (adv n).length ≤ a n) ∧
    ∃ (c₁ c₂ : ℕ) (B : Set (α × List Bool)),
      DecidableInTimeAndSpace B (encAdvicePair enc)
        (fun p => c₁ * t (enc p.1).length + c₂)
        (fun p => c₁ * t (enc p.1).length + c₂) ∧
      ∀ x, x ∈ A ↔ (x, adv (enc x).length) ∈ B}

/-- **Nondeterministic time with bounded nonuniform advice** `NTIME(t) / a`: problems `A` decided
on `encAdvicePair enc` with advice of length at most `a |enc x|` by a finite-state binary
`MultiTapeNTM` within time `c₁ * t |enc x| + c₂`, clocked strictly in the encoded instance length
`|enc x|`. -/
def NTIMEWithAdvice (enc : α ↪ List Bool) (t a : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ adv : ℕ → List Bool, (∀ n, (adv n).length ≤ a n) ∧
    ∃ (c₁ c₂ : ℕ) (B : Set (α × List Bool)),
      MultiTapeNTM.DecidableInTime B (encAdvicePair enc)
        (fun p => c₁ * t (enc p.1).length + c₂) ∧
      ∀ x, x ∈ A ↔ (x, adv (enc x).length) ∈ B}

/-- **Two-quantifier alternating time with bounded nonuniform advice** `Σ₂TIME(t) / a`: problems `A`
admitting an advice family `adv` with `(adv n).length ≤ a n`, a verifier `V` computable on
`encAdviceCertTriple enc` in time and space linear in `(encCertTriple enc z.1).length` (completely
independent of `z.2.length`), and a constant `c` such that for every certificate length
`L ≥ c * t |enc x| + c`, `x ∈ A ↔ ∃ u, ∀ v, V ((x, (u, v)), adv |enc x|) = true` over words
`u, v` of length `L`. -/
def SigmaTwoTIMEWithAdvice (enc : α ↪ List Bool) (t a : ℕ → ℕ) : Set (Set α) :=
  {A | ∃ adv : ℕ → List Bool, (∀ n, (adv n).length ≤ a n) ∧
    ∃ (V : (α × (List Bool × List Bool)) × List Bool → Bool) (c : ℕ),
      ComputableInOWithOutput V (encAdviceCertTriple enc) encBool
        (fun z => (encCertTriple enc z.1).length)
        (fun z => (encCertTriple enc z.1).length) ∧
      ∀ x L, c * t (enc x).length + c ≤ L →
        (x ∈ A ↔ ∃ u : List Bool, u.length = L ∧
          ∀ v : List Bool, v.length = L → V ((x, (u, v)), adv (enc x).length) = true)}

/-- With equal time and space bounds, `TISPWithAdvice` coincides definitionally with
`DTIMEWithBoundedAdvice`. -/
@[simp, scoped grind =]
theorem TISPWithAdvice_self_eq_DTIMEWithBoundedAdvice {t a : ℕ → ℕ} :
    TISPWithAdvice enc t t a = DTIMEWithBoundedAdvice enc t a := by
  rfl

/-- Membership characterization of `TISPWithAdvice`. -/
theorem mem_TISPWithAdvice_iff {t s a : ℕ → ℕ} :
    A ∈ TISPWithAdvice enc t s a ↔
      ∃ adv : ℕ → List Bool, (∀ n, (adv n).length ≤ a n) ∧
        ∃ (c₁ c₂ : ℕ) (B : Set (α × List Bool)),
          DecidableInTimeAndSpace B (encAdvicePair enc)
            (fun p => c₁ * t (enc p.1).length + c₂)
            (fun p => c₁ * s (enc p.1).length + c₂) ∧
          ∀ x, x ∈ A ↔ (x, adv (enc x).length) ∈ B :=
  Iff.rfl

/-- Membership characterization of `DTIMEWithBoundedAdvice`. -/
theorem mem_DTIMEWithBoundedAdvice_iff {t a : ℕ → ℕ} :
    A ∈ DTIMEWithBoundedAdvice enc t a ↔
      ∃ adv : ℕ → List Bool, (∀ n, (adv n).length ≤ a n) ∧
        ∃ (c₁ c₂ : ℕ) (B : Set (α × List Bool)),
          DecidableInTimeAndSpace B (encAdvicePair enc)
            (fun p => c₁ * t (enc p.1).length + c₂)
            (fun p => c₁ * t (enc p.1).length + c₂) ∧
          ∀ x, x ∈ A ↔ (x, adv (enc x).length) ∈ B :=
  Iff.rfl

/-- Membership characterization of `NTIMEWithAdvice`. -/
theorem mem_NTIMEWithAdvice_iff {t a : ℕ → ℕ} :
    A ∈ NTIMEWithAdvice enc t a ↔
      ∃ adv : ℕ → List Bool, (∀ n, (adv n).length ≤ a n) ∧
        ∃ (c₁ c₂ : ℕ) (B : Set (α × List Bool)),
          MultiTapeNTM.DecidableInTime B (encAdvicePair enc)
            (fun p => c₁ * t (enc p.1).length + c₂) ∧
          ∀ x, x ∈ A ↔ (x, adv (enc x).length) ∈ B :=
  Iff.rfl

/-- Membership characterization of `SigmaTwoTIMEWithAdvice`. -/
theorem mem_SigmaTwoTIMEWithAdvice_iff {t a : ℕ → ℕ} :
    A ∈ SigmaTwoTIMEWithAdvice enc t a ↔
      ∃ adv : ℕ → List Bool, (∀ n, (adv n).length ≤ a n) ∧
        ∃ (V : (α × (List Bool × List Bool)) × List Bool → Bool) (c : ℕ),
          ComputableInOWithOutput V (encAdviceCertTriple enc) encBool
            (fun z => (encCertTriple enc z.1).length)
            (fun z => (encCertTriple enc z.1).length) ∧
          ∀ x L, c * t (enc x).length + c ≤ L →
            (x ∈ A ↔ ∃ u : List Bool, u.length = L ∧
              ∀ v : List Bool, v.length = L → V ((x, (u, v)), adv (enc x).length) = true) :=
  Iff.rfl

/-- Membership in `TISPWithAdvice` through the charged bounds of `ComputableInOWithOutput`. -/
theorem mem_TISPWithAdvice_iff_computableInO {t s a : ℕ → ℕ} :
    A ∈ TISPWithAdvice enc t s a ↔
      ∃ adv : ℕ → List Bool, (∀ n, (adv n).length ≤ a n) ∧
        ∃ B : Set (α × List Bool),
          ComputableInOWithOutput (indicator B) (encAdvicePair enc) encBool
            (fun p => t (enc p.1).length) (fun p => s (enc p.1).length) ∧
          ∀ x, x ∈ A ↔ (x, adv (enc x).length) ∈ B := by
  constructor
  · rintro ⟨adv, hadv, c₁, c₂, B, hB, hmem⟩
    obtain ⟨g, hg, hgB⟩ := decidableInTimeAndSpace_iff.mp hB
    refine ⟨adv, hadv, B, ?_, hmem⟩
    rw [indicator_eq_iff.mpr hgB]
    refine ⟨c₁ + c₂ + 1, hg.mono (fun _ => by nlinarith) fun _ => by nlinarith, fun _ => ?_⟩
    simp only [encBool_apply, List.length_singleton]
    nlinarith
  · rintro ⟨adv, hadv, B, ⟨c, hc, -⟩, hmem⟩
    refine ⟨adv, hadv, c, c, B,
      decidableInTimeAndSpace_iff.mpr ⟨indicator B, ?_, indicator_eq_iff.mp rfl⟩, hmem⟩
    exact hc.mono (fun _ => (Nat.mul_succ _ _).le) fun _ => (Nat.mul_succ _ _).le

end Definitions

/-! ### 3. Structural properties, inclusions, and exact zero-advice recovery -/

section Structural

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-- `TISPWithAdvice` absorbs constant factors and additive constants in `(t, s)` and is monotone
in the advice bound `a`. -/
theorem TISPWithAdvice_mono_of_le_mul_add {t₁ t₂ s₁ s₂ a₁ a₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (hs : ∀ n, s₁ n ≤ C * s₂ n + C) (ha : ∀ n, a₁ n ≤ a₂ n) :
    TISPWithAdvice enc t₁ s₁ a₁ ⊆ TISPWithAdvice enc t₂ s₂ a₂ := by
  rintro A ⟨adv, hadv, c₁, c₂, B, hB, hmem⟩
  exact ⟨adv, fun n => (hadv n).trans (ha n), c₁ * C, c₁ * C + c₂, B,
    ComputableInTimeAndSpace.mono hB
      (fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (ht _) c₁ c₂)
      (fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (hs _) c₁ c₂),
    hmem⟩

/-- `TISPWithAdvice` is monotone in `(t, s, a)`. -/
theorem TISPWithAdvice_mono {t₁ t₂ s₁ s₂ a₁ a₂ : ℕ → ℕ}
    (ht : ∀ n, t₁ n ≤ t₂ n) (hs : ∀ n, s₁ n ≤ s₂ n) (ha : ∀ n, a₁ n ≤ a₂ n) :
    TISPWithAdvice enc t₁ s₁ a₁ ⊆ TISPWithAdvice enc t₂ s₂ a₂ :=
  TISPWithAdvice_mono_of_le_mul_add (C := 1) (fun n => (ht n).trans (by omega))
    (fun n => (hs n).trans (by omega)) ha

/-- `DTIMEWithBoundedAdvice` absorbs constant factors and additive constants in `t` and is monotone
in `a`. -/
theorem DTIMEWithBoundedAdvice_mono_of_le_mul_add {t₁ t₂ a₁ a₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (ha : ∀ n, a₁ n ≤ a₂ n) :
    DTIMEWithBoundedAdvice enc t₁ a₁ ⊆ DTIMEWithBoundedAdvice enc t₂ a₂ :=
  TISPWithAdvice_mono_of_le_mul_add ht ht ha

/-- `DTIMEWithBoundedAdvice` is monotone in `(t, a)`. -/
theorem DTIMEWithBoundedAdvice_mono {t₁ t₂ a₁ a₂ : ℕ → ℕ}
    (ht : ∀ n, t₁ n ≤ t₂ n) (ha : ∀ n, a₁ n ≤ a₂ n) :
    DTIMEWithBoundedAdvice enc t₁ a₁ ⊆ DTIMEWithBoundedAdvice enc t₂ a₂ :=
  TISPWithAdvice_mono ht ht ha

/-- `NTIMEWithAdvice` absorbs constant factors and additive constants in `t` and is monotone in
`a`. -/
theorem NTIMEWithAdvice_mono_of_le_mul_add {t₁ t₂ a₁ a₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (ha : ∀ n, a₁ n ≤ a₂ n) :
    NTIMEWithAdvice enc t₁ a₁ ⊆ NTIMEWithAdvice enc t₂ a₂ := by
  rintro A ⟨adv, hadv, c₁, c₂, B, ⟨k, State, hfin, ntm, hB⟩, hmem⟩
  exact ⟨adv, fun n => (hadv n).trans (ha n), c₁ * C, c₁ * C + c₂, B,
    ⟨k, State, hfin, ntm, hB.mono fun _ => Nat.mul_add_le_mul_add_of_le_mul_add (ht _) c₁ c₂⟩,
    hmem⟩

/-- `NTIMEWithAdvice` is monotone in `(t, a)`. -/
theorem NTIMEWithAdvice_mono {t₁ t₂ a₁ a₂ : ℕ → ℕ}
    (ht : ∀ n, t₁ n ≤ t₂ n) (ha : ∀ n, a₁ n ≤ a₂ n) :
    NTIMEWithAdvice enc t₁ a₁ ⊆ NTIMEWithAdvice enc t₂ a₂ :=
  NTIMEWithAdvice_mono_of_le_mul_add (C := 1) (fun n => (ht n).trans (by omega)) ha

/-- `SigmaTwoTIMEWithAdvice` absorbs constant factors and additive constants in `t` and is monotone
in `a`. -/
theorem SigmaTwoTIMEWithAdvice_mono_of_le_mul_add {t₁ t₂ a₁ a₂ : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, t₁ n ≤ C * t₂ n + C) (ha : ∀ n, a₁ n ≤ a₂ n) :
    SigmaTwoTIMEWithAdvice enc t₁ a₁ ⊆ SigmaTwoTIMEWithAdvice enc t₂ a₂ := by
  rintro A ⟨adv, hadv, V, c, hV, hmem⟩
  refine ⟨adv, fun n => (hadv n).trans (ha n), V, c * C + c, hV, fun x L hL => hmem x L ?_⟩
  have := Nat.mul_le_mul_left c (ht (enc x).length)
  nlinarith

/-- `SigmaTwoTIMEWithAdvice` is monotone in `(t, a)`. -/
theorem SigmaTwoTIMEWithAdvice_mono {t₁ t₂ a₁ a₂ : ℕ → ℕ}
    (ht : ∀ n, t₁ n ≤ t₂ n) (ha : ∀ n, a₁ n ≤ a₂ n) :
    SigmaTwoTIMEWithAdvice enc t₁ a₁ ⊆ SigmaTwoTIMEWithAdvice enc t₂ a₂ :=
  SigmaTwoTIMEWithAdvice_mono_of_le_mul_add (C := 1) (fun n => (ht n).trans (by omega)) ha

/-- `TISPWithAdvice` is closed under complement: negate the pair decider's output. -/
theorem compl_mem_TISPWithAdvice {t s a : ℕ → ℕ} (h : A ∈ TISPWithAdvice enc t s a) :
    Aᶜ ∈ TISPWithAdvice enc t s a := by
  rw [mem_TISPWithAdvice_iff_computableInO] at h ⊢
  obtain ⟨adv, hadv, B, hB, hmem⟩ := h
  have hc : indicator Bᶜ = fun p => !indicator B p :=
    indicator_eq_iff.mpr fun p => by by_cases hp : p ∈ B <;> simp [indicator, hp]
  exact ⟨adv, hadv, Bᶜ, hc ▸ hB.not', fun x => not_congr (hmem x)⟩

/-- `DTIMEWithBoundedAdvice` is closed under complement. -/
theorem compl_mem_DTIMEWithBoundedAdvice {t a : ℕ → ℕ} (h : A ∈ DTIMEWithBoundedAdvice enc t a) :
    Aᶜ ∈ DTIMEWithBoundedAdvice enc t a :=
  compl_mem_TISPWithAdvice h

/-- Forgetting the space bound embeds `TISPWithAdvice` into `DTIMEWithBoundedAdvice`. -/
theorem TISPWithAdvice_subset_DTIMEWithBoundedAdvice {t s a : ℕ → ℕ} :
    TISPWithAdvice enc t s a ⊆ DTIMEWithBoundedAdvice enc t a := by
  rintro A ⟨adv, hadv, c₁, c₂, B, hB, hmem⟩
  obtain ⟨k, hk⟩ := ComputableInTimeAndSpace.exists_space_linear hB
  refine ⟨adv, hadv, (k + 1) * c₁, (k + 1) * c₂ + k, B,
    hk.mono (fun _ => Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos k))) (by nlinarith))
      (fun _ => by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]
        exact Nat.add_le_add
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ k)))
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_succ k)) k)),
    hmem⟩

/-- Every deterministic advice-bounded machine is a nondeterministic one. -/
theorem DTIMEWithBoundedAdvice_subset_NTIMEWithAdvice {t a : ℕ → ℕ} :
    DTIMEWithBoundedAdvice enc t a ⊆ NTIMEWithAdvice enc t a := by
  rintro A ⟨adv, hadv, c₁, c₂, B, hB, hmem⟩
  obtain ⟨f, ⟨k, State, hfin, tm, htm⟩, hf⟩ := decidableInTimeAndSpace_iff.mp hB
  refine ⟨adv, hadv, c₁, c₂, B, ⟨k, State, hfin, tm.toMultiTapeNTM, fun p => ?_⟩, hmem⟩
  obtain ⟨⟨u, hhalt, hout⟩, htime, -⟩ := htm p
  refine ⟨htime, ?_⟩
  rw [hf p, MultiTapeNTM.accepts_iff_exists_time_eq (runsInTime_of_halted hhalt)]
  constructor
  · intro hfp
    refine ⟨MultiTapeNTM.ComputationPath.ofDeterministic tm (encAdvicePair enc p) u, rfl, ?_⟩
    rw [MultiTapeTM.computationPath_last_eq_runFrom]
    change (tm.runFrom _ u).output = _
    rw [hout, hfp]
    rfl
  · rintro ⟨q, hq, hout'⟩
    rw [MultiTapeTM.computationPath_last_eq_runFrom, hq, hout] at hout'
    exact List.head_eq_of_cons_eq hout'

/-- Uniform `TISP` embeds into `TISPWithAdvice` for every advice bound `a`, via the exact-space
delimited-prefix input simulator (so sublinear space and sublinear time bounds are preserved). -/
theorem TISP_subset_TISPWithAdvice {t s a : ℕ → ℕ} :
    TISP enc t s ⊆ TISPWithAdvice enc t s a := by
  intro A hA
  obtain ⟨c, ⟨k, State, hfin, tm, htm⟩, -⟩ := mem_TISP_iff_computableInO.mp hA
  refine ⟨fun _ => [], fun _ => Nat.zero_le _, 4 * c, 4 * c + 2, Prod.fst ⁻¹' A,
    decidableInTimeAndSpace_iff.mpr ⟨fun p => indicator A p.1,
      ⟨k, PrefixSimState State, inferInstance, tm.simOnDelimitedPrefix, fun p => ?_⟩,
      fun p => by simp [indicator_eq_true_iff]⟩,
    fun _ => Iff.rfl⟩
  have hsim := tm.simOnDelimitedPrefix_computesInTimeAndSpace (v := p.2) (htm p.1)
  exact ⟨hsim.1,
    fun (q : tm.simOnDelimitedPrefix.ComputationPath (delimit (enc p.1) ++ p.2)) hq =>
      hsim.2.1 q (by
        change 4 * c * t (enc p.1).length + (4 * c + 2) ≤ q.time at hq
        dsimp only
        nlinarith),
    fun q => (hsim.2.2 q).trans (by
      dsimp only
      nlinarith)⟩

/-- Uniform `DTIME` embeds into `DTIMEWithBoundedAdvice` for every advice bound `a`. -/
theorem DTIME_subset_DTIMEWithBoundedAdvice {t a : ℕ → ℕ} :
    DTIME enc t ⊆ DTIMEWithBoundedAdvice enc t a := by
  rw [← TISP_self_eq_DTIME, ← TISPWithAdvice_self_eq_DTIMEWithBoundedAdvice]
  exact TISP_subset_TISPWithAdvice

/-- **Exact zero-advice recovery for `TISP`**: zero bits of advice recover uniform `TISP enc t s`
without workspace blowup. -/
@[simp, scoped grind =]
theorem TISPWithAdvice_zero_eq_TISP {t s : ℕ → ℕ} :
    TISPWithAdvice enc t s (fun _ => 0) = TISP enc t s := by
  refine Set.Subset.antisymm ?_ TISP_subset_TISPWithAdvice
  intro A hA
  obtain ⟨adv, hadv, B, ⟨c, ⟨k, State, hfin, tm, htm⟩, -⟩, hmem⟩ :=
    mem_TISPWithAdvice_iff_computableInO.mp hA
  refine mem_TISP_iff_computableInO.mpr
    ⟨c + 1, ⟨k, State × DelimitPhase, inferInstance, tm.simDelimitedEmpty, fun x => ?_⟩,
      fun _ => by
        simp only [encBool_apply, List.length_singleton]
        nlinarith⟩
  have hpair : encAdvicePair enc (x, []) = delimit (enc x) := by
    simp [encAdvicePair, encProd_apply, encBits_apply]
  have hnil : adv (enc x).length = [] :=
    List.length_eq_zero_iff.mp (Nat.le_zero.mp (hadv (enc x).length))
  have hind : indicator A x = indicator B (x, []) := by
    by_cases hx : x ∈ A
    · have hxb : (x, []) ∈ B := hnil ▸ (hmem x).mp hx
      simp [indicator, hx, hxb]
    · have hxb : (x, []) ∉ B := fun h => hx ((hmem x).mpr (hnil ▸ h))
      simp [indicator, hx, hxb]
  rw [hind]
  have hsim := tm.simDelimitedEmpty_computesInTimeAndSpace (hpair ▸ htm (x, []))
  exact ⟨hsim.1, fun q hq => hsim.2.1 q (by nlinarith), fun q => (hsim.2.2 q).trans (by nlinarith)⟩

/-- **Exact zero-advice recovery for `DTIME`**. -/
@[simp, scoped grind =]
theorem DTIMEWithBoundedAdvice_zero_eq_DTIME {t : ℕ → ℕ} :
    DTIMEWithBoundedAdvice enc t (fun _ => 0) = DTIME enc t := by
  rw [← TISP_self_eq_DTIME, ← TISPWithAdvice_self_eq_DTIMEWithBoundedAdvice]
  exact TISPWithAdvice_zero_eq_TISP

/-- Uniform `NTIME` embeds into `NTIMEWithAdvice` for every advice bound `a`. -/
theorem NTIME_subset_NTIMEWithAdvice {t a : ℕ → ℕ} :
    NTIME enc t ⊆ NTIMEWithAdvice enc t a := by
  rintro A ⟨c₁, c₂, k, State, hfin, ntm, hdec⟩
  exact ⟨fun _ => [], fun _ => Nat.zero_le _, 4 * c₁, 4 * c₂ + 2, Prod.fst ⁻¹' A,
    ⟨k, PrefixSimState State, inferInstance, ntm.simOnDelimitedPrefix,
      (ntm.simOnDelimitedPrefix_decidesInTime hdec).mono fun _ => by linarith⟩,
    fun _ => Iff.rfl⟩

/-- **Exact zero-advice recovery for `NTIME`**. -/
@[simp, scoped grind =]
theorem NTIMEWithAdvice_zero_eq_NTIME {t : ℕ → ℕ} :
    NTIMEWithAdvice enc t (fun _ => 0) = NTIME enc t := by
  refine Set.Subset.antisymm ?_ NTIME_subset_NTIMEWithAdvice
  rintro A ⟨adv, hadv, c₁, c₂, B, ⟨k, State, hfin, ntm, hdec⟩, hmem⟩
  refine ⟨c₁, c₂, k, State × DelimitPhase, inferInstance, ntm.simDelimitedEmpty,
    ntm.simDelimitedEmpty_decidesInTime fun x => ?_⟩
  have hpair : encAdvicePair enc (x, []) = delimit (enc x) := by
    simp [encAdvicePair, encProd_apply, encBits_apply]
  have hnil : adv (enc x).length = [] :=
    List.length_eq_zero_iff.mp (Nat.le_zero.mp (hadv (enc x).length))
  exact ⟨hpair ▸ (hdec (x, [])).1, by rw [hmem x, hnil, (hdec (x, [])).2, hpair]⟩

/-- Uniform `Σ₂TIME` embeds into `SigmaTwoTIMEWithAdvice` for every advice bound `a`. -/
theorem SigmaTwoTIME_subset_SigmaTwoTIMEWithAdvice {t a : ℕ → ℕ} :
    SigmaTwoTIME enc t ⊆ SigmaTwoTIMEWithAdvice enc t a := by
  intro A hA
  obtain ⟨V, c, hV, hmem⟩ := mem_SigmaTwoTIME_iff.mp hA
  refine ⟨fun _ => [], fun _ => Nat.zero_le _, fun z => V z.1, c,
    hV.comp_linear (ComputableInOWithOutput.fstAfterFrame (encCertTriple enc) encBits), hmem⟩

/-- **Exact zero-advice recovery for `Σ₂TIME`**. -/
@[simp, scoped grind =]
theorem SigmaTwoTIMEWithAdvice_zero_eq_SigmaTwoTIME {t : ℕ → ℕ} :
    SigmaTwoTIMEWithAdvice enc t (fun _ => 0) = SigmaTwoTIME enc t := by
  refine Set.Subset.antisymm ?_ SigmaTwoTIME_subset_SigmaTwoTIMEWithAdvice
  rintro A ⟨adv, hadv, V, c, hV, hmem⟩
  have hnil_map : ComputableInOWithOutput
      (fun z : α × (List Bool × List Bool) => (z, ([] : List Bool)))
      (encCertTriple enc) (encAdviceCertTriple enc)
      (fun z => (encCertTriple enc z).length) (fun z => (encCertTriple enc z).length) := by
    have hid : ComputableInOWithOutput (fun z : α × (List Bool × List Bool) => z)
        (encCertTriple enc) (encCertTriple enc)
        (fun z => (encCertTriple enc z).length) (fun z => (encCertTriple enc z).length) :=
      ComputableInOWithOutput.of_eq fun _ => rfl
    exact (hid.prod (ComputableInOWithOutput.const ([] : List Bool))).mono 2
      (fun _ => by omega) (fun _ => by omega)
  refine mem_SigmaTwoTIME_iff.mpr ⟨fun z => V (z, []), c,
    (hV.comp hnil_map).mono 2
      (fun _ => by
        dsimp only
        omega)
      (fun _ => by
        dsimp only
        omega),
    fun x L hL => ?_⟩
  have hnil : adv (enc x).length = [] :=
    List.length_eq_zero_iff.mp (Nat.le_zero.mp (hadv (enc x).length))
  simpa only [hnil] using hmem x L hL

/-- Helper: projecting either certificate block (`u` when `second = false`, `v` when
`second = true`) from `encCertTriple enc` in linear time and space. -/
private lemma computableInO_certTriple_blk (second : Bool) :
    ComputableInOWithOutput
      (fun y : α × (List Bool × List Bool) => if second then y.2.2 else y.2.1)
      (encCertTriple enc) encBits
      (fun y => (encCertTriple enc y).length) (fun y => (encCertTriple enc y).length) := by
  have hpair := ComputableInOWithOutput.snd enc (encProd encBits encBits)
  cases second
  · exact (ComputableInOWithOutput.fst encBits encBits).comp_linear hpair
  · exact (ComputableInOWithOutput.snd encBits encBits).comp_linear hpair

/-- Helper: taking the first `|blk|` bits of advice `w` from `((x, (u, v)), w)` on
`encAdviceCertTriple enc` in time and space linear in `|encCertTriple enc (x, (u, v))|` alone
(where `blk` is `u` when `second = false` and `v` when `second = true`). -/
private lemma computableInO_adviceCert_take (second : Bool) :
    ComputableInOWithOutput
      (fun z : (α × (List Bool × List Bool)) × List Bool =>
        z.2.take (if second then z.1.2.2 else z.1.2.1).length)
      (encAdviceCertTriple enc) encBits
      (fun z => (encCertTriple enc z.1).length) (fun z => (encCertTriple enc z.1).length) := by
  have hlen : ComputableInOWithOutput
      (fun y : α × (List Bool × List Bool) => (if second then y.2.2 else y.2.1).length)
      (encCertTriple enc) encUnary
      (fun y => (encCertTriple enc y).length) (fun y => (encCertTriple enc y).length) :=
    ComputableInOWithOutput.lengthUnary.comp_linear (computableInO_certTriple_blk second)
  exact (ComputableInOWithOutput.takeAfterFrame hlen).mono 2
    (fun _ => by omega) (fun _ => by omega)

/-- Helper: extracting `(delimit (enc x) ++ w.take blk.length, blk)` from `((x, (u, v)), w)` on
`encAdviceCertTriple enc` in time and space linear in `|encCertTriple enc (x, (u, v))|` alone. -/
private lemma computableInO_adviceCert_block (second : Bool) :
    ComputableInOWithOutput
      (fun z : (α × (List Bool × List Bool)) × List Bool =>
        let blk := if second then z.1.2.2 else z.1.2.1
        (delimit (enc z.1.1) ++ z.2.take blk.length, blk))
      (encAdviceCertTriple enc) (encProd encBits encBits)
      (fun z => (encCertTriple enc z.1).length) (fun z => (encCertTriple enc z.1).length) := by
  have hfst := ComputableInOWithOutput.fstAfterFrame (encCertTriple enc) encBits
  have hx := (ComputableInOWithOutput.fst enc (encProd encBits encBits)).comp_linear hfst
  have hblk := (computableInO_certTriple_blk (enc := enc) second).comp_linear hfst
  have hpair_bits : ComputableInOWithOutput
      (fun z : (α × (List Bool × List Bool)) × List Bool =>
        delimit (enc z.1.1) ++ z.2.take (if second then z.1.2.2 else z.1.2.1).length)
      (encAdviceCertTriple enc) encBits
      (fun z => (encCertTriple enc z.1).length) (fun z => (encCertTriple enc z.1).length) :=
    ((hx.prod (computableInO_adviceCert_take (enc := enc) second)).of_enc_eq
      (encOut := encBits) fun _ => rfl).mono 2 (fun _ => by omega) (fun _ => by omega)
  exact (hpair_bits.prod hblk).mono 2 (fun _ => by omega) (fun _ => by omega)

/-- Truncating advice `w` to `L = blk.length` does not change `ntm.checkChoices` on
`encAdvicePair enc ((x, w), blk)`. -/
private lemma checkChoices_advicePair_take {k : ℕ} {State : Type} [Finite State]
    (ntm : MultiTapeNTM k Bool State) (x : α) (w blk : List Bool) :
    ntm.checkChoices encBits (delimit (enc x) ++ w.take blk.length, blk) =
      ntm.checkChoices (encAdvicePair enc) ((x, w), blk) :=
  congrArg (fun l => decide (l = [true]))
    (ntm.choiceTable.runClosedCoins_append_take blk (delimit (enc x)) w)

private lemma mul_add_le_of_mul_sum {M c₁ c₂ n L : ℕ}
    (hL : M * (c₁ + c₂) * n + M * (c₁ + c₂) ≤ L) : M * (c₁ * n + c₂) ≤ L := by
  have h1 : M * (c₁ + c₂) * n = M * (c₁ * n) + M * (c₂ * n) := by ring
  have h2 : M * (c₁ + c₂) = M * c₁ + M * c₂ := by ring
  have h3 : M * (c₁ * n + c₂) = M * (c₁ * n) + M * c₂ := by ring
  omega

/-- **Nondeterministic time with advice lies in `Σ₂TIME` with the same advice**, unconditionally
for all `(t, a)` (without requiring `a ≤ t`). -/
theorem NTIMEWithAdvice_subset_SigmaTwoTIMEWithAdvice {t a : ℕ → ℕ} :
    NTIMEWithAdvice enc t a ⊆ SigmaTwoTIMEWithAdvice enc t a := by
  rintro A ⟨adv, hadv, c₁, c₂, B, ⟨k, State, hfin, ntm, hdec⟩, hmem⟩
  set M := Nat.card (Turing.Action k Bool State)
  have hchk := MultiTapePTM.computableInO_decide_runClosedCoins (enc := encBits) ntm.choiceTable
  refine ⟨adv, hadv,
    fun z => ntm.checkChoices encBits (delimit (enc z.1.1) ++ z.2.take z.1.2.1.length, z.1.2.1),
    M * (c₁ + c₂), hchk.comp_linear (computableInO_adviceCert_block (enc := enc) false),
    fun x L hL => ?_⟩
  rw [hmem x, hdec.mem_iff_exists_checkChoices (a := (x, adv (enc x).length)) (L := L)
    (mul_add_le_of_mul_sum hL)]
  refine exists_congr fun u => and_congr_right fun hu => ?_
  simp only [checkChoices_advicePair_take]
  exact ⟨fun h _ _ => h, fun h => h (List.replicate L false) List.length_replicate⟩

/-- **Co-nondeterministic time with advice lies in `Σ₂TIME` with the same advice**, unconditionally
for all `(t, a)`. -/
theorem compl_mem_SigmaTwoTIMEWithAdvice_of_mem_NTIMEWithAdvice {t a : ℕ → ℕ}
    (hA : A ∈ NTIMEWithAdvice enc t a) :
    Aᶜ ∈ SigmaTwoTIMEWithAdvice enc t a := by
  obtain ⟨adv, hadv, c₁, c₂, B, ⟨k, State, hfin, ntm, hdec⟩, hmem⟩ := hA
  set M := Nat.card (Turing.Action k Bool State)
  have hchk := MultiTapePTM.computableInO_decide_runClosedCoins (enc := encBits) ntm.choiceTable
  refine ⟨adv, hadv,
    fun z => !ntm.checkChoices encBits (delimit (enc z.1.1) ++ z.2.take z.1.2.2.length, z.1.2.2),
    M * (c₁ + c₂), (hchk.comp_linear (computableInO_adviceCert_block (enc := enc) true)).not',
    fun x L hL => ?_⟩
  rw [Set.mem_compl_iff, hmem x,
    hdec.mem_iff_exists_checkChoices (a := (x, adv (enc x).length)) (L := L)
      (mul_add_le_of_mul_sum hL)]
  simp only [checkChoices_advicePair_take, not_exists, not_and, Bool.not_eq_eq_eq_not,
    Bool.not_true]
  exact ⟨fun h => ⟨List.replicate L false, List.length_replicate,
      fun v hv => Bool.eq_false_iff.mpr (h v hv)⟩,
    fun ⟨_, _, h⟩ v hv => Bool.eq_false_iff.mp (h v hv)⟩

end Structural

/-! ### 4. Advice-preserving windowed speedup -/

section WindowedSpeedup

variable {α : Type} {enc : α ↪ List Bool}

/-- Helper: reassembling `((x, w.take u.length), (u, v))` on `encCertTriple (encAdvicePair enc)`
from `((x, (u, v)), w)` on `encAdviceCertTriple enc` in time and space linear in
`|(x, (u, v))|` alone. -/
private lemma computableInO_adviceCertTriple_cut :
    ComputableInOWithOutput
      (fun z : (α × (List Bool × List Bool)) × List Bool =>
        ((z.1.1, z.2.take z.1.2.1.length), z.1.2))
      (encAdviceCertTriple enc) (encCertTriple (encAdvicePair enc))
      (fun z => (encCertTriple enc z.1).length) (fun z => (encCertTriple enc z.1).length) := by
  have hfst := ComputableInOWithOutput.fstAfterFrame (encCertTriple enc) encBits
  have hx := (ComputableInOWithOutput.fst enc (encProd encBits encBits)).comp_linear hfst
  have huv := (ComputableInOWithOutput.snd enc (encProd encBits encBits)).comp_linear hfst
  exact ((hx.prod (computableInO_adviceCert_take (enc := enc) false)).prod huv).mono 3
    (fun _ => by omega) (fun _ => by omega)

/-- Translating the advice-aware split inequality into the per-instance bound required by
`exists_windowedSpeedup_verifier` on the bounded-advice subtype. -/
private lemma adviceSub_windowed_bound {t s a m B τ : ℕ → ℕ} {C : ℕ}
    (hC : ∀ n, a n +
      (m n + 1) * (min (s n) (t n) + min (n + a n).size (t n).size + 2) +
      (B n + 1) * ((B n).size + 1) ≤ C * τ n + C)
    (p : {p : α × List Bool // p.2.length ≤ a (enc p.1).length}) :
    (m (enc p.val.1).length + 1) *
      (min (s (enc p.val.1).length) (t (enc p.val.1).length) +
        min (encAdvicePair enc p.val).length.size (t (enc p.val.1).length).size + 2) +
      (B (enc p.val.1).length + 1) * ((B (enc p.val.1).length).size + 1) ≤
      (2 * C) * τ (enc p.val.1).length + (2 * C) := by
  rcases p with ⟨⟨x, w⟩, hw⟩
  dsimp only at hw
  set n := (enc x).length
  have hlen : (encAdvicePair enc (x, w)).length ≤ 2 * (n + a n) + 1 := by enc_len
  have hsz : (encAdvicePair enc (x, w)).length.size ≤ (n + a n).size + 1 :=
    (Nat.size_le_size hlen).trans (Nat.size_le.mpr (by
      rw [pow_succ']
      have := Nat.lt_size_self (n + a n)
      omega))
  have hmul := Nat.mul_le_mul_left (m n + 1)
    (show min (s n) (t n) + min (encAdvicePair enc (x, w)).length.size (t n).size + 2 ≤
        2 * (min (s n) (t n) + min (n + a n).size (t n).size + 2) by omega)
  nlinarith [hC n]

/-- **Advice-preserving windowed speedup with arbitrary block split `(m, B)`.** If `t n ≤ m n * B n`
and `a n + (m n + 1) · (min (s n) (t n) + min (log (n + a n)) (log (t n)) + 2) + (B n + 1) ·`
`(log (B n) + 1) = O(τ n)`, then `TISP(t, s) / a ⊆ Σ₂TIME(τ) / a`. The `a n` term ensures the
input-length-clocked verifier has time to read all `a n` bits of advice on a sequential tape; the
simulation preserves the **exact same advice family** `adv`. -/
theorem TISPWithAdvice_subset_SigmaTwoTIMEWithAdvice_of_split {t s a m B τ : ℕ → ℕ}
    (hsplit : ∀ n, t n ≤ m n * B n)
    (hτ : ∃ C, ∀ n, a n +
      (m n + 1) * (min (s n) (t n) + min (n + a n).size (t n).size + 2) +
      (B n + 1) * ((B n).size + 1) ≤ C * τ n + C) :
    TISPWithAdvice enc t s a ⊆ SigmaTwoTIMEWithAdvice enc τ a := by
  obtain ⟨C, hC⟩ := hτ
  intro A hA
  obtain ⟨adv, hadv, Bset, hB, hmem⟩ := mem_TISPWithAdvice_iff_computableInO.mp hA
  let β := {p : α × List Bool // p.2.length ≤ a (enc p.1).length}
  let encβ : β ↪ List Bool :=
    (Function.Embedding.subtype fun p : α × List Bool => p.2.length ≤ a (enc p.1).length).trans
      (encAdvicePair enc)
  let Bβ : Set β := Subtype.val ⁻¹' Bset
  have hBβ : ComputableInOWithOutput (indicator Bβ) encβ encBool
      (fun p => t (enc p.val.1).length) (fun p => s (enc p.val.1).length) :=
    (show indicator Bβ = indicator Bset ∘ Subtype.val from
      funext fun p => by by_cases hp : p.val ∈ Bset <;> simp [Bβ, indicator, hp]) ▸
    hB.of_encIn_eq Subtype.val fun _ => rfl
  obtain ⟨V, cv, hV, hVmem⟩ := exists_windowedSpeedup_verifier (enc := encβ) hBβ
    (fun p => hsplit (enc p.val.1).length) ⟨2 * C, adviceSub_windowed_bound hC⟩
  obtain ⟨g, hg, hgV⟩ := hV.exists_linear_words_eq_of_time_le 1
  refine ⟨adv, hadv,
    fun z => g (encCertTriple (encAdvicePair enc) ((z.1.1, z.2.take z.1.2.1.length), z.1.2)),
    max cv C, hg.comp_linear ((ComputableInOWithOutput.of_eq (encMid := encBits)
      fun _ => rfl).comp_linear computableInO_adviceCertTriple_cut), fun x L hL => ?_⟩
  have hcv : cv * τ (enc x).length + cv ≤ L := by nlinarith [le_max_left cv C]
  have haL : (adv (enc x).length).length ≤ L :=
    ((hadv _).trans ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (hC _)))).trans
      ((Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_right cv C)) (le_max_right cv C)).trans hL)
  let px : β := ⟨(x, adv (enc x).length), hadv (enc x).length⟩
  rw [hmem x, show ((x, adv (enc x).length) ∈ Bset) ↔ px ∈ Bβ from Iff.rfl, hVmem px L hcv]
  refine exists_congr fun u => and_congr_right fun hu => forall_congr' fun v =>
    forall_congr' fun _ => ?_
  dsimp only
  rw [hu, List.take_of_length_le haL]
  exact (hgV (px, (u, v)) (by omega)) ▸ Iff.rfl

/-- **Balanced advice-preserving windowed speedup:** balancing `m = ⌊√((t + 1) / W)⌋ + 1` blocks
of `B = ⌈t / m⌉` steps with checkpoint width `W = min s t + min (log (n + a)) (log t) + 2` gives
`TISP(t, s) / a ⊆ Σ₂TIME(a + (√((t + 1) · W) + 1) · (log t + 1)) / a`, preserving the exact
advice family `adv`. -/
theorem TISPWithAdvice_subset_SigmaTwoTIMEWithAdvice_windowed {t s a τ : ℕ → ℕ}
    (hτ : ∃ C, ∀ n, a n +
      (Nat.sqrt ((t n + 1) * (min (s n) (t n) + min (n + a n).size (t n).size + 2)) + 1) *
        ((t n).size + 1) ≤ C * τ n + C) :
    TISPWithAdvice enc t s a ⊆ SigmaTwoTIMEWithAdvice enc τ a := by
  obtain ⟨C, hC⟩ := hτ
  have hsplit (n : ℕ) := windowed_split_bound_of_balanced (m_in := n + a n) (hC n)
  exact TISPWithAdvice_subset_SigmaTwoTIMEWithAdvice_of_split
    (fun n => (hsplit n).1) ⟨16 * C, fun n => (hsplit n).2⟩

end WindowedSpeedup

/-! ### 5. Unary 1-bit advice universality and strict separation from uniform `TISP` -/

section OneBitSeparation

/-- **Unary 1-bit advice universality in linear time and constant space:** every length-dependent
bit language `{x : List Bool | x.length ∈ S}` lies in `TISP(n + 1, 1) / 1` (computed by a
0-work-tape machine that skips the delimited input in `2 |x| + 1` steps and emits the single advice
bit). -/
theorem length_preimage_mem_TISPWithAdvice (S : Set ℕ) :
    List.length ⁻¹' S ∈ TISPWithAdvice encBits (fun n => n + 1) (fun _ => 1) (fun _ => 1) := by
  classical
  refine ⟨fun n => [decide (n ∈ S)], fun _ => le_rfl, 2, 0, {p | p.2.headD false = true},
    decidableInTimeAndSpace_iff.mpr ⟨fun p => p.2.headD false,
      ⟨0, FirstBitAfterFrameState, inferInstance, firstBitAfterFrameTM, fun p =>
        let h := firstBitAfterFrameTM_computesInTimeAndSpace p.1 p.2
        ⟨h.1,
          fun (q : firstBitAfterFrameTM.ComputationPath (delimit p.1 ++ p.2)) hq =>
            h.2.1 q (by
              change 2 * (p.1.length + 1) + 0 ≤ q.time at hq
              omega),
          fun q => (h.2.2 q).trans (by omega)⟩⟩,
      fun _ => Iff.rfl⟩,
    fun x => by
      by_cases hx : x.length ∈ S <;> simp [Set.mem_preimage, hx]⟩

/-- Every problem in uniform `TISP enc t s` is decidable (`IsDecidable`). -/
private theorem isDecidable_of_mem_TISP {α : Type} {enc : α ↪ List Bool} {t s : ℕ → ℕ}
    {A : Set α} (hA : A ∈ TISP enc t s) : IsDecidable A enc := by
  obtain ⟨c, hc, -⟩ := mem_TISP_iff_computableInO.mp hA
  exact isDecidable_iff.mpr ⟨indicator A, hc.isComputable, fun _ => indicator_eq_true_iff.symm⟩

/-- **1-bit advice in linear time and `O(1)` space decides an undecidable language.** -/
theorem exists_mem_TISPWithAdvice_one_not_isDecidable :
    ∃ L ∈ TISPWithAdvice encBits (fun n => n + 1) (fun _ => 1) (fun _ => 1),
      ¬ IsDecidable L encBits := by
  obtain ⟨L, -, hnot, hlen⟩ := exists_mem_PWithAdvice_one_not_isDecidable
  have hpre : L = List.length ⁻¹' {n | List.replicate n false ∈ L} := by
    ext x
    exact hlen x (List.replicate x.length false) List.length_replicate.symm
  exact ⟨L, hpre ▸ length_preimage_mem_TISPWithAdvice _, hnot⟩

/-- **Strict separation from uniform `TISP`:** whenever `t` is at least linear (`n ≤ C * t n + C`)
and `1 ≤ a n`, uniform `TISP encBits t s` is strictly contained in `TISPWithAdvice encBits t s a`
(even for `s = 0`). -/
theorem TISP_ssubset_TISPWithAdvice {t s a : ℕ → ℕ} {C : ℕ}
    (ht : ∀ n, n ≤ C * t n + C) (ha : ∀ n, 1 ≤ a n) :
    TISP encBits t s ⊂ TISPWithAdvice encBits t s a := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨TISP_subset_TISPWithAdvice, fun heq => ?_⟩
  obtain ⟨L, hL, hnot⟩ := exists_mem_TISPWithAdvice_one_not_isDecidable
  have hL' : L ∈ TISPWithAdvice encBits t s a :=
    TISPWithAdvice_mono_of_le_mul_add (C := C + 1)
      (fun n => by
        have := ht n
        nlinarith)
      (fun _ => by omega) ha hL
  rw [← heq] at hL'
  exact hnot (isDecidable_of_mem_TISP hL')

end OneBitSeparation

/-! ### 6. Concrete non-vacuity and boundary witnesses -/

/-- Non-vacuity: the even-length bit language belongs to `TISPWithAdvice(n + 1, 1, 1)` via 1-bit
advice. -/
private example : {x : List Bool | Even x.length} ∈
    TISPWithAdvice encBits (fun n => n + 1) (fun _ => 1) (fun _ => 1) :=
  length_preimage_mem_TISPWithAdvice {n | Even n}

/-- Non-vacuity: reading the head bit of a framed Boolean list embeds from uniform `TISP` into
`TISPWithAdvice` with zero advice. -/
private example : {x : List Bool | x.headD false = true} ∈
    TISPWithAdvice (encList encBool) (fun n => n + 1) (fun n => n + 1) (fun _ => 0) := by
  have hT : {x : List Bool | x.headD false = true} ∈
      TISP (encList encBool) (fun n => n + 1) (fun n => n + 1) :=
    setOf_mem_TISP_of_computableInO (ComputableInOWithOutput.headD' (enc := encBool) false)
      (fun _ => Nat.le_succ _) (fun _ => Nat.le_succ _)
  exact TISP_subset_TISPWithAdvice hT

/-- Concrete regime witness for `TISPWithAdvice_subset_SigmaTwoTIMEWithAdvice_of_split`:
`TISP((n + 1)⁴, n + 1) / (n + 1) ⊆ Σ₂TIME((n + 1)³) / (n + 1)` with block split
`m n = (n + 1)²`, `B n = (n + 1)²`. -/
private example :
    TISPWithAdvice encBits (fun n => (n + 1) ^ 4) (fun n => n + 1) (fun n => n + 1) ⊆
      SigmaTwoTIMEWithAdvice encBits (fun n => (n + 1) ^ 3) (fun n => n + 1) := by
  refine TISPWithAdvice_subset_SigmaTwoTIMEWithAdvice_of_split
    (m := fun n => (n + 1) ^ 2) (B := fun n => (n + 1) ^ 2)
    (fun n => by
      ring_nf
      exact le_rfl)
    ⟨100, fun n => ?_⟩
  have hsz2 : ((n + 1) ^ 2).size ≤ 2 * (n + 1) := by
    rw [Nat.size_le]
    induction n with
    | zero => decide
    | succ k ih =>
      rw [show 2 * (k + 1 + 1) = 2 * (k + 1) + 2 by omega, pow_add]
      nlinarith
  have hsz1 : (n + (n + 1)).size ≤ 2 * (n + 1) :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
  have hmin : min (n + 1) ((n + 1) ^ 4) ≤ n + 1 := min_le_left _ _
  have hmin2 : min (n + (n + 1)).size ((n + 1) ^ 4).size ≤ 2 * (n + 1) :=
    (min_le_left _ _).trans hsz1
  have hm : (n + 1) ^ 2 + 1 ≤ 2 * (n + 1) ^ 2 := by nlinarith
  nlinarith

/-- Boundary witness for strict separation: uniform linear-time `O(1)`-space `TISP` is strictly
contained in 1-bit advice `TISP(n + 1, 1) / 1`. -/
private example :
    TISP encBits (fun n => n + 1) (fun _ => 1) ⊂
      TISPWithAdvice encBits (fun n => n + 1) (fun _ => 1) (fun _ => 1) :=
  TISP_ssubset_TISPWithAdvice (C := 1) (fun _ => by omega) (fun _ => le_rfl)

end Cslib.Complexity
