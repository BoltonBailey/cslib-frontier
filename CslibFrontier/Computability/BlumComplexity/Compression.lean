/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BlumComplexity.Honesty
import CslibFrontier.Computability.BlumComplexity.Gap
import CslibFrontier.Computability.BlumComplexity.Hierarchy
import CslibFrontier.Computability.BlumComplexity.RecursiveRelatedness
import CslibFrontier.Foundations.Computability.PartialSups

/-!
# Blum's compression theorem

If `t` is the running time of a program, then a slightly larger bound `n ↦ h n (t n)` admits
strictly more functions, and one computable `h` works for all programs [Blum, *A machine-independent
theory of the complexity of recursive functions*][Blum1967]. In the notation of
`CslibFrontier.Computability.BlumComplexity.Basic`, `C_{Φ_i} ⊂ C_{n ↦ h n (Φ_i n)}` for every
program `i` that computes a total function.

The bound has to be a running time. For the values of an arbitrary computable function `t` in place
of `Φ_i`, no computable `h` works, by Borodin's gap theorem
(`CslibFrontier.Computability.BlumComplexity.Gap`). Between the two cases, `h` exists for all
`g`-honest bounds, for each computable `g`.

## Proof

`BlumMeasure.exists_computable_arbitrarilyComplex` computes from a program for a total function `t`
a program for a `0`/`1`-valued function `f` that costs more than `t` almost everywhere, whatever
program is used for `f`. Apply it to a program `s i` that computes the cost `Φ_i` of `i`. The
resulting program `q (s i)` halts exactly where `i` does, for partial `i` too. So its cost, as a
function of `i`, is again a complexity measure, and by recursive relatedness
(`BlumMeasure.recursively_related_of_encode_le`) one computable `h` bounds it by `h n (Φ_i n)` for
all `n ≥ encode i`.

## Conventions

A program `i` computes a total function exactly when its cost is defined on every input (Blum's
first axiom). The theorems therefore quantify over programs `i` and functions `t` with
`t n ∈ Φ.cost i n` for every `n`: this says that `φ_i` is total and that `t` is `Φ_i`. Complexity
classes bound the cost almost everywhere. The number and exact wording of the theorem in
[Blum1967] have not been checked.

## Main results

* `Cslib.BlumComplexity.BlumMeasure.compression_theorem_ae`: **the compression theorem** with an
  almost-everywhere lower bound, and with the program for `f` computed from `i`.
* `Cslib.BlumComplexity.BlumMeasure.compression_theorem`: **the compression theorem** for
  complexity classes, `C_{Φ_i} ⊂ C_{n ↦ h n (Φ_i n)}`.
* `Cslib.BlumComplexity.BlumMeasure.compression_theorem_of_isHonest`: the same for all `g`-honest
  bounds.
* `Cslib.BlumComplexity.BlumMeasure.not_exists_compression_of_computable`: there is no such `h` for
  all computable bounds.

## References

* [M. Blum, *A machine-independent theory of the complexity of recursive functions*][Blum1967]
* [A. Borodin, *Computational complexity and the existence of complexity gaps*][Borodin1972]
-/

public section

namespace Cslib.BlumComplexity.BlumMeasure

open Encodable Filter
open Nat.Partrec (Code)
open Cslib.ForMathlib (computable_partialSups)
open Cslib.ForMathlib.Nat.Partrec.Code (exists_computable_eval_eq)

variable (Φ : BlumMeasure)

/-- If `q` is a computable map on programs and `q i` halts exactly where `i` does, then the cost of
`q i` is bounded by a computable function of the input and the cost of `i`. -/
private theorem exists_cost_le_of_dom_iff {q : Code → Code} (hq : Computable q)
    (hdom : ∀ i n, ((q i).eval n).Dom ↔ (i.eval n).Dom) :
    ∃ h : ℕ → ℕ → ℕ, Computable₂ h ∧ (∀ n y, y ≤ h n y) ∧
      ∀ i : Code, ∀ n, encode i ≤ n → ∀ k ∈ Φ.cost i n, ∀ m ∈ Φ.cost (q i) n, m ≤ h n k := by
  -- The cost of `q i`, as a function of `i`, is itself a complexity measure.
  let Ψ : BlumMeasure :=
    { cost := fun i => Φ.cost (q i)
      dom_cost_iff := fun i n => (Φ.dom_cost_iff (q i) n).trans (hdom i n)
      computablePred_mem_cost := Φ.computablePred_mem_cost_comp
        (hq.comp (Computable.fst.comp Computable.fst)) (Computable.snd.comp Computable.fst)
        Computable.snd }
  obtain ⟨r, hr, hrel⟩ := recursively_related_of_encode_le Φ Ψ
  exact ⟨fun n y => max y (r n y), (Primrec.nat_max.to_comp.comp Computable.snd hr).to₂,
    fun n y => le_max_left _ _,
    fun i n hn k hk m hm => (hrel i n hn k hk m hm).1.trans (le_max_right _ _)⟩

/-- **The compression theorem** [Blum1967], with an almost-everywhere lower bound. There are a
computable map `q` on programs and one computable `h` such that, for every program `i` with total
running time `t`, the program `q i` computes a function `f` with values in `{0, 1}` which costs more
than `t` almost everywhere under every program for `f`, but at most `h n (t n)` almost everywhere
under `q i`. -/
theorem compression_theorem_ae :
    ∃ (q : Code → Code) (h : ℕ → ℕ → ℕ), Computable q ∧ Computable₂ h ∧ (∀ n y, y ≤ h n y) ∧
      ∀ (i : Code) (t : ℕ → ℕ), (∀ n, t n ∈ Φ.cost i n) →
        ∃ f : ℕ → ℕ, (∀ n, f n ∈ (q i).eval n) ∧ (∀ n, f n ≤ 1) ∧
          (∀ c : Code, (∀ n, f n ∈ c.eval n) → ∀ᶠ n in atTop, ∀ m ∈ Φ.cost c n, t n < m) ∧
          ∀ᶠ n in atTop, ∀ m ∈ Φ.cost (q i) n, m ≤ h n (t n) := by
  obtain ⟨q, hq, hdom, hdiag⟩ := Φ.exists_computable_arbitrarilyComplex
  -- `s i` computes the cost of `i`.
  obtain ⟨s, hsc, hs⟩ := exists_computable_eval_eq Φ.partrec_cost
  obtain ⟨h, hh, hle, hbound⟩ := Φ.exists_cost_le_of_dom_iff (hq.comp hsc) fun i n => by
    rw [hdom, hs, Φ.dom_cost_iff]
  refine ⟨fun i => q (s i), h, hq.comp hsc, hh, hle, fun i t ht => ?_⟩
  obtain ⟨f, hf, hf1, hlow⟩ := hdiag (s i) t fun n => hs i n ▸ ht n
  refine ⟨f, hf, hf1, hlow, ?_⟩
  filter_upwards [eventually_ge_atTop (encode i)] with n hn using hbound i n hn (t n) (ht n)

/-- **The compression theorem** [Blum1967] for complexity classes. There is one computable `h` with
`C_{Φ_i} ⊂ C_{n ↦ h n (Φ_i n)}` for every program `i` that computes a total function; `t` is the
running time `Φ_i`. -/
theorem compression_theorem :
    ∃ h : ℕ → ℕ → ℕ, Computable₂ h ∧
      ∀ (i : Code) (t : ℕ → ℕ), (∀ n, t n ∈ Φ.cost i n) →
        Φ.complexityClass t ⊂ Φ.complexityClass fun n => h n (t n) := by
  obtain ⟨q, h, -, hh, hle, H⟩ := Φ.compression_theorem_ae
  refine ⟨h, hh, fun i t ht => ?_⟩
  obtain ⟨f, hf, -, hlow, hup⟩ := H i t ht
  exact (Set.ssubset_iff_of_subset (complexityClass_mono
    (Eventually.of_forall fun n => hle n (t n)))).2
    ⟨f, mem_complexityClass.2 ⟨q i, hf, hup⟩, notMem_complexityClass_of_forall_lt hlow⟩

/-- **Compression for honest bounds.** For every computable `g` there is one computable `h` with
`C_t ⊂ C_{n ↦ h n (t n)}` for every `g`-honest `t`. This variant is derived here and is not
attributed to a source. -/
theorem compression_theorem_of_isHonest {g : ℕ → ℕ → ℕ} (hg : Computable₂ g) :
    ∃ h : ℕ → ℕ → ℕ, Computable₂ h ∧ ∀ t : ℕ → ℕ, Φ.IsHonest g t →
      Φ.complexityClass t ⊂ Φ.complexityClass fun n => h n (t n) := by
  obtain ⟨q, hq, hdom, hdiag⟩ := Φ.exists_computable_arbitrarilyComplex
  obtain ⟨h, hh, -, hbound⟩ := Φ.exists_cost_le_of_dom_iff hq hdom
  refine ⟨fun n y => max y (partialSups (h n) (g n y)), (Primrec.nat_max.to_comp.comp
    Computable.snd ((computable_partialSups hh).comp Computable.fst hg)).to₂, fun t ht => ?_⟩
  obtain ⟨i, hi, hcost⟩ := isHonest_iff.1 ht
  obtain ⟨f, hf, -, hlow⟩ := hdiag i t hi
  refine (Set.ssubset_iff_of_subset (complexityClass_mono
    (Eventually.of_forall fun n => le_max_left _ _))).2
    ⟨f, mem_complexityClass.2 ⟨q i, hf, ?_⟩, notMem_complexityClass_of_forall_lt hlow⟩
  filter_upwards [hcost, eventually_ge_atTop (encode i)] with n hn hin m hm
  obtain ⟨k, hk⟩ := Part.dom_iff_mem.1 (Φ.dom_cost_of_total hi n)
  exact (hbound i n hin k hk m hm).trans
    ((le_partialSups_of_le (h n) (hn k hk)).trans (le_max_right _ _))

/-- Compression fails for the values of arbitrary computable bounds, by the gap theorem
[Borodin1972]: no computable `h` has `C_t ⊂ C_{n ↦ h n (t n)}` for every computable `t`. -/
theorem not_exists_compression_of_computable :
    ¬∃ h : ℕ → ℕ → ℕ, Computable₂ h ∧ ∀ t : ℕ → ℕ, Computable t →
      Φ.complexityClass t ⊂ Φ.complexityClass fun n => h n (t n) := by
  rintro ⟨h, hh, H⟩
  obtain ⟨t, ht, -, -, heq⟩ := Φ.gap_theorem₂ (g := fun n y => max y (h n y))
    (Primrec.nat_max.to_comp.comp Computable.snd hh).to₂ (fun n y => le_max_left _ _)
    (Computable.const 0)
  exact (H t ht).not_subset (heq ▸ complexityClass_mono
    (Eventually.of_forall fun n => le_max_right _ _))

end Cslib.BlumComplexity.BlumMeasure
