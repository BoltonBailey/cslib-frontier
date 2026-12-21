/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.LWE.SearchToDecision
public import CslibFrontier.Crypto.Computational.RLWE.CRT
public import CslibFrontier.Crypto.Computational.RLWE.RankOne
public import CslibFrontier.Languages.Probabilistic.SampleEach
public import Mathlib.Analysis.SpecialFunctions.Exp

import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Power-of-Two Ring-LWE Search-to-Decision Reduction (LPR '10 / '13)

**Intermediate step** toward `[LyubashevskyPeikertRegev2010]` / `[LyubashevskyPeikertRegev2013]`
(tracked under #13743 and #5293): formalizes the idealized concrete `PMF` / `ProbComp`
search-to-decision reduction for power-of-two cyclotomic Ring-LWE over
`R_q = Negacyclic (ZMod q) (2 ^ m)` at prime splitting moduli `q ≡ 1 (mod 2 * 2^m)`:

1. **Galois noise invariance** (`IsGaloisInvariant`, `iidPolyLaw`,
   `isGaloisInvariant_of_iid_symm`): any i.i.d. sign-symmetric coordinatewise error distribution
   over `Negacyclic (ZMod q) (2 ^ m)` is invariant under every odd Galois automorphism `τ_k`,
   directly from the signed permutation formula `coeffs_galoisAutomorph`.
2. **LPR '10 hybrid chain and single-slot shift** (`rlweSampleLaw`, `rlweSampleLaw_eq_shiftCtLaw`,
   `rlweHybridLaw`, `rlweHybridLaw_zero`, `rlweHybridLaw_last`, `rlweSlotShiftDet`,
   `rlweSlotShift`, `slot_shift_real_and_hybrid`, `rlweSampleLaw_map_aut`,
   `rlweSampleLaw_map_rerandomize`):
   `rlweHybridLaw ζ hprim s χ i` replaces CRT slots `j < i` of `b = a * s + e` by uniform
   `ZMod q` values (`i = 0` is real RLWE, `i = 2^m` is `uniformCiphertext`), and shifting
   `⟨a, b⟩ ↦ ⟨a + r_i, b + g • r_i + u_{<i}⟩` maps `RLWE(s)` to exact hybrid `i` when
   `g = (negacyclicCRTEquiv ζ hprim s) i` and exact hybrid `i + 1` otherwise.
3. **Module-LWE bridge, hybrid gap, and concrete solver** (`rlweDecisionAdvantage`,
   `rlweDecisionAdvantage_eq_moduleLWE`, `exists_rlweHybrid_gap`, `rlweS2DTrial`,
   `rlweBatchLaw_bind_trial`, `rlweS2DSolver_ne_le`, `rlwe_searchToDecision_concrete`,
   `rlwe_searchToDecision_uniform_concrete`): `rlweDecisionAdvantage` coincides identically with
   rank-1 `ModuleLWE.advantage`, and any `n_samp`-sample RLWE distinguisher `D` with advantage
   `ε ≥ 0` for a Galois-invariant noise law `χ` yields non-uniform existential `(i₀, flip)` whose
   solver `rlweS2DSolver` uses `2^m * q * N * n_samp` samples from `RLWE(s)` and recovers every
   secret `s` with failure probability at most `2 * 2^m * q * Real.exp (-N * (ε / 2^m) ^ 2 / 2)`.

## Scope

This module proves only the **idealized concrete `PMF` / `ProbComp` search-to-decision step** over
`Ciphertext (2 ^ m) q` (a step toward `[LyubashevskyPeikertRegev2010]` /
`[LyubashevskyPeikertRegev2013]`, leaving the full asymptotic / general-cyclotomic endpoint open,
tracked under #13743 and #5293). In particular, `rlwe_searchToDecision_concrete` and
`rlwe_searchToDecision_uniform_concrete` stop at non-uniform post-adversary `∃ (i₀, flip)`
advice; `CslibFrontier.Crypto.Computational.RLWE.SearchToDecision.Efficient` lifts this concrete
reduction onto word-encoded `ProbComp` adversaries with uniform strict-PPT certificates and
eliminates `(i₀, flip)` advice (#13743). Background provenance is
metadata-only (primary PDFs were not opened locally, so internal section and theorem locators are
not claimed), and no `register_result` entries are added.

## Main definitions

* `Cslib.Crypto.RLWE.IsGaloisInvariant`, `Cslib.Crypto.RLWE.iidPolyLaw`: Galois invariance of a
  noise law and i.i.d. coordinatewise noise distributions.
* `Cslib.Crypto.RLWE.rlweSampleLaw`, `Cslib.Crypto.RLWE.rlweHybridLaw`,
  `Cslib.Crypto.RLWE.rlweSlotShiftDet`, `Cslib.Crypto.RLWE.rlweSlotShift`,
  `Cslib.Crypto.RLWE.rlweRerandomize`: RLWE sample law over `Ciphertext d q`, LPR hybrid
  distributions across CRT slots, single-slot shifts, and secret re-randomization.
* `Cslib.Crypto.RLWE.rlweBatchLaw`, `Cslib.Crypto.RLWE.rlweRealBatchLaw`,
  `Cslib.Crypto.RLWE.rlweUniformBatchLaw`, `Cslib.Crypto.RLWE.rlweHybridBatchLaw`,
  `Cslib.Crypto.RLWE.rlweDecisionAdvantage`, `Cslib.Crypto.RLWE.rlweBatchEquivModuleLWE`,
  `Cslib.Crypto.RLWE.orientDistinguisher`: `n_samp`-sample batch laws, distinguishing advantage, and
  rank-1 Module-LWE equivalence.
* `Cslib.Crypto.RLWE.rlweS2DTrial`, `Cslib.Crypto.RLWE.rlweS2DSamples`,
  `Cslib.Crypto.RLWE.rlweBlockEquiv`, `Cslib.Crypto.RLWE.findGaloisK`,
  `Cslib.Crypto.RLWE.maxCountGuess`, `Cslib.Crypto.RLWE.rlweS2DSolver`: exposed
  Galois-transported trial combinator (`#13743`), sample budget `d * q * N * n_samp`, canonical
  block indexing equivalence, deterministic Galois-exponent and argmax selectors, and the concrete
  idealized `ProbComp` solver specified by `eval_rlweS2DSolver` and `rlweS2DSolver_ne_le`.

## Main results

* `Cslib.Crypto.RLWE.isGaloisInvariant_of_iid_symm`: i.i.d. sign-symmetric coordinatewise noise is
  Galois-invariant.
* `Cslib.Crypto.RLWE.rlweHybridLaw_zero`, `Cslib.Crypto.RLWE.rlweHybridLaw_last`,
  `Cslib.Crypto.RLWE.rlweHybridBatchLaw_zero`, `Cslib.Crypto.RLWE.rlweHybridBatchLaw_last`:
  CRT hybrid chain endpoints (`rlweSampleLaw` and `uniformCiphertext`).
* `Cslib.Crypto.RLWE.slot_shift_real_and_hybrid`: exact LPR single-slot shift identity between
  hybrids `i` and `i + 1`.
* `Cslib.Crypto.RLWE.rlweSampleLaw_map_aut`, `Cslib.Crypto.RLWE.rlweSampleLaw_map_rerandomize`:
  Galois transport via `Ciphertext.mapAut` and secret re-randomization on RLWE samples.
* `Cslib.Crypto.RLWE.rlweDecisionAdvantage_eq_moduleLWE`: exact equality with rank-1
  `ModuleLWE.advantage`.
* `Cslib.Crypto.RLWE.exists_rlweHybrid_gap`, `Cslib.Crypto.RLWE.rlweBatchLaw_bind_trial`,
  `Cslib.Crypto.RLWE.rlweBlockEquiv_val`, `Cslib.Crypto.RLWE.findGaloisK_spec`,
  `Cslib.Crypto.RLWE.maxCountGuess_lt`, `Cslib.Crypto.RLWE.maxCountGuess_eq_of_strict_max`,
  `Cslib.Crypto.RLWE.eval_rlweS2DSolver`, `Cslib.Crypto.RLWE.rlweS2DSolver_ne_le`: hybrid-gap
  existence, per-trial law equivalence, deterministic solver decomposition, and direct concrete
  solver recovery bound.
* `Cslib.Crypto.RLWE.rlwe_searchToDecision_concrete`,
  `Cslib.Crypto.RLWE.rlwe_searchToDecision_uniform_concrete`: intermediate idealized concrete
  worst-case-secret and uniform-secret search-to-decision recovery steps (#13743).

## References

Background references (metadata verified; primary PDFs were not inspected locally):

* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2010], EUROCRYPT 2010.
* [V. Lyubashevsky, C. Peikert, and O. Regev, *On Ideal Lattices and Learning with Errors over
  Rings*][LyubashevskyPeikertRegev2013], Journal of the ACM 60(6), 2013.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Cslib.Probability
open scoped NNReal ENNReal

/-! ### Galois Noise Invariance -/

/-- A noise distribution `χ` on `Negacyclic (ZMod q) (2 ^ m)` is **Galois-invariant** if it is
preserved under every odd Galois automorphism `τ_k`. -/
@[expose] def IsGaloisInvariant {m q : ℕ} (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) : Prop :=
  ∀ k (hk : Odd k), χ.map (galoisAutomorph k hk) = χ

/-- The i.i.d. coordinatewise polynomial distribution on `Negacyclic (ZMod q) (2 ^ m)` drawing
each coefficient independently from `μ : PMF (ZMod q)`. -/
@[expose] noncomputable def iidPolyLaw (m : ℕ) {q : ℕ} [NeZero q] (μ : PMF (ZMod q)) :
    PMF (Negacyclic (ZMod q) (2 ^ m)) :=
  (PMF.pi fun _ : Fin (2 ^ m) => μ).map Negacyclic.ofCoeffs

private theorem pmf_map_sign_eq_self {q : ℕ} (μ : PMF (ZMod q))
    (hμ : ∀ x : ZMod q, μ (-x) = μ x) (n : ℕ) :
    μ.map (fun x : ZMod q => (-1 : ZMod q) ^ n * x) = μ := by
  rcases Nat.even_or_odd n with he | ho
  · simp only [he.neg_one_pow, one_mul]
    exact PMF.map_id μ
  · simp only [ho.neg_one_pow, neg_one_mul]
    ext x
    exact (PMF.map_equiv_apply μ (Equiv.neg (ZMod q)) x).trans (hμ x)

private noncomputable def coordMulPerm (m k : ℕ) (hk : Odd k) : Fin (2 ^ m) ≃ Fin (2 ^ m) :=
  let hpos : 0 < 2 ^ m := Nat.two_pow_pos m
  let hcop : Nat.Coprime k (2 ^ m) := (Nat.coprime_two_right.mpr hk).pow_right m
  let f : Fin (2 ^ m) → Fin (2 ^ m) := fun j => ⟨(j.val * k) % (2 ^ m), Nat.mod_lt _ hpos⟩
  have hinj : Function.Injective f := fun j₁ j₂ h => by
    have hj := Nat.ModEq.cancel_right_of_coprime hcop.symm (Fin.mk.inj h)
    exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt j₁.isLt, Nat.mod_eq_of_lt j₂.isLt] at hj)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)

/-- **Galois invariance of i.i.d. sign-symmetric noise**: any i.i.d. coordinatewise error
distribution with `μ (-x) = μ x` satisfies `IsGaloisInvariant`, directly from
`coeffs_galoisAutomorph` being a signed coordinate permutation. -/
theorem isGaloisInvariant_of_iid_symm {m q : ℕ} [NeZero q] (μ : PMF (ZMod q))
    (hμ : ∀ x : ZMod q, μ (-x) = μ x) : IsGaloisInvariant (iidPolyLaw m μ) := by
  intro k hk
  let π := coordMulPerm m k hk
  let signFn : (Fin (2 ^ m) → ZMod q) → (Fin (2 ^ m) → ZMod q) :=
    fun v j => (-1 : ZMod q) ^ (j.val * k / 2 ^ m) * v j
  have hcomp : galoisAutomorph (R := ZMod q) (d := 2 ^ m) k hk ∘ Negacyclic.ofCoeffs =
      Negacyclic.ofCoeffs ∘ (fun w i => w (π.symm i)) ∘ signFn := by
    funext v
    ext i
    have hmk : (⟨((π.symm i).val * k) % (2 ^ m),
        Nat.mod_lt _ (Nat.two_pow_pos m)⟩ : Fin (2 ^ m)) = i := π.apply_symm_apply i
    simpa only [Function.comp_apply, Negacyclic.coeffs_ofCoeffs, signFn, hmk] using
      coeffs_galoisAutomorph hk ((Nat.coprime_two_right.mpr hk).pow_right m)
        (Negacyclic.ofCoeffs v) (π.symm i)
  rw [iidPolyLaw, PMF.map_comp, hcomp, ← PMF.map_comp, ← PMF.map_comp,
    show (PMF.pi fun _ : Fin (2 ^ m) => μ).map signFn = PMF.pi fun _ => μ by
      rw [← PMF.pi_map]
      exact congrArg PMF.pi (funext fun _ => pmf_map_sign_eq_self μ hμ _),
    PMF.pi_map_comp_equiv μ π.symm]

/-! ### RLWE Sample Law, Hybrid Chain, and Single-Slot Shift -/

/-- Single RLWE sample law for secret `s` and noise distribution `χ`: draw uniform `a` and noise
`e ← χ`, and output `⟨a, a * s + e⟩ : Ciphertext d q`. -/
@[expose] noncomputable def rlweSampleLaw {d q : ℕ} [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d) : PMF (Ciphertext d q) := do
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) d)
  let e ← χ
  return ⟨a, a * s + e⟩

/-- `rlweSampleLaw χ s` agrees with `shiftCtLaw (PMF.pure s) χ 0` from `RLWE.RankOne`. -/
theorem rlweSampleLaw_eq_shiftCtLaw {d q : ℕ} [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d) :
    rlweSampleLaw χ s = shiftCtLaw (PMF.pure s) χ 0 := by
  simp [rlweSampleLaw, shiftCtLaw]

/-- Zero out CRT slots `≥ i`, keeping slots `< i` of `u`. -/
private def maskSlotsLT {d q : ℕ} (i : Fin (d + 1)) (u : Fin d → ZMod q) : Fin d → ZMod q :=
  fun j => if j.val < i.val then u j else 0

/-- **LPR '10 Hybrid RLWE distribution** `rlweHybridLaw ζ hprim s χ i` (`i : Fin (2^m + 1)`):
draws `(a, e)` from `Uniform × χ` and replaces CRT slots `j < i` of `b = a * s + e` with
independent uniform `ZMod q` values. -/
@[expose] noncomputable def rlweHybridLaw {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (χ : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (i : Fin (2 ^ m + 1)) : PMF (Ciphertext (2 ^ m) q) := do
  let a ← PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))
  let e ← χ
  let u ← PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)
  let Φ := negacyclicCRTEquiv ζ hprim
  return ⟨a, Φ.symm (fun j => if j.val < i.val then u j else Φ (a * s + e) j)⟩

/-- Hybrid `0` is the exact real RLWE sample distribution `rlweSampleLaw χ s`. -/
theorem rlweHybridLaw_zero {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) :
    rlweHybridLaw ζ hprim s χ 0 = rlweSampleLaw χ s := by
  simp only [rlweHybridLaw, rlweSampleLaw, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte,
    RingEquiv.symm_apply_apply, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_const]

/-- Hybrid `d = 2 ^ m` is the exact uniform distribution `uniformCiphertext (2 ^ m) q`. -/
theorem rlweHybridLaw_last {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) :
    rlweHybridLaw ζ hprim s χ (Fin.last (2 ^ m)) = uniformCiphertext (2 ^ m) q := by
  simp only [rlweHybridLaw, uniformCiphertext, Fin.val_last, Fin.is_lt, ↓reduceIte,
    PMF.map, Function.comp_def, ← PMF.uniformOfFintype_prod, pmf_norm, PMF.bind_const]
  refine congrArg _ (funext fun a => ?_)
  relabel_uniform (negacyclicCRTEquiv ζ hprim).symm.toEquiv with b

/-- Additive mask form of `rlweHybridLaw`: replacing slots `< i` by uniform values has the exact
same law as adding an independent uniform mask supported on slots `< i`. -/
private theorem rlweHybridLaw_eq_add_mask {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (χ : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (i : Fin (2 ^ m + 1)) :
    rlweHybridLaw ζ hprim s χ i =
      (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun a =>
        χ.bind fun e =>
          (PMF.uniformOfFintype (Fin (2 ^ m) → ZMod q)).bind fun u =>
            PMF.pure ⟨a, a * s + e + (negacyclicCRTEquiv ζ hprim).symm (maskSlotsLT i u)⟩ := by
  simp only [rlweHybridLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine congrArg _ (funext fun a => congrArg _ (funext fun e => ?_))
  let shiftU := Equiv.piCongrRight fun j : Fin (2 ^ m) =>
    if j.val < i.val then Equiv.addLeft (negacyclicCRTEquiv ζ hprim (a * s + e) j)
    else Equiv.refl _
  relabel_uniform ← shiftU with u
  refine congrArg (fun b : Negacyclic (ZMod q) (2 ^ m) =>
    PMF.pure (⟨a, b⟩ : Ciphertext (2 ^ m) q)) ((negacyclicCRTEquiv ζ hprim).injective ?_)
  rw [RingEquiv.apply_symm_apply, map_add (negacyclicCRTEquiv ζ hprim) (a * s + e),
    RingEquiv.apply_symm_apply]
  funext j
  simp only [shiftU, Equiv.piCongrRight_apply, Pi.add_apply, maskSlotsLT]
  split_ifs with h <;> simp [h]

/-- Deterministic LPR '10 single-slot shift `⟨a, b⟩ ↦ ⟨a + r_i, b + g • r_i + u_{<i}⟩`,
where `r_i` is `r` on CRT slot `i` and `0` elsewhere, and `u_{<i}` is supported on CRT slots
`< i`. -/
@[expose] def rlweSlotShiftDet {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (i : Fin (2 ^ m)) (g : ZMod q) (r : ZMod q) (u : Fin (2 ^ m) → ZMod q)
    (ct : Ciphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let Φ := negacyclicCRTEquiv ζ hprim
  let r_i := Φ.symm (Pi.single i r)
  ⟨ct.mask + r_i, ct.body + g • r_i + Φ.symm (fun j => if j.val < i.castSucc.val then u j else 0)⟩

/-- Randomized LPR '10 single-slot shift sampling fresh uniform `r : ZMod q` and `u`. -/
@[expose] noncomputable def rlweSlotShift {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (i : Fin (2 ^ m)) (g : ZMod q) (ct : Ciphertext (2 ^ m) q) :
    ProbComp (Ciphertext (2 ^ m) q) := do
  let r ← ProbComp.uniform (ZMod q)
  let u ← ProbComp.uniform (Fin (2 ^ m) → ZMod q)
  return rlweSlotShiftDet ζ hprim i g r u ct

private theorem rlweSlotShiftDet_apply {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s a e : Negacyclic (ZMod q) (2 ^ m)) (i : Fin (2 ^ m))
    (g r : ZMod q) (u : Fin (2 ^ m) → ZMod q) :
    let Φ := negacyclicCRTEquiv ζ hprim
    let r_i := Φ.symm (Pi.single i r)
    rlweSlotShiftDet ζ hprim i g r u ⟨a, a * s + e⟩ =
      ⟨a + r_i,
        (a + r_i) * s + e + Φ.symm (Pi.single i ((g - Φ s i) * r) + maskSlotsLT i.castSucc u)⟩ := by
  refine Ciphertext.ext rfl ((negacyclicCRTEquiv ζ hprim).injective ?_)
  simp only [rlweSlotShiftDet, map_add, map_mul, negacyclicCRTEquiv_smul,
    RingEquiv.apply_symm_apply]
  funext j
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, maskSlotsLT]
  by_cases hj : j = i
  · subst hj
    simp only [↓reduceIte]
    ring
  · simp only [hj, ↓reduceIte]
    ring

private theorem single_add_maskSlotsLT_eq_update {d q : ℕ} (i : Fin d) (c : ZMod q)
    (u : Fin d → ZMod q) :
    Pi.single i c + maskSlotsLT i.castSucc u = maskSlotsLT i.succ (Function.update u i c) := by
  funext j
  simp only [Pi.add_apply, Pi.single_apply, maskSlotsLT, Fin.val_castSucc, Fin.val_succ,
    Function.update_apply, Fin.ext_iff]
  split_ifs <;> first | omega | simp

/-- **LPR '10 single-slot shift identity**: shifting an `RLWE(s)` sample by
`(r_i, g • r_i + u_{<i})` yields **exact** hybrid `i` when `g = (negacyclicCRTEquiv ζ hprim s) i`
and **exact** hybrid `i + 1` when `g ≠ (negacyclicCRTEquiv ζ hprim s) i`. -/
theorem slot_shift_real_and_hybrid {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (s : Negacyclic (ZMod q) (2 ^ m)) (χ : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (i : Fin (2 ^ m)) (g : ZMod q) :
    (rlweSampleLaw χ s).bind (fun ct => ProbComp.eval (rlweSlotShift ζ hprim i g ct)) =
      if g = negacyclicCRTEquiv ζ hprim s i then rlweHybridLaw ζ hprim s χ i.castSucc
      else rlweHybridLaw ζ hprim s χ i.succ := by
  simp only [rlweSlotShift, ProbComp.eval_uniform, rlweSampleLaw, rlweSlotShiftDet_apply, pmf_norm]
  pmf_hoist (PMF.uniformOfFintype (ZMod q))
  conv_lhs =>
    arg 2
    ext r
    rw [← PMF.uniformOfFintype_map_equiv
      (Equiv.addRight (-(negacyclicCRTEquiv ζ hprim).symm (Pi.single i r))), PMF.bind_map]
    simp only [Function.comp_def, Equiv.coe_addRight, neg_add_cancel_right]
  split_ifs with hg
  · rw [rlweHybridLaw_eq_add_mask]
    simp only [hg, sub_self, zero_mul, Pi.single_zero, zero_add, PMF.bind_const]
  · rw [rlweHybridLaw_eq_add_mask]
    pmf_swap with a
    pmf_swap with e
    simp_rw [single_add_maskSlotsLT_eq_update]
    conv_rhs => rw [PMF.bind_uniformOfFintype_update i]
    relabel_uniform (Equiv.mulLeft₀ _ (sub_ne_zero.mpr hg)) with r

/-- Applying `Ciphertext.mapAut k hk` to an RLWE sample with Galois-invariant noise maps secret
`s` to `galoisAutomorph k hk s`. -/
theorem rlweSampleLaw_map_aut {m q : ℕ} [NeZero q]
    {χ : PMF (Negacyclic (ZMod q) (2 ^ m))} (hχ : IsGaloisInvariant χ)
    (k : ℕ) (hk : Odd k) (s : Negacyclic (ZMod q) (2 ^ m)) :
    (rlweSampleLaw χ s).map (Ciphertext.mapAut k hk) =
      rlweSampleLaw χ (galoisAutomorph k hk s) := by
  simp only [rlweSampleLaw, Ciphertext.mapAut, map_add, map_mul, pmf_norm]
  conv_rhs => rw [← hχ k hk]
  simp only [pmf_norm, ← galoisRingEquiv_apply (R := ZMod q) m k hk]
  relabel_uniform (galoisRingEquiv (R := ZMod q) m k hk).toEquiv with a

/-- Re-randomize an RLWE sample's secret from `s` to `s + s'` via `⟨a, b⟩ ↦ ⟨a, b + a * s'⟩`. -/
@[expose] def rlweRerandomize {d q : ℕ} (s' : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    Ciphertext d q :=
  ⟨ct.mask, ct.body + ct.mask * s'⟩

/-- Secret re-randomization maps `RLWE(s)` to `RLWE(s + s')`. -/
theorem rlweSampleLaw_map_rerandomize {d q : ℕ} [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d)) (s s' : Negacyclic (ZMod q) d) :
    (rlweSampleLaw χ s).map (rlweRerandomize s') = rlweSampleLaw χ (s + s') := by
  simp only [rlweSampleLaw, rlweRerandomize, pmf_norm, mul_add, add_right_comm]

/-! ### Batch RLWE Games, Module-LWE Bridge, Hybrid Gap, and Single-Trial Law -/

/-- `n_samp` independent RLWE samples for fixed secret `s` and noise law `χ`. -/
@[expose] noncomputable def rlweBatchLaw {d q : ℕ} [NeZero q] (n_samp : ℕ)
    (χ : PMF (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d) :
    PMF (Fin n_samp → Ciphertext d q) :=
  PMF.pi fun _ : Fin n_samp => rlweSampleLaw χ s

/-- Real decision-RLWE batch law: draw uniform secret `s` and `n_samp` independent RLWE samples.
-/
@[expose] noncomputable def rlweRealBatchLaw {d q : ℕ} [NeZero q] (n_samp : ℕ)
    (χ : PMF (Negacyclic (ZMod q) d)) : PMF (Fin n_samp → Ciphertext d q) :=
  (PMF.uniformOfFintype (Negacyclic (ZMod q) d)).bind (rlweBatchLaw n_samp χ)

/-- Uniform decision-RLWE batch law: `n_samp` independent `uniformCiphertext d q` samples. -/
@[expose] noncomputable def rlweUniformBatchLaw {d q : ℕ} [NeZero q] (n_samp : ℕ) :
    PMF (Fin n_samp → Ciphertext d q) :=
  PMF.pi fun _ : Fin n_samp => uniformCiphertext d q

/-- `n_samp`-sample hybrid batch law `H_i` (`i : Fin (2^m + 1)`) averaged over uniform `s`. -/
@[expose] noncomputable def rlweHybridBatchLaw {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (n_samp : ℕ)
    (i : Fin (2 ^ m + 1)) : PMF (Fin n_samp → Ciphertext (2 ^ m) q) :=
  (PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun s =>
    PMF.pi fun _ : Fin n_samp => rlweHybridLaw ζ hprim s χ i

/-- Hybrid batch `0` matches the real RLWE batch law `rlweRealBatchLaw`. -/
theorem rlweHybridBatchLaw_zero {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (n_samp : ℕ) :
    rlweHybridBatchLaw ζ hprim χ n_samp 0 = rlweRealBatchLaw n_samp χ := by
  simp only [rlweHybridBatchLaw, rlweRealBatchLaw, rlweHybridLaw_zero]
  rfl

/-- Hybrid batch `2^m` matches the uniform ciphertext batch law `rlweUniformBatchLaw`. -/
theorem rlweHybridBatchLaw_last {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (n_samp : ℕ) :
    rlweHybridBatchLaw ζ hprim χ n_samp (Fin.last (2 ^ m)) = rlweUniformBatchLaw n_samp := by
  simp only [rlweHybridBatchLaw, rlweUniformBatchLaw, rlweHybridLaw_last, PMF.bind_const]

/-- Decision-RLWE distinguishing advantage of `D` on `n_samp` samples with noise law `χ`. -/
@[expose] noncomputable def rlweDecisionAdvantage {d q : ℕ} [NeZero q] (n_samp : ℕ)
    (χ : PMF (Negacyclic (ZMod q) d)) (D : (Fin n_samp → Ciphertext d q) → ProbComp Bool) : ℝ≥0 :=
  Cslib.Crypto.Game.advantage
    ((rlweRealBatchLaw n_samp χ).bind fun B => ProbComp.eval (D B))
    ((rlweUniformBatchLaw n_samp).bind fun B => ProbComp.eval (D B))

/-- Canonical equivalence between rank-1 Module-LWE pairs `(A, b)` and `n_samp`-sample RLWE
batches over `Ciphertext d q`. -/
@[expose] def rlweBatchEquivModuleLWE {d q n_samp : ℕ} :
    (Matrix (Fin n_samp) (Fin 1) (Fin d → ZMod q) × (Fin n_samp → Fin d → ZMod q)) ≃
      (Fin n_samp → Ciphertext d q) where
  toFun p t := ⟨Negacyclic.ofCoeffs (p.1 t 0), Negacyclic.ofCoeffs (p.2 t)⟩
  invFun B := (fun t _ => (B t).mask.coeffs, fun t => (B t).body.coeffs)
  left_inv p := by
    rcases p with ⟨A, b⟩
    refine Prod.ext ?_ rfl
    funext t c
    rw [Subsingleton.elim c 0]
  right_inv _ := by
    funext t
    rfl

private theorem rlweBatchLaw_eq_bind {d q n_samp : ℕ} [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d)) (s : Negacyclic (ZMod q) d) :
    rlweBatchLaw n_samp χ s =
      (PMF.uniformOfFintype (Fin n_samp → Negacyclic (ZMod q) d)).bind fun a =>
        (PMF.pi fun _ : Fin n_samp => χ).bind fun e =>
          PMF.pure fun t => (⟨a t, a t * s + e t⟩ : Ciphertext d q) := by
  rw [rlweBatchLaw]
  simp_rw [rlweSampleLaw, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  rw [PMF.pi_bind, PMF.pi_uniformOfFintype]
  exact congrArg _ (funext fun a =>
    PMF.pi_map (fun _ => χ) (fun t e => (⟨a t, a t * s + e⟩ : Ciphertext d q)))

/-- **Rank-1 Module-LWE bridge**: `rlweDecisionAdvantage` coincides identically with
`Cslib.Crypto.ModuleLWE.advantage` at module rank `1`, uniform secret, and i.i.d. error law
`χ.map Negacyclic.coeffs`. -/
theorem rlweDecisionAdvantage_eq_moduleLWE {d q n_samp : ℕ} [NeZero q]
    (χ : PMF (Negacyclic (ZMod q) d)) (D : (Fin n_samp → Ciphertext d q) → ProbComp Bool) :
    rlweDecisionAdvantage n_samp χ D =
      Cslib.Crypto.ModuleLWE.advantage (PMF.uniformOfFintype (Fin 1 → Fin d → ZMod q))
        (PMF.pi fun _ : Fin n_samp => χ.map Negacyclic.coeffs)
        (fun A b => D (rlweBatchEquivModuleLWE (A, b))) := by
  let eS : Negacyclic (ZMod q) d ≃ (Fin 1 → Fin d → ZMod q) :=
    Negacyclic.coeffsEquiv.trans (Equiv.funUnique (Fin 1) (Fin d → ZMod q)).symm
  let eA := Equiv.piCongrRight fun _ : Fin n_samp => eS
  rw [rlweDecisionAdvantage, Cslib.Crypto.ModuleLWE.advantage]
  congr 1
  · rw [Cslib.Crypto.ModuleLWE.realGame, rlweRealBatchLaw, PMF.bind_bind]
    simp_rw [rlweBatchLaw_eq_bind, Cslib.Crypto.ModuleLWE.eval_realExperiment,
      PMF.monad_bind_eq_bind, PMF.bind_bind, PMF.pure_bind]
    relabel_uniform eS with s
    rw [PMF.pi_map, PMF.bind_map]
    pmf_swap with e
    relabel_uniform eA with a
    refine congrArg (fun B => ProbComp.eval (D B)) (funext fun t => Ciphertext.ext rfl ?_)
    simpa only [Function.comp_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      show Matrix.map (eA a) Negacyclic.ofCoeffs t 0 = a t from Negacyclic.ofCoeffs_coeffs _,
      show Negacyclic.ofCoeffs (eS s 0) = s from Negacyclic.ofCoeffs_coeffs _,
      Negacyclic.ofCoeffs_coeffs, Pi.add_apply, rlweBatchEquivModuleLWE, Equiv.coe_fn_mk] using
      (congrFun (Cslib.Crypto.ModuleLWE.ofCoeffs_comp_sample (eA a) (eS s)
        (fun l => (e l).coeffs)) t).symm
  · let eP := Equiv.piCongrRight fun _ : Fin n_samp => (ctEquivProd d q).symm
    rw [rlweUniformBatchLaw, Cslib.Crypto.ModuleLWE.randomGame_eq]
    simp only [uniformCiphertext, PMF.pi_map, PMF.pi_uniformOfFintype, PMF.bind_map]
    exact PMF.uniformOfFintype_bind_bijective (eP.trans rlweBatchEquivModuleLWE.symm).bijective
      fun _ => rfl

/-- Optionally negate a Boolean-output distinguisher `D` according to `flip : Bool`. -/
@[expose] def orientDistinguisher {α : Type} (flip : Bool) (D : α → ProbComp Bool) :
    α → ProbComp Bool :=
  if flip then fun x => (!·) <$> D x else D

private theorem toReal_orientDistinguisher {α : Type} (μ : PMF α) (flip : Bool)
    (D : α → ProbComp Bool) :
    ((μ.bind fun x => ProbComp.eval (orientDistinguisher flip D x)) true).toReal =
      if flip then 1 - ((μ.bind fun x => ProbComp.eval (D x)) true).toReal
      else ((μ.bind fun x => ProbComp.eval (D x)) true).toReal := by
  cases flip
  · rfl
  · simp only [orientDistinguisher, ↓reduceIte, ProbComp.eval_map, ← PMF.map_bind]
    rw [show (fun x => !x) = (fun x => !id x) from rfl, PMF.map_not_true, PMF.map_id,
      ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top, ENNReal.toReal_one]

/-- By the hybrid triangle inequality across `H_0, …, H_{2^m}`, any distinguisher with advantage
`≥ ε` has an adjacent hybrid step `i₀` and Boolean orientation achieving bias `≥ ε / 2^m`. -/
theorem exists_rlweHybrid_gap {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    {ε : ℝ} (hε : ε ≤ (rlweDecisionAdvantage n_samp χ D : ℝ)) :
    ∃ (i₀ : Fin (2 ^ m)) (flip : Bool),
      let D' := orientDistinguisher flip D
      ε / (2 ^ m : ℝ) ≤
        ((rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind
            (fun B => ProbComp.eval (D' B)) true).toReal -
          ((rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind
            (fun B => ProbComp.eval (D' B)) true).toReal := by
  let H (k : ℕ) : Cslib.Crypto.Game :=
    (rlweHybridBatchLaw ζ hprim χ n_samp ⟨min k (2 ^ m), by omega⟩).bind fun B =>
      ProbComp.eval (D B)
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_le_of_sum_le
    (f := fun _ : Fin (2 ^ m) => ε / (2 ^ m : ℝ))
    (g := fun i : Fin (2 ^ m) => (Cslib.Crypto.Game.advantage (H i.val) (H (i.val + 1)) : ℝ))
    Finset.univ_nonempty (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
      refine hε.trans ?_
      simpa only [rlweDecisionAdvantage, H, Nat.zero_min, min_self,
        show (⟨0, _⟩ : Fin (2 ^ m + 1)) = 0 from rfl, rlweHybridBatchLaw_zero,
        show (⟨2 ^ m, _⟩ : Fin (2 ^ m + 1)) = Fin.last (2 ^ m) from rfl,
        rlweHybridBatchLaw_last] using Cslib.Crypto.Game.coe_advantage_hybrid_le_fin_sum H (2 ^ m))
  simp only [H, Nat.min_eq_left i₀.isLt.le, Nat.min_eq_left (Nat.succ_le_of_lt i₀.isLt),
    show (⟨i₀.val, _⟩ : Fin (2 ^ m + 1)) = i₀.castSucc from rfl,
    show (⟨i₀.val + 1, _⟩ : Fin (2 ^ m + 1)) = i₀.succ from rfl,
    Cslib.Crypto.Game.coe_advantage, Cslib.Crypto.Game.coe_succProbability] at hi₀
  rcases le_max_iff.mp (hi₀.trans_eq abs_eq_max_neg) with hpos | hneg
  · exact ⟨i₀, false, by
      simpa only [toReal_orientDistinguisher, Bool.false_eq_true, ↓reduceIte] using hpos⟩
  · refine ⟨i₀, true, ?_⟩
    simp only [toReal_orientDistinguisher, ↓reduceIte]
    linarith

/-- One LPR '10 trial testing guess `g` for CRT slot `j` via Galois transport `τ_k` to slot
`i₀`, secret re-randomization `s'`, and per-sample hybrid slot shift. -/
@[expose] noncomputable def rlweS2DTrial {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (D' : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (k : ℕ) (hk : Odd k) (g : ZMod q)
    (B : Fin n_samp → Ciphertext (2 ^ m) q) : ProbComp Bool := do
  let s' ← ProbComp.uniform (Negacyclic (ZMod q) (2 ^ m))
  let g' := g + negacyclicCRTEquiv ζ hprim s' i₀
  let B' ← ProbComp.sampleEach fun t : Fin n_samp =>
    rlweSlotShift ζ hprim i₀ g' (rlweRerandomize s' (Ciphertext.mapAut k hk (B t)))
  D' B'

private theorem rlweSampleLaw_bind_trial_single {m q : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    {χ : PMF (Negacyclic (ZMod q) (2 ^ m))} (hχ : IsGaloisInvariant χ)
    (i₀ j : Fin (2 ^ m)) (k : ℕ) (hk : Odd k) (hperm : slotPerm (2 ^ m) k i₀ = j)
    (s s' : Negacyclic (ZMod q) (2 ^ m)) (g : ZMod q) :
    (rlweSampleLaw χ s).bind
        (fun ct => ProbComp.eval (rlweSlotShift ζ hprim i₀
          (g + negacyclicCRTEquiv ζ hprim s' i₀)
          (rlweRerandomize s' (Ciphertext.mapAut k hk ct)))) =
      if g = negacyclicCRTEquiv ζ hprim s j then
        rlweHybridLaw ζ hprim (galoisAutomorph k hk s + s') χ i₀.castSucc
      else
        rlweHybridLaw ζ hprim (galoisAutomorph k hk s + s') χ i₀.succ := by
  have hslot : (g + negacyclicCRTEquiv ζ hprim s' i₀ =
      negacyclicCRTEquiv ζ hprim (galoisAutomorph k hk s + s') i₀) ↔
      (g = negacyclicCRTEquiv ζ hprim s j) := by
    rw [map_add, Pi.add_apply, negacyclicCRTEquiv_galoisAutomorph, hperm]
    exact add_right_cancel_iff
  change (rlweSampleLaw χ s).bind
    ((fun ct => ProbComp.eval (rlweSlotShift ζ hprim i₀
      (g + negacyclicCRTEquiv ζ hprim s' i₀) ct)) ∘
      rlweRerandomize s' ∘ Ciphertext.mapAut k hk) = _
  rw [← PMF.bind_map, ← PMF.map_comp, rlweSampleLaw_map_aut hχ k hk s,
    rlweSampleLaw_map_rerandomize, slot_shift_real_and_hybrid]
  simp only [hslot]

/-- Exact trial law: when `χ` is Galois-invariant and `slotPerm (2 ^ m) k i₀ = j`, running
`rlweS2DTrial` on a fresh `n_samp`-sample batch from `RLWE(s)` yields `D'` on hybrid `i₀` if
`g = (negacyclicCRTEquiv ζ hprim s) j` and on hybrid `i₀ + 1` otherwise. -/
theorem rlweBatchLaw_bind_trial {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    {χ : PMF (Negacyclic (ZMod q) (2 ^ m))} (hχ : IsGaloisInvariant χ)
    (D' : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (i₀ j : Fin (2 ^ m)) (k : ℕ) (hk : Odd k) (hperm : slotPerm (2 ^ m) k i₀ = j)
    (s : Negacyclic (ZMod q) (2 ^ m)) (g : ZMod q) :
    (rlweBatchLaw n_samp χ s).bind
        (fun B => ProbComp.eval (rlweS2DTrial ζ hprim D' i₀ k hk g B)) =
      if g = negacyclicCRTEquiv ζ hprim s j then
        (rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind (fun B => ProbComp.eval (D' B))
      else
        (rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind (fun B => ProbComp.eval (D' B)) := by
  simp only [rlweS2DTrial, ProbComp.eval_sampleEach, ProbComp.eval_uniform, pmf_norm]
  rw [PMF.bind_comm]
  conv_lhs =>
    arg 2
    ext s'
    rw [← PMF.bind_bind, rlweBatchLaw, ← PMF.pi_bind _ fun _ ct => ProbComp.eval
      (rlweSlotShift ζ hprim i₀ (g + negacyclicCRTEquiv ζ hprim s' i₀)
        (rlweRerandomize s' (Ciphertext.mapAut k hk ct)))]
    simp only [rlweSampleLaw_bind_trial_single ζ hprim hχ i₀ j k hk hperm s s' g]
  simp only [rlweHybridBatchLaw, PMF.bind_bind]
  split_ifs
  all_goals relabel_uniform (Equiv.addLeft (galoisAutomorph (d := 2 ^ m) k hk s)) with s0

/-! ### Multi-Trial Solver and Main Search-to-Decision Theorem -/

/-- Total number of RLWE samples used by `rlweS2DSolver`: `N` blocks of `n_samp` samples for each
of the `d * q` slot-guess estimators `(j, g) : Fin d × Fin q`. -/
@[expose] def rlweS2DSamples (d q N n_samp : ℕ) : ℕ := d * q * N * n_samp

/-- Canonical equivalence indexing `(slot, guess, repetition, sample)` blocks into a flat batch
of size `rlweS2DSamples d q N n_samp`. -/
@[expose] def rlweBlockEquiv (d q N n_samp : ℕ) :
    Fin d × Fin q × Fin N × Fin n_samp ≃ Fin (rlweS2DSamples d q N n_samp) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (((finProdFinEquiv.prodCongr (Equiv.refl _)).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (finProdFinEquiv.prodCongr (Equiv.refl _)))).trans finProdFinEquiv)

/-- Explicit flat-index formula for `rlweBlockEquiv`. -/
theorem rlweBlockEquiv_val (d q N n_samp : ℕ)
    (j : Fin d) (g : Fin q) (rep : Fin N) (t : Fin n_samp) :
    (rlweBlockEquiv d q N n_samp (j, g, rep, t)).val =
      ((j.val * q + g.val) * N + rep.val) * n_samp + t.val := by
  change (t.val + n_samp * (rep.val + N * (g.val + q * j.val))) =
    ((j.val * q + g.val) * N + rep.val) * n_samp + t.val
  ring

private theorem headD_filter_mem {α : Type*} (l : List α) (p : α → Bool) (dflt : α) {x : α}
    (hx : x ∈ l.filter p) : (l.filter p).headD dflt ∈ l.filter p := by
  cases hl : l.filter p with
  | nil => exact absurd (hl ▸ hx) List.not_mem_nil
  | cons a as => simp

/-- Deterministically find an odd `k < 2 * d` mapping slot `i` to slot `j` under `slotPerm d`. -/
@[expose] def findGaloisK (d i j : ℕ) : ℕ :=
  ((List.range (2 * d)).filter fun k =>
    decide (k % 2 = 1 ∧ ((2 * i + 1) * k % (2 * d)) / 2 = j)).headD 1

/-- When `d = 2 ^ m`, `findGaloisK (2 ^ m) i.val j.val` is odd and transports slot `i` to slot
`j` under `slotPerm (2 ^ m)`. -/
theorem findGaloisK_spec (m : ℕ) (i j : Fin (2 ^ m)) :
    Odd (findGaloisK (2 ^ m) i.val j.val) ∧
      slotPerm (2 ^ m) (findGaloisK (2 ^ m) i.val j.val) i = j := by
  obtain ⟨k, hk_odd, hk_lt, hslot⟩ := galois_transitive_on_slots m i j
  have hhead := headD_filter_mem (List.range (2 * 2 ^ m))
    (fun k => decide (k % 2 = 1 ∧ ((2 * i.val + 1) * k % (2 * 2 ^ m)) / 2 = j.val)) 1 (by
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hk_lt, Nat.odd_iff.mp hk_odd, by simpa [slotPerm] using congrArg Fin.val hslot⟩)
  rw [List.mem_filter, decide_eq_true_eq] at hhead
  exact ⟨Nat.odd_iff.mpr hhead.2.1, Fin.ext hhead.2.2⟩

/-- Deterministic argmax over `g ∈ [0, q)` maximizing `counts.getD g 0`. -/
@[expose] def maxCountGuess (q : ℕ) (counts : List ℕ) : ℕ :=
  ((List.range q).filter fun g =>
    (List.range q).all fun g' => decide (counts.getD g' 0 ≤ counts.getD g 0)).headD 0

/-- For `0 < q`, `maxCountGuess q counts` is strictly less than `q`. -/
theorem maxCountGuess_lt {q : ℕ} (hq : 0 < q) (counts : List ℕ) :
    maxCountGuess q counts < q := by
  obtain ⟨gmax, hgmax, hmax⟩ := Finset.exists_max_image (Finset.range q)
    (fun g => counts.getD g 0) ⟨0, Finset.mem_range.mpr hq⟩
  have hmem := headD_filter_mem (List.range q) (fun g =>
    (List.range q).all fun g' => decide (counts.getD g' 0 ≤ counts.getD g 0)) 0
    (by
      simp only [List.mem_filter, List.mem_range, List.all_eq_true, decide_eq_true_eq]
      exact ⟨Finset.mem_range.mp hgmax, fun g' hg' => hmax g' (Finset.mem_range.mpr hg')⟩)
  exact List.mem_range.mp (List.mem_filter.mp hmem).1

/-- If `g₀ < q` has strictly larger `counts.getD g₀ 0` than every other `g < q`, then
`maxCountGuess q counts = g₀`. -/
theorem maxCountGuess_eq_of_strict_max {q : ℕ} (counts : List ℕ)
    {g₀ : ℕ} (hg₀ : g₀ < q) (hstrict : ∀ g < q, g ≠ g₀ → counts.getD g 0 < counts.getD g₀ 0) :
    maxCountGuess q counts = g₀ := by
  have hhead := headD_filter_mem (List.range q) (fun g =>
    (List.range q).all fun g' => decide (counts.getD g' 0 ≤ counts.getD g 0)) 0
    (by
      simp only [List.mem_filter, List.mem_range, List.all_eq_true, decide_eq_true_eq]
      exact ⟨hg₀, fun g' hg' => (eq_or_ne g' g₀).elim (· ▸ le_rfl) fun h => (hstrict g' hg' h).le⟩)
  simp only [List.mem_filter, List.mem_range, List.all_eq_true, decide_eq_true_eq] at hhead
  by_contra hne
  exact absurd (hhead.2 g₀ hg₀) (not_le.mpr (hstrict _ hhead.1 hne))

private noncomputable def rlweS2DBlock {d q N n_samp : ℕ}
    (P : Fin (rlweS2DSamples d q N n_samp) → Ciphertext d q)
    (jg : Fin d × Fin q) (t : Fin N) : Fin n_samp → Ciphertext d q :=
  fun l => P (rlweBlockEquiv d q N n_samp (jg.1, jg.2, t, l))

private noncomputable def rlweS2DEstimatorLaw {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m)))
    (D' : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (s : Negacyclic (ZMod q) (2 ^ m))
    (jg : Fin (2 ^ m) × Fin q) : PMF Bool :=
  if (jg.2 : ZMod q) = negacyclicCRTEquiv ζ hprim s jg.1 then
    (rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind fun B => ProbComp.eval (D' B)
  else
    (rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind fun B => ProbComp.eval (D' B)

private noncomputable def rlweS2DRunTrials {m q n_samp N : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (D' : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool) (i₀ : Fin (2 ^ m))
    (P : Fin (rlweS2DSamples (2 ^ m) q N n_samp) → Ciphertext (2 ^ m) q) :
    ProbComp ((Fin (2 ^ m) × Fin q) → Fin N → Bool) :=
  ProbComp.sampleEach fun jg => ProbComp.sampleEach fun t =>
    rlweS2DTrial ζ hprim D' i₀ (findGaloisK (2 ^ m) i₀.val jg.1.val)
      (findGaloisK_spec m i₀ jg.1).1 (jg.2 : ZMod q) (rlweS2DBlock P jg t)

private theorem rlweBatchLaw_bind_runTrials {m q n_samp N : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    {χ : PMF (Negacyclic (ZMod q) (2 ^ m))} (hχ : IsGaloisInvariant χ)
    (D' : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (s : Negacyclic (ZMod q) (2 ^ m)) :
    (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind
        (fun P => ProbComp.eval (rlweS2DRunTrials (N := N) ζ hprim D' i₀ P)) =
      PMF.pi fun jg => PMF.pi fun _ : Fin N => rlweS2DEstimatorLaw ζ hprim χ D' i₀ s jg := by
  let tr (jg : Fin (2 ^ m) × Fin q) :=
    rlweS2DTrial ζ hprim D' i₀ _ (findGaloisK_spec m i₀ jg.1).1 (jg.2 : ZMod q)
  let blockIdx := ((Equiv.prodAssoc (Fin (2 ^ m)) (Fin q) (Fin N)).prodCongr
    (Equiv.refl (Fin n_samp))).trans <| (Equiv.prodAssoc _ _ _).trans <|
      ((Equiv.refl _).prodCongr (Equiv.prodAssoc _ _ _)).trans (rlweBlockEquiv (2 ^ m) q N n_samp)
  have hmap : (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).map rlweS2DBlock =
      PMF.pi fun _ : Fin (2 ^ m) × Fin q => PMF.pi fun _ : Fin N => rlweBatchLaw n_samp χ s := by
    change (PMF.pi fun _ => rlweSampleLaw χ s).map
        (Function.curry ∘ Function.curry ∘ fun b k => b (blockIdx k)) = _
    rw [← PMF.map_comp, ← PMF.map_comp, PMF.pi_map_comp_equiv, PMF.pi_map_curry, PMF.pi_map_curry]
    rfl
  simp only [rlweS2DRunTrials, ProbComp.eval_sampleEach]
  change (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind
      ((fun B : Fin (2 ^ m) × Fin q → Fin N → Fin n_samp → Ciphertext (2 ^ m) q =>
        PMF.pi fun jg => PMF.pi fun t => ProbComp.eval (tr jg (B jg t))) ∘ rlweS2DBlock) = _
  rw [← PMF.bind_map, hmap]
  refine (PMF.pi_bind (fun _ => PMF.pi fun _ => rlweBatchLaw n_samp χ s)
    (fun jg B => PMF.pi fun t => ProbComp.eval (tr jg (B t)))).symm.trans ?_
  refine congrArg PMF.pi <| funext fun jg => (PMF.pi_bind _ _).symm.trans <| congrArg PMF.pi <|
    funext fun _ => rlweBatchLaw_bind_trial ζ hprim hχ D' i₀ jg.1 _
      (findGaloisK_spec m i₀ jg.1).1 (findGaloisK_spec m i₀ jg.1).2 s (jg.2 : ZMod q)

private noncomputable def rlweS2DRecoverSecret {m q N : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (X : (Fin (2 ^ m) × Fin q) → Fin N → Bool) : Negacyclic (ZMod q) (2 ^ m) :=
  negacyclicInvEval ζ fun j =>
    ((maxCountGuess q (List.ofFn fun g : Fin q => PrimeLWE.trueCount (X (j, g))) : ℕ) : ZMod q)

/-- Idealized concrete LPR '10 RLWE search solver from an oriented distinguisher `D'` and hybrid
index `i₀`, running `N` disjoint Galois-transported trials per `(slot, guess)` pair. -/
noncomputable def rlweS2DSolver {m q n_samp N : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (D' : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool) (i₀ : Fin (2 ^ m))
    (P : Fin (rlweS2DSamples (2 ^ m) q N n_samp) → Ciphertext (2 ^ m) q) :
    ProbComp (Negacyclic (ZMod q) (2 ^ m)) := do
  let X ← rlweS2DRunTrials (N := N) ζ hprim D' i₀ P
  return rlweS2DRecoverSecret ζ X

/-- Exact nested `PMF.pi` decomposition of `rlweS2DSolver`, matching the slot-by-slot and
guess-by-guess loop structure of word-level realizations. -/
theorem eval_rlweS2DSolver {m q n_samp N : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (D' : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool) (i₀ : Fin (2 ^ m))
    (P : Fin (rlweS2DSamples (2 ^ m) q N n_samp) → Ciphertext (2 ^ m) q) :
    ProbComp.eval (rlweS2DSolver (N := N) ζ hprim D' i₀ P) =
      (PMF.pi fun j : Fin (2 ^ m) =>
        (PMF.pi fun g : Fin q =>
          PMF.pi fun rep : Fin N =>
            ProbComp.eval (rlweS2DTrial ζ hprim D' i₀ (findGaloisK (2 ^ m) i₀.val j.val)
              (findGaloisK_spec m i₀ j).1 (g : ZMod q)
              (fun t => P (rlweBlockEquiv (2 ^ m) q N n_samp (j, g, rep, t))))).map
          fun countsFn =>
            ((maxCountGuess q (List.ofFn fun g : Fin q =>
              PrimeLWE.trueCount (countsFn g)) : ℕ) : ZMod q)).map
        (negacyclicInvEval ζ) := by
  simp only [rlweS2DSolver, rlweS2DRunTrials, rlweS2DRecoverSecret, ProbComp.eval_bind,
    ProbComp.eval_pure, ProbComp.eval_sampleEach]
  change (PMF.pi _).map ((negacyclicInvEval ζ) ∘
    (fun h j => ((maxCountGuess q (List.ofFn fun g : Fin q => PrimeLWE.trueCount (h j g)) : ℕ) :
      ZMod q)) ∘ Function.curry) = _
  rw [← PMF.map_comp, ← PMF.map_comp, PMF.pi_map_curry, PMF.pi_map]
  rfl

private theorem rlweS2DRecoverSecret_eq_of_close {m q N : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (X : (Fin (2 ^ m) × Fin q) → Fin N → Bool) (s : Negacyclic (ZMod q) (2 ^ m)) {p0 p1 : ℝ}
    (hN : 0 < N)
    (hclose : ∀ (j : Fin (2 ^ m)) (g : Fin q),
      |(∑ t : Fin N, if X (j, g) t = true then (1 : ℝ) else 0) / (N : ℝ) -
        (if (g : ZMod q) = negacyclicCRTEquiv ζ hprim s j then p0 else p1)| < (p0 - p1) / 2) :
    rlweS2DRecoverSecret ζ X = s := by
  suffices hslot : ∀ j,
      ((maxCountGuess q (List.ofFn fun g : Fin q => PrimeLWE.trueCount (X (j, g))) : ℕ) :
        ZMod q) = negacyclicCRTEquiv ζ hprim s j by
    simpa only [rlweS2DRecoverSecret, hslot, ← negacyclicCRTEquiv_symm_apply ζ hprim] using
      (negacyclicCRTEquiv ζ hprim).symm_apply_apply s
  intro j
  let gStar := negacyclicCRTEquiv ζ hprim s j
  rw [maxCountGuess_eq_of_strict_max _ (ZMod.val_lt gStar) fun g hg hne => ?_,
    ZMod.natCast_zmod_val]
  have hg_ne : (g : ZMod q) ≠ gStar := fun h => hne <| by
    simpa [ZMod.val_natCast_of_lt hg] using congrArg ZMod.val h
  have h1 := hclose j ⟨g, hg⟩
  have h2 := hclose j ⟨gStar.val, ZMod.val_lt gStar⟩
  simp only [Finset.sum_boole, ZMod.natCast_zmod_val,
    show (g : ZMod q) ≠ negacyclicCRTEquiv ζ hprim s j from hg_ne,
    show gStar = negacyclicCRTEquiv ζ hprim s j from rfl, ↓reduceIte, abs_lt] at h1 h2
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hg, ZMod.val_lt gStar, ↓reduceDIte,
    Option.getD_some]
  refine Nat.cast_lt.mp <|
    (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr hN : (0 : ℝ) < N)).mp ?_
  dsimp only [PrimeLWE.trueCount]
  linarith

/-- Direct failure-probability bound for `rlweS2DSolver`: if `D'` separates hybrid `i₀` from
`i₀ + 1` by `δ ≥ 0`, then on `N` trials `rlweS2DSolver (N := N) ζ hprim D' i₀` recovers **every**
secret `s` except with probability at most `2 * 2^m * q * Real.exp (-N * δ ^ 2 / 2)`. -/
theorem rlweS2DSolver_ne_le {m q n_samp : ℕ} [Fact q.Prime] (N : ℕ)
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    {χ : PMF (Negacyclic (ZMod q) (2 ^ m))} (hχ : IsGaloisInvariant χ)
    (D' : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    (i₀ : Fin (2 ^ m)) (s : Negacyclic (ZMod q) (2 ^ m)) {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (hgap : δ ≤ ((rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind
        (fun B => ProbComp.eval (D' B)) true).toReal -
      ((rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind
        (fun B => ProbComp.eval (D' B)) true).toReal) :
    (((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind
        fun P => ProbComp.eval (rlweS2DSolver (N := N) ζ hprim D' i₀ P)).toOuterMeasure
      {s' | s' ≠ s}).toReal ≤
        2 * (2 ^ m : ℝ) * q * Real.exp (-N * δ ^ 2 / 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 : (1 : ℝ) ≤ 2 * (2 ^ m : ℝ) * q := by
      cast_nlinarith [(Fact.out : q.Prime).two_le, @Nat.one_le_two_pow m]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top (PMF.toOuterMeasure_le_one _ _)).trans
      (by simpa only [ENNReal.toReal_one, Nat.cast_zero, neg_zero, zero_mul, zero_div,
        Real.exp_zero, mul_one] using h1)
  rw [show (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind
        (fun P => ProbComp.eval (rlweS2DSolver (N := N) ζ hprim D' i₀ P)) =
      (PMF.pi fun jg => PMF.pi fun _ : Fin N =>
        rlweS2DEstimatorLaw ζ hprim χ D' i₀ s jg).map (rlweS2DRecoverSecret ζ) by
      rw [← rlweBatchLaw_bind_runTrials (N := N) ζ hprim hχ D' i₀ s]
      simp only [rlweS2DSolver, pmf_norm, PMF.map], PMF.toOuterMeasure_map_apply]
  set p0 := ((rlweHybridBatchLaw ζ hprim χ n_samp i₀.castSucc).bind
    (fun B => ProbComp.eval (D' B)) true).toReal
  set p1 := ((rlweHybridBatchLaw ζ hprim χ n_samp i₀.succ).bind
    (fun B => ProbComp.eval (D' B)) true).toReal
  refine le_trans (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono fun X hX => ?_))
    ((PMF.pi_iid_freq_hoeffding_union hN (rlweS2DEstimatorLaw ζ hprim χ D' i₀ s)
      (fun _ => true) (γ := (p0 - p1) / 2) (by linarith)).trans ?_)
  · by_contra hnot
    refine hX (rlweS2DRecoverSecret_eq_of_close ζ hprim X s (p0 := p0) (p1 := p1) hN fun j g => ?_)
    have hlt := not_le.mp fun hle => hnot ⟨(j, g), hle⟩
    dsimp only [rlweS2DEstimatorLaw] at hlt
    split_ifs at hlt ⊢ <;> exact hlt
  · have hexp : Real.exp (-2 * (N : ℝ) * ((p0 - p1) / 2) ^ 2) ≤ Real.exp (-N * δ ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) N,
        show δ ^ 2 ≤ (p0 - p1) ^ 2 by nlinarith])
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      mul_assoc] using
      mul_le_mul_of_nonneg_left hexp (by positivity : (0 : ℝ) ≤ 2 * (2 ^ m : ℝ) * q)

/-- **Intermediate concrete search-to-decision step for power-of-two Ring-LWE**:
an idealized concrete `PMF` / `ProbComp` reduction step toward `[LyubashevskyPeikertRegev2010]`
/ `[LyubashevskyPeikertRegev2013]` (without word-level `IsOraclePPT` Turing-machine certificates or
non-power-of-two cyclotomics; tracked under #13743 and #5293). Given any `n_samp`-sample RLWE
distinguisher `D` with advantage `ε ≥ 0` for a Galois-invariant error distribution `χ` over
`Negacyclic (ZMod q) (2 ^ m)` (with prime `q` and primitive `2 * 2^m`-th root `ζ`), there exist a
hybrid index `i₀` and orientation `flip` (independent of `N` and `s`) such that for every `N`,
`rlweS2DSolver` using `rlweS2DSamples (2 ^ m) q N n_samp` samples from `RLWE(s)` recovers **every**
secret `s ∈ Negacyclic (ZMod q) (2 ^ m)` with failure probability at most
`2 * 2^m * q * Real.exp (-N * (ε / 2^m) ^ 2 / 2)`. -/
theorem rlwe_searchToDecision_concrete {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (hχ : IsGaloisInvariant χ)
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    {ε : ℝ} (hε_nonneg : 0 ≤ ε) (hε : ε ≤ (rlweDecisionAdvantage n_samp χ D : ℝ)) :
    ∃ (i₀ : Fin (2 ^ m)) (flip : Bool), ∀ (N : ℕ) (s : Negacyclic (ZMod q) (2 ^ m)),
      (((rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind
          fun P => ProbComp.eval (rlweS2DSolver (N := N) ζ hprim
            (orientDistinguisher flip D) i₀ P)).toOuterMeasure {s' | s' ≠ s}).toReal ≤
        2 * (2 ^ m : ℝ) * q * Real.exp (-N * (ε / (2 ^ m : ℝ)) ^ 2 / 2) := by
  obtain ⟨i₀, flip, hgap⟩ := exists_rlweHybrid_gap ζ hprim χ D hε
  exact ⟨i₀, flip, fun N s =>
    rlweS2DSolver_ne_le N ζ hprim hχ (orientDistinguisher flip D) i₀ s (by positivity) hgap⟩

/-- Intermediate idealized concrete uniform-secret search success step following from
`rlwe_searchToDecision_concrete` (tracked under #13743 and #5293). -/
theorem rlwe_searchToDecision_uniform_concrete {m q n_samp : ℕ} [Fact q.Prime]
    (ζ : ZMod q) (hprim : IsPrimitiveRoot ζ (2 * 2 ^ m))
    (χ : PMF (Negacyclic (ZMod q) (2 ^ m))) (hχ : IsGaloisInvariant χ)
    (D : (Fin n_samp → Ciphertext (2 ^ m) q) → ProbComp Bool)
    {ε : ℝ} (hε_nonneg : 0 ≤ ε) (hε : ε ≤ (rlweDecisionAdvantage n_samp χ D : ℝ)) :
    ∃ (i₀ : Fin (2 ^ m)) (flip : Bool), ∀ (N : ℕ),
      1 - 2 * (2 ^ m : ℝ) * q * Real.exp (-N * (ε / (2 ^ m : ℝ)) ^ 2 / 2) ≤
        Cslib.Crypto.Game.succProbability
          ((PMF.uniformOfFintype (Negacyclic (ZMod q) (2 ^ m))).bind fun s =>
            (rlweBatchLaw (rlweS2DSamples (2 ^ m) q N n_samp) χ s).bind fun P =>
              (ProbComp.eval (rlweS2DSolver (N := N) ζ hprim
                (orientDistinguisher flip D) i₀ P)).map fun s' => decide (s' = s)) := by
  obtain ⟨i₀, flip, hsolver⟩ := rlwe_searchToDecision_concrete ζ hprim χ hχ D hε_nonneg hε
  refine ⟨i₀, flip, fun N => ?_⟩
  have hB : 0 ≤ 2 * (2 ^ m : ℝ) * q * Real.exp (-N * (ε / (2 ^ m : ℝ)) ^ 2 / 2) := by positivity
  rw [Cslib.Crypto.Game.coe_succProbability, PMF.toReal_true_eq_one_sub]
  refine sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal hB
    (PMF.bind_apply_le_on_support _ fun s _ => ?_)) 1
  rw [← PMF.map_bind, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
    ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hB]
  simpa only [Set.preimage, Set.mem_singleton_iff, decide_eq_false_iff_not] using hsolver N s

end Cslib.Crypto.RLWE
