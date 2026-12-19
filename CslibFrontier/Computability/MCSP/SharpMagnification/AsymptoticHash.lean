/-
Copyright (c) 2026 Dan Borkhus, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dan Borkhus, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.MCSP.SharpMagnification.ExpanderWalkPerm
public import CslibFrontier.Computability.MCSP.SharpMagnification.ExplicitHighGirth
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
public import Mathlib.Analysis.Asymptotics.Defs
import CslibFrontier.Computability.MCSP.SharpMagnification.PolylogSharpHash
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.LsbValue
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.ListParity
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Foundations.Probability.ProductDensity
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.NatLog
import CslibFrontier.Tactic.PolyTime
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Explicit Polylogarithmic-Seed Sharp `B₂` Hash Steps toward `#14011`

Intermediate explicit-hash steps toward `#14011` (after Chen, Li, and Yang, CCC 2022 /
ECCC TR22-086, Construction 5 and Theorem 3.9; `#14011` stays open until the asymptotic
magnification endpoints land). This module lifts the fixed-`n` non-explicit constructions of
`ExpanderWalkHash.lean` and `PolylogSharpHash.lean` to a uniform, explicitly binary-seeded,
polynomial-time computable `B₂` almost-universal hash family with
`O(ℓ * log ^ 3 n) = o(log ^ 5 n)` seed length:

1. **Binary-seeded `k`-wise coordinate sampler (`kwiseBitsCoord`, `kwiseBitsCoord_miss_prob_le`):**
   Decodes `2 * (ℓ + 1)` coefficients in `ZMod q` (`q = bertrandPrime n`) from contiguous
   `(2 * L + ℓ + 4)`-bit blocks of a binary seed via `Cslib.BitString.block`, evaluates the
   degree-`< 2 * (ℓ + 1)` polynomial modulo `q` via `Polynomial.evalCoeffListMod`, and reduces
   modulo `n`.
2. **Explicit moderate-shrinkage hash (`clyModerateHashB2`, `clyModerateHashEval`):**
   Combines the deterministic polynomial-time high-girth graph `greedyHighGirthEdges`, the
   expander-walk Feistel permutation `feistelWalkPerm`, and `kwiseBitsCoord` into an
   `ExplicitHashB2 n (m + m) (clyModerateSeedLen n ℓ) (2 * n)` family with collision probability
   at most `2 * Real.exp (-ℓ / 20480)`.
3. **Final sharp hash family (`clyFinalHashB2`, `clyFinalHashEval`,
   `clyFinalHashB2_asymptotic_step`):**
   Composes `clyModerateHashB2` with `explicitExpanderWalkHashB2` via `ExplicitHashB2.comp`:
   - Binary seed length `clyFinalSeedLen n ℓ ≤ 7000000 * ℓ * (Nat.log 2 n) ^ 3`, which is
     `o((Nat.log 2 n) ^ 5)` for any `ℓ n ≤ clyPolylogMaxOutputLength n` (`L ^ 2 / (1280 * LL)`).
   - `B₂` circuit size `≤ 2 * n + 2 * (n / L ^ 2) * ℓ + 1 ≤ 2 * n + n / (32 * LL) + 1`.
   - Collision probability `≤ 3 * Real.exp (-ℓ / 20480)`.
   - Uniform polynomial-time evaluator `clyFinalHashEval` certified `ComputableInPolyTime` on unary
     `(n, ℓ)` and bit-lists `(seed, x)`, agreeing pointwise with the `B₂` circuits
     (`ofList_clyFinalHashEval_eq_eval`).

## References

* L. Chen, J. Li, and T. Yang, *Extremely Efficient Constructions of Hash Functions, with
  Applications to Hardness Magnification and PRFs*, CCC 2022 (LIPIcs Vol. 234, ECCC TR22-086),
  Construction 5 and Theorem 3.9.
-/

public section

namespace Cslib.MCSP.SharpMagnification

open Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean Cslib.Crypto.LubyRackoff
open Cslib.Probability Finset Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Cslib.Probability.PMF

/-! ### Section 1: Binary-seeded `k`-wise independent coordinate sampler -/

section BinaryKWiseSampler

/-- Sample `b` coordinates in `Fin n` from a binary seed `s : BitString (k * chunk)` using a
degree-`< k` polynomial over `ZMod q` whose coefficients are decoded from `chunk`-bit blocks. -/
@[expose] def kwiseBitsCoord {n b k chunk : ℕ} (q : ℕ) (hn : 0 < n) (s : BitString (k * chunk))
    (j : Fin b) : Fin n :=
  ⟨(polynomialHash (fun i : Fin k => ((BitString.equivFin chunk (block s i)).val : ZMod q))
      (j.val : ZMod q)).val % n, Nat.mod_lt _ hn⟩

/-- Executable list of `k` natural-number coefficients read from `chunk`-bit slices of `seed`. -/
@[expose] def extractKwiseCoeffs (k chunk : ℕ) (seed : List Bool) : List ℕ :=
  (List.range k).map fun i => lsbValue ((seed.drop (i * chunk)).take chunk)

/-- Executable `k`-wise coordinate sample at index `j`. -/
@[expose] def kwiseBitsCoordEval (n q k chunk : ℕ) (seed : List Bool) (j : ℕ) : ℕ :=
  (Polynomial.evalCoeffListMod q j (extractKwiseCoeffs k chunk seed)) % max n 1

/-- `extractKwiseCoeffs` on `List.ofFn s` recovers the `BitString.equivFin` values of each block.
-/
private theorem getElem_extractKwiseCoeffs_ofFn (k chunk : ℕ) (s : BitString (k * chunk))
    (i : Fin k) :
    (extractKwiseCoeffs k chunk (List.ofFn s)).getD i.val 0 =
      (BitString.equivFin chunk (block s i)).val := by
  have hi : i.val < (extractKwiseCoeffs k chunk (List.ofFn s)).length := by
    simp [extractKwiseCoeffs]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [extractKwiseCoeffs, List.getElem_map, List.getElem_range]
  change lsbValue (listBlock chunk (List.ofFn s) i.val) = _
  rw [listBlock_ofFn, lsbValue_ofFn]

/-- Pointwise agreement of `kwiseBitsCoordEval` with `kwiseBitsCoord`. -/
theorem kwiseBitsCoordEval_eq {n b q k chunk : ℕ} (hn : 0 < n) [NeZero q]
    (s : BitString (k * chunk)) (j : Fin b) :
    kwiseBitsCoordEval n q k chunk (List.ofFn s) j.val = (kwiseBitsCoord q hn s j).val := by
  have hpoly :
      (Polynomial.evalCoeffListMod q j.val (extractKwiseCoeffs k chunk (List.ofFn s)) : ZMod q) =
        polynomialHash (fun i : Fin k => ((BitString.equivFin chunk (block s i)).val : ZMod q))
          (j.val : ZMod q) := by
    rw [Polynomial.natCast_evalCoeffListMod, Polynomial.ofCoeffList_eq_sum,
      ← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, List.length_map, extractKwiseCoeffs,
      List.length_range]
    rw [← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
      List.getElem_map]
    have hg := getElem_extractKwiseCoeffs_ofFn k chunk s i
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [extractKwiseCoeffs]),
      Option.getD_some] at hg
    simp only [extractKwiseCoeffs] at hg
    rw [hg]
  have hlt : Polynomial.evalCoeffListMod q j.val (extractKwiseCoeffs k chunk (List.ofFn s)) < q :=
    Polynomial.evalCoeffListMod_lt_modulus j.val _
  have hval :
      Polynomial.evalCoeffListMod q j.val (extractKwiseCoeffs k chunk (List.ofFn s)) =
        (polynomialHash (fun i : Fin k => ((BitString.equivFin chunk (block s i)).val : ZMod q))
          (j.val : ZMod q)).val := by
    rw [← hpoly, ZMod.val_natCast_of_lt hlt]
  simp only [kwiseBitsCoordEval, kwiseBitsCoord, Nat.max_eq_left hn, hval]

/-- **Binary-seeded `k`-wise coordinate sampling bound:** using `2 * m_ind` `chunk`-bit
coefficients reduced modulo prime `q` (`b ≤ q`, `n ≤ q ≤ 2 * n`), `b` sampled coordinates miss a
weight-`≥ r` string (`12 * m_ind * n ≤ b * r`) with probability at most
`2 * (1 / 2) ^ m_ind + 2 * m_ind * q / 2 ^ chunk`. -/
theorem kwiseBitsCoord_miss_prob_le {n b q m_ind chunk r : ℕ} (hn : 0 < n) [Fact q.Prime]
    (hbq : b ≤ q) (hnq : n ≤ q) (hq2n : q ≤ 2 * n) {z : BitString n}
    (hr : r ≤ weight z) (hbr : 12 * m_ind * n ≤ b * r) :
    ((Finset.univ.filter fun s : BitString (2 * m_ind * chunk) =>
        ∀ j : Fin b, z (kwiseBitsCoord q hn s j) = false).card : ℝ) /
        (Fintype.card (BitString (2 * m_ind * chunk)) : ℝ) ≤
      2 * ((1 : ℝ) / 2) ^ m_ind + (2 * m_ind : ℝ) * q / (2 ^ chunk : ℝ) := by
  classical
  let E : Set (Fin (2 * m_ind) → ZMod q) :=
    {key | ∀ j : Fin b, z (kwiseSampleCoord hn key j) = false}
  let μ := (PMF.uniformOfFintype (BitString (2 * m_ind * chunk))).map
    fun s (j : Fin (2 * m_ind)) => ((BitString.equivFin chunk (block s j)).val : ZMod q)
  let ν := PMF.uniformOfFintype (Fin (2 * m_ind) → ZMod q)
  have hμ : (μ.toOuterMeasure E).toReal =
      ((Finset.univ.filter fun s : BitString (2 * m_ind * chunk) =>
        ∀ j : Fin b, z (kwiseBitsCoord q hn s j) = false).card : ℝ) /
        (Fintype.card (BitString (2 * m_ind * chunk)) : ℝ) := by
    rw [PMF.toOuterMeasure_map_apply, Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    congr 3
    ext s
    simp only [mem_filter, mem_univ, true_and, Set.mem_preimage, E, Set.mem_ofPred_eq]
    rfl
  have hν : (ν.toOuterMeasure E).toReal ≤ 2 * ((1 : ℝ) / 2) ^ m_ind := by
    rw [Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
    exact kwiseSample_miss_prob_le hn hbq hnq hq2n hr hbr
  have hdist := le_of_abs_le (Probability.PMF.abs_toOuterMeasure_toReal_sub_le_dist μ ν E)
  have hd : dist μ ν ≤ (2 * m_ind : ℝ) * q / (2 ^ chunk : ℝ) := by
    change dist ((PMF.uniformOfFintype (BitString (2 * m_ind * chunk))).map
      fun s (j : Fin (2 * m_ind)) => ((BitString.equivFin chunk (block s j)).val : ZMod q))
      (PMF.uniformOfFintype (Fin (2 * m_ind) → ZMod q)) ≤ _
    simpa [Nat.cast_mul] using dist_decodeModChunks_le q (2 * m_ind) chunk
  rw [← hμ]
  linarith

end BinaryKWiseSampler

/-! ### Section 2: Explicit binary-seeded incidence + coordinate-sampling `B₂` hash -/

section ExplicitIncidenceHash

/-- Multi-parity `B₂` incidence detector circuit for a single labelling `label : Fin n → Fin k`. -/
private noncomputable def incidenceDetCircuit {n k m : ℕ} (hn : 1 ≤ n)
    {G : SimpleGraph (Fin m)} (edgeMap : Fin k → Sym2 (Fin m))
    (hmemEdge : ∀ e, edgeMap e ∈ G.edgeSet) (label : Fin n → Fin k) :
    {c : Circuit (fullSignature 2 Bool) n m //
      c.Computes fullInterpretation
        (fun x v => parityOn (Finset.univ.filter fun i => v ∈ edgeMap (label i)) x) ∧
      c.size ≤ 2 * n} :=
  ⟨Classical.choose (exists_incidence_detCircuit_of_edgeMap (ι := Unit) hn hmemEdge
      (fun _ => label) ()),
    Classical.choose_spec (exists_incidence_detCircuit_of_edgeMap (ι := Unit) hn hmemEdge
      (fun _ => label) ())⟩

open Classical in
private theorem explicitIncidenceHashB2_universal {n k m b s₁ s₂ r : ℕ}
    (hn : 1 ≤ n) {G : SimpleGraph (Fin m)} (edgeMap : Fin k → Sym2 (Fin m))
    (hmemEdge : ∀ e, edgeMap e ∈ G.edgeSet)
    (label : BitString s₁ → Fin n → Fin k) (hinjLabel : ∀ u, Function.Injective (label u))
    (sample : BitString s₂ → Fin b → Fin n) (ε : ℝ≥0)
    (hsmall : ∀ S : Finset (Fin n), S.Nonempty → #S ≤ r →
      (#{u : BitString s₁ | IsEulerianEdgeSet edgeMap (S.image (label u))} : ℝ) /
        Fintype.card (BitString s₁) ≤ ε)
    (hlarge : ∀ z : BitString n, r < weight z →
      (#{w : BitString s₂ | ∀ j, z (sample w j) = false} : ℝ) /
        Fintype.card (BitString s₂) ≤ ε) :
    IsUniversalHash (PMF.uniformOfFintype (BitString (s₁ + s₂)))
      (fun (s : BitString (s₁ + s₂)) (x : BitString n) =>
        (b2CircuitAppendCoords (incidenceDetCircuit hn edgeMap hmemEdge (label (fstBits s))).val
          (sample (sndBits s))).eval fullInterpretation x)
      (ε : ℝ≥0∞) :=
  IsUniversalHash.of_card_div_le fun x y hxy => by
    let C : BitString s₁ → Circuit (fullSignature 2 Bool) n m :=
      fun u => (incidenceDetCircuit hn edgeMap hmemEdge (label u)).val
    have hC (u : BitString s₁) := (incidenceDetCircuit hn edgeMap hmemEdge (label u)).prop
    let S := Finset.univ.filter fun i => (x + y) i = true
    let D : BitString s₁ → Prop := fun u => IsEulerianEdgeSet edgeMap (S.image (label u))
    let W : BitString s₂ → Prop := fun w => ∀ j, (x + y) (sample w j) = false
    have hcoll (u : BitString s₁) (w : BitString s₂) :
        (b2CircuitAppendCoords (C u) (sample w)).eval fullInterpretation x =
            (b2CircuitAppendCoords (C u) (sample w)).eval fullInterpretation y ↔
          D u ∧ W w :=
      incidence_coll_iff edgeMap (hinjLabel u) (hC u).1 (fun _ _ => by simp) x y (sample w)
    have heqv :
        (#(Finset.univ.filter fun s : BitString (s₁ + s₂) =>
          (b2CircuitAppendCoords (C (fstBits s)) (sample (sndBits s))).eval fullInterpretation x =
          (b2CircuitAppendCoords (C (fstBits s)) (sample (sndBits s))).eval fullInterpretation y) :
          ℝ) / (Fintype.card (BitString (s₁ + s₂)) : ℝ) =
        (#(Finset.univ.filter fun p : BitString s₁ × BitString s₂ => D p.1 ∧ W p.2) : ℝ) /
        (Fintype.card (BitString s₁ × BitString s₂) : ℝ) := by
      congr 1
      · exact congrArg Nat.cast (card_equiv (Fin.appendEquiv s₁ s₂).symm fun s => by
          simp only [mem_filter, mem_univ, true_and]
          exact hcoll (fstBits s) (sndBits s))
      · exact congrArg Nat.cast (Fintype.card_congr (Fin.appendEquiv s₁ s₂).symm)
    rw [heqv, ← nnratCast_dens, dens_filter_fst_and_snd D W]
    by_cases hr : #S ≤ r
    · refine (NNRat.cast_le.mpr (mul_le_of_le_one_right (by positivity) dens_le_one)).trans ?_
      rw [nnratCast_dens]
      exact hsmall S (xorSupport_nonempty hxy) hr
    · refine (NNRat.cast_le.mpr (mul_le_of_le_one_left (by positivity) dens_le_one)).trans ?_
      rw [nnratCast_dens]
      exact hlarge (x + y) (lt_of_not_ge hr)

/-- Explicit binary-seeded incidence + coordinate-sampling `B₂` hash family built from a fixed
explicit edge map `edgeMap : Fin k → Sym2 (Fin m)` into a simple graph `G` on `Fin m`. -/
private noncomputable def explicitIncidenceHashB2 {n k m b s₁ s₂ r : ℕ}
    (hn : 1 ≤ n) {G : SimpleGraph (Fin m)} (edgeMap : Fin k → Sym2 (Fin m))
    (hmemEdge : ∀ e, edgeMap e ∈ G.edgeSet)
    (label : BitString s₁ → Fin n → Fin k) (hinjLabel : ∀ u, Function.Injective (label u))
    (sample : BitString s₂ → Fin b → Fin n) (ε : ℝ≥0)
    (hsmall : ∀ S : Finset (Fin n), S.Nonempty → #S ≤ r →
      (#{u : BitString s₁ | IsEulerianEdgeSet edgeMap (S.image (label u))} : ℝ) /
        Fintype.card (BitString s₁) ≤ ε)
    (hlarge : ∀ z : BitString n, r < weight z →
      (#{w : BitString s₂ | ∀ j, z (sample w j) = false} : ℝ) /
        Fintype.card (BitString s₂) ≤ ε) :
    ExplicitHashB2 n (m + b) (s₁ + s₂) (2 * n) ε where
  circuit s :=
    b2CircuitAppendCoords (incidenceDetCircuit hn edgeMap hmemEdge (label (fstBits s))).val
      (sample (sndBits s))
  size_le s :=
    (size_b2CircuitAppendCoords _ _).symm ▸
      (incidenceDetCircuit hn edgeMap hmemEdge (label (fstBits s))).prop.2
  universal :=
    explicitIncidenceHashB2_universal hn edgeMap hmemEdge label hinjLabel sample ε hsmall hlarge

end ExplicitIncidenceHash

/-! ### Section 3: Explicit sharp hash parameters, seed bounds, and `PolyTime` evaluator -/

section CLYFinalHash

/-- Bijection `Fin (p ^ 2) ≃ ZMod p × ZMod p` via `finProdFinEquiv.symm` and `ZMod.finEquiv`. -/
private def finSqEquiv (p : ℕ) [NeZero p] : Fin (p ^ 2) ≃ ZMod p × ZMod p :=
  ((finCongr (sq p)).trans finProdFinEquiv.symm).trans
    (Equiv.prodCongr (ZMod.finEquiv p).toEquiv (ZMod.finEquiv p).toEquiv)

private theorem finSqEquiv_symm_val (p : ℕ) [NeZero p] (uv : ZMod p × ZMod p) :
    ((finSqEquiv p).symm uv).val = uv.1.val * p + uv.2.val := by
  change (finProdFinEquiv ((ZMod.finEquiv p).symm uv.1, (ZMod.finEquiv p).symm uv.2)).val = _
  rw [finProdFinEquiv_apply_val, ZMod.val_finEquiv_symm, ZMod.val_finEquiv_symm]
  ring

/-- Maximum polylogarithmic output length `L ^ 2 / (1280 * LL)` of the explicit CLY22 Theorem 3.9
hash family, where `L = Nat.log 2 n` and `LL = Nat.log 2 L`. -/
@[expose] def clyPolylogMaxOutputLength (n : ℕ) : ℕ :=
  (Nat.log 2 n) ^ 2 / (1280 * Nat.log 2 (Nat.log 2 n))

/-- High-girth vertex count `m = n / L ^ 2` of the moderate-shrinkage stage. -/
@[expose] def clyModerateWidth (n : ℕ) : ℕ :=
  n / (Nat.log 2 n) ^ 2

/-- Average-degree parameter `d = 8 * L ^ 2 + 8` of the deterministic high-girth graph. -/
@[expose] def clyModerateDegree (n : ℕ) : ℕ :=
  8 * (Nat.log 2 n) ^ 2 + 8

/-- Target girth `g = L / (16 * LL) + 3` of the deterministic high-girth graph. -/
@[expose] def clyModerateGirth (n : ℕ) : ℕ :=
  Nat.log 2 n / (16 * Nat.log 2 (Nat.log 2 n)) + 3

/-- Weight cutoff `r = 48 * ℓ * L ^ 2` separating the small- and large-weight regimes. -/
@[expose] def clyModerateRadius (n ℓ : ℕ) : ℕ :=
  48 * ℓ * (Nat.log 2 n) ^ 2

/-- Number of expander-walk Feistel compositions `t = 8192 * (L + 3) * r + ℓ + 1`. -/
@[expose] def clyFeistelWalkSteps (n ℓ : ℕ) : ℕ :=
  8192 * (Nat.log 2 n + 3) * clyModerateRadius n ℓ + ℓ + 1

/-- Bit-width `2 * L + ℓ + 4` of each coefficient chunk in the `k`-wise coordinate sampler. -/
@[expose] def clyKwiseChunkWidth (n ℓ : ℕ) : ℕ :=
  2 * Nat.log 2 n + ℓ + 4

/-- Binary seed length of the expander-walk Feistel permutation stage. -/
@[expose] def clyFeistelSeedLen (n ℓ : ℕ) : ℕ :=
  feistelWalkSeedLen (3 * clyModerateRadius n ℓ) (Nat.log 2 n) (clyFeistelWalkSteps n ℓ)

/-- Binary seed length of the `k`-wise coordinate sampling stage. -/
@[expose] def clyKwiseSeedLen (n ℓ : ℕ) : ℕ :=
  2 * (ℓ + 1) * clyKwiseChunkWidth n ℓ

/-- Binary seed length of the moderate-shrinkage hash stage. -/
@[expose] def clyModerateSeedLen (n ℓ : ℕ) : ℕ :=
  clyFeistelSeedLen n ℓ + clyKwiseSeedLen n ℓ

/-- Total binary seed length of the explicit CLY22 Theorem 3.9 hash family `clyFinalHashB2`. -/
@[expose] def clyFinalSeedLen (n ℓ : ℕ) : ℕ :=
  clyModerateSeedLen n ℓ + expwSeedLen (clyModerateWidth n + clyModerateWidth n) ℓ

@[simp, scoped grind =]
theorem clyModerateSeedLen_eq (n ℓ : ℕ) :
    clyModerateSeedLen n ℓ = clyFeistelSeedLen n ℓ + clyKwiseSeedLen n ℓ := rfl

@[simp, scoped grind =]
theorem clyFinalSeedLen_eq (n ℓ : ℕ) :
    clyFinalSeedLen n ℓ =
      clyModerateSeedLen n ℓ + expwSeedLen (clyModerateWidth n + clyModerateWidth n) ℓ := rfl

/-- Explicit `O(ℓ * (Nat.log 2 n) ^ 3)` upper bound on `clyFinalSeedLen n ℓ`. -/
theorem clyFinalSeedLen_le {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n) :
    clyFinalSeedLen n ℓ ≤ 7000000 * ℓ * (Nat.log 2 n) ^ 3 := by
  let L := Nat.log 2 n
  have hL : 128 ≤ L := by nat_log
  have hℓL2 : ℓ ≤ L ^ 2 := hℓ_ub.trans (Nat.div_le_self _ _)
  have hL3 : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L (by omega)
  have hfeist : clyFeistelSeedLen n ℓ ≤ 6292336 * ℓ * L ^ 3 := by
    change 2 * (3 * (3 * (48 * ℓ * L ^ 2)) * L) +
        (2 * (8192 * (L + 3) * (48 * ℓ * L ^ 2) + ℓ + 1)) * 4 ≤ 6292336 * ℓ * L ^ 3
    have hL3_le : L + 3 ≤ 2 * L := by omega
    have h1 : (L + 3) * (48 * ℓ * L ^ 2) ≤ (2 * L) * (48 * ℓ * L ^ 2) :=
      Nat.mul_le_mul_right _ hL3_le
    nlinarith [Nat.mul_le_mul_left ℓ hL3]
  have hkwise : clyKwiseSeedLen n ℓ ≤ 8 * ℓ * L ^ 3 := by
    change 2 * (ℓ + 1) * (2 * L + ℓ + 4) ≤ 8 * ℓ * L ^ 3
    have h1 : 2 * (ℓ + 1) ≤ 4 * ℓ := by omega
    have h2 : 2 * L + ℓ + 4 ≤ 2 * L ^ 3 := by
      have : L ^ 2 ≤ L ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith
    have := Nat.mul_le_mul h1 h2
    linarith
  have hexpw : expwSeedLen (clyModerateWidth n + clyModerateWidth n) ℓ ≤ 16 * ℓ * L ^ 3 := by
    have hmb : clyModerateWidth n + clyModerateWidth n ≤ n := by
      have hL2 : 2 ≤ L ^ 2 := by nlinarith
      have hdiv : clyModerateWidth n * L ^ 2 ≤ n := Nat.div_mul_le_self n _
      nlinarith [Nat.mul_le_mul_left (clyModerateWidth n) hL2]
    have hlog : Nat.log 2 (10 * (clyModerateWidth n + clyModerateWidth n) + 1) ≤ L + 5 := by
      have hle : 10 * (clyModerateWidth n + clyModerateWidth n) + 1 ≤ 11 * n := by omega
      exact (Nat.log_mono_right hle).trans (by nat_log)
    have hle := expwSeedLen_le (clyModerateWidth n + clyModerateWidth n) ℓ
    nlinarith [Nat.mul_le_mul_left ℓ hL3, Nat.le_mul_of_pos_left L (by omega : 0 < ℓ)]
  have hsum : clyFinalSeedLen n ℓ = clyFeistelSeedLen n ℓ + clyKwiseSeedLen n ℓ +
      expwSeedLen (clyModerateWidth n + clyModerateWidth n) ℓ := rfl
  rw [hsum]
  dsimp only [L] at hfeist hkwise hexpw
  linarith

/-- Product bound `clyFinalSeedLen n ℓ * LL ≤ 5500 * L ^ 5`, showing `clyFinalSeedLen n ℓ = o(L^5)`.
-/
private theorem clyFinalSeedLen_mul_logLog_le {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n) :
    clyFinalSeedLen n ℓ * Nat.log 2 (Nat.log 2 n) ≤ 5500 * (Nat.log 2 n) ^ 5 := by
  let L := Nat.log 2 n
  let LL := Nat.log 2 L
  have hs := clyFinalSeedLen_le hn hℓ1 hℓ_ub
  have hmul : ℓ * (1280 * LL) ≤ L ^ 2 :=
    (Nat.mul_le_mul_right _ hℓ_ub).trans (Nat.div_mul_le_self _ _)
  have h1280 : 1280 * (clyFinalSeedLen n ℓ * LL) ≤ 1280 * (5500 * L ^ 5) := by
    calc 1280 * (clyFinalSeedLen n ℓ * LL)
        = clyFinalSeedLen n ℓ * (1280 * LL) := by ring
      _ ≤ (7000000 * ℓ * L ^ 3) * (1280 * LL) := Nat.mul_le_mul_right _ hs
      _ = 7000000 * (ℓ * (1280 * LL)) * L ^ 3 := by ring
      _ ≤ 7000000 * L ^ 2 * L ^ 3 := by gcongr
      _ = 7000000 * L ^ 5 := by ring
      _ ≤ 1280 * (5500 * L ^ 5) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h1280 (by decide)

/-- **Asymptotic seed-length bound (`o(log ^ 5 n)`):** for any output-length sequence `ℓ` eventually
satisfying `1 ≤ ℓ n ≤ clyPolylogMaxOutputLength n`, the binary seed length `clyFinalSeedLen n (ℓ n)`
is `o((Nat.log 2 n) ^ 5)`. -/
theorem clyFinalSeedLen_isLittleO_log_pow_five {ℓ : ℕ → ℕ}
    (hℓ : ∀ᶠ n in Filter.atTop, 1 ≤ ℓ n ∧ ℓ n ≤ clyPolylogMaxOutputLength n) :
    Asymptotics.IsLittleO Filter.atTop
      (fun n => (clyFinalSeedLen n (ℓ n) : ℝ))
      (fun n => ((Nat.log 2 n : ℝ) ^ 5)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨K, hK⟩ := exists_nat_gt (5500 / c)
  let N₀ := max (2 ^ 128) (2 ^ (2 ^ max K 7))
  filter_upwards [hℓ, Filter.eventually_ge_atTop N₀] with n ⟨hℓ1, hℓub⟩ hn
  have hn128 : 2 ^ 128 ≤ n := (le_max_left _ _).trans hn
  have hnK : 2 ^ (2 ^ max K 7) ≤ n := (le_max_right _ _).trans hn
  have hL_ge : 2 ^ max K 7 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hnK
  have hLL_ge : max K 7 ≤ Nat.log 2 (Nat.log 2 n) := Nat.le_log_of_pow_le (by decide) hL_ge
  have hLL_pos : (0 : ℝ) < (Nat.log 2 (Nat.log 2 n) : ℝ) := by
    exact_mod_cast (show 0 < Nat.log 2 (Nat.log 2 n) by omega)
  have hbound : (clyFinalSeedLen n (ℓ n) : ℝ) * (Nat.log 2 (Nat.log 2 n) : ℝ) ≤
      5500 * (Nat.log 2 n : ℝ) ^ 5 := by
    exact_mod_cast clyFinalSeedLen_mul_logLog_le hn128 hℓ1 hℓub
  have h5500 : (5500 : ℝ) ≤ c * (Nat.log 2 (Nat.log 2 n) : ℝ) := by
    have hK_le : (K : ℝ) ≤ (Nat.log 2 (Nat.log 2 n) : ℝ) := by
      exact_mod_cast (le_max_left K 7).trans hLL_ge
    have h1 : 5500 / c < (Nat.log 2 (Nat.log 2 n) : ℝ) := hK.trans_le hK_le
    linarith [(div_lt_iff₀ hc).mp h1]
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  have hmul : (clyFinalSeedLen n (ℓ n) : ℝ) * (Nat.log 2 (Nat.log 2 n) : ℝ) ≤
      (c * (Nat.log 2 n : ℝ) ^ 5) * (Nat.log 2 (Nat.log 2 n) : ℝ) := by
    calc (clyFinalSeedLen n (ℓ n) : ℝ) * (Nat.log 2 (Nat.log 2 n) : ℝ)
        ≤ 5500 * (Nat.log 2 n : ℝ) ^ 5 := hbound
      _ ≤ (c * (Nat.log 2 (Nat.log 2 n) : ℝ)) * (Nat.log 2 n : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right h5500 (by positivity)
      _ = (c * (Nat.log 2 n : ℝ) ^ 5) * (Nat.log 2 (Nat.log 2 n) : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hLL_pos

/-! #### Numerical parameter & error lemmas for `clyModerateHashB2` and `clyFinalHashB2` -/

private theorem detector_radius_le {L LL ℓ : ℕ} (hLL : 7 ≤ LL)
    (hℓ : ℓ ≤ L ^ 2 / (1280 * LL)) :
    128 * (48 * ℓ * L ^ 2) ≤ L ^ 4 := by
  have h := (Nat.mul_le_mul_right _ hℓ).trans (Nat.div_mul_le_self (L ^ 2) (1280 * LL))
  have h1 := Nat.mul_le_mul_left ℓ (show 128 * 48 ≤ 1280 * LL by omega)
  nlinarith [Nat.mul_le_mul_right (L ^ 2) (h1.trans h)]

private theorem pow_sixteen_mul_le_two_pow {L : ℕ} (hL : 128 ≤ L) :
    (96 * (L ^ 4) ^ 2) ^ 2 ≤ 2 ^ L := by
  have hmain : ∀ k, 128 ≤ k → 9216 * k ^ 16 ≤ 2 ^ k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have hratio : (m + 1) ^ 16 ≤ 2 * m ^ 16 := by
        have h1 : 128 * (m + 1) ≤ 129 * m := by omega
        have h2 : (128 * (m + 1)) ^ 16 ≤ (129 * m) ^ 16 := Nat.pow_le_pow_left h1 16
        rw [mul_pow, mul_pow] at h2
        have h3 : 129 ^ 16 ≤ 2 * 128 ^ 16 := by decide
        have h4 : 128 ^ 16 * (m + 1) ^ 16 ≤ 128 ^ 16 * (2 * m ^ 16) := by
          calc 128 ^ 16 * (m + 1) ^ 16 ≤ 129 ^ 16 * m ^ 16 := h2
            _ ≤ (2 * 128 ^ 16) * m ^ 16 := Nat.mul_le_mul_right _ h3
            _ = 128 ^ 16 * (2 * m ^ 16) := by ring
        exact Nat.le_of_mul_le_mul_left h4 (by decide)
      calc 9216 * (m + 1) ^ 16 ≤ 9216 * (2 * m ^ 16) := Nat.mul_le_mul_left _ hratio
        _ = 2 * (9216 * m ^ 16) := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ']
  have heq : (96 * (L ^ 4) ^ 2) ^ 2 = 9216 * L ^ 16 := by ring
  rw [heq]
  exact hmain L hL

private theorem pow_four_mul_le_two_pow_half {L : ℕ} (hL : 128 ≤ L) :
    288 * L ^ 4 ≤ 2 ^ (L - (L / 2 + 2)) := by
  have h1 := pow_sixteen_mul_le_two_pow hL
  have h2 : (288 * L ^ 4) ^ 2 * 2 ^ 6 ≤ (96 * (L ^ 4) ^ 2) ^ 2 := by
    have : 288 ^ 2 * 64 ≤ 96 ^ 2 * 128 ^ 8 := by decide
    have hL8 : 128 ^ 8 ≤ L ^ 8 := Nat.pow_le_pow_left hL 8
    calc (288 * L ^ 4) ^ 2 * 2 ^ 6 = (288 ^ 2 * 64) * L ^ 8 := by ring
      _ ≤ (96 ^ 2 * 128 ^ 8) * L ^ 8 := Nat.mul_le_mul_right _ this
      _ ≤ (96 ^ 2 * L ^ 8) * L ^ 8 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hL8)
      _ = (96 * (L ^ 4) ^ 2) ^ 2 := by ring
  have h3 : (288 * L ^ 4) ^ 2 * 2 ^ 6 ≤ 2 ^ (2 * (L - (L / 2 + 2))) * 2 ^ 6 := by
    refine (h2.trans h1).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h4 := Nat.le_of_mul_le_mul_right h3 (by decide : 0 < 2 ^ 6)
  rw [Nat.pow_mul'] at h4
  exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h4

/-- Total-variation bound per walk step for `vertexFeistelPerm` under the CLY22 moderate-hash
parameters (`≤ 1 / 16`). -/
private theorem cly_feistel_step_dist_le {n ℓ p : ℕ} (hn : 2 ^ 128 ≤ n)
    (hℓ : ℓ ≤ clyPolylogMaxOutputLength n) (hnp2 : n < p ^ 2) (hp_ub : p ≤ 2 * Nat.sqrt n) :
    let L := Nat.log 2 n
    let r := clyModerateRadius n ℓ
    (3 * ((3 * r : ℕ) : ℝ)) * p / (2 ^ L : ℝ) +
      2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2 ≤ 1 / 16 := by
  intro L r
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ Nat.log 2 L := by nat_log
  have h2L : 2 ^ L ≤ n := by nat_log
  have hnlt : n < 2 ^ (L + 1) := by nat_log
  have hr : 128 * r ≤ L ^ 4 := detector_radius_le hLL hℓ
  have hrL4 : r ≤ L ^ 4 := by omega
  have hp_pos : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by nlinarith)
  have htermA : (3 * ((3 * r : ℕ) : ℝ)) * p / (2 ^ L : ℝ) ≤ 1 / 32 := by
    have hsqrt : Nat.sqrt n ≤ 2 ^ (L / 2 + 1) := (Nat.sqrt_lt'.mpr <| by
      have hpow : 2 ^ (L + 1) ≤ (2 ^ (L / 2 + 1)) ^ 2 := by
        rw [sq, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      omega).le
    have hp2 : p ≤ 2 ^ (L / 2 + 2) := by
      have := hp_ub.trans (Nat.mul_le_mul_left 2 hsqrt)
      simpa [pow_succ'] using this
    have hnat : 32 * (9 * r * p) ≤ 2 ^ L := by
      have h1 : 288 * L ^ 4 ≤ 2 ^ (L - (L / 2 + 2)) := pow_four_mul_le_two_pow_half hL
      calc 32 * (9 * r * p) = 288 * r * p := by ring
        _ ≤ 288 * L ^ 4 * 2 ^ (L / 2 + 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 288 hrL4) hp2
        _ ≤ 2 ^ (L - (L / 2 + 2)) * 2 ^ (L / 2 + 2) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ L := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul]
    have hcast : (32 * (9 * r * p) : ℝ) ≤ (2 : ℝ) ^ L := by exact_mod_cast hnat
    cast_linarith
  have htermBC : 2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2 ≤ 1 / 32 := by
    have hch : (r.choose 2 : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow r 2
    have hdiv : (r.choose 2 : ℝ) / p ^ 2 ≤ (r.choose 2 : ℝ) / p :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith)
    have hnat : 96 * r ^ 2 ≤ p := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      refine le_trans ?_ hnp2.le
      have h1 : (96 * (L ^ 4) ^ 2) ^ 2 ≤ 2 ^ L := pow_sixteen_mul_le_two_pow hL
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_left 96 (Nat.pow_le_pow_left hrL4 2)) 2).trans
        (h1.trans h2L)
    have h3 : 3 * (r : ℝ) ^ 2 / p ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num), one_mul]
      cast_linarith only [hnat]
    have hsum : 2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2 ≤ 3 * (r : ℝ) ^ 2 / p := by
      have hadd : 2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p = 3 * (r.choose 2 : ℝ) / p := by
        ring
      have h1 : 2 * (r.choose 2 : ℝ) / p + (r.choose 2 : ℝ) / p ^ 2 ≤
          3 * (r.choose 2 : ℝ) / p := by linarith
      exact h1.trans (by gcongr)
    exact hsum.trans h3
  linarith

/-- Spectral walk-error tail bound for `clyFeistelWalkSteps`: the `t`-step decay term is at most
`Real.exp (-ℓ / 20480)`. -/
private theorem cly_feistel_walk_error_le {n ℓ p : ℕ} (hp2_ub : p ^ 2 ≤ 4 * n) :
    (1 - (1 : ℝ) / 16384) ^ clyFeistelWalkSteps n ℓ *
        Real.sqrt ((p ^ 2 : ℝ) ^ clyModerateRadius n ℓ) ≤
      Real.exp (-(ℓ : ℝ) / 20480) := by
  let L := Nat.log 2 n
  let r := clyModerateRadius n ℓ
  let t := clyFeistelWalkSteps n ℓ
  change (1 - (1 : ℝ) / 16384) ^ t * Real.sqrt ((p ^ 2 : ℝ) ^ r) ≤ Real.exp (-(ℓ : ℝ) / 20480)
  have hnlt : n < 2 ^ (L + 1) := by nat_log
  have hp2_lt : p ^ 2 ≤ 2 ^ (L + 3) := by
    have : 4 * n ≤ 4 * 2 ^ (L + 1) := Nat.mul_le_mul_left 4 hnlt.le
    calc p ^ 2 ≤ 4 * n := hp2_ub
      _ ≤ 4 * 2 ^ (L + 1) := this
      _ = 2 ^ (L + 3) := by rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]; ring_nf
  have hsqrt : Real.sqrt ((p ^ 2 : ℝ) ^ r) ≤ Real.exp (((L + 3) * r : ℝ) / 2) := by
    have h1 : (p ^ 2 : ℝ) ^ r ≤ (2 : ℝ) ^ ((L + 3) * r) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hp2_lt) r
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have h3 : (2 : ℝ) ^ ((L + 3) * r) ≤ Real.exp (((L + 3) * r : ℕ) : ℝ) := by
      calc (2 : ℝ) ^ ((L + 3) * r) ≤ (Real.exp 1) ^ ((L + 3) * r) :=
            pow_le_pow_left₀ (by norm_num) h2 _
        _ = Real.exp (((L + 3) * r : ℕ) : ℝ) := by rw [← Real.exp_natCast_mul, mul_one]
    have h4 : Real.sqrt (Real.exp (((L + 3) * r : ℕ) : ℝ)) =
        Real.exp (((L + 3) * r : ℝ) / 2) := by
      rw [Real.sqrt_eq_iff_eq_sq (Real.exp_nonneg _) (Real.exp_nonneg _), ← Real.exp_natCast_mul]
      congr 1; push_cast; ring
    exact (Real.sqrt_le_sqrt (h1.trans h3)).trans_eq h4
  have hpow : (1 - (1 : ℝ) / 16384) ^ t ≤ Real.exp (-(t : ℝ) / 16384) := by
    have h1 : 1 - (1 : ℝ) / 16384 ≤ Real.exp (-(1 : ℝ) / 16384) := by
      linarith [Real.add_one_le_exp (-(1 : ℝ) / 16384)]
    calc (1 - (1 : ℝ) / 16384) ^ t ≤ (Real.exp (-(1 : ℝ) / 16384)) ^ t :=
          pow_le_pow_left₀ (by norm_num) h1 t
      _ = Real.exp (-(t : ℝ) / 16384) := by rw [← Real.exp_natCast_mul]; congr 1; ring
  calc (1 - (1 : ℝ) / 16384) ^ t * Real.sqrt ((p ^ 2 : ℝ) ^ r)
      ≤ Real.exp (-(t : ℝ) / 16384) * Real.exp (((L + 3) * r : ℝ) / 2) :=
        mul_le_mul hpow hsqrt (Real.sqrt_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (-(t : ℝ) / 16384 + ((L + 3) * r : ℝ) / 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
        apply Real.exp_le_exp.mpr
        have ht_eq : (t : ℝ) = 8192 * ((L : ℝ) + 3) * r + ℓ + 1 := by
          dsimp only [t, clyFeistelWalkSteps, L, r]; push_cast; ring
        rw [ht_eq]
        have : (0 : ℝ) ≤ ℓ := by positivity
        linarith

private theorem cly_kwise_error_le {n ℓ q : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n) (hq_ub : q ≤ 2 * n) :
    2 * ((1 : ℝ) / 2) ^ (ℓ + 1) +
      (2 * (ℓ + 1) : ℝ) * q / (2 ^ clyKwiseChunkWidth n ℓ : ℝ) ≤
      2 * Real.exp (-(ℓ : ℝ) / 20480) := by
  let L := Nat.log 2 n
  have hL : 128 ≤ L := by nat_log
  have hℓL2 : ℓ ≤ L ^ 2 := hℓ_ub.trans (Nat.div_le_self _ _)
  have h2n : 2 * n ≤ 2 ^ (L + 2) := by nat_log
  have hfirst : 2 * ((1 : ℝ) / 2) ^ (ℓ + 1) ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
    rw [pow_succ', ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
      one_div, inv_pow, neg_div, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) (real_exp_div_le_two_pow ℓ)
  have hsecond : (2 * (ℓ + 1) : ℝ) * q / (2 ^ clyKwiseChunkWidth n ℓ : ℝ) ≤
      Real.exp (-(ℓ : ℝ) / 20480) := by
    have hcoeff : 2 * (ℓ + 1) ≤ 2 ^ L := by
      have h1 : 4 * L ^ 2 ≤ 2 ^ L := by
        have h16 := pow_sixteen_mul_le_two_pow hL
        have : 4 * L ^ 2 ≤ (96 * (L ^ 4) ^ 2) ^ 2 := by
          have : L ^ 2 ≤ L ^ 16 := Nat.pow_le_pow_right (by omega) (by decide)
          have heq : (96 * (L ^ 4) ^ 2) ^ 2 = 9216 * L ^ 16 := by ring
          omega
        exact this.trans h16
      nlinarith
    have hprod : 2 * (ℓ + 1) * q ≤ 2 ^ (2 * L + 2) := by
      calc 2 * (ℓ + 1) * q ≤ 2 ^ L * (2 * n) := Nat.mul_le_mul hcoeff hq_ub
        _ ≤ 2 ^ L * 2 ^ (L + 2) := Nat.mul_le_mul_left _ h2n
        _ = 2 ^ (2 * L + 2) := by rw [← pow_add]; congr 1; omega
    have hdiv : (2 * (ℓ + 1) : ℝ) * q / (2 ^ (2 * L + ℓ + 4) : ℝ) ≤ ((2 : ℝ) ^ ℓ)⁻¹ := by
      rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have hcast : (2 * (ℓ + 1) : ℝ) * q ≤ (2 : ℝ) ^ (2 * L + 2) := by exact_mod_cast hprod
      have hpow : (2 : ℝ) ^ (2 * L + 2) * (2 : ℝ) ^ ℓ ≤ (2 : ℝ) ^ (2 * L + ℓ + 4) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact (mul_le_mul_of_nonneg_right hcast (by positivity)).trans hpow
    have hinv : ((2 : ℝ) ^ ℓ)⁻¹ ≤ Real.exp (-(ℓ : ℝ) / 20480) := by
      rw [neg_div, Real.exp_neg]
      exact inv_anti₀ (Real.exp_pos _) (real_exp_div_le_two_pow ℓ)
    exact hdiv.trans hinv
  linarith

private theorem cly_moderate_params {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ) :
    let m := clyModerateWidth n
    let d := clyModerateDegree n
    let g := clyModerateGirth n
    let p := Cslib.bertrandPrime (Nat.sqrt n)
    let q := Cslib.bertrandPrime n
    0 < m ∧ m + m ≤ n ∧ 3 ≤ g ∧
      p.Prime ∧ n < p ^ 2 ∧ p ^ 2 ≤ 4 * n ∧ p ≤ 2 * Nat.sqrt n ∧
      q.Prime ∧ n < q ∧ q ≤ 2 * n ∧
      m ≤ q ∧ 12 * (ℓ + 1) * n ≤ m * clyModerateRadius n ℓ ∧
      p ^ 2 ≤ d * m / 2 ∧ (2 * d + 1) ^ (g - 2) ≤ m / 2 := by
  intro m d g p q
  let L := Nat.log 2 n
  let LL := Nat.log 2 L
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ LL := by nat_log
  have hpos : 0 < n := by positivity
  have hL4 : 4 * L ^ 4 ≤ n := four_mul_log_pow_four_le hn
  have hm_ge : L ^ 2 ≤ m := (Nat.le_div_iff_mul_le (by positivity)).mpr (by nlinarith)
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_ge
  have hlo : m * L ^ 2 ≤ n := Nat.div_mul_le_self n _
  have hhi : n < m * L ^ 2 + L ^ 2 := Nat.lt_div_mul_add (by positivity)
  have hn2 : n ≤ 2 * (m * L ^ 2) := by nlinarith
  have hmb : m + m ≤ n := by nlinarith [Nat.mul_le_mul_left m (show 2 ≤ L ^ 2 by nlinarith)]
  obtain ⟨hp_prime, hsqrt_lt, hp_ub⟩ := Cslib.bertrandPrime_spec (Nat.sqrt_pos.mpr hpos).ne'
  obtain ⟨hq_prime, hn_lt_q, hq_ub⟩ := Cslib.bertrandPrime_spec hpos.ne'
  have hnp2 : n < p ^ 2 :=
    (Nat.lt_succ_sqrt n).trans_le (by simpa only [sq] using Nat.mul_le_mul hsqrt_lt hsqrt_lt)
  have hp2_ub : p ^ 2 ≤ 4 * n := (Nat.pow_le_pow_left hp_ub 2).trans (by
    have := Nat.sqrt_le n; nlinarith)
  have hbr : 12 * (ℓ + 1) * n ≤ m * clyModerateRadius n ℓ := by
    change 12 * (ℓ + 1) * n ≤ m * (48 * ℓ * L ^ 2)
    have := Nat.mul_le_mul (show 12 * (ℓ + 1) ≤ 24 * ℓ by omega) hn2
    nlinarith only [this]
  have hEdm : p ^ 2 ≤ d * m / 2 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    change p ^ 2 * 2 ≤ (8 * L ^ 2 + 8) * m
    nlinarith
  have hball : (2 * d + 1) ^ (g - 2) ≤ m / 2 := by
    apply sharp_ball_bound hn
    · change 2 * (8 * L ^ 2 + 8) + 1 ≤ 32 * L ^ 2; nlinarith
    · exact Nat.add_le_add_right
        (Nat.div_le_div_left (by omega : 8 * LL ≤ 16 * LL) (by omega : 0 < 8 * LL)) 1
  exact ⟨hm_pos, hmb, Nat.le_add_left 3 _, hp_prime, hnp2, hp2_ub, hp_ub,
    hq_prime, hn_lt_q, hq_ub, (Nat.div_le_self n _).trans hn_lt_q.le, hbr, hEdm, hball⟩

private theorem clyModerate_small_prob_le {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n) :
    let m := clyModerateWidth n
    let d := clyModerateDegree n
    let g := clyModerateGirth n
    let p := Cslib.bertrandPrime (Nat.sqrt n)
    let r := clyModerateRadius n ℓ
    let L := Nat.log 2 n
    let t := clyFeistelWalkSteps n ℓ
    have hP := cly_moderate_params hn hℓ1
    have : NeZero p := ⟨hP.2.2.2.1.pos.ne'⟩
    ∀ S : Finset (Fin n), S.Nonempty → #S ≤ r →
      (#{u : BitString (clyFeistelSeedLen n ℓ) |
          IsEulerianEdgeSet (greedyHighGirthEdgeMap m d g (p ^ 2) hP.1)
            (S.image fun i => (finSqEquiv p).symm (feistelWalkPerm p (3 * r) L t u
              (finSqEquiv p (Fin.castLE hP.2.2.2.2.1.le i))))} : ℝ) /
        Fintype.card (BitString (clyFeistelSeedLen n ℓ)) ≤
      (⟨2 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩ : ℝ≥0) := by
  intro m d g p r L t hP _ S hSne hSr
  obtain ⟨hm_pos, _, hg3, hp_prime, hnp2, hp2_ub, hp_ub, _, _, _, _, _, hEdm, hball⟩ := hP
  have : Fact p.Prime := ⟨hp_prime⟩
  have hG := greedyHighGirthEdges_spec hm_pos hg3 hball hEdm
  have hδ := cly_feistel_step_dist_le hn hℓ_ub hnp2 hp_ub
  have hwalk := feistelWalkPerm_eulerian_prob_le (p := p) (r_bound := r) (rPoly := 3 * r)
    (chunk := L) (t := t) (finSqEquiv p) hG.2.2.2.1 hG.2.2.2.2.1 hG.2.2.2.2.2
    (hSne.map (f := Fin.castLEEmb hnp2.le)) (by rwa [card_map]) le_rfl hδ
  simp only [Finset.map_eq_image, Finset.image_image, Fin.coe_castLEEmb, Function.comp_def] at hwalk
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ Nat.log 2 L := by nat_log
  have hmul : ℓ * (1280 * Nat.log 2 L) ≤ L ^ 2 :=
    (Nat.mul_le_mul_right _ hℓ_ub).trans (Nat.div_mul_le_self _ _)
  obtain ⟨hle, hexp⟩ := detector_girth_bounds (by omega : 2 ≤ L)
    (by omega : 0 < 16 * Nat.log 2 L) ((Nat.mul_le_mul_left ℓ (by omega)).trans hmul)
  have ht1 : 1 / (((p ^ 2 - r + (g - 1) / 2).choose ((g - 1) / 2) : ℕ) : ℝ) ≤
      Real.exp (-(ℓ : ℝ) / 20480) := by
    refine detector_error_le hn hle hexp ?_
    have hr4 : 128 * r ≤ L ^ 4 := detector_radius_le hLL hℓ_ub
    have h4 : 4 * L ^ 4 ≤ n := four_mul_log_pow_four_le hn
    have h2r : 2 * r ≤ n := by nlinarith
    change n < p ^ 2 at hnp2
    omega
  have ht2 : (1 - (1 : ℝ) / 16384) ^ t * Real.sqrt ((p ^ 2 : ℝ) ^ r) ≤
      Real.exp (-(ℓ : ℝ) / 20480) := cly_feistel_walk_error_le (ℓ := ℓ) hp2_ub
  exact hwalk.trans
    ((add_le_add ht1 ht2).trans_eq (show _ = 2 * Real.exp (-(ℓ : ℝ) / 20480) by ring))

private theorem clyModerate_large_prob_le {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n) :
    ∀ z : BitString n, clyModerateRadius n ℓ < weight z →
      (#{w : BitString (clyKwiseSeedLen n ℓ) | ∀ j : Fin (clyModerateWidth n),
          z (kwiseBitsCoord (n := n) (b := clyModerateWidth n) (k := 2 * (ℓ + 1))
            (chunk := clyKwiseChunkWidth n ℓ) (Cslib.bertrandPrime n) (by omega) w j) =
            false} : ℝ) /
        Fintype.card (BitString (clyKwiseSeedLen n ℓ)) ≤
      (⟨2 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩ : ℝ≥0) := by
  intro z hz
  obtain ⟨_, _, _, _, _, _, _, hq_prime, hn_lt_q, hq_ub, hmq, hbr, _, _⟩ :=
    cly_moderate_params hn hℓ1
  have : Fact (Cslib.bertrandPrime n).Prime := ⟨hq_prime⟩
  have hkw := kwiseBitsCoord_miss_prob_le (n := n) (b := clyModerateWidth n)
    (q := Cslib.bertrandPrime n) (m_ind := ℓ + 1) (chunk := clyKwiseChunkWidth n ℓ)
    (r := clyModerateRadius n ℓ) (by omega) hmq hn_lt_q.le hq_ub hz.le hbr
  push_cast at hkw
  exact hkw.trans (cly_kwise_error_le hn hℓ1 hℓ_ub hq_ub)

/-- **Explicit binary-seeded moderate-shrinkage `B₂` hash family:** combines
`greedyHighGirthEdges`, `feistelWalkPerm`, and `kwiseBitsCoord` into an `ExplicitHashB2` family of
size `2 * n`, output length `2 * (n / L ^ 2)`, binary seed length `clyModerateSeedLen n ℓ`, and
collision probability at most `2 * Real.exp (-ℓ / 20480)`. -/
noncomputable def clyModerateHashB2 (n ℓ : ℕ) (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n) :
    ExplicitHashB2 n (clyModerateWidth n + clyModerateWidth n) (clyModerateSeedLen n ℓ) (2 * n)
      ⟨2 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩ :=
  match cly_moderate_params hn hℓ1 with
  | ⟨hm_pos, _, hg3, hp_prime, hnp2, _, _, _, _, _, _, _, hEdm, hball⟩ =>
    let _ : NeZero (Cslib.bertrandPrime (Nat.sqrt n)) := ⟨hp_prime.pos.ne'⟩
    let hG := greedyHighGirthEdges_spec hm_pos hg3 hball hEdm
    let e := finSqEquiv (Cslib.bertrandPrime (Nat.sqrt n))
    explicitIncidenceHashB2 (r := clyModerateRadius n ℓ) (by omega)
      (greedyHighGirthEdgeMap (clyModerateWidth n) (clyModerateDegree n) (clyModerateGirth n)
        (Cslib.bertrandPrime (Nat.sqrt n) ^ 2) hm_pos)
      hG.2.2.2.2.2
      (fun s i => e.symm (feistelWalkPerm (Cslib.bertrandPrime (Nat.sqrt n))
        (3 * clyModerateRadius n ℓ) (Nat.log 2 n) (clyFeistelWalkSteps n ℓ) s
        (e (Fin.castLE hnp2.le i))))
      (fun s => e.symm.injective.comp ((feistelWalkPerm _ _ _ _ s).injective.comp
        (e.injective.comp (Fin.castLE_injective hnp2.le))))
      (kwiseBitsCoord (n := n) (b := clyModerateWidth n) (k := 2 * (ℓ + 1))
        (chunk := clyKwiseChunkWidth n ℓ) (Cslib.bertrandPrime n) (by omega))
      ⟨2 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩
      (clyModerate_small_prob_le hn hℓ1 hℓ_ub)
      (clyModerate_large_prob_le hn hℓ1 hℓ_ub)

private theorem clyFinal_err_le (ℓ : ℕ) :
    (⟨2 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩ : ℝ≥0) +
        ⟨(1 - (1 : ℝ) / 20480) ^ ℓ, pow_nonneg (by norm_num) ℓ⟩ ≤
      ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩ := by
  apply NNReal.coe_le_coe.mp
  change 2 * Real.exp (-(ℓ : ℝ) / 20480) + (1 - (1 : ℝ) / 20480) ^ ℓ ≤
    3 * Real.exp (-(ℓ : ℝ) / 20480)
  linarith [expanderWalk_error_le ℓ]

/-- Fixed-`(n, ℓ)` explicit binary-seeded `B₂` hash family after CLY22 Construction 5 (intermediate
step toward `#14011`): composes `clyModerateHashB2` with `explicitExpanderWalkHashB2`, achieving
concrete binary seed type `BitString (clyFinalSeedLen n ℓ)`, `B₂` circuit size
`2 * n + 2 * clyModerateWidth n * ℓ + 1`, and collision probability
`≤ 3 * Real.exp (-ℓ / 20480)`. See `clyFinalSeedLen_le` and `clyFinalSeedLen_isLittleO_log_pow_five`
for the seed-length bounds and `clyFinalHashB2_asymptotic_step` for the combined asymptotic step. -/
noncomputable def clyFinalHashB2 (n ℓ : ℕ) (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n) :
    ExplicitHashB2 n ℓ (clyFinalSeedLen n ℓ)
      (2 * n + 2 * clyModerateWidth n * ℓ + 1)
      ⟨3 * Real.exp (-(ℓ : ℝ) / 20480), by positivity⟩ :=
  ((explicitExpanderWalkHashB2 (clyModerateWidth n + clyModerateWidth n) ℓ hℓ1).comp
    (clyModerateHashB2 n ℓ hn hℓ1 hℓ_ub)).weaken
    (by rw [← two_mul (clyModerateWidth n), ← Nat.add_assoc])
    (clyFinal_err_le ℓ)

/-! #### Uniform executable evaluators & `ComputableInPolyTime` certificates -/

/-- Feistel-permuted edge list computed in the first stage of `clyModerateHashEval`. -/
@[expose] def clyModerateMappedEdges (n ℓ : ℕ) (seed : List Bool) : List (ℕ × ℕ) :=
  let p := Cslib.bertrandPrime (Nat.sqrt n)
  let edges := greedyHighGirthEdges (clyModerateWidth n) (clyModerateDegree n)
    (clyModerateGirth n) (p ^ 2)
  let seedF := seed.take (clyFeistelSeedLen n ℓ)
  let pMax := max p 1
  (List.range n).map fun i =>
    let uv := feistelWalkPermEval p (3 * clyModerateRadius n ℓ) (Nat.log 2 n)
      (clyFeistelWalkSteps n ℓ) seedF (i / pMax, i % pMax)
    edges.getD (uv.1 * p + uv.2) (0, 0)

/-- Incidence-parity half of `clyModerateHashEval` given the precomputed mapped edge list. -/
@[expose] def clyModerateOut1 (n : ℕ) (mappedEdges : List (ℕ × ℕ)) (x : List Bool) : List Bool :=
  let m := clyModerateWidth n
  let mMax := max m 1
  (List.range m).map fun v =>
    (List.range n).foldl (fun acc i =>
      let e := mappedEdges.getD i (0, 0)
      xor acc (((e.1 % mMax == v) || (e.2 % mMax == v)) && x.getD i false)) false

/-- Coordinate-sampling (`k`-wise) half of `clyModerateHashEval`. -/
@[expose] def clyModerateOut2 (n ℓ : ℕ) (seed x : List Bool) : List Bool :=
  let coeffs := extractKwiseCoeffs (2 * (ℓ + 1)) (clyKwiseChunkWidth n ℓ)
    (seed.drop (clyFeistelSeedLen n ℓ))
  (List.range (clyModerateWidth n)).map fun j =>
    x.getD ((Polynomial.evalCoeffListMod (Cslib.bertrandPrime n) j coeffs) % max n 1) false

/-- Executable evaluator for `clyModerateHashB2`: computes `clyModerateMappedEdges`, forms the
`m` incidence parities via `clyModerateOut1`, and appends the `m` `k`-wise sampled coordinates
via `clyModerateOut2`. -/
@[expose] def clyModerateHashEval (n ℓ : ℕ) (seed x : List Bool) : List Bool :=
  clyModerateOut1 n (clyModerateMappedEdges n ℓ seed) x ++ clyModerateOut2 n ℓ seed x

/-- Executable evaluator for the full explicit sharp `B₂` hash family `clyFinalHashB2`. -/
@[expose] def clyFinalHashEval (n ℓ : ℕ) (seed x : List Bool) : List Bool :=
  let sMod := clyModerateSeedLen n ℓ
  let mid := clyModerateHashEval n ℓ (seed.take sMod) x
  expwHashEval (clyModerateWidth n + clyModerateWidth n) ℓ (seed.drop sMod) mid

/-- Output length of `clyModerateHashEval` is `2 * clyModerateWidth n`. -/
@[simp, scoped grind =]
theorem length_clyModerateHashEval (n ℓ : ℕ) (seed x : List Bool) :
    (clyModerateHashEval n ℓ seed x).length = clyModerateWidth n + clyModerateWidth n := by
  simp [clyModerateHashEval, clyModerateOut1, clyModerateOut2]

/-- Output length of `clyFinalHashEval` is `ℓ`. -/
@[simp, scoped grind =]
theorem length_clyFinalHashEval (n ℓ : ℕ) (seed x : List Bool) :
    (clyFinalHashEval n ℓ seed x).length = ℓ := by
  simp [clyFinalHashEval, length_expwHashEval]

private theorem take_ofFn_fstBits {s₁ s₂ : ℕ} (s : BitString (s₁ + s₂)) :
    (List.ofFn s).take s₁ = List.ofFn (fstBits s) := by
  conv_lhs => rw [← append_fstBits_sndBits s, List.ofFn_fin_append]
  simp

private theorem drop_ofFn_sndBits {s₁ s₂ : ℕ} (s : BitString (s₁ + s₂)) :
    (List.ofFn s).drop s₁ = List.ofFn (sndBits s) := by
  conv_lhs => rw [← append_fstBits_sndBits s, List.ofFn_fin_append]
  simp

/-- Pointwise agreement for the incidence-parity half of `clyModerateHashEval`. -/
private theorem clyModerateOut1_getElem_eq {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (s : BitString (clyModerateSeedLen n ℓ)) (x : BitString n) (v : Fin (clyModerateWidth n)) :
    let hP := cly_moderate_params hn hℓ1
    let p := Cslib.bertrandPrime (Nat.sqrt n)
    have : NeZero p := ⟨hP.2.2.2.1.pos.ne'⟩
    (clyModerateOut1 n (clyModerateMappedEdges n ℓ (List.ofFn s)) (List.ofFn x))[v.val]'(by
      simp only [clyModerateOut1, List.length_map, List.length_range]
      exact v.isLt) =
      parityOn (Finset.univ.filter fun i : Fin n =>
        v ∈ greedyHighGirthEdgeMap (clyModerateWidth n) (clyModerateDegree n) (clyModerateGirth n)
          (p ^ 2) hP.1
          ((finSqEquiv p).symm (feistelWalkPerm p (3 * clyModerateRadius n ℓ) (Nat.log 2 n)
            (clyFeistelWalkSteps n ℓ) (fstBits s)
            (finSqEquiv p (Fin.castLE hP.2.2.2.2.1.le i))))) x := by
  intro hP p _
  obtain ⟨hm_pos, _, _, hp_prime, hnp2, _, _, _, _, _, _, _, _, _⟩ := hP
  have hmaxp : max p 1 = p := Nat.max_eq_left hp_prime.pos
  have hmaxm : max (clyModerateWidth n) 1 = clyModerateWidth n := Nat.max_eq_left hm_pos
  simp only [clyModerateOut1, List.getElem_map, List.getElem_range]
  rw [Cslib.BitString.foldl_xor_range, Bool.add_eq_xor, Bool.false_xor, parityOn_eq_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  let s' : BitString (feistelWalkSeedLen (3 * clyModerateRadius n ℓ) (Nat.log 2 n)
      (clyFeistelWalkSteps n ℓ) + clyKwiseSeedLen n ℓ) := s
  let lbl : Fin (p ^ 2) := (finSqEquiv p).symm (feistelWalkPerm p (3 * clyModerateRadius n ℓ)
    (Nat.log 2 n) (clyFeistelWalkSteps n ℓ) (fstBits s') (finSqEquiv p (Fin.castLE hnp2.le i)))
  have hx : (List.ofFn x).getD i.val false = x i := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some,
      List.getElem_ofFn]
  have he : (clyModerateMappedEdges n ℓ (List.ofFn s)).getD i.val (0, 0) =
      (greedyHighGirthEdges (clyModerateWidth n) (clyModerateDegree n) (clyModerateGirth n)
        (p ^ 2)).getD lbl.val (0, 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [clyModerateMappedEdges]),
      Option.getD_some]
    simp only [clyModerateMappedEdges, List.getElem_map, List.getElem_range]
    change (greedyHighGirthEdges _ _ _ _).getD
      ((feistelWalkPermEval p _ _ _ ((List.ofFn s).take (clyFeistelSeedLen n ℓ))
          (i.val / max p 1, i.val % max p 1)).1 * p +
        (feistelWalkPermEval p _ _ _ ((List.ofFn s).take (clyFeistelSeedLen n ℓ))
          (i.val / max p 1, i.val % max p 1)).2) (0, 0) = _
    have htake : (List.ofFn s).take (clyFeistelSeedLen n ℓ) = List.ofFn (fstBits s') :=
      take_ofFn_fstBits s'
    rw [hmaxp, htake]
    have hcast := feistelWalkPermEval_cast_eq (p := p) (3 * clyModerateRadius n ℓ) (Nat.log 2 n)
      (clyFeistelWalkSteps n ℓ) (fstBits s') (i.val / p, i.val % p)
    have hlt := feistelWalkPermEval_lt p (3 * clyModerateRadius n ℓ) (Nat.log 2 n)
      (clyFeistelWalkSteps n ℓ) (List.ofFn (fstBits s')) (i.val / p, i.val % p)
    rw [hmaxp] at hlt
    have hfin : finSqEquiv p (Fin.castLE hnp2.le i) =
        ((i.val / p : ZMod p), (i.val % p : ZMod p)) := by
      ext <;> simp [finSqEquiv, ZMod.finEquiv_eq_natCast, finProdFinEquiv]
    congr 1
    dsimp only [lbl]
    rw [hfin, ← hcast, finSqEquiv_symm_val]
    dsimp only
    rw [ZMod.val_natCast_of_lt hlt.1, ZMod.val_natCast_of_lt hlt.2]
  rw [hx, he, hmaxm]
  let e := (greedyHighGirthEdges (clyModerateWidth n) (clyModerateDegree n) (clyModerateGirth n)
    (p ^ 2)).getD lbl.val (0, 0)
  have hinc : ((e.1 % clyModerateWidth n == v.val || e.2 % clyModerateWidth n == v.val) = true) ↔
      v ∈ greedyHighGirthEdgeMap (clyModerateWidth n) (clyModerateDegree n)
        (clyModerateGirth n) (p ^ 2) hm_pos lbl := by
    simp only [greedyHighGirthEdgeMap, Sym2.mem_iff, Fin.ext_iff, Bool.or_eq_true, beq_iff_eq]
    exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
  change ((e.1 % clyModerateWidth n == v.val || e.2 % clyModerateWidth n == v.val) && x i) =
    if v ∈ greedyHighGirthEdgeMap (clyModerateWidth n) (clyModerateDegree n)
        (clyModerateGirth n) (p ^ 2) hm_pos lbl then x i else false
  by_cases hmem : v ∈ greedyHighGirthEdgeMap (clyModerateWidth n) (clyModerateDegree n)
      (clyModerateGirth n) (p ^ 2) hm_pos lbl
  · simp only [hinc.mpr hmem, Bool.true_and, hmem, ↓reduceIte]
  · simp only [Bool.eq_false_iff.mpr (mt hinc.mp hmem), Bool.false_and, hmem, ↓reduceIte]

/-- Pointwise agreement: `clyModerateHashEval` agrees with `(clyModerateHashB2 ...).circuit s`. -/
theorem ofList_clyModerateHashEval_eq_eval {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n)
    (s : BitString (clyModerateSeedLen n ℓ)) (x : BitString n) :
    clyModerateHashEval n ℓ (List.ofFn s) (List.ofFn x) =
      List.ofFn (((clyModerateHashB2 n ℓ hn hℓ1 hℓ_ub).circuit s).eval fullInterpretation x) := by
  obtain ⟨hm_pos, _, _, hp_prime, hnp2, _, _, hq_prime, _, _, _, _, _, _⟩ :=
    cly_moderate_params hn hℓ1
  have : NeZero (Cslib.bertrandPrime (Nat.sqrt n)) := ⟨hp_prime.pos.ne'⟩
  have : NeZero (Cslib.bertrandPrime n) := ⟨hq_prime.pos.ne'⟩
  rw [clyModerateHashEval]
  unfold clyModerateHashB2 explicitIncidenceHashB2
  dsimp only
  rw [eval_b2CircuitAppendCoords, (incidenceDetCircuit _ _ _ _).prop.1 x, List.ofFn_fin_append]
  congr 1
  · apply List.ext_getElem (by simp [clyModerateOut1])
    intro v hv₁ _
    simp only [List.length_map, List.length_range, clyModerateOut1] at hv₁
    rw [List.getElem_ofFn]
    convert clyModerateOut1_getElem_eq hn hℓ1 s x ⟨v, hv₁⟩
    rfl
  · apply List.ext_getElem (by simp [clyModerateOut2])
    intro j hj₁ _
    simp only [List.length_map, List.length_range, clyModerateOut2] at hj₁
    let s' : BitString (clyFeistelSeedLen n ℓ + clyKwiseSeedLen n ℓ) := s
    simp only [clyModerateOut2, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hdrop : (List.ofFn s).drop (clyFeistelSeedLen n ℓ) = List.ofFn (sndBits s') :=
      drop_ofFn_sndBits s'
    have hcoord : kwiseBitsCoordEval n (Cslib.bertrandPrime n) (2 * (ℓ + 1))
        (clyKwiseChunkWidth n ℓ) (List.ofFn (sndBits s')) j =
        (kwiseBitsCoord (n := n) (b := clyModerateWidth n) (k := 2 * (ℓ + 1))
          (chunk := clyKwiseChunkWidth n ℓ) (Cslib.bertrandPrime n) (by omega)
          (sndBits s') ⟨j, hj₁⟩).val :=
      kwiseBitsCoordEval_eq (by omega) (sndBits s') ⟨j, hj₁⟩
    rw [hdrop]
    change (List.ofFn x).getD (kwiseBitsCoordEval n (Cslib.bertrandPrime n) (2 * (ℓ + 1))
      (clyKwiseChunkWidth n ℓ) (List.ofFn (sndBits s')) j) false =
      x (kwiseBitsCoord (n := n) (b := clyModerateWidth n) (k := 2 * (ℓ + 1))
        (chunk := clyKwiseChunkWidth n ℓ) (Cslib.bertrandPrime n) (by omega)
        (sndBits s') ⟨j, hj₁⟩)
    rw [hcoord, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp),
      Option.getD_some, List.getElem_ofFn]

/-- Pointwise agreement: `clyFinalHashEval` agrees with `(clyFinalHashB2 ...).circuit s`. -/
theorem ofList_clyFinalHashEval_eq_eval {n ℓ : ℕ} (hn : 2 ^ 128 ≤ n) (hℓ1 : 1 ≤ ℓ)
    (hℓ_ub : ℓ ≤ clyPolylogMaxOutputLength n)
    (s : BitString (clyFinalSeedLen n ℓ)) (x : BitString n) :
    clyFinalHashEval n ℓ (List.ofFn s) (List.ofFn x) =
      List.ofFn (((clyFinalHashB2 n ℓ hn hℓ1 hℓ_ub).circuit s).eval fullInterpretation x) := by
  let sM := clyModerateSeedLen n ℓ
  let sE := expwSeedLen (clyModerateWidth n + clyModerateWidth n) ℓ
  have htake : (List.ofFn s).take sM = List.ofFn (fstBits (a := sM) (b := sE) s) :=
    take_ofFn_fstBits s
  have hdrop : (List.ofFn s).drop sM = List.ofFn (sndBits (a := sM) (b := sE) s) :=
    drop_ofFn_sndBits s
  have hofList (l : List Bool) (hl : l.length = ℓ) : List.ofFn (ofList ℓ l) = l := by
    apply List.ext_getElem (by simp [hl])
    intro i hi₁ hi₂
    simp [ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
  unfold clyFinalHashEval
  dsimp only
  rw [htake, hdrop, ofList_clyModerateHashEval_eq_eval hn hℓ1 hℓ_ub,
    ← hofList _ (length_expwHashEval _ _ _ _), ofList_expwHashEval_eq_eval hℓ1]
  simp only [clyFinalHashB2, ExplicitHashB2.weaken, ExplicitHashB2.comp, Circuit.eval_comp]

section FinalHashPolyTime

open ComputableInPolyTime

/-- `clyModerateWidth` is computable in polynomial time on unary input. -/
@[fun_prop]
theorem computableInPolyTime_clyModerateWidth :
    ComputableInPolyTime clyModerateWidth encUnary encUnary := by
  polytime [clyModerateWidth]

/-- `clyModerateDegree` is computable in polynomial time on unary input. -/
@[fun_prop]
theorem computableInPolyTime_clyModerateDegree :
    ComputableInPolyTime clyModerateDegree encUnary encUnary := by
  polytime [clyModerateDegree]

/-- `clyModerateGirth` is computable in polynomial time on unary input. -/
@[fun_prop]
theorem computableInPolyTime_clyModerateGirth :
    ComputableInPolyTime clyModerateGirth encUnary encUnary := by
  polytime [clyModerateGirth]

/-- `clyModerateRadius` is computable in polynomial time on unary `(n, ℓ)`. -/
@[fun_prop]
theorem computableInPolyTime_clyModerateRadius :
    ComputableInPolyTime (fun p : ℕ × ℕ => clyModerateRadius p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [clyModerateRadius]

/-- `clyFeistelWalkSteps` is computable in polynomial time on unary `(n, ℓ)`. -/
@[fun_prop]
theorem computableInPolyTime_clyFeistelWalkSteps :
    ComputableInPolyTime (fun p : ℕ × ℕ => clyFeistelWalkSteps p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [clyFeistelWalkSteps]

/-- `clyFeistelSeedLen` is computable in polynomial time on unary `(n, ℓ)`. -/
@[fun_prop]
theorem computableInPolyTime_clyFeistelSeedLen :
    ComputableInPolyTime (fun p : ℕ × ℕ => clyFeistelSeedLen p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [clyFeistelSeedLen, feistelWalkSeedLen, feistelWalkVertexWidth]

/-- `clyKwiseChunkWidth` is computable in polynomial time on unary `(n, ℓ)`. -/
@[fun_prop]
theorem computableInPolyTime_clyKwiseChunkWidth :
    ComputableInPolyTime (fun p : ℕ × ℕ => clyKwiseChunkWidth p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [clyKwiseChunkWidth]

/-- `clyKwiseSeedLen` is computable in polynomial time on unary `(n, ℓ)`. -/
@[fun_prop]
theorem computableInPolyTime_clyKwiseSeedLen :
    ComputableInPolyTime (fun p : ℕ × ℕ => clyKwiseSeedLen p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [clyKwiseSeedLen]

/-- `clyModerateSeedLen` is computable in polynomial time on unary `(n, ℓ)`. -/
@[fun_prop]
theorem computableInPolyTime_clyModerateSeedLen :
    ComputableInPolyTime (fun p : ℕ × ℕ => clyModerateSeedLen p.1 p.2)
      (encProd encUnary encUnary) encUnary := by
  polytime [clyModerateSeedLen]

/-- `extractKwiseCoeffs` is computable in polynomial time on unary `(k, chunk)` and bit-list `seed`.
-/
@[fun_prop]
theorem computableInPolyTime_extractKwiseCoeffs :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool => extractKwiseCoeffs q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encBits) (encList encNat) := by
  let EIn := encProd (encProd encUnary encUnary) encBits
  have hstep : ComputableInPolyTime
      (fun p : ((ℕ × ℕ) × List Bool) × ℕ =>
        lsbValue ((p.1.2.drop (p.2 * p.1.1.2)).take p.1.1.2))
      (encProd EIn encUnary) encNat := by polytime
  unfold extractKwiseCoeffs
  exact mapWith (encP := EIn) (encA := encUnary) (encB := encNat) hstep id'
    (range.comp (by polytime))

/-- `clyModerateMappedEdges` is computable in polynomial time. -/
private theorem computableInPolyTime_clyModerateMappedEdges :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List Bool => clyModerateMappedEdges q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary encUnary) encBits) (encList (encProd encUnary encUnary)) := by
  let T := (ℕ × ℕ) × List Bool
  let S := (((((ℕ × ℕ) × (ℕ × ℕ)) × List Bool) × List (ℕ × ℕ)) × ℕ)
  let EIn := encProd (encProd encUnary encUnary) encBits
  let EPar := encProd
    (encProd (encProd (encProd encUnary encUnary) (encProd encUnary encUnary)) encBits)
    (encList (encProd encUnary encUnary))
  have hG := computableInPolyTime_greedyHighGirthEdges.comp (by polytime : ComputableInPolyTime
    (fun q : T => ((clyModerateWidth q.1.1, clyModerateDegree q.1.1),
      (clyModerateGirth q.1.1, Cslib.bertrandPrime (Nat.sqrt q.1.1) ^ 2))) EIn _)
  have hpar := (by polytime : ComputableInPolyTime
    (fun q : T => (((Cslib.bertrandPrime (Nat.sqrt q.1.1), 3 * clyModerateRadius q.1.1 q.1.2),
      (Nat.log 2 q.1.1, clyFeistelWalkSteps q.1.1 q.1.2)),
      q.2.take (clyFeistelSeedLen q.1.1 q.1.2))) EIn _).prod hG
  let ES := encProd EPar encUnary
  have hstep : ComputableInPolyTime
      (fun s : S => let p := s.1.1.1.1.1
        let uv := feistelWalkPermEval p s.1.1.1.1.2 s.1.1.1.2.1 s.1.1.1.2.2 s.1.1.2
          (s.2 / max p 1, s.2 % max p 1)
        s.1.2.getD (uv.1 * p + uv.2) (0, 0)) ES (encProd encUnary encUnary) := by
    have hxy : ComputableInPolyTime
        (fun s : S => (s.2 / max s.1.1.1.1.1 1, s.2 % max s.1.1.1.1.1 1)) ES _ :=
      (unary_to_binary.comp (by polytime)).prod (unary_to_binary.comp (by polytime))
    have huv := computableInPolyTime_feistelWalkPermEval.comp
      ((by polytime : ComputableInPolyTime (fun s : S => s.1.1) ES _).prod hxy)
    have hpMax : ComputableInPolyTime (fun s : S => max s.1.1.1.1.1 1) ES encUnary := by polytime
    have huU := binary_to_unary_bounded ((fst _ _).comp huv) hpMax fun _ =>
      (feistelWalkPermEval_lt _ _ _ _ _ _).1.le
    have hvU := binary_to_unary_bounded ((snd _ _).comp huv) hpMax fun _ =>
      (feistelWalkPermEval_lt _ _ _ _ _ _).2.le
    exact listGetDWithInput (by polytime) (by polytime) (0, 0)
  unfold clyModerateMappedEdges
  exact mapWith (encP := EPar) (encA := encUnary) (encB := encProd encUnary encUnary) hstep hpar
    (range.comp (by polytime : ComputableInPolyTime (fun q : T => q.1.1) EIn encUnary))

/-- `clyModerateOut1` is computable in polynomial time. -/
private theorem computableInPolyTime_clyModerateOut1 :
    ComputableInPolyTime
      (fun q : (ℕ × List (ℕ × ℕ)) × List Bool => clyModerateOut1 q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList (encProd encUnary encUnary))) encBits) encBits := by
  let EIn := encProd (encProd encUnary (encList (encProd encUnary encUnary))) encBits
  let ES := encProd EIn encUnary
  let U := ((((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ) × Bool) × ℕ
  let EU := encProd (encProd ES encBool) encUnary
  have hstep : ComputableInPolyTime
      (fun u : U => let mMax := max (clyModerateWidth u.1.1.1.1.1) 1
        let e := u.1.1.1.1.2.getD u.2 (0, 0)
        xor u.1.2 (((e.1 % mMax == u.1.1.2) || (e.2 % mMax == u.1.1.2)) &&
          u.1.1.1.2.getD u.2 false)) EU encBool := by
    have he : ComputableInPolyTime (fun u : U => u.1.1.1.1.2.getD u.2 (0, 0))
        EU (encProd encUnary encUnary) := listGetDWithInput (by polytime) (by polytime) (0, 0)
    have hx : ComputableInPolyTime (fun u : U => u.1.1.1.2.getD u.2 false)
        EU encBool := bitsGetDWithInput (by polytime) (by polytime) false
    polytime
  have hinner := foldlWith (encA := encUnary) (encB := encBool) (encL := encList encUnary)
    (encP := ES)
    (step := fun s acc i =>
      let mMax := max (clyModerateWidth s.1.1.1) 1
      let e := s.1.1.2.getD i (0, 0)
      xor acc (((e.1 % mMax == s.2) || (e.2 % mMax == s.2)) && s.1.2.getD i false))
    id' (range.comp (by polytime :
      ComputableInPolyTime (fun s : ((ℕ × List (ℕ × ℕ)) × List Bool) × ℕ => s.1.1.1) ES encUnary))
    (const false) hstep
    (B := fun _ => 1) (.const 1) fun _ _ _ => by simp
  unfold clyModerateOut1
  exact (bits_encList_polyTime encBool).2.comp
    (mapWith (encP := EIn) (encA := encUnary) (encB := encBool) hinner id'
      (range.comp (by polytime :
        ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × List Bool => clyModerateWidth q.1.1)
          EIn encUnary)))

/-- `clyModerateOut2` is computable in polynomial time. -/
private theorem computableInPolyTime_clyModerateOut2 :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => clyModerateOut2 q.1.1 q.1.2 q.2.1 q.2.2)
      encExplicitHashInput encBits := by
  let Q := (ℕ × ℕ) × (List Bool × List Bool)
  let S := ((((ℕ × ℕ) × List ℕ) × List Bool) × ℕ)
  let EIn := encProd (encProd encUnary encUnary) (encProd encBits encBits)
  let EPar := encProd (encProd (encProd encUnary encUnary) (encList encNat)) encBits
  have hcoeff := computableInPolyTime_extractKwiseCoeffs.comp (by polytime : ComputableInPolyTime
    (fun q : Q => ((2 * (q.1.2 + 1), clyKwiseChunkWidth q.1.1 q.1.2),
      q.2.1.drop (clyFeistelSeedLen q.1.1 q.1.2))) EIn _)
  have hpar := (((by polytime : ComputableInPolyTime
    (fun q : Q => (q.1.1, Cslib.bertrandPrime q.1.1)) EIn _).prod hcoeff).prod
    (by polytime : ComputableInPolyTime (fun q : Q => q.2.2) EIn encBits))
  have hstep : ComputableInPolyTime (fun s : S =>
      s.1.2.getD ((Polynomial.evalCoeffListMod s.1.1.1.2 s.2 s.1.1.2) % max s.1.1.1.1 1) false)
      (encProd EPar encUnary) encBool := by
    let ES := encProd EPar encUnary
    have hnMaxU : ComputableInPolyTime (fun s : S => max s.1.1.1.1 1) ES encUnary := by polytime
    have hcoordB : ComputableInPolyTime (fun s : S =>
        (Polynomial.evalCoeffListMod s.1.1.1.2 s.2 s.1.1.2) % max s.1.1.1.1 1) ES encNat :=
      binary_mod' (evalCoeffListMod (unary_to_binary.comp (by polytime))
        (unary_to_binary.comp (by polytime)) (by polytime)) (unary_to_binary.comp hnMaxU)
    have hcoordU := binary_to_unary_bounded hcoordB hnMaxU fun _ =>
      (Nat.mod_lt _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))).le
    exact bitsGetDWithInput (by polytime) hcoordU false
  unfold clyModerateOut2
  exact (bits_encList_polyTime encBool).2.comp
    (mapWith (encP := EPar) (encA := encUnary) (encB := encBool) hstep hpar
      (range.comp (by polytime)))

/-- `clyModerateHashEval` is computable in uniform polynomial time on unary `(n, ℓ)` and bit-lists
`(seed, x)`. -/
@[fun_prop]
theorem computableInPolyTime_clyModerateHashEval :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => clyModerateHashEval q.1.1 q.1.2 q.2.1 q.2.2)
      encExplicitHashInput encBits := by
  let EIn := encProd (encProd encUnary encUnary) (encProd encBits encBits)
  have hme := computableInPolyTime_clyModerateMappedEdges.comp
    (by polytime : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => (q.1, q.2.1)) EIn _)
  have hout1 := computableInPolyTime_clyModerateOut1.comp
    (((by polytime : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => q.1.1) EIn encUnary).prod hme).prod
      (by polytime : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × (List Bool × List Bool) => q.2.2) EIn encBits))
  exact bitsAppend hout1 computableInPolyTime_clyModerateOut2

/-- `clyFinalHashEval` is computable in uniform polynomial time on unary `(n, ℓ)` and bit-lists
`(seed, x)`. -/
@[fun_prop]
theorem computableInPolyTime_clyFinalHashEval :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => clyFinalHashEval q.1.1 q.1.2 q.2.1 q.2.2)
      encExplicitHashInput encBits := by
  let EIn := encProd (encProd encUnary encUnary) (encProd encBits encBits)
  have hmid := computableInPolyTime_clyModerateHashEval.comp
    (by polytime : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
        (q.1, (q.2.1.take (clyModerateSeedLen q.1.1 q.1.2), q.2.2))) EIn EIn)
  have hfin := computableInPolyTime_expwHashEval.comp
    ((by polytime : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
        (clyModerateWidth q.1.1 + clyModerateWidth q.1.1, q.1.2)) EIn _).prod
      ((by polytime : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × (List Bool × List Bool) =>
          q.2.1.drop (clyModerateSeedLen q.1.1 q.1.2)) EIn encBits).prod hmid))
  convert hfin using 1
  funext q
  unfold clyFinalHashEval
  rfl

end FinalHashPolyTime

/-! #### Asymptotic explicit-hash step (after CLY22 Theorem 3.9) -/

/-- **Intermediate explicit polylogarithmic-seed almost-universal `B₂` hash step toward `#14011`**
(after CLY22 Construction 5 / Theorem 3.9; `#14011` stays open until the asymptotic magnification
endpoints land): for every output-length sequence `ℓ : ℕ → ℕ` eventually satisfying
`1 ≤ ℓ n ≤ clyPolylogMaxOutputLength n` (`L ^ 2 / (1280 * LL)`), `clyFinalHashEval` is uniform
`ComputableInPolyTime` and realizes a binary-seeded almost-universal `B₂` hash family with:
1. Seed length `clyFinalSeedLen n (ℓ n) ≤ 7000000 * ℓ n * (Nat.log 2 n) ^ 3`, hence
   `o((Nat.log 2 n) ^ 5)`.
2. `B₂` circuit size at most `2 * n + 2 * (n / L ^ 2) * ℓ n + 1 ≤ 2 * n + n / (32 * LL) + 1`.
3. Collision probability at most `3 * Real.exp (-(ℓ n : ℝ) / 20480)`.
4. Exact pointwise agreement between `clyFinalHashEval` and the `B₂` circuits. -/
theorem clyFinalHashB2_asymptotic_step {ℓ : ℕ → ℕ}
    (hℓ : ∀ᶠ n in Filter.atTop, 1 ≤ ℓ n ∧ ℓ n ≤ clyPolylogMaxOutputLength n) :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × (List Bool × List Bool) => clyFinalHashEval q.1.1 q.1.2 q.2.1 q.2.2)
      encExplicitHashInput encBits ∧
    Asymptotics.IsLittleO Filter.atTop
      (fun n => (clyFinalSeedLen n (ℓ n) : ℝ))
      (fun n => ((Nat.log 2 n : ℝ) ^ 5)) ∧
    ∀ᶠ n in Filter.atTop,
      let L := Nat.log 2 n
      let LL := Nat.log 2 L
      clyFinalSeedLen n (ℓ n) ≤ 7000000 * ℓ n * L ^ 3 ∧
      2 * n + 2 * clyModerateWidth n * ℓ n + 1 ≤ 2 * n + n / (32 * LL) + 1 ∧
      ∃ H : ExplicitHashB2 n (ℓ n) (clyFinalSeedLen n (ℓ n))
          (2 * n + 2 * clyModerateWidth n * ℓ n + 1)
          ⟨3 * Real.exp (-(ℓ n : ℝ) / 20480), by positivity⟩,
        ∀ (s : BitString (clyFinalSeedLen n (ℓ n))) (x : BitString n),
          clyFinalHashEval n (ℓ n) (List.ofFn s) (List.ofFn x) =
            List.ofFn ((H.circuit s).eval fullInterpretation x) := by
  refine ⟨computableInPolyTime_clyFinalHashEval, clyFinalSeedLen_isLittleO_log_pow_five hℓ, ?_⟩
  filter_upwards [hℓ, Filter.eventually_ge_atTop (2 ^ 128)] with n ⟨hℓ1, hℓub⟩ hn
  let L := Nat.log 2 n
  let LL := Nat.log 2 L
  have hL : 128 ≤ L := by nat_log
  have hLL : 7 ≤ LL := by nat_log
  have hmul : ℓ n * (64 * LL) ≤ L ^ 2 := by
    have h := (Nat.mul_le_mul_right _ hℓub).trans (Nat.div_mul_le_self (L ^ 2) (1280 * LL))
    exact (Nat.mul_le_mul_left (ℓ n) (by omega : 64 * LL ≤ 1280 * LL)).trans h
  have hsize : 2 * n + 2 * clyModerateWidth n * ℓ n + 1 ≤ 2 * n + n / (32 * LL) + 1 := by
    have hdiv := sharp_hash_overhead_le n (by omega : 0 < LL) hmul
    exact Nat.add_le_add_right (Nat.add_le_add_left hdiv _) 1
  exact ⟨clyFinalSeedLen_le hn hℓ1 hℓub, hsize, clyFinalHashB2 n (ℓ n) hn hℓ1 hℓub,
    fun s x => ofList_clyFinalHashEval_eq_eval hn hℓ1 hℓub s x⟩

end CLYFinalHash

end Cslib.MCSP.SharpMagnification
