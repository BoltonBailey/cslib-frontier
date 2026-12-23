/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.Exterior
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.NoPorts
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Weighted
public import Mathlib.Algebra.CharP.Two

/-!
# The parity correction in priced spaces

The comparison of [Anonymous, Section 9][Anonymous2026MonotoneCNF] bounds the weighted price of a
minor table `T_C` from below by the exterior value of `C` [OpenAI2026HamiltonianPermanent,
Equation (8.1)]. The `d a` columns are the slots `(i, j)` of `d` sites, the slots of site `i`
placed at a point `u i` within distance one of a point `o`, each column `l` with its own bias
`θ l` on the letter `1`. Lemma 15 of the manuscript [Anonymous, Lemma 15][Anonymous2026MonotoneCNF]
states, for unit sites of a priced cone,

  `λ_ext(C; y, θ) ≤ price(T_C) + d log 2`,

and `λ_ext(C; y, θ) ≤ price(T_C)` in characteristic two. This file proves both inequalities in
every priced space (`Cslib.Circuits.exteriorValue_le_weightedPrice_add`,
`Cslib.Circuits.exteriorValue_le_weightedPrice_of_charTwo`), the second for any placement of the
columns.

Each exterior sector `Ω_{h,p}(C)` is, site by site, a restriction of the product of the parity
sign tensor `Σ` (one leg of the parity words at each site) and the sector `[T_C^{⊗h}]_w` with
`w l = θ l p l`: project each slot onto the words of degree `p l`, match the parity word, and
multiply by the sign of the site's own word. This is the identity
`Cslib.ForMathlib.Matrix.exteriorForm_eq_sites`. The tensor `Σ` costs at most `d h log 2`: it
costs nothing with
all legs at `o`, and moving each leg by at most one costs `log 2^h`.

**A step, not Lemma 15.** The prices are those of any `Cslib.PartyTensor.PricedSpace`: a spectral
point and a scale for each finite placement, with prices invariant under grouping legs and adding
one-dimensional slots, and wires costing at most their length. The library's spectral spaces are
priced spaces (`Cslib.PartyTensor.SpectralSpace.toPricedSpace`), and
`Cslib.Circuits.exists_vandermonde_minorPrice` applies `exteriorValue_le_weightedPrice_add` to
them at the unit sites of a site cone. This is the parity correction of the library's no-ports
route: `CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ConeSources` uses it
on the padded cones of lamp sources, whose spectral spaces
`CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.FieldNoPorts` supplies over a field
without library field ports. The priced cones of the manuscript are defined with the additive
spectral points of [OpenAI2026HamiltonianPermanent, Section 2.1]; that they are priced spaces is
not formalized, so Lemma 15 as stated there remains open under #8623. Within these theorems, the
sites need only be within distance one of a common point, and the rank of `C` is not used.

## Main definitions

* `Cslib.Circuits.minorTensor`: the minor table as a tensor with a binary leg for each column.
* `Cslib.Circuits.binaryWeights`: the weight `0` on the letter `0` and the bias on the letter `1`.
* `Cslib.Circuits.exteriorSector`: the exterior sector `Ω_{h,p}(C)`.
* `Cslib.Circuits.exteriorValue`: the exterior value `λ_ext(C; y, θ)`.

## Main results

* `Cslib.Circuits.legBound_binaryWeights` computes the binary leg cost at positive distance.

* `Cslib.Circuits.exteriorValue_le_weightedPrice_add`: the inequality of Lemma 15 in priced spaces.
* `Cslib.Circuits.exteriorValue_le_weightedPrice_of_charTwo`: its characteristic-two form, for any
  placement.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 4.4 and Lemma 15][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Equations (8.1) and
  (11.1)][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Cslib.PartyTensor Matrix
open Cslib.ForMathlib.Matrix (exteriorForm exteriorForm_eq_neg_one_pow_mul_prod
  exteriorForm_eq_sites)

variable {K : Type} [Field K] {X : Type*} [PseudoMetricSpace X] {k n d a : ℕ}

/-! ### The tensors -/

/-- The minor table `T_C` as a tensor with a binary leg for each column. -/
@[expose] noncomputable def minorTensor (C : Matrix (Fin k) (Fin n) K) : PartyTensor K (Fin n) where
  Index _ := Bool
  entry := C.minorTable

/-- The weights of the letters of binary legs: `0` on the letter `0`, the bias `θ l` on `1`. -/
@[expose] def binaryWeights (θ : Fin n → ℝ) (l : Fin n) (b : Bool) : ℝ :=
  if b then θ l else 0

/-- The binary leg bound at positive distance is the transport cost at the leg's bias. -/
theorem legBound_binaryWeights (θ : Fin n → ℝ) (i : Fin n) {r : ℝ} (hr : 0 < r) :
    PricedSpace.legBound r (univ : Finset Bool) univ_nonempty (binaryWeights θ i) =
      Real.transportCost r (θ i) := by
  rw [PricedSpace.legBound, ite_eq_left hr]
  change r * Real.log (∑ b : Bool, Real.exp (binaryWeights θ i b / r)) = _
  rw [Fintype.sum_bool]
  simp [binaryWeights, Real.transportCost, Real.softplus, add_comm]

/-- The exterior sector `Ω_{h,p}(C)`: the exterior form on the words of `h` letters, with `p l`
letters `1` in the word of the column `l`. -/
@[expose] noncomputable def exteriorSector (C : Matrix (Fin k) (Fin n) K) (h : ℕ)
    (p : Fin n → ℕ) : PartyTensor K (Fin n) where
  Index _ := Fin h → Bool
  entry x := if ∀ l, (univ.filter fun e => x l e).card = p l then exteriorForm C h x else 0

/-- The *exterior value* `λ_ext(C; y, θ)` [OpenAI2026HamiltonianPermanent, Equation (8.1)]: the
supremum over `h ≥ 1` and the degrees `p` of `(H(Ω_{h,p}(C); y) + ∑ l, θ l p l) / h`, over the
nonzero sectors. -/
noncomputable def exteriorValue (P : PricedSpace K X) (C : Matrix (Fin k) (Fin n) K)
    (y : Fin n → X) (θ : Fin n → ℝ) : EReal :=
  ⨆ (h : ℕ) (_ : 1 ≤ h) (p : Fin n → ℕ) (_ : ∃ x, (exteriorSector C h p).entry x ≠ 0),
    (((P.price y (exteriorSector C h p) + ∑ l, θ l * p l) / h : ℝ) : EReal)

/-- An upper bound on the score of each nonzero exterior sector bounds the exterior value. -/
theorem exteriorValue_le {P : PricedSpace K X} {C : Matrix (Fin k) (Fin n) K}
    {y : Fin n → X} {θ : Fin n → ℝ} {β : EReal}
    (bound : ∀ h, 1 ≤ h → ∀ p, ∀ x, (exteriorSector C h p).entry x ≠ 0 →
      (((P.price y (exteriorSector C h p) + ∑ l, θ l * p l) / h : ℝ) : EReal) ≤ β) :
    exteriorValue P C y θ ≤ β :=
  iSup_le fun h => iSup_le fun hh => iSup_le fun p => iSup_le fun ⟨x, hx⟩ => bound h hh p x hx

/-- Each nonzero exterior sector contributes a score at most the exterior value. -/
theorem le_exteriorValue (P : PricedSpace K X) (C : Matrix (Fin k) (Fin n) K)
    (y : Fin n → X) (θ : Fin n → ℝ) {h : ℕ} (hh : 1 ≤ h) {p : Fin n → ℕ}
    (hx : ∃ x, (exteriorSector C h p).entry x ≠ 0) :
    (((P.price y (exteriorSector C h p) + ∑ l, θ l * p l) / h : ℝ) : EReal) ≤
      exteriorValue P C y θ :=
  le_iSup_of_le h <| le_iSup_of_le hh <| le_iSup_of_le p <| le_iSup_of_le hx le_rfl

/-- The *parity sign tensor* `Σ`: a leg of the words of `h` letters at each of `d` sites, with
the entry `σ(π) = (-1) ^ #(parity inversions of π)`. -/
@[expose] def paritySign (K : Type) [Field K] (d h : ℕ) : PartyTensor K (Fin d) where
  Index _ := Fin h → Bool
  entry π := (-1) ^ (copyInversions π).card

/-! ### Site by site -/

/-- The slot `(i, j)`, the column `finProdFinEquiv (i, j)`, is at the site `i`. -/
@[simp] theorem siteOf_finProdFinEquiv (i : Fin d) (j : Fin a) :
    siteOf (finProdFinEquiv (i, j)) = i := by
  simp [siteOf]

/-- The word of the slots of one site, from a choice of words for the columns at that site. -/
@[expose] def localSiteWord {h : ℕ} (i : Fin d) (x : ∀ _ : {l : Fin (d * a) // siteOf l = i},
    Fin h → Bool) (j : Fin a) : Fin h → Bool :=
  x ⟨finProdFinEquiv (i, j), siteOf_finProdFinEquiv i j⟩

/-- The parity word of a site: the parities of the numbers of occupied slots in the copies. -/
private def localParity {h : ℕ} (i : Fin d) (x : ∀ _ : {l : Fin (d * a) // siteOf l = i},
    Fin h → Bool) (e : Fin h) : Bool :=
  decide (Odd (univ.filter fun j => localSiteWord i x j e).card)

/-- The factor of a site: the degree projection, times the sign of the site's own word. -/
private def localFactor {h : ℕ} (p : Fin (d * a) → ℕ) (i : Fin d)
    (x : ∀ _ : {l : Fin (d * a) // siteOf l = i}, Fin h → Bool) : K :=
  if ∀ l, (univ.filter fun e => x l e).card = p l.val then
    (-1) ^ (copyInversions (localSiteWord i x)).card
  else 0

/-- The weight of a word on a binary leg is the bias times its number of letters `1`. -/
private theorem sum_binaryWeights (θ : Fin n → ℝ) (l : Fin n) {h : ℕ} (v : Fin h → Bool) :
    ∑ e, binaryWeights θ l (v e) = θ l * (univ.filter fun e => v e).card := by
  simp only [binaryWeights, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul]
  ring

/-- **Site by site.** The exterior sector, with the columns grouped by sites, is a restriction of
the product of the parity sign tensor and the sector of the grouped power of the minor table with
the weights `θ l p l`. -/
private theorem push_exteriorSector_le (C : Matrix (Fin k) (Fin (d * a)) K) (θ : Fin (d * a) → ℝ)
    (h : ℕ) (p : Fin (d * a) → ℕ) :
    push siteOf (exteriorSector C h p) ≤
      paritySign K d h *
        push siteOf ((minorTensor C).sector (binaryWeights θ) h fun l => θ l * p l) := by
  refine le_of_map (fun i x => localFactor p i x) (fun i x => (localParity i x, x)) fun X => ?_
  obtain ⟨x, hx⟩ : ∃ x : Fin (d * a) → Fin h → Bool, ∀ l, X (siteOf l) ⟨l, rfl⟩ = x l :=
    ⟨_, fun _ => rfl⟩
  have hXx : ∀ i (l : {l // siteOf l = i}), X i l = x l.val := by
    rintro i ⟨l, rfl⟩
    exact hx l
  have hword (i : Fin d) : localSiteWord i (X i) = siteWord x i := by
    funext j e
    simp only [localSiteWord, siteWord, hXx]
  have hpar (i : Fin d) : localParity i (X i) = siteParity x i := by
    funext e
    simp only [localParity, siteParity, blockCount, hword, siteWord]
    congr
  have hdeg (i : Fin d) (y : ∀ _ : {l // siteOf l = i}, Fin h → Bool) (hy : ∀ l, y l = x l.val) :
      (∀ l, (univ.filter fun e => y l e).card = p l.val) ↔
        ∀ l : {l // siteOf l = i}, (univ.filter fun e => x l.val e).card = p l.val := by
    simp only [hy]
  change (exteriorSector C h p).entry (fun l => X (siteOf l) ⟨l, rfl⟩) =
    (∏ i, (localFactor p i (X i) : K)) * ((paritySign K d h).entry (fun i => localParity i (X i)) *
      ((minorTensor C).sector (binaryWeights θ) h fun l => θ l * p l).entry
        (fun l => X (siteOf l) ⟨l, rfl⟩))
  simp only [hx, hpar]
  simp only [paritySign, exteriorSector, sector, withEntry_entry, sum_binaryWeights]
  by_cases hD : ∀ l, (univ.filter fun e => x l e).card = p l
  · have hloc (i : Fin d) :
        (localFactor p i (X i) : K) = (-1) ^ (copyInversions (siteWord x i)).card := by
      unfold localFactor
      split_ifs with H
      · rw [hword]
      · exact absurd ((hdeg i (X i) (hXx i)).2 fun l => hD l.val) H
    simp only [hD, implies_true, ↓reduceIte, hloc, exteriorForm_eq_sites]
    rw [mul_assoc]
    rfl
  · obtain ⟨l, hl⟩ := not_forall.mp hD
    have h0 : (localFactor p (siteOf l) (X (siteOf l)) : K) = 0 := by
      unfold localFactor
      split_ifs with H
      · exact absurd (by simpa [hXx] using H ⟨l, rfl⟩) hl
      · rfl
    simp only [hD, ↓reduceIte]
    rw [Finset.prod_eq_zero (f := fun i => (localFactor p i (X i) : K))
      (Finset.mem_univ (siteOf l)) h0, zero_mul]

/-- A restriction of a product with the parity sign tensor costs at most one extra bit
per site and copy. This applies both to powers of the minor table and to packed batches. -/
theorem price_le_of_le_paritySign_mul (P : PricedSpace K X) (u : Fin d → X) (o : X)
    (hu : ∀ i, dist (u i) o ≤ 1) {h : ℕ} {T W : PartyTensor K (Fin d)}
    (hle : T ≤ paritySign K d h * W) {x : ∀ i, T.Index i} (hx : T.entry x ≠ 0) :
    ∃ y, W.entry y ≠ 0 ∧ P.price u T ≤ P.price u W + d * (h * Real.log 2) := by
  obtain ⟨_, z, hz⟩ := (CoveredBy.single hle).exists_entry_ne_zero hx
  have hW : W.entry (fun i => (z i).2) ≠ 0 := right_ne_zero_of_mul hz
  have hSig : (paritySign K d h).entry (fun i => (z i).1) ≠ 0 := left_ne_zero_of_mul hz
  refine ⟨_, hW, ?_⟩
  calc P.price u T
      ≤ P.price u (paritySign K d h * W) := P.price_le_of_le u hle hx
    _ = P.price u (paritySign K d h) + P.price u W := P.price_mul u hSig hW
    _ ≤ d * (h * Real.log 2) + P.price u W := by
        gcongr
        have hc (i : Fin d) : Fintype.card ((paritySign K d h).Index i) = 2 ^ h :=
          (Fintype.card_congr (Equiv.refl (Fin h → Bool))).trans (by simp)
        refine (P.price_le_card_log u o hu hSig).trans_eq ?_
        simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    _ = P.price u W + d * (h * Real.log 2) := add_comm _ _

/-! ### Lemma 15 -/

/-- **The parity correction for one sector.** A nonzero exterior sector costs at most a nonzero
sector of the grouped power of the minor table, with the weights `θ l p l`, plus `d h log 2`. -/
private theorem price_exteriorSector_le (P : PricedSpace K X) (C : Matrix (Fin k) (Fin (d * a)) K)
    (u : Fin d → X) (o : X) (hu : ∀ i, dist (u i) o ≤ 1) (θ : Fin (d * a) → ℝ) (h : ℕ)
    (p : Fin (d * a) → ℕ) {x : ∀ l, (exteriorSector C h p).Index l}
    (hx : (exteriorSector C h p).entry x ≠ 0) :
    ∃ x', ((minorTensor C).sector (binaryWeights θ) h fun l => θ l * p l).entry x' ≠ 0 ∧
      P.price (u ∘ siteOf) (exteriorSector C h p) ≤
        P.price (u ∘ siteOf) ((minorTensor C).sector (binaryWeights θ) h fun l => θ l * p l) +
          d * (h * Real.log 2) := by
  have hle := push_exteriorSector_le C θ h p
  obtain ⟨z, hz, bound⟩ := price_le_of_le_paritySign_mul P u o hu hle
    (push_entry_ne_zero siteOf hx)
  rw [P.price_push, P.price_push] at bound
  exact ⟨_, hz, bound⟩

/-- **A step toward Lemma 15** [Anonymous, Lemma 15][Anonymous2026MonotoneCNF], in priced spaces.
This is not Lemma 15 itself, which is stated for unit sites of the manuscript's priced cones: that
those cones are priced spaces is not formalized. With the slots of site `i` placed at `u i`, within
distance one of `o`, and any biases `θ`, the exterior value is at most the weighted price of the
minor table plus `d log 2`. Through `Cslib.PartyTensor.SpectralSpace.toPricedSpace` it applies to
the library's spectral spaces, as in `Cslib.Circuits.exists_vandermonde_minorPrice`. -/
theorem exteriorValue_le_weightedPrice_add (P : PricedSpace K X)
    (C : Matrix (Fin k) (Fin (d * a)) K) (u : Fin d → X) (o : X) (hu : ∀ i, dist (u i) o ≤ 1)
    (θ : Fin (d * a) → ℝ) :
    exteriorValue P C (u ∘ siteOf) θ ≤
      P.weightedPrice (u ∘ siteOf) (minorTensor C) (binaryWeights θ) +
        ((d * Real.log 2 : ℝ) : EReal) := by
  refine exteriorValue_le fun h hh p x hx => ?_
  obtain ⟨x', hx', hle⟩ := price_exteriorSector_le P C u o hu θ h p hx
  have hh' : (0 : ℝ) < h := by exact_mod_cast hh
  refine le_trans ?_ (add_le_add
    (P.le_weightedPrice (u ∘ siteOf) (minorTensor C) (binaryWeights θ) hh _ hx') le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, div_add' _ _ _ hh'.ne']
  refine div_le_div_of_nonneg_right ?_ hh'.le
  have hcomm : (d : ℝ) * Real.log 2 * h = d * (h * Real.log 2) := by ring
  linarith

/-- **A step toward Lemma 15 in characteristic two**
[Anonymous, Lemma 15][Anonymous2026MonotoneCNF], in priced spaces: all signs are `1`, so for any
placement `y` of the columns and any biases `θ` the exterior value is at most the weighted price of
the minor table. Each exterior sector is the sector of the grouped power projected, leg by leg,
onto the prescribed degrees. -/
theorem exteriorValue_le_weightedPrice_of_charTwo [CharP K 2] (P : PricedSpace K X)
    (C : Matrix (Fin k) (Fin n) K) (y : Fin n → X) (θ : Fin n → ℝ) :
    exteriorValue P C y θ ≤ P.weightedPrice y (minorTensor C) (binaryWeights θ) := by
  classical
  refine exteriorValue_le fun h hh p x hx => ?_
  set W := (minorTensor C).sector (binaryWeights θ) h fun l => θ l * p l
  -- The degree projection, leg by leg.
  have hle : exteriorSector C h p ≤ W := by
    refine le_of_map (fun l v => if (univ.filter fun e => v e).card = p l then (1 : K) else 0)
      (fun _ v => v) fun z => ?_
    obtain ⟨x, hx⟩ : ∃ x : Fin n → Fin h → Bool, ∀ l, z l = x l := ⟨_, fun _ => rfl⟩
    change (exteriorSector C h p).entry (fun l => z l) =
      (∏ l, if (univ.filter fun e => z l e).card = p l then (1 : K) else 0) *
        W.entry (fun l => z l)
    simp only [hx, exteriorSector, W, sector, withEntry_entry, sum_binaryWeights]
    by_cases hD : ∀ l, (univ.filter fun e => x l e).card = p l
    · simp only [hD, implies_true, ↓reduceIte, Finset.prod_const_one, one_mul,
        exteriorForm_eq_neg_one_pow_mul_prod, CharTwo.neg_eq, one_pow]
      rfl
    · obtain ⟨l, hl⟩ := not_forall.mp hD
      simp only [hD, ↓reduceIte]
      rw [Finset.prod_eq_zero (f := fun l => if (univ.filter fun e => x l e).card = p l then
        (1 : K) else 0) (Finset.mem_univ l) (by simp [hl]), zero_mul]
  obtain ⟨_, x', hx'⟩ := (CoveredBy.single hle).exists_entry_ne_zero hx
  refine le_trans ?_ (P.le_weightedPrice y (minorTensor C) (binaryWeights θ) hh _ hx')
  rw [EReal.coe_le_coe_iff]
  gcongr
  exact P.price_le_of_le y hle hx

end Cslib.Circuits
