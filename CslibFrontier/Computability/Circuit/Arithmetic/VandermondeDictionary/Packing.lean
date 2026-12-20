/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ParityCorrection
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.RowLetters

/-!
# Packing exterior copies by rows and batches

Pack a matrix's exterior copies into row letters. Each letter records the occupied slots
of its row over one batch. The sign comparing all copies with a product of batches factors
into local row signs and a parity tensor with one bit per row per batch.

This gives the weighted price comparison in the proof of Theorem 11.2 of
[OpenAI2026HamiltonianPermanent] in a priced space. Repeating each sector makes its copy count a
multiple of the batch size before taking the supremum.

## Main definitions

* `Cslib.Circuits.packedExterior` places the exterior form of one batch on the rows.

## Main results

* `Cslib.Circuits.exteriorSector_pow_le` embeds repeated sectors in one larger sector.
* `Cslib.Circuits.exteriorValue_le_packed` bounds the scaled, shifted exterior value by
  the ordinary weighted price plus the cost of one parity bit per row.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Matrix Cslib.PartyTensor
open Cslib.ForMathlib.Matrix (exteriorForm exteriorForm_eq_neg_one_pow_mul_prod)

variable {d q b ℓ k n h : ℕ}

section Batches

variable {K : Type*} [Field K]

private theorem card_copyInversions_flip (x : Fin n → Fin h → Bool) :
    (copyInversions (Function.swap x)).card = (copyInversions x).card := by
  let e : ((Fin h × Fin n) × (Fin h × Fin n)) ≃ ((Fin n × Fin h) × (Fin n × Fin h)) :=
    (Equiv.prodComm _ _).trans ((Equiv.prodComm _ _).prodCongr (Equiv.prodComm _ _))
  apply Finset.card_equiv e
  rintro ⟨⟨i, j⟩, ⟨i', j'⟩⟩
  simp [copyInversions, e, Function.swap, and_comm, and_left_comm]

/-- The occupied bits in a single batch of consecutive copies. -/
private def batchWord (x : Fin n → Fin (ℓ * b) → Bool) (a : Fin ℓ) (j : Fin n)
    (e : Fin b) : Bool := x j (finProdFinEquiv (a, e))

/-- The parity of the number of occupied copies of a slot in each batch. -/
private def batchParity (x : Fin n → Fin (ℓ * b) → Bool) (j : Fin n) (a : Fin ℓ) : Bool :=
  decide (Odd (univ.filter fun e : Fin b => batchWord x a j e).card)

private theorem neg_one_pow_batchParity (x : Fin n → Fin (ℓ * b) → Bool) :
    (-1 : ℤ) ^ (copyInversions x).card =
      (∏ a, (-1 : ℤ) ^ (copyInversions (batchWord x a)).card) *
        (-1 : ℤ) ^ (copyInversions (batchParity x)).card := by
  have h := neg_one_pow_copyInversions (Function.swap x)
  have hs (a : Fin ℓ) :
      siteWord (Function.swap x) a = Function.swap (batchWord x a) := rfl
  have hp : siteParity (Function.swap x) = Function.swap (batchParity x) := rfl
  rw [hp, card_copyInversions_flip x] at h
  have hc (a : Fin ℓ) : (copyInversions (siteWord (Function.swap x) a)).card =
      (copyInversions (batchWord x a)).card := hs a ▸ card_copyInversions_flip (batchWord x a)
  simp only [hc] at h
  change _ = _ * (-1 : ℤ) ^ (copyInversions (Function.swap (batchParity x))).card at h
  rwa [card_copyInversions_flip (batchParity x)] at h

/-- Each batch supplies its own exterior coefficient. The remaining sign uses only the
parity of the number of occupied copies in each slot of each batch. -/
private theorem exteriorForm_eq_batch_product (C : Matrix (Fin k) (Fin n) K)
    (x : Fin n → Fin (ℓ * b) → Bool) :
    exteriorForm C (ℓ * b) x = (-1 : K) ^ (copyInversions (batchParity x)).card *
      ∏ a, exteriorForm C b (batchWord x a) := by
  have hs := congrArg (Int.cast : ℤ → K) (neg_one_pow_batchParity x)
  push_cast at hs
  simp only [exteriorForm_eq_neg_one_pow_mul_prod, Finset.prod_mul_distrib, hs]
  have hprod := finProdFinEquiv.prod_comp
    (fun e : Fin (ℓ * b) => C.minorTable fun j => x j e)
  rw [Fintype.prod_prod_type] at hprod
  rw [← hprod]
  unfold batchWord
  ring

/-- Regrouping by rows contributes one local sign per row and a sign on the
batch parity words. -/
private theorem exteriorForm_eq_batches (C : Matrix (Fin k) (Fin (d * q)) K)
    (x : Fin (d * q) → Fin (ℓ * b) → Bool) :
    exteriorForm C (ℓ * b) x =
      (∏ i, (-1 : K) ^ (copyInversions (siteWord (batchParity x) i)).card) *
        ((-1) ^ (copyInversions (siteParity (batchParity x))).card *
          ∏ a, exteriorForm C b (batchWord x a)) := by
  have h := congrArg (Int.cast : ℤ → K) (neg_one_pow_copyInversions (batchParity x))
  push_cast at h
  rw [exteriorForm_eq_batch_product, h, mul_assoc]

/-- A batch of exterior copies, with a single bit-matrix letter at each row. -/
@[expose] noncomputable def packedExterior (C : Matrix (Fin k) (Fin (d * q)) K) (b : ℕ) :
    PartyTensor K (Fin d) where
  Index _ := Fin q → Fin b → Bool
  entry y := exteriorForm C b fun j =>
    y (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

end Batches

variable {K : Type} [Field K]

/-- Total weight on a row with prescribed slot degrees in a collection of batches. -/
private noncomputable def packedRowWeight (θ : Fin q → ℝ) (h : ℕ)
    (p : Fin (d * q) → ℕ) (i : Fin d) : ℝ :=
  ∑ j, (θ j * p (finProdFinEquiv (i, j)) - h * max (θ j) 0)

private theorem sum_batch_weight (θ : Fin q → ℝ) (p : Fin (d * q) → ℕ) (i : Fin d)
    (x : Fin (d * q) → Fin (ℓ * b) → Bool)
    (hp : ∀ j, (univ.filter fun e => x j e).card = p j) :
    ∑ a : Fin ℓ, RowLetters.weight θ (siteWord (batchWord x a) i) =
      packedRowWeight θ (ℓ * b) p i := by
  unfold RowLetters.weight packedRowWeight
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  let f := fun e : Fin (ℓ * b) =>
    θ j * (if x (finProdFinEquiv (i, j)) e then 1 else 0) - max (θ j) 0
  have he := finProdFinEquiv.sum_comp f
  rw [Fintype.sum_prod_type] at he
  change (∑ a : Fin ℓ, ∑ c : Fin b, f (finProdFinEquiv (a, c))) = _
  rw [he]
  simp only [f, sum_sub_distrib, ← Finset.mul_sum, sum_ite, sum_const, nsmul_eq_mul,
    card_univ, Fintype.card_fin, hp, mul_one, mul_zero, add_zero]

/-- At any prescribed slot degrees the exterior tensor on all copies, grouped by rows,
restricts from a weighted sector of the ordinary batch power times a parity tensor with
one bit per row per batch [OpenAI2026HamiltonianPermanent, proof of Theorem 11.2]. -/
private theorem push_exteriorSector_le_batch (C : Matrix (Fin k) (Fin (d * q)) K) (θ : Fin q → ℝ)
    (b ℓ : ℕ) (p : Fin (d * q) → ℕ) :
    push siteOf (exteriorSector C (ℓ * b) p) ≤ paritySign K d ℓ *
      (packedExterior C b).sector (fun _ => RowLetters.weight θ) ℓ
        (packedRowWeight θ (ℓ * b) p) := by
  let W := fun i : Fin d => ∀ _ : {l : Fin (d * q) // siteOf l = i}, Fin (ℓ * b) → Bool
  let factor (i : Fin d) (x : W i) : K :=
    if ∀ l, (univ.filter fun e => x l e).card = p l.val then
      (-1) ^ (copyInversions (batchParity (localSiteWord i x))).card else 0
  let par (i : Fin d) (x : W i) (a : Fin ℓ) : Bool :=
    decide (Odd (univ.filter fun j => batchParity (localSiteWord i x) j a).card)
  let batch (i : Fin d) (x : W i) (a : Fin ℓ) := batchWord (localSiteWord i x) a
  apply le_of_map factor (fun i x => (par i x, batch i x))
  intro X
  let x : Fin (d * q) → Fin (ℓ * b) → Bool := fun j => X (siteOf j) ⟨j, rfl⟩
  have hX (i : Fin d) (j : {l : Fin (d * q) // siteOf l = i}) : X i j = x j.val := by
    obtain ⟨j, rfl⟩ := j
    rfl
  have hword (i : Fin d) : localSiteWord i (X i) = siteWord x i := by
    funext j
    exact hX _ _
  have hpar (i : Fin d) : par i (X i) = siteParity (batchParity x) i := by
    dsimp only [par]
    rw [hword]
    rfl
  have hbatch (i : Fin d) (a : Fin ℓ) : batch i (X i) a = siteWord (batchWord x a) i := by
    dsimp only [batch]
    rw [hword]
    rfl
  change (exteriorSector C (ℓ * b) p).entry x = (∏ i, factor i (X i)) *
    ((paritySign K d ℓ).entry (fun i => par i (X i)) *
      ((packedExterior C b).sector _ ℓ _).entry (fun i a => batch i (X i) a))
  by_cases hp : ∀ j, (univ.filter fun e => x j e).card = p j
  · have hf (i : Fin d) : factor i (X i) =
        (-1 : K) ^ (copyInversions (siteWord (batchParity x) i)).card := by
      simp only [factor, hX, hp, implies_true, ↓reduceIte, hword]
      rfl
    have hw (a : Fin ℓ) :
        (packedExterior C b).entry (fun i => siteWord (batchWord x a) i) =
          exteriorForm C b (batchWord x a) := by
      apply congrArg (exteriorForm C b)
      funext j
      exact congrArg (batchWord x a) (finProdFinEquiv.apply_symm_apply j)
    simp only [exteriorSector, hp, implies_true, ↓reduceIte, hf, hpar, hbatch, sector,
      withEntry_entry, sum_batch_weight θ p _ x hp, paritySign]
    change _ = _ * (_ * ∏ a : Fin ℓ,
      (packedExterior C b).entry (fun i => siteWord (batchWord x a) i))
    simpa only [hw] using exteriorForm_eq_batches C x
  · obtain ⟨j, hj⟩ := not_forall.mp hp
    have hf : factor (siteOf j) (X (siteOf j)) = 0 := by
      apply ite_eq_right_iff.mpr
      intro h
      exact (hj (by simpa only [hX] using h ⟨j, rfl⟩)).elim
    simp only [exteriorSector, hp, ↓reduceIte]
    rw [Finset.prod_eq_zero (f := fun i => factor i (X i)) (Finset.mem_univ (siteOf j)) hf,
      zero_mul]

/-- Repeating a prescribed exterior sector embeds its power into the sector with all
copy counts and degrees multiplied by the repetition count. In a fixed sector the
sign between batches is constant and can be absorbed into a local scalar. -/
theorem exteriorSector_pow_le {n : ℕ} (C : Matrix (Fin k) (Fin n) K)
    (h m : ℕ) (p : Fin n → ℕ) :
    exteriorSector C h p ^ m ≤ exteriorSector C (m * h) (fun j => m * p j) := by
  let parity : Fin n → Fin m → Bool := fun j _ => decide (Odd (p j))
  let sign : K := (-1) ^ (copyInversions parity).card
  obtain ⟨w, hw⟩ : ∃ w : Fin n → K, ∏ j, w j = sign := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl h => exact ⟨fun _ => 1, by simp [sign, copyInversions]⟩
    | inr h =>
      obtain ⟨j₀⟩ := h
      exact ⟨fun j => if j = j₀ then sign else 1, by simp⟩
  let valid (j : Fin n) (v : Fin m → Fin h → Bool) :=
    ∀ a, (univ.filter fun e => v a e).card = p j
  let flatten (v : Fin m → Fin h → Bool) (j : Fin (m * h)) :=
    v (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  classical
  apply le_of_map (fun j v => if valid j v then w j else 0) (fun _ => flatten)
  intro x
  change Fin n → Fin m → Fin h → Bool at x
  let z := fun j => flatten (x j)
  have hz (a : Fin m) : batchWord z a = fun j => x j a := by
    funext j e
    simp only [batchWord, z, flatten, Equiv.symm_apply_apply]
  by_cases hg : ∀ j, valid j (x j)
  · have hcount (j) : (univ.filter fun e => z j e).card = m * p j := by
      calc
        _ = ∑ a : Fin m, (univ.filter fun e => x j a e).card := by
          rw [card_filter, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
          simp only [card_filter, z, flatten, Equiv.symm_apply_apply]
        _ = _ := by simp [show ∀ a, (univ.filter fun e => x j a e).card = p j from hg j]
    have hpar : batchParity z = parity := by
      funext j a
      simp only [batchParity, hz, show (univ.filter fun e => x j a e).card = _ from hg j a, parity]
    change (∏ a, (exteriorSector C h p).entry (fun j => x j a)) =
      (∏ j, if valid j (x j) then w j else 0) *
        (exteriorSector C (m * h) _).entry z
    simp only [exteriorSector, hg, ↓reduceIte, hcount, implies_true, hw]
    rw [exteriorForm_eq_batch_product, hpar, ← mul_assoc]
    have hsign : sign * (-1 : K) ^ (copyInversions parity).card = 1 := by
      dsimp only [sign]
      rw [← mul_pow]
      simp
    rw [hsign, one_mul]
    refine prod_congr rfl fun a _ => ?_
    rw [hz, ite_eq_left (fun j => hg j a)]
  · obtain ⟨j, hj⟩ := not_forall.mp hg
    rw [prod_eq_zero (f := fun j => if valid j (x j) then w j else 0)
      (mem_univ j) (ite_eq_right hj), zero_mul]
    change (∏ a, (exteriorSector C h p).entry (fun j => x j a)) = 0
    obtain ⟨a, ha⟩ := not_forall.mp hj
    apply prod_eq_zero (mem_univ a)
    exact ite_eq_right (fun hall => ha (hall j))

variable {X : Type*} [PseudoMetricSpace X]

private theorem sum_packedRowWeight (θ : Fin q → ℝ) (h m : ℕ) (p : Fin (d * q) → ℕ) :
    ∑ i, packedRowWeight θ (h * m) (fun j => m * p j) i =
      m * (∑ l, θ (finProdFinEquiv.symm l).2 * p l) - h * m * (d * ∑ j, max (θ j) 0) := by
  have he := finProdFinEquiv.sum_comp (fun l : Fin (d * q) => θ (finProdFinEquiv.symm l).2 * p l)
  rw [Fintype.sum_prod_type] at he
  simp only [Equiv.symm_apply_apply] at he
  simp only [packedRowWeight, sum_sub_distrib, Nat.cast_mul, ← he]
  simp_rw [show ∀ (i : Fin d) (j : Fin q), θ j * ((m : ℝ) * p (finProdFinEquiv (i, j))) =
    m * (θ j * p (finProdFinEquiv (i, j))) by intros; ring, ← Finset.mul_sum]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- The biased score of every nonzero coordinate exterior sector, scaled to a batch and shifted
by the common row credits, is bounded by the ordinary weighted price plus `d log 2`.
Repeating the original sector makes its copy count a multiple of the batch size. -/
private theorem exteriorSector_score_le_batch
    (P : PricedSpace K X) (C : Matrix (Fin k) (Fin (d * q)) K) (u : Fin d → X) (o : X)
    (hu : ∀ i, dist (u i) o ≤ 1) (θ : Fin q → ℝ) (b : ℕ) {h : ℕ} (hh : 1 ≤ h)
    (p : Fin (d * q) → ℕ) {x : ∀ j, (exteriorSector C h p).Index j}
    (hx : (exteriorSector C h p).entry x ≠ 0) :
    ((b * ((P.price (u ∘ siteOf) (exteriorSector C h p) +
        ∑ l, θ (finProdFinEquiv.symm l).2 * p l) / h - d * ∑ j, max (θ j) 0) : ℝ) : EReal) ≤
      P.weightedPrice u (packedExterior C b) (fun _ => RowLetters.weight θ) +
        ((d * Real.log 2 : ℝ) : EReal) := by
  let T := exteriorSector C h p
  let p' := fun j => b * p j
  have hle : T ^ b ≤ exteriorSector C (h * b) p' := by
    simpa only [Nat.mul_comm b h] using exteriorSector_pow_le C h b p
  have hnz : (T ^ b).entry (fun j _ => x j) ≠ 0 := by
    change (∏ _ : Fin b, T.entry x) ≠ 0
    exact prod_ne_zero_iff.mpr fun _ _ => hx
  obtain ⟨_, y, hy⟩ := (CoveredBy.single hle).exists_entry_ne_zero hnz
  have hpow := P.price_le_of_le (u ∘ siteOf) hle hnz
  rw [P.price_pow] at hpow
  obtain ⟨z, hz, hbatch⟩ := price_le_of_le_paritySign_mul P u o hu
    (push_exteriorSector_le_batch C θ b h p') (push_entry_ne_zero siteOf hy)
  rw [P.price_push] at hbatch
  have hscore := P.le_weightedPrice u (packedExterior C b) (fun _ => RowLetters.weight θ)
    hh (packedRowWeight θ (h * b) p') hz
  refine le_trans ?_ (add_le_add hscore le_rfl)
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, sum_packedRowWeight]
  have hpos : (0 : ℝ) < h := by exact_mod_cast hh
  change _ ≤ (P.price u _ + _) / h + _
  field_simp [hpos.ne']
  linarith only [hpow.trans hbatch]

/-- **From exterior sectors to ordinary powers** [OpenAI2026HamiltonianPermanent,
proof of Theorem 11.2]. The scaled, shifted exterior value is bounded above by the
weighted price of `b` packed copies plus one parity bit per row. -/
theorem exteriorValue_le_packed
    (P : PricedSpace K X) (C : Matrix (Fin k) (Fin (d * q)) K) (u : Fin d → X) (o : X)
    (hu : ∀ i, dist (u i) o ≤ 1) (θ : Fin q → ℝ) {b : ℕ} (hb : 0 < b) :
    (b : EReal) * (exteriorValue P C (u ∘ siteOf)
        (fun l => θ (finProdFinEquiv.symm l).2) - ((d * ∑ j, max (θ j) 0 : ℝ) : EReal)) ≤
      P.weightedPrice u (packedExterior C b) (fun _ => RowLetters.weight θ) +
        ((d * Real.log 2 : ℝ) : EReal) := by
  let β := P.weightedPrice u (packedExterior C b) (fun _ => RowLetters.weight θ) +
    ((d * Real.log 2 : ℝ) : EReal)
  let c : ℝ := d * ∑ j, max (θ j) 0
  have hpos : 0 < (b : EReal) := by exact_mod_cast hb
  have he (v : EReal) : b * (v - c) ≤ β ↔ v ≤ β / b + c := by
    rw [mul_comm, ← EReal.le_div_iff_mul_le hpos (EReal.coe_ne_top _),
      EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c))]
  refine (he _).mpr (exteriorValue_le fun h hh p x hx => ?_)
  apply (he _).mp
  rw [← EReal.coe_natCast (n := b), ← EReal.coe_sub, ← EReal.coe_mul]
  exact exteriorSector_score_le_batch P C u o hu θ b hh p hx

end Cslib.Circuits
