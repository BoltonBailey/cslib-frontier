/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedSolomonLayout.Concatenated
public import CslibFrontier.Foundations.Data.Code.SystematicReedSolomon

/-!
# Shortened Reed–Solomon transmission in descending order

The full word has a known zero prefix and a parity suffix. A layout drops the zeros
and possibly some trailing parity. Solving the consecutive power checks for the missing
parity has the same effect as running the systematic polynomial register.

The mathematical concatenated decoder uses the register for its membership test and
erasure-initialized Berlekamp–Massey on the data and parity positions. Its executable
counterpart searches the entire vector, including the zero prefix. When `N ≤ orderOf α`,
these original corollaries show agreement on every input by characterizing acceptance in
terms of distance from the same transmitted word.
-/

public section

namespace Cslib.Code.ReedSolomonLayout

open BerlekampMasseyBCHForney SystematicReedSolomon

variable {N k n : ℕ} (p : ReedSolomonLayout N k n) {F : Type*} [Field F] {α : F}

private theorem locatorsOn {S : Set (Fin N)} (hs : ∀ i ∈ S, i.rev.val < orderOf α) :
    Set.InjOn (fun i => α ^ i.rev.val) S ∧ ∀ i ∈ S, α ^ i.rev.val ≠ 0 := by
  constructor
  · intro i hi j hj h
    exact Fin.rev_injective (Fin.ext (pow_injOn_Iio_orderOf (hs i hi) (hs j hj) h))
  · intro i hi
    apply pow_ne_zero
    rintro rfl
    simpa only [orderOf_zero, Nat.not_lt_zero] using hs i hi

private theorem locators (hn : N ≤ orderOf α) :
    Function.Injective (fun i : Fin N => α ^ i.rev.val) ∧
      ∀ i : Fin N, α ^ i.rev.val ≠ 0 := by
  simpa only [Set.injOn_univ, Set.mem_univ, forall_const] using
    locatorsOn (S := Set.univ) (α := α) (fun i _ => i.rev.isLt.trans_le hn)

/-- Solving for parity at the descending powers gives the transmitted part of the
systematic register word. Only the parity suffix has to fit within one period. -/
theorem encodeVectorAt_eq_project_encode (hn : p.parity ≤ orderOf α) (m : Fin k → F) :
    (p.encodeVectorAt (fun i : Fin N => α ^ i.rev.val) m).get =
      p.project (encode N α p.parity m) := by
  have bound (i : Fin N) (h : N - p.parity ≤ i.val) : i.rev.val < orderOf α := by
    rw [Fin.val_rev]
    omega
  obtain ⟨hi, hne⟩ := locatorsOn (S := {i : Fin N | N - p.parity ≤ i.val}) bound
  exact p.encodeVectorAt_eq_of_syndromes hi hne m (syndromes_encode α m p.fits)
    (SystematicCyclic.encodeTransmission_zero _ m)
    (funext fun i => SystematicCyclic.encodeTransmission_systematic _ m p.fits i)

variable {B κ : Type*} [DecidableEq F] [Fintype κ] [DecidableEq B]

/-- Run the GMD threshold search and return just the systematic message. -/
noncomputable def decodeConcat (α : F) (inner : F → κ → B)
    (dec : (κ → B) → F) (d : ℕ) (y : Fin n × κ → B) : Option (Fin k → F) :=
  let data := fun x : Fin n → F => x ∘ Fin.castLE p.data_le
  let C := {x | p.project (encode N α p.parity (data x)) = x}
  let q : ReedSolomonLayout (k + p.parity) k n := ⟨p.parity, le_rfl, p.data_le, p.sent_le⟩
  let outer := fun E w => q.project (erasureBMDecode (fun i => α ^ i.rev.val)
    1 q.parity (q.erasures E) (q.pad w))
  (gmdDecode inner dec C outer d (n - k + 1) y).map data

/-- The threshold decoder accepts exactly within the strict product bound.
Only the `n - k` retained checks contribute to the radius. The known zero prefix
can extend beyond the period of `α`. -/
theorem decodeConcat_eq_some_iff (hn : k + p.parity ≤ orderOf α)
    {inner : F → κ → B} {dec : (κ → B) → F} {d : ℕ}
    (hinner : ∀ a b, a ≠ b → d ≤ hammingDist (inner a) (inner b))
    (hd : BitString.IsNearestDecoder inner dec) (m : Fin k → F) (y : Fin n × κ → B) :
    p.decodeConcat α inner dec d y = some m ↔
      2 * hammingDist (concat inner (p.project (encode N α p.parity m))) y <
      d * (n - k + 1) := by
  let tx := fun a : Fin k → F => p.project (encode N α p.parity a)
  let data := fun x : Fin n → F => x ∘ Fin.castLE p.data_le
  let q : ReedSolomonLayout (k + p.parity) k n := ⟨p.parity, le_rfl, p.data_le, p.sent_le⟩
  have hs : Function.LeftInverse data tx :=
    fun a => funext fun i => SystematicCyclic.encodeTransmission_systematic _ a p.fits i
  refine gmdDecode_map_eq_some_iff hs hinner hd ?_ m y
  intro E w a hb
  obtain ⟨hi, hne⟩ := locators hn
  have he : tx a = q.project (encode (k + p.parity) α q.parity a) := by
    funext i
    have h := p.fits
    have pos : (Fin.castLE p.length_le (Fin.natAdd p.zeros i)).rev =
        Fin.castLE p.fits (Fin.castLE q.length_le (Fin.natAdd q.zeros i)).rev := by
      apply Fin.ext
      change N - (p.zeros + i.val + 1) = k + p.parity - (q.zeros + i.val + 1)
      simp only [zeros, q]
      omega
    unfold tx project encode SystematicCyclic.encodeTransmission
    simp only [Function.comp_apply, pos]
    rfl
  rw [he] at hb ⊢
  exact congrArg q.project (q.erasureBMDecode_project hne hi
    (syndromes_encode α a q.fits) (SystematicCyclic.encodeTransmission_zero _ a)
    (Nat.le_of_lt_succ hb))

/-- The vector implementation agrees with the mathematical decoder on every input,
including when both reject. -/
theorem decodeConcatVectorAt_eq_decodeConcat (hn : N ≤ orderOf α)
    {inner : F → κ → B} {dec : (κ → B) → F} {d : ℕ}
    (hinner : ∀ a b, a ≠ b → d ≤ hammingDist (inner a) (inner b))
    (hd : BitString.IsNearestDecoder inner dec) (y : Fin n × κ → B) :
    p.decodeConcatVectorAt (fun i : Fin N => α ^ i.rev.val) inner dec d y =
      p.decodeConcat α inner dec d y := by
  obtain ⟨hi, hne⟩ := locators hn
  apply Option.ext
  intro m
  rw [p.decodeConcatVectorAt_eq_some_iff hi hne hinner hd,
    p.decodeConcat_eq_some_iff (p.fits.trans hn) hinner hd,
    p.encodeVectorAt_eq_project_encode ((Nat.le_add_left _ _).trans (p.fits.trans hn))]

end Cslib.Code.ReedSolomonLayout
