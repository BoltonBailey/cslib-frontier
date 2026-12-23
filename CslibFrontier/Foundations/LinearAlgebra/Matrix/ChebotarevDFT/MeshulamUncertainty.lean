/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.MeshulamBound
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ChebotarevDFT.TaoUncertainty
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import CslibFrontier.Foundations.Data.ZMod.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Meshulam's finite-abelian-group Fourier uncertainty theorem

Purely algebraic formalization (without `Real` or `Complex`) of Meshulam's exact Fourier
uncertainty principle on arbitrary finite abelian product groups `∀ t : Fin r, ZMod (ns t)` of
order `n = ∏ t, ns t` over characteristic-zero fields `K`:

1. **Lower bound (`Cslib.ForMathlib.Matrix.abelianDFT_support_ge_meshulamBound`):** Every nonzero
   `f` with `|supp(f)| ≤ k` satisfies `meshulamBound n k ≤ |supp(abelianDFT ζ f)|`, proved by
   strong induction on `n` via Cooley–Tukey prime-subgroup factorization, Tao's prime uncertainty
   principle, and `Cslib.ForMathlib.Matrix.meshulamBound_step_le`.
2. **Exact attainment (`Cslib.ForMathlib.Matrix.exists_abelianDFT_support_eq_meshulamBound`):** For
   every `1 ≤ k ≤ n`, there exists a nonzero `f` with `|supp(f)| ≤ k` and exact equality
   `|supp(abelianDFT ζ f)| = meshulamBound n k`, constructed by peeling a prime-step minimizer
   across coordinates and tensoring subgroup indicators with a Tao exact-support witness.
3. **Cyclic specialization (`Cslib.ForMathlib.Matrix.zmodDFT_meshulam_pincer`):** Packages the
   lower bound, exact attainment for all `1 ≤ k ≤ n`, and subgroup-coset attainment `(d, n / d)`
   for every `d ∣ n` on `ZMod n` as the `Prop`-valued structure
   `Cslib.ForMathlib.Matrix.ZModDFTMeshulamPincer`.

## Main definitions

* `Cslib.ForMathlib.Matrix.ZModDFTMeshulamPincer`: `Prop`-valued structure packaging Meshulam's
  lower bound, exact attainment across `1 ≤ k ≤ n`, and divisor-pair attainment `(d, n / d)` on
  `ZMod n`.

## Main results

* `Cslib.ForMathlib.Matrix.abelianDFT_support_ge_meshulamBound`: Meshulam's uncertainty lower bound
  on every finite abelian product `∀ t : Fin r, ZMod (ns t)`.
* `Cslib.ForMathlib.Matrix.exists_abelianDFT_support_eq_meshulamBound`: exact attainment of
  `meshulamBound n k` for every `1 ≤ k ≤ n`.
* `Cslib.ForMathlib.Matrix.zmodDFT_meshulam_pincer`: cyclic specialization of Meshulam's
  uncertainty pincer on `ZMod n`.

## Implementation notes

* The inductive lower bound factors a prime `p ∣ ns t₀` out of coordinate `t₀` using explicit
  digit-splitting equivalences `zmodProdEquiv` and `piUpdateZModEquiv`, expressing `abelianDFT ζ f`
  as a `ZMod p`-DFT of twisted lower-order abelian DFTs.

## References

* R. Meshulam, *An uncertainty inequality for finite abelian groups*, European J. Combin.
  27(1):63-67, 2006 (arXiv:math/0312407v1, Theorem 1.2 p. 2, Propositions 1.3-1.4 p. 3; proves
  the consecutive-divisor lower bound `u(n, k)`, refined here via divisor chains `d₁ ∣ d₂ ∣ n`).
* T. Tao, *An uncertainty principle for cyclic groups of prime order*, Math. Res. Lett.
  12(1):121-127, 2005 (arXiv:math/0308286v6, Theorem 1.1 p. 2).
-/

assert_not_exists Real

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix
open scoped BigOperators

section GroupTransformHelpers

private theorem zmod_sum_char_orthog {K : Type*} [Field K] {m : ℕ} [NeZero m] {ω : K}
    (hω : IsPrimitiveRoot ω m) (a b : ZMod m) :
    ∑ x : ZMod m, ω ^ (a.val * x.val) * (ω⁻¹) ^ (b.val * x.val) =
      if a = b then (m : K) else 0 := by
  rw [← Equiv.sum_comp (ZMod.finEquiv m).toEquiv]
  have hsum : ∑ i : Fin m, ω ^ (a.val * ((ZMod.finEquiv m).toEquiv i).val) *
        (ω⁻¹) ^ (b.val * ((ZMod.finEquiv m).toEquiv i).val) =
      ∑ i : Fin m, (ω⁻¹) ^ (b.val * i.val) * ω ^ (a.val * i.val) :=
    Finset.sum_congr rfl fun i _ => by
      change ω ^ (a.val * (ZMod.finEquiv m i).val) * (ω⁻¹) ^ (b.val * (ZMod.finEquiv m i).val) = _
      rw [ZMod.val_finEquiv, mul_comm]
  rw [hsum, sum_pow_inv_mul_pow_eq hω b.val_lt a.val_lt]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (ZMod.val_injective m h1.symm) h2
  · exact absurd (congrArg ZMod.val h2.symm) h1
  · rfl

private theorem abelianDFT_ne_zero_of_ne_zero {K : Type*} [Field K] [CharZero K]
    {r : ℕ} {ns : Fin r → ℕ} [∀ t, NeZero (ns t)] {ζ : Fin r → K}
    (hζ : ∀ t : Fin r, IsPrimitiveRoot (ζ t) (ns t))
    {f : (∀ t : Fin r, ZMod (ns t)) → K} (hf : f ≠ 0) :
    ∃ ξ : ∀ t : Fin r, ZMod (ns t), abelianDFT ζ f ξ ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hf
  have hinv_zero : (∑ ξ : ∀ t : Fin r, ZMod (ns t),
      abelianDFT ζ f ξ * ∏ t : Fin r, ((ζ t)⁻¹) ^ ((y t).val * (ξ t).val)) = 0 :=
    Finset.sum_eq_zero fun ξ _ => by rw [hall ξ, zero_mul]
  have hinv_eval : (∑ ξ : ∀ t : Fin r, ZMod (ns t),
      abelianDFT ζ f ξ * ∏ t : Fin r, ((ζ t)⁻¹) ^ ((y t).val * (ξ t).val)) =
      f y * ∏ t : Fin r, (ns t : K) := by
    dsimp only [abelianDFT]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have hrow : ∀ x : ∀ t : Fin r, ZMod (ns t),
        (∑ ξ : ∀ t : Fin r, ZMod (ns t),
          f x * (∏ t : Fin r, ζ t ^ ((x t).val * (ξ t).val)) *
            ∏ t : Fin r, ((ζ t)⁻¹) ^ ((y t).val * (ξ t).val)) =
        if x = y then f y * ∏ t : Fin r, (ns t : K) else 0 := fun x => by
      simp_rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.mul_sum]
      rw [← Fintype.prod_sum (fun (t : Fin r) (z : ZMod (ns t)) =>
        ζ t ^ ((x t).val * z.val) * ((ζ t)⁻¹) ^ ((y t).val * z.val))]
      simp_rw [zmod_sum_char_orthog (hζ _) _ _]
      split_ifs with hxy
      · subst hxy
        simp
      · obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hxy
        rw [Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀]), mul_zero]
    simp only [hrow, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hinv_eval] at hinv_zero
  exact mul_ne_zero hy
    (Finset.prod_ne_zero_iff.mpr fun t _ => Nat.cast_ne_zero.mpr (NeZero.ne (ns t))) hinv_zero

private theorem ncard_ne_zero_eq_card_filter {α β : Type*} [Fintype α] [Zero β] [DecidableEq β]
    (f : α → β) :
    {x : α | f x ≠ 0}.ncard = (Finset.univ.filter fun x => f x ≠ 0).card := by
  simpa only [Finset.coe_filter, Finset.mem_univ, true_and] using
    Set.ncard_coe_finset (Finset.univ.filter fun x => f x ≠ 0)

private theorem ncard_ne_zero_eq_sum_card_filter_snd {α β γ K : Type*}
    [Fintype α] [Fintype β] [Zero K] [DecidableEq K]
    (e : α × β ≃ γ) (f : γ → K) :
    {x : γ | f x ≠ 0}.ncard = ∑ a : α, (Finset.univ.filter fun b : β => f (e (a, b)) ≠ 0).card := by
  let _ : Fintype γ := Fintype.ofEquiv _ e
  rw [ncard_ne_zero_eq_card_filter, Finset.card_filter, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm

private def zmodCast {a b : ℕ} (h : a = b) (z : ZMod a) : ZMod b :=
  Eq.mp (congrArg ZMod h) z

@[simp] private theorem zmodCast_val {a b : ℕ} (h : a = b) (z : ZMod a) :
    (zmodCast h z).val = z.val := by
  subst h
  rfl

@[simp] private theorem zmodCast_zmodCast {a b c : ℕ} (h1 : a = b) (h2 : b = c) (z : ZMod a) :
    zmodCast h2 (zmodCast h1 z) = zmodCast (h1.trans h2) z := by
  subst h1
  subst h2
  rfl

@[simp] private theorem zmodCast_rfl {a : ℕ} (z : ZMod a) : zmodCast rfl z = z := rfl

private def zmodProdEquiv (a b N : ℕ) [NeZero a] [NeZero b] [NeZero N] (hab : a * b = N) :
    ZMod a × ZMod b ≃ ZMod N where
  toFun := fun xy => ((b * xy.fst.val + xy.snd.val : ℕ) : ZMod N)
  invFun := fun z => (((z.val / b : ℕ) : ZMod a), ((z.val % b : ℕ) : ZMod b))
  left_inv := fun xy => by
    have hb_pos : 0 < b := NeZero.pos b
    have hx_lt : xy.fst.val < a := xy.fst.val_lt
    have hy_lt : xy.snd.val < b := xy.snd.val_lt
    have hval_lt : b * xy.fst.val + xy.snd.val < N := by
      calc b * xy.fst.val + xy.snd.val < b * (xy.fst.val + 1) := by
            rw [mul_add, mul_one]
            omega
        _ ≤ b * a := Nat.mul_le_mul_left b (by omega)
        _ = N := mul_comm b a ▸ hab
    apply Prod.ext
    · dsimp only
      rw [ZMod.val_natCast_of_lt hval_lt, Nat.mul_add_div hb_pos,
        Nat.div_eq_zero_iff.mpr (Or.inr hy_lt), add_zero, ZMod.natCast_zmod_val]
    · dsimp only
      rw [ZMod.val_natCast_of_lt hval_lt, Nat.mul_add_mod, Nat.mod_eq_of_lt hy_lt,
        ZMod.natCast_zmod_val]
  right_inv := fun z => by
    have hb_pos : 0 < b := NeZero.pos b
    have hlt_a : z.val / b < a := Nat.div_lt_of_lt_mul (mul_comm a b ▸ hab ▸ z.val_lt)
    have hlt_b : z.val % b < b := Nat.mod_lt _ hb_pos
    dsimp only
    rw [ZMod.val_natCast_of_lt hlt_a, ZMod.val_natCast_of_lt hlt_b, Nat.div_add_mod,
      ZMod.natCast_zmod_val]

private theorem zmodProdEquiv_val {a b N : ℕ} [NeZero a] [NeZero b] [NeZero N] (hab : a * b = N)
    (x : ZMod a) (y : ZMod b) :
    (zmodProdEquiv a b N hab (x, y)).val = b * x.val + y.val :=
  ZMod.val_natCast_of_lt <| by
    have := x.val_lt
    have := y.val_lt
    nlinarith

private def piUpdateZModEquiv {r : ℕ} (ns : Fin r → ℕ) (t₀ : Fin r) (p q₀ : ℕ)
    (e₀ : ZMod p × ZMod q₀ ≃ ZMod (ns t₀)) :
    ZMod p × (∀ t : Fin r, ZMod (Function.update ns t₀ q₀ t)) ≃ (∀ t : Fin r, ZMod (ns t)) where
  toFun := fun uy t =>
    if ht : t = t₀ then
      zmodCast (congrArg ns ht.symm)
        (e₀ (uy.fst, zmodCast (Function.update_self t₀ q₀ ns) (uy.snd t₀)))
    else
      zmodCast (Function.update_of_ne ht q₀ ns) (uy.snd t)
  invFun := fun x =>
    ((e₀.symm (x t₀)).fst,
     fun t => if ht : t = t₀ then
       zmodCast ((congrArg (Function.update ns t₀ q₀) ht).trans
         (Function.update_self t₀ q₀ ns)).symm (e₀.symm (x t₀)).snd
     else
       zmodCast (Function.update_of_ne ht q₀ ns).symm (x t))
  left_inv := fun uy => by
    apply Prod.ext
    · simp
    · funext t
      by_cases ht : t = t₀
      · subst ht
        simp
      · simp [ht]
  right_inv := fun x => by
    funext t
    by_cases ht : t = t₀
    · subst ht
      simp
    · simp [ht]

private theorem piUpdateZModEquiv_val_self {r : ℕ} (ns : Fin r → ℕ) (t₀ : Fin r) (p q₀ : ℕ)
    (e₀ : ZMod p × ZMod q₀ ≃ ZMod (ns t₀))
    (u : ZMod p) (y : ∀ t : Fin r, ZMod (Function.update ns t₀ q₀ t)) :
    (piUpdateZModEquiv ns t₀ p q₀ e₀ (u, y) t₀).val =
      (e₀ (u, zmodCast (Function.update_self t₀ q₀ ns) (y t₀))).val := by
  simp [piUpdateZModEquiv]

private theorem piUpdateZModEquiv_val_ne {r : ℕ} (ns : Fin r → ℕ) (t₀ : Fin r) (p q₀ : ℕ)
    (e₀ : ZMod p × ZMod q₀ ≃ ZMod (ns t₀))
    (u : ZMod p) (y : ∀ t : Fin r, ZMod (Function.update ns t₀ q₀ t)) {t : Fin r} (ht : t ≠ t₀) :
    (piUpdateZModEquiv ns t₀ p q₀ e₀ (u, y) t).val = (y t).val := by
  simp [piUpdateZModEquiv, ht]

private def cooleyTukeyTime {r : ℕ} (ns : Fin r → ℕ) (t₀ : Fin r) (p q₀ : ℕ)
    [NeZero p] [NeZero q₀] [NeZero (ns t₀)] (hpq₀ : p * q₀ = ns t₀) :
    ZMod p × (∀ t : Fin r, ZMod (Function.update ns t₀ q₀ t)) ≃ (∀ t : Fin r, ZMod (ns t)) :=
  piUpdateZModEquiv ns t₀ p q₀
    ((Equiv.prodComm (ZMod p) (ZMod q₀)).trans (zmodProdEquiv q₀ p (ns t₀) (mul_comm p q₀ ▸ hpq₀)))

private def cooleyTukeyFreq {r : ℕ} (ns : Fin r → ℕ) (t₀ : Fin r) (p q₀ : ℕ)
    [NeZero p] [NeZero q₀] [NeZero (ns t₀)] (hpq₀ : p * q₀ = ns t₀) :
    ZMod p × (∀ t : Fin r, ZMod (Function.update ns t₀ q₀ t)) ≃ (∀ t : Fin r, ZMod (ns t)) :=
  piUpdateZModEquiv ns t₀ p q₀ (zmodProdEquiv p q₀ (ns t₀) hpq₀)

private theorem abelianDFT_cooley_tukey {K : Type*} [Field K] {r : ℕ} {ns : Fin r → ℕ}
    [∀ t, NeZero (ns t)] {t₀ : Fin r} {p q₀ : ℕ} [NeZero p] [NeZero q₀]
    [∀ t, NeZero (Function.update ns t₀ q₀ t)]
    (hpq₀ : p * q₀ = ns t₀) {ζ : Fin r → K} (hζt₀ : IsPrimitiveRoot (ζ t₀) (ns t₀))
    (f : (∀ t : Fin r, ZMod (ns t)) → K) (v : ZMod p)
    (ψ : ∀ t : Fin r, ZMod (Function.update ns t₀ q₀ t)) :
    abelianDFT ζ f (cooleyTukeyFreq ns t₀ p q₀ hpq₀ (v, ψ)) =
      zmodDFT (ζ t₀ ^ q₀) (fun u => ζ t₀ ^ (u.val * (ψ t₀).val) *
        abelianDFT (Function.update ζ t₀ (ζ t₀ ^ p))
          (fun y => f (cooleyTukeyTime ns t₀ p q₀ hpq₀ (u, y))) ψ) v := by
  rw [abelianDFT, zmodDFT, ← Equiv.sum_comp (cooleyTukeyTime ns t₀ p q₀ hpq₀),
    Fintype.sum_prod_type]
  simp_rw [abelianDFT, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun y _ => ?_
  rw [mul_assoc, mul_assoc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀),
    show _ = ∏ t ∈ Finset.univ.erase t₀, Function.update ζ t₀ (ζ t₀ ^ p) t ^ ((y t).val * (ψ t).val)
      from Finset.prod_congr rfl fun t ht => by
        simp [cooleyTukeyTime, cooleyTukeyFreq, piUpdateZModEquiv_val_ne,
          Finset.ne_of_mem_erase ht]]
  simp only [cooleyTukeyTime, cooleyTukeyFreq, piUpdateZModEquiv_val_self, Equiv.trans_apply,
    Equiv.prodComm_apply, Prod.swap_prod_mk, zmodProdEquiv_val, zmodCast_val, Function.update_self,
    add_mul, mul_add, pow_add]
  rw [mul_mul_mul_comm p _ q₀, hpq₀, mul_assoc p, mul_left_comm u.val q₀, pow_mul,
    hζt₀.pow_eq_one, one_pow, one_mul, pow_mul, pow_mul]
  ring

end GroupTransformHelpers

section MeshulamUncertainty

variable {K : Type*} [Field K] [CharZero K]

private theorem abelianDFT_support_ge_meshulamBound_aux (n : ℕ) :
    ∀ (r : ℕ) (ns : Fin r → ℕ) [∀ t, NeZero (ns t)] (ζ : Fin r → K),
      (∀ t : Fin r, IsPrimitiveRoot (ζ t) (ns t)) →
      ∀ (f : (∀ t : Fin r, ZMod (ns t)) → K), f ≠ 0 →
      ∀ (k : ℕ), {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard ≤ k →
      ∏ t : Fin r, ns t = n →
      meshulamBound n k ≤ {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard := by
  classical
  refine Nat.strongRecOn n fun n ih r ns _ ζ hζ f hf k hk hn_eq => ?_
  have hn_pos : 0 < n := hn_eq ▸ Finset.prod_pos fun t _ => NeZero.pos (ns t)
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · obtain ⟨x, hx⟩ := Function.ne_iff.mp hf
    have := (Set.ncard_pos (s := {x | f x ≠ 0}) (Set.toFinite _)).mpr ⟨x, hx⟩
    omega
  by_cases hnk : n ≤ k
  · rw [meshulamBound_of_le hn_pos hnk]
    exact (Set.ncard_pos (Set.toFinite _)).mpr (abelianDFT_ne_zero_of_ne_zero hζ hf)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : Fin r, 2 ≤ ns t₀ := by
    by_contra h
    have : ∏ t : Fin r, ns t = 1 :=
      Finset.prod_eq_one fun t _ => le_antisymm (not_lt.mp fun ht => h ⟨t, ht⟩) NeZero.one_le
    omega
  let p := (ns t₀).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  let q₀ := ns t₀ / p
  have hpq₀ : p * q₀ = ns t₀ := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero q₀ :=
    ⟨Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) (Nat.minFac_dvd _)) hp.pos)⟩
  let ns' : Fin r → ℕ := Function.update ns t₀ q₀
  have : ∀ t : Fin r, NeZero (ns' t) := fun t =>
    ⟨by by_cases ht : t = t₀ <;> simp [ns', ht, NeZero.ne]⟩
  have hprod_ns' : p * (∏ t : Fin r, ns' t) = n := by
    rw [← hn_eq, ← Finset.mul_prod_erase Finset.univ ns (Finset.mem_univ t₀),
      ← Finset.mul_prod_erase Finset.univ ns' (Finset.mem_univ t₀)]
    simp only [ns', Function.update_self, ← mul_assoc, hpq₀]
    exact congrArg _ (Finset.prod_congr rfl fun t ht =>
      Function.update_of_ne (Finset.ne_of_mem_erase ht) _ _)
  let d := ∏ t : Fin r, ns' t
  have hd_lt : d < n :=
    hprod_ns' ▸ lt_mul_of_one_lt_left (Finset.prod_pos fun _ _ => NeZero.pos _) hp.one_lt
  let ζ' : Fin r → K := Function.update ζ t₀ (ζ t₀ ^ p)
  have hζ' : ∀ t : Fin r, IsPrimitiveRoot (ζ' t) (ns' t) := fun t => by
    by_cases ht : t = t₀
    · subst ht
      simpa only [ζ', ns', Function.update_self] using (hζ t).pow (NeZero.pos (ns t)) hpq₀.symm
    · simpa only [ζ', ns', Function.update_of_ne ht] using hζ t
  let ω : K := ζ t₀ ^ q₀
  have hω : IsPrimitiveRoot ω p := (hζ t₀).pow (NeZero.pos (ns t₀)) (mul_comm p q₀ ▸ hpq₀.symm)
  let e_time := cooleyTukeyTime ns t₀ p q₀ hpq₀
  let e_freq := cooleyTukeyFreq ns t₀ p q₀ hpq₀
  let fu : ZMod p → (∀ t : Fin r, ZMod (ns' t)) → K := fun u y => f (e_time (u, y))
  let M : Finset (ZMod p) := Finset.univ.filter fun u => fu u ≠ 0
  let supp_u : ZMod p → ℕ := fun u => (Finset.univ.filter fun y => fu u y ≠ 0).card
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf
  have hm1 : 1 ≤ M.card := Finset.card_pos.mpr ⟨(e_time.symm x₀).1,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 =>
      hx₀ (by simpa [fu] using congrFun h0 (e_time.symm x₀).2)⟩⟩
  have hmp : M.card ≤ p := (Finset.card_le_univ M).trans_eq (ZMod.card p)
  have hsum_supp : ∑ u ∈ M, supp_u u ≤ k :=
    (Finset.sum_le_sum_of_subset (Finset.subset_univ M)).trans <|
      (ncard_ne_zero_eq_sum_card_filter_snd e_time f).symm.trans_le hk
  have hmk : M.card ≤ k := (by simp : M.card = ∑ _ ∈ M, 1).trans_le <|
    (Finset.sum_le_sum fun u hu => by
      obtain ⟨y, hy⟩ := Function.ne_iff.mp (Finset.mem_filter.mp hu).2
      exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩⟩).trans hsum_supp
  obtain ⟨u₀, hu₀M, hu₀_le⟩ : ∃ u₀ ∈ M, supp_u u₀ ≤ k / M.card := by
    by_contra h
    push Not at h
    have : M.card * (k / M.card + 1) ≤ k :=
      (show M.card * (k / M.card + 1) ≤ ∑ u ∈ M, supp_u u by
        simpa using Finset.sum_le_sum fun u hu => Nat.succ_le_of_lt (h u hu)).trans hsum_supp
    nlinarith [Nat.div_add_mod k M.card, Nat.mod_lt k hm1]
  have hncard_u₀ : {y | fu u₀ y ≠ 0}.ncard ≤ min d (k / M.card) :=
    (ncard_ne_zero_eq_card_filter _).trans_le
      (le_min ((Finset.card_le_univ _).trans_eq (by simp [d])) hu₀_le)
  let Ψ := Finset.univ.filter fun ψ => abelianDFT ζ' (fu u₀) ψ ≠ 0
  have hΨ_card : meshulamBound d (min d (k / M.card)) ≤ Ψ.card :=
    (ih d hd_lt r ns' ζ' hζ' (fu u₀) (Finset.mem_filter.mp hu₀M).2 _ hncard_u₀ rfl).trans_eq
      (ncard_ne_zero_eq_card_filter _)
  have hfiber_lb : ∀ ψ ∈ Ψ, p + 1 - M.card ≤
      (Finset.univ.filter fun v : ZMod p => abelianDFT ζ f (e_freq (v, ψ)) ≠ 0).card :=
    fun ψ hψ => by
      let gψ : ZMod p → K := fun u => ζ t₀ ^ (u.val * (ψ t₀).val) * abelianDFT ζ' (fu u) ψ
      have hgψ_ne : gψ ≠ 0 := fun h0 => (Finset.mem_filter.mp hψ).2 <|
        (mul_eq_zero.mp (congrFun h0 u₀)).resolve_left
          (pow_ne_zero _ ((hζ t₀).ne_zero (NeZero.ne _)))
      have hgψ_supp : {u : ZMod p | gψ u ≠ 0}.ncard ≤ M.card := by
        have hsub : {u : ZMod p | gψ u ≠ 0} ⊆ (M : Set (ZMod p)) := fun u hu => by
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨Finset.mem_univ u, fun hfu0 => hu (by simp [gψ, abelianDFT, hfu0])⟩
        exact (Set.ncard_le_ncard hsub M.finite_toSet).trans_eq (Set.ncard_coe_finset M)
      have htao := tao_prime_uncertainty hω hgψ_ne
      have heq : ∀ v, zmodDFT ω gψ v = abelianDFT ζ f (e_freq (v, ψ)) := fun v =>
        (abelianDFT_cooley_tukey hpq₀ (hζ t₀) f v ψ).symm
      rw [ncard_ne_zero_eq_card_filter (zmodDFT ω gψ)] at htao
      simp_rw [heq] at htao
      omega
  have htot_dft : Ψ.card * (p + 1 - M.card) ≤ {ξ | abelianDFT ζ f ξ ≠ 0}.ncard := by
    rw [ncard_ne_zero_eq_sum_card_filter_snd ((Equiv.prodComm _ _).trans e_freq)]
    exact ((by simp : Ψ.card * (p + 1 - M.card) = ∑ _ ∈ Ψ, (p + 1 - M.card)).trans_le
      (Finset.sum_le_sum hfiber_lb)).trans (Finset.sum_le_sum_of_subset (Finset.subset_univ Ψ))
  exact (hprod_ns' ▸ meshulamBound_step_le (d := d) hm1 hmp hmk).trans
    ((Nat.mul_le_mul_right _ hΨ_card).trans htot_dft)

/-- **Finite-abelian-group uncertainty theorem (lower bound)** (refining the consecutive-divisor
lower bound `u(n, k)` of Meshulam, 2006, arXiv:math/0312407v1, Theorem 1.2 p. 2,
Propositions 1.3-1.4 p. 3, via divisor chains `d₁ ∣ d₂ ∣ n`): for every finite abelian product
`G = ∀ t : Fin r, ZMod (ns t)` of order `n = ∏ t, ns t`, every `[Field K] [CharZero K]` with
primitive `ns t`-th roots `ζ t`, and every nonzero `f : G → K` with `|supp(f)| ≤ k`,
`meshulamBound n k ≤ |supp(abelianDFT ζ f)|`. -/
theorem abelianDFT_support_ge_meshulamBound
    {r : ℕ} {ns : Fin r → ℕ} [∀ t, NeZero (ns t)] {ζ : Fin r → K}
    (hζ : ∀ t : Fin r, IsPrimitiveRoot (ζ t) (ns t))
    {f : (∀ t : Fin r, ZMod (ns t)) → K} (hf : f ≠ 0) {k : ℕ}
    (hk : {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard ≤ k) :
    meshulamBound (∏ t : Fin r, ns t) k ≤
      {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard :=
  abelianDFT_support_ge_meshulamBound_aux (∏ t : Fin r, ns t) r ns ζ hζ f hf k hk rfl

private theorem card_image_range_zmod {p m : ℕ} (hm : m ≤ p) :
    ((Finset.range m).image (Nat.cast : ℕ → ZMod p)).card = m := by
  rw [Finset.card_image_of_injOn (fun a ha b hb hab => by
    have ha' : a < p := (Finset.mem_range.mp ha).trans_le hm
    have hb' : b < p := (Finset.mem_range.mp hb).trans_le hm
    simpa only [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] using
      congrArg ZMod.val hab), Finset.card_range]

private theorem mem_image_range_zmod_iff {p m : ℕ} [NeZero p] (hm : m ≤ p) (q : ℕ) :
    (q : ZMod p) ∈ (Finset.range m).image (Nat.cast : ℕ → ZMod p) ↔ q % p < m := by
  simp only [Finset.mem_image, Finset.mem_range]
  refine ⟨fun ⟨a, ham, haq⟩ => ?_, fun hlt => ⟨q % p, hlt, ?_⟩⟩
  · have hap : a < p := ham.trans_le hm
    have hv := congrArg ZMod.val haq
    rw [ZMod.val_natCast_of_lt hap, ZMod.val_natCast] at hv
    omega
  · apply ZMod.val_injective p
    rw [ZMod.val_natCast_of_lt (hlt.trans_le hm), ZMod.val_natCast]

private def zmodStepModEmb (N s p u_max v_max : ℕ) (uv : Fin u_max × Fin v_max) : ZMod N :=
  ((s * (p * uv.fst.val + uv.snd.val) : ℕ) : ZMod N)

private theorem zmod_filter_dvd_mod_eq_image {N s p u_max v_max : ℕ} [NeZero N]
    (hs : 0 < s) (hp : 0 < p) (hv : v_max ≤ p) (hN : s * (p * u_max) = N) :
    (∀ uv : Fin u_max × Fin v_max, s * (p * uv.fst.val + uv.snd.val) < N) ∧
    Function.Injective (zmodStepModEmb N s p u_max v_max) ∧
    (Finset.univ.filter fun z : ZMod N => s ∣ z.val ∧ (z.val / s) % p < v_max) =
      Finset.univ.image (zmodStepModEmb N s p u_max v_max) := by
  have hlt : ∀ uv : Fin u_max × Fin v_max, s * (p * uv.fst.val + uv.snd.val) < N := fun uv =>
    hN ▸ Nat.mul_lt_mul_of_pos_left (by
      have := uv.1.isLt
      have := uv.2.isLt.trans_le hv
      nlinarith) hs
  have hinj : Function.Injective (zmodStepModEmb N s p u_max v_max) := fun uv₁ uv₂ heq => by
    have hv' := congrArg ZMod.val heq
    simp only [zmodStepModEmb, ZMod.val_natCast_of_lt (hlt _)] at hv'
    have hp_eq := Nat.mul_left_cancel hs hv'
    have hdiv := congrArg (· / p) hp_eq
    have hmod := congrArg (· % p) hp_eq
    simp only [Nat.mul_add_div hp, Nat.div_eq_of_lt (uv₁.2.isLt.trans_le hv),
      Nat.div_eq_of_lt (uv₂.2.isLt.trans_le hv), add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (uv₁.2.isLt.trans_le hv), Nat.mod_eq_of_lt (uv₂.2.isLt.trans_le hv)]
      at hdiv hmod
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  refine ⟨hlt, hinj, Finset.ext fun z => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨fun ⟨⟨q, hq⟩, hmod⟩ => ?_, fun ⟨uv, huv⟩ => ?_⟩
  · rw [hq, Nat.mul_div_right _ hs] at hmod
    have hq_lt : q < p * u_max := Nat.lt_of_mul_lt_mul_left (by
      rw [← hq, hN]
      exact z.val_lt)
    refine ⟨(⟨q / p, Nat.div_lt_of_lt_mul (mul_comm p u_max ▸ hq_lt)⟩, ⟨q % p, hmod⟩), ?_⟩
    simp only [zmodStepModEmb, Nat.div_add_mod, ← hq, ZMod.natCast_zmod_val]
  · rw [← huv]
    simp only [zmodStepModEmb, ZMod.val_natCast_of_lt (hlt uv), dvd_mul_right,
      Nat.mul_div_right _ hs, Nat.mul_add_mod, Nat.mod_eq_of_lt (uv.2.isLt.trans_le hv),
      uv.2.isLt, and_self]

private theorem card_filter_dvd_mod {N s p u_max v_max : ℕ} [NeZero N]
    (hs : 0 < s) (hp : 0 < p) (hv : v_max ≤ p) (hN : s * (p * u_max) = N) :
    (Finset.univ.filter fun z : ZMod N => s ∣ z.val ∧ (z.val / s) % p < v_max).card =
      u_max * v_max := by
  obtain ⟨_, hinj, himg⟩ := zmod_filter_dvd_mod_eq_image hs hp hv hN
  rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

private theorem card_filter_subsampled_ne_zero {N s p u_max v_max : ℕ} [NeZero N] [NeZero p]
    {K : Type*} [Zero K] [DecidableEq K] {g : ZMod N → K} {h : ZMod p → K}
    (hs : 0 < s) (hp : 0 < p) (hv : v_max ≤ p) (hN : s * (p * u_max) = N)
    (hg : ∀ z : ZMod N, g z = if s ∣ z.val then h ((z.val / s : ℕ) : ZMod p) else 0)
    (hh : ∀ w : ZMod p, h w ≠ 0 ↔ w ∈ (Finset.range v_max).image (Nat.cast : ℕ → ZMod p)) :
    (Finset.univ.filter fun z : ZMod N => g z ≠ 0).card = u_max * v_max := by
  rw [show (Finset.univ.filter fun z : ZMod N => g z ≠ 0) =
      Finset.univ.filter fun z : ZMod N => s ∣ z.val ∧ (z.val / s) % p < v_max from
    Finset.ext fun z => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hg z]
      by_cases hdiv : s ∣ z.val <;> simp [hdiv, hh, mem_image_range_zmod_iff hv]]
  exact card_filter_dvd_mod hs hp hv hN

omit [CharZero K] in
private theorem ncard_prod_ne_zero_of_dvd {r : ℕ} {ns : Fin r → ℕ} [∀ t, NeZero (ns t)]
    [DecidableEq K] (t₀ : Fin r) (g : ∀ t : Fin r, ZMod (ns t) → K)
    (s m : Fin r → ℕ)
    (hother : ∀ t ≠ t₀, ∀ z : ZMod (ns t), g t z ≠ 0 ↔ s t ∣ z.val)
    (hs_pos : ∀ t ≠ t₀, 0 < s t) (hsm : ∀ t ≠ t₀, s t * m t = ns t) :
    {x : ∀ t : Fin r, ZMod (ns t) | (∏ t : Fin r, g t (x t)) ≠ 0}.ncard =
      (Finset.univ.filter fun z : ZMod (ns t₀) => g t₀ z ≠ 0).card *
        ∏ t ∈ Finset.univ.erase t₀, m t := by
  rw [ncard_ne_zero_eq_card_filter,
    show (Finset.univ.filter fun x : ∀ t : Fin r, ZMod (ns t) => (∏ t : Fin r, g t (x t)) ≠ 0) =
        Fintype.piFinset fun t => Finset.univ.filter fun z : ZMod (ns t) => g t z ≠ 0 from
      Finset.ext fun _ => by simp [Finset.prod_ne_zero_iff],
    Fintype.card_piFinset, ← Finset.mul_prod_erase Finset.univ
      (fun t => (Finset.univ.filter fun z : ZMod (ns t) => g t z ≠ 0).card) (Finset.mem_univ t₀)]
  congr 1
  refine Finset.prod_congr rfl fun t ht => ?_
  have hne : t ≠ t₀ := Finset.ne_of_mem_erase ht
  have hfil : (Finset.univ.filter fun z : ZMod (ns t) => g t z ≠ 0) =
      Finset.univ.filter fun z : ZMod (ns t) => s t ∣ z.val ∧ (z.val / s t) % 1 < 1 :=
    Finset.ext fun z => by simp [hother t hne z, Nat.mod_one]
  rw [hfil, card_filter_dvd_mod (hs_pos t hne) Nat.one_pos le_rfl (by simpa using hsm t hne),
    mul_one]

/-- The abelian DFT of a coordinatewise product function factors as the product of the
coordinatewise 1D cyclic DFTs. -/
private theorem abelianDFT_prod {R : Type*} [CommRing R] {r : ℕ} {ns : Fin r → ℕ}
    [∀ t, NeZero (ns t)]
    (ζ : Fin r → R) (g : ∀ t : Fin r, ZMod (ns t) → R) (ξ : ∀ t : Fin r, ZMod (ns t)) :
    abelianDFT ζ (fun x => ∏ t : Fin r, g t (x t)) ξ =
      ∏ t : Fin r, zmodDFT (ζ t) (g t) (ξ t) := by
  dsimp only [abelianDFT, zmodDFT]
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun t z => g t z * ζ t ^ (z.val * (ξ t).val))).symm

omit [CharZero K] in
/-- Poisson subsampling formula for `zmodDFT`: when `a₀ * (p * d₀) = N`, the DFT of the subsampled
function `fun z => if a₀ ∣ z.val then h (z.val / a₀) else 0` vanishes off `d₀ ∣ ξ.val` and equals
`d₀ * zmodDFT (ζ ^ (d₀ * a₀)) h (ξ.val / d₀)` on `d₀ ∣ ξ.val`. -/
private theorem zmodDFT_subsampled_eq {N a₀ p d₀ : ℕ} [NeZero N] [NeZero p] {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) (ha₀ : 0 < a₀) (hp : 0 < p) (hN : a₀ * (p * d₀) = N)
    (h : ZMod p → K) (ξ : ZMod N) :
    zmodDFT ζ (fun z : ZMod N => if a₀ ∣ z.val then h ((z.val / a₀ : ℕ) : ZMod p) else 0) ξ =
      if d₀ ∣ ξ.val then
        (d₀ : K) * zmodDFT (ζ ^ (d₀ * a₀)) h ((ξ.val / d₀ : ℕ) : ZMod p)
      else 0 := by
  dsimp only [zmodDFT]
  obtain ⟨hlt_uv, hinj_uv, himg_uv⟩ := zmod_filter_dvd_mod_eq_image (N := N) ha₀ hp le_rfl hN
  have himg_a₀ : (Finset.univ.filter fun z : ZMod N => a₀ ∣ z.val) =
      Finset.univ.image (zmodStepModEmb N a₀ p d₀ p) :=
    himg_uv ▸ Finset.ext fun z => by simp [Nat.mod_lt _ hp]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun z : ZMod N => a₀ ∣ z.val))
      (fun z _ hz => mul_eq_zero_of_left
        (ite_eq_right fun hd => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hd⟩) hz) _),
    himg_a₀, Finset.sum_image (fun _ _ _ _ heq => hinj_uv heq), Fintype.sum_prod_type]
  let μ₀ : K := (ζ ^ (a₀ * p)) ^ ξ.val
  have hμ₀_prim : IsPrimitiveRoot (ζ ^ (a₀ * p)) d₀ :=
    hζ.pow (NeZero.pos N) (by linarith [mul_assoc a₀ p d₀])
  have hω_prim : IsPrimitiveRoot (ζ ^ (d₀ * a₀)) p :=
    hζ.pow (NeZero.pos N) (by rw [← hN, mul_comm d₀ a₀, mul_assoc, mul_comm d₀ p])
  have hsplit_uv : ∀ u : Fin d₀,
      (∑ v : Fin p,
        (if a₀ ∣ (zmodStepModEmb N a₀ p d₀ p (u, v)).val then
          h ((((zmodStepModEmb N a₀ p d₀ p (u, v)).val / a₀ : ℕ) : ZMod p))
         else 0) * ζ ^ ((zmodStepModEmb N a₀ p d₀ p (u, v)).val * ξ.val)) =
      μ₀ ^ u.val * ∑ v : Fin p, h (v.val : ZMod p) * ζ ^ (a₀ * v.val * ξ.val) := fun u => by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [μ₀, zmodStepModEmb, ZMod.val_natCast_of_lt (hlt_uv (u, v)),
      dvd_mul_right a₀ _, ↓reduceIte, Nat.mul_div_right _ ha₀]
    rw [show (((p * u.val + v.val : ℕ) : ZMod p)) = (v.val : ZMod p) by simp,
      show a₀ * (p * u.val + v.val) * ξ.val = (a₀ * p) * ξ.val * u.val + a₀ * v.val * ξ.val by
        ring,
      pow_add, ← pow_mul, ← pow_mul]
    ring
  simp_rw [hsplit_uv, ← Finset.sum_mul]
  rw [Fin.sum_univ_eq_sum_range (fun u => μ₀ ^ u) d₀]
  split_ifs with hdvd_ξ
  · simp only [μ₀, (hμ₀_prim.pow_eq_one_iff_dvd ξ.val).mpr hdvd_ξ, one_pow, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, mul_one]
    congr 1
    let qξ := ξ.val / d₀
    have hqξ : d₀ * qξ = ξ.val := Nat.mul_div_cancel' hdvd_ξ
    rw [← Equiv.sum_comp (ZMod.finEquiv p).toEquiv]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ZMod.finEquiv_eq_natCast,
      ZMod.val_natCast_of_lt v.isLt]
    congr 1
    rw [show a₀ * v.val * ξ.val = (d₀ * a₀) * (v.val * qξ) by
        rw [← hqξ]
        ring,
      pow_mul, pow_eq_pow_mod (v.val * qξ) hω_prim.pow_eq_one,
      pow_eq_pow_mod (v.val * (qξ : ZMod p).val) hω_prim.pow_eq_one,
      ZMod.val_natCast, Nat.mul_mod, Nat.mod_eq_of_lt v.isLt]
  · have hμ₀_ne1 : μ₀ ≠ 1 := fun h1 => hdvd_ξ ((hμ₀_prim.pow_eq_one_iff_dvd ξ.val).mp h1)
    rw [geom_sum_eq hμ₀_ne1, ← pow_mul, mul_comm ξ.val d₀, pow_mul, hμ₀_prim.pow_eq_one, one_pow,
      sub_self, zero_div, zero_mul]

/-- The cyclic DFT of a subgroup indicator `1_{s ∣ z.val}` (for `s * d = N`) over a
characteristic-zero field is nonzero at `ξ` if and only if `d ∣ ξ.val`. -/
private theorem zmodDFT_indicator_dvd_ne_zero_iff {N s d : ℕ} [NeZero N] {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) (hs : 0 < s) (hd : 0 < d) (hsm : s * d = N) (ξ : ZMod N) :
    zmodDFT ζ (fun z : ZMod N => if s ∣ z.val then (1 : K) else 0) ξ ≠ 0 ↔ d ∣ ξ.val := by
  rw [zmodDFT_subsampled_eq (p := 1) hζ hs Nat.one_pos (by simpa using hsm) (fun _ => 1) ξ]
  have h1 : zmodDFT (ζ ^ (d * s)) (fun _ : ZMod 1 => (1 : K)) ((ξ.val / d : ℕ) : ZMod 1) = 1 := by
    simp [zmodDFT, Nat.mod_one]
  rw [h1, mul_one]
  split_ifs with hdvd <;> simp [hdvd, Nat.cast_ne_zero.mpr hd.ne']

/-- **Finite-abelian-group uncertainty theorem (exact attainment)** (building on Tao's
prime-order converse, arXiv:math/0308286v6, Theorem 1.1 p. 2, lifted along a prime-step
minimizer; Meshulam, 2006, arXiv:math/0312407v1, Theorem 1.2 p. 2 and Propositions 1.3-1.4 p. 3
prove only the consecutive-divisor lower bound `u(n, k)`): for every finite abelian product
`G = ∀ t : Fin r, ZMod (ns t)` of order `n = ∏ t, ns t` and every `1 ≤ k ≤ n`, there exists a
nonzero `f : G → K` with `|supp(f)| ≤ k` and exact equality
`|supp(abelianDFT ζ f)| = meshulamBound n k`. -/
theorem exists_abelianDFT_support_eq_meshulamBound
    {r : ℕ} {ns : Fin r → ℕ} [∀ t, NeZero (ns t)] {ζ : Fin r → K}
    (hζ : ∀ t : Fin r, IsPrimitiveRoot (ζ t) (ns t)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ ∏ t : Fin r, ns t) :
    ∃ f : (∀ t : Fin r, ZMod (ns t)) → K,
      f ≠ 0 ∧ {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard ≤ k ∧
      {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard =
        meshulamBound (∏ t : Fin r, ns t) k := by
  classical
  let n := ∏ t : Fin r, ns t
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · refine ⟨fun _ => 1, fun h0 => one_ne_zero (congrFun h0 0),
      (Set.ncard_le_card _).trans_eq (by simp [Nat.card_eq_fintype_card]), ?_⟩
    have hsupp : {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ (fun _ => 1) ξ ≠ 0} = {0} := by
      ext ξ
      rw [Set.mem_ofPred_eq, Set.mem_singleton_iff,
        show (fun _ => (1 : K)) = fun x => ∏ t : Fin r, (if 1 ∣ (x t).val then 1 else 0) from
          funext fun _ => by simp,
        abelianDFT_prod ζ (fun _ z => if 1 ∣ z.val then (1 : K) else 0), Finset.prod_ne_zero_iff]
      simp only [Finset.mem_univ, forall_true_left,
        zmodDFT_indicator_dvd_ne_zero_iff (hζ _) Nat.one_pos (NeZero.pos _) (one_mul _),
        funext_iff, Pi.zero_apply]
      exact forall_congr' fun t =>
        ⟨fun hdvd => (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hdvd (ξ t).val_lt),
          fun h0 => by simp [h0]⟩
    rw [hsupp, Set.ncard_singleton, meshulamBound_of_le hk1 le_rfl]
  obtain ⟨d₁, p, hp, hd₁, hd₁k, hkp_d₁, hpd₁_dvd, hmb_eq⟩ := exists_prime_step_minimizer hk1 hlt
  obtain ⟨t₀, ds, hds, hds_prod, hpt₀_dvd⟩ := peel_prime_step_prod ns hp hd₁ hpd₁_dvd
  have : Fact p.Prime := ⟨hp⟩
  let c := k / d₁
  have hc1 : 1 ≤ c := Nat.div_pos hd₁k hd₁
  have hcp : c < p := Nat.div_lt_of_lt_mul (mul_comm p d₁ ▸ hkp_d₁)
  let A : Finset (ZMod p) := (Finset.range c).image Nat.cast
  let B : Finset (ZMod p) := (Finset.range (p + 1 - c)).image Nat.cast
  have hA_card : A.card = c := card_image_range_zmod hcp.le
  have hB_card : B.card = p + 1 - c := card_image_range_zmod (by omega)
  let a₀ := ns t₀ / (p * ds t₀)
  have ha₀_mul : (p * ds t₀) * a₀ = ns t₀ := Nat.mul_div_cancel' hpt₀_dvd
  have ha₀_pos : 0 < a₀ :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) hpt₀_dvd) (Nat.mul_pos hp.pos (hds t₀).1)
  have hω_prim : IsPrimitiveRoot (ζ t₀ ^ (ds t₀ * a₀)) p := (hζ t₀).pow (NeZero.pos (ns t₀)) (by
    rw [← ha₀_mul]
    ring)
  obtain ⟨h, hh⟩ := tao_exists_exact_support_and_unique (A := A) (B := B) hω_prim
    (Finset.card_pos.mp (by omega)) (Finset.card_pos.mp (by omega)) (by omega)
  let step : Fin r → ℕ := fun t => ns t / ds t
  have hstep_mul : ∀ t : Fin r, step t * ds t = ns t := fun t => Nat.div_mul_cancel (hds t).2
  have hstep_pos : ∀ t : Fin r, 0 < step t := fun t =>
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) (hds t).2) (hds t).1
  let factor_t : ∀ t : Fin r, ZMod (ns t) → K := fun t z =>
    if t = t₀ then (if a₀ ∣ z.val then h (((z.val / a₀ : ℕ) : ZMod p)) else 0)
    else if step t ∣ z.val then 1 else 0
  let f : (∀ t : Fin r, ZMod (ns t)) → K := fun x => ∏ t : Fin r, factor_t t (x t)
  have hcard_t₀_supp : (Finset.univ.filter fun z : ZMod (ns t₀) => factor_t t₀ z ≠ 0).card =
      ds t₀ * c :=
    card_filter_subsampled_ne_zero ha₀_pos hp.pos hcp.le (mul_comm _ a₀ ▸ ha₀_mul)
      (fun z => by simp [factor_t]) hh.supp_iff
  have hsupp_f_card : {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard = c * d₁ := by
    rw [ncard_prod_ne_zero_of_dvd t₀ factor_t step ds
        (fun t hne z => by simp [factor_t, hne]) (fun t _ => hstep_pos t) (fun t _ => hstep_mul t),
      hcard_t₀_supp, mul_comm (ds t₀), mul_assoc,
      Finset.mul_prod_erase Finset.univ ds (Finset.mem_univ t₀), hds_prod]
  have hf_ne : f ≠ 0 := fun hf0 => by
    have : {x : ∀ t : Fin r, ZMod (ns t) | f x ≠ 0}.ncard = 0 := by simp [hf0]
    have := Nat.mul_pos hc1 hd₁
    omega
  let dft_coord : ∀ t : Fin r, ZMod (ns t) → K := fun t => zmodDFT (ζ t) (factor_t t)
  have hdft_other_iff : ∀ t ≠ t₀, ∀ ξt : ZMod (ns t), dft_coord t ξt ≠ 0 ↔ ds t ∣ ξt.val :=
    fun t hne ξt => by
      simpa only [dft_coord, factor_t, hne, ↓reduceIte] using
        zmodDFT_indicator_dvd_ne_zero_iff (hζ t) (hstep_pos t) (hds t).1 (hstep_mul t) ξt
  have hcard_t₀_dft : (Finset.univ.filter fun ξt : ZMod (ns t₀) => dft_coord t₀ ξt ≠ 0).card =
      a₀ * (p + 1 - c) :=
    card_filter_subsampled_ne_zero (h := fun w => (ds t₀ : K) * zmodDFT (ζ t₀ ^ (ds t₀ * a₀)) h w)
      (hds t₀).1 hp.pos (by omega) (by
        rw [← ha₀_mul]
        ring)
      (fun ξt => by
        simpa only [dft_coord, factor_t, ↓reduceIte] using
          zmodDFT_subsampled_eq (hζ t₀) ha₀_pos hp.pos (mul_comm _ a₀ ▸ ha₀_mul) h ξt)
      (fun w => by simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hds t₀).1), hh.dft_supp_iff, B])
  have hsupp_dft_card : {ξ : ∀ t : Fin r, ZMod (ns t) | abelianDFT ζ f ξ ≠ 0}.ncard =
      (n / (p * d₁)) * (p + 1 - c) := by
    simp_rw [f, abelianDFT_prod]
    rw [ncard_prod_ne_zero_of_dvd t₀ dft_coord ds step hdft_other_iff
      (fun t _ => (hds t).1) (fun t _ => mul_comm (ds t) (step t) ▸ hstep_mul t), hcard_t₀_dft]
    have hn_eq : (p * d₁) * (a₀ * ∏ t ∈ Finset.univ.erase t₀, step t) = n := by
      calc (p * d₁) * (a₀ * ∏ t ∈ Finset.univ.erase t₀, step t)
          = ((p * ds t₀) * a₀) * ∏ t ∈ Finset.univ.erase t₀, (step t * ds t) := by
            rw [← hds_prod, ← Finset.mul_prod_erase _ ds (Finset.mem_univ t₀),
              Finset.prod_mul_distrib]
            ring
        _ = ns t₀ * ∏ t ∈ Finset.univ.erase t₀, ns t := by
            rw [ha₀_mul]
            exact congrArg _ (Finset.prod_congr rfl fun t _ => hstep_mul t)
        _ = n := Finset.mul_prod_erase _ ns (Finset.mem_univ t₀)
    rw [mul_right_comm, ← hn_eq, Nat.mul_div_right _ (Nat.mul_pos hp.pos hd₁)]
  exact ⟨f, hf_ne, hsupp_f_card ▸ (mul_comm c d₁ ▸ Nat.mul_div_le k d₁),
    hsupp_dft_card.trans hmb_eq.symm⟩

/-- `ZModDFTMeshulamPincer n ζ` packages Meshulam's uncertainty lower bound, exact attainment for
all `1 ≤ k ≤ n`, and divisor-pair subgroup-coset attainment `(d, n / d)` for `zmodDFT ζ` on
`ZMod n`. -/
structure ZModDFTMeshulamPincer {K : Type*} [Field K] (n : ℕ) [NeZero n] (ζ : K) : Prop where
  /-- Every nonzero `f : ZMod n → K` with `|supp(f)| ≤ k` satisfies
  `meshulamBound n k ≤ |supp(zmodDFT ζ f)|`. -/
  lower_bound : ∀ (f : ZMod n → K) (k : ℕ), f ≠ 0 → {i : ZMod n | f i ≠ 0}.ncard ≤ k →
    meshulamBound n k ≤ {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard
  /-- Every `1 ≤ k ≤ n` admits a nonzero `f` with `|supp(f)| ≤ k` attaining `meshulamBound n k`. -/
  exists_exact : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ f : ZMod n → K,
    f ≠ 0 ∧ {i : ZMod n | f i ≠ 0}.ncard ≤ k ∧
    {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard = meshulamBound n k
  /-- Every divisor `d ∣ n` with `1 ≤ d` admits `f` with support sizes `(d, n / d)`. -/
  exists_dvd : ∀ d : ℕ, 1 ≤ d → d ∣ n → ∃ f : ZMod n → K,
    {i : ZMod n | f i ≠ 0}.ncard = d ∧ {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard = n / d

/-- Cyclic specialization on `ZMod n`: lower bound, exact attainment for all `1 ≤ k ≤ n`, and
subgroup-coset attainment `(|supp f|, |supp (zmodDFT ζ f)|) = (d, n / d)` for every divisor
`d ∣ n` with `1 ≤ d`. -/
theorem zmodDFT_meshulam_pincer {n : ℕ} [NeZero n] {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    ZModDFTMeshulamPincer n ζ := by
  let e1 : (Fin 1 → ZMod n) ≃ ZMod n := Equiv.funUnique (Fin 1) (ZMod n)
  have hdft_eq : ∀ (f : ZMod n → K) (x : Fin 1 → ZMod n),
      abelianDFT (fun _ : Fin 1 => ζ) (fun y => f (e1 y)) x = zmodDFT ζ f (e1 x) := fun f x => by
    dsimp only [abelianDFT, zmodDFT, e1]
    rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) (ZMod n))]
    simp
  have hncard_e1 : ∀ g : ZMod n → K,
      {y : Fin 1 → ZMod n | g (e1 y) ≠ 0}.ncard = {i : ZMod n | g i ≠ 0}.ncard := fun g =>
    (Set.ncard_image_of_injective _ e1.injective).symm.trans <|
      congrArg Set.ncard (Set.image_preimage_eq {i : ZMod n | g i ≠ 0} e1.surjective)
  have hlb : ∀ (f : ZMod n → K) (k : ℕ), f ≠ 0 → {i : ZMod n | f i ≠ 0}.ncard ≤ k →
      meshulamBound n k ≤ {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard := fun f k hf hk => by
    have hf' : (fun y : Fin 1 → ZMod n => f (e1 y)) ≠ 0 := fun h0 =>
      hf (funext fun i => by simpa using congrFun h0 (e1.symm i))
    have hab := abelianDFT_support_ge_meshulamBound (ns := fun _ : Fin 1 => n)
      (fun _ => hζ) hf' ((hncard_e1 f).trans_le hk)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one,
      hdft_eq, hncard_e1] using hab
  have hatt : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃ f : ZMod n → K,
      f ≠ 0 ∧ {i : ZMod n | f i ≠ 0}.ncard ≤ k ∧
      {j : ZMod n | zmodDFT ζ f j ≠ 0}.ncard = meshulamBound n k := fun k hk1 hkn => by
    obtain ⟨F, hF_ne, hF_le, hF_eq⟩ := exists_abelianDFT_support_eq_meshulamBound
      (ns := fun _ : Fin 1 => n) (fun _ => hζ) hk1 (by simpa using hkn)
    let f : ZMod n → K := fun i => F (e1.symm i)
    have hFe1 : ∀ y, f (e1 y) = F y := fun y => by simp [f]
    refine ⟨f, fun h0 => hF_ne (funext fun y => (hFe1 y).symm.trans (congrFun h0 (e1 y))),
      by simpa only [← hncard_e1 f, hFe1] using hF_le, ?_⟩
    rw [← hncard_e1 (zmodDFT ζ f)]
    simpa only [← hdft_eq f, hFe1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
      using hF_eq
  refine ⟨hlb, hatt, fun d hd1 hdn => ?_⟩
  have hdn_le : d ≤ n := Nat.le_of_dvd (NeZero.pos n) hdn
  obtain ⟨f, hf_ne, hf_le, hf_dft⟩ := hatt d hd1 hdn_le
  rw [meshulamBound_dvd hd1 hdn] at hf_dft
  refine ⟨f, le_antisymm hf_le ?_, hf_dft⟩
  have hk'1 : 1 ≤ {i : ZMod n | f i ≠ 0}.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (Function.ne_iff.mp hf_ne)
  have hmul_le : d * (n / d) ≤ {i : ZMod n | f i ≠ 0}.ncard * (n / d) := by
    rw [Nat.mul_div_cancel' hdn]
    exact (le_mul_meshulamBound hk'1 (hf_le.trans hdn_le)).trans
      (Nat.mul_le_mul_left _ ((hlb f _ hf_ne le_rfl).trans_eq hf_dft))
  exact Nat.le_of_mul_le_mul_right hmul_le (Nat.div_pos hdn_le hd1)

end MeshulamUncertainty

end Cslib.ForMathlib.Matrix
