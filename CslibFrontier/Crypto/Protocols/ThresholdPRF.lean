/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval

/-!
# Naor–Pinkas–Reingold Distributed Threshold DDH-PRF Core

This module formalizes Chaum–Pedersen partial-evaluation robustness and exponent-space Shamir share
simulation for distributed DDH-based pseudorandom functions `F_k(x) = k • H(x)` (attributed to
[NaorPinkasReingold1999]; intermediate building blocks tracked in `#5684` and `#5770`, with no
`CslibFrontierResults/` registration). For the asymptotic word-level random-oracle game, certified
uniform strict-PPT DDH reduction, and `PrimeOrderGroupFamily.DDH` pseudorandomness step, see
`CslibFrontier.Crypto.Protocols.ThresholdPRF.Security`.

Working additively in a module `M` over a field `F` with `Shamir.Params F Party`:
* `combine_eq_eval_of_verified_forks` certifies `Shamir.combine params S partials = k • h`
  from Chaum–Pedersen rewinding forks against `Shamir.share params r k i • g` (`g ≠ 0`).
* `simShareInExp params L target shareElems` interpolates in the exponent from `target : M` at `0`
  and `shareElems : L → M` via `Lagrange.basis` (`[BonehShoup2023]`, Section 22.1.1 (Lemma 22.1
  and Corollary 22.2, pp. 928-929) and Section 22.5.2 (pp. 977-978)), supporting subset
  consistency (`simShareInExp_apply_mem`), authorized-subset reconstruction
  (`combine_simShareInExp`), and exact `PMF` simulation of `ThresholdView`
  (`eval_map_thresholdView_eq_sim`, `eval_map_thresholdView_eq_sim_restrict`,
  `eval_map_thresholdView_eq_sim_of_le`).

## Main definitions

* `Cslib.Crypto.Protocols.ThresholdPRF.simShareInExp`: exponent-space share simulator from
  `target : M` and subset elements `shareElems : L → M`.
* `Cslib.Crypto.Protocols.ThresholdPRF.ThresholdView`: structured record of corrupt shares,
  public verification keys, and query partial evaluations.
* `Cslib.Crypto.Protocols.ThresholdPRF.thresholdView`,
  `Cslib.Crypto.Protocols.ThresholdPRF.thresholdSim`: real and simulated `ThresholdView` over a
  query index `Q`.

## Main results

* `Cslib.Crypto.Protocols.ThresholdPRF.combine_eq_eval_of_verified_forks`: accepting
  Chaum–Pedersen forks against `Shamir.share params r k i • g` (`g ≠ 0`) force
  `Shamir.combine params S partials = k • h`.
* `Cslib.Crypto.Protocols.ThresholdPRF.simShareInExp_eq_share_smul`,
  `Cslib.Crypto.Protocols.ThresholdPRF.simShareInExp_apply_mem`,
  `Cslib.Crypto.Protocols.ThresholdPRF.combine_simShareInExp`: exponent interpolation agrees with
  `Shamir.share • h`, preserves coordinates in `L` for any `L`, and reconstructs `target` whenever
  `L.card < S.card`.
* `Cslib.Crypto.Protocols.ThresholdPRF.eval_map_thresholdView_eq_sim`,
  `Cslib.Crypto.Protocols.ThresholdPRF.eval_map_thresholdView_eq_sim_restrict`,
  `Cslib.Crypto.Protocols.ThresholdPRF.eval_map_thresholdView_eq_sim_of_le`: exact `PMF`
  simulation of `ThresholdView` from `(σ, k • g, fun x => k • hs x)`, universal-in-`L` restriction
  for any completing `t`-subset `L ⊇ U`, and the pre-quantified `∃ L` corollary independent of `g`,
  `hs`, and `k`.

## Scope

* Intermediate building block (`#5684`, `#5770`) without direct PDF verification of
  [NaorPinkasReingold1999] (cited for bibliographic attribution; no `CslibFrontierResults/`
  claim).
* `combine_eq_eval_of_verified_forks` takes Chaum–Pedersen rewinding forks as proof inputs rather
  than modeling interactive rewinding or Fiat–Shamir NIZK DLEQ proofs (`#5770`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 10.11 (Exercise 10.8, p. 425), Section 22.1.1 (Lemma 22.1
  and Corollary 22.2, pp. 928-929), and Section 22.5.2 (pp. 977-978).
* [M. Naor, B. Pinkas, O. Reingold, *Distributed Pseudo-Random Functions and KDCs*,
  EUROCRYPT 1999][NaorPinkasReingold1999].
-/

public section

namespace Cslib.Crypto.Protocols.ThresholdPRF

open Cslib.Crypto
open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Probability

section Verification

variable {q : ℕ} {G C : Type} [Fact q.Prime] [AddCommGroup G] [Module (ZMod q) G]
  [DecidableEq G] (ι : C ↪ ZMod q)

private theorem smul_eq_of_chaumPedersen_fork {g : G} (hg : g ≠ 0) (h : G) (skShare : ZMod q)
    {y : G} {t : G × G} {c₁ c₂ : C} {z₁ z₂ : ZMod q} (hc : c₁ ≠ c₂)
    (hacc₁ : (SigmaProtocol.chaumPedersen ι g).Accepts (h, skShare • g, y) t c₁ z₁)
    (hacc₂ : (SigmaProtocol.chaumPedersen ι g).Accepts (h, skShare • g, y) t c₂ z₂) :
    y = skShare • h := by
  obtain ⟨hvk, hy⟩ := SigmaProtocol.chaumPedersen_specialSoundness (ι := ι) (g := g)
    (h, skShare • g, y) t c₁ z₁ c₂ z₂ hc hacc₁ hacc₂
  rw [← hy, smul_left_injective (ZMod q) hg hvk]

/-- Robust combination from verified Chaum–Pedersen rewinding forks: given an authorized
coalition `S` and an accepting distinct-challenge fork on `partials i` against honest
verification keys `Shamir.share params r k i • g` (`g ≠ 0`) for every `i ∈ S`, combining
`partials` across `S` via `Shamir.combine` recovers `k • h`. -/
theorem combine_eq_eval_of_verified_forks {Party : Type*} [Fintype Party]
    (params : Shamir.Params (ZMod q) Party) (r : Shamir.Randomness params) (k : ZMod q)
    {g : G} (hg : g ≠ 0) (h : G) {S : Finset Party} (hs : Shamir.authorized params S)
    (partials : Party → G)
    (hforks : ∀ i ∈ S, ∃ (t : G × G) (c₁ c₂ : C) (z₁ z₂ : ZMod q), c₁ ≠ c₂ ∧
      (SigmaProtocol.chaumPedersen ι g).Accepts
        (h, Shamir.share params r k i • g, partials i) t c₁ z₁ ∧
      (SigmaProtocol.chaumPedersen ι g).Accepts
        (h, Shamir.share params r k i • g, partials i) t c₂ z₂) :
    Shamir.combine params S partials = k • h := by
  have hsum : Shamir.combine params S partials =
      Shamir.combine params S (fun i => Shamir.share params r k i • h) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨t, c₁, c₂, z₁, z₂, hc, hacc₁, hacc₂⟩ := hforks i.val i.property
    rw [smul_eq_of_chaumPedersen_fork ι hg h _ hc hacc₁ hacc₂]
  rw [hsum]
  exact Shamir.sum_lagrangeWeightAtZero_smul_share_smul params r k hs h

end Verification

section Simulation

variable {F Party M : Type*} [Field F] [Fintype Party] [DecidableEq Party]
  [AddCommMonoid M] [Module F M]

/-- Exponent-space Lagrange interpolation at party `i`: reconstructs `share_i • h` from a secret
target element `target = a • h` at point `0` and subset elements `shareElems l = share_l • h` on
`L` (`[BonehShoup2023]`, Corollary 22.2, p. 929). -/
@[expose] noncomputable def simShareInExp (params : Shamir.Params F Party)
    (L : Finset Party) (target : M) (shareElems : L → M) (i : Party) : M :=
  open scoped Classical in
  (Lagrange.basis (Finset.insertNone L) params.pointOrZero none).eval (params.point i) • target +
    ∑ l : L, (Lagrange.basis (Finset.insertNone L) params.pointOrZero (some l.val)).eval
      (params.point i) • shareElems l

/-- When `params.threshold ≤ L.card`, `simShareInExp` applied to `(a • h, fun l => share_l • h)`
equals `share_i • h` for every `i : Party`. -/
theorem simShareInExp_eq_share_smul (params : Shamir.Params F Party)
    (r : Shamir.Randomness params) (a : F) {L : Finset Party} (hL : params.threshold ≤ L.card)
    (h : M) (i : Party) :
    simShareInExp params L (a • h) (fun l => Shamir.share params r a l.val • h) i =
      Shamir.share params r a i • h := by
  have hsh := (Shamir.share_smul_eq_eval_basis_smul_add_sum params r a hL i h).symm
  rw [← Finset.sum_coe_sort L
    (fun l => (Lagrange.basis (Finset.insertNone L) params.pointOrZero (some l)).eval
      (params.point i) • Shamir.share params r a l • h)] at hsh
  exact hsh

/-- For any `L : Finset Party`, `simShareInExp` evaluates to `shareElems l₀` at every coordinate
`l₀ : L`. -/
theorem simShareInExp_apply_mem (params : Shamir.Params F Party)
    (L : Finset Party) (target : M) (shareElems : L → M) (l₀ : L) :
    simShareInExp params L target shareElems l₀.val = shareElems l₀ := by
  have hinj : Set.InjOn params.pointOrZero ↑(Finset.insertNone L) :=
    params.pointOrZero_injective.injOn
  have hmem : (some l₀.val : Option Party) ∈ Finset.insertNone L :=
    Finset.some_mem_insertNone.mpr l₀.property
  simp only [simShareInExp, ← params.pointOrZero_some l₀.val]
  rw [Lagrange.eval_basis_of_ne (Option.some_ne_none _).symm hmem, zero_smul, zero_add]
  rw [Finset.sum_eq_single l₀
    (fun l _ hne => by
      rw [Lagrange.eval_basis_of_ne (fun h => hne (Subtype.ext (Option.some.inj h))) hmem,
        zero_smul])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Lagrange.eval_basis_self hinj hmem, one_smul]

/-- Combining `simShareInExp` over any coalition `S` with `L.card < S.card` reconstructs
`target` directly from `Lagrange.degree_basis` (`≤ L.card < S.card`) and Lagrange interpolation
on `S`. -/
theorem combine_simShareInExp (params : Shamir.Params F Party)
    {L S : Finset Party} (hLS : L.card < S.card) (target : M) (shareElems : L → M) :
    Shamir.combine params S (simShareInExp params L target shareElems) = target := by
  have hinjS : Set.InjOn (fun i : S => params.point i) ↑(Finset.univ : Finset S) :=
    fun a _ b _ h => Subtype.ext (params.point_injective h)
  have hinjL : Set.InjOn params.pointOrZero ↑(Finset.insertNone L) :=
    params.pointOrZero_injective.injOn
  have hpoly (o : Option Party) (ho : o ∈ Finset.insertNone L) :
      ∑ i : S, Shamir.Polynomial.lagrangeWeightAtZero (fun j : S => params.point j) i *
          (Lagrange.basis (Finset.insertNone L) params.pointOrZero o).eval (params.point i) =
        (Lagrange.basis (Finset.insertNone L) params.pointOrZero o).eval 0 := by
    have hdeg :
        (Lagrange.basis (Finset.insertNone L) params.pointOrZero o).degree <
          ((Finset.univ : Finset S).card : WithBot ℕ) := by
      rw [Lagrange.degree_basis hinjL ho, Finset.card_insertNone, Nat.add_sub_cancel,
        Finset.card_univ, Fintype.card_coe]
      exact WithBot.coe_lt_coe.mpr hLS
    have hev := (Lagrange.eval_eq_sum_eval_basis_mul_eval hinjS hdeg 0).symm
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hev
    rw [← Shamir.Polynomial.lagrangeWeightAtZero_eq_eval_basis (fun j : S => params.point j) i]
  have h0 :
      (Lagrange.basis (Finset.insertNone L) params.pointOrZero none).eval 0 = 1 := by
    rw [← params.pointOrZero_none]
    exact Lagrange.eval_basis_self hinjL Finset.none_mem_insertNone
  have hl (l : L) :
      (Lagrange.basis (Finset.insertNone L) params.pointOrZero (some l.val)).eval 0 = 0 := by
    conv_lhs => rw [← params.pointOrZero_none]
    exact Lagrange.eval_basis_of_ne (Option.some_ne_none l.val) Finset.none_mem_insertNone
  simp only [Shamir.combine, simShareInExp, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
    smul_smul, ← Finset.sum_smul, hpoly none Finset.none_mem_insertNone, h0, one_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, fun l : L =>
    hpoly (some l.val) (Finset.some_mem_insertNone.mpr l.property), hl, zero_smul,
    Finset.sum_const_zero, add_zero]

/-- Structured view observed by a threshold-PRF adversary with statically corrupt coalition `L`
across query index `Q`. -/
@[ext] structure ThresholdView (F : Type*) {Party : Type*} (L : Finset Party) (Q M : Type*) where
  /-- Shamir shares held by corrupt parties `L`. -/
  corruptShares : L → F
  /-- Public verification keys of all parties `Party`. -/
  vk : Party → M
  /-- Partial evaluation responses for each party `i` and query `x : Q`. -/
  partials : Q → Party → M

/-- Real threshold-PRF `ThresholdView` induced by secret `k` and Shamir randomness `r`. -/
@[expose] noncomputable def thresholdView {Q : Type*} (params : Shamir.Params F Party)
    (L : Finset Party) (g : M) (hs : Q → M) (k : F) (r : Shamir.Randomness params) :
    ThresholdView F L Q M where
  corruptShares := fun l => Shamir.share params r k l.val
  vk := fun i => Shamir.share params r k i • g
  partials := fun x i => Shamir.share params r k i • hs x

/-- Simulated threshold-PRF `ThresholdView` from corrupt shares `σ : L → F`, target public key
`pk`, and target query outputs `ys : Q → M` without knowing `k` or `r`. -/
@[expose] noncomputable def thresholdSim {Q : Type*} (params : Shamir.Params F Party)
    (L : Finset Party) (g : M) (hs : Q → M) (σ : L → F) (pk : M) (ys : Q → M) :
    ThresholdView F L Q M where
  corruptShares := σ
  vk := fun i => simShareInExp params L pk (fun l => σ l • g) i
  partials := fun x i => simShareInExp params L (ys x) (fun l => σ l • hs x) i

/-- **Exact pointwise threshold-view simulation**: for any fixed `k : F` and any subset `L` of
size `params.threshold`, sampling Shamir randomness `r` produces the identical `PMF` on
`ThresholdView` as sampling uniform corrupt shares `σ : L → F` and applying `thresholdSim` to
`(σ, k • g, fun x => k • hs x)`. -/
theorem eval_map_thresholdView_eq_sim {Q : Type*} [Fintype F]
    (params : Shamir.Params F Party) {L : Finset Party} (hL : L.card = params.threshold)
    (g : M) (hs : Q → M) (k : F) :
    (PMF.uniformOfFintype (Shamir.Randomness params)).map
        (fun r => thresholdView params L g hs k r) =
      (PMF.uniformOfFintype (L → F)).map
        (fun σ => thresholdSim params L g hs σ (k • g) (fun x => k • hs x)) := by
  have heq (r : Shamir.Randomness params) :
      thresholdView params L g hs k r =
        thresholdSim params L g hs (fun l => Shamir.share params r k l.val)
          (k • g) (fun x => k • hs x) := by
    refine ThresholdView.ext rfl (funext fun i => ?_) (funext fun x => funext fun i => ?_)
    · exact (simShareInExp_eq_share_smul params r k hL.ge g i).symm
    · exact (simShareInExp_eq_share_smul params r k hL.ge (hs x) i).symm
  simp_rw [heq]
  rw [show (fun r : Shamir.Randomness params =>
        thresholdSim params L g hs (fun l => Shamir.share params r k l.val)
          (k • g) (fun x => k • hs x)) =
      (fun σ : L → F => thresholdSim params L g hs σ (k • g) (fun x => k • hs x)) ∘
        (fun r l => Shamir.share params r k l.val) from rfl,
    ← PMF.map_comp, Shamir.uniformOfFintype_map_restrict_share params L hL.le k]

/-- Restriction theorem for any completing `t`-subset `L ⊇ U` (`L.card = params.threshold`):
for every generator `g`, query hashes `hs`, and secret `k`, sampling Shamir randomness `r`
produces the identical `PMF` on `ThresholdView F U Q M` as sampling uniform corrupt shares
`σ : L → F` and restricting `thresholdSim params L` from `L` to `U`. -/
theorem eval_map_thresholdView_eq_sim_restrict {Q : Type*} [Fintype F]
    (params : Shamir.Params F Party) {U L : Finset Party} (hUL : U ⊆ L)
    (hL : L.card = params.threshold) (g : M) (hs : Q → M) (k : F) :
    (PMF.uniformOfFintype (Shamir.Randomness params)).map
        (fun r => thresholdView params U g hs k r) =
      (PMF.uniformOfFintype (L → F)).map
        (fun σ =>
          let v := thresholdSim params L g hs σ (k • g) (fun x => k • hs x)
          ⟨fun u => v.corruptShares ⟨u.val, hUL u.property⟩, v.vk, v.partials⟩) := by
  have hmap := congrArg (PMF.map fun v : ThresholdView F L Q M =>
      ({ corruptShares := fun u : U => v.corruptShares ⟨u.val, hUL u.property⟩
         vk := v.vk
         partials := v.partials } : ThresholdView F U Q M))
    (eval_map_thresholdView_eq_sim params hL g hs k)
  simpa only [PMF.map_comp, Function.comp_def, thresholdView] using hmap

/-- Corollary for any unauthorized coalition `U` (`U.card ≤ params.threshold`): there exists a
completing `t`-subset `L ⊇ U` (depending only on `params` and `U`, independent of `g`, `hs`, and
`k`) such that for every `g`, `hs`, and `k`, `thresholdView params U` matches restricting
`thresholdSim params L` to `U`. -/
theorem eval_map_thresholdView_eq_sim_of_le {Q : Type*} [Fintype F]
    (params : Shamir.Params F Party) (U : Finset Party) (hU : U.card ≤ params.threshold) :
    ∃ (L : Finset Party) (hUL : U ⊆ L) (_ : L.card = params.threshold),
      ∀ (g : M) (hs : Q → M) (k : F),
        (PMF.uniformOfFintype (Shamir.Randomness params)).map
            (fun r => thresholdView params U g hs k r) =
          (PMF.uniformOfFintype (L → F)).map
            (fun σ =>
              let v := thresholdSim params L g hs σ (k • g) (fun x => k • hs x)
              ⟨fun u => v.corruptShares ⟨u.val, hUL u.property⟩, v.vk, v.partials⟩) :=
  let ⟨L, hUL, hL⟩ := Finset.exists_superset_card_eq hU params.threshold_lt_card.le
  ⟨L, hUL, hL, eval_map_thresholdView_eq_sim_restrict params hUL hL⟩

end Simulation

end Cslib.Crypto.Protocols.ThresholdPRF
