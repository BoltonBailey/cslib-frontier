/-
Copyright (c) 2026 OpenAI, Aviv Bar Natan, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Aviv Bar Natan, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.MatrixMultiplication.Compression
public import CslibFrontier.Computability.Circuit.Boolean.CompareSwap
public import CslibFrontier.Computability.Circuit.Boolean.ElementDistinctness.ManyListTransfer
public import CslibFrontier.Computability.Circuit.Frontier.Compiler.ColumnSort
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.PowerSubstitution
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import CslibFrontier.Computability.Circuit.Frontier.Compiler.TablePowerSorting
import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.TableSynthesis
import CslibFrontier.Foundations.Analysis.Asymptotics.GrowthDominance
import CslibFrontier.Foundations.Data.Nat.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Network-level batched table lookup and arity-shaving compression

This module formalizes two native links in the matrix-multiplication lower bound pipeline of
[OpenAI2026MatrixExponentNineFourths]:

1. **Network-level batched table lookup (Lemma 16.2):** given a uniform sorting-graph bound
   `HasSortingGraph F p` (`1 ≤ p`) and any bounded-arity `OpenBitNetwork K I V E` (`N.ArityLE u`)
   over an `F`-algebra `K`, applying `Boolean.exists_tablePower_of_sorter` to every vertex,
   replicating each local lookup to common batch size `2 ^ u`, and substituting into `N ^ (2 ^ u)`
   via `OpenBitNetwork.exists_power_substitute_of_arityLE` produces a trivalent realization of the
   `2 ^ u`-th tensor power with volume `O(2 ^ u * N.incidenceCost * (1 + u) ^ (p - 1))`.
2. **Shaving stage iteration and compression:** iterating arity-reduction stages over a single
   finite field extension `K / F` of degree `O(log h)`, finishing with batched table lookup over
   `K`, and descending back to `F` via `OpenBitNetwork.exists_field_descent_of_algebraMap`
   (Lemma 27.1) yields `OpenBitNetwork.HasTensorPowerCompression F`. Combined with
   `ElementDistinctness.exists_batchVolume_lower_of_taggedPermutation_lower` and
   `MatrixMultiplication.nine_quarters_le_omega_of_network_bounds`, this reduces `9 / 4 ≤ omega F`
   directly to sorting graphs, arity reduction below `9 / 4`, and `TaggedPermutationHard F`.

Adapts `OAI.LinearAlgebra.MatrixExponent.Lookup.Network`, `Shaving.FieldStage`, and
`Shaving.Network` from [OpenAI2026MatrixExponentNineFourths] natively onto `OpenBitNetwork`.

## Main results

* `OpenBitNetwork.exists_network_power_of_sorter`: Lemma 16.2 batched lookup substitution.
* `OpenBitNetwork.exists_finite_extension_window`: finite extension `K / L / F` with polynomial
  cardinality window and `O(log h)` degree over `F`.
* `OpenBitNetwork.hasTensorPowerCompression_of_arityReduction`: conditional step deriving
  `HasTensorPowerCompression F` from `HasSortingGraph F p` (`1 < p < 2`) and
  `HasArityReduction F` (both open in `#9127`).
* `OpenBitNetwork.nine_quarters_le_omega_of_sorting_and_arityReduction`: conditional reduction step
  for `9 / 4 ≤ omega F` from sorting graphs and arity reduction under `omega F < 9 / 4` together
  with `TaggedPermutationHard F` (all open in `#9127` / `#8448`).
-/

namespace Cslib.Circuits.Frontier.OpenBitNetwork

open Filter Cslib.Circuits.Boolean Cslib.Circuits.Frontier.Compiler

section BatchedLookup

/-- Scalar base change preserves function-graph realizability and its size budget. -/
private theorem hasGraphNetwork_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    {I J : Type} [Finite I] [Finite J] {f : (I → Bool) → J → Bool} {s : ℕ}
    (hf : HasGraphNetwork R f s) (φ : R →+* S) : HasGraphNetwork S f s := by
  obtain ⟨V, E, _, _, _, N, hN, hs, hval⟩ := hf
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, N.map φ, hN.map φ, hs, fun x y => ?_⟩
  rw [contraction_map, hval, apply_ite φ, map_one, map_zero]

/-- Uniform sorting-graph bound over `R` at exponent `p`: sorting `2 ^ (a + 1)` records of
`a + (1 + (a + 1))` bits admits a function-graph network of size at most
`C * 2 ^ a * (1 + a) ^ p`. -/
@[expose] public def HasSortingGraph (R : Type) [CommSemiring R] (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ a : ℕ, ∃ s : ℕ,
    HasGraphNetwork R (@sortRecordBits (2 ^ (a + 1)) (a + (1 + (a + 1))) (lexOrder _)) s ∧
    (s : ℝ) ≤ C * (2 : ℝ) ^ a * (1 + (a : ℝ)) ^ p

private theorem local_lookup_cost {C₀ p : ℝ} (hC₀ : 0 < C₀) (hp : 1 ≤ p) {t u s v : ℕ}
    (ht : t ≤ u) (hs : (s : ℝ) ≤ C₀ * (2 : ℝ) ^ t * (1 + (t : ℝ)) ^ p)
    (hv : v ≤ 2 ^ (u - t) * (9 * s + 2200 * 2 ^ t * (t + 1))) :
    (v : ℝ) ≤ ((9 * C₀ + 2200) * (2 : ℝ) ^ u * (1 + (u : ℝ)) ^ (p - 1)) * (1 + (t : ℝ)) := by
  have ht1 : (1 : ℝ) ≤ 1 + (t : ℝ) := by simp
  have hpow : (2 : ℝ) ^ (u - t) * (2 : ℝ) ^ t = (2 : ℝ) ^ u := by
    rw [← pow_add, Nat.sub_add_cancel ht]
  have hsplit : (1 + (t : ℝ)) ^ p = (1 + (t : ℝ)) ^ (p - 1) * (1 + (t : ℝ)) := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one, div_mul_cancel₀ _ (by positivity)]
  have hlin : (1 + (t : ℝ)) ≤ (1 + (t : ℝ)) ^ p := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le ht1 hp
  have hv' : (v : ℝ) ≤ (2 : ℝ) ^ (u - t) * (9 * (s : ℝ) + 2200 * (2 : ℝ) ^ t * (1 + (t : ℝ))) := by
    have hcast : (v : ℝ) ≤ ((2 ^ (u - t) * (9 * s + 2200 * 2 ^ t * (t + 1)) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hv
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      add_comm (t : ℝ) 1] using hcast
  calc
    (v : ℝ) ≤ (2 : ℝ) ^ (u - t) *
        (9 * (C₀ * (2 : ℝ) ^ t * (1 + (t : ℝ)) ^ p) +
          2200 * (2 : ℝ) ^ t * (1 + (t : ℝ)) ^ p) := by
      refine hv'.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity))
      · exact mul_le_mul_of_nonneg_left hs (by positivity)
      · exact mul_le_mul_of_nonneg_left hlin (by positivity)
    _ = (9 * C₀ + 2200) * ((2 : ℝ) ^ (u - t) * (2 : ℝ) ^ t) * (1 + (t : ℝ)) ^ p := by ring
    _ = (9 * C₀ + 2200) * (2 : ℝ) ^ u * (1 + (t : ℝ)) ^ (p - 1) * (1 + (t : ℝ)) := by
      rw [hpow, hsplit]; ring
    _ ≤ ((9 * C₀ + 2200) * (2 : ℝ) ^ u * (1 + (u : ℝ)) ^ (p - 1)) * (1 + (t : ℝ)) := by
      gcongr

/-- **Network-level batched table lookup (Lemma 16.2).** Given a uniform sorting-graph bound over
`F` at exponent `p ≥ 1`, there is a constant `C ≥ 1` such that for every `F`-algebra `K` and every
open bit network `N` over `K` of arity at most `u`, the `2 ^ u`-th tensor power of `N` has a
trivalent realization of volume at most `C * 2 ^ u * N.incidenceCost * (1 + u) ^ (p - 1)`. -/
public theorem exists_network_power_of_sorter {F : Type} [CommSemiring F] {p : ℝ} (hp : 1 ≤ p)
    (hsort : HasSortingGraph F p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (K : Type) [CommSemiring K], (F →+* K) →
      ∀ {I V E : Type} [Finite I] [Fintype V] [Fintype E] [DecidableEq E] {u : ℕ}
      (N : OpenBitNetwork K I V E), N.ArityLE u →
      ∃ (W G : Type) (_ : Fintype W) (_ : Fintype G) (_ : DecidableEq G)
        (M : OpenBitNetwork K (Fin (2 ^ u) × I) W G), M.Trivalent ∧
        (M.volume : ℝ) ≤ C * (2 : ℝ) ^ u * (N.incidenceCost : ℝ) * (1 + (u : ℝ)) ^ (p - 1) ∧
        ∀ x, M.contraction x = ∏ i : Fin (2 ^ u), N.contraction (fun a => x (i, a)) := by
  classical
  obtain ⟨C₀, hC₀, hs⟩ := hsort
  refine ⟨9 * C₀ + 2200, by linarith, fun K _ φ I V E _ _ _ _ u N hN => ?_⟩
  have hsub := N.exists_power_substitute_of_arityLE (T := Fin (2 ^ u))
    (C := (9 * C₀ + 2200) * (2 : ℝ) ^ u * (1 + (u : ℝ)) ^ (p - 1)) hN fun P _ hP k => by
    let t := Nat.card P
    have ht : t ≤ u := hP
    let eP : P ≃ Fin t := Finite.equivFin P
    obtain ⟨s, hgs, hsle⟩ := hs t
    obtain ⟨U₁, H₁, _, _, _, A, hA, hAv, hAc⟩ :=
      exists_tablePower_of_sorter (hasGraphNetwork_map hgs φ) (fun z => k (z ∘ eP))
    obtain ⟨U₂, H₂, _, _, _, B, hB, hBv, hBc⟩ := A.exists_tensorPower hA (2 ^ (u - t))
    have hpow : 2 ^ (u - t) * 2 ^ t = 2 ^ u := by rw [← pow_add, Nat.sub_add_cancel ht]
    let eIdx : Fin (2 ^ u) ≃ Fin (2 ^ (u - t)) × Fin (2 ^ t) :=
      (finCongr hpow.symm).trans finProdFinEquiv.symm
    let eExt : Fin (2 ^ u) × P ≃ Fin (2 ^ (u - t)) × (Fin (2 ^ t) × Fin t) :=
      (Equiv.prodCongr eIdx eP).trans (Equiv.prodAssoc _ _ _)
    obtain ⟨D, hD, hDv, hDc⟩ := B.exists_reindex hB eExt
    refine ⟨U₂, H₂, inferInstance, inferInstance, inferInstance, D, hD, ?_, fun z => ?_⟩
    · have hv : D.volume ≤ 2 ^ (u - t) * (9 * s + 2200 * 2 ^ t * (t + 1)) :=
        hDv.le.trans (hBv.trans (Nat.mul_le_mul_left _ hAv))
      exact local_lookup_cost hC₀ hp ht hsle hv
    · rw [hDc, hBc]
      simp_rw [hAc]
      rw [← Fintype.prod_prod_type', ← eIdx.prod_comp]
      refine Finset.prod_congr rfl fun i _ => congrArg k (funext fun p => ?_)
      have hsymm : eExt.symm ((eIdx i).1, (eIdx i).2, eP p) = (i, p) := by
        simp [eExt]
      exact congrArg z hsymm
  obtain ⟨W, G, _, _, _, M, hM, hMv, hMc⟩ := hsub
  refine ⟨W, G, inferInstance, inferInstance, inferInstance, M, hM, ?_, hMc⟩
  have hinc : (N.incidenceCost : ℝ) = Nat.card V + 2 * Nat.card E + Nat.card I := by
    simp [incidenceCost]
  rw [hinc]
  linarith [hMv]

end BatchedLookup

section ShavingDefinitions

/-- A network has dictionary bound `B` when every vertex of arity strictly above `3` realizes a
table from a fixed dictionary of at most `B` Boolean-indexed tables (up to port bijection). -/
@[expose] public def HasDictionaryBound {R I V E : Type*} [Finite I] [Finite V] [Finite E]
    (N : OpenBitNetwork R I V E) (B : ℕ) : Prop :=
  ∃ (D : Type) (_ : Fintype D), Fintype.card D ≤ B ∧
    ∃ (arity : D → ℕ) (tbl : ∀ d, BitString (arity d) → R),
      ∀ v, 3 < Nat.card (N.Port v) →
        ∃ (d : D) (e : N.Port v ≃ Fin (arity d)), ∀ z, N.portTable v z = tbl d (z ∘ e.symm)

/-- Every trivalent network vacuously satisfies any dictionary bound. -/
public theorem Trivalent.hasDictionaryBound {R I V E : Type*} [Finite I] [Finite V] [Finite E]
    {N : OpenBitNetwork R I V E} (hN : N.Trivalent) (B : ℕ) : N.HasDictionaryBound B :=
  ⟨Empty, inferInstance, Nat.zero_le B, Empty.elim, fun d => d.elim,
    fun v hv => absurd (hN.arityLE v) (not_le_of_gt hv)⟩

/-- Exterior relabelling preserves any dictionary bound. -/
public theorem HasDictionaryBound.relabelExterior {R I J V E : Type*} [Finite I] [Finite J]
    [Finite V] [Finite E] {N : OpenBitNetwork R I V E} {B : ℕ}
    (h : N.HasDictionaryBound B) (legs : J ≃ I) :
    (N.relabelExterior legs).HasDictionaryBound B := by
  obtain ⟨D, hD, hcard, arity, tbl, htbl⟩ := h
  refine ⟨D, hD, hcard, arity, tbl, fun v hv => ?_⟩
  let hport := N.relabelExteriorPortEquiv legs v
  have hv' : 3 < Nat.card (N.Port v) := (Nat.card_congr hport) ▸ hv
  obtain ⟨d, e, he⟩ := htbl v hv'
  refine ⟨d, hport.trans e, fun z => ?_⟩
  have hcomp : z = (z ∘ hport.symm) ∘ hport := by funext p; simp
  rw [hcomp, N.portTable_relabelExterior legs v, he]
  congr 1
  funext j
  simp [hport]

/-- Existence of a bounded-arity, dictionary-bounded network over `K` realizing the `d`-th tensor
power of `f` with total incidence cost `s` and arity at most `u`. -/
@[expose] public def HasLabeledPower {K : Type} [CommSemiring K] {I : Type} [Finite I]
    (f : (I → Bool) → K) (d B s u : ℕ) : Prop :=
  ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E) (_ : DecidableEq E)
    (N : OpenBitNetwork K (Fin d × I) V E), N.ArityLE u ∧ N.HasDictionaryBound B ∧
    N.incidenceCost = s ∧ ∀ x, N.contraction x = ∏ i : Fin d, f (fun a => x (i, a))

private theorem HasLabeledPower.join {K : Type} [CommSemiring K] {I : Type} [Finite I]
    {f : (I → Bool) → K} {d r B s u : ℕ}
    (h : HasLabeledPower (fun z : Fin d × I → Bool => ∏ i : Fin d, f (fun a => z (i, a)))
      r B s u) : HasLabeledPower f (d * r) B s u := by
  obtain ⟨V, E, _, _, _, N, hAr, hDict, hCost, hCon⟩ := h
  let eIdx : Fin (d * r) ≃ Fin r × Fin d :=
    finProdFinEquiv.symm.trans (Equiv.prodComm (Fin d) (Fin r))
  let e : Fin (d * r) × I ≃ Fin r × (Fin d × I) :=
    (Equiv.prodCongr eIdx (Equiv.refl I)).trans (Equiv.prodAssoc _ _ _)
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, N.relabelExterior e,
    ArityLE.relabelExterior N e hAr, hDict.relabelExterior e,
    (N.incidenceCost_relabelExterior e).trans hCost, fun x => ?_⟩
  rw [N.contraction_relabelExterior e, hCon, ← Fintype.prod_prod_type', ← eIdx.prod_comp]
  refine Finset.prod_congr rfl fun i _ => congrArg f (funext fun a => ?_)
  have hsymm : e.symm ((eIdx i).1, (eIdx i).2, a) = (i, a) := by simp [e]
  exact congrArg x hsymm

/-- One arity-reduction stage over `K` at input scale `n`, mapping dictionary bound `B` to `B'`,
arity exponent `b` to `b + (1 + δ) * a`, and shrinking incidence cost by `h ^ (-((1 - δ) * a))`. -/
@[expose] public def HasArityStep (K : Type) [Field K] (n B B' : ℕ) (b δ a ξ : ℝ) : Prop :=
  let h : ℝ := Nat.clog 2 n
  ∀ (I : Type) [Fintype I] (f : (I → Bool) → K) (s u M : ℕ),
    HasLabeledPower f 1 B s u → (u : ℝ) ≤ h ^ b →
    s ≤ M → n ≤ M → (M : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) →
    (Nat.card I : ℝ) ≤ M * h ^ (-(2 * a)) →
    ∃ r s' u' : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ (n : ℝ) ^ ξ ∧
      HasLabeledPower f r B' s' u' ∧
      (s' : ℝ) ≤ (M : ℝ) * r * h ^ (-((1 - δ) * a)) ∧
      (u' : ℝ) ≤ h ^ (b + (1 + δ) * a)

/-- Uniform finite-stage arity reduction over `F`: for each valid exponent schedule, there is a
single finite extension `K / F` of degree `O(log (Nat.clog 2 n))` carrying all `J` stages. -/
@[expose] public def HasArityReduction (F : Type) [Field F] : Prop :=
  ∀ δ β : ℝ, 0 < δ → δ ≤ 1 / 10 → 0 < β → β ≤ 1 / 2 →
    ∃ α : ℝ, 0 < α ∧ ∀ (a : ℝ) (J : ℕ), 0 < a → a < α → 0 < J →
      β + (1 + δ) * a * J ≤ 1 / 2 → ∀ ξ : ℝ, 0 < ξ → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ n : ℕ in atTop, ∃ (K : Type) (_ : Field K) (_ : Algebra F K)
          (_ : Module.Finite F K) (B : ℕ → ℕ),
          (Module.finrank F K : ℝ) ≤ C * Real.log (Nat.clog 2 n) ∧
          ∀ j : ℕ, j < J → HasArityStep K n (B j) (B (j + 1)) (β + (1 + δ) * a * j) δ a ξ

end ShavingDefinitions

section FieldWindow

/-- For any finite field extension `L / F` and polynomial parameter `A`, every sufficiently large
scale `h` admits an extension `K / L / F` with cardinality in `[A * (1 + h ^ 4) ^ A, h ^ (5A + 2)]`
and `[K : F] ≤ C * Real.log h`. -/
public theorem exists_finite_extension_window (F L : Type) [Field F] [Field L] [Finite L]
    [Algebra F L] (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h : ℕ in atTop,
      ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra L K) (_ : Algebra F K)
        (_ : IsScalarTower F L K) (_ : Module.Finite F K),
        A * (1 + h ^ 4) ^ A ≤ Fintype.card K ∧ Fintype.card K ≤ h ^ (5 * A + 2) ∧
        (Module.finrank F K : ℝ) ≤ C * Real.log h := by
  let Q := Nat.card L
  have hQ : 1 < Q := Finite.one_lt_card
  let B := 5 * A + 1
  let C := (Module.finrank F L : ℝ) * (B + 1) / Real.log Q
  have hlog : 0 < Real.log (Q : ℝ) := Real.log_pos (by exact_mod_cast hQ)
  have : Module.Finite F L := Module.Finite.of_finite
  have hdim : 0 < Module.finrank F L := Module.finrank_pos
  refine ⟨C, by unfold C; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop Q] with h hA hq
  have hh : 1 < h := hQ.trans_le hq
  have hb : 0 < B := by dsimp [B]; omega
  have hl : 1 < h ^ B := Nat.one_lt_pow hb.ne' hh
  let n := Nat.clog Q (h ^ B)
  have hn : 0 < n := Nat.clog_pos hQ hl
  have : NeZero n := ⟨hn.ne'⟩
  let p := ringChar L
  have : Fact p.Prime := ⟨CharP.char_is_prime L p⟩
  let K := FiniteField.Extension L p n
  let : Fintype K := Fintype.ofFinite _
  let : Algebra F K := Algebra.compHom K (algebraMap F L)
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hc : Fintype.card K = Q ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact FiniteField.natCard_extension L p n
  have hlo : h ^ B ≤ Q ^ n := Nat.le_pow_clog hQ _
  have hhi : Q ^ n ≤ h ^ (B + 1) := by
    rw [show n = n.pred + 1 from (Nat.succ_pred_eq_of_pos hn).symm, pow_succ, pow_succ]
    exact Nat.mul_le_mul (Nat.pow_pred_clog_lt_self Q hl).le hq
  refine ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Module.Finite.of_finite, ?_, by rwa [hc], ?_⟩
  · rw [hc]
    have hp : 1 + h ^ 4 ≤ h ^ 5 := by
      have h1 : 1 ≤ h ^ 4 := Nat.one_le_pow 4 h (by omega)
      have h2 : 2 * h ^ 4 ≤ h * h ^ 4 := Nat.mul_le_mul_right (h ^ 4) hh
      rw [show h ^ 5 = h * h ^ 4 by ring]
      omega
    calc
      A * (1 + h ^ 4) ^ A ≤ h * (h ^ 5) ^ A := Nat.mul_le_mul hA (Nat.pow_le_pow_left hp A)
      _ = h ^ B := by unfold B; rw [pow_succ' h (5 * A), pow_mul]
      _ ≤ Q ^ n := hlo
  · have he : (Q : ℝ) ^ n ≤ (h : ℝ) ^ (B + 1 : ℕ) := by exact_mod_cast hhi
    have hd := Real.log_le_log (by positivity) he
    rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at hd
    have hfinLK : Module.finrank L K = n := FiniteField.finrank_extension L p n
    rw [← Module.finrank_mul_finrank F L K, hfinLK, Nat.cast_mul]
    have hn_le : (n : ℝ) ≤ ((B : ℝ) + 1) * Real.log h / Real.log Q := (le_div_iff₀ hlog).2 hd
    calc
      (Module.finrank F L : ℝ) * (n : ℝ)
        ≤ (Module.finrank F L : ℝ) * (((B : ℝ) + 1) * Real.log h / Real.log Q) :=
          mul_le_mul_of_nonneg_left hn_le (by positivity)
      _ = C * Real.log h := by unfold C; ring

end FieldWindow

section ShavingIteration

/-- Tables with arity bounded by `√(⌈log₂ n⌉)` fit into batches of size `2 ^ u ≤ n ^ ε` for every
positive `ε` and sufficiently large `n`. -/
private theorem two_pow_le_rpow_of_le_sqrt_clog {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u : ℕ, (u : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ (1 / 2 : ℝ) →
      (2 : ℝ) ^ u ≤ (n : ℝ) ^ ε := by
  have ht : Tendsto (fun n : ℕ => (Nat.clog 2 n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.tendsto_clog_atTop one_lt_two)
  filter_upwards [eventually_gt_atTop 1, ht.eventually_ge_atTop 2,
    (Real.tendsto_sqrt_atTop.comp ht).eventually_ge_atTop (2 / ε)]
    with n hn hh hs u hu
  let H := Nat.clog 2 n
  change 2 / ε ≤ Real.sqrt H at hs
  have hpred : (H.pred : ℝ) = (H : ℝ) - 1 := by
    rw [Nat.pred_eq_sub_one, Nat.cast_sub (Nat.clog_pos (by decide) hn), Nat.cast_one]
  have hstep : (u : ℝ) ≤ (H.pred : ℝ) * ε := by
    rw [hpred]
    calc
      (u : ℝ) ≤ Real.sqrt H := by simpa only [Real.sqrt_eq_rpow] using hu
      _ ≤ (H : ℝ) / 2 * ε := by
        have hx := mul_le_mul_of_nonneg_left ((div_le_iff₀ hε).1 hs) (Real.sqrt_nonneg H)
        rw [← mul_assoc, Real.mul_self_sqrt (by positivity)] at hx
        linarith
      _ ≤ ((H : ℝ) - 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
  calc
    (2 : ℝ) ^ u = (2 : ℝ) ^ (u : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ ((H.pred : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hstep
    _ = ((2 : ℝ) ^ H.pred) ^ ε := by rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ (n : ℝ) ^ ε := by
      apply Real.rpow_le_rpow (by positivity) _ hε.le
      exact_mod_cast (Nat.pow_pred_clog_lt_self (b := 2) hn).le

/-- Abstract one-stage arity reduction hypothesis for quantitative shaving iteration. -/
private def ShavingStage (R : ℕ → ℕ → ℕ → ℕ → Prop) (n e J : ℕ) (β δ a ξ : ℝ) : Prop :=
  let h : ℝ := Nat.clog 2 n
  ∀ j d s u M : ℕ, j < J → 1 ≤ d → R j d s u →
    (u : ℝ) ≤ h ^ (β + (1 + δ) * a * j) →
    s ≤ M → n ≤ M → (M : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) →
    (d : ℝ) * e ≤ M * h ^ (-(2 * a)) →
    ∃ r s' u' : ℕ, 1 ≤ r ∧ (r : ℝ) ≤ (n : ℝ) ^ ξ ∧ R (j + 1) (d * r) s' u' ∧
      (s' : ℝ) ≤ (M : ℝ) * r * h ^ (-((1 - δ) * a)) ∧
      (u' : ℝ) ≤ h ^ (β + (1 + δ) * a * (j + 1))

private theorem shave_budget {m n e d h η x a : ℝ} (hn : 1 ≤ n) (hne : n ≤ e)
    (hd : 1 ≤ d) (hh : 1 ≤ h) (hm : e * h ^ η ≤ m)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hs : 2 * a + x ≤ η)
    (hm' : m ≤ n ^ (21 / 20 : ℝ)) (hd' : d ≤ n ^ (1 / 40 : ℝ))
    (hfour : 4 ≤ n ^ (1 / 40 : ℝ)) :
    let M := ⌊4 * m * d * h ^ (-x)⌋₊
    n ≤ (M : ℝ) ∧ (M : ℝ) ≤ n ^ (11 / 10 : ℝ) ∧ d * e ≤ M * h ^ (-(2 * a)) := by
  have he : 1 ≤ e := hn.trans hne
  have hm₀ : 0 ≤ m := le_trans (by positivity) hm
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  let z := d * e * h ^ (2 * a)
  have hnz : n ≤ z := calc
    n ≤ e := hne
    _ ≤ d * e := le_mul_of_one_le_left (by positivity) hd
    _ ≤ z := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hh (by positivity))
  have hz : z ≤ m * d * h ^ (-x) := by
    rw [Real.rpow_neg hh₀.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc
      z * h ^ x = d * (e * h ^ (2 * a + x)) := by
        rw [Real.rpow_add hh₀]; unfold z; ring
      _ ≤ d * (e * h ^ η) := by gcongr
      _ ≤ m * d := by rw [mul_comm m]; gcongr
  let M := ⌊4 * m * d * h ^ (-x)⌋₊
  have hzM : z ≤ (M : ℝ) := by
    have hf : 4 * m * d * h ^ (-x) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  refine ⟨hnz.trans hzM, ?_, ?_⟩
  · calc
      (M : ℝ) ≤ 4 * m * d * h ^ (-x) := Nat.floor_le (by positivity)
      _ ≤ 4 * m * d := mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one_of_one_le_of_nonpos hh (neg_nonpos.mpr hx))
      _ ≤ n ^ (1 / 40 : ℝ) * n ^ (21 / 20 : ℝ) * n ^ (1 / 40 : ℝ) := by gcongr
      _ = n ^ (11 / 10 : ℝ) := by rw [← Real.rpow_add hn₀, ← Real.rpow_add hn₀]; norm_num
  · change d * e ≤ (M : ℝ) * h ^ (-(2 * a))
    rw [Real.rpow_neg hh₀.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    exact hzM

/-- Multi-stage induction iterating `ShavingStage` for `J` rounds under a descending envelope. -/
private theorem exists_shave_stages {R : ℕ → ℕ → ℕ → ℕ → Prop} {n m e J : ℕ}
    {β δ a ξ η : ℝ} (ha : 0 < a) (hd : δ ≤ 1) (hξ : 0 < ξ)
    (hroom : 2 * a + (1 - δ) * a * J ≤ η) (hcard : ξ * J ≤ 1 / 40)
    (hn : 1 ≤ n) (hne : n ≤ e) (hfour : 4 ≤ (n : ℝ) ^ (1 / 40 : ℝ))
    (hm : (m : ℝ) ≤ (n : ℝ) ^ (21 / 20 : ℝ))
    (hinit : ∃ s u : ℕ, R 0 1 s u ∧ s ≤ 4 * m ∧ u ≤ 3)
    (hstage : ShavingStage R n e J β δ a ξ) :
    let h : ℝ := Nat.clog 2 n
    1 ≤ h → 3 ≤ h ^ β → (e : ℝ) * h ^ η ≤ m →
    ∃ d s u : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (n : ℝ) ^ (ξ * J) ∧ R J d s u ∧
      (s : ℝ) ≤ 4 * m * d * h ^ (-((1 - δ) * a * J)) ∧
      (u : ℝ) ≤ h ^ (β + (1 + δ) * a * J) := by
  intro h hh hthree he
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  let x := (1 - δ) * a
  have hx : 0 ≤ x := mul_nonneg (sub_nonneg.mpr hd) ha.le
  suffices ∀ j : ℕ, j ≤ J → ∃ d s u : ℕ,
      1 ≤ d ∧ (d : ℝ) ≤ (n : ℝ) ^ (ξ * j) ∧ R j d s u ∧
      (s : ℝ) ≤ 4 * m * d * h ^ (-(x * j)) ∧
      (u : ℝ) ≤ h ^ (β + (1 + δ) * a * j) from this J le_rfl
  intro j hj
  induction j with
  | zero =>
    obtain ⟨s, u, hR, hs, hu⟩ := hinit
    refine ⟨1, s, u, le_rfl, by simp, hR, ?_, ?_⟩
    · simpa using (by exact_mod_cast hs : (s : ℝ) ≤ 4 * m)
    · simpa using (show (u : ℝ) ≤ 3 by exact_mod_cast hu).trans hthree
  | succ j ih =>
    have hj' : j ≤ J := Nat.le_of_succ_le hj
    obtain ⟨d, s, u, hd₁, hdj, hR, hs, hu⟩ := ih hj'
    have hξj : ξ * j ≤ 1 / 40 :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hj') hξ.le).trans hcard
    have hd' := hdj.trans (Real.rpow_le_rpow_of_exponent_le hn₁ hξj)
    have hroom' : 2 * a + x * j ≤ η := by
      apply le_trans _ hroom
      change 2 * a + x * j ≤ 2 * a + x * J
      gcongr
    let M := ⌊4 * (m : ℝ) * d * h ^ (-(x * j))⌋₊
    obtain ⟨hnM, hM, heM⟩ := shave_budget hn₁ (by exact_mod_cast hne) (by exact_mod_cast hd₁)
      hh he ha.le (by positivity) hroom' hm hd' hfour
    obtain ⟨r, s', u', hr, hr', hR', hs', hu'⟩ :=
      hstage j d s u M hj hd₁ hR hu (Nat.le_floor hs) (Nat.cast_le.mp hnM) hM heM
    refine ⟨d * r, s', u', Nat.mul_pos hd₁ hr, ?_, hR', ?_, by simpa using hu'⟩
    · rw [Nat.cast_succ, mul_add, mul_one, Real.rpow_add hn₀, Nat.cast_mul]
      exact mul_le_mul hdj hr' (by positivity) (by positivity)
    · have hM' : (M : ℝ) ≤ 4 * m * d * h ^ (-(x * j)) := Nat.floor_le (by positivity)
      calc
        _ ≤ (M : ℝ) * r * h ^ (-x) := hs'
        _ ≤ (4 * m * d * h ^ (-(x * j))) * r * h ^ (-x) := by gcongr
        _ = 4 * m * (d * r : ℕ) * h ^ (-(x * (j.succ : ℝ))) := by
          rw [Nat.cast_succ, Nat.cast_mul, mul_add, mul_one, neg_add, Real.rpow_add hh₀]
          ring

private theorem shave_lookup_cost {s u m d : ℕ} {C h ρ γ x b : ℝ}
    (hh : 1 ≤ h) (hC : 0 < C) (hρ : 0 < ρ) (hb : 0 ≤ b)
    (hs : (s : ℝ) ≤ 4 * m * d * h ^ (-x)) (hu : (u : ℝ) ≤ h ^ b)
    (hcost : (4 * (2 : ℝ) ^ ρ * C) * (Real.log h) ^ 2 ≤ h ^ γ)
    (hgap : 2 * γ = x - b * ρ) :
    C * (Real.log h) ^ 2 * (2 : ℝ) ^ u * s * (1 + (u : ℝ)) ^ ρ ≤
      (d * 2 ^ u : ℕ) * ((m : ℝ) * h ^ (-γ)) := by
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hu' : (1 + (u : ℝ)) ^ ρ ≤ (2 : ℝ) ^ ρ * h ^ (b * ρ) := by
    rw [Real.rpow_mul hh₀.le, ← Real.mul_rpow (by norm_num) (by positivity)]
    apply Real.rpow_le_rpow (by positivity) _ hρ.le
    linarith [Real.one_le_rpow hh hb]
  calc
    _ ≤ C * (Real.log h) ^ 2 * (2 : ℝ) ^ u * (4 * m * d * h ^ (-x)) *
        ((2 : ℝ) ^ ρ * h ^ (b * ρ)) := by gcongr
    _ = (d * 2 ^ u : ℕ) * (m : ℝ) * h ^ (-x + b * ρ) *
        ((4 * (2 : ℝ) ^ ρ * C) * (Real.log h) ^ 2) := by
      rw [Real.rpow_add hh₀]; push_cast; ring
    _ ≤ (d * 2 ^ u : ℕ) * (m : ℝ) * h ^ (-x + b * ρ) * h ^ γ := by gcongr
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hh₀, show -x + b * ρ + γ = -γ by linarith, mul_assoc]

/-- Quantitative shaving compression theorem: chooses stage exponents and threshold uniformly in
the input tensor, reducing tensor-power compression to `ShavingStage` plus final lookup/descent. -/
private theorem exists_shave_compression {ρ η : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1) (hη : 0 < η) :
    ∃ γ δ β : ℝ, 0 < γ ∧ 0 < δ ∧ δ ≤ 1 / 10 ∧ 0 < β ∧ β ≤ 1 / 2 ∧
    ∀ α : ℝ, 0 < α → ∃ (a : ℝ) (J : ℕ), 0 < a ∧ a < α ∧ 0 < J ∧
      β + (1 + δ) * a * J ≤ 1 / 2 ∧
    ∀ κ : ℝ, 0 < κ → ∃ ξ : ℝ, 0 < ξ ∧ ∀ C : ℝ, 0 < C →
    ∀ᶠ n : ℕ in atTop, ∀ (m e : ℕ) (T : ℕ → ℕ → Prop) (R : ℕ → ℕ → ℕ → ℕ → Prop),
      n ≤ e → (m : ℝ) ≤ (n : ℝ) ^ (21 / 20 : ℝ) → T 1 m →
      (∃ s u : ℕ, R 0 1 s u ∧ s ≤ 4 * m ∧ u ≤ 3) →
      ShavingStage R n e J β δ a ξ →
      (∀ d s u : ℕ, 1 ≤ d → R J d s u →
        let h : ℝ := Nat.clog 2 n
        ∃ m' : ℕ, T (d * 2 ^ u) m' ∧
          (m' : ℝ) ≤ C * (Real.log h) ^ 2 * (2 : ℝ) ^ u * s * (1 + (u : ℝ)) ^ ρ) →
      ∃ d m' : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ (n : ℝ) ^ κ ∧ T d m' ∧
        let h : ℝ := Nat.clog 2 n
        (m' : ℝ) ≤ d * ((m : ℝ) * h ^ (-γ) + (e : ℝ) * h ^ η) := by
  let δ := (1 - ρ) / 10
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hd' : δ ≤ 1 / 10 := by dsimp [δ]; linarith
  let A := min 1 η / 8
  have hA : 0 < A := by unfold A; positivity
  have hA₁ : A ≤ 1 / 8 := by dsimp [A]; linarith [min_le_left 1 η]
  have hAη : 3 * A ≤ η := by dsimp [A]; linarith [min_le_right 1 η]
  let β := δ * A
  let b := β + (1 + δ) * A
  let x := (1 - δ) * A
  let γ := (x - b * ρ) / 2
  have hβ : 0 < β := mul_pos hd hA
  have hβb : β ≤ b := le_add_of_nonneg_right (by positivity)
  have hb : b ≤ 1 / 2 := by unfold b β; nlinarith
  have hgap : 2 * γ = x - b * ρ := by unfold γ; ring
  have hγ : 0 < γ := by
    have hw : 0 < 1 - δ - (1 + 2 * δ) * ρ := by
      have : δ * ρ ≤ δ := mul_le_of_le_one_right hd.le hρ'.le
      unfold δ at *
      linarith
    apply half_pos
    convert mul_pos hw hA using 1
    unfold x b β
    ring
  refine ⟨γ, δ, β, hγ, hd, hd', hβ, hβb.trans hb, fun α hα => ?_⟩
  obtain ⟨J, hJ⟩ := exists_nat_gt (A / α)
  have hJ₀ : 0 < (J : ℝ) := lt_trans (by positivity) hJ
  have hJ₁ : 1 ≤ J := Nat.cast_pos.mp hJ₀
  let a := A / J
  have ha : 0 < a := div_pos hA hJ₀
  have ha' : a < α := (div_lt_iff₀ hJ₀).2 (by linarith [(div_lt_iff₀ hα).1 hJ])
  have haA : a ≤ A := div_le_self hA.le (by exact_mod_cast hJ₁)
  have hAJ : a * J = A := div_mul_cancel₀ _ hJ₀.ne'
  have hxJ : (1 - δ) * a * J = x := by rw [mul_assoc, hAJ]
  have hbJ : β + (1 + δ) * a * J = b := by rw [mul_assoc, hAJ]
  have hroom : 2 * a + (1 - δ) * a * J ≤ η := by rw [hxJ]; unfold x; nlinarith
  refine ⟨a, J, ha, ha', hJ₁, hbJ.trans_le hb, fun κ hκ => ?_⟩
  let ξ := min (κ / 2) (1 / 40) / J
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hξJ : ξ * J = min (κ / 2) (1 / 40) := div_mul_cancel₀ _ hJ₀.ne'
  refine ⟨ξ, hξ, fun C hC => ?_⟩
  have ht : Tendsto (fun n : ℕ => (Nat.clog 2 n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (Nat.tendsto_clog_atTop one_lt_two)
  have hfour : ∀ᶠ n : ℕ in atTop, 4 ≤ (n : ℝ) ^ (1 / 40 : ℝ) :=
    ((tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 4
  have hlog : ∀ᶠ h : ℝ in atTop, (4 * (2 : ℝ) ^ ρ * C) * (Real.log h) ^ 2 ≤ h ^ γ := by
    simpa only [Real.rpow_two] using
      Real.eventually_mul_log_rpow_le_rpow (4 * (2 : ℝ) ^ ρ * C) 2 hγ
  filter_upwards [eventually_ge_atTop 1, ht.eventually_ge_atTop 1, hfour,
    ((tendsto_rpow_atTop hβ).comp ht).eventually_ge_atTop 3,
    two_pow_le_rpow_of_le_sqrt_clog (half_pos hκ), ht.eventually hlog]
    with n hn hh hf hthree hbatch hcost m e T R hne hm hT hinit hstage hfinish
  let h : ℝ := Nat.clog 2 n
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases he : (m : ℝ) ≤ e * h ^ η
  · refine ⟨1, m, le_rfl, by simpa using Real.one_le_rpow hn₁ hκ.le, hT, ?_⟩
    simp only [Nat.cast_one, one_mul]
    exact he.trans (le_add_of_nonneg_left (by positivity))
  obtain ⟨d, s, u, hd₁, hdξ, hR, hs, hu⟩ :=
    exists_shave_stages ha (by linarith) hξ hroom (hξJ.trans_le (min_le_right _ _))
      hn hne hf hm hinit hstage hh hthree (le_of_not_ge he)
  rw [hxJ] at hs
  rw [hbJ] at hu
  have hdκ := hdξ.trans
    (Real.rpow_le_rpow_of_exponent_le hn₁ (hξJ.trans_le (min_le_left _ _)))
  have huκ := hbatch u (hu.trans (Real.rpow_le_rpow_of_exponent_le hh hb))
  obtain ⟨m', hT', hm'⟩ := hfinish d s u hd₁ hR
  refine ⟨d * 2 ^ u, m', Nat.mul_pos hd₁ (by positivity), ?_, hT', ?_⟩
  · push_cast
    calc
      _ ≤ (n : ℝ) ^ (κ / 2) * (n : ℝ) ^ (κ / 2) :=
        mul_le_mul hdκ huκ (by positivity) (by positivity)
      _ = _ := by rw [← Real.rpow_add (by positivity), add_halves]
  · exact (hm'.trans (shave_lookup_cost hh hC hρ (hβ.le.trans hβb) hs hu hcost hgap)).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))

end ShavingIteration

section CompressionBridge

/-- View any bounded-arity, dictionary-bounded network on `J` as a `d = 1` labeled power. -/
private theorem HasLabeledPower.of_finOne {K : Type} [CommSemiring K] {J V E : Type} [Finite J]
    [Fintype V] [Fintype E] [DecidableEq E] {f : (J → Bool) → K} {B u : ℕ}
    (N : OpenBitNetwork K J V E) (hAr : N.ArityLE u) (hDict : N.HasDictionaryBound B)
    (hCon : ∀ z, N.contraction z = f z) : HasLabeledPower f 1 B N.incidenceCost u := by
  let e : Fin 1 × J ≃ J := (Equiv.prodCongr finOneEquiv (Equiv.refl J)).trans (Equiv.punitProd J)
  refine ⟨V, E, inferInstance, inferInstance, inferInstance, N.relabelExterior e,
    ArityLE.relabelExterior N e hAr, hDict.relabelExterior e, N.incidenceCost_relabelExterior e,
    fun z => ?_⟩
  rw [contraction_relabelExterior, hCon, Fin.prod_univ_one]
  exact congrArg f (funext fun a => congrArg z (Prod.ext (Subsingleton.elim _ _) rfl))

private theorem finish_lookup_and_descent {F K : Type} [Field F] [Field K] [Algebra F K]
    [Module.Finite F K] {I : Type} [Finite I] (f : (I → Bool) → F)
    {A C H p : ℝ}
    (hLookup : ∀ {J W G : Type} [Finite J] [Fintype W] [Fintype G] [DecidableEq G] {u : ℕ}
      (N : OpenBitNetwork K J W G), N.ArityLE u →
      ∃ (W' G' : Type) (_ : Fintype W') (_ : Fintype G') (_ : DecidableEq G')
        (M : OpenBitNetwork K (Fin (2 ^ u) × J) W' G'), M.Trivalent ∧
        (M.volume : ℝ) ≤ A * (2 : ℝ) ^ u * (N.incidenceCost : ℝ) * (1 + (u : ℝ)) ^ (p - 1) ∧
        ∀ x, M.contraction x = ∏ i : Fin (2 ^ u), N.contraction (fun a => x (i, a)))
    (hD : (Module.finrank F K : ℝ) ≤ C * Real.log H)
    {d B s u : ℕ} (hR : HasLabeledPower (fun x => algebraMap F K (f x)) d B s u) :
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : DecidableEq E')
      (M : OpenBitNetwork F (Fin (d * 2 ^ u) × I) V' E'), M.Trivalent ∧
      (∀ x, M.contraction x = ∏ i : Fin (d * 2 ^ u), f (fun a => x (i, a))) ∧
      (M.size : ℝ) ≤ 448 * A * C ^ 2 * (Real.log H) ^ 2 * (2 : ℝ) ^ u * s *
        (1 + (u : ℝ)) ^ (p - 1) := by
  obtain ⟨V, E, _, _, _, N, hAr, _, rfl, hCon⟩ := hR
  obtain ⟨W, G, _, _, _, P, hP, hPv, hPc⟩ := hLookup N hAr
  let eIdx : Fin (d * 2 ^ u) ≃ Fin (2 ^ u) × Fin d :=
    finProdFinEquiv.symm.trans (Equiv.prodComm (Fin d) (Fin (2 ^ u)))
  let e : Fin (d * 2 ^ u) × I ≃ Fin (2 ^ u) × (Fin d × I) :=
    (Equiv.prodCongr eIdx (Equiv.refl I)).trans (Equiv.prodAssoc _ _ _)
  obtain ⟨P', hP', _, hP'c⟩ := P.exists_reindex hP e
  have hP'val (x : Fin (d * 2 ^ u) × I → Bool) :
      P'.contraction x = algebraMap F K (∏ i : Fin (d * 2 ^ u), f (fun a => x (i, a))) := by
    rw [hP'c, hPc]
    simp_rw [hCon]
    rw [map_prod, ← Fintype.prod_prod_type', ← eIdx.prod_comp]
    refine Finset.prod_congr rfl fun i _ =>
      congrArg (fun b => algebraMap F K (f b)) (funext fun a => congrArg x (by simp [e]))
  obtain ⟨V', E', _, _, _, M, hM, hMv, hMc⟩ := exists_field_descent_of_algebraMap P' hP'
    (fun x => ∏ i : Fin (d * 2 ^ u), f (fun a => x (i, a))) hP'val
  refine ⟨V', E', inferInstance, inferInstance, inferInstance, M, hM, hMc, ?_⟩
  have hMsize : (M.size : ℝ) ≤ 448 * (Module.finrank F K : ℝ) ^ 2 * (P.volume : ℝ) := by
    have hcardW : Nat.card W ≤ P.volume := by simp only [volume]; omega
    exact_mod_cast M.size_le_volume.trans (hMv.trans (Nat.mul_le_mul_left _ hcardW))
  have hDsq : (Module.finrank F K : ℝ) ^ 2 ≤ (C * Real.log H) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hD 2
  calc
    (M.size : ℝ) ≤ 448 * (Module.finrank F K : ℝ) ^ 2 * (P.volume : ℝ) := hMsize
    _ ≤ 448 * (C * Real.log H) ^ 2 *
        (A * (2 : ℝ) ^ u * (N.incidenceCost : ℝ) * (1 + (u : ℝ)) ^ (p - 1)) := by gcongr
    _ = 448 * A * C ^ 2 * (Real.log H) ^ 2 * (2 : ℝ) ^ u * (N.incidenceCost : ℝ) *
        (1 + (u : ℝ)) ^ (p - 1) := by ring

/-- Conditional tensor-power compression step for `#9127`: combines `exists_shave_compression`,
`exists_network_power_of_sorter` (Lemma 16.2), and `exists_field_descent_of_algebraMap`
(Lemma 27.1) to derive `HasTensorPowerCompression F` from `HasSortingGraph F p` (`1 < p < 2`) and
`HasArityReduction F` (both premises remain open in `#9127`). -/
public theorem hasTensorPowerCompression_of_arityReduction (F : Type) [Field F] {p : ℝ}
    (hp : 1 < p) (hp' : p < 2) (hsort : HasSortingGraph F p) (hred : HasArityReduction F) :
    HasTensorPowerCompression F := by
  obtain ⟨A, hA, hLookup⟩ := exists_network_power_of_sorter hp.le hsort
  intro η hη
  obtain ⟨γ, δ, β, hγ, hδ, hδ', hβ, hβ', hshave⟩ :=
    exists_shave_compression (by linarith : 0 < p - 1) (by linarith) hη
  obtain ⟨α, hα, hstep⟩ := hred δ β hδ hδ' hβ hβ'
  obtain ⟨a, J, ha, ha', hJ, hmax, hshave⟩ := hshave α hα
  refine ⟨γ, hγ, fun κ hκ => ?_⟩
  obtain ⟨ξ, hξ, hshave⟩ := hshave κ hκ
  obtain ⟨C, hC, hredn⟩ := hstep a J ha ha' hJ hmax ξ hξ
  filter_upwards [hredn, hshave (448 * A * C ^ 2) (by positivity)] with n hn hsh
  intro I V E _ _ _ _ N hN hlo hhi
  obtain ⟨K, _, _, _, B, hD, hsteps⟩ := hn
  let T (d m' : ℕ) : Prop :=
    ∃ (V' E' : Type) (_ : Fintype V') (_ : Fintype E') (_ : DecidableEq E')
      (M : OpenBitNetwork F (Fin d × I) V' E'), M.Trivalent ∧
      (∀ x, M.contraction x = ∏ i : Fin d, N.contraction (fun a => x (i, a))) ∧ M.size = m'
  let R (j d s u : ℕ) : Prop :=
    HasLabeledPower (fun x => algebraMap F K (N.contraction x)) d (B j) s u
  have hT1 : T 1 N.size := by
    let e : Fin 1 × I ≃ I := (Equiv.prodCongr finOneEquiv (Equiv.refl I)).trans (Equiv.punitProd I)
    refine ⟨V, E, inferInstance, inferInstance, inferInstance, N.relabelExterior e,
      hN.relabelExterior e, fun x => by
        simp only [contraction_relabelExterior, Fin.prod_univ_one]; congr 1, by simp [size]⟩
  have hinit : ∃ s u : ℕ, R 0 1 s u ∧ s ≤ 4 * N.size ∧ u ≤ 3 :=
    ⟨N.incidenceCost, 3,
      HasLabeledPower.of_finOne (N.map (algebraMap F K)) (hN.map _).arityLE
        ((hN.map _).hasDictionaryBound (B 0)) (N.contraction_map _),
      hN.incidenceCost_le_four_mul_size, le_rfl⟩
  have hstage : ShavingStage R n (Nat.card I) J β δ a ξ := by
    intro j d s u M hj _ hR hu hs hnM hM hcard
    obtain ⟨W, G, _, _, _, P, hAr, hDict, rfl, hCon⟩ := hR
    have hcard' : (Nat.card (Fin d × I) : ℝ) ≤ M * (Nat.clog 2 n : ℝ) ^ (-(2 * a)) := by
      simpa only [Nat.card_prod, Nat.card_fin, Nat.cast_mul] using hcard
    obtain ⟨r, s', u', hr, hr', hR', hs', hu'⟩ := hsteps j hj (Fin d × I) _ P.incidenceCost u M
      (HasLabeledPower.of_finOne P hAr hDict hCon) hu hs hnM hM hcard'
    refine ⟨r, s', u', hr, hr', hR'.join, hs', ?_⟩
    rwa [show β + (1 + δ) * a * (j + 1) = (β + (1 + δ) * a * j) + (1 + δ) * a by ring]
  have hfinish : ∀ d s u : ℕ, 1 ≤ d → R J d s u →
      let h : ℝ := Nat.clog 2 n
      ∃ m' : ℕ, T (d * 2 ^ u) m' ∧
        (m' : ℝ) ≤ (448 * A * C ^ 2) * (Real.log h) ^ 2 * (2 : ℝ) ^ u * s *
          (1 + (u : ℝ)) ^ (p - 1) := by
    intro d s u _ hR
    obtain ⟨V', E', _, _, _, M, hM, hMc, hMs⟩ :=
      finish_lookup_and_descent N.contraction (hLookup K (algebraMap F K)) hD hR
    exact ⟨M.size, ⟨V', E', inferInstance, inferInstance, inferInstance, M, hM, hMc, rfl⟩, hMs⟩
  obtain ⟨d, m', hd, hdκ, ⟨V', E', _, _, _, M, hM, hMc, rfl⟩, hcost⟩ :=
    hsh N.size (Nat.card I) T R hlo hhi hT1 hinit hstage hfinish
  exact ⟨d, hd, hdκ, V', E', inferInstance, inferInstance, inferInstance, M, hM, hMc, hcost⟩

/-- Conditional reduction step for `9 / 4 ≤ omega F` (`#9127`): reduces the matrix-multiplication
exponent lower bound to sorting graphs below quadratic log-degree (`1 < p < 2`) and finite-stage
arity reduction under `omega F < 9 / 4`, together with `TaggedPermutationHard F` (all three
premises remain open in `#9127` / `#8448`). -/
public theorem nine_quarters_le_omega_of_sorting_and_arityReduction (F : Type) [Field F]
    (hsort : Arithmetic.MatrixMultiplication.omega F < 9 / 4 →
      ∃ p : ℝ, 1 < p ∧ p < 2 ∧ HasSortingGraph F p)
    (hred : Arithmetic.MatrixMultiplication.omega F < 9 / 4 → HasArityReduction F)
    (hhard : ElementDistinctness.TaggedPermutationHard F) :
    9 / 4 ≤ Arithmetic.MatrixMultiplication.omega F :=
  Arithmetic.MatrixMultiplication.nine_quarters_le_omega_of_network_bounds F
    (fun hω => by
      obtain ⟨p, hp, hp', hs⟩ := hsort hω
      exact hasTensorPowerCompression_of_arityReduction F hp hp' hs (hred hω))
    (ElementDistinctness.exists_batchVolume_lower_of_taggedPermutation_lower hhard)

end CompressionBridge

end Cslib.Circuits.Frontier.OpenBitNetwork
