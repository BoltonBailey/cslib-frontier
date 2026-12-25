/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FuzzyVOLEPSI.Soundness

import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Subsingleton
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Probability.Uniform
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.NormNum.Prime

/-!
# Fuzzy PSI from VOLE: the sender's decoded query table

**This is not receiver privacy, and full-view receiver privacy is false for `execDist` under
`vandermondeOKVS`.** In the cell-tagged VOLE-OPRF fuzzy matching construction
`Cslib.Crypto.Protocols.FuzzyVOLEPSI.execDist` (after [vanBaarsenPu2025]), the sender receives the
second-layer stores `Q_{k, j}` of every receiver query. This module proves only a decoded-table
uniformity bound for a single non-matching query `k`: when the sender's points lie in distinct grid
cells (`Function.Injective (fun a ↦ gridCell δ (X a))`, in particular under `IsSeparated δ X` via
`gridCell_injective_of_separated`) and no sender point is a cell-aligned match for query `k`
(`∀ a, (a, k) ∉ cellMatches δ X Y G`), the sender's Round-1 state `(e.storeP, fun j ↦ (e.vole
j).senderView)` paired with its table of decodings of `Q_{k, j}` at its own OPRF keys
(`senderQueryView`) is close to the same Round-1 state paired with an independent uniform table, in
the ideal-VOLE hybrid with a polynomial second layer.

The sender's full view also contains the raw stores `Q_{k, j}` themselves. Simulating that full
view is **not open**, it is **impossible** for `execDist` under `vandermondeOKVS` without an outer
hash `H₂` and per-key share masking:
1. `receiverOPRFKeys` uses the unhashed affine-linear `VOLE.PSI.senderOPRF` core (omitting `H₂`,
   compare `CslibFrontier.Crypto.Protocols.VOLE.PSI.Hashed`), making receiver keys affine-linear
   in `Δ_j` (`VOLE.PSI.delta_eq_of_senderOPRF`, witnessed in `Basic.lean`).
2. `queryDist` encodes the unmasked constant share `s_j` at all `2 * δ + 1` window keys into a
   degree-`< mQ` polynomial `Q_{k, j}`.

As formally witnessed below over `ZMod 29` (at `mQ = 6`, satisfying `2 * δ + 1 + nX = 5 ≤ mQ`), a
deterministic distinguisher inspecting only `(e.storeP 0, (e.vole 0).v, e.storeQ 0 0)` separates
two non-matching single-query inputs `Y₁` and `Y₂` (both satisfying every hypothesis of
`dist_senderQueryView_uniform_le`) with advantage at least `14 / 29` (informal remark, not
formalized here: over `ZMod p`, the analogous distinguisher has advantage `≥ 1 - 15 / p → 1` as
`p → ∞` while recovering `Δ_0`, and also separates `Y₁` and `Y₂` at `mQ = 5`). Informally (not
formalized here), even with an ideal outer hash `H₂`, encoding a constant `s_j` into a
degree-`< mQ` polynomial still leaks per-coordinate hits through the polynomial's factorization.

The positive argument conditions on a round-1 sample without OPRF-key collisions. Then in every
coordinate at most one sender point (the unique one in cell `G k`, if any) hits a receiver key, and
the other decodings are jointly uniform by joint slack
(`Cslib.Crypto.OKVS.vandermondeOKVS_rowsOutsideSpan`). Some coordinate has no hit at all, because
no sender point in cell `G k` lies within `δ` of `Y k`, so the additive shares hide the hit
coordinates' values.

These are original analyses of a construction after [vanBaarsenPu2025], not statements of the
paper's theorems.

## Scope

Tracked under `#14000`:

* **Not receiver privacy (full-view receiver privacy is false for `execDist` + `vandermondeOKVS`):**
  `dist_senderQueryView_uniform_le` bounds only the sender's Round-1 state paired with its decoded
  table `senderQueryView` at its own OPRF keys, excluding the raw second-layer stores `e.storeQ`.
  Simulating the sender's full view `(e.storeP, fun j ↦ (e.vole j).senderView, e.storeQ)` is false
  for this model (as witnessed over `ZMod 29` below); full receiver privacy requires a separate
  variant with an outer hash `H₂` and per-key share masking.
* **Single non-matching query:** `dist_senderQueryView_uniform_le` covers a single non-matching
  query `k` (not joint across queries `k : Fin nY` or matching queries).
* **Unhashed linear VOLE-OPRF core, unmasked constant shares, ideal-VOLE hybrid, and polynomial
  second layer:** `execDist` draws correlations from `voleIdealDist`, calls
  `VOLE.PSI.receiverOPRF` / `senderOPRF` without an outer hash `H₂`, encodes the constant share
  `s_j` across the `2 * δ + 1` window keys, and specializes `O_Q` to `vandermondeOKVS F mQ` with
  `2 * δ + 1 + nX ≤ mQ` slots.

## Main definitions

* `Cslib.Crypto.Protocols.FuzzyVOLEPSI.senderQueryView`: the sender's decoded table of a query.

## Main results

* `dist_senderQueryView_uniform_le`: jointly with the sender's Round-1 state, the decoded table of
  a single non-matching query `k` is within
  `d * ((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1)) / |F|` of an independent uniform
  table.

## References

* [A. van Baarsen, S. Pu, *Fuzzy Private Set Intersection from VOLE*][vanBaarsenPu2025]
* [P. Rindal, P. Schoppmann, *VOLE-PSI: Fast OPRF and Circuit-PSI from
  Vector-OLE*][RindalSchoppmann2021]
-/

public section

open Matrix Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Crypto.Protocols.VOLE.PSI
  Cslib.Crypto.Protocols.StructureAwarePSI Cslib.Probability
open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Protocols.FuzzyVOLEPSI

/-- The sender's decoded table of query `k`: its decoding of `Q_{k, j}` at its own OPRF key of
every point `X a`. This is only part of the sender's view, which also contains the stores. -/
@[expose] def senderQueryView {R : Type} [CommRing R] {d mP mQ nX nY : ℕ}
    (O_P : LinearOKVS (CellKey d) R mP) (O_Q : LinearOKVS R R mQ) (δ : ℕ)
    (e : FuzzyVOLEExec R d mP mQ nY) (X : Fin nX → Fin d → ℤ) (k : Fin nY) :
    Fin d → Fin nX → R :=
  fun j a ↦ O_Q.decode (e.storeQ k j) (senderOPRFKey O_P δ (e.vole j) (X a) j)

section QueryView

variable {F : Type} [Field F] [Fintype F] {d mP mQ nX nY : ℕ}

/-- Encoding a uniform constant at distinct keys `r` of the polynomial OKVS and decoding at
distinct keys `xs`, at most one of which is among the `r`, gives jointly uniform decodings. -/
private theorem bind_encodeDist_const_decode_eq_uniform {N : ℕ} {r : Fin N → F}
    (hr : Function.Injective r) {xs : Fin nX → F} (hxs : Function.Injective xs)
    (hsub : ∀ a b i i', xs a = r i → xs b = r i' → a = b) (hm : N + nX ≤ mQ) :
    (PMF.uniformOfFintype F).bind (fun t ↦
      (encodeDist ((vandermondeOKVS F mQ).rowMatrix r)
        (rightInvOrZero ((vandermondeOKVS F mQ).rowMatrix r)) fun _ ↦ t).map
          fun Q a ↦ (vandermondeOKVS F mQ).decode Q (xs a)) =
      PMF.uniformOfFintype (Fin nX → F) := by
  by_cases hhit : ∃ a i, xs a = r i
  · obtain ⟨a₀, i₀, h₀⟩ := hhit
    exact bind_encodeDist_const_decode_pi_eq_uniform _ r
      (mul_rightInvOrZero (vandermondeOKVS_exists_rightInv hr (by omega))) h₀
      (vandermondeOKVS_rowsOutsideSpan ((Nat.add_le_add_left (Fintype.card_subtype_le _) N).trans
        (by simpa using hm)) (fun a b h ↦ Subtype.ext (hxs h))
        fun a ⟨i, hi⟩ ↦ a.property (hsub _ _ _ _ hi.symm h₀))
  · drop_uniform with t
    exact encodeDist_decode_pi_eq_uniform _ r _ _ (vandermondeOKVS_rowsOutsideSpan
      (by simpa using hm) hxs fun a ⟨i, hi⟩ ↦ hhit ⟨a, i, hi.symm⟩)

/-- If coordinate `jStar` of the shares does not matter, sharing behaves like independent uniform
values in every coordinate. -/
private theorem bind_sampleAdditiveShares_pi [NeZero d] {β : Fin d → Type} [∀ j, Finite (β j)]
    (target : F) (K : ∀ j, F → PMF (β j)) (jStar : Fin d) (hK : ∀ t t', K jStar t = K jStar t') :
    (ProbComp.eval (ProbComp.sampleAdditiveShares d target)).bind
        (fun s ↦ PMF.pi fun j ↦ K j (s j)) =
      PMF.pi fun j ↦ (PMF.uniformOfFintype F).bind (K j) := by
  classical
  let e : ((Finset.univ.erase jStar) → F) × F ≃ (Fin d → F) :=
    { toFun := fun p ↦ ProbComp.completeSharesErase jStar p.2 p.1
      invFun := fun s ↦ ((Finset.univ.erase jStar).restrict s, ∑ j, s j)
      left_inv := fun p ↦ Prod.ext (by simp) (by simp)
      right_inv := fun s ↦ ProbComp.completeSharesErase_restrict_erase jStar rfl }
  have hT (sub : (Finset.univ.erase jStar) → F) (t : F) :
      (PMF.pi fun j ↦ K j (ProbComp.completeSharesErase jStar target sub j)) =
        PMF.pi fun j ↦ K j (e (sub, t) j) := by
    congr 1
    funext j
    by_cases hj : j = jStar
    · subst hj
      exact hK _ _
    · simp [e, ProbComp.completeSharesErase, hj]
  have h1 : (fun sub ↦ PMF.pi fun j ↦ K j (ProbComp.completeSharesErase jStar target sub j)) =
      fun sub ↦ (PMF.uniformOfFintype F).bind fun t ↦ PMF.pi fun j ↦ K j (e (sub, t) j) :=
    funext fun sub ↦ by simp only [← hT sub, PMF.bind_const]
  rw [ProbComp.eval_sampleAdditiveShares_eq_map_completeSharesErase jStar, PMF.bind_map,
    Function.comp_def, h1, PMF.pi_bind, PMF.pi_uniformOfFintype]
  relabel_uniform e

variable {O_P : LinearOKVS (CellKey d) F mP} {H : CellKey d → F} {δ : ℕ}
  {X : Fin nX → Fin d → ℤ} {Y G : Fin nY → Fin d → ℤ} {targets : Fin nY → F}

/-- The single-coordinate collision-free event for query `(y, g)` at coordinate `j`: the
receiver's keys are distinct, the sender's keys are distinct, and a sender key equals a receiver
key only when the underlying cell keys are equal. -/
private def GoodCoord (O_P : LinearOKVS (CellKey d) F mP) (H : CellKey d → F) (δ : ℕ)
    (X : Fin nX → Fin d → ℤ) (y g : Fin d → ℤ) (j : Fin d)
    (P : Fin mP → F) (c : VOLECorrelation F mP) : Prop :=
  Function.Injective (receiverOPRFKeys O_P H δ c P g (y j)) ∧
  Function.Injective (fun a ↦ senderOPRFKey O_P δ c (X a) j) ∧
  ∀ a i, receiverOPRFKeys O_P H δ c P g (y j) i = senderOPRFKey O_P δ c (X a) j →
    cellKey δ (X a) j = ⟨g, coordWindow δ (y j) i⟩

/-- If the sender's points lie in distinct grid cells and none in cell `g` lies within `δ` of `y`,
some coordinate has no sender cell key among the receiver's window keys. -/
private theorem exists_coord_no_hit [NeZero d] {y g : Fin d → ℤ}
    (hinj : Function.Injective fun a ↦ gridCell δ (X a))
    (hno : ∀ a, gridCell δ (X a) = g → δ < distLinf (X a) y) :
    ∃ j, ∀ a i, cellKey δ (X a) j ≠ ⟨g, coordWindow δ (y j) i⟩ := by
  by_cases hcell : ∃ a₀, gridCell δ (X a₀) = g
  · obtain ⟨a₀, ha₀⟩ := hcell
    obtain ⟨j, hj⟩ := not_forall.1 (mt distLinf_le_iff.2 (not_le.2 (hno a₀ ha₀)))
    refine ⟨j, fun a i hi ↦ ?_⟩
    obtain rfl : a = a₀ := hinj ((congrArg CellKey.cell hi).trans ha₀.symm)
    exact hj ((exists_coordWindow_eq_iff δ (y j) (X a j)).1 ⟨i, (congrArg CellKey.coord hi).symm⟩)
  · exact ⟨0, fun a _ hi ↦ hcell ⟨a, congrArg CellKey.cell hi⟩⟩

/-- On a collision-free round-1 sample, round 2 makes the sender's decoded table exactly
uniform. -/
private theorem queryDist_map_view_eq_uniform [NeZero d] (hm : 2 * δ + 1 + nX ≤ mQ)
    (hinj : Function.Injective fun a ↦ gridCell δ (X a)) {y g : Fin d → ℤ}
    (hno : ∀ a, gridCell δ (X a) = g → δ < distLinf (X a) y) (target : F)
    {pc : (Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)}
    (hgood : ∀ j, GoodCoord O_P H δ X y g j (pc.1 j) (pc.2 j)) :
    (queryDist O_P H (vandermondeOKVS F mQ) δ y g target pc.1 pc.2).map (fun sq j a ↦
        (vandermondeOKVS F mQ).decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j)) =
      PMF.uniformOfFintype (Fin d → Fin nX → F) := by
  set O := vandermondeOKVS F mQ
  let K (j : Fin d) (t : F) : PMF (Fin nX → F) :=
    (encodeDist (O.rowMatrix (receiverOPRFKeys O_P H δ (pc.2 j) (pc.1 j) g (y j)))
      (rightInvOrZero (O.rowMatrix (receiverOPRFKeys O_P H δ (pc.2 j) (pc.1 j) g (y j))))
      fun _ ↦ t).map fun Q a ↦ O.decode Q (senderOPRFKey O_P δ (pc.2 j) (X a) j)
  have hq : (queryDist O_P H O δ y g target pc.1 pc.2).map (fun sq j a ↦
      O.decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j)) =
      (ProbComp.eval (ProbComp.sampleAdditiveShares d target)).bind fun s ↦
        PMF.pi fun j ↦ K j (s j) := by
    rw [queryDist, PMF.map_bind]
    refine congrArg _ (funext fun s ↦ ?_)
    rw [PMF.map_comp, PMF.pi_map]
    rfl
  obtain ⟨jStar, hjStar⟩ := exists_coord_no_hit (g := g) hinj hno
  obtain ⟨_, hxsStar, hcrossStar⟩ := hgood jStar
  have hmiss (t : F) : K jStar t = PMF.uniformOfFintype (Fin nX → F) :=
    encodeDist_decode_pi_eq_uniform O _ _ _ (vandermondeOKVS_rowsOutsideSpan
      (by simpa using hm) hxsStar fun a ⟨i, hi⟩ ↦ hjStar a i (hcrossStar a i hi))
  rw [hq, bind_sampleAdditiveShares_pi target K jStar fun t t' ↦ (hmiss t).trans (hmiss t').symm]
  refine (congrArg PMF.pi (funext fun j ↦ ?_)).trans PMF.pi_uniformOfFintype
  obtain ⟨hr, hxs, hcross⟩ := hgood j
  refine bind_encodeDist_const_decode_eq_uniform hr hxs (fun a b i i' ha hb ↦ ?_) hm
  exact hinj ((congrArg CellKey.cell (hcross a i ha.symm)).trans
    (congrArg CellKey.cell (hcross b i' hb.symm)).symm)

/-- Over `voleIdealDist`, the receiver's `2 * δ + 1` window OPRF keys fail to be distinct with
probability at most `(2 * δ + 1).choose 2 / |F|` under `ActiveRowsInjective`. -/
private theorem voleIdealDist_not_injective_receiverOPRFKeys_le
    (hOP : ActiveRowsInjective O_P δ X Y G) (k : Fin nY) (j : Fin d) (P : Fin mP → F) :
    (voleIdealDist F mP).toOuterMeasure
        {c | ¬ Function.Injective (receiverOPRFKeys O_P H δ c P (G k) (Y k j))} ≤
      ((2 * δ + 1).choose 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ := by
  have hrow : Function.Injective fun i : Fin (2 * δ + 1) ↦
      O_P.row ⟨G k, coordWindow δ (Y k j) i⟩ := fun i i' h ↦ Fin.ext (by
    have hc := congrArg CellKey.coord (hOP j (Or.inr ⟨(k, i), rfl⟩) (Or.inr ⟨(k, i'), rfl⟩) h)
    simp only [coordWindow] at hc
    omega)
  exact ((voleIdealDist F mP).toOuterMeasure.mono fun c hc ↦ by
      simpa [Function.not_injective_iff, and_comm] using hc).trans
    ((PMF.toOuterMeasure_exists_pair_le _ Finset.univ (fun c i i' ↦ receiverOPRFKeys O_P H δ c P
      (G k) (Y k j) i = receiverOPRFKeys O_P H δ c P (G k) (Y k j) i') (fun _ _ _ h ↦ h.symm)
      fun i _ i' _ hne ↦ (voleIdealDist_senderOPRF_eq_senderOPRF_prob O_P H
        (hrow.ne hne)).le).trans_eq (by simp))

/-- Over round 1, coordinate `j` has an OPRF-key collision for query `k` with probability at most
`((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1)) / |F|`. -/
private theorem round1_not_goodCoord_le (hinj : Function.Injective fun a ↦ gridCell δ (X a))
    (hOP : ActiveRowsInjective O_P δ X Y G) (k : Fin nY) (j : Fin d) :
    (round1Dist O_P H δ X).toOuterMeasure
        {pc | ¬ GoodCoord O_P H δ X (Y k) (G k) j (pc.1 j) (pc.2 j)} ≤
      (((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1) : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  refine toOuterMeasure_round1Dist_le j
    (E := fun P c ↦ ¬ GoodCoord O_P H δ X (Y k) (G k) j P c) fun P ↦ ?_
  set S := Set.range (senderCellKeys δ X j) ∪
    Set.range fun p : Fin nY × Fin (2 * δ + 1) ↦ ⟨G p.1, coordWindow δ (Y p.1 j) p.2⟩
  have hkey {k₁ k₂} (h₁ : k₁ ∈ S) (h₂ : k₂ ∈ S) (hne : k₁ ≠ k₂) : O_P.row k₁ ≠ O_P.row k₂ :=
    fun heq ↦ hne (hOP j h₁ h₂ heq)
  let r (c : VOLECorrelation F mP) := receiverOPRFKeys O_P H δ c P (G k) (Y k j)
  let xs (c : VOLECorrelation F mP) (a : Fin nX) := senderOPRFKey O_P δ c (X a) j
  let E₁ := {c | ¬ Function.Injective (r c)}
  let E₂ := {c | ∃ a ∈ Finset.univ, ∃ b ∈ Finset.univ, a ≠ b ∧ xs c a = xs c b}
  let E₃ := ⋃ p : Fin nX × Fin (2 * δ + 1),
    {c | cellKey δ (X p.1) j ≠ ⟨G k, coordWindow δ (Y k j) p.2⟩ ∧ r c p.2 = xs c p.1}
  have hsub : {c | ¬ GoodCoord O_P H δ X (Y k) (G k) j P c} ⊆ E₁ ∪ E₂ ∪ E₃ := fun c hc ↦ by
    simp only [GoodCoord, Set.mem_ofPred_eq, not_and_or, Function.not_injective_iff,
      not_forall, exists_prop] at hc
    rcases hc with ⟨i, i', h, hne⟩ | ⟨a, b, h, hne⟩ | ⟨a, i, h, hne⟩
    · exact Or.inl (Or.inl fun hinj' ↦ hne (hinj' h))
    · exact Or.inl (Or.inr ⟨a, Finset.mem_univ _, b, Finset.mem_univ _, hne, h⟩)
    · exact Or.inr (Set.mem_iUnion.2 ⟨(a, i), hne, h⟩)
  have h₂ : (voleIdealDist F mP).toOuterMeasure E₂ ≤
      (nX.choose 2 : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ :=
    (PMF.toOuterMeasure_exists_pair_le _ Finset.univ (fun c a b ↦ xs c a = xs c b)
      (fun _ _ _ h ↦ h.symm) fun a _ b _ hne ↦ (voleIdealDist_receiverOPRF_eq_receiverOPRF_prob
        O_P (hkey (Or.inl ⟨a, rfl⟩) (Or.inl ⟨b, rfl⟩) fun h ↦
          hne (hinj (congrArg CellKey.cell h)))).le).trans_eq (by simp)
  have h₃ : (voleIdealDist F mP).toOuterMeasure E₃ ≤
      ((nX * (2 * δ + 1) : ℕ) : ℝ≥0∞) * (Fintype.card F : ℝ≥0∞)⁻¹ :=
    (MeasureTheory.measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦
      (Fintype.card F : ℝ≥0∞)⁻¹) fun p _ ↦ by
      by_cases hk : cellKey δ (X p.1) j = ⟨G k, coordWindow δ (Y k j) p.2⟩
      · simp [hk]
      exact ((voleIdealDist F mP).toOuterMeasure.mono fun _ ↦ And.right).trans_eq
        (voleIdealDist_senderOPRF_eq_receiverOPRF_prob O_P H (Or.inr (hkey (Or.inr ⟨(k, p.2), rfl⟩)
          (Or.inl ⟨p.1, rfl⟩) (Ne.symm hk))))).trans_eq (by simp))
  refine ((voleIdealDist F mP).toOuterMeasure.mono hsub).trans ((MeasureTheory.measure_union_le
    _ _).trans (((add_le_add_left (MeasureTheory.measure_union_le _ _) _).trans
      (add_le_add (add_le_add (voleIdealDist_not_injective_receiverOPRFKeys_le (H := H) hOP k j P)
        h₂) h₃)).trans_eq (by simp only [div_eq_mul_inv, Nat.cast_add, add_mul])))

/-- **Not receiver privacy.** In the ideal-VOLE hybrid with the unhashed linear VOLE-OPRF core and
a polynomial second layer of `mQ ≥ 2 * δ + 1 + nX` slots encoding constant shares `s_j`: if the
sender's points lie in distinct grid cells (for instance from `IsSeparated δ X` via
`gridCell_injective_of_separated`), the first-layer rows separate the active keys, and no sender
point is a cell-aligned match for query `k`, then the sender's Round-1 state
`(e.storeP, fun j ↦ (e.vole j).senderView)` paired with its decoded table of query `k`
(`senderQueryView`) is within
`d * ((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1)) / |F|` of the same Round-1 state
paired with an independent uniform table. This covers a single non-matching query `k` and excludes
the raw stores `Q_{k, j}`; full-view receiver privacy (including `e.storeQ`) is false for
`execDist` under `vandermondeOKVS` without an outer hash `H₂` and per-key share masking (witnessed
over `ZMod 29` below). -/
theorem dist_senderQueryView_uniform_le (hm : 2 * δ + 1 + nX ≤ mQ)
    (hinj : Function.Injective fun a ↦ gridCell δ (X a)) (hOP : ActiveRowsInjective O_P δ X Y G)
    {k : Fin nY} (hno : ∀ a, (a, k) ∉ cellMatches δ X Y G) :
    dist ((execDist O_P H (vandermondeOKVS F mQ) δ X Y G targets).map fun e ↦
          (e.storeP, fun j ↦ (e.vole j).senderView,
            senderQueryView O_P (vandermondeOKVS F mQ) δ e X k))
        ((execDist O_P H (vandermondeOKVS F mQ) δ X Y G targets).bind fun e ↦
          (PMF.uniformOfFintype (Fin d → Fin nX → F)).map fun t ↦
            (e.storeP, fun j ↦ (e.vole j).senderView, t)) ≤
      d * ((((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1) : ℕ) : ℝ) /
        Fintype.card F) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact (dist_eq_zero.2 (PMF.eq_of_subsingleton _ _)).le.trans_eq (by simp)
  have : NeZero d := ⟨hd.ne'⟩
  set O := vandermondeOKVS F mQ
  let good : Set ((Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) :=
    {pc | ∀ j, GoodCoord O_P H δ X (Y k) (G k) j (pc.1 j) (pc.2 j)}
  have hbad : ((round1Dist O_P H δ X).toOuterMeasure goodᶜ).toReal ≤
      d * ((((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1) : ℕ) : ℝ) / Fintype.card F) :=
    (PMF.toOuterMeasure_toReal_le_card_mul _ Finset.univ
      (fun j ↦ {pc | ¬ GoodCoord O_P H δ X (Y k) (G k) j (pc.1 j) (pc.2 j)})
      (c := (((2 * δ + 1).choose 2 + nX.choose 2 + nX * (2 * δ + 1) : ℕ) : ℝ) / Fintype.card F)
      (fun pc hpc ↦ by simpa [good] using hpc) fun j _ ↦ by
        ennreal_to_real using round1_not_goodCoord_le (H := H) hinj hOP k j).trans_eq (by simp)
  let reassoc (p : ((Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) ×
      (Fin d → Fin nX → F)) := (p.1.1, fun j ↦ (p.1.2 j).senderView, p.2)
  have hreal : (execDist O_P H O δ X Y G targets).map (fun e ↦
        (e.storeP, fun j ↦ (e.vole j).senderView, senderQueryView O_P O δ e X k)) =
      ((round1Dist O_P H δ X).bind fun pc ↦
        ((queryDist O_P H O δ (Y k) (G k) (targets k) pc.1 pc.2).map fun sq j a ↦
          O.decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j)).map (pc, ·)).map reassoc := by
    rw [PMF.map_bind]
    exact (execDist_map_query k fun pc sq ↦ (pc.1, fun j ↦ (pc.2 j).senderView, fun j a ↦
      O.decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j))).trans (congrArg _ (funext fun _ ↦
        by simp only [PMF.map_comp, Function.comp_def, reassoc]))
  have hideal : (execDist O_P H O δ X Y G targets).bind (fun e ↦
        (PMF.uniformOfFintype (Fin d → Fin nX → F)).map fun t ↦
          (e.storeP, fun j ↦ (e.vole j).senderView, t)) =
      ((round1Dist O_P H δ X).bind fun pc ↦
        (PMF.uniformOfFintype (Fin d → Fin nX → F)).map (pc, ·)).map reassoc := by
    rw [execDist, PMF.bind_bind, PMF.map_bind]
    simp only [PMF.bind_map, PMF.map_comp, Function.comp_def, reassoc, PMF.bind_const]
  rw [hreal, hideal]
  refine (PMF.dist_map_le _ _ reassoc).trans ((PMF.dist_bind_pair_le_of_compl_le
    (round1Dist O_P H δ X) _ _ good le_rfl hbad fun pc hpc _ ↦ ?_).trans_eq (add_zero _))
  rw [queryDist_map_view_eq_uniform hm hinj (fun a hcell ↦
    lt_of_not_ge (by simpa [cellMatches, hcell] using hno a)) _ hpc, dist_self]

end QueryView

/-! ### Concrete positive and negative witnesses -/

section Witness

local instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩

/-- Key hash into `ZMod 29` separating active keys of the concrete witnesses below. -/
private def witnessHash29 (p : CellKey 2) : ZMod 29 :=
  ((5 * p.cell 0 + 11 * p.cell 1 + p.coord : ℤ) : ZMod 29)

/-- First-layer two-slot polynomial OKVS over `ZMod 29` keyed through `witnessHash29`. -/
private def witnessOP29 : LinearOKVS (CellKey 2) (ZMod 29) 2 where
  row p j := witnessHash29 p ^ (j : ℕ)

/-- Quadratic key embedding `H k = witnessHash29 k ^ 2` for the `ZMod 29` witnesses. -/
private def witnessH29 (p : CellKey 2) : ZMod 29 := witnessHash29 p ^ 2

/-- Sender point set `{(0, 0), (4, 4)}` in distinct grid cells for the `ZMod 29` witnesses. -/
private def witnessX29 : Fin 2 → Fin 2 → ℤ := ![![0, 0], ![4, 4]]

/-- Helper showing `ActiveRowsInjective witnessOP29 1 witnessX29 Y G` from hash injectivity on the
finite sum of sender and receiver keys. -/
private theorem witnessOP29_activeRowsInjective {nY : ℕ} {Y G : Fin nY → Fin 2 → ℤ}
    (h : ∀ (j : Fin 2) (u v : Fin 2 ⊕ Fin nY × Fin 3),
      let key := Sum.elim (senderCellKeys 1 witnessX29 j)
        fun p ↦ ⟨G p.1, coordWindow 1 (Y p.1 j) p.2⟩
      witnessHash29 (key u) = witnessHash29 (key v) →
        (∀ i, (key u).cell i = (key v).cell i) ∧ (key u).coord = (key v).coord) :
    ActiveRowsInjective witnessOP29 1 witnessX29 Y G := by
  have lift {j u v} (hr : witnessOP29.row _ = witnessOP29.row _) :=
    (h j u v (by simpa [witnessOP29] using congrFun hr 1)).elim
      fun hc hd ↦ CellKey.ext (funext hc) hd
  rintro j _ (⟨a, rfl⟩ | ⟨p, rfl⟩) _ (⟨b, rfl⟩ | ⟨q, rfl⟩) hrow
  · exact lift (u := .inl a) (v := .inl b) hrow
  · exact lift (u := .inl a) (v := .inr q) hrow
  · exact lift (u := .inr p) (v := .inl b) hrow
  · exact lift (u := .inr p) (v := .inr q) hrow

/-- Positive non-vacuity witness on the `ZMod 29` instance from `Soundness.lean`, with a five-slot
second layer: `d = 2`, `δ = 1` over `ZMod 29`, sender points `(0, 0), (4, 4)` in distinct grid
cells, neither a cell-aligned match for the second query `(2, 2)`, and a first-layer polynomial
OKVS keyed through a hash that separates the active keys. Jointly with the sender's Round-1 state,
the decoded table is within `2 * (3 + 1 + 6) / 29 = 20 / 29 < 1` of an independent uniform table. -/
private example :
    dist ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 5) 1 witnessX29
        ![![1, 1], ![2, 2]] ![0, 0] ![7, 13]).map fun e ↦
          (e.storeP, fun j ↦ (e.vole j).senderView,
            senderQueryView witnessOP29 (vandermondeOKVS (ZMod 29) 5) 1 e witnessX29 1))
        ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 5) 1 witnessX29
        ![![1, 1], ![2, 2]] ![0, 0] ![7, 13]).bind fun e ↦
          (PMF.uniformOfFintype (Fin 2 → Fin 2 → ZMod 29)).map fun t ↦
            (e.storeP, fun j ↦ (e.vole j).senderView, t)) ≤ 20 / 29 := by
  refine (dist_senderQueryView_uniform_le (by norm_num) (by decide)
    (witnessOP29_activeRowsInjective (by decide)) (by decide)).trans_eq ?_
  rw [ZMod.card]
  norm_num [Nat.choose]

/-- Coordinate-0 unhashed OPRF keys predicted by the sender on window `(-1, 0, 1)` for `Δ`. -/
private def witnessKeys (P0 v0 : Fin 2 → ZMod 29) (Δ : ZMod 29) (i : Fin 3) : ZMod 29 :=
  witnessOP29.decode v0 ⟨0, coordWindow 1 0 i⟩ +
    Δ * (witnessOP29.decode P0 ⟨0, coordWindow 1 0 i⟩ - witnessH29 ⟨0, coordWindow 1 0 i⟩)

/-- Deterministic semi-honest sender distinguisher on `(P_0, v_0, Q_{0, 0})` over `ZMod 29`
(`mQ = 6`): searches for `Δ ∈ ZMod 29` whose predicted unhashed coord-0 window keys around `0`
(`t = -1, 0, 1`) are pairwise distinct and all decode `Q_{0, 0}` to the same value. -/
private def witnessDistinguisher
    (view : (Fin 2 → ZMod 29) × (Fin 2 → ZMod 29) × (Fin 6 → ZMod 29)) : Bool :=
  decide (∃ Δ : ZMod 29,
    let xs := witnessKeys view.1 view.2.1 Δ
    Function.Injective xs ∧
    (vandermondeOKVS (ZMod 29) 6).decode view.2.2 (xs 0) =
      (vandermondeOKVS (ZMod 29) 6).decode view.2.2 (xs 1) ∧
    (vandermondeOKVS (ZMod 29) 6).decode view.2.2 (xs 2) =
      (vandermondeOKVS (ZMod 29) 6).decode view.2.2 (xs 1))

/-- Over `vandermondeOKVS F m` with `m ≥ n + 3` slots, if `z₀ ∉ Set.range r` and every triple
`xs Δ` fixes `xs Δ 1 = z₀`, then a random encoding of a constant `s` decodes identically on some
injective triple `xs Δ` (`Δ : F`) with probability at most `2 / |F|`. -/
private theorem encodeDist_vandermonde_exists_triple_eq_le {F : Type*} [Field F] [Fintype F]
    {n m : ℕ} (hm : n + 3 ≤ m) {r : Fin n → F} {Rinv : Matrix (Fin m) (Fin n) F}
    (hR : (vandermondeOKVS F m).rowMatrix r * Rinv = 1) (s : F) {z₀ : F} (hz : z₀ ∉ Set.range r)
    (xs : F → Fin 3 → F) (hxs1 : ∀ Δ, xs Δ 1 = z₀) :
    (encodeDist ((vandermondeOKVS F m).rowMatrix r) Rinv fun _ ↦ s).toOuterMeasure
        {Q | ∃ Δ, Function.Injective (xs Δ) ∧
          (vandermondeOKVS F m).decode Q (xs Δ 0) = (vandermondeOKVS F m).decode Q (xs Δ 1) ∧
          (vandermondeOKVS F m).decode Q (xs Δ 2) = (vandermondeOKVS F m).decode Q (xs Δ 1)} ≤
      2 / (Fintype.card F : ℝ≥0∞) := by
  classical
  set O := vandermondeOKVS F m
  set μ := encodeDist (O.rowMatrix r) Rinv fun _ ↦ s
  set J := Finset.univ.filter fun Δ : F ↦ Function.Injective (xs Δ) ∧ ∀ a, xs Δ a ∉ Set.range r
  have h1 := congrArg (PMF.toOuterMeasure · {s}) (encodeDist_decode_eq_uniform O r Rinv (fun _ ↦ s)
    (vandermondeOKVS_rowOutsideSpan (by omega) hz))
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply] at h1
  have hdiff : (PMF.uniformOfFintype (Fin 3 → F)).map (fun f ↦ (f 0 - f 1, f 2 - f 1)) =
      PMF.uniformOfFintype (F × F) := PMF.uniformOfFintype_map_of_shift fun c ↦
    ⟨Equiv.addRight ![c.1, 0, c.2], fun f ↦ by ext <;> simp [add_sub_right_comm]⟩
  refine (μ.toOuterMeasure_mono (t := {Q | O.decode Q z₀ = s} ∪ ⋃ Δ ∈ J, {Q |
    O.decode Q (xs Δ 0) = O.decode Q (xs Δ 1) ∧ O.decode Q (xs Δ 2) = O.decode Q (xs Δ 1)})
    ?_).trans ((MeasureTheory.measure_union_le _ _).trans ((add_le_add h1.le ?_).trans_eq
      (by rw [← two_mul, div_eq_mul_inv])))
  · rintro Q ⟨⟨Δ, hinj, hQ0, hQ2⟩, hsupp⟩
    by_cases hall : ∀ a, xs Δ a ∉ Set.range r
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨Δ, Finset.mem_filter.2 ⟨by simp, hinj, hall⟩, hQ0, hQ2⟩)
    · obtain ⟨a, i, hi⟩ := not_forall_not.1 hall
      rw [hxs1 Δ] at hQ0 hQ2
      fin_cases a
      · exact Or.inl (hQ0.symm.trans (hi ▸ encodeDist_correct O r hR _ Q hsupp i))
      · exact (hz ⟨i, hi.trans (hxs1 Δ)⟩).elim
      · exact Or.inl (hQ2.symm.trans (hi ▸ encodeDist_correct O r hR _ Q hsupp i))
  · refine (MeasureTheory.measure_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul J _
      (Fintype.card (F × F) : ℝ≥0∞)⁻¹ fun Δ hΔ ↦ ?_).trans ?_)
    · have h0 := congrArg (PMF.toOuterMeasure · {(0, 0)}) ((congrArg (PMF.map fun f : Fin 3 → F ↦
        (f 0 - f 1, f 2 - f 1)) (encodeDist_decode_pi_eq_uniform O r Rinv (fun _ ↦ s)
          (vandermondeOKVS_rowsOutsideSpan (by simpa using hm) (Finset.mem_filter.1 hΔ).2.1
            (Finset.mem_filter.1 hΔ).2.2))).trans hdiff)
      rw [PMF.map_comp, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton,
        PMF.uniformOfFintype_apply] at h0
      exact (μ.toOuterMeasure.mono fun Q hQ ↦ by simp [hQ.1, hQ.2]).trans h0.le
    · rw [nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
      refine (mul_le_mul_left ((Nat.cast_le (α := ℝ≥0∞)).2 (Finset.card_le_univ J)) _).trans_eq ?_
      ennreal_to_real
      field_simp

/-- Coordinate-0 cell key of the first witness sender point `(0, 0)` is `⟨0, 0⟩`. -/
private theorem witnessCell0 : cellKey 1 (witnessX29 0) 0 = ⟨0, 0⟩ :=
  CellKey.ext_iff.2 ⟨by decide, rfl⟩

/-- Bounding an event on the marginal view `(P_0, v_0, Q_{0, 0})` via a Round-1 good event `good`
and a per-share second-layer bound `ε` on supported `(P, c) ∈ good`. -/
private theorem witnessView_toOuterMeasure_le (Y G : Fin 1 → Fin 2 → ℤ) (targets : Fin 1 → ZMod 29)
    (good : Set ((Fin 2 → Fin 2 → ZMod 29) × (Fin 2 → VOLECorrelation (ZMod 29) 2)))
    (E : Set ((Fin 2 → ZMod 29) × (Fin 2 → ZMod 29) × (Fin 6 → ZMod 29))) {δ ε : ℝ≥0∞}
    (hbad : (round1Dist witnessOP29 witnessH29 1 witnessX29).toOuterMeasure goodᶜ ≤ δ)
    (hstep : ∀ P c, (∀ j, P j ∈ (encodeDist (witnessOP29.rowMatrix (senderCellKeys 1 witnessX29 j))
        (rightInvOrZero (witnessOP29.rowMatrix (senderCellKeys 1 witnessX29 j)))
        (witnessH29 ∘ senderCellKeys 1 witnessX29 j)).support) →
      (∀ j, (c j).Valid) → (P, c) ∈ good → ∀ s : ZMod 29,
      (encodeDist ((vandermondeOKVS (ZMod 29) 6).rowMatrix
          (receiverOPRFKeys witnessOP29 witnessH29 1 (c 0) (P 0) (G 0) (Y 0 0)))
        (rightInvOrZero ((vandermondeOKVS (ZMod 29) 6).rowMatrix
          (receiverOPRFKeys witnessOP29 witnessH29 1 (c 0) (P 0) (G 0) (Y 0 0))))
        fun _ ↦ s).toOuterMeasure ((fun Q ↦ (P 0, (c 0).v, Q)) ⁻¹' E) ≤ ε) :
    ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29 Y G
        targets).map fun e ↦ (e.storeP 0, (e.vole 0).v, e.storeQ 0 0)).toOuterMeasure E ≤
      δ + ε := by
  rw [execDist_map_query 0 fun pc sq ↦ (pc.1 0, (pc.2 0).v, sq.2 0)]
  refine (PMF.toOuterMeasure_bind_failure_le _ _ good E ε fun pc hpc hgd ↦ ?_).trans
    (add_le_add hbad le_rfl)
  supp_cases hpc [round1Dist, PMF.mem_support_pi_iff] with ⟨P, hPs, c, hc, rfl⟩
  rw [queryDist, PMF.map_bind]
  refine PMF.toOuterMeasure_bind_le _ _ _ fun s ↦ ?_
  rw [PMF.map_comp, show ((fun sq : (Fin 2 → ZMod 29) × (Fin 2 → Fin 6 → ZMod 29) ↦
      (P 0, (c 0).v, sq.2 0)) ∘ (s, ·)) = (fun Q ↦ (P 0, (c 0).v, Q)) ∘ (· 0) from rfl,
    ← PMF.map_comp, PMF.pi_map_eval, PMF.toOuterMeasure_map_apply]
  exact hstep P c hPs (fun j ↦ valid_of_mem_support_voleIdealDist (hc j)) hgd (s 0)

/-- Under `Y₁ = ![![0, 2]]`, `witnessDistinguisher` rejects with probability at most `3 / 29`. -/
private theorem prob_witnessDistinguisher_Y1_fail_le
    (hOP : ActiveRowsInjective witnessOP29 1 witnessX29 ![![0, 2]] ![0]) :
    ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29
        ![![0, 2]] ![0] ![7]).map fun e ↦ (e.storeP 0, (e.vole 0).v, e.storeQ 0 0)).toOuterMeasure
      {v | witnessDistinguisher v = true}ᶜ ≤ 3 / 29 := by
  have hbad : (round1Dist witnessOP29 witnessH29 1 witnessX29).toOuterMeasure
      {pc | Function.Injective (receiverOPRFKeys witnessOP29 witnessH29 1 (pc.2 0) (pc.1 0)
        (![0] 0) (![![0, 2]] 0 0))}ᶜ ≤ 3 / 29 :=
    (toOuterMeasure_round1Dist_le (O_P := witnessOP29) (H := witnessH29) (δ := 1) (X := witnessX29)
      0 fun P ↦ voleIdealDist_not_injective_receiverOPRFKeys_le (H := witnessH29) hOP 0 0 P
      ).trans_eq (by norm_num [ZMod.card, Nat.choose, div_eq_mul_inv])
  refine (witnessView_toOuterMeasure_le ![![0, 2]] ![0] ![7] _ _ hbad (ε := 0) fun P c _ hV hgd s ↦
    (PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun Q hQ ↦ ?_).le).trans_eq (add_zero _)
  simp only [Matrix.cons_val_zero] at hgd hQ
  have hr : witnessKeys (P 0) (c 0).v (c 0).delta =
      receiverOPRFKeys witnessOP29 witnessH29 1 (c 0) (P 0) 0 0 := funext fun i ↦
    (senderOPRF_eq witnessOP29 witnessH29 (hV 0) (P 0) _).symm
  have hdec := encodeDist_correct (vandermondeOKVS (ZMod 29) 6) _
    (mul_rightInvOrZero (vandermondeOKVS_exists_rightInv hgd (by norm_num : 3 ≤ 6))) _ Q hQ
  simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not,
    witnessDistinguisher, decide_eq_true_eq]
  exact ⟨(c 0).delta, hr.symm ▸ hgd, hr.symm ▸ (hdec 0).trans (hdec 1).symm,
    hr.symm ▸ (hdec 2).trans (hdec 1).symm⟩

/-- Under `Y₂ = ![![2, 2]]`, `witnessDistinguisher` accepts with probability at most `12 / 29`. -/
private theorem prob_witnessDistinguisher_Y2_le
    (hinjX : Function.Injective fun a ↦ gridCell 1 (witnessX29 a))
    (hOP : ActiveRowsInjective witnessOP29 1 witnessX29 ![![2, 2]] ![0]) :
    ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29
        ![![2, 2]] ![0] ![7]).map fun e ↦ (e.storeP 0, (e.vole 0).v, e.storeQ 0 0)).toOuterMeasure
      {v | witnessDistinguisher v = true} ≤ 12 / 29 := by
  have hbad : (round1Dist witnessOP29 witnessH29 1 witnessX29).toOuterMeasure
      {pc | GoodCoord witnessOP29 witnessH29 1 witnessX29 (![![2, 2]] 0) (![0] 0) 0
        (pc.1 0) (pc.2 0)}ᶜ ≤ 10 / 29 :=
    (round1_not_goodCoord_le (H := witnessH29) hinjX hOP 0 0).trans_eq
      (by norm_num [ZMod.card, Nat.choose, div_eq_mul_inv])
  refine (witnessView_toOuterMeasure_le ![![2, 2]] ![0] ![7] _ _ hbad (ε := 2 / 29)
    fun P c hPs _ hgood s ↦ ?_).trans_eq (by norm_num [← ENNReal.add_div])
  simp only [Matrix.cons_val_zero] at hgood ⊢
  have h00 : witnessOP29.decode (P 0) ⟨0, 0⟩ = witnessH29 ⟨0, 0⟩ :=
    witnessCell0 ▸ encodeDist_correct witnessOP29 _ (mul_rightInvOrZero
      (vandermondeOKVS_exists_rightInv (by decide : Function.Injective
        (witnessHash29 ∘ senderCellKeys 1 witnessX29 0)) le_rfl)) _ (P 0) (hPs 0) 0
  have hz : witnessOP29.decode (c 0).v ⟨0, 0⟩ ∉ Set.range
      (receiverOPRFKeys witnessOP29 witnessH29 1 (c 0) (P 0) 0 2) := fun ⟨i, hi⟩ ↦
    (by decide : ∀ i : Fin 3, (0 : ℤ) ≠ coordWindow 1 2 i) i (congrArg CellKey.coord
      (hgood.2.2 0 i (by simpa [senderOPRFKey, receiverOPRF, witnessCell0] using hi)))
  simp only [Set.preimage_ofPred_eq, witnessDistinguisher, decide_eq_true_eq]
  exact (encodeDist_vandermonde_exists_triple_eq_le (by norm_num) (mul_rightInvOrZero
    (vandermondeOKVS_exists_rightInv hgood.1 (by norm_num : 3 ≤ 6))) s hz (witnessKeys (P 0)
    (c 0).v) fun _ ↦ by simp [witnessKeys, coordWindow, h00]).trans_eq (by simp [ZMod.card])

/-- Negative witness refuting full-view receiver privacy for `execDist` + `vandermondeOKVS`: on the
`ZMod 29` instance (`d = 2`, `δ = 1`, `nX = 2`, `nY = 1`, `mP = 2`, `mQ = 6`, satisfying
`2 * δ + 1 + nX = 5 ≤ mQ`), both single-query inputs `Y₁ = ![![0, 2]]` and `Y₂ = ![![2, 2]]`
satisfy every hypothesis of `dist_senderQueryView_uniform_le` (injective `gridCell`,
`ActiveRowsInjective`, and no cell-aligned matches), yet the deterministic sender-view
distinguisher `witnessDistinguisher` inspecting only `(e.storeP 0, (e.vole 0).v, e.storeQ 0 0)`
separates them with advantage at least `14 / 29`, so the statistical distance between their sender
views is at least `14 / 29`. -/
private example :
    let Y₁ : Fin 1 → Fin 2 → ℤ := ![![0, 2]]
    let Y₂ : Fin 1 → Fin 2 → ℤ := ![![2, 2]]
    let G : Fin 1 → Fin 2 → ℤ := ![0]
    let targets : Fin 1 → ZMod 29 := ![7]
    let view (e : FuzzyVOLEExec (ZMod 29) 2 2 6 1) := (e.storeP 0, (e.vole 0).v, e.storeQ 0 0)
    2 * 1 + 1 + 2 ≤ 6 ∧
    Function.Injective (fun a ↦ gridCell 1 (witnessX29 a)) ∧
    ActiveRowsInjective witnessOP29 1 witnessX29 Y₁ G ∧
    ActiveRowsInjective witnessOP29 1 witnessX29 Y₂ G ∧
    (∀ a, (a, (0 : Fin 1)) ∉ cellMatches 1 witnessX29 Y₁ G) ∧
    (∀ a, (a, (0 : Fin 1)) ∉ cellMatches 1 witnessX29 Y₂ G) ∧
    ∃ D : (Fin 2 → ZMod 29) × (Fin 2 → ZMod 29) × (Fin 6 → ZMod 29) → Bool,
      (14 / 29 : ℝ) ≤
        |((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29 Y₁ G
            targets).toOuterMeasure {e | D (view e) = true}).toReal -
          ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29 Y₂ G
            targets).toOuterMeasure {e | D (view e) = true}).toReal| ∧
      (14 / 29 : ℝ) ≤
        dist ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29 Y₁ G
            targets).map view)
          ((execDist witnessOP29 witnessH29 (vandermondeOKVS (ZMod 29) 6) 1 witnessX29 Y₂ G
            targets).map view) := by
  intro Y₁ Y₂ G targets view
  have hinj : Function.Injective (fun a ↦ gridCell 1 (witnessX29 a)) := by decide
  have hOP1 := witnessOP29_activeRowsInjective (Y := Y₁) (G := G) (by decide)
  have hOP2 := witnessOP29_activeRowsInjective (Y := Y₂) (G := G) (by decide)
  have h1 := prob_witnessDistinguisher_Y1_fail_le hOP1
  have h2 := prob_witnessDistinguisher_Y2_le hinj hOP2
  ennreal_to_real at h1 h2
  rw [PMF.toOuterMeasure_toReal_compl] at h1
  refine ⟨by norm_num, hinj, hOP1, hOP2, by decide, by decide, witnessDistinguisher, ?_,
    ((by linarith : (14 / 29 : ℝ) ≤ _).trans (le_abs_self _)).trans
      (PMF.abs_toOuterMeasure_toReal_sub_le_dist _ _ {v | witnessDistinguisher v = true})⟩
  rw [show {e | witnessDistinguisher (view e) = true} = view ⁻¹' {v | witnessDistinguisher v = true}
    from rfl, ← PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_map_apply]
  exact (by linarith : (14 / 29 : ℝ) ≤ _).trans (le_abs_self _)

end Witness

end Cslib.Crypto.Protocols.FuzzyVOLEPSI
