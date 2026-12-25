/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.FuzzyVOLEPSI.Basic
public import CslibFrontier.Probability.StatisticalDistance

import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Probability.StatisticalDistance.Event
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.NormNum.Prime

/-!
# Fuzzy PSI from VOLE: out-of-ball uniformity and false positives

This module proves the soundness side of the cell-tagged VOLE-OPRF fuzzy matching construction of
`Cslib.Crypto.Protocols.FuzzyVOLEPSI.execDist` (after [vanBaarsenPu2025]), in the ideal-VOLE
hybrid. Take a sender point `X a` and a receiver query `k` that do not match (`X a` is outside cell
`G k` or farther than `δ` from `Y k` in `L_∞`). Then some coordinate `j` has a first-layer key
`cellKey δ (X a) j` that differs from all `2 * δ + 1` receiver window keys. Unless the sender's
VOLE-OPRF key collides with one of the receiver's keys there, which has probability at most
`(2 * δ + 1) / |F|` over the ideal VOLE correlation, the sender decodes `Q_{k, j}` at a key whose
row lies outside the span of the encoded rows. By slack (`Cslib.Crypto.OKVS.LinearOKVS.HasSlack`)
that decoding, hence the whole evaluation, is exactly uniform.

These are original analyses of a construction after [vanBaarsenPu2025], not statements of the
paper's theorems.

## Scope

Tracked under `#14000`:

* **Unhashed linear VOLE-OPRF core and unmasked constant shares:** `execDist` uses the unhashed
  affine-linear `VOLE.PSI.receiverOPRF` / `senderOPRF` core (omitting outer hash `H₂`, compare
  `CslibFrontier.Crypto.Protocols.VOLE.PSI.Hashed`) and encodes the constant share `s_j` into
  `Q_{k, j}`. This suffices for the out-of-ball uniformity and false-positive bounds here, but
  precludes full-view semi-honest receiver privacy for `execDist` under `vandermondeOKVS` (see
  `Basic.lean` and `QueryView.lean`).
* **Ideal-VOLE hybrid:** all bounds live in `execDist`, which draws correlations from
  `voleIdealDist` rather than a concrete VOLE realization.
* **Component hypotheses:** soundness assumes `ActiveRowsInjective` on the first-layer OKVS and
  `HasSlack (2 * δ + 1)` on the second-layer OKVS (both discharged for the concrete polynomial
  OKVS instance below).
* **Caller-supplied cells and deferred properties:** queries take explicit target cells `G`;
  bounding the failure probability of the second-layer rank hypothesis `hQ` in `Basic.lean`, a
  hashed/per-key-masked variant for full receiver privacy, and general `L_p` distance sharing
  remain deferred under `#14000`.

## Main definitions

* `Cslib.Crypto.Protocols.FuzzyVOLEPSI.ActiveRowsInjective`: the first-layer OKVS gives distinct
  rows to distinct sender and receiver keys of each coordinate.

## Main results

* `dist_senderEval_uniform_le`: a non-matching evaluation is within `(2 * δ + 1) / |F|` of
  uniform.
* `prob_senderEval_eq_le`: it hits any fixed value with probability at most `(2 * δ + 2) / |F|`.
* `prob_matchOutput_falsePositive_le`: some non-matching pair enters `matchOutput` with
  probability at most `#(non-matching pairs) * (2 * δ + 2) / |F|`.
* `toOuterMeasure_round1Dist_le`, `execDist_map_query`: lifting one coordinate's VOLE event to
  round 1, and factoring a per-query statistic through rounds 1 and 2.

## References

* [A. van Baarsen, S. Pu, *Fuzzy Private Set Intersection from VOLE*][vanBaarsenPu2025]
-/

public section

open Matrix Cslib.Crypto.OKVS Cslib.Crypto.Protocols.VOLE Cslib.Crypto.Protocols.VOLE.PSI
  Cslib.Crypto.Protocols.StructureAwarePSI Cslib.Probability
open scoped ENNReal Cslib.Probability.PMF

namespace Cslib.Crypto.Protocols.FuzzyVOLEPSI

/-- The first-layer OKVS gives distinct rows to distinct active keys of every coordinate `j`: the
sender's cell keys and the receiver's window keys `⟨G k, coordWindow δ (Y k j) i⟩`. -/
@[expose] def ActiveRowsInjective {R : Type} {d mP nX nY : ℕ} (O_P : LinearOKVS (CellKey d) R mP)
    (δ : ℕ) (X : Fin nX → Fin d → ℤ) (Y G : Fin nY → Fin d → ℤ) : Prop :=
  ∀ j, Set.InjOn O_P.row (Set.range (senderCellKeys δ X j) ∪
    Set.range fun p : Fin nY × Fin (2 * δ + 1) ↦ ⟨G p.1, coordWindow δ (Y p.1 j) p.2⟩)

section Execution

variable {R : Type} [CommRing R] [Fintype R] {d mP mQ nX nY : ℕ}
  {O_P : LinearOKVS (CellKey d) R mP} {H : CellKey d → R} {O_Q : LinearOKVS R R mQ} {δ : ℕ}
  {X : Fin nX → Fin d → ℤ} {Y G : Fin nY → Fin d → ℤ} {targets : Fin nY → R}

/-- An event of one coordinate's store and correlation that has probability at most `ε` under the
ideal VOLE functionality, for every store, has probability at most `ε` under `round1Dist`. -/
theorem toOuterMeasure_round1Dist_le (j : Fin d)
    {E : (Fin mP → R) → VOLECorrelation R mP → Prop} {ε : ℝ≥0∞}
    (h : ∀ P, (voleIdealDist R mP).toOuterMeasure {c | E P c} ≤ ε) :
    (round1Dist O_P H δ X).toOuterMeasure {pc | E (pc.1 j) (pc.2 j)} ≤ ε := by
  refine PMF.toOuterMeasure_bind_le _ _ _ fun P ↦ ?_
  rw [PMF.toOuterMeasure_map_apply, show (P, ·) ⁻¹' {pc : (Fin d → Fin mP → R) ×
      (Fin d → VOLECorrelation R mP) | E (pc.1 j) (pc.2 j)} = (fun c ↦ c j) ⁻¹' {c | E (P j) c}
      from rfl, ← PMF.toOuterMeasure_map_apply, PMF.pi_map_eval]
  exact h (P j)

/-- Any statistic of an execution that reads only round 1 and query `k` factors through round 1 and
round 2 of query `k`. -/
theorem execDist_map_query {β : Type*} (k : Fin nY)
    (f : (Fin d → Fin mP → R) × (Fin d → VOLECorrelation R mP) →
      (Fin d → R) × (Fin d → Fin mQ → R) → β) :
    (execDist O_P H O_Q δ X Y G targets).map
        (fun e ↦ f (e.storeP, e.vole) (e.shares k, e.storeQ k)) =
      (round1Dist O_P H δ X).bind fun pc ↦
        (queryDist O_P H O_Q δ (Y k) (G k) (targets k) pc.1 pc.2).map (f pc) := by
  rw [execDist, PMF.map_bind]
  refine congrArg _ (funext fun pc ↦ ?_)
  rw [PMF.map_comp, ← PMF.pi_map_eval
    (fun k ↦ queryDist O_P H O_Q δ (Y k) (G k) (targets k) pc.1 pc.2) k, PMF.map_comp]
  rfl

end Execution

section Soundness

variable {F : Type} [Field F] [Fintype F] {d mP mQ nX nY : ℕ}
  {O_P : LinearOKVS (CellKey d) F mP} {H : CellKey d → F} {O_Q : LinearOKVS F F mQ} {δ : ℕ}
  {X : Fin nX → Fin d → ℤ} {Y G : Fin nY → Fin d → ℤ} {targets : Fin nY → F}

/-- A non-matching pair has a coordinate whose sender key misses every receiver window key. -/
private theorem exists_cellKey_ne_of_not_mem {a : Fin nX} {k : Fin nY}
    (h : (a, k) ∉ cellMatches δ X Y G) :
    ∃ j, ∀ i, cellKey δ (X a) j ≠ ⟨G k, coordWindow δ (Y k j) i⟩ := by
  simp only [cellMatches, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at h
  by_cases hcell : gridCell δ (X a) = G k
  · obtain ⟨j, hj⟩ := not_forall.1 (mt distLinf_le_iff.2 (h hcell))
    refine ⟨j, fun i hi ↦ hj ?_⟩
    exact (exists_coordWindow_eq_iff δ (Y k j) (X a j)).1 ⟨i, (congrArg CellKey.coord hi).symm⟩
  · obtain ⟨j, _⟩ := Function.ne_iff.1 hcell
    exact ⟨j, fun _ hi ↦ hcell (congrArg CellKey.cell hi)⟩

/-- If one coordinate of an independent product is uniform after `f jStar`, then the sum
`∑ j, f j (x j)` is uniform. -/
private theorem pi_map_sum_eq_uniform {β : Fin d → Type} [∀ j, Finite (β j)]
    (p : ∀ j, PMF (β j)) (f : ∀ j, β j → F) (jStar : Fin d)
    (h : (p jStar).map (f jStar) = PMF.uniformOfFintype F) :
    (PMF.pi p).map (fun x ↦ ∑ j, f j (x j)) = PMF.uniformOfFintype F := by
  have hres : (PMF.pi p).bind (fun x ↦ (p jStar).map (Function.update x jStar)) = PMF.pi p := by
    simpa only [PMF.bind_const, Function.update_eq_self] using
      PMF.pi_bind_update_coord p jStar fun _ ↦ p jStar
  rw [← hres, PMF.map_bind]
  drop_uniform with x
  have hfun : (fun v ↦ ∑ j, f j (Function.update x jStar v j)) =
      (· + ∑ j ∈ Finset.univ.erase jStar, f j (x j)) ∘ f jStar := by
    funext v
    simp only [Function.comp_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jStar), Function.update_self]
    refine congrArg _ (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [hfun, ← PMF.map_comp, h]
  relabel_uniform Equiv.addRight (∑ j ∈ Finset.univ.erase jStar, f j (x j))

/-- If the sender's OPRF key at `x` misses all receiver keys of coordinate `jStar`, round 2 makes
the sender's evaluation exactly uniform. -/
private theorem queryDist_map_sum_eq_uniform (hOQ : O_Q.HasSlack (2 * δ + 1))
    {x y g : Fin d → ℤ} {target : F} {P : Fin d → Fin mP → F} {c : Fin d → VOLECorrelation F mP}
    {jStar : Fin d} (hmiss : ∀ i, receiverOPRFKeys O_P H δ (c jStar) (P jStar) g (y jStar) i ≠
      senderOPRFKey O_P δ (c jStar) x jStar) :
    (queryDist O_P H O_Q δ y g target P c).map
        (fun sq ↦ ∑ j, O_Q.decode (sq.2 j) (senderOPRFKey O_P δ (c j) x j)) =
      PMF.uniformOfFintype F := by
  rw [queryDist, PMF.map_bind]
  drop_uniform with s
  exact pi_map_sum_eq_uniform _ (fun j Q ↦ O_Q.decode Q (senderOPRFKey O_P δ (c j) x j)) jStar
    (encodeDist_decode_eq_uniform O_Q _ _ _ (hOQ _ _ fun ⟨i, hi⟩ ↦ hmiss i hi))

/-- **Out-of-ball uniformity in the ideal-VOLE hybrid.** If `(a, k)` is not a cell-aligned match,
the sender's evaluation of query `k` at `X a` is within `(2 * δ + 1) / |F|` of uniform, whatever
the targets, provided the first-layer rows separate the active keys and the second-layer OKVS has
slack at load `2 * δ + 1`. -/
theorem dist_senderEval_uniform_le (hOP : ActiveRowsInjective O_P δ X Y G)
    (hOQ : O_Q.HasSlack (2 * δ + 1)) {a : Fin nX} {k : Fin nY}
    (hnot : (a, k) ∉ cellMatches δ X Y G) :
    dist ((execDist O_P H O_Q δ X Y G targets).map fun e ↦ senderEval O_P O_Q δ e (X a) k)
        (PMF.uniformOfFintype F) ≤ (2 * δ + 1 : ℕ) / Fintype.card F := by
  obtain ⟨j, hj⟩ := exists_cellKey_ne_of_not_mem hnot
  let good : Set ((Fin d → Fin mP → F) × (Fin d → VOLECorrelation F mP)) := {pc | ∀ i,
    receiverOPRFKeys O_P H δ (pc.2 j) (pc.1 j) (G k) (Y k j) i ≠
      senderOPRFKey O_P δ (pc.2 j) (X a) j}
  have hbad : ((round1Dist O_P H δ X).toOuterMeasure goodᶜ).toReal ≤
      (2 * δ + 1 : ℕ) / Fintype.card F := by
    refine (PMF.toOuterMeasure_toReal_le_card_mul _ Finset.univ (fun i ↦ {pc |
        receiverOPRFKeys O_P H δ (pc.2 j) (pc.1 j) (G k) (Y k j) i =
          senderOPRFKey O_P δ (pc.2 j) (X a) j}) (c := (Fintype.card F : ℝ)⁻¹)
      (fun pc hpc ↦ ?_) fun i _ ↦ ?_).trans_eq ?_
    · simpa [good] using hpc
    · have hrow : O_P.row ⟨G k, coordWindow δ (Y k j) i⟩ ≠ O_P.row (cellKey δ (X a) j) :=
        fun heq ↦ hj i (hOP j (Or.inl ⟨a, rfl⟩) (Or.inr ⟨(k, i), rfl⟩) heq.symm)
      have h : (round1Dist O_P H δ X).toOuterMeasure {pc |
          receiverOPRFKeys O_P H δ (pc.2 j) (pc.1 j) (G k) (Y k j) i =
            senderOPRFKey O_P δ (pc.2 j) (X a) j} ≤ (Fintype.card F : ℝ≥0∞)⁻¹ :=
        toOuterMeasure_round1Dist_le j (E := fun P c ↦ senderOPRF O_P H c P
            ⟨G k, coordWindow δ (Y k j) i⟩ = receiverOPRF O_P c (cellKey δ (X a) j))
          fun _ ↦ (voleIdealDist_senderOPRF_eq_receiverOPRF_prob O_P H (Or.inr hrow)).le
      ennreal_to_real using h
    · simp [div_eq_mul_inv]
  have hmap : (execDist O_P H O_Q δ X Y G targets).map (fun e ↦ senderEval O_P O_Q δ e (X a) k) =
      (round1Dist O_P H δ X).bind fun pc ↦
        (queryDist O_P H O_Q δ (Y k) (G k) (targets k) pc.1 pc.2).map fun sq ↦
          ∑ j, O_Q.decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j) :=
    execDist_map_query k fun pc sq ↦
      ∑ j, O_Q.decode (sq.2 j) (senderOPRFKey O_P δ (pc.2 j) (X a) j)
  rw [hmap, ← PMF.bind_const (round1Dist O_P H δ X) (PMF.uniformOfFintype F)]
  refine (PMF.dist_bind_le_of_compl_le _ _ _ good le_rfl hbad fun pc hpc _ ↦ ?_).trans_eq
    (add_zero _)
  rw [queryDist_map_sum_eq_uniform hOQ hpc, dist_self]

/-- **Single-pair false positives in the ideal-VOLE hybrid.** If `(a, k)` is not a cell-aligned
match, the sender's evaluation of query `k` at `X a` equals any fixed `t` with probability at most
`(2 * δ + 2) / |F|`. -/
theorem prob_senderEval_eq_le (hOP : ActiveRowsInjective O_P δ X Y G)
    (hOQ : O_Q.HasSlack (2 * δ + 1)) {a : Fin nX} {k : Fin nY}
    (hnot : (a, k) ∉ cellMatches δ X Y G) (t : F) :
    ((execDist O_P H O_Q δ X Y G targets).toOuterMeasure
        {e | senderEval O_P O_Q δ e (X a) k = t}).toReal ≤ (2 * δ + 2 : ℕ) / Fintype.card F := by
  rw [show {e | senderEval O_P O_Q δ e (X a) k = t} =
      (fun e ↦ senderEval O_P O_Q δ e (X a) k) ⁻¹' {t} from rfl, ← PMF.toOuterMeasure_map_apply]
  have h := (abs_sub_le_iff.1 (PMF.abs_toOuterMeasure_toReal_sub_le_dist
    ((execDist O_P H O_Q δ X Y G targets).map fun e ↦ senderEval O_P O_Q δ e (X a) k)
    (PMF.uniformOfFintype F) {t})).1
  have hu : ((PMF.uniformOfFintype F).toOuterMeasure {t}).toReal = (Fintype.card F : ℝ)⁻¹ := by
    rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  have hsplit : ((2 * δ + 2 : ℕ) : ℝ) / Fintype.card F =
      (Fintype.card F : ℝ)⁻¹ + ((2 * δ + 1 : ℕ) : ℝ) / Fintype.card F := by
    push_cast
    ring
  linarith [dist_senderEval_uniform_le (H := H) (targets := targets) hOP hOQ hnot]

/-- **False positives in the ideal-VOLE hybrid.** Some pair that is not a cell-aligned match
enters `matchOutput` with probability at most `#(non-matching pairs) * (2 * δ + 2) / |F|`. -/
theorem prob_matchOutput_falsePositive_le [DecidableEq F]
    (hOP : ActiveRowsInjective O_P δ X Y G) (hOQ : O_Q.HasSlack (2 * δ + 1)) :
    ((execDist O_P H O_Q δ X Y G targets).toOuterMeasure
        {e | ∃ p ∈ matchOutput O_P O_Q δ e X targets, p ∉ cellMatches δ X Y G}).toReal ≤
      (cellMatches δ X Y G)ᶜ.card * ((2 * δ + 2 : ℕ) / Fintype.card F) :=
  PMF.toOuterMeasure_toReal_le_card_mul _ (cellMatches δ X Y G)ᶜ
    (fun p ↦ {e | senderEval O_P O_Q δ e (X p.1) p.2 = targets p.2})
    (fun _ ⟨p, hp, hn⟩ ↦ ⟨p, Finset.mem_compl.2 hn, (Finset.mem_filter.1 hp).2⟩)
    fun _ hp ↦ prob_senderEval_eq_le hOP hOQ (Finset.mem_compl.1 hp) _

end Soundness

/-! ### A concrete instance -/

section Witness

local instance : Fact (Nat.Prime 29) := ⟨by norm_num⟩

/-- A key hash into `ZMod 29` separating all keys of the instance below. -/
private def witnessHash (p : CellKey 2) : ZMod 29 :=
  ((5 * p.cell 0 + 11 * p.cell 1 + p.coord : ℤ) : ZMod 29)

/-- The first-layer polynomial OKVS over `ZMod 29` with two slots, keyed through `witnessHash`. -/
private def witnessOP : LinearOKVS (CellKey 2) (ZMod 29) 2 where
  row p j := witnessHash p ^ (j : ℕ)

/-- The first-layer rows of the instance separate its active keys. -/
private theorem witnessOP_activeRowsInjective :
    ActiveRowsInjective witnessOP 1 ![![0, 0], ![4, 4]] ![![1, 1], ![2, 2]] ![0, 0] := by
  intro j k₁ hk₁ k₂ hk₂ hrow
  have hh : witnessHash k₁ = witnessHash k₂ := by
    simpa [witnessOP] using congrFun hrow 1
  clear hrow
  rw [CellKey.ext_iff]
  revert hh
  rcases hk₁ with ⟨a, rfl⟩ | ⟨⟨k, i⟩, rfl⟩ <;> rcases hk₂ with ⟨b, rfl⟩ | ⟨⟨k', i'⟩, rfl⟩ <;>
    decide +revert

/-- Non-vacuity: for `d = 2`, `δ = 1` over `ZMod 29`, the sender points `(0, 0), (4, 4)` and the
queries `(1, 1), (2, 2)` (both in cell `(0, 0)`), with quadratic `H`, nonzero VOLE key `Δ = 1`,
and a four-slot polynomial OKVS in the second layer:
1. some supported execution with `(e.vole 0).delta ≠ 0` has right inverses in both layers, so the
   first sender point evaluates the first query to its target `7`, and this pair is the only true
   match;
2. both soundness hypotheses hold, and the false-positive bound is `3 * 4 / 29 < 1`. -/
private example :
    let H : CellKey 2 → ZMod 29 := fun k ↦ witnessHash k ^ 2
    (∃ e ∈ (execDist witnessOP H (vandermondeOKVS (ZMod 29) 4) 1 ![![0, 0], ![4, 4]]
        ![![1, 1], ![2, 2]] ![0, 0] ![7, 13]).support,
      (e.vole 0).delta ≠ 0 ∧
      senderEval witnessOP (vandermondeOKVS (ZMod 29) 4) 1 e ![0, 0] 0 = 7) ∧
    cellMatches 1 ![![0, 0], ![4, 4]] ![![1, 1], ![2, 2]] ![0, 0] = {(0, 0)} ∧
    ((execDist witnessOP H (vandermondeOKVS (ZMod 29) 4) 1 ![![0, 0], ![4, 4]]
        ![![1, 1], ![2, 2]] ![0, 0] ![7, 13]).toOuterMeasure
      {e | ∃ p ∈ matchOutput witnessOP (vandermondeOKVS (ZMod 29) 4) 1 e ![![0, 0], ![4, 4]]
        ![7, 13], p ∉ cellMatches 1 ![![0, 0], ![4, 4]] ![![1, 1], ![2, 2]] ![0, 0]}).toReal ≤
      12 / 29 := by
  intro H
  set X : Fin 2 → Fin 2 → ℤ := ![![0, 0], ![4, 4]]
  set Y : Fin 2 → Fin 2 → ℤ := ![![1, 1], ![2, 2]]
  set G : Fin 2 → Fin 2 → ℤ := ![0, 0]
  have hmatch : cellMatches 1 X Y G = {(0, 0)} := by decide
  refine ⟨?_, hmatch, (prob_matchOutput_falsePositive_le witnessOP_activeRowsInjective
    (vandermondeOKVS_hasSlack le_rfl)).trans_eq ?_⟩
  swap
  · rw [hmatch, ZMod.card]
    norm_num [Finset.card_compl]
  have hP (j : Fin 2) :
      ∃ M : Matrix (Fin 2) (Fin 2) (ZMod 29), witnessOP.rowMatrix (senderCellKeys 1 X j) * M = 1 :=
    vandermondeOKVS_exists_rightInv (keys := witnessHash ∘ senderCellKeys 1 X j)
      (by fin_cases j <;> decide) le_rfl
  let P : Fin 2 → Fin 2 → ZMod 29 := fun _ ↦ ![0, 20]
  have hPs : P ∈ (PMF.pi fun j ↦
      let M := witnessOP.rowMatrix (senderCellKeys 1 X j)
      encodeDist M (rightInvOrZero M) (H ∘ senderCellKeys 1 X j)).support :=
    (PMF.mem_support_pi_iff _ _).2 fun j ↦
      (mem_support_encodeDist_iff (mul_rightInvOrZero (hP j)) _ _).2 (by fin_cases j <;> decide)
  let c : Fin 2 → VOLECorrelation (ZMod 29) 2 := fun _ ↦ voleSample ![3, 5] ![0, 1] 1
  have hc : c ∈ (PMF.pi fun _ ↦ voleIdealDist (ZMod 29) 2).support :=
    (PMF.mem_support_pi_iff _ _).2 fun _ ↦
      (mem_support_voleIdealDist_iff _).2 (valid_voleSample _ _ _)
  obtain ⟨sq, hsq⟩ := (PMF.pi fun k ↦ queryDist witnessOP H
    (vandermondeOKVS (ZMod 29) 4) 1 (Y k) (G k) (![7, 13] k) P c).support_nonempty
  let e : FuzzyVOLEExec (ZMod 29) 2 2 4 2 := ⟨P, c, fun k ↦ (sq k).1, fun k ↦ (sq k).2⟩
  have he : e ∈ (execDist witnessOP H (vandermondeOKVS (ZMod 29) 4) 1 X Y G ![7, 13]).support :=
    (PMF.mem_support_bind_iff _ _ _).2 ⟨(P, c), (PMF.mem_support_bind_iff _ _ _).2
      ⟨P, hPs, (PMF.mem_support_map_iff _ _ _).2 ⟨c, hc, rfl⟩⟩,
      (PMF.mem_support_map_iff _ _ _).2 ⟨sq, hsq, rfl⟩⟩
  have hQ (j : Fin 2) : ∃ M : Matrix (Fin 4) (Fin 3) (ZMod 29),
      (vandermondeOKVS (ZMod 29) 4).rowMatrix
      (receiverOPRFKeys witnessOP H 1 (e.vole j) (e.storeP j) (G 0) (Y 0 j)) * M = 1 := by
    have hkeys : receiverOPRFKeys witnessOP H 1 (e.vole j) (e.storeP j) (G 0) (Y 0 j) =
        fun i ↦ 21 * witnessHash ⟨G 0, coordWindow 1 (Y 0 j) i⟩ -
          witnessHash ⟨G 0, coordWindow 1 (Y 0 j) i⟩ ^ 2 := by
      funext i
      simp only [e, c, P, H, receiverOPRFKeys, senderOPRF_eq _ _ (valid_voleSample _ _ _),
        receiverOPRF, LinearOKVS.decode, witnessOP, dotProduct, Fin.sum_univ_two, Matrix.cons_val,
        voleSample_v, voleSample_delta, Fin.val_zero, pow_zero, Fin.val_one, pow_one]
      ring
    rw [hkeys]
    exact vandermondeOKVS_exists_rightInv (by fin_cases j <;> decide) (by norm_num)
  exact ⟨e, he, by simp [e, c],
    senderEval_eq_of_mem_support (a := 0) he (by decide) (by decide) hP hQ⟩

end Witness

end Cslib.Crypto.Protocols.FuzzyVOLEPSI
