/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.PoweringCircuit.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Data.Finset.Lattice.Fold

import CslibFrontier.Foundations.Data.Finset.CardCover
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Data.List.MinMax

/-!
# Structural measures, predicates, constructors, and transformations for `PoweringCircuit`

Size, wire, fan-in, depth, product-depth, alternating-depth, and syntactic total-degree measures
for `Cslib.Circuits.Arithmetic.PoweringCircuit`; depth-hierarchy and total-degree bounds;
structural predicates (`IsStandardSumProd`, `IsStrictAlt`, `HasPosExponents`, `IsSimple`); leaf
constructors (`constCircuit`, `varCircuit`); and transformations (`mapRing`, `renameVars`,
`assignVars`).
-/

public section

namespace Cslib.Circuits.Arithmetic

namespace PoweringCircuit

universe u v w u' v'

variable {R : Type u} {S : Type u'} {σ : Type v} {τ : Type v'}

/-! ### Structural measures -/

/-- Number of internal operation gates (`.sum` and `.prodPow`) in `C`. -/
def internalGateCount (C : PoweringCircuit R σ) : ℕ :=
  (Finset.univ.filter fun k : Fin C.numNodes => (C.gates k).isInternal).card

/-- Number of non-sum internal gates (`.prodPow`) in `C`. -/
def nonSumGateCount (C : PoweringCircuit R σ) : ℕ :=
  (Finset.univ.filter fun k : Fin C.numNodes => (C.gates k).isProdPow).card

/-- Number of non-additive (non-`.sum`) nodes in `C`, counting `.const`, `.var`, and `.prodPow`
nodes. -/
def nonAddSize (C : PoweringCircuit R σ) : ℕ :=
  (Finset.univ.filter fun k : Fin C.numNodes => !(C.gates k).isSum).card

/-- Total number of incoming wires across all gates of `C`. -/
def wireCount (C : PoweringCircuit R σ) : ℕ :=
  ∑ k : Fin C.numNodes, (C.gates k).wireCount

/-- Maximum effective fan-in across all gates of `C` (wire count for `.sum`; maximum of wire count
and exponent sum for `.prodPow`). -/
def altFanIn (C : PoweringCircuit R σ) : ℕ :=
  Finset.univ.sup fun k : Fin C.numNodes => (C.gates k).effFanIn

section Measures

variable (C : PoweringCircuit R σ)

/-- Longest path of internal gates (`.sum` or `.prodPow`) from node `k` to a leaf. Leaves have
depth `0`. -/
def nodeDepth (k : Fin C.numNodes) : ℕ :=
  C.foldNodes (fun k prev =>
    if (C.gates k).isInternal then ((C.gates k).wireTargets.map prev).foldr max 0 + 1 else 0) k

/-- Circuit depth: the depth of the designated output node. -/
def depth : ℕ :=
  C.nodeDepth C.output

/-- Maximum number of `.prodPow` gates on a path from node `k` to a leaf. -/
def nodeProdDepth (k : Fin C.numNodes) : ℕ :=
  C.foldNodes (fun k prev =>
    if (C.gates k).isProdPow then ((C.gates k).wireTargets.map prev).foldr max 0 + 1
    else ((C.gates k).wireTargets.map prev).foldr max 0) k

/-- Product/powering depth: the maximum number of `.prodPow` gates on a path from `C.output` to a
leaf. -/
def prodDepth : ℕ :=
  C.nodeProdDepth C.output

/-- Alternating sum/product depth at node `k`: leaves have alternating depth `0`, while consecutive
gates of the same kind (`.sum` feeding `.sum`, or `.prodPow` feeding `.prodPow`) do not increase
alternating depth. -/
def nodeAltDepth (k : Fin C.numNodes) : ℕ :=
  C.foldNodes (fun k prev =>
    if (C.gates k).isSum then
      ((C.gates k).wireTargets.map fun j =>
        if (C.gates ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).isSum then prev j else prev j + 1).foldr
        max 1
    else if (C.gates k).isProdPow then
      ((C.gates k).wireTargets.map fun j =>
        if (C.gates ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).isProdPow then prev j
        else prev j + 1).foldr max 1
    else 0) k

/-- Alternating depth of `C`: the alternating depth of its designated output node. -/
def altDepth : ℕ :=
  C.nodeAltDepth C.output

/-- Syntactic upper bound on the total degree of the polynomial computed at node `k`. -/
def nodeDegreeBound (k : Fin C.numNodes) : ℕ :=
  C.foldNodes (fun k prev =>
    match C.gates k with
    | .const _ => 0
    | .var _ => 1
    | .sum _ wires => (wires.map fun p => prev p.fst).foldr max 0
    | .prodPow _ wires => (wires.map fun p => p.snd * prev p.fst).sum) k

/-- Syntactic total-degree bound of `C` at its designated output node. -/
def totalDegreeBound : ℕ :=
  C.nodeDegreeBound C.output

theorem internalGateCount_eq :
    C.internalGateCount =
      (Finset.univ.filter fun k : Fin C.numNodes => (C.gates k).isInternal).card := by rfl

theorem nonSumGateCount_eq :
    C.nonSumGateCount =
      (Finset.univ.filter fun k : Fin C.numNodes => (C.gates k).isProdPow).card := by rfl

theorem nonAddSize_eq :
    C.nonAddSize =
      (Finset.univ.filter fun k : Fin C.numNodes => !(C.gates k).isSum).card := by rfl

theorem wireCount_eq :
    C.wireCount = ∑ k : Fin C.numNodes, (C.gates k).wireCount := by rfl

theorem altFanIn_eq :
    C.altFanIn = Finset.univ.sup fun k : Fin C.numNodes => (C.gates k).effFanIn := by rfl

theorem internalGateCount_le_numNodes : C.internalGateCount ≤ C.numNodes :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

theorem nonSumGateCount_le_internalGateCount : C.nonSumGateCount ≤ C.internalGateCount :=
  Finset.card_filter_le_card_filter fun k _ hk => by cases h : C.gates k <;> simp [h] at hk ⊢

theorem nonSumGateCount_le_nonAddSize : C.nonSumGateCount ≤ C.nonAddSize :=
  Finset.card_filter_le_card_filter fun k _ hk => by cases h : C.gates k <;> simp [h] at hk ⊢

theorem nonAddSize_le_numNodes : C.nonAddSize ≤ C.numNodes :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

theorem effFanIn_le_altFanIn (k : Fin C.numNodes) : (C.gates k).effFanIn ≤ C.altFanIn :=
  Finset.le_sup (f := fun j : Fin C.numNodes => (C.gates j).effFanIn) (Finset.mem_univ k)

theorem wireCount_gate_le_altFanIn (k : Fin C.numNodes) : (C.gates k).wireCount ≤ C.altFanIn :=
  (C.gates k).wireCount_le_effFanIn.trans (C.effFanIn_le_altFanIn k)

theorem exponentSum_le_altFanIn {k : Fin C.numNodes} {s : R} {wires : List (Fin k.val × ℕ)}
    (hk : C.gates k = .prodPow s wires) :
    (wires.map Prod.snd).sum ≤ C.altFanIn :=
  (show (wires.map Prod.snd).sum ≤ (C.gates k).effFanIn by simp [hk]).trans
    (C.effFanIn_le_altFanIn k)

/-- Total wire count is at most `internalGateCount * altFanIn`. -/
theorem wireCount_le_internalGateCount_mul_altFanIn :
    C.wireCount ≤ C.internalGateCount * C.altFanIn := by
  have hfilt : ∑ k : Fin C.numNodes, (C.gates k).wireCount =
      ∑ k ∈ Finset.univ.filter (fun k : Fin C.numNodes => (C.gates k).isInternal),
        (C.gates k).wireCount :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true] at hk
      cases hg : C.gates k <;> simp [hg] at hk ⊢).symm
  rw [wireCount_eq, internalGateCount_eq, hfilt]
  exact (Finset.sum_le_card_nsmul _ _ C.altFanIn fun k _ => C.wireCount_gate_le_altFanIn k).trans_eq
    (smul_eq_mul _ _)

theorem depth_eq : C.depth = C.nodeDepth C.output := by rfl

theorem prodDepth_eq : C.prodDepth = C.nodeProdDepth C.output := by rfl

theorem altDepth_eq : C.altDepth = C.nodeAltDepth C.output := by rfl

theorem totalDegreeBound_eq : C.totalDegreeBound = C.nodeDegreeBound C.output := by rfl

theorem nodeDepth_const {k : Fin C.numNodes} {c : R} (hk : C.gates k = .const c) :
    C.nodeDepth k = 0 :=
  (C.foldNodes_eq _ k).trans (by simp [hk])

theorem nodeDepth_var {k : Fin C.numNodes} {x : σ} (hk : C.gates k = .var x) :
    C.nodeDepth k = 0 :=
  (C.foldNodes_eq _ k).trans (by simp [hk])

theorem nodeDepth_sum {k : Fin C.numNodes} {c : R} {wires : List (Fin k.val × R)}
    (hk : C.gates k = .sum c wires) :
    C.nodeDepth k =
      (wires.map fun p => C.nodeDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).foldr max 0 +
        1 :=
  (C.foldNodes_eq _ k).trans (by simp [hk, List.map_map, Function.comp_def, nodeDepth])

theorem nodeDepth_prodPow {k : Fin C.numNodes} {s : R} {wires : List (Fin k.val × ℕ)}
    (hk : C.gates k = .prodPow s wires) :
    C.nodeDepth k =
      (wires.map fun p => C.nodeDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).foldr max 0 +
        1 :=
  (C.foldNodes_eq _ k).trans (by simp [hk, List.map_map, Function.comp_def, nodeDepth])

theorem nodeProdDepth_const {k : Fin C.numNodes} {c : R} (hk : C.gates k = .const c) :
    C.nodeProdDepth k = 0 :=
  (C.foldNodes_eq _ k).trans (by simp [hk])

theorem nodeProdDepth_var {k : Fin C.numNodes} {x : σ} (hk : C.gates k = .var x) :
    C.nodeProdDepth k = 0 :=
  (C.foldNodes_eq _ k).trans (by simp [hk])

theorem nodeProdDepth_sum {k : Fin C.numNodes} {c : R} {wires : List (Fin k.val × R)}
    (hk : C.gates k = .sum c wires) :
    C.nodeProdDepth k =
      (wires.map fun p => C.nodeProdDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).foldr
        max 0 :=
  (C.foldNodes_eq _ k).trans (by simp [hk, List.map_map, Function.comp_def, nodeProdDepth])

theorem nodeProdDepth_prodPow {k : Fin C.numNodes} {s : R} {wires : List (Fin k.val × ℕ)}
    (hk : C.gates k = .prodPow s wires) :
    C.nodeProdDepth k =
      (wires.map fun p => C.nodeProdDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).foldr
        max 0 + 1 :=
  (C.foldNodes_eq _ k).trans (by simp [hk, List.map_map, Function.comp_def, nodeProdDepth])

theorem nodeAltDepth_const {k : Fin C.numNodes} {c : R} (hk : C.gates k = .const c) :
    C.nodeAltDepth k = 0 :=
  (C.foldNodes_eq _ k).trans (by simp [hk])

theorem nodeAltDepth_var {k : Fin C.numNodes} {x : σ} (hk : C.gates k = .var x) :
    C.nodeAltDepth k = 0 :=
  (C.foldNodes_eq _ k).trans (by simp [hk])

theorem nodeAltDepth_sum {k : Fin C.numNodes} {c : R} {wires : List (Fin k.val × R)}
    (hk : C.gates k = .sum c wires) :
    C.nodeAltDepth k =
      (wires.map fun p =>
        if (C.gates ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).isSum then
          C.nodeAltDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩
        else C.nodeAltDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ + 1).foldr max 1 :=
  (C.foldNodes_eq _ k).trans (by simp [hk, List.map_map, Function.comp_def, nodeAltDepth])

theorem nodeAltDepth_prodPow {k : Fin C.numNodes} {s : R} {wires : List (Fin k.val × ℕ)}
    (hk : C.gates k = .prodPow s wires) :
    C.nodeAltDepth k =
      (wires.map fun p =>
        if (C.gates ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).isProdPow then
          C.nodeAltDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩
        else C.nodeAltDepth ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ + 1).foldr max 1 :=
  (C.foldNodes_eq _ k).trans (by simp [hk, List.map_map, Function.comp_def, nodeAltDepth])

theorem nodeDegreeBound_const {k : Fin C.numNodes} {c : R} (hk : C.gates k = .const c) :
    C.nodeDegreeBound k = 0 :=
  (C.foldNodes_eq _ k).trans (by simp [hk])

theorem nodeDegreeBound_var {k : Fin C.numNodes} {x : σ} (hk : C.gates k = .var x) :
    C.nodeDegreeBound k = 1 :=
  (C.foldNodes_eq _ k).trans (by simp [hk])

theorem nodeDegreeBound_sum {k : Fin C.numNodes} {c : R} {wires : List (Fin k.val × R)}
    (hk : C.gates k = .sum c wires) :
    C.nodeDegreeBound k =
      (wires.map fun p => C.nodeDegreeBound ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).foldr
        max 0 :=
  (C.foldNodes_eq _ k).trans (by simp [hk, nodeDegreeBound])

theorem nodeDegreeBound_prodPow {k : Fin C.numNodes} {s : R} {wires : List (Fin k.val × ℕ)}
    (hk : C.gates k = .prodPow s wires) :
    C.nodeDegreeBound k =
      (wires.map fun p =>
        p.snd * C.nodeDegreeBound ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).sum :=
  (C.foldNodes_eq _ k).trans (by simp [hk, nodeDegreeBound])

/-! ### Depth-hierarchy and total-degree bounds -/

/-- Linear upper bound on a seeded `foldr max` of a mapped list. -/
private theorem foldr_max_map_le_linear {α : Type*} {l : List α} {f g : α → ℕ} {b k c : ℕ}
    (hb : b ≤ c) (h : ∀ x ∈ l, f x ≤ k * g x + c) :
    (l.map f).foldr max b ≤ k * (l.map g).foldr max 0 + c := by
  induction l with
  | nil => simp [hb]
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact max_le
      ((h hd List.mem_cons_self).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left k (le_max_left _ _)) c))
      ((ih fun x hx => h x (List.mem_cons_of_mem _ hx)).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left k (le_max_right _ _)) c))

/-- Product depth is bounded by circuit depth at every node. -/
theorem nodeProdDepth_le_nodeDepth (k : Fin C.numNodes) : C.nodeProdDepth k ≤ C.nodeDepth k := by
  induction k using C.node_induction with
  | step k ih =>
    rw [nodeProdDepth, foldNodes_eq, nodeDepth, foldNodes_eq]
    have hmono : ((C.gates k).wireTargets.map fun j =>
          C.nodeProdDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).foldr max 0 ≤
        ((C.gates k).wireTargets.map fun j =>
          C.nodeDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩).foldr max 0 :=
      (List.foldr_map_max_le_iff _).mpr fun j hj =>
        (ih j).trans (List.le_max_of_le (List.mem_map_of_mem hj) le_rfl)
    simp only [nodeProdDepth, nodeDepth] at hmono
    cases hk : C.gates k <;> simp [hk] at hmono ⊢ <;> omega

/-- Product depth is at most circuit depth. -/
theorem prodDepth_le_depth : C.prodDepth ≤ C.depth :=
  C.nodeProdDepth_le_nodeDepth C.output

/-- Alternating depth is bounded by circuit depth at every node. -/
theorem nodeAltDepth_le_nodeDepth (k : Fin C.numNodes) : C.nodeAltDepth k ≤ C.nodeDepth k := by
  induction k using C.node_induction with
  | step k ih =>
    rw [nodeAltDepth, foldNodes_eq, nodeDepth, foldNodes_eq]
    cases hk : C.gates k with
    | const _ | var _ => simp
    | sum _ _ | prodPow _ _ =>
      simp only [PoweringGate.isSum_sum, PoweringGate.isSum_prodPow,
        PoweringGate.isProdPow_prodPow, PoweringGate.isInternal_sum,
        PoweringGate.isInternal_prodPow, Bool.false_eq_true, ↓reduceIte]
      simpa only [one_mul] using foldr_max_map_le_linear (k := 1) (c := 1) le_rfl fun j _ => by
        have hih : C.foldNodes _ ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ ≤
            C.foldNodes _ ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ := ih j
        split_ifs <;> omega

/-- Alternating depth is at most circuit depth. -/
theorem altDepth_le_depth : C.altDepth ≤ C.depth :=
  C.nodeAltDepth_le_nodeDepth C.output

private theorem nodeAltDepth_le_prodDepth_bound (k : Fin C.numNodes) :
    C.nodeAltDepth k ≤ 2 * C.nodeProdDepth k + if (C.gates k).isSum then 1 else 0 := by
  induction k using C.node_induction with
  | step k ih =>
    cases hk : C.gates k with
    | const _ => simp [C.nodeAltDepth_const hk]
    | var _ => simp [C.nodeAltDepth_var hk]
    | sum _ wires =>
      rw [C.nodeAltDepth_sum hk, C.nodeProdDepth_sum hk]
      simp only [PoweringGate.isSum_sum, ↓reduceIte]
      refine foldr_max_map_le_linear (l := wires) (k := 2) (c := 1) le_rfl fun p _ => ?_
      have hih := ih p.fst
      split_ifs at hih ⊢ <;> omega
    | prodPow _ wires =>
      rw [C.nodeAltDepth_prodPow hk, C.nodeProdDepth_prodPow hk]
      simp only [PoweringGate.isSum_prodPow, Bool.false_eq_true, ↓reduceIte, add_zero,
        Nat.mul_add, Nat.mul_one]
      refine foldr_max_map_le_linear (l := wires) (k := 2) (c := 2) (by decide) fun p _ => ?_
      have hih := ih p.fst
      cases hpg : C.gates ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ <;> simp [hpg] at hih ⊢ <;>
        omega

/-- Alternating depth is at most `2 * prodDepth + 1` at every node. -/
theorem nodeAltDepth_le_two_mul_nodeProdDepth_add_one (k : Fin C.numNodes) :
    C.nodeAltDepth k ≤ 2 * C.nodeProdDepth k + 1 := by
  have h := C.nodeAltDepth_le_prodDepth_bound k
  split_ifs at h <;> omega

/-- Alternating depth is at most `2 * prodDepth + 1`. -/
theorem altDepth_le_two_mul_prodDepth_add_one : C.altDepth ≤ 2 * C.prodDepth + 1 :=
  C.nodeAltDepth_le_two_mul_nodeProdDepth_add_one C.output

end Measures

private theorem totalDegree_list_sum_le [CommSemiring R] {l : List (MvPolynomial σ R)} {d : ℕ}
    (h : ∀ p ∈ l, p.totalDegree ≤ d) : l.sum.totalDegree ≤ d := by
  induction l with
  | nil => total_degree [List.sum_nil]
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    have hps := ih fun q hq => h q (List.mem_cons_of_mem _ hq)
    total_degree [List.sum_cons]

/-- The total degree of the polynomial computed at node `k` is bounded by `C.nodeDegreeBound k`. -/
theorem totalDegree_evalNode_le [CommSemiring R] (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.evalNode k).totalDegree ≤ C.nodeDegreeBound k := by
  induction k using C.node_induction with
  | step k ih =>
    cases hk : C.gates k with
    | const c => total_degree [C.evalNode_const hk, C.nodeDegreeBound_const hk]
    | var x => total_degree [C.evalNode_var hk, C.nodeDegreeBound_var hk]
    | sum c wires =>
      total_degree [C.evalNode_sum hk, C.nodeDegreeBound_sum hk]
      refine totalDegree_list_sum_le fun q hq => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
      total_degree
      exact List.le_max_of_le (List.mem_map_of_mem hp) le_rfl
    | prodPow s wires =>
      total_degree [C.evalNode_prodPow hk, C.nodeDegreeBound_prodPow hk]
      refine (MvPolynomial.totalDegree_list_prod _).trans ?_
      rw [List.map_map]
      refine List.sum_le_sum fun p _ => ?_
      dsimp only [Function.comp_def]
      have hih := ih p.fst
      total_degree

/-- The total degree of the polynomial computed by `C` is at most `C.totalDegreeBound`. -/
theorem totalDegree_eval_le [CommSemiring R] (C : PoweringCircuit R σ) :
    C.eval.totalDegree ≤ C.totalDegreeBound := by
  simpa only [eval_eq, totalDegreeBound_eq] using C.totalDegree_evalNode_le C.output

/-- Syntactic degree bound at node `k` is at most `(max 1 C.altFanIn) ^ C.nodeProdDepth k`. -/
theorem nodeDegreeBound_le_pow_nodeProdDepth (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    C.nodeDegreeBound k ≤ (max 1 C.altFanIn) ^ C.nodeProdDepth k := by
  induction k using C.node_induction with
  | step k ih =>
    have hbase : 1 ≤ max 1 C.altFanIn := le_max_left _ _
    cases hk : C.gates k with
    | const _ => simp [C.nodeDegreeBound_const hk]
    | var _ => rw [C.nodeDegreeBound_var hk, C.nodeProdDepth_var hk, pow_zero]
    | sum _ wires =>
      rw [C.nodeDegreeBound_sum hk, C.nodeProdDepth_sum hk, List.foldr_map_max_le_iff]
      exact fun p hp => (ih p.fst).trans
        (Nat.pow_le_pow_right hbase (List.le_max_of_le (List.mem_map_of_mem hp) le_rfl))
    | prodPow _ wires =>
      rw [C.nodeDegreeBound_prodPow hk, C.nodeProdDepth_prodPow hk, pow_succ']
      set m := (wires.map fun q =>
        C.nodeProdDepth ⟨q.fst.val, Nat.lt_trans q.fst.isLt k.isLt⟩).foldr max 0
      refine (List.sum_le_sum (g := fun p => p.snd * (max 1 C.altFanIn) ^ m) fun p hp =>
        Nat.mul_le_mul_left p.snd <| (ih p.fst).trans (Nat.pow_le_pow_right hbase
          (List.le_max_of_le (List.mem_map_of_mem hp) le_rfl))).trans ?_
      rw [List.sum_map_mul_right]
      exact Nat.mul_le_mul_right _ ((C.exponentSum_le_altFanIn hk).trans (le_max_right _ _))

/-- Circuit degree bound is at most `(max 1 C.altFanIn) ^ C.prodDepth`. -/
theorem totalDegreeBound_le_pow_prodDepth (C : PoweringCircuit R σ) :
    C.totalDegreeBound ≤ (max 1 C.altFanIn) ^ C.prodDepth :=
  C.nodeDegreeBound_le_pow_nodeProdDepth C.output

/-- Total degree of `C.eval` is at most `(max 1 C.altFanIn) ^ C.prodDepth`. -/
theorem totalDegree_eval_le_pow_prodDepth [CommSemiring R] (C : PoweringCircuit R σ) :
    C.eval.totalDegree ≤ (max 1 C.altFanIn) ^ C.prodDepth :=
  C.totalDegree_eval_le.trans C.totalDegreeBound_le_pow_prodDepth

/-! ### Structural predicates -/

/-- A powering circuit is *standard sum-product* (`Σ`/`Π` without powering or affine shifts) when
every `.sum` gate has `constTerm = 0` and every `.prodPow` gate has `scale = 1` and all wire
exponents equal to `1`. -/
def IsStandardSumProd [Zero R] [One R] (C : PoweringCircuit R σ) : Prop :=
  ∀ k : Fin C.numNodes,
    match C.gates k with
    | .const _ | .var _ => True
    | .sum c _ => c = 0
    | .prodPow s wires => s = 1 ∧ ∀ p ∈ wires, p.snd = 1

theorem isStandardSumProd_iff [Zero R] [One R] (C : PoweringCircuit R σ) :
    C.IsStandardSumProd ↔
      (∀ (k : Fin C.numNodes) (c : R) (wires : List (Fin k.val × R)),
        C.gates k = .sum c wires → c = 0) ∧
      (∀ (k : Fin C.numNodes) (s : R) (wires : List (Fin k.val × ℕ)),
        C.gates k = .prodPow s wires → s = 1 ∧ ∀ p ∈ wires, p.snd = 1) := by
  refine ⟨fun h => ⟨fun k _ _ hk => by simpa [hk] using h k,
      fun k _ _ hk => by simpa [hk] using h k⟩, fun ⟨hs, hp⟩ k => ?_⟩
  cases hk : C.gates k with
  | const _ | var _ => trivial
  | sum c wires => exact hs k c wires hk
  | prodPow s wires => exact hp k s wires hk

/-- A powering circuit is *strictly alternating* when `.sum` gates wire only to non-`.sum` nodes
and `.prodPow` gates wire only to non-`.prodPow` nodes. -/
def IsStrictAlt (C : PoweringCircuit R σ) : Prop :=
  ∀ k : Fin C.numNodes,
    match C.gates k with
    | .const _ | .var _ => True
    | .sum _ wires =>
      ∀ p ∈ wires, (C.gates ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).isSum = false
    | .prodPow _ wires =>
      ∀ p ∈ wires, (C.gates ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).isProdPow = false

theorem isStrictAlt_iff (C : PoweringCircuit R σ) :
    C.IsStrictAlt ↔
      (∀ (k : Fin C.numNodes) (c : R) (wires : List (Fin k.val × R)),
        C.gates k = .sum c wires →
        ∀ p ∈ wires, (C.gates ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).isSum = false) ∧
      (∀ (k : Fin C.numNodes) (s : R) (wires : List (Fin k.val × ℕ)),
        C.gates k = .prodPow s wires →
        ∀ p ∈ wires, (C.gates ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).isProdPow = false) := by
  refine ⟨fun h => ⟨fun k _ _ hk => by simpa [hk] using h k,
      fun k _ _ hk => by simpa [hk] using h k⟩, fun ⟨hs, hp⟩ k => ?_⟩
  cases hk : C.gates k with
  | const _ | var _ => trivial
  | sum c wires => exact hs k c wires hk
  | prodPow s wires => exact hp k s wires hk

/-- Every `.prodPow` wire in `C` has a positive (`≥ 1`) exponent. -/
def HasPosExponents (C : PoweringCircuit R σ) : Prop :=
  ∀ k : Fin C.numNodes,
    match C.gates k with
    | .prodPow _ wires => ∀ p ∈ wires, 1 ≤ p.snd
    | _ => True

theorem hasPosExponents_iff (C : PoweringCircuit R σ) :
    C.HasPosExponents ↔
      ∀ (k : Fin C.numNodes) (s : R) (wires : List (Fin k.val × ℕ)),
        C.gates k = .prodPow s wires → ∀ p ∈ wires, 1 ≤ p.snd := by
  refine ⟨fun h k _ _ hk => by simpa [hk] using h k, fun h k => ?_⟩
  cases hk : C.gates k with
  | prodPow s wires => exact h k s wires hk
  | const _ | var _ | sum _ _ => trivial

/-- Every standard sum-product circuit has positive exponents. -/
theorem IsStandardSumProd.hasPosExponents [Zero R] [One R] {C : PoweringCircuit R σ}
    (h : C.IsStandardSumProd) : C.HasPosExponents :=
  (hasPosExponents_iff C).mpr fun k s wires hk p hp =>
    ((((isStandardSumProd_iff C).mp h).right k s wires hk).right p hp).ge

/-- A powering circuit is *simple* when every gate has pairwise distinct wire targets (no parallel
edges). -/
def IsSimple (C : PoweringCircuit R σ) : Prop :=
  ∀ k : Fin C.numNodes, (C.gates k).wireTargets.Nodup

theorem isSimple_iff (C : PoweringCircuit R σ) :
    C.IsSimple ↔ ∀ k : Fin C.numNodes, (C.gates k).wireTargets.Nodup := by rfl

/-- In a simple powering circuit, node `k` reads at most `k.val` wires. -/
theorem wireCount_gate_le_idx_of_isSimple {C : PoweringCircuit R σ} (h : C.IsSimple)
    (k : Fin C.numNodes) : (C.gates k).wireCount ≤ k.val := by
  rw [← PoweringGate.length_wireTargets]
  simpa using (h k).length_le_card

private theorem foldr_max_alt_eq_depth {α : Type*} {l : List α} {same : α → Bool}
    {alt dep : α → ℕ} (hsame : ∀ x ∈ l, same x = false) (h : ∀ x ∈ l, alt x = dep x) :
    (l.map fun x => if same x then alt x else alt x + 1).foldr max 1 =
      (l.map dep).foldr max 0 + 1 := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, List.foldr_cons, hsame hd List.mem_cons_self, Bool.false_eq_true,
      ↓reduceIte, h hd List.mem_cons_self,
      ih (fun x hx => hsame x (List.mem_cons_of_mem _ hx))
        (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    omega

/-- In a strictly alternating circuit, alternating depth equals depth at every node. -/
theorem nodeAltDepth_eq_nodeDepth_of_isStrictAlt {C : PoweringCircuit R σ} (h : C.IsStrictAlt)
    (k : Fin C.numNodes) : C.nodeAltDepth k = C.nodeDepth k := by
  induction k using C.node_induction with
  | step k ih =>
    cases hk : C.gates k with
    | const _ => rw [C.nodeAltDepth_const hk, C.nodeDepth_const hk]
    | var _ => rw [C.nodeAltDepth_var hk, C.nodeDepth_var hk]
    | sum c wires =>
      rw [C.nodeAltDepth_sum hk, C.nodeDepth_sum hk]
      exact foldr_max_alt_eq_depth (((isStrictAlt_iff C).mp h).left k c wires hk) fun p _ =>
        ih p.fst
    | prodPow s wires =>
      rw [C.nodeAltDepth_prodPow hk, C.nodeDepth_prodPow hk]
      exact foldr_max_alt_eq_depth (((isStrictAlt_iff C).mp h).right k s wires hk) fun p _ =>
        ih p.fst

/-- In a strictly alternating circuit, `altDepth` equals `depth`. -/
theorem altDepth_eq_depth_of_isStrictAlt {C : PoweringCircuit R σ} (h : C.IsStrictAlt) :
    C.altDepth = C.depth :=
  C.nodeAltDepth_eq_nodeDepth_of_isStrictAlt h C.output

/-- In a strictly alternating circuit, `prodDepth ≤ altDepth`. -/
theorem prodDepth_le_altDepth_of_isStrictAlt {C : PoweringCircuit R σ} (h : C.IsStrictAlt) :
    C.prodDepth ≤ C.altDepth := by
  rw [C.altDepth_eq_depth_of_isStrictAlt h]
  exact C.prodDepth_le_depth

/-! ### Shared structural-congruence helpers for transformations -/

private theorem foldNodes_eq_of_same_gates {α : Type*} {n : ℕ}
    (g₁ : (k : Fin n) → PoweringGate R σ k.val) (o₁ : Fin n)
    (g₂ : (k : Fin n) → PoweringGate S τ k.val) (o₂ : Fin n)
    (s₁ s₂ : (k : Fin n) → (Fin k.val → α) → α)
    (hstep : ∀ k prev, s₂ k prev = s₁ k prev) (k : Fin n) :
    (⟨n, g₂, o₂⟩ : PoweringCircuit S τ).foldNodes s₂ k =
      (⟨n, g₁, o₁⟩ : PoweringCircuit R σ).foldNodes s₁ k := by
  induction k using (⟨n, g₁, o₁⟩ : PoweringCircuit R σ).node_induction with
  | step k ih =>
    rw [foldNodes_eq, foldNodes_eq, hstep]
    exact congrArg (s₁ k) (funext ih)

private theorem nodeDepth_eq_of_mapGates
    (F : ∀ {idx}, PoweringGate R σ idx → PoweringGate S τ idx)
    (C : PoweringCircuit R σ) (k : Fin C.numNodes)
    (hint : ∀ {idx} (g : PoweringGate R σ idx), (F g).isInternal = g.isInternal := by simp)
    (htgt : ∀ {idx} (g : PoweringGate R σ idx), (F g).wireTargets = g.wireTargets := by simp) :
    (⟨C.numNodes, fun k => F (C.gates k), C.output⟩ : PoweringCircuit S τ).nodeDepth k =
      C.nodeDepth k :=
  foldNodes_eq_of_same_gates _ _ _ _ _ _ (fun k _ => by simp only [hint, htgt]) k

private theorem nodeProdDepth_eq_of_mapGates
    (F : ∀ {idx}, PoweringGate R σ idx → PoweringGate S τ idx)
    (C : PoweringCircuit R σ) (k : Fin C.numNodes)
    (hpp : ∀ {idx} (g : PoweringGate R σ idx), (F g).isProdPow = g.isProdPow := by simp)
    (htgt : ∀ {idx} (g : PoweringGate R σ idx), (F g).wireTargets = g.wireTargets := by simp) :
    (⟨C.numNodes, fun k => F (C.gates k), C.output⟩ : PoweringCircuit S τ).nodeProdDepth k =
      C.nodeProdDepth k :=
  foldNodes_eq_of_same_gates _ _ _ _ _ _ (fun k _ => by simp only [hpp, htgt]) k

private theorem nodeAltDepth_eq_of_mapGates
    (F : ∀ {idx}, PoweringGate R σ idx → PoweringGate S τ idx)
    (C : PoweringCircuit R σ) (k : Fin C.numNodes)
    (hs : ∀ {idx} (g : PoweringGate R σ idx), (F g).isSum = g.isSum := by simp)
    (hpp : ∀ {idx} (g : PoweringGate R σ idx), (F g).isProdPow = g.isProdPow := by simp)
    (htgt : ∀ {idx} (g : PoweringGate R σ idx), (F g).wireTargets = g.wireTargets := by simp) :
    (⟨C.numNodes, fun k => F (C.gates k), C.output⟩ : PoweringCircuit S τ).nodeAltDepth k =
      C.nodeAltDepth k :=
  foldNodes_eq_of_same_gates _ _ _ _ _ _ (fun k _ => by simp only [hs, hpp, htgt]) k

private theorem evalNodeWith_mapGates {A : Type w} [CommSemiring A]
    (F : ∀ {idx}, PoweringGate R σ idx → PoweringGate S τ idx)
    {c₁ : R → A} {v₁ : σ → A} {c₂ : S → A} {v₂ : τ → A}
    (C : PoweringCircuit R σ) (k : Fin C.numNodes)
    (heval : ∀ {idx} (val : Fin idx → A) (g : PoweringGate R σ idx),
      (F g).evalWith c₂ v₂ val = g.evalWith c₁ v₁ val := by simp) :
    (⟨C.numNodes, fun k => F (C.gates k), C.output⟩ : PoweringCircuit S τ).evalNodeWith c₂ v₂ k =
      C.evalNodeWith c₁ v₁ k := by
  let C' : PoweringCircuit S τ := ⟨C.numNodes, fun k => F (C.gates k), C.output⟩
  induction k using C.node_induction with
  | step k ih =>
    rw [C'.evalNodeWith_eq c₂ v₂ k, C.evalNodeWith_eq c₁ v₁ k, heval]
    exact congrArg (fun val => (C.gates k).evalWith c₁ v₁ val) (funext ih)

private theorem evalNode_map_eq [CommSemiring R] [CommSemiring S]
    (ψ : MvPolynomial σ R →+* MvPolynomial τ S) (C : PoweringCircuit R σ)
    (C' : PoweringCircuit S τ) (k : Fin C.numNodes) (k' : Fin C'.numNodes)
    (heq : C'.evalNodeWith MvPolynomial.C MvPolynomial.X k' =
      C.evalNodeWith (ψ ∘ MvPolynomial.C) (ψ ∘ MvPolynomial.X) k) :
    ψ (C.evalNode k) = C'.evalNode k' := by
  rw [← MvPolynomial.eval₂_eta (C.evalNode k), ← MvPolynomial.eval₂_eta (C'.evalNode k'),
    C.eval₂_evalNode, C'.eval₂_evalNode, C.map_evalNodeWith ψ, ← heq]

/-! ### Leaf constructors (`constCircuit`, `varCircuit`) -/

/-- A single-node powering circuit outputting the constant scalar `c`. -/
@[expose] def constCircuit (c : R) : PoweringCircuit R σ where
  numNodes := 1
  gates _ := .const c
  output := ⟨0, Nat.zero_lt_one⟩

/-- A single-node powering circuit outputting the variable `x`. -/
@[expose] def varCircuit (x : σ) : PoweringCircuit R σ where
  numNodes := 1
  gates _ := .var x
  output := ⟨0, Nat.zero_lt_one⟩

@[simp] theorem numNodes_constCircuit (c : R) : (constCircuit (σ := σ) c).numNodes = 1 := rfl

@[simp] theorem gates_constCircuit (c : R) (k : Fin 1) :
    (constCircuit (σ := σ) c).gates k = .const c := rfl

@[simp] theorem output_constCircuit (c : R) :
    (constCircuit (σ := σ) c).output = ⟨0, Nat.zero_lt_one⟩ := rfl

@[simp] theorem eval_constCircuit [CommSemiring R] (c : R) :
    (constCircuit (σ := σ) c).eval = MvPolynomial.C c :=
  (eval_eq _).trans (evalNode_const _ rfl)

@[simp] theorem depth_constCircuit (c : R) : (constCircuit (σ := σ) c).depth = 0 :=
  nodeDepth_const _ rfl

@[simp] theorem prodDepth_constCircuit (c : R) : (constCircuit (σ := σ) c).prodDepth = 0 :=
  nodeProdDepth_const _ rfl

@[simp] theorem altDepth_constCircuit (c : R) : (constCircuit (σ := σ) c).altDepth = 0 :=
  nodeAltDepth_const _ rfl

@[simp] theorem wireCount_constCircuit (c : R) :
    (constCircuit (σ := σ) c).wireCount = 0 := by simp [wireCount_eq]

@[simp] theorem totalDegreeBound_constCircuit (c : R) :
    (constCircuit (σ := σ) c).totalDegreeBound = 0 :=
  nodeDegreeBound_const _ rfl

@[simp] theorem numNodes_varCircuit (x : σ) : (varCircuit (R := R) x).numNodes = 1 := rfl

@[simp] theorem gates_varCircuit (x : σ) (k : Fin 1) :
    (varCircuit (R := R) x).gates k = .var x := rfl

@[simp] theorem output_varCircuit (x : σ) :
    (varCircuit (R := R) x).output = ⟨0, Nat.zero_lt_one⟩ := rfl

@[simp] theorem eval_varCircuit [CommSemiring R] (x : σ) :
    (varCircuit (R := R) x).eval = MvPolynomial.X x :=
  (eval_eq _).trans (evalNode_var _ rfl)

@[simp] theorem depth_varCircuit (x : σ) : (varCircuit (R := R) x).depth = 0 :=
  nodeDepth_var _ rfl

@[simp] theorem prodDepth_varCircuit (x : σ) : (varCircuit (R := R) x).prodDepth = 0 :=
  nodeProdDepth_var _ rfl

@[simp] theorem altDepth_varCircuit (x : σ) : (varCircuit (R := R) x).altDepth = 0 :=
  nodeAltDepth_var _ rfl

@[simp] theorem wireCount_varCircuit (x : σ) :
    (varCircuit (R := R) x).wireCount = 0 := by simp [wireCount_eq]

@[simp] theorem totalDegreeBound_varCircuit (x : σ) :
    (varCircuit (R := R) x).totalDegreeBound = 1 :=
  nodeDegreeBound_var _ rfl

/-! ### Base change (`mapRing`), variable renaming (`renameVars`), specialization (`assignVars`) -/

/-- Map all scalar constants and sum-gate weights of `C` along `φ : R → S`. -/
@[expose] def mapRing (φ : R → S) (C : PoweringCircuit R σ) : PoweringCircuit S σ where
  numNodes := C.numNodes
  gates k := (C.gates k).mapRing φ
  output := C.output

section MapRing

variable (φ : R → S) (C : PoweringCircuit R σ)

@[simp] theorem numNodes_mapRing : (C.mapRing φ).numNodes = C.numNodes := rfl

@[simp] theorem gates_mapRing (k : Fin C.numNodes) :
    (C.mapRing φ).gates k = (C.gates k).mapRing φ := rfl

@[simp] theorem output_mapRing : (C.mapRing φ).output = C.output := rfl

@[simp] theorem internalGateCount_mapRing :
    (C.mapRing φ).internalGateCount = C.internalGateCount := by
  simp only [internalGateCount_eq, mapRing, PoweringGate.isInternal_mapRing]

@[simp] theorem nonSumGateCount_mapRing :
    (C.mapRing φ).nonSumGateCount = C.nonSumGateCount := by
  simp only [nonSumGateCount_eq, mapRing, PoweringGate.isProdPow_mapRing]

@[simp] theorem nonAddSize_mapRing : (C.mapRing φ).nonAddSize = C.nonAddSize := by
  simp only [nonAddSize_eq, mapRing, PoweringGate.isSum_mapRing]

@[simp] theorem wireCount_mapRing : (C.mapRing φ).wireCount = C.wireCount := by
  simp only [wireCount_eq, mapRing, PoweringGate.wireCount_mapRing]

@[simp] theorem altFanIn_mapRing : (C.mapRing φ).altFanIn = C.altFanIn := by
  simp only [altFanIn_eq, mapRing, PoweringGate.effFanIn_mapRing]

@[simp] theorem nodeDepth_mapRing (k : Fin C.numNodes) :
    (C.mapRing φ).nodeDepth k = C.nodeDepth k :=
  nodeDepth_eq_of_mapGates (PoweringGate.mapRing φ) C k

@[simp] theorem depth_mapRing : (C.mapRing φ).depth = C.depth :=
  C.nodeDepth_mapRing φ C.output

@[simp] theorem nodeProdDepth_mapRing (k : Fin C.numNodes) :
    (C.mapRing φ).nodeProdDepth k = C.nodeProdDepth k :=
  nodeProdDepth_eq_of_mapGates (PoweringGate.mapRing φ) C k

@[simp] theorem prodDepth_mapRing : (C.mapRing φ).prodDepth = C.prodDepth :=
  C.nodeProdDepth_mapRing φ C.output

@[simp] theorem nodeAltDepth_mapRing (k : Fin C.numNodes) :
    (C.mapRing φ).nodeAltDepth k = C.nodeAltDepth k :=
  nodeAltDepth_eq_of_mapGates (PoweringGate.mapRing φ) C k

@[simp] theorem altDepth_mapRing : (C.mapRing φ).altDepth = C.altDepth :=
  C.nodeAltDepth_mapRing φ C.output

@[simp] theorem nodeDegreeBound_mapRing (k : Fin C.numNodes) :
    (C.mapRing φ).nodeDegreeBound k = C.nodeDegreeBound k :=
  foldNodes_eq_of_same_gates _ _ _ _ _ _ (fun k _ => by
    cases hk : C.gates k <;> simp [hk, List.map_map, Function.comp_def]) k

@[simp] theorem totalDegreeBound_mapRing :
    (C.mapRing φ).totalDegreeBound = C.totalDegreeBound :=
  C.nodeDegreeBound_mapRing φ C.output

@[simp] theorem isStrictAlt_mapRing : (C.mapRing φ).IsStrictAlt ↔ C.IsStrictAlt := by
  simp only [isStrictAlt_iff, mapRing, PoweringGate.mapRing_eq_sum_iff,
    PoweringGate.mapRing_eq_prodPow_iff, PoweringGate.isSum_mapRing, PoweringGate.isProdPow_mapRing]
  refine ⟨fun ⟨hs, hp⟩ => ⟨fun k c ws hk p hp' =>
      hs k (φ c) _ ⟨c, ws, hk, rfl, rfl⟩ _ (List.mem_map_of_mem hp'),
      fun k s ws hk p hp' => hp k (φ s) ws ⟨s, hk, rfl⟩ p hp'⟩,
    fun ⟨hs, hp⟩ => ⟨fun k _ _ ⟨c₀, ws₀, hk, _, hws⟩ p hp' => ?_,
      fun k _ ws ⟨s₀, hk, _⟩ p hp' => hp k s₀ ws hk p hp'⟩⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (hws ▸ hp')
  exact hs k c₀ ws₀ hk q hq

@[simp] theorem hasPosExponents_mapRing : (C.mapRing φ).HasPosExponents ↔ C.HasPosExponents := by
  simp only [hasPosExponents_iff, mapRing, PoweringGate.mapRing_eq_prodPow_iff]
  exact ⟨fun h k s ws hk p hp => h k (φ s) ws ⟨s, hk, rfl⟩ p hp,
    fun h k _ ws ⟨s₀, hk, _⟩ p hp => h k s₀ ws hk p hp⟩

@[simp] theorem isSimple_mapRing : (C.mapRing φ).IsSimple ↔ C.IsSimple := by
  simp only [isSimple_iff, mapRing, PoweringGate.wireTargets_mapRing]

end MapRing

theorem IsStandardSumProd.mapRing [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    {C : PoweringCircuit R σ} (h : C.IsStandardSumProd) : (C.mapRing φ).IsStandardSumProd := by
  rw [isStandardSumProd_iff] at h ⊢
  refine ⟨fun k c ws hk => ?_, fun k s ws hk => ?_⟩
  · obtain ⟨c₀, ws₀, hg, rfl, _⟩ := PoweringGate.mapRing_eq_sum_iff.mp hk
    rw [h.left k c₀ ws₀ hg, map_zero]
  · obtain ⟨s₀, hg, rfl⟩ := PoweringGate.mapRing_eq_prodPow_iff.mp hk
    have ⟨hs₀, hw⟩ := h.right k s₀ ws hg
    exact ⟨by rw [hs₀, map_one], hw⟩

theorem evalNodeWith_mapRing {A : Type w} [CommSemiring A] (φ : R → S) (constMap : S → A)
    (varMap : σ → A) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.mapRing φ).evalNodeWith constMap varMap k = C.evalNodeWith (constMap ∘ φ) varMap k :=
  evalNodeWith_mapGates (PoweringGate.mapRing φ) C k

/-- Base change commutes with node evaluation for every semiring homomorphism `φ : R →+* S`. -/
theorem evalNode_mapRing [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    MvPolynomial.map φ (C.evalNode k) = (C.mapRing φ).evalNode k :=
  evalNode_map_eq (MvPolynomial.map φ) C (C.mapRing φ) k k
    (by simp [evalNodeWith_mapRing, Function.comp_def])

/-- Universal base-change law: `MvPolynomial.map φ C.eval = (C.mapRing φ).eval`. -/
theorem eval_mapRing [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (C : PoweringCircuit R σ) :
    MvPolynomial.map φ C.eval = (C.mapRing φ).eval := by
  simpa only [eval_eq, output_mapRing] using C.evalNode_mapRing φ C.output

/-- Rename input variables of `C` along `f : σ → τ`. -/
@[expose] def renameVars (f : σ → τ) (C : PoweringCircuit R σ) : PoweringCircuit R τ where
  numNodes := C.numNodes
  gates k := (C.gates k).renameVars f
  output := C.output

section RenameVars

variable (f : σ → τ) (C : PoweringCircuit R σ)

@[simp] theorem numNodes_renameVars : (C.renameVars f).numNodes = C.numNodes := rfl

@[simp] theorem gates_renameVars (k : Fin C.numNodes) :
    (C.renameVars f).gates k = (C.gates k).renameVars f := rfl

@[simp] theorem output_renameVars : (C.renameVars f).output = C.output := rfl

@[simp] theorem internalGateCount_renameVars :
    (C.renameVars f).internalGateCount = C.internalGateCount := by
  simp only [internalGateCount_eq, renameVars, PoweringGate.isInternal_renameVars]

@[simp] theorem nonSumGateCount_renameVars :
    (C.renameVars f).nonSumGateCount = C.nonSumGateCount := by
  simp only [nonSumGateCount_eq, renameVars, PoweringGate.isProdPow_renameVars]

@[simp] theorem nonAddSize_renameVars : (C.renameVars f).nonAddSize = C.nonAddSize := by
  simp only [nonAddSize_eq, renameVars, PoweringGate.isSum_renameVars]

@[simp] theorem wireCount_renameVars : (C.renameVars f).wireCount = C.wireCount := by
  simp only [wireCount_eq, renameVars, PoweringGate.wireCount_renameVars]

@[simp] theorem altFanIn_renameVars : (C.renameVars f).altFanIn = C.altFanIn := by
  simp only [altFanIn_eq, renameVars, PoweringGate.effFanIn_renameVars]

@[simp] theorem nodeDepth_renameVars (k : Fin C.numNodes) :
    (C.renameVars f).nodeDepth k = C.nodeDepth k :=
  nodeDepth_eq_of_mapGates (PoweringGate.renameVars f) C k

@[simp] theorem depth_renameVars : (C.renameVars f).depth = C.depth :=
  C.nodeDepth_renameVars f C.output

@[simp] theorem nodeProdDepth_renameVars (k : Fin C.numNodes) :
    (C.renameVars f).nodeProdDepth k = C.nodeProdDepth k :=
  nodeProdDepth_eq_of_mapGates (PoweringGate.renameVars f) C k

@[simp] theorem prodDepth_renameVars : (C.renameVars f).prodDepth = C.prodDepth :=
  C.nodeProdDepth_renameVars f C.output

@[simp] theorem nodeAltDepth_renameVars (k : Fin C.numNodes) :
    (C.renameVars f).nodeAltDepth k = C.nodeAltDepth k :=
  nodeAltDepth_eq_of_mapGates (PoweringGate.renameVars f) C k

@[simp] theorem altDepth_renameVars : (C.renameVars f).altDepth = C.altDepth :=
  C.nodeAltDepth_renameVars f C.output

@[simp] theorem nodeDegreeBound_renameVars (k : Fin C.numNodes) :
    (C.renameVars f).nodeDegreeBound k = C.nodeDegreeBound k :=
  foldNodes_eq_of_same_gates _ _ _ _ _ _ (fun k _ => by cases hk : C.gates k <;> simp [hk]) k

@[simp] theorem totalDegreeBound_renameVars :
    (C.renameVars f).totalDegreeBound = C.totalDegreeBound :=
  C.nodeDegreeBound_renameVars f C.output

@[simp] theorem isStrictAlt_renameVars : (C.renameVars f).IsStrictAlt ↔ C.IsStrictAlt := by
  simp only [isStrictAlt_iff, renameVars, PoweringGate.renameVars_eq_sum_iff,
    PoweringGate.renameVars_eq_prodPow_iff, PoweringGate.isSum_renameVars,
    PoweringGate.isProdPow_renameVars]

@[simp] theorem hasPosExponents_renameVars :
    (C.renameVars f).HasPosExponents ↔ C.HasPosExponents := by
  simp only [hasPosExponents_iff, renameVars, PoweringGate.renameVars_eq_prodPow_iff]

@[simp] theorem isSimple_renameVars : (C.renameVars f).IsSimple ↔ C.IsSimple := by
  simp only [isSimple_iff, renameVars, PoweringGate.wireTargets_renameVars]

end RenameVars

@[simp] theorem isStandardSumProd_renameVars [Zero R] [One R] (f : σ → τ)
    (C : PoweringCircuit R σ) : (C.renameVars f).IsStandardSumProd ↔ C.IsStandardSumProd := by
  simp only [isStandardSumProd_iff, renameVars, PoweringGate.renameVars_eq_sum_iff,
    PoweringGate.renameVars_eq_prodPow_iff]

theorem evalNodeWith_renameVars {A : Type w} [CommSemiring A] (f : σ → τ) (constMap : R → A)
    (varMap : τ → A) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.renameVars f).evalNodeWith constMap varMap k = C.evalNodeWith constMap (varMap ∘ f) k :=
  evalNodeWith_mapGates (PoweringGate.renameVars f) C k

/-- Variable renaming commutes with node evaluation. -/
theorem evalNode_renameVars [CommSemiring R] (f : σ → τ) (C : PoweringCircuit R σ)
    (k : Fin C.numNodes) : MvPolynomial.rename f (C.evalNode k) = (C.renameVars f).evalNode k :=
  evalNode_map_eq (MvPolynomial.rename f).toRingHom C (C.renameVars f) k k
    (by simp [evalNodeWith_renameVars, Function.comp_def])

/-- Variable renaming law: `MvPolynomial.rename f C.eval = (C.renameVars f).eval`. -/
theorem eval_renameVars [CommSemiring R] (f : σ → τ) (C : PoweringCircuit R σ) :
    MvPolynomial.rename f C.eval = (C.renameVars f).eval := by
  simpa only [eval_eq, output_renameVars] using C.evalNode_renameVars f C.output

/-- Simultaneously specialize variables of `C` to constants in `R` (`Sum.inl`) or renamed
variables in `τ` (`Sum.inr`). -/
@[expose] def assignVars (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) : PoweringCircuit R τ where
  numNodes := C.numNodes
  gates k := (C.gates k).assignVars g
  output := C.output

section AssignVars

variable (g : σ → R ⊕ τ) (C : PoweringCircuit R σ)

@[simp] theorem numNodes_assignVars : (C.assignVars g).numNodes = C.numNodes := rfl

@[simp] theorem gates_assignVars (k : Fin C.numNodes) :
    (C.assignVars g).gates k = (C.gates k).assignVars g := rfl

@[simp] theorem output_assignVars : (C.assignVars g).output = C.output := rfl

@[simp] theorem internalGateCount_assignVars :
    (C.assignVars g).internalGateCount = C.internalGateCount := by
  simp only [internalGateCount_eq, assignVars, PoweringGate.isInternal_assignVars]

@[simp] theorem nonSumGateCount_assignVars :
    (C.assignVars g).nonSumGateCount = C.nonSumGateCount := by
  simp only [nonSumGateCount_eq, assignVars, PoweringGate.isProdPow_assignVars]

@[simp] theorem nonAddSize_assignVars : (C.assignVars g).nonAddSize = C.nonAddSize := by
  simp only [nonAddSize_eq, assignVars, PoweringGate.isSum_assignVars]

@[simp] theorem wireCount_assignVars : (C.assignVars g).wireCount = C.wireCount := by
  simp only [wireCount_eq, assignVars, PoweringGate.wireCount_assignVars]

@[simp] theorem altFanIn_assignVars : (C.assignVars g).altFanIn = C.altFanIn := by
  simp only [altFanIn_eq, assignVars, PoweringGate.effFanIn_assignVars]

@[simp] theorem nodeDepth_assignVars (k : Fin C.numNodes) :
    (C.assignVars g).nodeDepth k = C.nodeDepth k :=
  nodeDepth_eq_of_mapGates (PoweringGate.assignVars g) C k

@[simp] theorem depth_assignVars : (C.assignVars g).depth = C.depth :=
  C.nodeDepth_assignVars g C.output

@[simp] theorem nodeProdDepth_assignVars (k : Fin C.numNodes) :
    (C.assignVars g).nodeProdDepth k = C.nodeProdDepth k :=
  nodeProdDepth_eq_of_mapGates (PoweringGate.assignVars g) C k

@[simp] theorem prodDepth_assignVars : (C.assignVars g).prodDepth = C.prodDepth :=
  C.nodeProdDepth_assignVars g C.output

@[simp] theorem nodeAltDepth_assignVars (k : Fin C.numNodes) :
    (C.assignVars g).nodeAltDepth k = C.nodeAltDepth k :=
  nodeAltDepth_eq_of_mapGates (PoweringGate.assignVars g) C k

@[simp] theorem altDepth_assignVars : (C.assignVars g).altDepth = C.altDepth :=
  C.nodeAltDepth_assignVars g C.output

theorem nodeDegreeBound_assignVars_le (k : Fin C.numNodes) :
    (C.assignVars g).nodeDegreeBound k ≤ C.nodeDegreeBound k := by
  induction k using C.node_induction with
  | step k ih =>
    unfold nodeDegreeBound
    rw [(C.assignVars g).foldNodes_eq _ k, C.foldNodes_eq _ k]
    dsimp only [assignVars]
    cases hk : C.gates k with
    | const _ => simp
    | var x => cases hx : g x <;> simp [hx]
    | sum _ wires =>
      simp only [PoweringGate.assignVars_sum, List.foldr_map_max_le_iff]
      exact fun p hp => (ih p.fst).trans (List.le_max_of_le (List.mem_map_of_mem hp) le_rfl)
    | prodPow _ wires =>
      simp only [PoweringGate.assignVars_prodPow]
      exact List.sum_le_sum fun p _ => Nat.mul_le_mul_left p.snd (ih p.fst)

theorem totalDegreeBound_assignVars_le :
    (C.assignVars g).totalDegreeBound ≤ C.totalDegreeBound :=
  C.nodeDegreeBound_assignVars_le g C.output

@[simp] theorem isStrictAlt_assignVars : (C.assignVars g).IsStrictAlt ↔ C.IsStrictAlt := by
  simp only [isStrictAlt_iff, assignVars, PoweringGate.assignVars_eq_sum_iff,
    PoweringGate.assignVars_eq_prodPow_iff, PoweringGate.isSum_assignVars,
    PoweringGate.isProdPow_assignVars]

@[simp] theorem hasPosExponents_assignVars :
    (C.assignVars g).HasPosExponents ↔ C.HasPosExponents := by
  simp only [hasPosExponents_iff, assignVars, PoweringGate.assignVars_eq_prodPow_iff]

@[simp] theorem isSimple_assignVars : (C.assignVars g).IsSimple ↔ C.IsSimple := by
  simp only [isSimple_iff, assignVars, PoweringGate.wireTargets_assignVars]

end AssignVars

@[simp] theorem isStandardSumProd_assignVars [Zero R] [One R] (g : σ → R ⊕ τ)
    (C : PoweringCircuit R σ) : (C.assignVars g).IsStandardSumProd ↔ C.IsStandardSumProd := by
  simp only [isStandardSumProd_iff, assignVars, PoweringGate.assignVars_eq_sum_iff,
    PoweringGate.assignVars_eq_prodPow_iff]

/-- Pure renaming via `Sum.inr ∘ f` agrees with `renameVars f`. -/
theorem assignVars_inr (f : σ → τ) (C : PoweringCircuit R σ) :
    C.assignVars (Sum.inr ∘ f) = C.renameVars f := by
  cases C with | mk n gs o =>
  simp only [assignVars, renameVars, PoweringCircuit.mk.injEq, heq_eq_eq, true_and, and_true]
  funext k
  cases gs k <;> simp

theorem evalNodeWith_assignVars {A : Type w} [CommSemiring A] (g : σ → R ⊕ τ) (constMap : R → A)
    (varMap : τ → A) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    (C.assignVars g).evalNodeWith constMap varMap k =
      C.evalNodeWith constMap (Sum.elim constMap varMap ∘ g) k :=
  evalNodeWith_mapGates (PoweringGate.assignVars g) C k

/-- Simultaneous specialization commutes with node evaluation. -/
theorem evalNode_assignVars [CommSemiring R] (g : σ → R ⊕ τ) (C : PoweringCircuit R σ)
    (k : Fin C.numNodes) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.C MvPolynomial.X ∘ g) (C.evalNode k) =
      (C.assignVars g).evalNode k :=
  evalNode_map_eq (MvPolynomial.aeval (Sum.elim MvPolynomial.C MvPolynomial.X ∘ g)).toRingHom
    C (C.assignVars g) k k
    (by simp [evalNodeWith_assignVars, Function.comp_def, MvPolynomial.algebraMap_eq])

/-- Simultaneous specialization law for `PoweringCircuit.eval`. -/
theorem eval_assignVars [CommSemiring R] (g : σ → R ⊕ τ) (C : PoweringCircuit R σ) :
    MvPolynomial.aeval (Sum.elim MvPolynomial.C MvPolynomial.X ∘ g) C.eval =
      (C.assignVars g).eval := by
  simpa only [eval_eq, output_assignVars] using C.evalNode_assignVars g C.output

end PoweringCircuit

end Cslib.Circuits.Arithmetic
