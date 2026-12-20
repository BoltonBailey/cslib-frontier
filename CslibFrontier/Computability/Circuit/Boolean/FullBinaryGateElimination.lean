/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.GateElimination
public import CslibFrontier.Computability.Circuit.Boolean.ModGates
public import CslibFrontier.Computability.Circuit.Boolean.SemiCircuit.OfCircuit
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Gate elimination over the full binary basis `B₂`

This module formalizes Schnorr's unconditional `2n - 3` gate-elimination lower bound over the
unrestricted full binary basis `B₂` (`Cslib.Circuits.fullSignature 2 Bool`,
`Cslib.Circuits.fullInterpretation`) [Schnorr1974] [Savage1998] [Jukna2012], together with the
exact `n - 1` `B₂` circuit complexity of `PARITY_n` contrasting De Morgan's `3(n - 1)` bound
(`Cslib.Circuits.Boolean.three_mul_le_cost_of_computes_parity`).

All lower bounds instantiate the basis-generic `GateElimination` layer
(`GateElimination.restricted`, `GateElimination.NonRedundant`, `GateElimination.nonRedundant`,
`GateElimination.card_nonRedundant_le`, `GateElimination.nonRedundant_update_subset`,
`GateElimination.exists_first`) at `(fullInterpretation, SemiCircuit.binaryB2Cost)`—charging `1`
only for the ten genuinely two-variable `B₂` operations and `0` for constants and unary
projections/negations—and therefore immediately imply the corresponding total `Circuit.size` and
`complexity` lower bounds without rewriting circuits.

1. **Exact `PARITY_n = n - 1` separation over `B₂`:**
   - Every `B₂` circuit computing `parityOn Finset.univ` uses at least `n - 1` genuinely binary
     gates (`sub_one_le_cost_of_eval_eq_parity_b2`, `sub_one_le_size_of_eval_eq_parity_b2`).
   - Chaining `n - 1` XOR gates achieves `C.size = n - 1` for `1 ≤ n`
     (`exists_circuit_b2_parity`), pinning
     `complexity fullInterpretation (single (parity n)) = n - 1` (`complexity_parity_b2`)—a strict
     factor-of-3 separation from De Morgan circuits (`three_mul_complexity_parity_b2_le_deMorgan`).
2. **Schnorr's (1974) `2n - 3` lower bound for `ThreeDistinctPair` classes (`Q_{2,3}`):**
   - `ThreeDistinctPairOn s f` (and `ThreeDistinctPair f := ThreeDistinctPairOn Finset.univ f`)
     expresses cast-free that every distinct pair of coordinates in `s` admits at least three
     distinct residual functions.
   - At `3` free variables, `ThreeDistinctPairOn` forces at least `3` nonredundant `B₂` gates;
     at `≥ 4` free variables, the first effective nonredundant gate `k₀` reads two distinct free
     bits `(i, j)`, and `ThreeDistinctPairOn` prevents the output from factoring through the single
     bit `k₀(x_i, x_j)`, forcing a second effective nonredundant gate `k₁ ≠ k₀` reading `i` or `j`.
     Fixing that bit makes both `k₀` and `k₁` redundant.
   - This yields `2 * n - 3 ≤ C.program.cost binaryB2Cost` and `2 * n - 3 ≤ C.size` for every
     restriction-closed `ThreeDistinctPair` family
     (`two_mul_sub_three_le_cost_of_threeDistinctPair`,
     `two_mul_sub_three_le_size_of_threeDistinctPair`).
3. **Unconditional `2n - 3` lower bound and linear `4(n - 1) + 1` upper bound for `MOD₃^r`:**
   - For every weighted mod-3 indicator `modThreePred c r` with all weights `c i ≠ 0` and `3 ≤ n`,
     every `B₂` circuit computing `modThreePred c r` (or its negation) satisfies
     `2 * n - 3 ≤ C.program.cost binaryB2Cost` and `2 * n - 3 ≤ C.size`
     (`two_mul_sub_three_le_cost_modThree`, `two_mul_sub_three_le_size_modThree`,
     `two_mul_sub_three_le_complexity_modThree`), and likewise for canonical `modGate 3`.
   - An explicit 4-gate-per-bit mod-3 accumulator achieves `C.size ≤ 4 * (n - 1) + 1` for every
     `n : ℕ` (`exists_circuit_b2_modThree_le`).

## Main definitions

* `Cslib.Circuits.Boolean.setPair`: assign two coordinates of an input bit string.
* `Cslib.Circuits.Boolean.ThreeDistinctPairOn`, `Cslib.Circuits.Boolean.ThreeDistinctPair`:
  Schnorr's `Q_{2,3}` property (at least three distinct subfunctions on every pair of variables).
* `Cslib.Circuits.Boolean.modThreePred`: weighted modulo-3 indicator Boolean function.

## Main results

* `Cslib.Circuits.Boolean.sub_one_le_cost_of_eval_eq_parity_b2`,
  `Cslib.Circuits.Boolean.sub_one_le_size_of_eval_eq_parity_b2`,
  `Cslib.Circuits.Boolean.exists_circuit_b2_parity`,
  `Cslib.Circuits.Boolean.complexity_parity_b2`,
  `Cslib.Circuits.Boolean.three_mul_complexity_parity_b2_le_deMorgan`: exact `n - 1` `B₂`
  complexity of `PARITY_n` and `3x` separation against De Morgan circuits.
* `Cslib.Circuits.Boolean.two_mul_sub_three_le_cost_of_threeDistinctPair`,
  `Cslib.Circuits.Boolean.two_mul_sub_three_le_size_of_threeDistinctPair`: Schnorr's (1974)
  unconditional `2n - 3` gate-elimination lower bound over `B₂`.
* `Cslib.Circuits.Boolean.threeDistinctPair_modThreePred`,
  `Cslib.Circuits.Boolean.modGate_three_eq_xor_modThreePred`,
  `Cslib.Circuits.Boolean.two_mul_sub_three_le_cost_modThree`,
  `Cslib.Circuits.Boolean.two_mul_sub_three_le_size_modThree`,
  `Cslib.Circuits.Boolean.two_mul_sub_three_le_complexity_modThree`,
  `Cslib.Circuits.Boolean.two_mul_sub_three_le_cost_modGate_three`,
  `Cslib.Circuits.Boolean.two_mul_sub_three_le_size_modGate_three`,
  `Cslib.Circuits.Boolean.two_mul_sub_three_le_complexity_modGate_three`,
  `Cslib.Circuits.Boolean.exists_circuit_b2_modThree_le`: `2n - 3` lower bounds (for both
  `modThreePred` and canonical `modGate 3`) and matching `4(n - 1) + 1` upper bound for `MOD₃^r`
  over `B₂`.

## References

* [C.-P. Schnorr, *Zwei lineare untere Schranken für die Komplexität Boolescher
  Funktionen*][Schnorr1974]
* [J. E. Savage, *Models of Computation: Exploring the Power of Computing*][Savage1998]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Function Relation BitString Cslib.Circuits
open Cslib.Circuits.Boolean.GateElimination Cslib.Circuits.Boolean.SemiCircuit

/-! ### Pair restrictions and `ThreeDistinctPair` -/

/-- Fix coordinates `i` and `j` of an input to `u.1` and `u.2` before evaluating `f`. -/
@[expose] def setPair {n : ℕ} (f : BooleanFunction n) (i j : Fin n) (u : Bool × Bool) :
    BooleanFunction n :=
  fun x => f (update (update x i u.1) j u.2)

/-- Every pair of distinct coordinates in `s` yields at least three distinct residual functions of
`f` as the pair varies over `Bool × Bool`. -/
@[expose] def ThreeDistinctPairOn {n : ℕ} (s : Finset (Fin n)) (f : BooleanFunction n) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
    ∃ p : Fin 3 → Bool × Bool,
      Pairwise fun a b => ∃ x : BitString n, setPair f i j (p a) x ≠ setPair f i j (p b) x

/-- Every pair of distinct coordinates of `f` admits at least three distinct subfunctions
(Schnorr's `Q_{2,3}` condition). -/
abbrev ThreeDistinctPair {n : ℕ} (f : BooleanFunction n) : Prop :=
  ThreeDistinctPairOn Finset.univ f

/-- Weighted modulo-3 indicator: outputs `true` iff the weighted sum of active input bits in
`ZMod 3` equals `r`. -/
@[expose] def modThreePred {n : ℕ} (c : Fin n → ZMod 3) (r : ZMod 3) : BooleanFunction n :=
  fun x => decide ((∑ i, if x i then c i else 0) = r)

namespace FullBinaryGateElimination

variable {n g : ℕ}

/-! ### `B₂`-specific gate analysis and `ThreeDistinctPairOn` helpers -/

private theorem isConst_or_eqUpToNeg_of_eq_comp {φ ψ : BooleanFunction n}
    (u : Bool → Bool) (h : ∀ x, φ x = u (ψ x)) : IsConst φ ∨ EqUpToNeg φ ψ := by
  by_cases h01 : u false = u true
  · exact .inl fun x y => by
      simp only [h]
      cases ψ x <;> cases ψ y <;> simp [h01]
  · exact .inr ⟨u false, fun x => by
      simp only [h]
      cases ψ x <;> cases h0 : u false <;> cases h1 : u true <;> simp_all⟩

private theorem threeDistinctPairOn_of_eqUpToNeg {s : Finset (Fin n)} {φ ψ : BooleanFunction n}
    (h : EqUpToNeg φ ψ) (hψ : ThreeDistinctPairOn s ψ) : ThreeDistinctPairOn s φ := by
  obtain ⟨c, hc⟩ := h
  intro i hi j hj hij
  obtain ⟨q, hq⟩ := hψ i hi j hj hij
  refine ⟨q, fun a b hab => (hq hab).imp fun x hx heq => hx ?_⟩
  simp only [setPair, hc] at heq
  cases c <;> simpa only [setPair, Bool.xor_false, Bool.xor_true, Bool.not_inj_iff] using heq

private theorem not_dependsOn_of_threeDistinctPairOn {s : Finset (Fin n)} {φ : BooleanFunction n}
    (hφ : ThreeDistinctPairOn s φ) (hs : 2 ≤ #s) {i : Fin n} (hi : i ∈ s) :
    ¬DependsOn φ {i}ᶜ := fun hdep => by
  obtain ⟨j, hj, hji⟩ := exists_mem_ne hs i
  obtain ⟨q, hq⟩ := hφ i hi j hj hji.symm
  obtain ⟨a, b, hab, hsnd⟩ :=
    (by decide : ∀ f : Fin 3 → Bool, ∃ a b : Fin 3, a ≠ b ∧ f a = f b) fun t => (q t).2
  obtain ⟨x, hx⟩ := hq hab
  exact hx (hdep fun u hu => by
    by_cases huj : u = j <;> simp [huj, show u ≠ i by simpa using hu, hsnd])

private theorem not_isConstOrLiteral_of_threeDistinctPairOn {s : Finset (Fin n)}
    {φ : BooleanFunction n} (hφ : ThreeDistinctPairOn s φ) (hs : 2 ≤ #s) :
    ¬IsConstOrLiteral φ := by
  rintro (hc | ⟨u, hu⟩)
  · obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < #s)
    exact not_dependsOn_of_threeDistinctPairOn hφ hs hi fun _ _ _ => hc _ _
  · obtain ⟨i, hi, hiu⟩ := exists_mem_ne hs u
    exact not_dependsOn_of_threeDistinctPairOn hφ hs hi
      (hu.dependsOn fun _ _ hxy => hxy u (by simpa using hiu.symm))

section Line

variable (ℓ : Line (fullSignature 2 Bool) n g) (G : Wire n g → BooleanFunction n)

private abbrev arg0 {op : (Fin 2 → Bool) → Bool} :
    Fin ((fullSignature 2 Bool).Arity (.fn op)) :=
  ⟨0, Nat.zero_lt_two⟩

private abbrev arg1 {op : (Fin 2 → Bool) → Bool} :
    Fin ((fullSignature 2 Bool).Arity (.fn op)) :=
  ⟨1, Nat.one_lt_two⟩

private theorem isConst_or_eqUpToNeg_of_fn_comp {op : (Fin 2 → Bool) → Bool}
    {wires : Fin ((fullSignature 2 Bool).Arity (.fn op)) → Wire n g}
    (s : Fin ((fullSignature 2 Bool).Arity (.fn op))) (u : Bool → Bool)
    (h : ∀ x, op ![G (wires arg0) x, G (wires arg1) x] = u (G (wires s) x)) :
    IsConst (lineFunction fullInterpretation ⟨.fn op, wires⟩ G) ∨
      ∃ t, EqUpToNeg (lineFunction fullInterpretation ⟨.fn op, wires⟩ G) (G (wires t)) :=
  (isConst_or_eqUpToNeg_of_eq_comp u fun x =>
    (congrArg op (funext fun t => by fin_cases t <;> rfl)).trans (h x)).imp_right fun h' => ⟨s, h'⟩

/-- Any `fullSignature 2 Bool` gate with `binaryB2Cost ≠ 1` computes a constant or one of its
arguments up to negation. -/
private theorem b2_zero (h : binaryB2Cost ℓ.op ≠ 1) :
    IsConst (lineFunction fullInterpretation ℓ G) ∨
      ∃ s, EqUpToNeg (lineFunction fullInterpretation ℓ G) (G (ℓ.wires s)) := by
  obtain ⟨op | c, wires⟩ := ℓ
  · simp only [binaryB2Cost, ne_eq, ite_eq_right_iff, zero_ne_one, imp_false, not_not] at h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact isConst_or_eqUpToNeg_of_fn_comp G arg0 (fun a => op ![a, false]) fun x => by
        cases G (wires arg0) x <;> cases G (wires arg1) x <;> simp [h0, h1]
    · exact isConst_or_eqUpToNeg_of_fn_comp G arg1 (fun b => op ![false, b]) fun x => by
        cases G (wires arg0) x <;> cases G (wires arg1) x <;> simp [h0, h1]
  · exact .inl fun _ _ => rfl

/-- Any `fullSignature 2 Bool` gate with a constant argument computes a constant or one of its
arguments up to negation. -/
private theorem b2_const_arg (s : Fin ((fullSignature 2 Bool).Arity ℓ.op))
    (_ : binaryB2Cost ℓ.op = 1) (hs : IsConst (G (ℓ.wires s))) :
    IsConst (lineFunction fullInterpretation ℓ G) ∨
      ∃ t, EqUpToNeg (lineFunction fullInterpretation ℓ G) (G (ℓ.wires t)) := by
  obtain ⟨op | c, wires⟩ := ℓ
  · obtain ⟨v, hv⟩ := isConst_iff_exists_forall_eq.1 hs
    rcases (by fin_cases s <;> simp : s = arg0 ∨ s = arg1) with rfl | rfl
    · exact isConst_or_eqUpToNeg_of_fn_comp G arg1 (fun b => op ![v, b]) fun x => by rw [hv x]
    · exact isConst_or_eqUpToNeg_of_fn_comp G arg0 (fun a => op ![a, v]) fun x => by rw [hv x]
  · exact .inl fun _ _ => rfl

/-- A nonredundant `B₂` gate whose arguments are constants or literals must read two distinct
input bits `i ≠ j` (up to negation) and compute a binary Boolean operation on `(x i, x j)`. -/
private theorem exists_two_literals (hbin : binaryB2Cost ℓ.op = 1)
    (hG : ∀ s, IsConstOrLiteral (G (ℓ.wires s)))
    (hℓ : ¬IsConstOrLiteral (lineFunction fullInterpretation ℓ G))
    (hs : ∀ s, ¬EqUpToNeg (lineFunction fullInterpretation ℓ G) (G (ℓ.wires s))) :
    ∃ (op : (Fin 2 → Bool) → Bool) (i j : Fin n) (c d : Bool), i ≠ j ∧
      (∃ s₀, EqUpToNeg (G (ℓ.wires s₀)) (· i)) ∧
      (∃ s₁, EqUpToNeg (G (ℓ.wires s₁)) (· j)) ∧
      ∀ x, lineFunction fullInterpretation ℓ G x = op ![x i ^^ c, x j ^^ d] := by
  obtain ⟨op | b, wires⟩ := ℓ
  · have lit (s : Fin ((fullSignature 2 Bool).Arity (.fn op))) :
        ∃ i, EqUpToNeg (G (wires s)) (· i) :=
      (hG s).resolve_left fun hc => (b2_const_arg ⟨.fn op, wires⟩ G s hbin hc).elim
        (fun h => hℓ (.inl h)) fun ⟨t, ht⟩ => hs t ht
    obtain ⟨i, c, hi⟩ := lit arg0
    obtain ⟨j, d, hj⟩ := lit arg1
    have hfun (x : BitString n) : lineFunction fullInterpretation ⟨.fn op, wires⟩ G x =
        op ![x i ^^ c, x j ^^ d] :=
      congrArg op (funext fun t => by fin_cases t <;> first | exact hi x | exact hj x)
    refine ⟨op, i, j, c, d, fun h => hℓ (isConstOrLiteral_of_eq_comp (i := i)
      (fun t => op ![t ^^ c, t ^^ d]) (h ▸ hfun)), ⟨arg0, c, hi⟩, ⟨arg1, d, hj⟩, hfun⟩
  · simp [binaryB2Cost] at hbin

end Line

/-! ### Factoring obstruction, `n = 3` base case, and `B₂` elimination steps -/

section SchnorrSteps

variable {p : Program (fullSignature 2 Bool) n g} {ρ : PartialAssignment (Fin n)} {o : Wire n g}

private theorem eq_none_of_eqUpToNeg_literal {i : Fin n} {w : Wire n g}
    (h : EqUpToNeg (restricted fullInterpretation p ρ w) (· i)) : ρ i = none := by
  by_contra hi
  obtain ⟨c, hc⟩ := h
  have h1 := restricted_update_of_ne_none fullInterpretation (p := p) hi w (fun _ => false) true
  simp [hc] at h1

/-- If no effective nonredundant `B₂` gate other than `k₀` reads bit `i` or bit `j` up to negation,
then every effective wire either is bit `i` or bit `j` up to negation, or factors through
`(k₀, {i, j}ᶜ)`. -/
private theorem effective_eqUpToNeg_or_factors {i j : Fin n} {k₀ : Fin g}
    (hread : ∀ k, NonRedundant fullInterpretation binaryB2Cost p ρ k →
      Effective fullInterpretation binaryB2Cost p ρ o (.gate k) → k ≠ k₀ →
      ∀ s, ¬EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k).wires s)) (· i) ∧
        ¬EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k).wires s)) (· j))
    {v : Wire n g} (hv : Effective fullInterpretation binaryB2Cost p ρ o v) :
    EqUpToNeg (restricted fullInterpretation p ρ v) (· i) ∨
      EqUpToNeg (restricted fullInterpretation p ρ v) (· j) ∨
      (∀ x y : BitString n, (∀ u, u ≠ i → u ≠ j → x u = y u) →
        restricted fullInterpretation p ρ (.gate k₀) x =
          restricted fullInterpretation p ρ (.gate k₀) y →
        restricted fullInterpretation p ρ v x = restricted fullInterpretation p ρ v y) := by
  have from_lit {φ : BooleanFunction n} (h : IsConstOrLiteral φ) :
      EqUpToNeg φ (· i) ∨ EqUpToNeg φ (· j) ∨
        (∀ x y : BitString n, (∀ u, u ≠ i → u ≠ j → x u = y u) →
          restricted fullInterpretation p ρ (.gate k₀) x =
            restricted fullInterpretation p ρ (.gate k₀) y → φ x = φ y) :=
    h.elim (fun hc => .inr (.inr fun x y _ _ => hc x y)) fun ⟨u, ⟨c, hc⟩⟩ =>
      if hui : u = i then .inl ⟨c, hui ▸ hc⟩
      else if huj : u = j then .inr (.inl ⟨c, huj ▸ hc⟩)
      else .inr (.inr fun x y hxy _ => by simp only [hc, hxy u hui huj])
  induction v using p.wire_induction with
  | input u => exact from_lit (isConstOrLiteral_restricted_input fullInterpretation p ρ u)
  | gate k ih =>
    if hkk : k = k₀ then exact .inr (.inr fun _ _ _ hg => hkk ▸ hg)
    else if hk : NonRedundant fullInterpretation binaryB2Cost p ρ k then
      refine .inr (.inr fun x y hxy hg => ?_)
      rw [restricted_gate_apply, restricted_gate_apply]
      exact congrArg _ (funext fun s =>
        ((ih s (hv.arg fullInterpretation binaryB2Cost (.inl hk))).resolve_left
          (hread k hk hv hkk s).1).resolve_left (hread k hk hv hkk s).2 x y hxy hg)
    else
      rcases isConstOrLiteral_or_eqUpToNeg_of_not_nonRedundant fullInterpretation binaryB2Cost
          b2_zero hk with h | ⟨s, h⟩
      · exact from_lit h
      · exact (ih s (hv.arg fullInterpretation binaryB2Cost (.inr h))).imp h.trans <|
          Or.imp h.trans fun hfac x y hxy hg =>
            h.elim fun _ hc => by rw [hc x, hc y, hfac x y hxy hg]

/-- Under `ThreeDistinctPairOn ρ.free (restricted fullInterpretation p ρ o)`, if the first
effective nonredundant gate `k₀` computes `op ![x i ^^ c, x j ^^ d]` on two distinct free bits
`i ≠ j`, then some other effective nonredundant gate `k₁ ≠ k₀` reads either `i` or `j` up to
negation. -/
private theorem exists_second_reader
    (h3 : ThreeDistinctPairOn ρ.free (restricted fullInterpretation p ρ o)) (hV : 2 ≤ #ρ.free)
    {k₀ : Fin g} {op : (Fin 2 → Bool) → Bool} {i j : Fin n} {c d : Bool}
    (hij : i ≠ j) (hi : ρ i = none) (hj : ρ j = none)
    (hk₀ : ∀ x, restricted fullInterpretation p ρ (.gate k₀) x = op ![x i ^^ c, x j ^^ d]) :
    ∃ k₁, NonRedundant fullInterpretation binaryB2Cost p ρ k₁ ∧
      Effective fullInterpretation binaryB2Cost p ρ o (.gate k₁) ∧ k₁ ≠ k₀ ∧
      ∃ s, EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k₁).wires s)) (· i) ∨
        EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k₁).wires s)) (· j) := by
  by_contra hno
  have hF := not_isConstOrLiteral_of_threeDistinctPairOn h3 hV
  have hfac := ((effective_eqUpToNeg_or_factors (i := i) (j := j) (k₀ := k₀)
    (fun k hk he hne s => ⟨fun hi' => hno ⟨k, hk, he, hne, s, .inl hi'⟩,
      fun hj' => hno ⟨k, hk, he, hne, s, .inr hj'⟩⟩)
    (Effective.self fullInterpretation binaryB2Cost)).resolve_left
    (fun hi' => hF (.inr ⟨i, hi'⟩))).resolve_left (fun hj' => hF (.inr ⟨j, hj'⟩))
  obtain ⟨q, hq⟩ := h3 i (PartialAssignment.mem_free.2 hi) j (PartialAssignment.mem_free.2 hj) hij
  obtain ⟨a, b, hab, hval⟩ :=
    (by decide : ∀ f : Fin 3 → Bool, ∃ a b : Fin 3, a ≠ b ∧ f a = f b)
      fun t => op ![(q t).1 ^^ c, (q t).2 ^^ d]
  obtain ⟨x, hx⟩ := hq hab
  exact hx (hfac _ _ (fun u hui huj => by simp [update_of_ne huj, update_of_ne hui])
    (by simpa [hk₀, update_of_ne hij] using hval))

/-- In a `B₂` program with at most two nonredundant gates `{k₀, k₁}`, every wire is constant, a
literal, or equal up to negation to `k₀` or `k₁`. -/
private theorem wire_eq_of_nonRedundant_subset_pair {k₀ k₁ : Fin g}
    (hsub : ∀ k, NonRedundant fullInterpretation binaryB2Cost p ρ k → k = k₀ ∨ k = k₁)
    (v : Wire n g) :
    IsConstOrLiteral (restricted fullInterpretation p ρ v) ∨
      EqUpToNeg (restricted fullInterpretation p ρ v)
        (restricted fullInterpretation p ρ (.gate k₀)) ∨
      EqUpToNeg (restricted fullInterpretation p ρ v)
        (restricted fullInterpretation p ρ (.gate k₁)) := by
  induction v using p.wire_induction with
  | input u => exact .inl (isConstOrLiteral_restricted_input fullInterpretation p ρ u)
  | gate k ih =>
    if hk0 : k = k₀ then exact .inr (.inl (hk0 ▸ EqUpToNeg.refl _))
    else if hk1 : k = k₁ then exact .inr (.inr (hk1 ▸ EqUpToNeg.refl _))
    else
      rcases isConstOrLiteral_or_eqUpToNeg_of_not_nonRedundant fullInterpretation binaryB2Cost
          b2_zero (fun hk => (hsub k hk).elim hk0 hk1) with h | ⟨s, h⟩
      · exact .inl h
      · exact (ih s).imp h.isConstOrLiteral (Or.imp h.trans h.trans)

/-- Helper: picking a third free coordinate distinct from `u` and `v` when `3 ≤ #s`. -/
private theorem exists_mem_ne_two {s : Finset (Fin n)} (hs : 3 ≤ #s) (u v : Fin n) :
    ∃ w ∈ s, w ≠ u ∧ w ≠ v := by
  obtain ⟨w, hw⟩ := card_pos.1 (by
    grind [card_le_two (a := u) (b := v), le_card_sdiff {u, v} s] : 0 < #(s \ {u, v}))
  exact ⟨w, by simpa only [mem_sdiff, mem_insert, mem_singleton, not_or] using hw⟩

/-- Extract the first effective nonredundant `B₂` gate together with the two distinct free
coordinates it reads. -/
private theorem exists_first_binary_pair
    (hF : ¬IsConstOrLiteral (restricted fullInterpretation p ρ o)) :
    ∃ (k₀ : Fin g) (op₀ : (Fin 2 → Bool) → Bool) (i j : Fin n) (c d : Bool),
      k₀ ∈ nonRedundant fullInterpretation binaryB2Cost p ρ ∧ i ≠ j ∧ ρ i = none ∧ ρ j = none ∧
      ∀ x, restricted fullInterpretation p ρ (.gate k₀) x = op₀ ![x i ^^ c, x j ^^ d] := by
  obtain ⟨k₀, hk₀N, _, hargs⟩ := exists_first fullInterpretation binaryB2Cost b2_zero hF
  obtain ⟨op₀, i, j, c, d, hij, ⟨_, hs₀⟩, ⟨_, hs₁⟩, hk₀_eq⟩ := exists_two_literals _ _ hk₀N.1 hargs
    (restricted_gate fullInterpretation p ρ k₀ ▸ hk₀N.2.1)
    (fun s => restricted_gate fullInterpretation p ρ k₀ ▸ hk₀N.2.2 s)
  exact ⟨k₀, op₀, i, j, c, d, (mem_nonRedundant fullInterpretation binaryB2Cost).2 hk₀N, hij,
    eq_none_of_eqUpToNeg_literal hs₀, eq_none_of_eqUpToNeg_literal hs₁,
    restricted_gate fullInterpretation p ρ k₀ ▸ hk₀_eq⟩

/-- Fixing one of the two free variables of a binary gate on two literals makes it redundant. -/
private theorem not_mem_nonRedundant_of_fix_pair {k₀ : Fin g} {u v : Fin n} (huv : u ≠ v)
    (hu : ρ u = none) (hv : ρ v = none) (b : Bool) (fn : Bool → Bool → Bool)
    (hk₀ : ∀ x, restricted fullInterpretation p ρ (.gate k₀) x = fn (x u) (x v)) :
    k₀ ∉ nonRedundant fullInterpretation binaryB2Cost p (update ρ u (some b)) := fun hmem =>
  ((mem_nonRedundant fullInterpretation binaryB2Cost).1 hmem).2.1 <|
    isConstOrLiteral_of_eq_comp (i := v) (fun t => fn b t) fun x => by
      rw [restricted_update fullInterpretation hu, comp_apply, hk₀,
        PartialAssignment.fill_of_eq_some (update_self ..),
        PartialAssignment.fill_of_eq_none ((update_of_ne huv.symm _ _).trans hv)]

/-- **Base case (`3` free variables):** any `B₂` program whose output wire satisfies
`ThreeDistinctPairOn ρ.free` with `3 ≤ #ρ.free` has at least `3` nonredundant binary gates. -/
private theorem three_le_card_nonRedundant_of_threeDistinctPairOn
    (h3 : ThreeDistinctPairOn ρ.free (restricted fullInterpretation p ρ o)) (hV : 3 ≤ #ρ.free) :
    3 ≤ #(nonRedundant fullInterpretation binaryB2Cost p ρ) := by
  classical
  obtain ⟨k₀, op₀, i, j, c, d, hk₀_mem, hij, hi, hj, hk₀_eq⟩ :=
    exists_first_binary_pair (not_isConstOrLiteral_of_threeDistinctPairOn h3 (by omega))
  obtain ⟨k₁, hk₁N, _, hk₁₀, t₁, ht₁⟩ := exists_second_reader h3 (by omega) hij hi hj hk₀_eq
  by_contra hlt
  have hnr_eq : nonRedundant fullInterpretation binaryB2Cost p ρ = {k₀, k₁} :=
    (eq_of_subset_of_card_le (by simp [insert_subset_iff, hk₀_mem, hk₁N])
      (by grind [card_pair hk₁₀.symm])).symm
  have hsub (k) (hk : NonRedundant fullInterpretation binaryB2Cost p ρ k) : k = k₀ ∨ k = k₁ := by
    simpa [hnr_eq] using (mem_nonRedundant fullInterpretation binaryB2Cost).2 hk
  have hk₀_dep {m : Fin n} (hmi : m ≠ i) (hmj : m ≠ j) :
      DependsOn (restricted fullInterpretation p ρ (.gate k₀)) {m}ᶜ := fun x y hxy => by
    rw [hk₀_eq, hk₀_eq, hxy i (by simpa using hmi.symm), hxy j (by simpa using hmj.symm)]
  have ho_eq_k₁ : EqUpToNeg (restricted fullInterpretation p ρ o)
      (restricted fullInterpretation p ρ (.gate k₁)) :=
    ((wire_eq_of_nonRedundant_subset_pair hsub o).resolve_left
      (not_isConstOrLiteral_of_threeDistinctPairOn h3 (by omega))).resolve_left fun h =>
        let ⟨m, hm, hmi, hmj⟩ := exists_mem_ne_two hV i j
        not_dependsOn_of_threeDistinctPairOn h3 (by omega) hm (h.dependsOn (hk₀_dep hmi hmj))
  obtain ⟨u, hu_mem, ht₁u⟩ : ∃ u, (u = i ∨ u = j) ∧
      EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k₁).wires t₁)) (· u) :=
    ht₁.elim (fun h => ⟨i, .inl rfl, h⟩) (fun h => ⟨j, .inr rfl, h⟩)
  have harity : (fullSignature 2 Bool).Arity (p.lines k₁).op = 2 := by
    cases hop : (p.lines k₁).op <;> first | rfl | exact absurd hk₁N.1 (by simp [hop])
  let t₂ : Fin ((fullSignature 2 Bool).Arity (p.lines k₁).op) := ⟨1 - t₁.val, by omega⟩
  have hcontra {m : Fin n} (hm : m ∈ ρ.free) (hmu : m ≠ u)
      (hdep₂ : DependsOn (restricted fullInterpretation p ρ ((p.lines k₁).wires t₂)) {m}ᶜ) :
      False :=
    not_dependsOn_of_threeDistinctPairOn h3 (by omega) hm (ho_eq_k₁.dependsOn <|
      restricted_gate fullInterpretation p ρ k₁ ▸
        dependsOn_of_forall_dependsOn fullInterpretation _ _ fun s =>
          if hst : s = t₁ then hst ▸ ht₁u.dependsOn fun _ _ hxy => hxy u (by simpa using hmu.symm)
          else (Fin.ext (by grind [s.isLt, t₁.isLt, Fin.ext_iff]) : s = t₂) ▸ hdep₂)
  rcases wire_eq_of_nonRedundant_subset_pair hsub ((p.lines k₁).wires t₂) with
      (hc | ⟨v, hv⟩) | hw₂ | hw₂
  · exact not_nonRedundant_of_isConst_wires fullInterpretation binaryB2Cost b2_const_arg hc hk₁N
  · obtain ⟨m, hm, hmu, hmv⟩ := exists_mem_ne_two hV u v
    exact hcontra hm hmu (hv.dependsOn fun _ _ hxy => hxy v (by simpa using hmv.symm))
  · obtain ⟨m, hm, hmi, hmj⟩ := exists_mem_ne_two hV i j
    exact hcontra hm (hu_mem.elim (· ▸ hmi) (· ▸ hmj)) (hw₂.dependsOn (hk₀_dep hmi hmj))
  · exact hk₁N.2.2 t₂ hw₂.symm

/-- **Schnorr's `B₂` 2-gate elimination step:** under
`ThreeDistinctPairOn ρ.free (restricted fullInterpretation p ρ o)` with `2 ≤ #ρ.free`, there exists
a free coordinate `i` such that fixing `x i := b` (for any `b`) makes at least `2` nonredundant
`B₂` gates redundant. -/
private theorem exists_card_add_two_le
    (h3 : ThreeDistinctPairOn ρ.free (restricted fullInterpretation p ρ o)) (hV : 2 ≤ #ρ.free) :
    ∃ i, ρ i = none ∧ ∀ b : Bool,
      #(nonRedundant fullInterpretation binaryB2Cost p (update ρ i (some b))) + 2 ≤
        #(nonRedundant fullInterpretation binaryB2Cost p ρ) := by
  classical
  obtain ⟨k₀, op₀, i, j, c, d, hk₀_mem, hij, hi, hj, hk₀_eq⟩ :=
    exists_first_binary_pair (not_isConstOrLiteral_of_threeDistinctPairOn h3 hV)
  obtain ⟨k₁, hk₁N, _, hk₁₀, t₁, ht₁⟩ := exists_second_reader h3 hV hij hi hj hk₀_eq
  have hstep {u v : Fin n} (huv : u ≠ v) (hu : ρ u = none) (hv : ρ v = none)
      (fn : Bool → Bool → Bool)
      (hfn : ∀ x, restricted fullInterpretation p ρ (.gate k₀) x = fn (x u) (x v))
      (ht₁u : EqUpToNeg (restricted fullInterpretation p ρ ((p.lines k₁).wires t₁)) (· u))
      (b : Bool) :
      #(nonRedundant fullInterpretation binaryB2Cost p (update ρ u (some b))) + 2 ≤
        #(nonRedundant fullInterpretation binaryB2Cost p ρ) := by
    have hcard := card_le_card (insert_subset hk₀_mem (insert_subset
      ((mem_nonRedundant fullInterpretation binaryB2Cost).2 hk₁N)
      (nonRedundant_update_subset fullInterpretation binaryB2Cost hu b)))
    rw [card_insert_of_notMem (by
        simp [hk₁₀.symm, not_mem_nonRedundant_of_fix_pair huv hu hv b fn hfn]),
      card_insert_of_notMem fun hm => not_nonRedundant_of_isConst_wires fullInterpretation
        binaryB2Cost b2_const_arg (isConst_update_of_eqUpToNeg_bit fullInterpretation hu b ht₁u)
        ((mem_nonRedundant fullInterpretation binaryB2Cost).1 hm)] at hcard
    omega
  exact ht₁.elim (fun h => ⟨i, hi, hstep hij hi hj (fun a b => op₀ ![a ^^ c, b ^^ d]) hk₀_eq h⟩)
    (fun h => ⟨j, hj, hstep hij.symm hj hi (fun b a => op₀ ![a ^^ c, b ^^ d]) hk₀_eq h⟩)

variable (p o) in
private theorem le_card_nonRedundant_parity (m : ℕ) (ρ : PartialAssignment (Fin n)) (c : Bool)
    (hρ : #ρ.free = m + 1)
    (ho : ∀ x, restricted fullInterpretation p ρ o x = (c ^^ parityOn ρ.free x)) :
    m ≤ #(nonRedundant fullInterpretation binaryB2Cost p ρ) := by
  classical
  induction m generalizing ρ c with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    obtain ⟨k₀, op₀, i, j, a, d, hk₀_mem, hij, hi, hj, hk₀_eq⟩ :=
      exists_first_binary_pair ((funext ho).symm ▸ not_isConstOrLiteral_parityOn (by omega) c)
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.2
      ⟨nonRedundant_update_subset fullInterpretation binaryB2Cost hi false, fun heq =>
        not_mem_nonRedundant_of_fix_pair hij hi hj false (fun u v => op₀ ![u ^^ a, v ^^ d])
          hk₀_eq (heq ▸ hk₀_mem)⟩)
    grind [ih (update ρ i (some false)) (c ^^ false)
      (by grind [PartialAssignment.free_update,
        card_erase_of_mem (PartialAssignment.mem_free.2 hi)])
      (restricted_update_of_parity fullInterpretation hi false ho)]

end SchnorrSteps

/-! ### Bridging `PartialAssignment` restrictions and `Fin.insertNth` -/

section InsertNthBridge

/-- Embed a `k`-bit string into the `k` free coordinates of `ρ` along a bijection
`e : Fin k ≃ ρ.free`, fixing all other coordinates to their values in `ρ`. -/
private def embed {n k : ℕ} (ρ : PartialAssignment (Fin n)) (e : Fin k ≃ ρ.free)
    (y : BitString k) : BitString n :=
  fun u => if h : ρ u = none then y (e.symm ⟨u, PartialAssignment.mem_free.2 h⟩)
    else (ρ u).getD false

private theorem fill_update_update_embed {n k : ℕ} (ρ : PartialAssignment (Fin n))
    (e : Fin k ≃ ρ.free) {i j : Fin n} (hi : ρ i = none) (hj : ρ j = none)
    (u : Bool × Bool) (y : BitString k) :
    ρ.fill (update (update (embed ρ e y) i u.1) j u.2) =
      embed ρ e
        (update (update y (e.symm ⟨i, PartialAssignment.mem_free.2 hi⟩) u.1)
          (e.symm ⟨j, PartialAssignment.mem_free.2 hj⟩) u.2) := funext fun w => by
  by_cases hρw : ρ w = none
  · have heq {a : Fin n} (ha : ρ a = none) :
        (e.symm ⟨w, PartialAssignment.mem_free.2 hρw⟩ =
          e.symm ⟨a, PartialAssignment.mem_free.2 ha⟩) ↔ w = a :=
      e.symm.injective.eq_iff.trans Subtype.ext_iff
    simp only [PartialAssignment.fill_of_eq_none hρw, embed, hρw, ↓reduceDIte,
      Function.update_apply, heq hj, heq hi]
  · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hρw
    simp [embed, hc]

private theorem threeDistinctPairOn_of_embed {n k : ℕ} {ρ : PartialAssignment (Fin n)}
    (e : Fin k ≃ ρ.free) {f : BooleanFunction n}
    (h3 : ThreeDistinctPair (f ∘ embed ρ e)) :
    ThreeDistinctPairOn ρ.free (f ∘ ρ.fill) := by
  intro i hi j hj hij
  obtain ⟨q, hq⟩ := h3 (e.symm ⟨i, hi⟩) (mem_univ _) (e.symm ⟨j, hj⟩) (mem_univ _)
    (fun h => hij (congrArg Subtype.val (e.symm.injective h)))
  exact ⟨q, fun a b hab => (hq hab).elim fun y hy => ⟨embed ρ e y, by
    simpa only [setPair, comp_apply, fill_update_update_embed ρ e
      (PartialAssignment.mem_free.1 hi) (PartialAssignment.mem_free.1 hj)] using hy⟩⟩

/-- Inductive `2k - 3` lower bound on `#(nonRedundant fullInterpretation binaryB2Cost p ρ)` under a
restriction-closed `ThreeDistinctPair` predicate `P`. -/
private theorem two_mul_sub_three_le_card_nonRedundant_of_P
    (P : ∀ {m : ℕ}, BooleanFunction m → Prop)
    (hThree : ∀ {m : ℕ}, 3 ≤ m → ∀ {h : BooleanFunction m}, P h → ThreeDistinctPair h)
    (hRestr : ∀ {m : ℕ}, 3 ≤ m → ∀ {h : BooleanFunction (m + 1)}, P h →
      ∀ (i : Fin (m + 1)) (b : Bool), P (fun y : BitString m => h (Fin.insertNth i b y)))
    {p : Program (fullSignature 2 Bool) n g} {o : Wire n g} {f : BooleanFunction n}
    (ho : EqUpToNeg (p.wireFunction fullInterpretation o) f) :
    ∀ (m : ℕ) (ρ : PartialAssignment (Fin n)) (e : Fin (m + 3) ≃ ρ.free),
      P (f ∘ embed ρ e) →
      2 * (m + 3) - 3 ≤ #(nonRedundant fullInterpretation binaryB2Cost p ρ) := by
  have mk3 {m : ℕ} {ρ : PartialAssignment (Fin n)} (e : Fin (m + 3) ≃ ρ.free)
      (hP : P (f ∘ embed ρ e)) :
      ThreeDistinctPairOn ρ.free (restricted fullInterpretation p ρ o) :=
    threeDistinctPairOn_of_eqUpToNeg (ho.comp_right ρ.fill)
      (threeDistinctPairOn_of_embed e (hThree (by omega) hP))
  have hcard {k : ℕ} {ρ : PartialAssignment (Fin n)} (e : Fin k ≃ ρ.free) : #ρ.free = k := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using (Fintype.card_congr e).symm
  intro m
  induction m with
  | zero =>
    intro ρ e hP
    exact three_le_card_nonRedundant_of_threeDistinctPairOn (mk3 e hP) (hcard e).ge
  | succ m ih =>
    intro ρ e hP
    obtain ⟨i, hi, hstep⟩ := exists_card_add_two_le (mk3 e hP) (by grind [hcard e])
    let i₀ := e.symm ⟨i, PartialAssignment.mem_free.2 hi⟩
    let e' : Fin (m + 3) ≃ PartialAssignment.free (update ρ i (some false)) :=
      Equiv.ofBijective
        (fun t => ⟨(e (i₀.succAbove t)).val, by
          rw [PartialAssignment.free_update, mem_erase]
          exact ⟨fun h => Fin.succAbove_ne i₀ t
            (e.injective ((Subtype.ext h).trans (e.apply_symm_apply _).symm)), (e _).property⟩⟩)
        ((Fintype.bijective_iff_injective_and_card _).2
          ⟨fun a b h => Fin.succAbove_right_injective (e.injective (Subtype.ext
            (congrArg (Subtype.val : PartialAssignment.free (update ρ i (some false)) → Fin n) h))),
           by grind [Fintype.card_fin, Fintype.card_coe, PartialAssignment.free_update,
             card_erase_of_mem (PartialAssignment.mem_free.2 hi), hcard e]⟩)
    have hembed (y : BitString (m + 3)) :
        embed (update ρ i (some false)) e' y = embed ρ e (Fin.insertNth i₀ false y) :=
      funext fun u => by
        by_cases hui : u = i
        · simp [embed, hui, hi, i₀]
        · by_cases hρu : ρ u = none
          · have hu' : update ρ i (some false) u = none := by rw [update_of_ne hui, hρu]
            simp only [embed, hu', hρu, ↓reduceDIte]
            rw [e.injective ((e.apply_symm_apply _).trans (Subtype.ext (congrArg Subtype.val
              (e'.apply_symm_apply ⟨u, PartialAssignment.mem_free.2 hu'⟩)).symm)),
              Fin.insertNth_apply_succAbove]
          · simp only [embed, update_of_ne hui, hρu, ↓reduceDIte]
    grind [ih (update ρ i (some false)) e' (by
      simpa only [Function.comp_def, hembed] using hRestr (by omega) hP i₀ false), hstep false]

end InsertNthBridge

end FullBinaryGateElimination

/-! ### Exact `PARITY_n = n - 1` separation over `B₂` -/

open FullBinaryGateElimination in
/-- Every `B₂` circuit computing `PARITY_n` uses at least `n - 1` genuinely binary gates
(`binaryB2Cost`, with constants and unary gates free). -/
theorem sub_one_le_cost_of_eval_eq_parity_b2 {n : ℕ}
    (C : Circuit (fullSignature 2 Bool) n 1)
    (h : ∀ x, C.eval fullInterpretation x 0 = parityOn Finset.univ x) :
    n - 1 ≤ C.program.cost binaryB2Cost :=
  match n with
  | 0 => Nat.zero_le _
  | m + 1 =>
    (le_card_nonRedundant_parity C.program (C.outputs 0) m (fun _ => none) false (by simp)
      fun x => by
        simp only [restricted, comp_apply, PartialAssignment.fill_none,
          PartialAssignment.free_none, Bool.false_xor]
        exact h x).trans
      (card_nonRedundant_le fullInterpretation binaryB2Cost binaryB2Cost_le_one _ _)

/-- Every `B₂` circuit computing `PARITY_n` has size at least `n - 1`. -/
theorem sub_one_le_size_of_eval_eq_parity_b2 {n : ℕ}
    (C : Circuit (fullSignature 2 Bool) n 1)
    (h : ∀ x, C.eval fullInterpretation x 0 = parityOn Finset.univ x) :
    n - 1 ≤ C.size :=
  (sub_one_le_cost_of_eval_eq_parity_b2 C h).trans (cost_binaryB2Cost_le_size C)

private def xorOpB2 : (fullSignature 2 Bool).Op :=
  .fn fun v => v 0 ^^ v 1

private theorem trace_gate_binOp {n g : ℕ} (q : Program (fullSignature 2 Bool) n g)
    (op : (Fin 2 → Bool) → Bool) (u v : Wire n g) (x : BitString n) :
    (q.gate ⟨.fn op, ![u, v]⟩).trace fullInterpretation x (.gate (Fin.last g)) =
      op ![q.trace fullInterpretation x u, q.trace fullInterpretation x v] := by
  rw [Program.trace_gate_last]
  exact congrArg op (funext fun s => by fin_cases s <;> rfl)

private def parityProgramB2 {n : ℕ} :
    (k : ℕ) → k < n → Program (fullSignature 2 Bool) n k × Wire n k
  | 0, hk => (.empty, .input ⟨0, hk⟩)
  | k + 1, hk =>
    let pw := parityProgramB2 k (by omega)
    (pw.1.gate ⟨xorOpB2, ![pw.2, .input ⟨k + 1, hk⟩]⟩, .gate (Fin.last k))

private theorem trace_parityProgramB2 {n : ℕ} (k : ℕ) (hk : k < n) (x : BitString n) :
    (parityProgramB2 k hk).1.trace fullInterpretation x (parityProgramB2 k hk).2 =
      parityOn (Iic ⟨k, hk⟩) x := by
  induction k with
  | zero =>
    have hIic : Iic (⟨0, hk⟩ : Fin n) = {⟨0, hk⟩} :=
      Finset.ext fun i => by simp [Fin.le_def, Fin.ext_iff]
    simp [parityProgramB2, Program.trace, hIic]
  | succ k ih =>
    have hIic : Iic (⟨k + 1, hk⟩ : Fin n) = insert ⟨k + 1, hk⟩ (Iic ⟨k, by omega⟩) :=
      Finset.ext fun i => by grind [Fin.le_def, Fin.ext_iff]
    rw [hIic, parityOn_insert (by simp [Fin.le_def]), ← ih (by omega), Bool.xor_comm]
    simp only [parityProgramB2, xorOpB2, trace_gate_binOp, Matrix.cons_val_zero,
      Matrix.cons_val_one, Program.trace_input]

private theorem cost_parityProgramB2 {n : ℕ} (k : ℕ) (hk : k < n) :
    (parityProgramB2 k hk).1.cost binaryB2Cost = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [parityProgramB2, Program.cost_gate, (by decide : binaryB2Cost xorOpB2 = 1), ih (by omega)]

/-- Exact `n - 1` `B₂` circuit construction for `PARITY_n` (`1 ≤ n`). -/
theorem exists_circuit_b2_parity (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.size = n - 1 ∧ C.program.cost binaryB2Cost = n - 1 ∧
      ∀ x, C.eval fullInterpretation x 0 = parityOn Finset.univ x :=
  match n with
  | 0 => absurd hn (by decide)
  | m + 1 =>
    let pw := parityProgramB2 m m.lt_succ_self
    ⟨⟨pw.1, fun _ => pw.2⟩, rfl, cost_parityProgramB2 m m.lt_succ_self, fun x =>
      (trace_parityProgramB2 m m.lt_succ_self x).trans (congrArg (parityOn · x) Iic_top)⟩

/-- The exact `B₂` circuit complexity of `parity n` (`1 ≤ n`) is `n - 1`. -/
theorem complexity_parity_b2 {n : ℕ} (hn : 1 ≤ n) :
    complexity (fullInterpretation (k := 2)) (single (parity n)) = n - 1 := by
  refine le_antisymm ?_ (le_complexity_iff.2 fun C hC =>
    sub_one_le_size_of_eval_eq_parity_b2 C fun x => congrFun (hC x) 0)
  obtain ⟨C, hsize, -, heval⟩ := exists_circuit_b2_parity n hn
  exact hsize ▸ complexity_le_of_computes C fun x => funext fun i => Fin.eq_zero i ▸ heval x

/-- Exact factor-of-3 basis separation on `PARITY_n`: De Morgan circuit complexity is at least
`3` times the full binary basis `B₂` complexity (`3(n - 1)` vs. `n - 1`). -/
theorem three_mul_complexity_parity_b2_le_deMorgan {n : ℕ} (hn : 1 ≤ n) :
    3 * complexity (fullInterpretation (k := 2)) (single (parity n)) ≤
      complexity interpretation (single (parity n)) := by
  rw [complexity_parity_b2 hn]
  exact three_mul_le_complexity_parity n

/-! ### Schnorr's (1974) unconditional `2n - 3` lower bound over `B₂` -/

open FullBinaryGateElimination in
/-- **Schnorr (1974)** unconditional `2n - 3` binary-gate lower bound over `B₂`
[Schnorr1974] [Savage1998]: for any restriction-closed family `P` of `ThreeDistinctPair`
functions, every `B₂` circuit computing `f` or `¬f` on `n ≥ 3` bits uses at least `2n - 3`
genuinely binary gates (`binaryB2Cost`, with constants and unary gates free). -/
theorem two_mul_sub_three_le_cost_of_threeDistinctPair
    (P : ∀ {m : ℕ}, BooleanFunction m → Prop)
    (hThree : ∀ {m : ℕ}, 3 ≤ m → ∀ {f : BooleanFunction m}, P f → ThreeDistinctPair f)
    (hRestr : ∀ {m : ℕ}, 3 ≤ m → ∀ {f : BooleanFunction (m + 1)}, P f →
      ∀ (i : Fin (m + 1)) (b : Bool), P (fun y : BitString m => f (Fin.insertNth i b y)))
    {n : ℕ} (hn : 3 ≤ n) {f : BooleanFunction n} (hP : P f)
    (C : Circuit (fullSignature 2 Bool) n 1)
    (hC : ∃ inv, ∀ x, C.eval fullInterpretation x 0 = (f x ^^ inv)) :
    2 * n - 3 ≤ C.program.cost binaryB2Cost := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let e : Fin (m + 3) ≃ (PartialAssignment.empty : PartialAssignment (Fin (m + 3))).free :=
    ⟨fun t => ⟨t, by simp⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  have hemb : f ∘ embed PartialAssignment.empty e = f :=
    funext fun x => congrArg f (funext fun u => by simp [embed, e])
  exact (two_mul_sub_three_le_card_nonRedundant_of_P P hThree hRestr hC m
    PartialAssignment.empty e (hemb.symm ▸ hP)).trans
    (card_nonRedundant_le fullInterpretation binaryB2Cost binaryB2Cost_le_one _ _)

/-- **Schnorr (1974)** unconditional `2n - 3` circuit-size lower bound over `B₂` [Schnorr1974]. -/
theorem two_mul_sub_three_le_size_of_threeDistinctPair
    (P : ∀ {m : ℕ}, BooleanFunction m → Prop)
    (hThree : ∀ {m : ℕ}, 3 ≤ m → ∀ {f : BooleanFunction m}, P f → ThreeDistinctPair f)
    (hRestr : ∀ {m : ℕ}, 3 ≤ m → ∀ {f : BooleanFunction (m + 1)}, P f →
      ∀ (i : Fin (m + 1)) (b : Bool), P (fun y : BitString m => f (Fin.insertNth i b y)))
    {n : ℕ} (hn : 3 ≤ n) {f : BooleanFunction n} (hP : P f)
    (C : Circuit (fullSignature 2 Bool) n 1)
    (hC : ∃ inv, ∀ x, C.eval fullInterpretation x 0 = (f x ^^ inv)) :
    2 * n - 3 ≤ C.size :=
  (two_mul_sub_three_le_cost_of_threeDistinctPair P hThree hRestr hn hP C hC).trans
    (cost_binaryB2Cost_le_size C)

/-! ### Application to `MOD₃^r`: unconditional `2n - 3` lower bound and linear upper bound -/

private theorem zmod3_pair_surj {a b : ZMod 3} (ha : a ≠ 0) (hb : b ≠ 0) (t : ZMod 3) :
    ∃ u : Bool × Bool, (if u.1 then a else 0) + (if u.2 then b else 0) = t := by
  fin_cases a <;> fin_cases b <;> fin_cases t <;> first
  | exact absurd rfl ha | exact absurd rfl hb
  | exact ⟨(false, false), rfl⟩ | exact ⟨(true, false), rfl⟩
  | exact ⟨(false, true), rfl⟩ | exact ⟨(true, true), rfl⟩

private theorem sum_update_triple {n : ℕ} (c : Fin n → ZMod 3) {i j k : Fin n}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (b : Bool) (u : Bool × Bool) :
    (∑ m : Fin n,
      if update (update (update (fun _ => false) k b) i u.1) j u.2 m then c m else 0) =
      (if u.1 then c i else 0) + (if u.2 then c j else 0) + (if b then c k else 0) := by
  rw [← add_sum_erase _ _ (mem_univ i),
    ← add_sum_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩),
    ← add_sum_erase _ _ (mem_erase.2 ⟨hkj, mem_erase.2 ⟨hki, mem_univ k⟩⟩),
    sum_eq_zero fun m hm => by simp_all [update_of_ne],
    add_zero, update_of_ne hij, update_self, update_self, update_of_ne hkj, update_of_ne hki,
    update_self, ← add_assoc]

/-- Every non-degenerate weighted mod-3 indicator on `n ≥ 3` bits satisfies `ThreeDistinctPair`. -/
theorem threeDistinctPair_modThreePred {n : ℕ} (hn : 3 ≤ n)
    {c : Fin n → ZMod 3} (hc : ∀ i, c i ≠ 0) (r : ZMod 3) :
    ThreeDistinctPair (modThreePred c r) := by
  intro i _ j _ hij
  obtain ⟨k, _, hki, hkj⟩ := FullBinaryGateElimination.exists_mem_ne_two
    (by simpa using hn : 3 ≤ #(univ : Finset (Fin n))) i j
  let t : Fin 3 → ZMod 3 := ![r, r - c k, r + c k]
  choose q hq using fun a : Fin 3 => zmod3_pair_surj (hc i) (hc j) (t a)
  refine ⟨q, fun a b hab => ?_⟩
  have hval (b : Bool) (a : Fin 3) :
      setPair (modThreePred c r) i j (q a) (update (fun _ => false) k b) =
        decide (t a + (if b then c k else 0) = r) := by
    simp only [setPair, modThreePred, sum_update_triple c hij hki hkj b, hq]
  have hne := (by decide : ∀ r d : ZMod 3, d ≠ 0 → r - d ≠ r ∧ r + d ≠ r ∧ r + d + d ≠ r)
    r (c k) (hc k)
  fin_cases a <;> fin_cases b <;> solve
  | exact absurd rfl hab
  | refine ⟨update (fun _ => false) k false, ?_⟩
    rw [hval, hval]
    simp [t, hne.1, hne.2.1]
  | refine ⟨update (fun _ => false) k true, ?_⟩
    rw [hval, hval]
    simp [t, hne.2.2]

private theorem two_mul_sub_three_le_cost_modThree_upToNeg {n : ℕ} (hn : 3 ≤ n)
    {c : Fin n → ZMod 3} (hc : ∀ i, c i ≠ 0) (r : ZMod 3)
    (C : Circuit (fullSignature 2 Bool) n 1) (inv : Bool)
    (hC : ∀ x, C.eval fullInterpretation x 0 = (modThreePred c r x ^^ inv)) :
    2 * n - 3 ≤ C.program.cost binaryB2Cost :=
  two_mul_sub_three_le_cost_of_threeDistinctPair
    (fun {m} f => ∃ (c : Fin m → ZMod 3) (r : ZMod 3), (∀ i, c i ≠ 0) ∧ f = modThreePred c r)
    (fun {_} hm {_} ⟨_, _, hc', hEq⟩ => hEq ▸ threeDistinctPair_modThreePred hm hc' _)
    (fun {_} _ {_} ⟨c', r', hc', hEq⟩ i b =>
      ⟨fun j => c' (i.succAbove j), r' - (if b then c' i else 0), fun _ => hc' _, funext fun y => by
        simp only [hEq, modThreePred]
        rw [Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same]
        simp only [Fin.insertNth_apply_succAbove]
        exact decide_eq_decide.2 eq_sub_iff_add_eq'.symm⟩)
    hn ⟨c, r, hc, rfl⟩ C ⟨inv, hC⟩

/-- **Unconditional `2n - 3` binary-gate lower bound over `B₂`** [Schnorr1974] [Savage1998]:
every non-degenerate weighted mod-3 indicator (`MOD₃^r`) on `n ≥ 3` bits requires at least `2n - 3`
genuinely binary `B₂` gates (`binaryB2Cost`). -/
theorem two_mul_sub_three_le_cost_modThree {n : ℕ} (hn : 3 ≤ n)
    {c : Fin n → ZMod 3} (hc : ∀ i, c i ≠ 0) (r : ZMod 3)
    (C : Circuit (fullSignature 2 Bool) n 1)
    (hC : ∀ x, C.eval fullInterpretation x 0 = modThreePred c r x) :
    2 * n - 3 ≤ C.program.cost binaryB2Cost :=
  two_mul_sub_three_le_cost_modThree_upToNeg hn hc r C false
    fun x => by simpa only [Bool.xor_false] using hC x

/-- **Unconditional `2n - 3` circuit-size lower bound over `B₂`** [Schnorr1974] [Savage1998]:
every non-degenerate weighted mod-3 indicator (`MOD₃^r`) on `n ≥ 3` bits requires at least `2n - 3`
`B₂` gates. -/
theorem two_mul_sub_three_le_size_modThree {n : ℕ} (hn : 3 ≤ n)
    {c : Fin n → ZMod 3} (hc : ∀ i, c i ≠ 0) (r : ZMod 3)
    (C : Circuit (fullSignature 2 Bool) n 1)
    (hC : ∀ x, C.eval fullInterpretation x 0 = modThreePred c r x) :
    2 * n - 3 ≤ C.size :=
  (two_mul_sub_three_le_cost_modThree hn hc r C hC).trans (cost_binaryB2Cost_le_size C)

/-- The `B₂` circuit complexity of every non-degenerate weighted mod-3 indicator on `n ≥ 3` bits
is at least `2n - 3` [Schnorr1974] [Savage1998]. -/
theorem two_mul_sub_three_le_complexity_modThree {n : ℕ} (hn : 3 ≤ n)
    {c : Fin n → ZMod 3} (hc : ∀ i, c i ≠ 0) (r : ZMod 3) :
    2 * n - 3 ≤ complexity (fullInterpretation (k := 2)) (single (modThreePred c r)) :=
  le_complexity_iff.2 fun C hC =>
    two_mul_sub_three_le_size_modThree hn hc r C fun x => congrFun (hC x) 0

/-- Canonical `modGate 3 n` (`#{i | x i = true} % 3 ≠ 0`) is the bitwise negation of
`modThreePred (fun _ => 1) 0`. -/
theorem modGate_three_eq_xor_modThreePred (n : ℕ) (x : BitString n) :
    modGate 3 n x = (modThreePred (fun _ => 1) 0 x ^^ true) := by
  have hsum : (∑ i : Fin n, if x i then (1 : ZMod 3) else 0) =
      (((Finset.univ.filter fun i : Fin n => x i = true).card : ℕ) : ZMod 3) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [modGate, modThreePred, hsum, Bool.xor_true, ← decide_not]
  exact decide_eq_decide.mpr
    (not_congr ((ZMod.natCast_eq_zero_iff _ 3).trans Nat.dvd_iff_mod_eq_zero).symm)

/-- **Unconditional `2n - 3` binary-gate lower bound over `B₂` for canonical `modGate 3`**
[Schnorr1974] [Savage1998]: every `B₂` circuit computing `Cslib.Circuits.Boolean.modGate 3 n` on
`n ≥ 3` bits uses at least `2n - 3` genuinely binary `B₂` gates (`binaryB2Cost`). -/
theorem two_mul_sub_three_le_cost_modGate_three {n : ℕ} (hn : 3 ≤ n)
    (C : Circuit (fullSignature 2 Bool) n 1)
    (hC : ∀ x, C.eval fullInterpretation x 0 = modGate 3 n x) :
    2 * n - 3 ≤ C.program.cost binaryB2Cost :=
  two_mul_sub_three_le_cost_modThree_upToNeg hn (fun _ => one_ne_zero) 0 C true
    fun x => (hC x).trans (modGate_three_eq_xor_modThreePred n x)

/-- **Unconditional `2n - 3` circuit-size lower bound over `B₂` for canonical `modGate 3`**
[Schnorr1974] [Savage1998]: every `B₂` circuit computing `Cslib.Circuits.Boolean.modGate 3 n` on
`n ≥ 3` bits has size at least `2n - 3`. -/
theorem two_mul_sub_three_le_size_modGate_three {n : ℕ} (hn : 3 ≤ n)
    (C : Circuit (fullSignature 2 Bool) n 1)
    (hC : ∀ x, C.eval fullInterpretation x 0 = modGate 3 n x) :
    2 * n - 3 ≤ C.size :=
  (two_mul_sub_three_le_cost_modGate_three hn C hC).trans (cost_binaryB2Cost_le_size C)

/-- The `B₂` circuit complexity of canonical `Cslib.Circuits.Boolean.modGate 3 n` (`n ≥ 3`) is at
least `2n - 3` [Schnorr1974] [Savage1998]. -/
theorem two_mul_sub_three_le_complexity_modGate_three {n : ℕ} (hn : 3 ≤ n) :
    2 * n - 3 ≤ complexity (fullInterpretation (k := 2)) (single (modGate 3 n)) :=
  le_complexity_iff.2 fun C hC =>
    two_mul_sub_three_le_size_modGate_three hn C fun x => congrFun (hC x) 0

/-! ### Matching linear `B₂` upper bound for `MOD₃^r` (`≤ 4(n - 1) + 1`) -/

/-- 4-gate `B₂` mod-3 accumulator step: given `(a, b)` encoding `s ∈ ZMod 3` as
`(decide (s = 1), decide (s = 2))` and an input bit `x`, outputs `(a', b')` encoding
`s + (if x then 1 else 0)`. -/
private def appendModThreeStep {n g : ℕ} (p : Program (fullSignature 2 Bool) n g)
    (a b x : Wire n g) :
    Program (fullSignature 2 Bool) n (g + 4) × Wire n (g + 4) × Wire n (g + 4) :=
  let p1 := p.gate ⟨xorOpB2, ![a, b]⟩
  let p2 := p1.gate ⟨xorOpB2, ![a.castSucc, x.castSucc]⟩
  let p3 := p2.gate ⟨.fn fun v => !v 0 && v 1, ![b.castSucc.castSucc, .gate (Fin.last (g + 1))]⟩
  let p4 := p3.gate ⟨.fn fun v => v 0 && !v 1,
    ![.gate (Fin.last g).castSucc.castSucc, .gate (Fin.last (g + 1)).castSucc]⟩
  (p4, .gate (Fin.last (g + 2)).castSucc, .gate (Fin.last (g + 3)))

private def modThreeAccProgram {n : ℕ} :
    (k : ℕ) → k + 1 < n →
      Program (fullSignature 2 Bool) n (2 + 4 * k) × Wire n (2 + 4 * k) × Wire n (2 + 4 * k)
  | 0, hk =>
    let p1 := Program.empty.gate ⟨xorOpB2, ![.input ⟨0, by omega⟩, .input ⟨1, hk⟩]⟩
    let p2 := p1.gate ⟨.fn fun v => v 0 && v 1, ![.input ⟨0, by omega⟩, .input ⟨1, hk⟩]⟩
    (p2, .gate (Fin.last 0).castSucc, .gate (Fin.last 1))
  | k + 1, hk =>
    let prev := modThreeAccProgram k (by omega)
    appendModThreeStep prev.1 prev.2.1 prev.2.2 (.input ⟨k + 2, hk⟩)

private theorem trace_modThreeAccProgram {n : ℕ} (k : ℕ) (hk : k + 1 < n) (x : BitString n) :
    let res := modThreeAccProgram k hk
    res.1.trace fullInterpretation x res.2.1 =
        decide ((∑ i ∈ Iic ⟨k + 1, hk⟩, if x i then (1 : ZMod 3) else 0) = 1) ∧
      res.1.trace fullInterpretation x res.2.2 =
        decide ((∑ i ∈ Iic ⟨k + 1, hk⟩, if x i then (1 : ZMod 3) else 0) = 2) := by
  induction k with
  | zero =>
    have hIic : Iic (⟨1, hk⟩ : Fin n) = {⟨0, by omega⟩, ⟨1, hk⟩} :=
      Finset.ext fun i => by grind [Fin.le_def, Fin.ext_iff]
    dsimp only [modThreeAccProgram]
    rw [hIic, sum_pair (by simp [Fin.ext_iff])]
    simp only [← Wire.castSucc_gate, Program.trace_gate_castSucc, xorOpB2, trace_gate_binOp,
      Matrix.cons_val_zero, Matrix.cons_val_one, Program.trace_input]
    cases x ⟨0, by omega⟩ <;> cases x ⟨1, hk⟩ <;> decide
  | succ k ih =>
    have hIic : Iic (⟨k + 2, hk⟩ : Fin n) = insert ⟨k + 2, hk⟩ (Iic ⟨k + 1, by omega⟩) :=
      Finset.ext fun i => by grind [Fin.le_def, Fin.ext_iff]
    obtain ⟨ha, hb⟩ := ih (by omega)
    dsimp only [modThreeAccProgram, appendModThreeStep]
    rw [hIic, sum_insert (by simp [Fin.le_def])]
    simp only [← Wire.castSucc_gate, Program.trace_gate_castSucc, xorOpB2,
      trace_gate_binOp, Matrix.cons_val_zero, Matrix.cons_val_one, Program.trace_input, ha, hb]
    generalize (∑ i ∈ Iic (⟨k + 1, by omega⟩ : Fin n), if x i then (1 : ZMod 3) else 0) = s
    cases x ⟨k + 2, hk⟩ <;> fin_cases s <;> decide

/-- Matching linear `B₂` upper bound for `MOD₃^r`: for every `n : ℕ` and `r : ZMod 3`,
`modThreePred (fun _ => 1) r` is computed by a `B₂` circuit of size at most `4 * (n - 1) + 1`
(which is `4 * n - 3 ≤ 4 * n` for all `n ≥ 1`, and `≤ 1` for `n ≤ 1`). -/
theorem exists_circuit_b2_modThree_le (n : ℕ) (r : ZMod 3) :
    ∃ C : Circuit (fullSignature 2 Bool) n 1,
      C.size ≤ 4 * (n - 1) + 1 ∧
      ∀ x, C.eval fullInterpretation x 0 = modThreePred (fun _ => 1) r x := by
  match n with
  | 0 =>
    refine ⟨⟨Program.empty.gate ⟨.con (decide ((0 : ZMod 3) = r)), Fin.elim0⟩,
      fun _ => .gate (Fin.last 0)⟩, le_rfl, fun _ => ?_⟩
    dsimp only [Circuit.eval, comp_apply, modThreePred]
    rw [Program.trace_gate_last]
    simp [fullInterpretation]
  | 1 =>
    refine ⟨⟨Program.empty.gate ⟨.fn fun v => decide ((if v 0 then (1 : ZMod 3) else 0) = r),
      ![.input 0, .input 0]⟩, fun _ => .gate (Fin.last 0)⟩, le_rfl, fun _ => ?_⟩
    simp only [Circuit.eval, comp_apply, modThreePred, trace_gate_binOp, Matrix.cons_val_zero,
      Program.trace_input, Fin.sum_univ_one]
    rfl
  | k + 2 =>
    let acc := modThreeAccProgram k (by omega : k + 1 < k + 2)
    have hacc (x : BitString (k + 2)) := by
      simpa only [show Iic (⟨k + 1, by omega⟩ : Fin (k + 2)) = Finset.univ from Iic_top] using
        trace_modThreeAccProgram k (by omega : k + 1 < k + 2) x
    have hle : 2 + 4 * k + 1 ≤ 4 * (k + 2 - 1) + 1 := by omega
    fin_cases r <;> dsimp only
    · refine ⟨⟨acc.1.gate ⟨.fn fun v => !(v 0 || v 1), ![acc.2.1, acc.2.2]⟩,
        fun _ => .gate (Fin.last _)⟩, hle, fun x => ?_⟩
      obtain ⟨h1, h2⟩ := hacc x
      simp only [Circuit.eval, comp_apply, trace_gate_binOp, Matrix.cons_val_zero,
        Matrix.cons_val_one, modThreePred]
      rw [h1, h2]
      generalize (∑ i : Fin (k + 2), if x i then (1 : ZMod 3) else 0) = s
      fin_cases s <;> decide
    · exact ⟨⟨acc.1, fun _ => acc.2.1⟩, (Nat.le_succ _).trans hle, fun x => (hacc x).1⟩
    · exact ⟨⟨acc.1, fun _ => acc.2.2⟩, (Nat.le_succ _).trans hle, fun x => (hacc x).2⟩

end Cslib.Circuits.Boolean
