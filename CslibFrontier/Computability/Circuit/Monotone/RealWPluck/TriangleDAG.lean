/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Monotone.RealWPluck.Defs
public import CslibFrontier.Logics.Propositional.CuttingPlanes.MonotoneReal
import CslibFrontier.Foundations.Data.ENat.IInf
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Monotone Real Circuits, Triangle-DAGs, and the `MonRealDAG` Bridge

Establishes the exact size equivalence in `ℕ∞` between fan-in-2 monotone real circuits separating
`U × V` and Triangle-DAGs covering `U × V` ([HrubesPudlak2018], Section 3 Theorem 5),
together with a canonical zero-loss embedding from Pudlák's polymorphic
`Cslib.Logic.PL.CuttingPlanes.MonRealDAG` [Pudlak1997] into `MonotoneRealCircuit 2`.

1. **Gate evaluation helpers (`evalPrefix_eq`, `evalGate`, `evalGate_eq`,
   `evalWire_gate_eq_evalPrefix`, `evalPrefix_succ_last`):** prefix-invariance of
   `MonotoneRealCircuit.evalPrefix` and one-step unfolding of `evalGate` and `evalPrefix`.
2. **Circuits → Triangle-DAGs (`circuit_to_triangleDAG`):** iteratively eliminates gates that take
   a constant wire by folding the resulting monotone unary function into downstream gates and the
   output wire, then translates any constant-free fan-in-2 monotone real circuit directly into a
   Triangle-DAG of the same size.
3. **Triangle-DAGs → Circuits (`triangleDAG_to_circuit`):** constructs a
   fan-in-2 monotone real circuit of the exact same size `S` from any Triangle-DAG covering
   `U × V` via the finite-infimum monotone gate construction of [HrubesPudlak2018].
4. **Equivalence (`minMonotoneRealCircuitSize_eq_minTriangleDAGSize`) and finiteness
   (`minTriangleDAGSize_ne_top_of_not_subset`):** combines both directions to deduce
   `minMonotoneRealCircuitSize U V = minTriangleDAGSize U V` in `ℕ∞` for all nonempty `U, V` (both
   equal `⊤` when `U × V` is not monotone-separable), and witnesses finiteness for monotone-
   separable pairs via a monotone DNF construction.
5. **Bridge from `MonRealDAG` (`circuitOfMonRealDAG`, `eval_circuitOfMonRealDAG`):** embeds any
   `D : Cslib.Logic.PL.CuttingPlanes.MonRealDAG N ℝ` into `MonotoneRealCircuit 2 N D.size`
   preserving evaluation identically on every `x : Finset (Fin N)`.

## Main definitions

* `Cslib.Circuits.Monotone.RealWPluck.evalGate`: value computed at internal gate `g` of a
  `MonotoneRealCircuit`.
* `Cslib.Circuits.Monotone.RealWPluck.circuitOfMonRealDAG`: canonical zero-loss embedding of
  `Cslib.Logic.PL.CuttingPlanes.MonRealDAG N ℝ` into `MonotoneRealCircuit 2 N D.size`.

## Main results

* `Cslib.Circuits.Monotone.RealWPluck.evalPrefix_eq`,
  `Cslib.Circuits.Monotone.RealWPluck.evalGate_eq`,
  `Cslib.Circuits.Monotone.RealWPluck.evalWire_gate_eq_evalPrefix`,
  `Cslib.Circuits.Monotone.RealWPluck.evalPrefix_succ_last`: prefix invariance and recursive
  gate/wire evaluation for `MonotoneRealCircuit`.
* `Cslib.Circuits.Monotone.RealWPluck.circuit_to_triangleDAG`,
  `Cslib.Circuits.Monotone.RealWPluck.triangleDAG_to_circuit`: bidirectional conversions between
  separating fan-in-2 monotone real circuits and covering Triangle-DAGs.
* `Cslib.Circuits.Monotone.RealWPluck.minTriangleDAGSize_ne_top_of_not_subset`: finiteness of
  `minTriangleDAGSize U V` on monotone-separable nonempty `(U, V)`.
* `Cslib.Circuits.Monotone.RealWPluck.minMonotoneRealCircuitSize_eq_minTriangleDAGSize`: exact size
  equivalence `minMonotoneRealCircuitSize U V = minTriangleDAGSize U V` in `ℕ∞`
  ([HrubesPudlak2018], Section 3 Theorem 5).
* `Cslib.Circuits.Monotone.RealWPluck.eval_circuitOfMonRealDAG`: evaluation agreement between
  `circuitOfMonRealDAG D` and `D.eval`.

## References

* [P. Hrubeš and P. Pudlák, *A note on monotone real circuits*][HrubesPudlak2018]
* [P. Pudlák, *Lower bounds for resolution and cutting plane proofs and monotone
  computations*][Pudlak1997]
-/

public section

namespace Cslib.Circuits.Monotone.RealWPluck

/-! ### Gate Evaluation Helpers -/

/-- Evaluating a prefix `m₁ ≤ m₂ ≤ S` of a monotone real circuit agrees with evaluating the
longer prefix `m₂` at every index `i : Fin m₁`. -/
theorem evalPrefix_eq {k N S : ℕ} (C : MonotoneRealCircuit k N S) (x : Finset (Fin N))
    {m₁ m₂ : ℕ} (h₁₂ : m₁ ≤ m₂) (hm₂ : m₂ ≤ S) (i : Fin m₁) :
    C.evalPrefix x m₁ (le_trans h₁₂ hm₂) i =
      C.evalPrefix x m₂ hm₂ ⟨i.val, lt_of_lt_of_le i.isLt h₁₂⟩ := by
  induction m₂ with
  | zero => exact absurd i.isLt (by omega)
  | succ m₂ ih =>
    by_cases hlt : m₁ ≤ m₂
    · rw [ih hlt (Nat.le_of_succ_le hm₂), C.evalPrefix_succ_lt x hm₂ _ (lt_of_lt_of_le i.isLt hlt)]
    · have heq : m₁ = m₂ + 1 := by omega
      subst heq
      rfl

/-- Value computed at internal gate `g : Fin S` of a monotone real circuit `C` on input `x`. -/
@[expose] def evalGate {k N S : ℕ} (C : MonotoneRealCircuit k N S) (x : Finset (Fin N))
    (g : Fin S) : ℝ :=
  C.evalPrefix x S le_rfl g

private theorem evalWire_gate_eq_evalGate {k N S : ℕ} (C : MonotoneRealCircuit k N S)
    (x : Finset (Fin N)) {g : ℕ} (hg : g ≤ S) (prev : Fin g) :
    C.evalWire x hg (Wire.gate prev) = evalGate C x ⟨prev.val, lt_of_lt_of_le prev.isLt hg⟩ := rfl

/-- Unfolding `evalGate C x g` as `C.gateFn g` applied to the evaluated input wires of gate `g`. -/
theorem evalGate_eq {k N S : ℕ} (C : MonotoneRealCircuit k N S) (x : Finset (Fin N)) (g : Fin S) :
    evalGate C x g = C.gateFn g (fun j => C.evalWire x (Nat.le_of_lt g.isLt) (C.gateIn g j)) := by
  rw [evalGate, ← evalPrefix_eq C x (Nat.succ_le_of_lt g.isLt) le_rfl ⟨g.val, Nat.lt_succ_self _⟩]
  conv_lhs => unfold MonotoneRealCircuit.evalPrefix
  simp only [lt_irrefl, ↓reduceDIte]
  refine congrArg (C.gateFn g) (funext fun j => ?_)
  cases C.gateIn g j with
  | const _ | input _ => rfl
  | gate prev => exact evalPrefix_eq C x (Nat.le_of_lt g.isLt) le_rfl prev

/-- Evaluating a gate wire `Wire.gate prev` agrees with `evalPrefix` at depth `g`. -/
theorem evalWire_gate_eq_evalPrefix {k N S : ℕ} (C : MonotoneRealCircuit k N S)
    (x : Finset (Fin N)) {g : ℕ} (hg : g ≤ S) (prev : Fin g) :
    C.evalWire x hg (Wire.gate prev) = C.evalPrefix x g hg prev :=
  (evalPrefix_eq C x hg le_rfl prev).symm

/-- One-step unfolding of `evalPrefix` at its last gate `m`. -/
theorem evalPrefix_succ_last {k N S : ℕ} (C : MonotoneRealCircuit k N S)
    (x : Finset (Fin N)) {m : ℕ} (hm : m + 1 ≤ S) :
    C.evalPrefix x (m + 1) hm ⟨m, Nat.lt_succ_self m⟩ =
      C.gateFn ⟨m, hm⟩ (fun j => C.evalWire x (Nat.le_of_succ_le hm) (C.gateIn ⟨m, hm⟩ j)) := by
  rw [evalPrefix_eq C x hm le_rfl ⟨m, Nat.lt_succ_self m⟩]
  exact evalGate_eq C x ⟨m, hm⟩

/-! ### Monotone Real Circuits → Triangle-DAGs -/

private def wireIsConst {N g : ℕ} : Wire N g → Bool
  | Wire.const _ => true
  | Wire.input _ => false
  | Wire.gate _ => false

private def wireToTri {n g : ℕ} : (w : Wire n g) → wireIsConst w = false → TriSource n g
  | Wire.const _, h => Bool.noConfusion h
  | Wire.input i, _ => Sum.inl i
  | Wire.gate j, _ => Sum.inr j

private def liftWire {N g₁ g₂ : ℕ} (h : g₁ ≤ g₂) : Wire N g₁ → Wire N g₂
  | Wire.const c => Wire.const c
  | Wire.input i => Wire.input i
  | Wire.gate j => Wire.gate ⟨j.val, lt_of_lt_of_le j.isLt h⟩

private def remWire {N : ℕ} (g₀ target : ℕ) (u : Wire N g₀) {k : ℕ}
    (hk1 : ∀ p < k, p < g₀ → p < target)
    (hk2 : g₀ < k → g₀ ≤ target)
    (hk3 : ∀ p < k, g₀ < p → p - 1 < target) : Wire N k → Wire N target
  | Wire.const c => Wire.const c
  | Wire.input i => Wire.input i
  | Wire.gate prev =>
    if h1 : prev.val < g₀ then
      Wire.gate ⟨prev.val, hk1 prev.val prev.isLt h1⟩
    else if h2 : prev.val = g₀ then
      liftWire (hk2 (h2 ▸ prev.isLt)) u
    else
      Wire.gate ⟨prev.val - 1, hk3 prev.val prev.isLt (by omega)⟩

private def adjWire {N k : ℕ} (g₀ : ℕ) (ψ : ℝ → ℝ) : Wire N k → ℝ → ℝ
  | Wire.const _, r => r
  | Wire.input _, r => r
  | Wire.gate prev, r => if prev.val = g₀ then ψ r else r

private lemma adjWire_mono {N k : ℕ} (g₀ : ℕ) {ψ : ℝ → ℝ} (hψ : Monotone ψ) (w : Wire N k) :
    Monotone (adjWire g₀ ψ w) := fun _ _ hab => by
  cases w with
  | const _ | input _ => exact hab
  | gate prev =>
    dsimp only [adjWire]
    split_ifs
    · exact hψ hab
    · exact hab

private def embFin {m : ℕ} (g₀ : Fin (m + 1)) (i : Fin m) : Fin (m + 1) :=
  if _ : i.val < g₀.val then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

@[local grind =]
private theorem embFin_val {m : ℕ} (g₀ : Fin (m + 1)) (i : Fin m) :
    (embFin g₀ i).val = if i.val < g₀.val then i.val else i.val + 1 := by
  dsimp only [embFin]
  split_ifs <;> rfl

private theorem embFin_lt {m : ℕ} (g₀ : Fin (m + 1)) (p : ℕ) (hp : p < g₀.val) :
    embFin g₀ ⟨p, by omega⟩ = ⟨p, by omega⟩ := Fin.ext (by grind)

private theorem embFin_ge {m : ℕ} (g₀ : Fin (m + 1)) (p : ℕ)
    (hp1 : g₀.val < p) (hp2 : p < m + 1) :
    embFin g₀ ⟨p - 1, by omega⟩ = ⟨p, hp2⟩ := Fin.ext (by grind)

private theorem remWire_eval {n m : ℕ}
    (C : MonotoneRealCircuit 2 n (m + 1)) (C' : MonotoneRealCircuit 2 n m)
    (g₀ : Fin (m + 1)) (u : Wire n g₀.val) (ψ : ℝ → ℝ)
    (heq : ∀ x, evalGate C x g₀ = ψ (C.evalWire x (Nat.le_of_lt g₀.isLt) u))
    (x : Finset (Fin n)) (k target : ℕ) (hk : k ≤ m + 1) (ht : target ≤ m)
    (hk1 : ∀ p < k, p < g₀.val → p < target)
    (hk2 : g₀.val < k → g₀.val ≤ target)
    (hk3 : ∀ p < k, g₀.val < p → p - 1 < target)
    (hprev : ∀ p : Fin target,
      evalGate C' x ⟨p.val, lt_of_lt_of_le p.isLt ht⟩ =
        evalGate C x (embFin g₀ ⟨p.val, lt_of_lt_of_le p.isLt ht⟩))
    (w : Wire n k) :
    adjWire g₀.val ψ w (C'.evalWire x ht (remWire g₀.val target u hk1 hk2 hk3 w)) =
      C.evalWire x hk w := by
  cases w with
  | const _ | input _ => rfl
  | gate prev =>
    dsimp only [remWire, adjWire]
    rcases lt_trichotomy prev.val g₀.val with h1 | h2 | h3
    · simp only [h1, h1.ne, ↓reduceDIte, ↓reduceIte, evalWire_gate_eq_evalGate]
      rw [hprev ⟨prev.val, hk1 prev.val prev.isLt h1⟩, embFin_lt g₀ prev.val h1]
    · simp only [h2, lt_irrefl, ↓reduceDIte, ↓reduceIte]
      rw [show C'.evalWire x ht (liftWire (hk2 (h2 ▸ prev.isLt)) u) =
          C.evalWire x (Nat.le_of_lt g₀.isLt) u by
        cases u with
        | const _ | input _ => rfl
        | gate p =>
          rw [liftWire, evalWire_gate_eq_evalGate, evalWire_gate_eq_evalGate,
            hprev ⟨p.val, lt_of_lt_of_le p.isLt (hk2 (h2 ▸ prev.isLt))⟩, embFin_lt g₀ p.val p.isLt],
        ← heq x, evalWire_gate_eq_evalGate]
      exact congrArg (evalGate C x) (Fin.ext h2.symm)
    · simp only [not_lt_of_gt h3, h3.ne', ↓reduceDIte, ↓reduceIte, evalWire_gate_eq_evalGate]
      rw [hprev ⟨prev.val - 1, hk3 prev.val prev.isLt h3⟩,
        embFin_ge g₀ prev.val h3 (lt_of_lt_of_le prev.isLt hk)]

private theorem eliminate_gate {n m : ℕ} {U V : Finset (Finset (Fin n))}
    (C : MonotoneRealCircuit 2 n (m + 1)) (hsep : Separates C U V)
    (g₀ : Fin (m + 1)) (u : Wire n g₀.val) (ψ : ℝ → ℝ) (hψ : Monotone ψ)
    (heq : ∀ x, evalGate C x g₀ = ψ (C.evalWire x (Nat.le_of_lt g₀.isLt) u)) :
    ∃ C' : MonotoneRealCircuit 2 n m, Separates C' U V := by
  let C' : MonotoneRealCircuit 2 n m :=
    { gateFn := fun i v =>
        C.gateFn (embFin g₀ i) (fun j => adjWire g₀.val ψ (C.gateIn (embFin g₀ i) j) (v j))
      gateMono := fun i _ _ hab =>
        C.gateMono (embFin g₀ i) _ _ fun j => adjWire_mono g₀.val hψ _ (hab j)
      gateIn := fun i j =>
        remWire g₀.val i.val u (fun _ _ _ => by grind) (fun _ => by grind) (fun _ _ _ => by grind)
          (C.gateIn (embFin g₀ i) j)
      out := remWire g₀.val m u (fun _ _ _ => by omega) (fun _ => by omega)
        (fun _ _ _ => by omega) C.out }
  have hgate_eq : ∀ x (i : Fin m), evalGate C' x i = evalGate C x (embFin g₀ i) := fun x i => by
    induction hi : i.val using Nat.strong_induction_on generalizing i with
    | _ idx ih =>
      rw [evalGate_eq C' x i, evalGate_eq C x (embFin g₀ i)]
      exact congrArg (C.gateFn (embFin g₀ i)) <| funext fun j =>
        remWire_eval C C' g₀ u ψ heq x (embFin g₀ i).val i.val
          (Nat.le_of_lt (embFin g₀ i).isLt) (Nat.le_of_lt i.isLt)
          (fun _ _ _ => by grind) (fun _ => by grind) (fun _ _ _ => by grind)
          (fun p => ih p.val (hi ▸ p.isLt) ⟨p.val, lt_trans p.isLt i.isLt⟩ rfl) _
  refine ⟨C', fun x hx y hy => lt_of_not_ge fun hle => not_lt_of_ge
    (adjWire_mono g₀.val hψ C.out hle) ?_⟩
  have hout (z) : adjWire g₀.val ψ C.out (C'.eval z) = C.eval z :=
    remWire_eval C C' g₀ u ψ heq z (m + 1) m le_rfl le_rfl
      (fun _ _ _ => by omega) (fun _ => by omega) (fun _ _ _ => by omega) (hgate_eq z) C.out
  rw [hout x, hout y]
  exact hsep x hx y hy

private theorem ite_one_zero_lt_iff {P Q : Prop} [Decidable P] [Decidable Q] :
    (if Q then (1 : ℝ) else 0) < (if P then 1 else 0) ↔ P ∧ ¬ Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private theorem circuit_to_triangleDAG_of_no_const {n S : ℕ} {U V : Finset (Finset (Fin n))}
    (hU : U.Nonempty) (hV : V.Nonempty)
    (C : MonotoneRealCircuit 2 n S) (hsep : Separates C U V)
    (hgate_nc : ∀ g : Fin S, ∀ j : Fin 2, wireIsConst (C.gateIn g j) = false) :
    Nonempty (TriangleDAG n S U V) := by
  have hout_nc : wireIsConst C.out = false := by
    cases hw : C.out with
    | const _ =>
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := And.intro hU hV
      simpa only [MonotoneRealCircuit.eval, hw, MonotoneRealCircuit.evalWire_const,
        lt_self_iff_false] using hsep x hx y hy
    | input _ | gate _ => rfl
  have hwire_lt {g : ℕ} (hg : g ≤ S) (w : Wire n g) (hw : wireIsConst w = false)
      (x y : Finset (Fin n)) (hlt : C.evalWire y hg w < C.evalWire x hg w) :
      match wireToTri w hw with
      | Sum.inl i => i ∈ x ∧ i ∉ y
      | Sum.inr j => evalGate C y ⟨j.val, lt_of_lt_of_le j.isLt hg⟩ <
          evalGate C x ⟨j.val, lt_of_lt_of_le j.isLt hg⟩ := by
    cases w with
    | const _ => exact Bool.noConfusion hw
    | input _ => exact ite_one_zero_lt_iff.mp hlt
    | gate _ => exact hlt
  refine ⟨{
    left := fun g => wireToTri (C.gateIn g 0) (hgate_nc g 0)
    right := fun g => wireToTri (C.gateIn g 1) (hgate_nc g 1)
    upper := fun g x => evalGate C x g
    lower := fun g y => evalGate C y g
    out := wireToTri C.out hout_nc
    cover_step := fun g x _ y _ hlt => by
      rw [evalGate_eq, evalGate_eq] at hlt
      obtain ⟨j, hj⟩ : ∃ j : Fin 2, C.evalWire y (Nat.le_of_lt g.isLt) (C.gateIn g j) <
          C.evalWire x (Nat.le_of_lt g.isLt) (C.gateIn g j) :=
        by_contra fun hall => not_lt_of_ge (C.gateMono g _ _ (by push Not at hall; exact hall)) hlt
      fin_cases j
      · left
        have h := hwire_lt (Nat.le_of_lt g.isLt) _ (hgate_nc g 0) x y hj
        cases hwt : wireToTri (C.gateIn g 0) (hgate_nc g 0) <;> rwa [hwt] at h
      · right
        have h := hwire_lt (Nat.le_of_lt g.isLt) _ (hgate_nc g 1) x y hj
        cases hwt : wireToTri (C.gateIn g 1) (hgate_nc g 1) <;> rwa [hwt] at h
    cover_root := fun x hx y hy => hwire_lt le_rfl C.out hout_nc x y (hsep x hx y hy)
  }⟩

/-- Every fan-in-2 monotone real circuit of size `S` separating nonempty `U × V` induces a
Triangle-DAG of size `S' ≤ S` covering `U × V` [HrubesPudlak2018]. -/
theorem circuit_to_triangleDAG {n : ℕ} {U V : Finset (Finset (Fin n))}
    (hU : U.Nonempty) (hV : V.Nonempty) :
    ∀ S : ℕ, (∃ C : MonotoneRealCircuit 2 n S, Separates C U V) →
      ∃ S' ≤ S, Nonempty (TriangleDAG n S' U V) := fun S => by
  induction S using Nat.strong_induction_on with
  | _ S ih =>
    rintro ⟨C, hsep⟩
    by_cases hconst : ∃ g : Fin S, ∃ j : Fin 2, wireIsConst (C.gateIn g j) = true
    · obtain ⟨g₀, j₀, hj₀⟩ := hconst
      cases S with
      | zero => exact Fin.elim0 g₀
      | succ m =>
        obtain ⟨S', hS'le, hT⟩ := ih m (Nat.lt_succ_self m) <| by
          cases hw : C.gateIn g₀ j₀ with
          | const c₀ =>
            let j₁ : Fin 2 := if j₀ = 0 then 1 else 0
            refine eliminate_gate C hsep g₀ (C.gateIn g₀ j₁)
              (fun r => C.gateFn g₀ (fun j => if j = j₀ then c₀ else r))
              (fun _ _ hab => C.gateMono g₀ _ _ fun _ => by
                split_ifs <;> first | exact le_rfl | exact hab)
              fun x => (evalGate_eq C x g₀).trans <| congrArg (C.gateFn g₀) <| funext fun j => ?_
            by_cases hj : j = j₀
            · subst hj
              simp only [↓reduceIte, hw, MonotoneRealCircuit.evalWire_const]
            · simp only [hj, ↓reduceIte]
              rw [show j = j₁ by fin_cases j <;> fin_cases j₀ <;> simp [j₁] at hj ⊢]
          | input _ | gate _ => rw [hw] at hj₀; exact Bool.noConfusion hj₀
        exact ⟨S', hS'le.trans (Nat.le_succ m), hT⟩
    · push Not at hconst
      exact ⟨S, le_rfl, circuit_to_triangleDAG_of_no_const hU hV C hsep fun g j =>
        Bool.eq_false_iff.mpr (hconst g j)⟩

/-! ### Triangle-DAGs → Monotone Real Circuits -/

private def triToWire {n g : ℕ} : TriSource n g → Wire n g
  | Sum.inl i => Wire.input i
  | Sum.inr j => Wire.gate j

private def triAVal {n S : ℕ} {U V : Finset (Finset (Fin n))} (T : TriangleDAG n S U V)
    {g : ℕ} (hg : g ≤ S) : TriSource n g → Finset (Fin n) → ℝ
  | Sum.inl i, x => if i ∈ x then 1 else 0
  | Sum.inr j, x => T.upper ⟨j.val, lt_of_lt_of_le j.isLt hg⟩ x

private def triBVal {n S : ℕ} {U V : Finset (Finset (Fin n))} (T : TriangleDAG n S U V)
    {g : ℕ} (hg : g ≤ S) : TriSource n g → Finset (Fin n) → ℝ
  | Sum.inl i, y => if i ∈ y then 1 else 0
  | Sum.inr j, y => T.lower ⟨j.val, lt_of_lt_of_le j.isLt hg⟩ y

private theorem tri_lt_iff {n S : ℕ} {U V : Finset (Finset (Fin n))} (T : TriangleDAG n S U V)
    {g : ℕ} (hg : g ≤ S) (s : TriSource n g) (x y : Finset (Fin n)) :
    triBVal T hg s y < triAVal T hg s x ↔
      match s with
      | Sum.inl i => i ∈ x ∧ i ∉ y
      | Sum.inr j => T.lower ⟨j.val, lt_of_lt_of_le j.isLt hg⟩ y <
          T.upper ⟨j.val, lt_of_lt_of_le j.isLt hg⟩ x := by
  cases s with
  | inl _ => exact ite_one_zero_lt_iff
  | inr _ => rfl

private noncomputable def triM {n S : ℕ} {U V : Finset (Finset (Fin n))}
    (hU : U.Nonempty) (hV : V.Nonempty) (T : TriangleDAG n S U V) (g : Fin S) : ℝ :=
  1 + max (U.sup' hU (T.upper g)) (V.sup' hV (T.lower g))

private noncomputable def triCand {n S : ℕ} {U V : Finset (Finset (Fin n))}
    (hU : U.Nonempty) (hV : V.Nonempty) (T : TriangleDAG n S U V)
    (g : Fin S) (v : Fin 2 → ℝ) : Finset ℝ :=
  open Classical in
  insert (triM hU hV T g)
    ((V.filter (fun y =>
        v 0 ≤ triBVal T (Nat.le_of_lt g.isLt) (T.left g) y ∧
        v 1 ≤ triBVal T (Nat.le_of_lt g.isLt) (T.right g) y)).image (T.lower g))

private theorem mem_triCand {n S : ℕ} {U V : Finset (Finset (Fin n))}
    (hU : U.Nonempty) (hV : V.Nonempty) (T : TriangleDAG n S U V)
    (g : Fin S) (v : Fin 2 → ℝ) {r : ℝ} :
    r ∈ triCand hU hV T g v ↔
      r = triM hU hV T g ∨
        ∃ y ∈ V,
          (v 0 ≤ triBVal T (Nat.le_of_lt g.isLt) (T.left g) y ∧
           v 1 ≤ triBVal T (Nat.le_of_lt g.isLt) (T.right g) y) ∧
          T.lower g y = r := by
  classical
  simp only [triCand, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, and_assoc]

private noncomputable def triGateFn {n S : ℕ} {U V : Finset (Finset (Fin n))}
    (hU : U.Nonempty) (hV : V.Nonempty) (T : TriangleDAG n S U V)
    (g : Fin S) (v : Fin 2 → ℝ) : ℝ :=
  (triCand hU hV T g v).inf' (by unfold triCand; exact Finset.insert_nonempty _ _) id

private theorem triGateFn_mono {n S : ℕ} {U V : Finset (Finset (Fin n))}
    (hU : U.Nonempty) (hV : V.Nonempty) (T : TriangleDAG n S U V) (g : Fin S) :
    IsMonotoneGate 2 (triGateFn hU hV T g) := fun a b hab =>
  Finset.le_inf' _ _ fun _ hr => Finset.inf'_le id <| (mem_triCand hU hV T g a).mpr <|
    ((mem_triCand hU hV T g b).mp hr).imp_right fun ⟨y, hyV, ⟨h0, h1⟩, hr⟩ =>
      ⟨y, hyV, ⟨(hab 0).trans h0, (hab 1).trans h1⟩, hr⟩

private theorem triGateFn_lower {n S : ℕ} {U V : Finset (Finset (Fin n))}
    (hU : U.Nonempty) (hV : V.Nonempty) (T : TriangleDAG n S U V)
    (g : Fin S) (y : Finset (Fin n)) (hy : y ∈ V) :
    triGateFn hU hV T g (fun j => if j = 0 then triBVal T (Nat.le_of_lt g.isLt) (T.left g) y
      else triBVal T (Nat.le_of_lt g.isLt) (T.right g) y) ≤ T.lower g y :=
  Finset.inf'_le id <| (mem_triCand hU hV T g _).mpr <| Or.inr ⟨y, hy, ⟨by simp, by simp⟩, rfl⟩

private theorem triGateFn_upper {n S : ℕ} {U V : Finset (Finset (Fin n))}
    (hU : U.Nonempty) (hV : V.Nonempty) (T : TriangleDAG n S U V)
    (g : Fin S) (x : Finset (Fin n)) (hx : x ∈ U) :
    T.upper g x ≤ triGateFn hU hV T g
      (fun j => if j = 0 then triAVal T (Nat.le_of_lt g.isLt) (T.left g) x
        else triAVal T (Nat.le_of_lt g.isLt) (T.right g) x) := by
  refine Finset.le_inf' _ _ fun _ hr => ?_
  rcases (mem_triCand hU hV T g _).mp hr with rfl | ⟨y, hyV, ⟨h0, h1⟩, rfl⟩
  · dsimp only [id]
    linarith [(Finset.le_sup' (T.upper g) hx).trans (le_max_left _ (V.sup' hV (T.lower g))),
      show triM hU hV T g = 1 + max (U.sup' hU (T.upper g)) (V.sup' hV (T.lower g)) from rfl]
  · simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff] at h0 h1
    refine le_of_not_gt fun hlt => (T.cover_step g x hx y hyV hlt).elim
      (fun hL => not_lt_of_ge h0 ((tri_lt_iff T _ (T.left g) x y).mpr
        (by cases h : T.left g <;> rwa [h] at hL)))
      (fun hR => not_lt_of_ge h1 ((tri_lt_iff T _ (T.right g) x y).mpr
        (by cases h : T.right g <;> rwa [h] at hR)))

/-- Fan-in-2 monotone real circuit of size `S` constructed from a Triangle-DAG `T` covering
`U × V` [HrubesPudlak2018]. -/
private noncomputable def circuitOfTriangleDAG {n S : ℕ} {U V : Finset (Finset (Fin n))}
    (hU : U.Nonempty) (hV : V.Nonempty) (T : TriangleDAG n S U V) :
    MonotoneRealCircuit 2 n S where
  gateFn := triGateFn hU hV T
  gateMono := triGateFn_mono hU hV T
  gateIn := fun g j => if j = 0 then triToWire (T.left g) else triToWire (T.right g)
  out := triToWire T.out

private def zeroCircuit (n S : ℕ) : MonotoneRealCircuit 2 n S where
  gateFn _ _ := 0
  gateMono _ _ _ _ := le_rfl
  gateIn _ _ := Wire.const 0
  out := Wire.const 0

/-- Every Triangle-DAG of size `S` covering `U × V` yields a fan-in-2 monotone real
circuit of size `S` separating `U × V` ([HrubesPudlak2018], Section 3 Theorem 5). -/
theorem triangleDAG_to_circuit {n S : ℕ} {U V : Finset (Finset (Fin n))}
    (T : TriangleDAG n S U V) :
    ∃ C : MonotoneRealCircuit 2 n S, Separates C U V := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · exact ⟨zeroCircuit n S, fun _ hx => absurd hx (Finset.notMem_empty _)⟩
  rcases V.eq_empty_or_nonempty with rfl | hV
  · exact ⟨zeroCircuit n S, fun _ _ _ hy => absurd hy (Finset.notMem_empty _)⟩
  let C := circuitOfTriangleDAG hU hV T
  have hbounds : ∀ (g : Fin S),
      (∀ x ∈ U, T.upper g x ≤ evalGate C x g) ∧
      (∀ y ∈ V, evalGate C y g ≤ T.lower g y) := fun g => by
    induction hg : g.val using Nat.strong_induction_on generalizing g with
    | _ idx ih =>
      have hsrc (s : TriSource n g.val) :
          (∀ x ∈ U, triAVal T (Nat.le_of_lt g.isLt) s x ≤
            C.evalWire x (Nat.le_of_lt g.isLt) (triToWire s)) ∧
          (∀ y ∈ V, C.evalWire y (Nat.le_of_lt g.isLt) (triToWire s) ≤
            triBVal T (Nat.le_of_lt g.isLt) s y) :=
        match s with
        | Sum.inl _ => ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩
        | Sum.inr j => ih j.val (by omega) ⟨j.val, lt_trans j.isLt g.isLt⟩ rfl
      refine ⟨fun x hx => (triGateFn_upper hU hV T g x hx).trans <| (evalGate_eq C x g).symm ▸
          triGateFn_mono hU hV T g _ _ fun j => by
            fin_cases j
            · exact (hsrc (T.left g)).1 x hx
            · exact (hsrc (T.right g)).1 x hx,
        fun y hy => (evalGate_eq C y g).symm ▸ (triGateFn_mono hU hV T g _ _ fun j => by
            fin_cases j
            · exact (hsrc (T.left g)).2 y hy
            · exact (hsrc (T.right g)).2 y hy).trans (triGateFn_lower hU hV T g y hy)⟩
  refine ⟨C, fun x hx y hy => ?_⟩
  have hroot := (tri_lt_iff T le_rfl T.out x y).mpr (T.cover_root x hx y hy)
  cases h : T.out with
  | inl _ =>
    simpa only [C, circuitOfTriangleDAG, MonotoneRealCircuit.eval,
      MonotoneRealCircuit.evalWire_input, h, triToWire, triAVal, triBVal] using hroot
  | inr j =>
    have hval (z) : C.eval z = evalGate C z j := by
      simp only [MonotoneRealCircuit.eval,
        show C.out = Wire.gate j by simp [C, circuitOfTriangleDAG, h, triToWire],
        evalWire_gate_eq_evalGate]
    simp only [h, triAVal, triBVal] at hroot
    rw [hval y, hval x]
    exact ((hbounds j).2 y hy).trans_lt (hroot.trans_le ((hbounds j).1 x hx))

/-! ### Monotone DNF Existence and Exact Size Equivalence -/

private def shiftWire {N : ℕ} (d : ℕ) {k target : ℕ} (h : d + k ≤ target) :
    Wire N k → Wire N target
  | Wire.const c => Wire.const c
  | Wire.input i => Wire.input i
  | Wire.gate j => Wire.gate ⟨d + j.val, by omega⟩

private def inputCircuit {n : ℕ} (i : Fin n) : MonotoneRealCircuit 2 n 0 where
  gateFn := Fin.elim0
  gateMono := fun g => Fin.elim0 g
  gateIn := fun g => Fin.elim0 g
  out := Wire.input i

private def combineCircuit {n S₁ S₂ : ℕ}
    (C₁ : MonotoneRealCircuit 2 n S₁) (C₂ : MonotoneRealCircuit 2 n S₂)
    (op : ℝ → ℝ → ℝ) (hop : ∀ a₁ a₂ b₁ b₂, a₁ ≤ b₁ → a₂ ≤ b₂ → op a₁ a₂ ≤ op b₁ b₂) :
    MonotoneRealCircuit 2 n (S₁ + S₂ + 1) where
  gateFn g v :=
    if h1 : g.val < S₁ then C₁.gateFn ⟨g.val, h1⟩ v
    else if h2 : g.val < S₁ + S₂ then C₂.gateFn ⟨g.val - S₁, by omega⟩ v
    else op (v 0) (v 1)
  gateMono g a b hab := by
    dsimp only
    split_ifs with h1 h2
    · exact C₁.gateMono ⟨g.val, h1⟩ a b hab
    · exact C₂.gateMono ⟨g.val - S₁, by omega⟩ a b hab
    · exact hop (a 0) (a 1) (b 0) (b 1) (hab 0) (hab 1)
  gateIn g j :=
    if h1 : g.val < S₁ then C₁.gateIn ⟨g.val, h1⟩ j
    else if h2 : g.val < S₁ + S₂ then
      shiftWire S₁ (show S₁ + (⟨g.val - S₁, by omega⟩ : Fin S₂).val ≤ g.val by dsimp only; omega)
        (C₂.gateIn ⟨g.val - S₁, by omega⟩ j)
    else if j = 0 then liftWire (by omega) C₁.out
    else shiftWire S₁ (by omega) C₂.out
  out := Wire.gate ⟨S₁ + S₂, by omega⟩

private theorem evalGate_combineCircuit_left {n S₁ S₂ : ℕ}
    (C₁ : MonotoneRealCircuit 2 n S₁) (C₂ : MonotoneRealCircuit 2 n S₂)
    (op : ℝ → ℝ → ℝ) (hop : ∀ a₁ a₂ b₁ b₂, a₁ ≤ b₁ → a₂ ≤ b₂ → op a₁ a₂ ≤ op b₁ b₂)
    (x : Finset (Fin n)) (g : Fin S₁) :
    evalGate (combineCircuit C₁ C₂ op hop) x ⟨g.val, by omega⟩ = evalGate C₁ x g := by
  rcases g with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [evalGate_eq, evalGate_eq]
    simp only [combineCircuit, hk, ↓reduceDIte]
    refine congrArg (C₁.gateFn ⟨k, hk⟩) (funext fun j => ?_)
    cases C₁.gateIn ⟨k, hk⟩ j with
    | const _ | input _ => rfl
    | gate prev => exact ih prev.val prev.isLt (lt_trans prev.isLt hk)

private theorem evalWire_shiftWire {n S₁ S₂ k target : ℕ}
    (C₁ : MonotoneRealCircuit 2 n S₁) (C₂ : MonotoneRealCircuit 2 n S₂)
    (op : ℝ → ℝ → ℝ) (hop : ∀ a₁ a₂ b₁ b₂, a₁ ≤ b₁ → a₂ ≤ b₂ → op a₁ a₂ ≤ op b₁ b₂)
    (x : Finset (Fin n)) (hk : k ≤ S₂) (ht : target ≤ S₁ + S₂ + 1) (h : S₁ + k ≤ target)
    (hprev : ∀ prev : Fin k,
      evalGate (combineCircuit C₁ C₂ op hop) x ⟨S₁ + prev.val, by omega⟩ =
        evalGate C₂ x ⟨prev.val, lt_of_lt_of_le prev.isLt hk⟩)
    (w : Wire n k) :
    (combineCircuit C₁ C₂ op hop).evalWire x ht (shiftWire S₁ h w) = C₂.evalWire x hk w := by
  cases w with
  | const _ | input _ => rfl
  | gate prev => exact hprev prev

private theorem evalGate_combineCircuit_right {n S₁ S₂ : ℕ}
    (C₁ : MonotoneRealCircuit 2 n S₁) (C₂ : MonotoneRealCircuit 2 n S₂)
    (op : ℝ → ℝ → ℝ) (hop : ∀ a₁ a₂ b₁ b₂, a₁ ≤ b₁ → a₂ ≤ b₂ → op a₁ a₂ ≤ op b₁ b₂)
    (x : Finset (Fin n)) (g : Fin S₂) :
    evalGate (combineCircuit C₁ C₂ op hop) x ⟨S₁ + g.val, by omega⟩ = evalGate C₂ x g := by
  rcases g with ⟨k, hk⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [evalGate_eq, evalGate_eq]
    have hnot1 : ¬ (S₁ + k < S₁) := by omega
    have h2 : S₁ + k < S₁ + S₂ := by omega
    have hfn : (combineCircuit C₁ C₂ op hop).gateFn ⟨S₁ + k, by omega⟩ =
        C₂.gateFn ⟨S₁ + k - S₁, by omega⟩ := by
      funext v
      simp only [combineCircuit, hnot1, h2, ↓reduceDIte]
    have hgate (j : Fin 2) : (combineCircuit C₁ C₂ op hop).gateIn ⟨S₁ + k, by omega⟩ j =
        shiftWire S₁ (show S₁ + (⟨S₁ + k - S₁, by omega⟩ : Fin S₂).val ≤ S₁ + k by
          dsimp only
          omega) (C₂.gateIn ⟨S₁ + k - S₁, by omega⟩ j) := by
      simp only [combineCircuit, hnot1, h2, ↓reduceDIte]
    rw [hfn]
    simp_rw [hgate, evalWire_shiftWire C₁ C₂ op hop x
      (Nat.le_of_lt (show S₁ + k - S₁ < S₂ by omega)) _ _
      (fun prev => ih prev.val (by have := prev.isLt; omega) (by have := prev.isLt; omega))]
    exact congrArg (fun idx : Fin S₂ =>
      C₂.gateFn idx (fun j => C₂.evalWire x (Nat.le_of_lt idx.isLt) (C₂.gateIn idx j)))
      (Fin.ext (Nat.add_sub_cancel_left S₁ k))

private theorem eval_combineCircuit {n S₁ S₂ : ℕ}
    (C₁ : MonotoneRealCircuit 2 n S₁) (C₂ : MonotoneRealCircuit 2 n S₂)
    (op : ℝ → ℝ → ℝ) (hop : ∀ a₁ a₂ b₁ b₂, a₁ ≤ b₁ → a₂ ≤ b₂ → op a₁ a₂ ≤ op b₁ b₂)
    (x : Finset (Fin n)) :
    (combineCircuit C₁ C₂ op hop).eval x = op (C₁.eval x) (C₂.eval x) := by
  change evalGate (combineCircuit C₁ C₂ op hop) x ⟨S₁ + S₂, by omega⟩ = op (C₁.eval x) (C₂.eval x)
  rw [evalGate_eq]
  have hfn : (combineCircuit C₁ C₂ op hop).gateFn ⟨S₁ + S₂, by omega⟩ =
      fun v => op (v 0) (v 1) := by
    funext v
    simp [combineCircuit]
  have hin0 : (combineCircuit C₁ C₂ op hop).gateIn ⟨S₁ + S₂, by omega⟩ 0 =
      liftWire (show S₁ ≤ S₁ + S₂ by omega) C₁.out := by
    simp [combineCircuit]
  have hin1 : (combineCircuit C₁ C₂ op hop).gateIn ⟨S₁ + S₂, by omega⟩ 1 =
      shiftWire S₁ (show S₁ + S₂ ≤ S₁ + S₂ by omega) C₂.out := by
    simp [combineCircuit]
  rw [hfn]
  dsimp only
  rw [hin0, hin1]
  refine congrArg₂ op ?_ (evalWire_shiftWire C₁ C₂ op hop x le_rfl _ _
    (evalGate_combineCircuit_right C₁ C₂ op hop x) C₂.out)
  cases h : C₁.out with
  | const _ | input _ => simp [MonotoneRealCircuit.eval, h, liftWire]
  | gate prev =>
    simpa only [MonotoneRealCircuit.eval, h, liftWire, evalWire_gate_eq_evalGate] using
      evalGate_combineCircuit_left C₁ C₂ op hop x prev

private theorem exists_conjCircuit {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) :
    ∃ S : ℕ, ∃ C : MonotoneRealCircuit 2 n S,
      ∀ x : Finset (Fin n), C.eval x = if s ⊆ x then 1 else 0 := by
  refine Finset.Nonempty.cons_induction (fun i => ⟨0, inputCircuit i, fun x => by
    simp only [inputCircuit, MonotoneRealCircuit.eval, MonotoneRealCircuit.evalWire_input,
      Finset.singleton_subset_iff]⟩) (fun a t ha ht ⟨S, C, hC⟩ => ?_) hs
  refine ⟨0 + S + 1, combineCircuit (inputCircuit a) C min
    (fun _ _ _ _ h1 h2 => min_le_min h1 h2), fun x => ?_⟩
  rw [eval_combineCircuit, hC]
  simp only [inputCircuit, MonotoneRealCircuit.eval, MonotoneRealCircuit.evalWire_input,
    Finset.cons_eq_insert, Finset.insert_subset_iff]
  by_cases hax : a ∈ x <;> by_cases htx : t ⊆ x <;> simp [hax, htx]

private theorem exists_dnfCircuit {n : ℕ} (U : Finset (Finset (Fin n))) (hU : U.Nonempty)
    (hne : ∀ u ∈ U, u.Nonempty) :
    ∃ S : ℕ, ∃ C : MonotoneRealCircuit 2 n S,
      ∀ x : Finset (Fin n), C.eval x = if ∃ u ∈ U, u ⊆ x then 1 else 0 := by
  refine Finset.Nonempty.cons_induction (fun u hne' => by
    obtain ⟨S, C, hC⟩ := exists_conjCircuit u (hne' u (Finset.mem_singleton_self u))
    exact ⟨S, C, fun x => by simp only [hC, Finset.mem_singleton, exists_eq_left]⟩)
    (fun u U' hu hU' ih hne' => ?_) hU hne
  obtain ⟨S₁, C₁, hC₁⟩ := exists_conjCircuit u (hne' u (Finset.mem_cons_self u U'))
  obtain ⟨S₂, C₂, hC₂⟩ := ih (fun w hw => hne' w (Finset.mem_cons_of_mem hw))
  refine ⟨S₁ + S₂ + 1, combineCircuit C₁ C₂ max
    (fun _ _ _ _ h1 h2 => max_le_max h1 h2), fun x => ?_⟩
  rw [eval_combineCircuit, hC₁, hC₂]
  by_cases hux : u ⊆ x <;> by_cases hU'x : ∃ w ∈ U', w ⊆ x <;> simp [hux, hU'x]

private theorem exists_separating_circuit_of_sep {n : ℕ} {U V : Finset (Finset (Fin n))}
    (hsep : ∀ x ∈ U, ∀ y ∈ V, ¬ x ⊆ y) :
    ∃ S : ℕ, ∃ C : MonotoneRealCircuit 2 n S, Separates C U V := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · exact ⟨0, zeroCircuit n 0, fun _ hx => absurd hx (Finset.notMem_empty _)⟩
  rcases V.eq_empty_or_nonempty with rfl | hV
  · exact ⟨0, zeroCircuit n 0, fun _ _ _ hy => absurd hy (Finset.notMem_empty _)⟩
  obtain ⟨y₀, hy₀⟩ := hV
  obtain ⟨S, C, hC⟩ := exists_dnfCircuit U hU fun u hu =>
    Finset.ne_empty_iff_nonempty.mp fun h => hsep u hu y₀ hy₀ (h ▸ Finset.empty_subset y₀)
  exact ⟨S, C, fun x hx y hy => by
    simp only [hC, show ∃ u ∈ U, u ⊆ x from ⟨x, hx, Finset.Subset.rfl⟩,
      show ¬ ∃ u ∈ U, u ⊆ y from fun ⟨u, hu, huy⟩ => hsep u hu y hy huy, ↓reduceIte, zero_lt_one]⟩

/-- Every monotone-separable pair `(U, V)` of nonempty families admits a finite Triangle-DAG,
so `minTriangleDAGSize U V ≠ ⊤`. -/
theorem minTriangleDAGSize_ne_top_of_not_subset {n : ℕ} {U V : Finset (Finset (Fin n))}
    (hU : U.Nonempty) (hV : V.Nonempty) (hsep : ∀ x ∈ U, ∀ y ∈ V, ¬ x ⊆ y) :
    minTriangleDAGSize U V ≠ ⊤ :=
  (ENat.iInf_subtype_natCast_ne_top_iff (d := fun S => S)).2 <| by
    obtain ⟨S, C, hC⟩ := exists_separating_circuit_of_sep hsep
    obtain ⟨S', _, hT⟩ := circuit_to_triangleDAG hU hV S ⟨C, hC⟩
    exact ⟨S', hT⟩

/-- **Monotone Real Circuits ↔ Triangle-DAGs Exact Size Equivalence** ([HrubesPudlak2018],
Section 3 Theorem 5). For nonempty finite `U, V ⊆ 2^{[n]}`, the minimum size in `ℕ∞` of a
fan-in-2 monotone real circuit separating `U × V` equals the minimum size of a Triangle-DAG
covering `U × V` (both equal `⊤` when `U × V` is not monotone-separable). -/
theorem minMonotoneRealCircuitSize_eq_minTriangleDAGSize {n : ℕ}
    {U V : Finset (Finset (Fin n))} (hU : U.Nonempty) (hV : V.Nonempty) :
    minMonotoneRealCircuitSize U V = minTriangleDAGSize U V :=
  le_antisymm
    ((ENat.le_iInf_subtype_natCast_iff (d := fun S => S)).mpr fun _ ⟨T⟩ =>
      let ⟨C, hC⟩ := triangleDAG_to_circuit T
      minMonotoneRealCircuitSize_le C hC)
    ((ENat.le_iInf_subtype_natCast_iff (d := fun S => S)).mpr fun S hC =>
      let ⟨_, hS'le, ⟨T⟩⟩ := circuit_to_triangleDAG hU hV S hC
      (minTriangleDAGSize_le T).trans (ENat.natCast_le_natCast.mpr hS'le))

/-! ### Bridge from `Cslib.Logic.PL.CuttingPlanes.MonRealDAG` -/

/-- Canonical zero-loss embedding of a real-valued `MonRealDAG` [Pudlak1997] into a fan-in-2
`MonotoneRealCircuit` of the exact same gate count `D.size`. -/
noncomputable def circuitOfMonRealDAG {N : ℕ}
    (D : Cslib.Logic.PL.CuttingPlanes.MonRealDAG N ℝ) :
    MonotoneRealCircuit 2 N D.size where
  gateFn t a :=
    match D.gates t with
    | .const c => c
    | .var _ v₀ v₁ _ => open Classical in if 1 ≤ a 0 then v₁ else v₀
    | .unary _ f _ => f (a 0)
    | .bin _ _ g _ => g (a 0) (a 1)
  gateMono t a b hab := by
    cases hg : D.gates t with
    | const c => exact le_rfl
    | var e v₀ v₁ hle =>
      dsimp only
      split_ifs with h1 h2 h2
      · exact le_rfl
      · exact absurd (le_trans h1 (hab 0)) h2
      · exact hle
      · exact le_rfl
    | unary i f hm => exact hm (hab 0)
    | bin i j g hm => exact hm (hab 0) (hab 1)
  gateIn t j :=
    match D.gates t with
    | .const _ => Wire.const 0
    | .var e _ _ _ => Wire.input e
    | .unary i _ _ => Wire.gate i
    | .bin i j' _ _ => if j = 0 then Wire.gate i else Wire.gate j'
  out := Wire.gate ⟨D.size - 1, Nat.sub_lt D.hPos Nat.zero_lt_one⟩

/-- Exact evaluation agreement between `circuitOfMonRealDAG D` and `D.eval` on every input subset
`x : Finset (Fin N)`. -/
theorem eval_circuitOfMonRealDAG {N : ℕ}
    (D : Cslib.Logic.PL.CuttingPlanes.MonRealDAG N ℝ) (x : Finset (Fin N)) :
    (circuitOfMonRealDAG D).eval x = D.eval (fun i => decide (i ∈ x)) := by
  have hgate : ∀ t : Fin D.size,
      evalGate (circuitOfMonRealDAG D) x t = D.evalWire (fun i => decide (i ∈ x)) t := fun t => by
    induction ht : t.val using Nat.strong_induction_on generalizing t with
    | _ idx ih =>
      rw [evalGate_eq]
      dsimp only [circuitOfMonRealDAG]
      cases hg : D.gates t with
      | const c => exact (D.evalWire_const _ t c hg).symm
      | var e v₀ v₁ hle =>
        rw [D.evalWire_var _ t e v₀ v₁ hle hg]
        by_cases he : e ∈ x <;> simp [he, not_le.mpr zero_lt_one]
      | unary i f hm =>
        rw [D.evalWire_unary _ t i f hm hg]
        exact congrArg f (ih i.val (ht ▸ i.isLt) ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩ rfl)
      | bin i j g hm =>
        rw [D.evalWire_bin _ t i j g hm hg]
        simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
        exact congrArg₂ g
          (ih i.val (ht ▸ i.isLt) ⟨i.val, Nat.lt_trans i.isLt t.isLt⟩ rfl)
          (ih j.val (ht ▸ j.isLt) ⟨j.val, Nat.lt_trans j.isLt t.isLt⟩ rfl)
  exact hgate ⟨D.size - 1, Nat.sub_lt D.hPos Nat.zero_lt_one⟩

end Cslib.Circuits.Monotone.RealWPluck
