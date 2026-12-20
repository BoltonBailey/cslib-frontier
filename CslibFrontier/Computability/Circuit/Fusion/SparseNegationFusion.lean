/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.BinaryCost
public import CslibFrontier.Computability.Circuit.Boolean.NotCost
public import CslibFrontier.Computability.Circuit.Clique
public import CslibFrontier.Computability.Circuit.Fusion.Boolean
public import CslibFrontier.Computability.Circuit.Monotone.KarchmerWigderson
public import CslibFrontier.Init
public import Mathlib.Data.Nat.Sqrt

import CslibFrontier.Computability.Circuit.Erase
import CslibFrontier.Computability.Circuit.Monotone.Clique.Closure.Asymptotic
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Data.BitString.Basic

/-!
# Amano–Maruoka Boundary Cover and Shared-Bottom-Negation Wigderson Fusion

Negation-limited monotone decomposition and Wigderson fusion, proved directly over discrete
combinatorial and circuit primitives without importing real or complex numbers:

1. **Amano–Maruoka / Sung–Tanaka Monotone Comparable-Boundary Cover** ([SungTanaka2003];
   [AmanoMaruoka2005], *SIAM J. Comput.* 35(1):201–216, 2005; preliminary version *MFCS* 1998,
   LNCS 1450, pp. 399–408): decomposes any `t`-negation De Morgan circuit into
   `2 ^ (t + 1) - 1` purely monotone circuits of nonincreasing binary cost and depth, with the
   first `2 ^ t - 1` circuits covering every comparable downward drop.
2. **Shared-Bottom-Negation Wigderson Fusion & Clique-Separator Lower Bound**
   ([GuoMalkinOliveiraRosen2015]; compare [KorothSarma2017]): compiles any monotone circuit `c` of
   `AND` cost `A` and depth `D` sharing a single bottom-layer list `negVar : Fin w → Fin N` of `w`
   negated inputs (`sparseNegSources negVar`) and computing a monotone function `f` into a purely
   monotone circuit and pair cover of cost at most `2 ^ w * A` and monotone Karchmer–Wigderson
   formula depth at most `w + D` (additive `+ w` as in [GuoMalkinOliveiraRosen2015], distinct from
   the per-gate sparse-orientation model of [KorothSarma2017]). For arbitrary—not necessarily
   monotone—`(k, k - 1)`-clique separators `f`, downward closure of `(k - 1)`-colourability makes
   the fused monotone circuit itself separate `k`-cliques from `(k - 1)`-colourable graphs,
   yielding `2 ^ (n.sqrt.sqrt / 4 - 1) < c.size` for all `w ≤ n.sqrt.sqrt / 4` and `2 ^ 40 ≤ n`
   via the Alon–Boppana monotone circuit lower bound [AlonBoppana1987], [Krajicek1997].

## Main definitions

* `Cslib.Circuits.Fusion.sparseNegSources`: source family feeding the `N` positive inputs `x i`
  together with a single shared bottom-layer list of `w` negated inputs `!x (negVar j)`.

## Main results

* `Cslib.Circuits.Fusion.exists_monotone_boundary_cover_of_notCount`: decomposes any De Morgan
  circuit `c` with `t = c.program.cost Boolean.notCost` internal `NOT` gates into
  `2 ^ (t + 1) - 1` monotone circuits of nonincreasing binary cost and depth covering all
  comparable boundary pairs, with the first `2 ^ t - 1` covering all downward drops.
* `Cslib.Circuits.Fusion.sparseNeg_pairCover_and_kwDepth_le`: compiles a monotone circuit of `AND`
  cost `A` and depth `D` on `sparseNegSources negVar` computing a monotone function `f` into a
  purely monotone circuit and pair cover of cost at most `2 ^ w * A` and monotone formula depth at
  most `w + D`.
* `Cslib.Circuits.Fusion.two_pow_lt_size_sparseNeg_clique_separates`: strict
  `2 ^ (n.sqrt.sqrt / 4 - 1)` lower bound on monotone circuit size for `(k, k - 1)`-clique
  separators computed from `sparseNegSources negVar` when `2 ^ 40 ≤ n`,
  `n.sqrt < k ≤ n.sqrt + 2`, and `w ≤ n.sqrt.sqrt / 4`.

## References

* [N. Alon and R. B. Boppana, *The monotone circuit complexity of Boolean
  functions*][AlonBoppana1987]
* [J. Krajíček, *Interpolation theorems, lower bounds for proof systems, and independence results
  for bounded arithmetic*][Krajicek1997]
* [S. C. Sung and K. Tanaka, *Limiting Negations in Bounded-Depth Circuits: An Extension of
  Markov's Theorem*][SungTanaka2003], *ISAAC* 2003, LNCS 2906, pp. 108–116 (journal version in
  *Information Processing Letters*, 2004).
* [K. Amano and A. Maruoka, *A Superpolynomial Lower Bound for a Circuit Computing the CLIQUE
  Function with At Most `(1/6) log log n` Negation Gates*][AmanoMaruoka2005], *SIAM J. Comput.*
  35(1):201–216, 2005 (preliminary version in *MFCS* 1998, LNCS 1450, pp. 399–408).
* [S. Guo, T. Malkin, I. C. Oliveira, and A. Rosen, *The Power of Negations in
  Cryptography*][GuoMalkinOliveiraRosen2015], *TCC* 2015, Part I, LNCS 9014, pp. 36–65.
* [S. Koroth and J. Sarma, *Depth Lower Bounds against Circuits with Sparse
  Orientation*][KorothSarma2017], *Fund. Inform.* 152(2):123–144, 2017 (preliminary version in
  *COCOON* 2014).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace Cslib.Circuits.Fusion

open Cslib Cslib.BitString.Graph Cslib.Communication

section BoundaryCover

private def isShallowNot {n g : ℕ} (D : ℕ) (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) : Prop :=
  line.op = .not ∧ line.depth p.wireDepths ≤ D

private instance {n g : ℕ} (D : ℕ) (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) : Decidable (isShallowNot D p line) :=
  inferInstanceAs (Decidable (line.op = .not ∧ line.depth p.wireDepths ≤ D))

private def shallowNotCount {n : ℕ} (D : ℕ) : {g : ℕ} → Program Boolean.signature n g → ℕ
  | _, .empty => 0
  | _, .gate p line => shallowNotCount D p + if isShallowNot D p line then 1 else 0

private theorem shallowNotCount_le_notCost {n : ℕ} (D : ℕ) :
    ∀ {g : ℕ} (p : Program Boolean.signature n g),
      shallowNotCount D p ≤ p.cost Boolean.notCost
  | _, .empty => le_rfl
  | _, .gate p line => by
    simp only [shallowNotCount, Program.cost_gate]
    have ih := shallowNotCount_le_notCost D p
    by_cases h : isShallowNot D p line
    · simp only [h, ↓reduceIte, h.1, Boolean.notCost_not]
      omega
    · simp only [h, ↓reduceIte]
      omega

private def fixNotLine {n g : ℕ} (b : Bool) :
    Line Boolean.signature n g → Line Monotone.signature n g
  | ⟨.const c, _⟩ => ⟨.const c, Fin.elim0⟩
  | ⟨.and, wires⟩ => ⟨.and, wires⟩
  | ⟨.or, wires⟩ => ⟨.or, wires⟩
  | ⟨.not, _⟩ => ⟨.const b, Fin.elim0⟩

private theorem binaryCost_fixNotLine {n g : ℕ} (b : Bool) (line : Line Boolean.signature n g) :
    Monotone.binaryCost (fixNotLine b line).op = Boolean.binaryCost line.op := by
  rcases line with ⟨op, wires⟩
  cases op <;> rfl

private theorem depth_fixNotLine_le {n g : ℕ} (b : Bool) (line : Line Boolean.signature n g)
    {d₁ d₂ : Wire n g → ℕ} (hd : ∀ w, d₁ w ≤ d₂ w) :
    (fixNotLine b line).depth d₁ ≤ line.depth d₂ := by
  have hpos := line.depth_pos d₂
  rcases line with ⟨op, wires⟩
  cases op with
  | const _ | not =>
    simp only [fixNotLine, Line.depth, Fin.foldl_zero]
    omega
  | and | or =>
    change (Line.mk _ wires).depth d₁ ≤ (Line.mk _ wires).depth d₂
    rw [← Line.depthWith_one, ← Line.depthWith_one]
    exact Line.depthWith_mono (fun _ => le_rfl) hd ⟨_, wires⟩

private def shallowNotPrefix {n g D : ℕ} (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) (α : BitString (shallowNotCount D (p.gate line))) :
    BitString (shallowNotCount D p) :=
  fun j => α ⟨j.val, by
    simp only [shallowNotCount]
    omega⟩

private def shallowNotValue {n g D : ℕ} (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) (α : BitString (shallowNotCount D (p.gate line))) : Bool :=
  if h : isShallowNot D p line then
    α ⟨shallowNotCount D p, by
      simp only [shallowNotCount, h, ↓reduceIte]
      omega⟩
  else false

private def shallowNotReplacements {n : ℕ} (D : ℕ) :
    {g : ℕ} → (p : Program Boolean.signature n g) →
      BitString (shallowNotCount D p) → Fin g → Option Bool
  | _, .empty, _ => Fin.elim0
  | _, .gate p line, α =>
    Fin.lastCases (if line.op = .not then some (shallowNotValue p line α) else none)
      (shallowNotReplacements D p (shallowNotPrefix p line α))

private def frozenConstant {n g : ℕ} (b : Bool) : Line Monotone.signature n g :=
  ⟨.const b, Fin.elim0⟩

private def fixShallowNot {n g : ℕ} (D : ℕ) (p : Program Boolean.signature n g)
    (α : BitString (shallowNotCount D p)) : Program Monotone.signature n g :=
  p.replaceGatesWith (fixNotLine false) frozenConstant (shallowNotReplacements D p α)

private theorem fixShallowNot_gate {n g D : ℕ} (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) (α : BitString (shallowNotCount D (p.gate line))) :
    fixShallowNot D (p.gate line) α =
      (fixShallowNot D p (shallowNotPrefix p line α)).gate
        (fixNotLine (shallowNotValue p line α) line) := by
  unfold fixShallowNot
  rw [Program.replaceGatesWith]
  simp only [shallowNotReplacements, Fin.lastCases_castSucc, Fin.lastCases_last]
  rcases line with ⟨op, wires⟩
  cases op <;> rfl

private theorem cost_fixShallowNot {n : ℕ} (D : ℕ) :
    ∀ {g : ℕ} (p : Program Boolean.signature n g) (α : BitString (shallowNotCount D p)),
      (fixShallowNot D p α).cost Monotone.binaryCost = p.cost Boolean.binaryCost
  | _, .empty, _ => rfl
  | _, .gate p line, α => by
    simp only [fixShallowNot_gate, Program.cost_gate, cost_fixShallowNot D p, binaryCost_fixNotLine]

private theorem depths_fixShallowNot_le {n : ℕ} (D : ℕ) :
    ∀ {g : ℕ} (p : Program Boolean.signature n g) (α : BitString (shallowNotCount D p))
      (k : Fin g), (fixShallowNot D p α).depths k ≤ p.depths k
  | _, .empty, _, k => k.elim0
  | _, .gate p line, α, k => by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [fixShallowNot_gate, Program.depths_gate_last]
      refine depth_fixNotLine_le _ line fun w => ?_
      cases w with
      | input _ => exact le_rfl
      | gate j => exact depths_fixShallowNot_le D p _ j
    · simp only [fixShallowNot_gate, Program.depths_gate_castSucc]
      exact depths_fixShallowNot_le D p _ j

private theorem wireDepths_fixShallowNot_le {n g : ℕ} (D : ℕ)
    (p : Program Boolean.signature n g) (α : BitString (shallowNotCount D p)) (w : Wire n g) :
    (fixShallowNot D p α).wireDepths w ≤ p.wireDepths w := by
  cases w with
  | input _ => exact le_rfl
  | gate k => exact depths_fixShallowNot_le D p α k

private theorem trace_fixShallowNot_mono {n g : ℕ} (D : ℕ)
    (p : Program Boolean.signature n g) (α : BitString (shallowNotCount D p))
    {x y : BitString n} (hyx : y ≤ x) (w : Wire n g) :
    (fixShallowNot D p α).trace Monotone.interpretation y w ≤
      (fixShallowNot D p α).trace Monotone.interpretation x w :=
  (fixShallowNot D p α).trace_rel (· ≤ ·) hyx
    (fun _ _ _ h => Monotone.interpretation_mono _ h) w

private def shallowNotTrace {n : ℕ} (D : ℕ) (z : BitString n) :
    {g : ℕ} → (p : Program Boolean.signature n g) → BitString (shallowNotCount D p)
  | _, .empty => Fin.elim0
  | _, .gate p line => fun r =>
    if hr : r.val < shallowNotCount D p then
      shallowNotTrace D z p ⟨r.val, hr⟩
    else
      line.eval Boolean.interpretation z (p.eval Boolean.interpretation z)

private theorem shallowNotReplacements_eq_none {n g D : ℕ}
    (p : Program Boolean.signature n g) (α : BitString (shallowNotCount D p)) (k : Fin g) :
    shallowNotReplacements D p α k = none ↔ (p.lines k).op ≠ .not := by
  induction p with
  | empty => exact k.elim0
  | @gate g p line ih =>
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp [shallowNotReplacements, Program.lines_gate_last, Line.mapWires_op]
    · simp only [shallowNotReplacements, Fin.lastCases_castSucc, Program.lines_gate_castSucc,
        Line.mapWires_op]
      exact ih _ k

private theorem shallowNot_replacement_eq {n : ℕ} (D : ℕ) (z : BitString n) :
    ∀ {g : ℕ} (p : Program Boolean.signature n g) (k : Fin g) (b : Bool),
      p.wireDepths (.gate k) ≤ D →
      shallowNotReplacements D p (shallowNotTrace D z p) k = some b →
      b = p.trace Boolean.interpretation z (.gate k) := by
  intro g p
  induction p with
  | empty => intro k; exact k.elim0
  | @gate g p line ih =>
    intro k b
    have hprefix : shallowNotPrefix p line (shallowNotTrace D z (p.gate line)) =
        shallowNotTrace D z p := by
      funext j
      simp only [shallowNotPrefix, shallowNotTrace, j.isLt, ↓reduceDIte]
    refine Fin.lastCases ?_ (fun k => ?_) k
    · intro depth value
      have hd : line.depth p.wireDepths ≤ D := by
        simpa only [Program.wireDepths, Wire.elim_gate, Program.depths_gate_last] using depth
      by_cases hn : line.op = .not
      · have hs : isShallowNot D p line := ⟨hn, hd⟩
        simp only [shallowNotReplacements, Fin.lastCases_last, hn, ↓reduceIte,
          shallowNotValue, hs, ↓reduceDIte, shallowNotTrace, lt_irrefl, Option.some.injEq] at value
        rw [Program.trace_gate_last]
        exact value.symm
      · simp [shallowNotReplacements, hn] at value
    · intro depth value
      have hd : p.wireDepths (.gate k) ≤ D := by
        simpa only [Program.wireDepths, Wire.elim_gate, Program.depths_gate_castSucc] using depth
      simp only [shallowNotReplacements, Fin.lastCases_castSucc, hprefix] at value
      exact (ih k b hd value).trans (p.trace_gate_castSucc line Boolean.interpretation z _).symm

private theorem trace_fixShallowNot_eq {n : ℕ} (D : ℕ) (z : BitString n) :
    ∀ {g : ℕ} (p : Program Boolean.signature n g) (α : BitString (shallowNotCount D p)),
      α = shallowNotTrace D z p →
      ∀ w : Wire n g, p.wireDepths w ≤ D →
        (fixShallowNot D p α).trace Monotone.interpretation z w =
          p.trace Boolean.interpretation z w := by
  intro g p α hα
  subst α
  unfold fixShallowNot
  refine p.trace_replaceGatesWith (fixNotLine false) frozenConstant ?_ ?_ _
    Boolean.interpretation Monotone.interpretation z id (fun w => p.wireDepths w ≤ D)
    ?_ ?_ (fun _ _ => rfl) (shallowNot_replacement_eq D z p)
  · intro j k line f
    rcases line with ⟨op, wires⟩
    cases op with
    | const _ | not =>
      simp only [fixNotLine, Line.mapWires]
      congr 1 with a : 1
      exact a.elim0
    | and | or => rfl
  · intro j k b f
    simp only [frozenConstant, Line.mapWires]
    congr 1 with a : 1
    exact a.elim0
  · intro k hk i
    exact (p.wireDepths_lines_lt k i).le.trans hk
  · intro k hk v
    have hn := (shallowNotReplacements_eq_none p _ k).mp hk
    rcases e : p.lines k with ⟨op, wires⟩
    cases op with
    | not => exact (hn (congrArg Line.op e)).elim
    | const _ | and | or => rfl

private theorem isShallowNot_of_not_lt {n g D : ℕ} {p : Program Boolean.signature n g}
    {line : Line Boolean.signature n g} {r : Fin (shallowNotCount D (p.gate line))}
    (hr : ¬ r.val < shallowNotCount D p) : isShallowNot D p line := by
  have hlt := r.isLt
  simp only [shallowNotCount] at hlt
  by_contra hns
  simp only [hns, ↓reduceIte] at hlt
  omega

private def shallowNotInput {n : ℕ} (D : ℕ) :
    {g : ℕ} → (p : Program Boolean.signature n g) → Fin (shallowNotCount D p) → Wire n g
  | _, .empty, r => r.elim0
  | _, .gate p line, r =>
    if hr : r.val < shallowNotCount D p then
      (shallowNotInput D p ⟨r.val, hr⟩).castSucc
    else
      (line.wires ⟨0, by
        rw [(isShallowNot_of_not_lt hr).1]
        decide⟩).castSucc

private theorem wireDepths_shallowNotInput_le {n : ℕ} (D : ℕ) :
    ∀ {g : ℕ} (p : Program Boolean.signature n g) (r : Fin (shallowNotCount D p)),
      p.wireDepths (shallowNotInput D p r) ≤ D
  | _, .empty, r => r.elim0
  | _, .gate p line, r => by
    simp only [shallowNotInput]
    by_cases hr : r.val < shallowNotCount D p
    · simp only [hr, ↓reduceDIte, Program.wireDepths_gate_castSucc]
      exact wireDepths_shallowNotInput_le D p ⟨r.val, hr⟩
    · simp only [hr, ↓reduceDIte, Program.wireDepths_gate_castSucc]
      exact Nat.le_of_lt
        ((line.wireDepth_lt_depth p.wireDepths _).trans_le (isShallowNot_of_not_lt hr).2)

private theorem trace_shallowNotInput_eq_not {n : ℕ} (D : ℕ) (z : BitString n) :
    ∀ {g : ℕ} (p : Program Boolean.signature n g) (r : Fin (shallowNotCount D p))
      (α : BitString (shallowNotCount D p)),
      (∀ j : Fin r.val, α ⟨j.val, j.isLt.trans r.isLt⟩ =
        shallowNotTrace D z p ⟨j.val, j.isLt.trans r.isLt⟩) →
      (fixShallowNot D p α).trace Monotone.interpretation z (shallowNotInput D p r) =
        !(shallowNotTrace D z p r)
  | _, .empty, r, _, _ => r.elim0
  | _, .gate p line, r, α, hpref => by
    by_cases hr : r.val < shallowNotCount D p
    · simp only [shallowNotInput, shallowNotTrace, hr, ↓reduceDIte, fixShallowNot_gate]
      rw [Program.trace_gate_castSucc]
      exact trace_shallowNotInput_eq_not D z p ⟨r.val, hr⟩ _ fun j => by
        have hj := hpref j
        have hjlt : j.val < shallowNotCount D p := j.isLt.trans hr
        simpa only [shallowNotPrefix, shallowNotTrace, hjlt, ↓reduceDIte] using hj
    · have hs : isShallowNot D p line := isShallowNot_of_not_lt hr
      have hreq : r.val = shallowNotCount D p := by
        have hlt := r.isLt
        simp only [shallowNotCount, hs, ↓reduceIte] at hlt
        omega
      have hall : shallowNotPrefix p line α = shallowNotTrace D z p := by
        funext j
        have hj := hpref ⟨j.val, by omega⟩
        simpa only [shallowNotPrefix, shallowNotTrace, j.isLt, ↓reduceDIte] using hj
      simp only [shallowNotInput, shallowNotTrace, hr, ↓reduceDIte, fixShallowNot_gate]
      rw [Program.trace_gate_castSucc]
      have hd_in : p.wireDepths (line.wires ⟨0, by
          rw [hs.1]
          decide⟩) ≤ D :=
        Nat.le_of_lt ((line.wireDepth_lt_depth p.wireDepths _).trans_le hs.2)
      rw [trace_fixShallowNot_eq D z p _ hall _ hd_in]
      rcases line with ⟨op, wires⟩
      cases hs.1
      change p.trace Boolean.interpretation z (wires 0) =
        !(!(p.trace Boolean.interpretation z (wires 0)))
      rw [Bool.not_not]

private theorem exists_first_diff :
    ∀ {m : ℕ} {a b : BitString m}, a ≠ b →
      ∃ r : Fin m, a r ≠ b r ∧
        ∀ j : Fin r.val, a ⟨j.val, j.isLt.trans r.isLt⟩ = b ⟨j.val, j.isLt.trans r.isLt⟩
  | 0, _, _, hne => absurd (funext fun j => j.elim0) hne
  | m + 1, a, b, hne => by
    by_cases hpre : (fun j : Fin m => a j.castSucc) = (fun j : Fin m => b j.castSucc)
    · refine ⟨Fin.last m, ?_, fun j => congrFun hpre j⟩
      intro hlast
      apply hne
      funext j
      exact Fin.lastCases hlast (fun i => congrFun hpre i) j
    · obtain ⟨r, hr, hmin⟩ := exists_first_diff hpre
      exact ⟨r.castSucc, hr, hmin⟩

/-- Binary-tree prefix index encoding `(r, β) ↦ 2 ^ r - 1 + code(β)` into `{0, ..., 2 ^ m - 2}`. -/
private def encodePrefix {m : ℕ} (r : Fin m) (β : BitString r.val) : ℕ :=
  2 ^ r.val - 1 + (BitString.equivFin r.val β).val

private theorem encodePrefix_lt {m : ℕ} (r : Fin m) (β : BitString r.val) :
    encodePrefix r β < 2 ^ m - 1 := by
  have hclt := (BitString.equivFin r.val β).isLt
  have hpow_r_pos : 1 ≤ 2 ^ r.val := Nat.one_le_two_pow
  have hpow_le : 2 * 2 ^ r.val ≤ 2 ^ m := by
    simpa only [pow_succ'] using Nat.pow_le_pow_right (by decide : 1 ≤ 2) r.isLt
  dsimp only [encodePrefix]
  omega

/-- Inverse decoding of a prefix index `s < 2 ^ m - 1` into `(r, β)` via `r = ⌊log₂(s + 1)⌋`. -/
private def decodePrefix {m : ℕ} (s : ℕ) (hs : s < 2 ^ m - 1) :
    Σ r : Fin m, BitString r.val :=
  let rv := Nat.log 2 (s + 1)
  have hrv : rv < m :=
    (Nat.log_lt_iff_lt_pow one_lt_two (Nat.succ_ne_zero s)).mpr (by omega)
  have hrem : s + 1 - 2 ^ rv < 2 ^ rv := by
    have hlt : s + 1 < 2 * 2 ^ rv := by
      simpa only [rv, Nat.succ_eq_add_one, pow_succ'] using
        Nat.lt_pow_succ_log_self one_lt_two (s + 1)
    omega
  ⟨⟨rv, hrv⟩, (BitString.equivFin rv).symm ⟨s + 1 - 2 ^ rv, hrem⟩⟩

private theorem decodePrefix_encodePrefix {m : ℕ} (r : Fin m) (β : BitString r.val) :
    decodePrefix (m := m) (encodePrefix r β) (encodePrefix_lt r β) = ⟨r, β⟩ := by
  set code := BitString.equivFin r.val β
  have hclt : code.val < 2 ^ r.val := code.isLt
  have hpow_r_pos : 1 ≤ 2 ^ r.val := Nat.one_le_two_pow
  have hs1 : encodePrefix r β + 1 = 2 ^ r.val + code.val := by
    dsimp only [encodePrefix, code]
    omega
  have hlog : Nat.log 2 (encodePrefix r β + 1) = r.val := by
    rw [Nat.log_eq_iff (Or.inr ⟨one_lt_two, Nat.succ_ne_zero _⟩), Nat.succ_eq_add_one, hs1,
      pow_succ']
    omega
  have hsub : encodePrefix r β + 1 - 2 ^ Nat.log 2 (encodePrefix r β + 1) = code.val := by
    rw [hlog, hs1]
    omega
  have hcast : ∀ (r' : Fin m) (u : Fin (2 ^ r'.val)), r' = r → u.val = code.val →
      (⟨r', (BitString.equivFin r'.val).symm u⟩ : Σ r : Fin m, BitString r.val) = ⟨r, β⟩ := by
    rintro r' u rfl hu
    have hueq : u = code := Fin.ext hu
    rw [hueq]
    exact congrArg (Sigma.mk r') ((BitString.equivFin r'.val).symm_apply_apply β)
  exact hcast _ _ (Fin.ext hlog) hsub

/-- **Amano–Maruoka / Sung–Tanaka `2 ^ (t + 1) - 1` monotone boundary cover** ([SungTanaka2003];
[AmanoMaruoka2005], *SIAM J. Comput.* 35(1):201–216, 2005; preliminary version *MFCS* 1998) for any
De Morgan circuit `c` with `t = c.program.cost Boolean.notCost` internal `NOT` gates. -/
theorem exists_monotone_boundary_cover_of_notCount {n : ℕ} (c : Circuit Boolean.signature n 1) :
    let t := c.program.cost Boolean.notCost
    ∃ M : Fin (2 ^ (t + 1) - 1) → Circuit Monotone.signature n 1,
      (∀ s, (M s).program.cost Monotone.binaryCost ≤ c.program.cost Boolean.binaryCost ∧
        (M s).depth ≤ c.depth) ∧
      (∀ x y : BitString n, y ≤ x →
        c.eval Boolean.interpretation x 0 = true → c.eval Boolean.interpretation y 0 = false →
        ∃ s, (M s).eval Monotone.interpretation x 0 = true ∧
          (M s).eval Monotone.interpretation y 0 = false) ∧
      (∀ x y : BitString n, y ≤ x →
        c.eval Boolean.interpretation x 0 = false → c.eval Boolean.interpretation y 0 = true →
        ∃ s : Fin (2 ^ (t + 1) - 1), s.val < 2 ^ t - 1 ∧
          (M s).eval Monotone.interpretation x 0 = true ∧
          (M s).eval Monotone.interpretation y 0 = false) := by
  intro t
  let D := c.depth
  let p := c.program
  let m := shallowNotCount D p
  have hmt : m ≤ t := shallowNotCount_le_notCost D p
  have hpow_mt : 2 ^ m ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) hmt
  have hpow_t_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hpow_t1 : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
  let fullCirc (α : BitString m) : Circuit Monotone.signature n 1 :=
    ⟨fixShallowNot D p α, c.outputs⟩
  let dropCirc (r : Fin m) (β : BitString r.val) : Circuit Monotone.signature n 1 :=
    ⟨fixShallowNot D p (BitString.zeroExtend β), fun _ => shallowNotInput D p r⟩
  let M (s : Fin (2 ^ (t + 1) - 1)) : Circuit Monotone.signature n 1 :=
    if hs : s.val < 2 ^ m - 1 then
      dropCirc (decodePrefix (m := m) s.val hs).1 (decodePrefix (m := m) s.val hs).2
    else if hs2 : 2 ^ t - 1 ≤ s.val ∧ s.val - (2 ^ t - 1) < 2 ^ m then
      fullCirc ((BitString.equivFin m).symm ⟨s.val - (2 ^ t - 1), hs2.2⟩)
    else
      fullCirc (fun _ => false)
  have hfull_ok (α : BitString m) :
      (fullCirc α).program.cost Monotone.binaryCost ≤ c.program.cost Boolean.binaryCost ∧
        (fullCirc α).depth ≤ D :=
    ⟨(cost_fixShallowNot D p α).le, (Circuit.depth_le_iff _).mpr fun j =>
      (wireDepths_fixShallowNot_le D p α (c.outputs j)).trans (c.outputDepths_le_depth j)⟩
  have hdrop_ok (r : Fin m) (β : BitString r.val) :
      (dropCirc r β).program.cost Monotone.binaryCost ≤ c.program.cost Boolean.binaryCost ∧
        (dropCirc r β).depth ≤ D :=
    ⟨(cost_fixShallowNot D p _).le, (Circuit.depth_le_iff _).mpr fun _ =>
      (wireDepths_fixShallowNot_le D p _ _).trans (wireDepths_shallowNotInput_le D p r)⟩
  have hdiff_sep {x y : BitString n} (hyx : y ≤ x)
      (hne : shallowNotTrace D x p ≠ shallowNotTrace D y p) :
      ∃ s : Fin (2 ^ (t + 1) - 1), s.val < 2 ^ t - 1 ∧
        (M s).eval Monotone.interpretation x 0 = true ∧
        (M s).eval Monotone.interpretation y 0 = false := by
    obtain ⟨r, hrne, hmin⟩ := exists_first_diff hne
    let β : BitString r.val := fun j => shallowNotTrace D x p ⟨j.val, j.isLt.trans r.isLt⟩
    have hs_lt_m : encodePrefix r β < 2 ^ m - 1 := encodePrefix_lt r β
    let s : Fin (2 ^ (t + 1) - 1) := ⟨encodePrefix r β, by omega⟩
    have hMs : M s = dropCirc r β := by
      dsimp only [M, s]
      rw [dite_eq_left hs_lt_m, decodePrefix_encodePrefix]
    have heval_x : (dropCirc r β).eval Monotone.interpretation x 0 = !(shallowNotTrace D x p r) :=
      trace_shallowNotInput_eq_not D x p r (BitString.zeroExtend β) fun j => by
        simp only [BitString.zeroExtend, j.isLt, ↓reduceDIte, β]
    have heval_y : (dropCirc r β).eval Monotone.interpretation y 0 = !(shallowNotTrace D y p r) :=
      trace_shallowNotInput_eq_not D y p r (BitString.zeroExtend β) fun j => by
        simp only [BitString.zeroExtend, j.isLt, ↓reduceDIte, β, hmin j]
    have hmono_xy : (!shallowNotTrace D y p r) ≤ (!shallowNotTrace D x p r) := by
      have htr_le : (dropCirc r β).eval Monotone.interpretation y 0 ≤
          (dropCirc r β).eval Monotone.interpretation x 0 :=
        trace_fixShallowNot_mono D p (BitString.zeroExtend β) hyx (shallowNotInput D p r)
      rwa [heval_y, heval_x] at htr_le
    have hvals : (!shallowNotTrace D x p r) = true ∧ (!shallowNotTrace D y p r) = false := by
      revert hrne hmono_xy
      cases shallowNotTrace D x p r <;> cases shallowNotTrace D y p r <;> decide
    exact ⟨s, by
        dsimp only [s]
        omega,
      by rw [hMs, heval_x, hvals.1], by rw [hMs, heval_y, hvals.2]⟩
  have hout_depth : p.wireDepths (c.outputs 0) ≤ D := c.outputDepths_le_depth 0
  refine ⟨M, fun s => ?_, fun x y hyx hx hy => ?_, fun x y hyx hx hy => ?_⟩
  · dsimp only [M]
    by_cases hs : s.val < 2 ^ m - 1
    · rw [dite_eq_left hs]
      exact hdrop_ok _ _
    · rw [dite_eq_right hs]
      by_cases hs2 : 2 ^ t - 1 ≤ s.val ∧ s.val - (2 ^ t - 1) < 2 ^ m
      · rw [dite_eq_left hs2]
        exact hfull_ok _
      · rw [dite_eq_right hs2]
        exact hfull_ok _
  · by_cases htr : shallowNotTrace D x p = shallowNotTrace D y p
    · let α := shallowNotTrace D x p
      let code : Fin (2 ^ m) := BitString.equivFin m α
      have hclt : code.val < 2 ^ m := code.isLt
      let sv := 2 ^ t - 1 + code.val
      let s : Fin (2 ^ (t + 1) - 1) := ⟨sv, by omega⟩
      have hnot1 : ¬ sv < 2 ^ m - 1 := by omega
      have hs2 : 2 ^ t - 1 ≤ sv ∧ sv - (2 ^ t - 1) < 2 ^ m := by omega
      have hMs : M s = fullCirc α := by
        have hfin : (⟨sv - (2 ^ t - 1), hs2.2⟩ : Fin (2 ^ m)) = code :=
          Fin.ext (Nat.add_sub_cancel_left _ _)
        dsimp only [M, s]
        simp only [hnot1, hs2, and_self, ↓reduceDIte, hfin]
        exact congrArg fullCirc ((BitString.equivFin m).symm_apply_apply α)
      exact ⟨s, hMs ▸ (trace_fixShallowNot_eq D x p α rfl (c.outputs 0) hout_depth).trans hx,
        hMs ▸ (trace_fixShallowNot_eq D y p α htr (c.outputs 0) hout_depth).trans hy⟩
    · obtain ⟨s, -, hsx, hsy⟩ := hdiff_sep hyx htr
      exact ⟨s, hsx, hsy⟩
  · by_cases htr : shallowNotTrace D x p = shallowNotTrace D y p
    · have hex := (trace_fixShallowNot_eq D x p _ rfl (c.outputs 0) hout_depth).trans hx
      have hey := (trace_fixShallowNot_eq D y p _ htr (c.outputs 0) hout_depth).trans hy
      have hle := trace_fixShallowNot_mono D p (shallowNotTrace D x p) hyx (c.outputs 0)
      rw [hex, hey] at hle
      exact absurd hle (by decide)
    · exact hdiff_sep hyx htr

end BoundaryCover

section SparseNegation

/-- Source family feeding the `N` positive inputs `x i` followed by a single shared bottom-layer
list of `w` negated inputs `!x (negVar j)`. -/
@[expose] def sparseNegSources {N w : ℕ} (negVar : Fin w → Fin N)
    (x : BitString N) (i : Fin (N + w)) : Bool :=
  if h : i.val < N then x ⟨i.val, h⟩ else !x (negVar ⟨i.val - N, by omega⟩)

private def specInput {N w : ℕ} (negVar : Fin w → Fin N) (α : BitString w)
    (u : BitString N) (i : Fin (N + w)) : Bool :=
  if h : i.val < N then
    if decide (∃ j : Fin w, negVar j = ⟨i.val, h⟩ ∧ α j = false) then false else u ⟨i.val, h⟩
  else
    !(α ⟨i.val - N, by omega⟩)

private theorem specInput_self {N w : ℕ} (negVar : Fin w → Fin N) (u : BitString N) :
    specInput negVar (fun j => u (negVar j)) u = sparseNegSources negVar u := by
  funext i
  simp only [specInput, sparseNegSources]
  by_cases h : i.val < N
  · simp only [h, ↓reduceDIte]
    by_cases hex : ∃ j : Fin w, negVar j = ⟨i.val, h⟩ ∧ u (negVar j) = false
    · simp only [hex, decide_true, ↓reduceIte]
      obtain ⟨j, hj, hfalse⟩ := hex
      exact (hj ▸ hfalse).symm
    · simp only [hex, decide_false, Bool.false_eq_true, ↓reduceIte]
  · simp only [h, ↓reduceDIte]

private theorem exists_le_true_of_eval_specInput {N w : ℕ} (negVar : Fin w → Fin N)
    {f : BooleanFunction N} (c : Circuit Monotone.signature (N + w) 1)
    (hc : c.ComputesFrom Monotone.interpretation (fun x _ => f x) (sparseNegSources negVar))
    (α : BitString w) {u : BitString N}
    (heval : c.eval Monotone.interpretation (specInput negVar α u) 0 = true) :
    ∃ z : BitString N, z ≤ u ∧ f z = true := by
  let z : BitString N := fun i =>
    if decide (∃ j : Fin w, negVar j = i ∧ α j = false) then false else u i
  have hzu : z ≤ u := fun i => by
    simp only [z]
    split_ifs
    · exact Bool.false_le _
    · exact Bool.le_refl _
  have hin_le : ∀ i : Fin (N + w), specInput negVar α u i ≤ sparseNegSources negVar z i := by
    intro i
    simp only [specInput, sparseNegSources]
    by_cases h : i.val < N
    · simp only [h, ↓reduceDIte, z, Bool.le_refl]
    · simp only [h, ↓reduceDIte]
      set j : Fin w := ⟨i.val - N, by omega⟩
      cases hα : α j
      · have hex : ∃ j' : Fin w, negVar j' = negVar j ∧ α j' = false := ⟨j, rfl, hα⟩
        simp only [z, hex, decide_true, ↓reduceIte, Bool.not_false, Bool.le_refl]
      · simp only [Bool.not_true, Bool.false_le]
  have hcz_le : c.eval Monotone.interpretation (specInput negVar α u) 0 ≤
      c.eval Monotone.interpretation (sparseNegSources negVar z) 0 :=
    c.program.trace_rel (· ≤ ·) hin_le
      (fun _ _ _ h => Monotone.interpretation_mono _ h) (c.outputs 0)
  have hcz : c.eval Monotone.interpretation (sparseNegSources negVar z) 0 = f z :=
    congrFun (hc z) 0
  exact ⟨z, hzu, Bool.eq_true_of_true_le (heval ▸ hcz ▸ hcz_le)⟩

private theorem true_of_eval_specInput {N w : ℕ} (negVar : Fin w → Fin N)
    {f : BooleanFunction N} (hf : Monotone f)
    (c : Circuit Monotone.signature (N + w) 1)
    (hc : c.ComputesFrom Monotone.interpretation (fun x _ => f x) (sparseNegSources negVar))
    (α : BitString w) {u : BitString N}
    (heval : c.eval Monotone.interpretation (specInput negVar α u) 0 = true) :
    f u = true := by
  obtain ⟨z, hzu, hfz⟩ := exists_le_true_of_eval_specInput negVar c hc α heval
  exact Bool.eq_true_of_true_le (hfz ▸ hf hzu)

private def constFalseProg (N : ℕ) : Program Monotone.signature N 1 :=
  (Program.empty (σ := Monotone.signature)).gate ⟨.const false, Fin.elim0⟩

private def constPairProg (N : ℕ) : Program Monotone.signature N 2 :=
  (constFalseProg N).gate ⟨.const true, Fin.elim0⟩

private def specFeed {N w : ℕ} (negVar : Fin w → Fin N) (α : BitString w)
    (i : Fin (N + w)) : Wire N 2 :=
  if h : i.val < N then
    if decide (∃ j : Fin w, negVar j = ⟨i.val, h⟩ ∧ α j = false) then
      .gate 0
    else
      .input ⟨i.val, h⟩
  else
    if !(α ⟨i.val - N, by omega⟩) then .gate 1 else .gate 0

private theorem trace_constPairProg_specFeed {N w : ℕ} (negVar : Fin w → Fin N)
    (α : BitString w) (u : BitString N) (i : Fin (N + w)) :
    (constPairProg N).trace Monotone.interpretation u (specFeed negVar α i) =
      specInput negVar α u i := by
  have hg0 : (constPairProg N).trace Monotone.interpretation u (.gate 0) = false := by
    change ((constFalseProg N).gate _).trace Monotone.interpretation u
        ((Wire.gate (0 : Fin 1)).castSucc) = false
    rw [Program.trace_gate_castSucc]
    exact (Program.empty (σ := Monotone.signature)).trace_gate_last _ Monotone.interpretation u
  have hg1 : (constPairProg N).trace Monotone.interpretation u (.gate 1) = true :=
    (constFalseProg N).trace_gate_last _ Monotone.interpretation u
  simp only [specFeed, specInput]
  by_cases h : i.val < N
  · simp only [h, ↓reduceDIte]
    split_ifs
    · exact hg0
    · rfl
  · simp only [h, ↓reduceDIte]
    cases α ⟨i.val - N, by omega⟩
    · exact hg1
    · exact hg0

private def specCircuit {N w : ℕ} (negVar : Fin w → Fin N) (α : BitString w)
    (c : Circuit Monotone.signature (N + w) 1) : Circuit Monotone.signature N 1 :=
  ⟨(constPairProg N).append (specFeed negVar α) c.program,
    fun o => Program.appendedWire (specFeed negVar α) (c.outputs o)⟩

private theorem eval_specCircuit {N w : ℕ} (negVar : Fin w → Fin N) (α : BitString w)
    (c : Circuit Monotone.signature (N + w) 1) (u : BitString N) :
    (specCircuit negVar α c).eval Monotone.interpretation u 0 =
      c.eval Monotone.interpretation (specInput negVar α u) 0 := by
  change ((constPairProg N).append (specFeed negVar α) c.program).trace Monotone.interpretation u
      (Program.appendedWire (specFeed negVar α) (c.outputs 0)) = _
  rw [Program.trace_append_appendedWire]
  congr 1
  funext i
  exact trace_constPairProg_specFeed negVar α u i

private theorem andCost_specCircuit {N w : ℕ} (negVar : Fin w → Fin N) (α : BitString w)
    (c : Circuit Monotone.signature (N + w) 1) :
    (specCircuit negVar α c).program.cost Monotone.andCost = c.program.cost Monotone.andCost := by
  change ((constPairProg N).append (specFeed negVar α) c.program).cost Monotone.andCost = _
  rw [Program.cost_append]
  have h0 : (constPairProg N).cost Monotone.andCost = 0 := by
    simp only [constPairProg, constFalseProg, Program.cost_gate, Program.cost_empty,
      Monotone.andCost_const]
  omega

private def orCircuit {N : ℕ} (c₁ c₂ : Circuit Monotone.signature N 1) :
    Circuit Monotone.signature N 1 :=
  let comb := c₁.append c₂
  ⟨comb.program.gate ⟨.or, ![comb.outputs 0, comb.outputs 1]⟩,
    fun _ => .gate (Fin.last comb.size)⟩

private theorem eval_orCircuit {N : ℕ} (c₁ c₂ : Circuit Monotone.signature N 1) (u : BitString N) :
    (orCircuit c₁ c₂).eval Monotone.interpretation u 0 =
      (c₁.eval Monotone.interpretation u 0 || c₂.eval Monotone.interpretation u 0) := by
  let comb := c₁.append c₂
  have hlast : (orCircuit c₁ c₂).eval Monotone.interpretation u 0 =
      (comb.eval Monotone.interpretation u 0 || comb.eval Monotone.interpretation u 1) :=
    comb.program.trace_gate_last _ Monotone.interpretation u
  have happ := congrFun (Circuit.eval_append (I := Monotone.interpretation) c₁ c₂ u)
  have h0 : comb.eval Monotone.interpretation u 0 = c₁.eval Monotone.interpretation u 0 :=
    (happ (Fin.castAdd 1 (0 : Fin 1))).trans
      (Fin.append_left (c₁.eval Monotone.interpretation u) (c₂.eval Monotone.interpretation u) 0)
  have h1 : comb.eval Monotone.interpretation u 1 = c₂.eval Monotone.interpretation u 0 :=
    (happ (Fin.natAdd 1 (0 : Fin 1))).trans
      (Fin.append_right (c₁.eval Monotone.interpretation u) (c₂.eval Monotone.interpretation u) 0)
  rw [hlast, h0, h1]

private theorem andCost_orCircuit {N : ℕ} (c₁ c₂ : Circuit Monotone.signature N 1) :
    (orCircuit c₁ c₂).program.cost Monotone.andCost =
      c₁.program.cost Monotone.andCost + c₂.program.cost Monotone.andCost := by
  simp only [orCircuit, Program.cost_gate, Monotone.andCost_or, Nat.add_zero]
  exact Circuit.cost_program_append c₁ c₂ Monotone.andCost

private def orFamily {N : ℕ} :
    ∀ (m : ℕ), (Fin (m + 1) → Circuit Monotone.signature N 1) → Circuit Monotone.signature N 1
  | 0, cs => cs 0
  | m + 1, cs => orCircuit (orFamily m (fun i => cs i.castSucc)) (cs (Fin.last (m + 1)))

private theorem eval_orFamily {N : ℕ} :
    ∀ (m : ℕ) (cs : Fin (m + 1) → Circuit Monotone.signature N 1) (u : BitString N),
      (orFamily m cs).eval Monotone.interpretation u 0 = true ↔
        ∃ i : Fin (m + 1), (cs i).eval Monotone.interpretation u 0 = true
  | 0, cs, u =>
    ⟨fun h => ⟨0, h⟩, fun ⟨i, hi⟩ => by
      have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rwa [hi0] at hi⟩
  | m + 1, cs, u => by
    rw [orFamily, eval_orCircuit, Bool.or_eq_true, eval_orFamily]
    constructor
    · rintro (⟨i, hi⟩ | hlast)
      · exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last (m + 1), hlast⟩
    · rintro ⟨i, hi⟩
      exact Fin.lastCases (fun h => Or.inr h) (fun j h => Or.inl ⟨j, h⟩) i hi

private theorem andCost_orFamily_le {N A : ℕ} :
    ∀ (m : ℕ) (cs : Fin (m + 1) → Circuit Monotone.signature N 1),
      (∀ i, (cs i).program.cost Monotone.andCost ≤ A) →
      (orFamily m cs).program.cost Monotone.andCost ≤ (m + 1) * A
  | 0, cs, hcs => by simpa only [orFamily, Nat.zero_add, one_mul] using hcs 0
  | m + 1, cs, hcs => by
    rw [orFamily, andCost_orCircuit, Nat.add_mul, one_mul]
    exact Nat.add_le_add (andCost_orFamily_le m _ fun i => hcs i.castSucc) (hcs _)

private def fusedCircuit {N w : ℕ} (negVar : Fin w → Fin N)
    (c : Circuit Monotone.signature (N + w) 1) : Circuit Monotone.signature N 1 :=
  orFamily (2 ^ w - 1) fun s =>
    have hs : s.val < 2 ^ w := by
      have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      have hlt := s.isLt
      omega
    specCircuit negVar ((BitString.equivFin w).symm ⟨s.val, hs⟩) c

private theorem eval_fusedCircuit_eq_true_iff {N w : ℕ} (negVar : Fin w → Fin N)
    (c : Circuit Monotone.signature (N + w) 1) (u : BitString N) :
    (fusedCircuit negVar c).eval Monotone.interpretation u 0 = true ↔
      ∃ α : BitString w, c.eval Monotone.interpretation (specInput negVar α u) 0 = true := by
  rw [fusedCircuit, eval_orFamily]
  constructor
  · rintro ⟨s, hs⟩
    rw [eval_specCircuit] at hs
    exact ⟨_, hs⟩
  · rintro ⟨α, hα⟩
    let code : Fin (2 ^ w) := BitString.equivFin w α
    have hlt : code.val < 2 ^ w - 1 + 1 := by
      have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      have hc := code.isLt
      omega
    refine ⟨⟨code.val, hlt⟩, ?_⟩
    rw [eval_specCircuit]
    have hsymm : (BitString.equivFin w).symm ⟨code.val, code.isLt⟩ = α :=
      (BitString.equivFin w).symm_apply_apply α
    rwa [hsymm]

private theorem andCost_fusedCircuit_le {N w : ℕ} (negVar : Fin w → Fin N)
    (c : Circuit Monotone.signature (N + w) 1) :
    (fusedCircuit negVar c).program.cost Monotone.andCost ≤
      2 ^ w * c.program.cost Monotone.andCost := by
  have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hm1 : 2 ^ w - 1 + 1 = 2 ^ w := by omega
  refine (andCost_orFamily_le (2 ^ w - 1) _ fun s => ?_).trans_eq
    (congrArg (· * c.program.cost Monotone.andCost) hm1)
  exact (andCost_specCircuit negVar ((BitString.equivFin w).symm
    ⟨s.val, s.isLt.trans_eq hm1⟩) c).le

/-- **Shared-bottom-negation Wigderson fusion and monotone Karchmer–Wigderson compiler**
([GuoMalkinOliveiraRosen2015]; compare [KorothSarma2017]). Given a monotone circuit `c` of `AND`
cost `A` and depth `c.depth` sharing a single bottom-layer list `negVar : Fin w → Fin N` of `w`
negated inputs (`sparseNegSources negVar`) and computing a monotone function `f`, branching over
the `2 ^ w` assignments to `negVar` yields a purely monotone circuit and pair cover of cost at most
`2 ^ w * A`, while sending `x ∘ negVar` in `w` bits yields monotone formula depth at most
`w + c.depth` (distinct from [KorothSarma2017]'s per-gate sparse-orientation model). -/
theorem sparseNeg_pairCover_and_kwDepth_le {N w : ℕ} (negVar : Fin w → Fin N)
    {f : BooleanFunction N} (hf : Monotone f)
    (c : Circuit Monotone.signature (N + w) 1)
    (hc : c.ComputesFrom Monotone.interpretation (fun x _ => f x) (sparseNegSources negVar)) :
    let A := c.program.cost Monotone.andCost
    (∃ M : Circuit Monotone.signature N 1,
      M.Computes Monotone.interpretation (fun x _ => f x) ∧
        M.program.cost Monotone.andCost ≤ 2 ^ w * A) ∧
    pairCoverComplexity {x | f x = true} (fun i => {x | x i = true}) ≤
      ((2 ^ w * A : ℕ) : ℕ∞) ∧
    (∀ (_ : NeZero N), Monotone.eformulaDepth f ≤ ((w + c.depth : ℕ) : ℕ∞)) := by
  intro A
  let M : Circuit Monotone.signature N 1 := fusedCircuit negVar c
  have hM_comp : M.Computes Monotone.interpretation (fun x _ => f x) := by
    intro u
    funext o
    have ho : o = 0 := Subsingleton.elim o 0
    subst ho
    rw [Bool.eq_iff_iff, eval_fusedCircuit_eq_true_iff]
    refine ⟨fun ⟨α, hα⟩ => true_of_eval_specInput negVar hf c hc α hα, fun hfu => ?_⟩
    refine ⟨fun j => u (negVar j), ?_⟩
    rw [specInput_self]
    exact (congrFun (hc u) 0).trans hfu
  have hM_cost : M.program.cost Monotone.andCost ≤ 2 ^ w * A := andCost_fusedCircuit_le negVar c
  have hpc : pairCoverComplexity {x | f x = true} (fun i => {x | x i = true}) ≤
      ((2 ^ w * A : ℕ) : ℕ∞) := by
    have h1 := pairCoverComplexity_le_ecomplexityFrom_bool (id : BitString N → BitString N)
      (fun x : BitString N => fun _ : Fin 1 => f x) (0 : Fin 1)
    have h2 : ecomplexityFrom Monotone.interpretation Monotone.andCost (fun x _ => f x) id ≤
        (M.program.cost Monotone.andCost : ℕ∞) :=
      ecomplexityFrom_le_of_computesFrom M hM_comp
    exact (h1.trans h2).trans (Nat.cast_le.mpr hM_cost)
  refine ⟨⟨M, hM_comp, hM_cost⟩, hpc, fun hN => ?_⟩
  have hNw : NeZero (N + w) := ⟨Nat.ne_of_gt (Nat.add_pos_left hN.pos w)⟩
  let Fc : Formula Monotone.signature (N + w) := c.toFormula 0
  let baseP : KWProtocol (Fin (N + w)) := Fc.monotoneKWProtocol
  have hcost_le : ∀ op : Monotone.Op, Monotone.binaryCost op ≤ 1 := fun op => by
    cases op <;> simp only [Monotone.binaryCost_const, Monotone.binaryCost_and,
      Monotone.binaryCost_or, Nat.zero_le, le_rfl]
  have hbase_depth : baseP.depth ≤ c.depth :=
    Fc.depth_monotoneKWProtocol_le.trans
      ((c.depthWith_toFormula_le 0 Monotone.binaryCost).trans (c.depthWith_le_depth hcost_le))
  let subP (α : BitString w) : KWProtocol (Fin N) :=
    (baseP.comap (specInput negVar α) (specInput negVar α)).map fun idx : Fin (N + w) =>
      if h : idx.val < N then ⟨idx.val, h⟩ else ⟨0, Nat.pos_of_ne_zero hN.out⟩
  have hsub_depth (α : BitString w) : (subP α).depth ≤ c.depth := by
    simp only [subP, Protocol.depth_map, Protocol.depth_comap]
    exact hbase_depth
  have hsub_correct (α : BitString w) {x y : BitString N}
      (hx : c.eval Monotone.interpretation (specInput negVar α x) 0 = true)
      (hy : c.eval Monotone.interpretation (specInput negVar α y) 0 = false) :
      ExceedsAt x y ((subP α).run x y) := by
    have hFx : Fc.eval Monotone.interpretation (specInput negVar α x) = true :=
      (c.eval_toFormula 0 Monotone.interpretation _).trans hx
    have hFy : Fc.eval Monotone.interpretation (specInput negVar α y) = false :=
      (c.eval_toFormula 0 Monotone.interpretation _).trans hy
    obtain ⟨hux, huy⟩ := Fc.exceedsAt_run_monotoneKWProtocol hFx hFy
    set idx := baseP.run (specInput negVar α x) (specInput negVar α y)
    have hlt : idx.val < N := by
      by_contra hge
      simp only [specInput, hge, ↓reduceDIte] at hux huy
      exact absurd (hux.symm.trans huy) (by decide)
    simp only [subP, Protocol.run_map, Protocol.run_comap, idx, hlt, ↓reduceDIte]
    simp only [specInput, hlt, ↓reduceDIte] at hux huy
    by_cases hex : ∃ j : Fin w, negVar j = ⟨idx.val, hlt⟩ ∧ α j = false
    · simp only [hex, decide_true, ↓reduceIte] at hux
      exact absurd hux (by decide)
    · simp only [hex, decide_false, Bool.false_eq_true, ↓reduceIte] at hux huy
      exact ⟨hux, huy⟩
  let fullP : KWProtocol (Fin N) := Protocol.aliceSend w (fun x j => x (negVar j)) subP
  have hfull_solves : fullP.Solves ExceedsAt {x | f x = true} {y | f y = false} := by
    intro x hx y hy
    rw [Protocol.run_aliceSend]
    apply hsub_correct (fun j => x (negVar j))
    · rw [specInput_self]
      exact (congrFun (hc x) 0).trans hx
    · cases hcy : c.eval Monotone.interpretation (specInput negVar (fun j => x (negVar j)) y) 0 with
      | false => rfl
      | true =>
        have hfy := true_of_eval_specInput negVar hf c hc (fun j => x (negVar j)) hcy
        exact absurd (hfy.symm.trans hy) (by decide)
  rw [Monotone.eformulaDepth_eq_ecomplexity]
  exact (Protocol.ecomplexity_le_depth hfull_solves).trans
    (Nat.cast_le.mpr (Protocol.depth_aliceSend_le hsub_depth))

private theorem size_orFamily_le {N S : ℕ} :
    ∀ (m : ℕ) (cs : Fin (m + 1) → Circuit Monotone.signature N 1),
      (∀ i, (cs i).size ≤ S) → (orFamily m cs).size ≤ (m + 1) * S + m
  | 0, cs, hcs => by simpa only [orFamily, Nat.zero_add, one_mul, Nat.add_zero] using hcs 0
  | m + 1, cs, hcs => by
    have hrec := size_orFamily_le m (fun i => cs i.castSucc) fun i => hcs i.castSucc
    have hlast := hcs (Fin.last (m + 1))
    change (orFamily m (fun i => cs i.castSucc)).size + (cs (Fin.last (m + 1))).size + 1 ≤ _
    rw [Nat.add_mul, one_mul]
    omega

private theorem size_fusedCircuit_le {N w : ℕ} (negVar : Fin w → Fin N)
    (c : Circuit Monotone.signature (N + w) 1) :
    (fusedCircuit negVar c).size ≤ 2 ^ w * (c.size + 3) := by
  have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hfam : (fusedCircuit negVar c).size ≤ (2 ^ w - 1 + 1) * (c.size + 2) + (2 ^ w - 1) :=
    size_orFamily_le (2 ^ w - 1) _ fun _ => (add_comm 2 c.size).le
  have hm1 : 2 ^ w - 1 + 1 = 2 ^ w := by omega
  rw [hm1] at hfam
  have hmul : 2 ^ w * (c.size + 3) = 2 ^ w * (c.size + 2) + 2 ^ w := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  omega

/-- **Unconditional `2 ^ (n.sqrt.sqrt / 4 - 1)` size lower bound for shared-bottom-negation
clique-separator circuits** up to `w ≤ n.sqrt.sqrt / 4` negated edge variables (`2 ^ 40 ≤ n`),
obtained by fusing into an acyclic monotone circuit and applying the Alon–Boppana lower bound
([AlonBoppana1987], [Krajicek1997], [GuoMalkinOliveiraRosen2015]). No monotonicity assumption on
the `(k, k - 1)`-clique separator `f` is needed, since `(k - 1)`-colourability is downward-closed
under deleting edges. -/
theorem two_pow_lt_size_sparseNeg_clique_separates {n k w : ℕ}
    (hn : 2 ^ 40 ≤ n) (hk : n.sqrt < k) (hk' : k ≤ n.sqrt + 2) (hw : w ≤ n.sqrt.sqrt / 4)
    {f : BooleanFunction (edgeCount n)} (hf : Clique.Separates k (k - 1) f)
    (negVar : Fin w → Fin (edgeCount n))
    (c : Circuit Monotone.signature (edgeCount n + w) 1)
    (hc : c.ComputesFrom Monotone.interpretation (fun x _ => f x) (sparseNegSources negVar)) :
    2 ^ (n.sqrt.sqrt / 4 - 1) < c.size := by
  let M : Circuit Monotone.signature (edgeCount n) 1 := fusedCircuit negVar c
  have hM_sep : Clique.Separates k (k - 1) (fun u => M.eval Monotone.interpretation u 0) := by
    refine ⟨fun u hu => ?_, fun u hcol => ?_⟩
    · dsimp only
      rw [show M.eval Monotone.interpretation u 0 =
            (fusedCircuit negVar c).eval Monotone.interpretation u 0 from rfl,
          eval_fusedCircuit_eq_true_iff]
      refine ⟨fun j => u (negVar j), ?_⟩
      rw [specInput_self]
      exact (congrFun (hc u) 0).trans (hf.1 u hu)
    · dsimp only
      cases hgu : M.eval Monotone.interpretation u 0 with
      | false => rfl
      | true =>
        obtain ⟨α, hα⟩ := (eval_fusedCircuit_eq_true_iff negVar c u).mp hgu
        obtain ⟨z, hzu, hfz⟩ := exists_le_true_of_eval_specInput negVar c hc α hα
        have hgle : BitString.Graph.graph z ≤ BitString.Graph.graph u :=
          graph_mono fun i hzi => by
            have hle := hzu i
            rw [hzi] at hle
            exact Bool.eq_true_of_true_le hle
        have hzcol : (BitString.Graph.graph z).Colorable (k - 1) :=
          let ⟨col⟩ := hcol
          ⟨SimpleGraph.Coloring.mk col fun huv => col.valid (hgle huv)⟩
        exact absurd (hfz.symm.trans (hf.2 z hzcol)) (by decide)
  have hlb : 2 ^ (n.sqrt.sqrt / 2) < M.size :=
    Monotone.two_pow_lt_size_of_separates_sqrt hn hk hk' hM_sep
  have hub : M.size ≤ 2 ^ w * (c.size + 3) := size_fusedCircuit_le negVar c
  have hsqrt1 : 2 ^ 20 ≤ n.sqrt := by
    have h40 : (2 ^ 40 : ℕ) = 2 ^ 20 * 2 ^ 20 := by decide
    simpa only [h40, Nat.sqrt_eq] using Nat.sqrt_le_sqrt hn
  have hsqrt2 : 2 ^ 10 ≤ n.sqrt.sqrt := by
    have h20 : (2 ^ 20 : ℕ) = 2 ^ 10 * 2 ^ 10 := by decide
    simpa only [h20, Nat.sqrt_eq] using Nat.sqrt_le_sqrt hsqrt1
  set m := n.sqrt.sqrt / 4
  have hm_ge : 256 ≤ m := by omega
  have h3_lt : 3 < 2 ^ (m - 1) :=
    (by decide : 3 < 2 ^ 255).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra hnotlt
  have hcle : c.size ≤ 2 ^ (m - 1) := Nat.le_of_not_lt hnotlt
  have hc3_lt : c.size + 3 < 2 ^ m := by
    have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      omega
    omega
  have hprod : 2 ^ w * (c.size + 3) < 2 ^ (2 * m) :=
    calc 2 ^ w * (c.size + 3)
        ≤ 2 ^ m * (c.size + 3) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hw)
      _ < 2 ^ m * 2 ^ m := Nat.mul_lt_mul_of_pos_left hc3_lt (Nat.two_pow_pos m)
      _ = 2 ^ (2 * m) := by rw [← pow_add, Nat.two_mul]
  have h2m_le : 2 ^ (2 * m) ≤ 2 ^ (n.sqrt.sqrt / 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

end SparseNegation

end Cslib.Circuits.Fusion
