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

import CslibFrontier.Computability.Circuit.Monotone.Clique.Closure.Asymptotic
import CslibFrontier.Computability.Circuit.Unfolding
import CslibFrontier.Computability.Communication.Operations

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
    have := shallowNotCount_le_notCost D p
    simp only [shallowNotCount, Program.cost_gate]
    split_ifs with h
    · simp_all [isShallowNot, Boolean.notCost]
    · omega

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
  fun j => α ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩

private def shallowNotValue {n g D : ℕ} (p : Program Boolean.signature n g)
    (line : Line Boolean.signature n g) (α : BitString (shallowNotCount D (p.gate line))) : Bool :=
  if h : isShallowNot D p line then
    α ⟨shallowNotCount D p, by
      simp only [shallowNotCount, h, ↓reduceIte]
      exact Nat.lt_succ_self _⟩
  else false

private def fixShallowNot {n : ℕ} (D : ℕ) :
    {g : ℕ} → (p : Program Boolean.signature n g) →
      BitString (shallowNotCount D p) → Program Monotone.signature n g
  | _, .empty, _ => .empty
  | _, .gate p line, α =>
    (fixShallowNot D p (shallowNotPrefix p line α)).gate
      (fixNotLine (shallowNotValue p line α) line)

private theorem cost_fixShallowNot {n : ℕ} (D : ℕ) :
    ∀ {g : ℕ} (p : Program Boolean.signature n g) (α : BitString (shallowNotCount D p)),
      (fixShallowNot D p α).cost Monotone.binaryCost = p.cost Boolean.binaryCost
  | _, .empty, _ => rfl
  | _, .gate p line, α => by
    simp only [fixShallowNot, Program.cost_gate, cost_fixShallowNot D p, binaryCost_fixNotLine]

private theorem wireDepths_fixShallowNot_le {n : ℕ} (D : ℕ) :
    ∀ {g : ℕ} (p : Program Boolean.signature n g) (α : BitString (shallowNotCount D p))
      (w : Wire n g), (fixShallowNot D p α).wireDepths w ≤ p.wireDepths w
  | _, .empty, _, .input _ => le_rfl
  | _, .empty, _, .gate k => k.elim0
  | _, .gate _ _, _, .input _ => le_rfl
  | _, .gate p line, α, .gate k => by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [fixShallowNot, Program.wireDepths, Wire.elim_gate, Program.depths_gate_last]
      exact depth_fixNotLine_le _ line (wireDepths_fixShallowNot_le D p _)
    · simp only [fixShallowNot, Program.wireDepths, Wire.elim_gate, Program.depths_gate_castSucc]
      exact wireDepths_fixShallowNot_le D p _ (.gate j)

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

private theorem trace_fixShallowNot_eq {n : ℕ} (D : ℕ) (z : BitString n) :
    ∀ {g : ℕ} (p : Program Boolean.signature n g) (w : Wire n g),
      p.wireDepths w ≤ D →
      (fixShallowNot D p (shallowNotTrace D z p)).trace Monotone.interpretation z w =
        p.trace Boolean.interpretation z w
  | _, _, .input _, _ => rfl
  | _, .empty, .gate k, _ => k.elim0
  | _, .gate p line, .gate k, hw => by
    have hpre : shallowNotPrefix p line (shallowNotTrace D z (p.gate line)) =
        shallowNotTrace D z p :=
      funext fun j => by simp only [shallowNotPrefix, shallowNotTrace, j.isLt, ↓reduceDIte]
    revert hw
    refine Fin.lastCases (fun hw => ?_) (fun j hw => ?_) k
    · have hd : line.depth p.wireDepths ≤ D := by
        simpa only [Program.wireDepths, Wire.elim_gate, Program.depths_gate_last] using hw
      rw [fixShallowNot, hpre, Program.trace_gate_last, Program.trace_gate_last]
      rcases line with ⟨op, wires⟩
      cases op with
      | const _ => rfl
      | not =>
        simp only [fixNotLine, Line.eval, Monotone.interpretation, shallowNotValue,
          show isShallowNot D p ⟨.not, wires⟩ from ⟨rfl, hd⟩, ↓reduceDIte, shallowNotTrace,
          lt_irrefl]
        rfl
      | and | or =>
        simp only [fixNotLine, Monotone.interpretation, Boolean.interpretation]
        congr 1 <;> exact trace_fixShallowNot_eq D z p (wires _)
          (Nat.le_of_lt ((Line.wireDepth_lt_depth _ _ _).trans_le hd))
    · rw [fixShallowNot, hpre,
        show (Wire.gate j.castSucc : Wire n _) = (Wire.gate j).castSucc from rfl,
        Program.trace_gate_castSucc, Program.trace_gate_castSucc]
      exact trace_fixShallowNot_eq D z p (.gate j)
        (by simpa only [Program.wireDepths, Wire.elim_gate, Program.depths_gate_castSucc] using hw)

private theorem isShallowNot_of_not_lt {n g D : ℕ} {p : Program Boolean.signature n g}
    {line : Line Boolean.signature n g} {r : Fin (shallowNotCount D (p.gate line))}
    (hr : ¬ r.val < shallowNotCount D p) : isShallowNot D p line := by
  by_contra hns
  have := r.isLt
  simp only [shallowNotCount, hns, ↓reduceIte] at this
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
    split_ifs with hr <;> rw [Program.wireDepths_gate_castSucc]
    · exact wireDepths_shallowNotInput_le D p ⟨r.val, hr⟩
    · exact Nat.le_of_lt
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
    simp only [shallowNotInput, shallowNotTrace, fixShallowNot]
    split_ifs with hr
    · rw [Program.trace_gate_castSucc]
      exact trace_shallowNotInput_eq_not D z p ⟨r.val, hr⟩ _ fun j => by
        simpa only [shallowNotPrefix, shallowNotTrace, j.isLt.trans hr, ↓reduceDIte] using hpref j
    · have hs := isShallowNot_of_not_lt hr
      have hreq : r.val = shallowNotCount D p := by
        have := r.isLt
        simp only [shallowNotCount, hs, ↓reduceIte] at this
        omega
      have hall : shallowNotPrefix p line α = shallowNotTrace D z p := funext fun j => by
        simpa only [shallowNotPrefix, shallowNotTrace, j.isLt, ↓reduceDIte] using
          hpref ⟨j.val, by omega⟩
      rw [Program.trace_gate_castSucc, hall, trace_fixShallowNot_eq D z p _
        (Nat.le_of_lt ((line.wireDepth_lt_depth p.wireDepths _).trans_le hs.2))]
      rcases line with ⟨op, wires⟩
      cases hs.1
      exact (Bool.not_not _).symm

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
  have hpow_mt : 2 ^ m ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (shallowNotCount_le_notCost D p)
  have hpow_t_pos : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  have hpow_t1 : 2 ^ (t + 1) = 2 * 2 ^ t := pow_succ' 2 t
  have hcard : Fintype.card (Σ r : Fin m, BitString r.val) = 2 ^ m - 1 := by
    simp only [Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    clear * -
    induction m with
    | zero => rfl
    | succ m ih =>
      have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, ih, pow_succ]
      omega
  let eDrop : (Σ r : Fin m, BitString r.val) ≃ Fin (2 ^ m - 1) := Fintype.equivFinOfCardEq hcard
  let dropPair (q : Σ r : Fin m, BitString r.val) : BitString m × Wire n c.size :=
    (BitString.zeroExtend q.2, shallowNotInput D p q.1)
  let mk (s : Fin (2 ^ (t + 1) - 1)) : BitString m × Wire n c.size :=
    if hs : s.val < 2 ^ m - 1 then dropPair (eDrop.symm ⟨s.val, hs⟩)
    else ((BitString.equivFin m).symm
      ⟨(s.val - (2 ^ m - 1)) % 2 ^ m, Nat.mod_lt _ (Nat.two_pow_pos m)⟩, c.outputs 0)
  let M (s : Fin (2 ^ (t + 1) - 1)) : Circuit Monotone.signature n 1 :=
    ⟨fixShallowNot D p (mk s).1, fun _ => (mk s).2⟩
  have hdiff_sep {x y : BitString n} (hyx : y ≤ x)
      (hne : shallowNotTrace D x p ≠ shallowNotTrace D y p) :
      ∃ s : Fin (2 ^ (t + 1) - 1), s.val < 2 ^ t - 1 ∧
        (M s).eval Monotone.interpretation x 0 = true ∧
        (M s).eval Monotone.interpretation y 0 = false := by
    classical
    have hex : ∃ i, ∃ h : i < m, shallowNotTrace D x p ⟨i, h⟩ ≠ shallowNotTrace D y p ⟨i, h⟩ :=
      by_contra fun h => hne (funext fun r => by_contra fun hr => h ⟨r.val, r.isLt, hr⟩)
    obtain ⟨hi, hrne⟩ := Nat.find_spec hex
    let r : Fin m := ⟨Nat.find hex, hi⟩
    let β : BitString r.val := fun j => shallowNotTrace D x p ⟨j.val, j.isLt.trans r.isLt⟩
    let k := eDrop ⟨r, β⟩
    have hx := trace_shallowNotInput_eq_not D x p r (BitString.zeroExtend β) fun j => by
      simp only [BitString.zeroExtend, j.isLt, ↓reduceDIte, β]
    have hy := trace_shallowNotInput_eq_not D y p r (BitString.zeroExtend β) fun j => by
      simp only [BitString.zeroExtend, j.isLt, ↓reduceDIte, β,
        (by_contra fun h => Nat.find_min hex j.isLt ⟨_, h⟩ :
          shallowNotTrace D x p ⟨j.val, j.isLt.trans r.isLt⟩ = _)]
    have hle := trace_fixShallowNot_mono D p (BitString.zeroExtend β) hyx (shallowNotInput D p r)
    rw [hx, hy] at hle
    have hvals : (!shallowNotTrace D x p r) = true ∧ (!shallowNotTrace D y p r) = false := by
      revert hrne hle
      cases shallowNotTrace D x p r <;> cases shallowNotTrace D y p r <;> decide
    have hmk : mk ⟨k.val, by omega⟩ = dropPair ⟨r, β⟩ := by
      simp only [mk, k.isLt, ↓reduceDIte, Fin.eta, k, Equiv.symm_apply_apply]
    exact ⟨⟨k.val, by omega⟩, Nat.lt_of_lt_of_le k.isLt (by omega),
      by simpa only [M, Circuit.eval, Function.comp_apply, hmk] using hx.trans hvals.1,
      by simpa only [M, Circuit.eval, Function.comp_apply, hmk] using hy.trans hvals.2⟩
  have hout_depth : p.wireDepths (c.outputs 0) ≤ D := c.outputDepths_le_depth 0
  refine ⟨M, fun s => ⟨(cost_fixShallowNot D p _).le, (Circuit.depth_le_iff _).mpr fun _ =>
    (wireDepths_fixShallowNot_le D p _ _).trans (by
      dsimp only [M, mk]
      split_ifs
      · exact wireDepths_shallowNotInput_le D p _
      · exact hout_depth)⟩, fun x y hyx hx hy => ?_, fun x y hyx hx hy => ?_⟩
  · rcases eq_or_ne (shallowNotTrace D x p) (shallowNotTrace D y p) with htr | htr
    · let k := BitString.equivFin m (shallowNotTrace D x p)
      have hmk : mk ⟨2 ^ m - 1 + k.val, by omega⟩ = (shallowNotTrace D x p, c.outputs 0) := by
        simp only [mk, show ¬ 2 ^ m - 1 + k.val < 2 ^ m - 1 by omega, ↓reduceDIte,
          Nat.add_sub_cancel_left, Nat.mod_eq_of_lt k.isLt, Fin.eta, k, Equiv.symm_apply_apply]
      exact ⟨⟨2 ^ m - 1 + k.val, by omega⟩,
        by simpa only [M, Circuit.eval, Function.comp_apply, hmk] using
          (trace_fixShallowNot_eq D x p _ hout_depth).trans hx,
        by simpa only [M, Circuit.eval, Function.comp_apply, hmk] using
          htr ▸ (trace_fixShallowNot_eq D y p _ hout_depth).trans hy⟩
    · exact (hdiff_sep hyx htr).imp fun _ h => h.2
  · refine hdiff_sep hyx fun htr => ?_
    have hle := trace_fixShallowNot_mono D p (shallowNotTrace D x p) hyx (c.outputs 0)
    rw [trace_fixShallowNot_eq D x p _ hout_depth, htr,
      trace_fixShallowNot_eq D y p _ hout_depth] at hle
    exact absurd (hx ▸ hy ▸ hle : true ≤ false) (by decide)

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
  by_cases h : i.val < N <;> simp only [h, ↓reduceDIte]
  split_ifs with hex
  · obtain ⟨j, hj, hfalse⟩ := of_decide_eq_true hex
    exact (hj ▸ hfalse).symm
  · rfl

private theorem exists_le_true_of_eval_specInput {N w : ℕ} (negVar : Fin w → Fin N)
    {f : BooleanFunction N} (c : Circuit Monotone.signature (N + w) 1)
    (hc : c.ComputesFrom Monotone.interpretation (fun x _ => f x) (sparseNegSources negVar))
    (α : BitString w) {u : BitString N}
    (heval : c.eval Monotone.interpretation (specInput negVar α u) 0 = true) :
    ∃ z : BitString N, z ≤ u ∧ f z = true := by
  let z : BitString N := fun i =>
    if decide (∃ j : Fin w, negVar j = i ∧ α j = false) then false else u i
  have hin_le : specInput negVar α u ≤ sparseNegSources negVar z := fun i => by
    simp only [specInput, sparseNegSources, z]
    by_cases h : i.val < N <;> simp only [h, ↓reduceDIte]
    · exact le_rfl
    · cases hα : α ⟨i.val - N, by omega⟩
      · simp [show ∃ j', negVar j' = negVar ⟨i.val - N, by omega⟩ ∧ α j' = false from ⟨_, rfl, hα⟩]
      · simp
  have hcz_le := c.program.trace_rel (· ≤ ·) hin_le
    (fun _ _ _ h => Monotone.interpretation_mono _ h) (c.outputs 0)
  exact ⟨z, fun i => by by_cases h : ∃ j, negVar j = i ∧ α j = false <;> simp [z, h],
    Bool.eq_true_of_true_le (heval.symm.trans_le (hcz_le.trans_eq (congrFun (hc z) 0)))⟩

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
  simp only [specFeed, specInput]
  by_cases h : i.val < N <;> simp only [h, ↓reduceDIte]
  · split_ifs <;> rfl
  · cases α ⟨i.val - N, by omega⟩ <;> rfl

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
  exact funext (trace_constPairProg_specFeed negVar α u)

private theorem andCost_specCircuit {N w : ℕ} (negVar : Fin w → Fin N) (α : BitString w)
    (c : Circuit Monotone.signature (N + w) 1) :
    (specCircuit negVar α c).program.cost Monotone.andCost = c.program.cost Monotone.andCost := by
  simp [specCircuit, constPairProg, constFalseProg, Program.cost_append]

private def orCircuit {N : ℕ} (c₁ c₂ : Circuit Monotone.signature N 1) :
    Circuit Monotone.signature N 1 :=
  let comb := c₁.append c₂
  ⟨comb.program.gate ⟨.or, ![comb.outputs 0, comb.outputs 1]⟩,
    fun _ => .gate (Fin.last comb.size)⟩

private theorem eval_orCircuit {N : ℕ} (c₁ c₂ : Circuit Monotone.signature N 1) (u : BitString N) :
    (orCircuit c₁ c₂).eval Monotone.interpretation u 0 =
      (c₁.eval Monotone.interpretation u 0 || c₂.eval Monotone.interpretation u 0) := by
  have happ := congrFun (Circuit.eval_append (I := Monotone.interpretation) c₁ c₂ u)
  have h0 := (happ (Fin.castAdd 1 (0 : Fin 1))).trans (Fin.append_left _ _ 0)
  have h1 := (happ (Fin.natAdd 1 (0 : Fin 1))).trans (Fin.append_right _ _ 0)
  exact ((c₁.append c₂).program.trace_gate_last _ Monotone.interpretation u).trans
    (congrArg₂ (· || ·) h0 h1)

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
  | 0, cs, _ => ⟨fun h => ⟨0, h⟩, fun ⟨i, hi⟩ => by simpa only [orFamily, Fin.eq_zero i] using hi⟩
  | m + 1, cs, u => by
    rw [orFamily, eval_orCircuit, Bool.or_eq_true, eval_orFamily]
    conv_rhs => rw [Fin.exists_fin_succ']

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
      have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
      omega
    specCircuit negVar ((BitString.equivFin w).symm ⟨s.val, hs⟩) c

private theorem eval_fusedCircuit_eq_true_iff {N w : ℕ} (negVar : Fin w → Fin N)
    (c : Circuit Monotone.signature (N + w) 1) (u : BitString N) :
    (fusedCircuit negVar c).eval Monotone.interpretation u 0 = true ↔
      ∃ α : BitString w, c.eval Monotone.interpretation (specInput negVar α u) 0 = true := by
  rw [fusedCircuit, eval_orFamily]
  refine ⟨fun ⟨s, hs⟩ => ⟨_, (eval_specCircuit ..).symm.trans hs⟩, fun ⟨α, hα⟩ => ?_⟩
  have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hlt := (BitString.equivFin w α).isLt
  refine ⟨⟨(BitString.equivFin w α).val, by omega⟩, ?_⟩
  simpa [eval_specCircuit] using hα

private theorem andCost_fusedCircuit_le {N w : ℕ} (negVar : Fin w → Fin N)
    (c : Circuit Monotone.signature (N + w) 1) :
    (fusedCircuit negVar c).program.cost Monotone.andCost ≤
      2 ^ w * c.program.cost Monotone.andCost := by
  have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  exact (andCost_orFamily_le (2 ^ w - 1) _ fun _ => (andCost_specCircuit negVar _ c).le).trans_eq
    (by rw [Nat.sub_add_cancel hpos])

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
  let M := fusedCircuit negVar c
  have hM_comp : M.Computes Monotone.interpretation (fun x _ => f x) := fun u => funext fun o => by
    rw [Subsingleton.elim o 0, Bool.eq_iff_iff, eval_fusedCircuit_eq_true_iff]
    exact ⟨fun ⟨α, hα⟩ => true_of_eval_specInput negVar hf c hc α hα,
      fun hfu => ⟨fun j => u (negVar j),
        (congrArg (fun x => c.eval Monotone.interpretation x 0) (specInput_self negVar u)).trans
          ((congrFun (hc u) 0).trans hfu)⟩⟩
  have hM_cost : M.program.cost Monotone.andCost ≤ 2 ^ w * A := andCost_fusedCircuit_le negVar c
  refine ⟨⟨M, hM_comp, hM_cost⟩,
    ((pairCoverComplexity_le_ecomplexityFrom_bool id (fun x _ => f x) (0 : Fin 1)).trans
      (ecomplexityFrom_le_of_computesFrom M hM_comp)).trans (Nat.cast_le.mpr hM_cost),
    fun hN => ?_⟩
  have : NeZero (N + w) := ⟨Nat.ne_of_gt (Nat.add_pos_left hN.pos w)⟩
  let Fc := c.toFormula 0
  let baseP := Fc.monotoneKWProtocol
  have hbase_depth : baseP.depth ≤ c.depth :=
    Fc.depth_monotoneKWProtocol_le.trans
      ((c.depthWith_toFormula_le 0 Monotone.binaryCost).trans
        (c.depthWith_le_depth fun op => by cases op <;> simp [Monotone.binaryCost]))
  let subP (α : BitString w) : KWProtocol (Fin N) :=
    (baseP.comap (specInput negVar α) (specInput negVar α)).map fun idx =>
      if h : idx.val < N then ⟨idx.val, h⟩ else ⟨0, hN.pos⟩
  have hfull_solves : (Protocol.aliceSend w (fun x j => x (negVar j)) subP).Solves
      ExceedsAt {x | f x = true} {y | f y = false} := by
    intro x hx y hy
    let α : BitString w := fun j => x (negVar j)
    have hFx : Fc.eval Monotone.interpretation (specInput negVar α x) = true := by
      rw [c.eval_toFormula, specInput_self]
      exact (congrFun (hc x) 0).trans hx
    have hFy : Fc.eval Monotone.interpretation (specInput negVar α y) = false := by
      rw [c.eval_toFormula]
      exact Bool.eq_false_iff.mpr fun hcy =>
        Bool.noConfusion ((true_of_eval_specInput negVar hf c hc α hcy).symm.trans hy)
    obtain ⟨hux, huy⟩ := Fc.exceedsAt_run_monotoneKWProtocol hFx hFy
    set idx := baseP.run (specInput negVar α x) (specInput negVar α y)
    simp only [Protocol.run_aliceSend, subP, Protocol.run_map, Protocol.run_comap]
    simp only [specInput] at hux huy
    split_ifs at hux huy with hlt
    · exact show ExceedsAt x y (if h : idx.val < N then ⟨idx.val, h⟩ else ⟨0, hN.pos⟩) by
        simp only [hlt, ↓reduceDIte]
        exact ⟨hux, huy⟩
    · exact Bool.noConfusion (hux.symm.trans huy)
  rw [Monotone.eformulaDepth_eq_ecomplexity]
  exact (Protocol.ecomplexity_le_depth hfull_solves).trans
    (Nat.cast_le.mpr (Protocol.depth_aliceSend_le fun α => by simpa [subP] using hbase_depth))

private theorem size_orFamily_le {N S : ℕ} :
    ∀ (m : ℕ) (cs : Fin (m + 1) → Circuit Monotone.signature N 1),
      (∀ i, (cs i).size ≤ S) → (orFamily m cs).size ≤ (m + 1) * S + m
  | 0, cs, hcs => by simpa only [orFamily, Nat.zero_add, one_mul, Nat.add_zero] using hcs 0
  | m + 1, cs, hcs => by
    have hrec := size_orFamily_le m (fun i => cs i.castSucc) fun i => hcs i.castSucc
    have hlast := hcs (Fin.last (m + 1))
    change (orFamily m _).size + (cs _).size + 1 ≤ _
    rw [Nat.add_mul, one_mul]
    omega

private theorem size_fusedCircuit_le {N w : ℕ} (negVar : Fin w → Fin N)
    (c : Circuit Monotone.signature (N + w) 1) :
    (fusedCircuit negVar c).size ≤ 2 ^ w * (c.size + 3) := by
  have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hfam : (fusedCircuit negVar c).size ≤ (2 ^ w - 1 + 1) * (c.size + 2) + (2 ^ w - 1) :=
    size_orFamily_le (2 ^ w - 1) _ fun _ => (add_comm 2 c.size).le
  rw [Nat.sub_add_cancel hpos, Nat.mul_add] at hfam
  rw [Nat.mul_add]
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
  have hM_sep : Clique.Separates k (k - 1)
      (fun u => (fusedCircuit negVar c).eval Monotone.interpretation u 0) := by
    refine ⟨fun u hu => (eval_fusedCircuit_eq_true_iff negVar c u).mpr ⟨fun j => u (negVar j), ?_⟩,
      fun u ⟨col⟩ => Bool.eq_false_iff.mpr fun hgu => ?_⟩
    · rw [specInput_self]
      exact (congrFun (hc u) 0).trans (hf.1 u hu)
    · obtain ⟨α, hα⟩ := (eval_fusedCircuit_eq_true_iff negVar c u).mp hgu
      obtain ⟨z, hzu, hfz⟩ := exists_le_true_of_eval_specInput negVar c hc α hα
      have hgle : BitString.Graph.graph z ≤ BitString.Graph.graph u :=
        graph_mono fun i hzi => Bool.eq_true_of_true_le (by simpa [hzi] using hzu i)
      exact Bool.noConfusion
        (hfz.symm.trans (hf.2 z ⟨SimpleGraph.Coloring.mk col fun huv => col.valid (hgle huv)⟩))
  have hlb := Monotone.two_pow_lt_size_of_separates_sqrt hn hk hk' hM_sep
  have hub := size_fusedCircuit_le negVar c
  have hsqrt1 : 2 ^ 20 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hsqrt2 : 2 ^ 10 ≤ n.sqrt.sqrt := Nat.le_sqrt.mpr (by omega)
  set m := n.sqrt.sqrt / 4
  have h3_lt : 3 < 2 ^ (m - 1) :=
    (by decide : 3 < 2 ^ 255).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  by_contra hnotlt
  have hpow : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have hprod : 2 ^ w * (c.size + 3) < 2 ^ (n.sqrt.sqrt / 2) :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hw)).trans_lt <|
      (Nat.mul_lt_mul_of_pos_left (by omega : c.size + 3 < 2 ^ m)
        (Nat.two_pow_pos m)).trans_le <| by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  omega

end SparseNegation

end Cslib.Circuits.Fusion
