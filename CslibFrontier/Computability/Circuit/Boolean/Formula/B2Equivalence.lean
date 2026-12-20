/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Computability.Circuit.Full
public import CslibFrontier.Computability.Circuit.Boolean.BarringtonClass
public import CslibFrontier.Computability.Circuit.Boolean.Formula.Poly
public import CslibFrontier.Computability.Circuit.Boolean.SemiCircuit.OfCircuit
public import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Computability.Circuit.Boolean.KhrapchenkoDepth
import CslibFrontier.Computability.Circuit.Formula.Split
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Log

/-!
# Full Binary Basis `B₂` Formula Balancing and `FormulaPolyB2 = FormulaPoly = NC 1`

This file proves Spira's formula-balancing theorem directly over the unrestricted full binary basis
`B₂` (`Cslib.Circuits.fullSignature 2 Bool`, `Cslib.Circuits.fullInterpretation`), establishes the
exact factor-2 depth equivalence between `B₂` and De Morgan formulas, proves the polynomial-size
class equivalence `FormulaPolyB2 = FormulaPoly = NC 1` (avoiding the naive `2 ^ depth` blowup of
direct `XOR` expansion by balancing over `B₂` *before* translating to De Morgan), and exhibits the
exact `n` vs. `n ^ 2` leaf-size and `k` vs. `2 * k` depth separation on `parity` [Spira1971,
Khrapchenko1971, Jukna2012, AroraBarak09].

## Main definitions

* `Cslib.Circuits.Boolean.b2OfDeMorgan`, `Cslib.Circuits.Boolean.b2ToDeMorgan`: embeddings between
  De Morgan formulas (`Formula Boolean.signature n`) and full binary basis `B₂` formulas
  (`Formula (fullSignature 2 Bool) n`), preserving evaluation with `depthWith binaryB2Cost` equal
  to `depthWith binaryCost` in the forward direction and at most doubled in the reverse direction.
* `Cslib.Circuits.Boolean.b2FormulaDepth`: least `SemiCircuit.binaryB2Cost`-weighted depth of a
  `B₂` formula computing `f` (constants and unary operations free, genuinely binary gates cost `1`).
* `Cslib.Circuits.Boolean.b2FormulaSize`: least leaf size of a `B₂` formula computing `f`.
* `Cslib.Circuits.Boolean.FormulaPolyB2`: nonuniform complexity class of languages with
  polynomially bounded `B₂` formula leaf size.

## Main results

* `Cslib.Circuits.Boolean.exists_b2Formula_depthWith_le_four_mul_clog`: **Spira's theorem over
  `B₂`**: every `B₂` formula with `L` leaves has an equivalent `B₂` formula of binary-gate depth at
  most `4 * Nat.clog 2 L`.
* `Cslib.Circuits.Boolean.b2FormulaDepth_le_formulaDepth`,
  `Cslib.Circuits.Boolean.formulaDepth_le_two_mul_b2FormulaDepth`: `B₂` and De Morgan formula depths
  agree within a sharp factor of `2`.
* `Cslib.Circuits.Boolean.formulaSize_le_two_pow_eight_mul_clog_b2`: polynomial De Morgan
  simulation of `B₂` formulas (`formulaSize f ≤ 2 ^ (8 * Nat.clog 2 (b2FormulaSize f))`).
* `Cslib.Circuits.Boolean.FormulaPolyB2_eq_FormulaPoly`,
  `Cslib.Circuits.Boolean.FormulaPolyB2_eq_NC_one`,
  `Cslib.Circuits.Boolean.mem_FormulaPolyB2_iff_exists_formulas_size`: full binary basis formula
  invariance `FormulaPolyB2 = FormulaPoly = NC 1`.
* `Cslib.Circuits.Boolean.b2FormulaSize_parity`,
  `Cslib.Circuits.Boolean.b2FormulaDepth_parity_two_pow`,
  `Cslib.Circuits.Boolean.sq_b2FormulaSize_parity_le_formulaSize`: exact `n` leaf-size and `k` depth
  for `parity` over `B₂`, proving sharpness of the factor-`2` depth bound and quadratic `n` vs.
  `n ^ 2` leaf-size separation against De Morgan formulas.

## References

* [P. M. Spira, *On time-hardware complexity tradeoffs for Boolean functions*][Spira1971]
* [V. M. Khrapchenko, *Complexity of the realization of a linear function in the class of
  Π-circuits*][Khrapchenko1971]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach*][AroraBarak09]
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Circuits Cslib.Circuits.Formula Cslib.Circuits.Boolean.SemiCircuit Cslib.BitString
open Finset

variable {n : ℕ}

/-! ### Section 1: Basic `B₂` formula constructors and De Morgan translations -/

private def b2ConOp (c : Bool) : (fullSignature 2 Bool).Op := FullOp.con c

private def b2Const (c : Bool) : Formula (fullSignature 2 Bool) n :=
  Formula.gate (σ := fullSignature 2 Bool) (b2ConOp c)
    (fun j => Fin.elim0 (j.cast (rfl : (fullSignature 2 Bool).Arity (b2ConOp c) = 0)))

private def b2Gate (f : (Fin 2 → Bool) → Bool) (F G : Formula (fullSignature 2 Bool) n) :
    Formula (fullSignature 2 Bool) n :=
  Formula.gate₂ (σ := fullSignature 2 Bool) (FullOp.fn f : (fullSignature 2 Bool).Op)
    (rfl : (fullSignature 2 Bool).Arity (FullOp.fn f) = 2) F G

private def b2Not (F : Formula (fullSignature 2 Bool) n) : Formula (fullSignature 2 Bool) n :=
  b2Gate (fun v => !v 0) F (b2Const false)

private def b2And (F G : Formula (fullSignature 2 Bool) n) : Formula (fullSignature 2 Bool) n :=
  b2Gate (fun v => v 0 && v 1) F G

private def b2Or (F G : Formula (fullSignature 2 Bool) n) : Formula (fullSignature 2 Bool) n :=
  b2Gate (fun v => v 0 || v 1) F G

private def b2Postcomp (G : Formula (fullSignature 2 Bool) n) (g : Bool → Bool) :
    Formula (fullSignature 2 Bool) n :=
  if g false = g true then b2Const (g false) else if g true then G else b2Not G

private def dmPostcomp (G : Formula signature n) (g : Bool → Bool) : Formula signature n :=
  if g false = g true then Formula.const (g false) else if g true then G else G.not

@[local simp] private theorem eval_b2Const (c : Bool) (x : BitString n) :
    (b2Const c : Formula (fullSignature 2 Bool) n).eval fullInterpretation x = c := rfl

@[local simp] private theorem eval_b2Gate (f : (Fin 2 → Bool) → Bool)
    (F G : Formula (fullSignature 2 Bool) n) (x : BitString n) :
    (b2Gate f F G).eval fullInterpretation x =
      f ![F.eval fullInterpretation x, G.eval fullInterpretation x] :=
  eval_gate₂ fullInterpretation F G x

private theorem eval_b2Postcomp (G : Formula (fullSignature 2 Bool) n) (g : Bool → Bool)
    (x : BitString n) :
    (b2Postcomp G g).eval fullInterpretation x = g (G.eval fullInterpretation x) := by
  cases h₀ : g false <;> cases h₁ : g true <;> cases hG : G.eval fullInterpretation x <;>
    simp [b2Postcomp, b2Not, h₀, h₁, hG]

private theorem eval_dmPostcomp (G : Formula signature n) (g : Bool → Bool) (x : BitString n) :
    (dmPostcomp G g).eval interpretation x = g (G.eval interpretation x) := by
  cases h₀ : g false <;> cases h₁ : g true <;> cases hG : G.eval interpretation x <;>
    simp [dmPostcomp, h₀, h₁, hG]

@[local simp] private theorem binaryB2Cost_not :
    binaryB2Cost (.fn fun v : Fin 2 → Bool => !v 0) = 0 := by decide

@[local simp] private theorem binaryB2Cost_and :
    binaryB2Cost (.fn fun v : Fin 2 → Bool => v 0 && v 1) = 1 := by decide

@[local simp] private theorem binaryB2Cost_or :
    binaryB2Cost (.fn fun v : Fin 2 → Bool => v 0 || v 1) = 1 := by decide

@[local simp] private theorem leafSize_b2Const (c : Bool) :
    (b2Const c : Formula (fullSignature 2 Bool) n).leafSize = 0 :=
  (leafSize_gate (b2ConOp c) _).trans <|
    Finset.sum_eq_zero fun j _ =>
      Fin.elim0 (j.cast (rfl : (fullSignature 2 Bool).Arity (b2ConOp c) = 0))

@[local simp] private theorem size_b2Const (c : Bool) :
    (b2Const c : Formula (fullSignature 2 Bool) n).size = 1 :=
  (size_gate (b2ConOp c) _).trans <|
    (congrArg (· + 1) <| Finset.sum_eq_zero fun j _ =>
      Fin.elim0 (Fin.cast (rfl : (fullSignature 2 Bool).Arity (b2ConOp c) = 0) j))

@[local simp] private theorem leafSize_b2Gate (f : (Fin 2 → Bool) → Bool)
    (F G : Formula (fullSignature 2 Bool) n) :
    (b2Gate f F G).leafSize = F.leafSize + G.leafSize :=
  leafSize_gate₂ F G

private theorem size_b2Gate (f : (Fin 2 → Bool) → Bool)
    (F G : Formula (fullSignature 2 Bool) n) :
    (b2Gate f F G).size = F.size + G.size + 1 :=
  size_gate₂ F G

private theorem leafSize_b2Postcomp_le (G : Formula (fullSignature 2 Bool) n) (g : Bool → Bool) :
    (b2Postcomp G g).leafSize ≤ G.leafSize := by
  cases h₀ : g false <;> cases h₁ : g true <;> simp [b2Postcomp, b2Not, h₀, h₁]

@[local simp] private theorem depthWith_b2Const (c : Bool) :
    (b2Const c : Formula (fullSignature 2 Bool) n).depthWith binaryB2Cost = 0 :=
  (depthWith_gate binaryB2Cost (b2ConOp c) _).trans <|
    (Nat.add_zero _).trans <| Nat.eq_zero_of_le_zero <| Finset.sup_le fun j _ =>
      Fin.elim0 (Fin.cast (rfl : (fullSignature 2 Bool).Arity (b2ConOp c) = 0) j)

@[local simp] private theorem depthWith_b2Gate (f : (Fin 2 → Bool) → Bool)
    (F G : Formula (fullSignature 2 Bool) n) :
    (b2Gate f F G).depthWith binaryB2Cost =
      max (F.depthWith binaryB2Cost) (G.depthWith binaryB2Cost) + binaryB2Cost (.fn f) :=
  depthWith_gate₂ binaryB2Cost F G

private theorem depthWith_b2Postcomp_le (G : Formula (fullSignature 2 Bool) n) (g : Bool → Bool) :
    (b2Postcomp G g).depthWith binaryB2Cost ≤ G.depthWith binaryB2Cost := by
  cases h₀ : g false <;> cases h₁ : g true <;> simp [b2Postcomp, b2Not, h₀, h₁]

private theorem depthWith_dmPostcomp_le (G : Formula signature n) (g : Bool → Bool) :
    (dmPostcomp G g).depthWith binaryCost ≤ G.depthWith binaryCost := by
  cases h₀ : g false <;> cases h₁ : g true <;> simp [dmPostcomp, h₀, h₁]

/-- Embed a De Morgan formula into the full binary basis `B₂`, preserving evaluation, leaf size,
and binary-gate depth identically. -/
def b2OfDeMorgan : Formula signature n → Formula (fullSignature 2 Bool) n
  | .input i => .input i
  | .gate op args =>
    match op, args with
    | .const c, _ => b2Const c
    | .not, args => b2Not (b2OfDeMorgan (args 0))
    | .and, args => b2And (b2OfDeMorgan (args 0)) (b2OfDeMorgan (args 1))
    | .or, args => b2Or (b2OfDeMorgan (args 0)) (b2OfDeMorgan (args 1))

theorem eval_b2OfDeMorgan (F : Formula signature n) (x : BitString n) :
    (b2OfDeMorgan F).eval fullInterpretation x = F.eval interpretation x := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    cases op <;> simp [b2OfDeMorgan, b2Not, b2And, b2Or, eval_gate, interpretation, ih]

theorem leafSize_b2OfDeMorgan (F : Formula signature n) :
    (b2OfDeMorgan F).leafSize = F.leafSize := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    cases op <;> simp [b2OfDeMorgan, b2Not, b2And, b2Or, Fin.sum_univ_two, ih]

theorem depthWith_b2OfDeMorgan (F : Formula signature n) :
    (b2OfDeMorgan F).depthWith binaryB2Cost = F.depthWith binaryCost := by
  induction F with
  | input _ => rfl
  | gate op args ih =>
    cases op <;> simp [b2OfDeMorgan, b2Not, b2And, b2Or, depthWith_gate, Fin.univ_succ, ih]

theorem size_b2OfDeMorgan_le (F : Formula signature n) :
    (b2OfDeMorgan F).size ≤ 2 * F.size := by
  induction F with
  | input _ => exact Nat.le_mul_of_pos_left _ Nat.two_pos
  | gate op args ih =>
    cases op with
    | const _ => simp [b2OfDeMorgan]
    | not =>
      have := ih 0
      simp only [b2OfDeMorgan, b2Not, size_b2Gate, size_b2Const, size_gate, Fin.sum_univ_one]; omega
    | and | or =>
      have := ih 0
      have := ih 1
      simp only [b2OfDeMorgan, b2And, b2Or, size_b2Gate, size_gate, Fin.sum_univ_two]; omega

private def b2Idx0 (op : (Fin 2 → Bool) → Bool) :
    Fin ((fullSignature 2 Bool).Arity (FullOp.fn op)) := ⟨0, by simp [fullSignature]⟩

private def b2Idx1 (op : (Fin 2 → Bool) → Bool) :
    Fin ((fullSignature 2 Bool).Arity (FullOp.fn op)) := ⟨1, by simp [fullSignature]⟩

/-- Generic structural recursion over `B₂` formulas that collapses constant/unary gates before
applying `onBin` to genuinely two-variable gates. -/
private def b2Elim {α : Type*} (onInput : Fin n → α) (onConst : Bool → α)
    (onPost : α → (Bool → Bool) → α)
    (onBin : ((Fin 2 → Bool) → Bool) → α → α → α) :
    Formula (fullSignature 2 Bool) n → α
  | .input i => onInput i
  | .gate (.con c) _ => onConst c
  | .gate (.fn op) args =>
    let A := b2Elim onInput onConst onPost onBin (args (b2Idx0 op))
    let B := b2Elim onInput onConst onPost onBin (args (b2Idx1 op))
    if op ![false, false] = op ![false, true] ∧ op ![true, false] = op ![true, true] then
      onPost A (fun a => op ![a, false])
    else if op ![false, false] = op ![true, false] ∧ op ![false, true] = op ![true, true] then
      onPost B (fun b => op ![false, b])
    else
      onBin op A B

/-- Compile any `B₂` formula into an equivalent De Morgan formula by Shannon expansion at genuinely
binary gates (adding at most `2` binary-gate levels per `B₂` binary gate, and `0` levels for
constants and unary gates). -/
def b2ToDeMorgan : Formula (fullSignature 2 Bool) n → Formula signature n :=
  b2Elim Formula.input Formula.const dmPostcomp fun op A B =>
    (A.and (dmPostcomp B (fun b => op ![true, b]))).or
      (A.not.and (dmPostcomp B (fun b => op ![false, b])))

private theorem eval_b2Elim {σ' : Signature} {I' : Interpretation σ' Bool}
    {onInput : Fin n → Formula σ' n} {onConst : Bool → Formula σ' n}
    {onPost : Formula σ' n → (Bool → Bool) → Formula σ' n}
    {onBin : ((Fin 2 → Bool) → Bool) → Formula σ' n → Formula σ' n → Formula σ' n}
    (hIn : ∀ i x, (onInput i).eval I' x = x i)
    (hCon : ∀ c x, (onConst c).eval I' x = c)
    (hPost : ∀ A u x, (onPost A u).eval I' x = u (A.eval I' x))
    (hBin : ∀ op A B x, (onBin op A B).eval I' x = op ![A.eval I' x, B.eval I' x])
    (F : Formula (fullSignature 2 Bool) n) (x : BitString n) :
    (b2Elim onInput onConst onPost onBin F).eval I' x = F.eval fullInterpretation x := by
  induction F with
  | input i => exact hIn i x
  | gate op args ih =>
    rcases op with op | c
    · dsimp only [b2Elim]
      refine Eq.trans (b := op ![(args (b2Idx0 op)).eval fullInterpretation x,
          (args (b2Idx1 op)).eval fullInterpretation x]) ?_
        (congrArg op (funext fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl))
      split_ifs with h1 h2
      rotate_right 1
      · rw [hBin, ih, ih]
      all_goals
        rw [hPost, ih]
        cases (args (b2Idx0 op)).eval fullInterpretation x <;>
          cases (args (b2Idx1 op)).eval fullInterpretation x <;> first | simp [h1] | simp [h2]
    · exact hCon c x

private theorem measure_b2Elim_le {α : Type*} {μ : α → ℕ} {bound : ℕ → ℕ}
    (hmono : Monotone bound)
    {onInput : Fin n → α} {onConst : Bool → α}
    {onPost : α → (Bool → Bool) → α}
    {onBin : ((Fin 2 → Bool) → Bool) → α → α → α}
    (hIn : ∀ i, μ (onInput i) ≤ bound 0)
    (hCon : ∀ c, μ (onConst c) ≤ bound 0)
    (hPost : ∀ A u, μ (onPost A u) ≤ μ A)
    (hBin : ∀ op A B d, μ A ≤ bound d → μ B ≤ bound d → μ (onBin op A B) ≤ bound (d + 1))
    (F : Formula (fullSignature 2 Bool) n) :
    μ (b2Elim onInput onConst onPost onBin F) ≤ bound (F.depthWith binaryB2Cost) := by
  induction F with
  | input i => simpa [b2Elim] using hIn i
  | gate op args ih =>
    rcases op with op | c
    · dsimp only [b2Elim]
      have hle j := le_sup (f := fun j => (args j).depthWith binaryB2Cost) (mem_univ j)
      rw [show (Formula.gate (FullOp.fn op) args).depthWith binaryB2Cost =
        (univ.sup fun j => (args j).depthWith binaryB2Cost) + binaryB2Cost (FullOp.fn op) from
        depthWith_gate binaryB2Cost (FullOp.fn op : (fullSignature 2 Bool).Op) args]
      split_ifs with h1 h2
      rotate_right 1
      · rw [show binaryB2Cost (FullOp.fn op) = 1 by simp [binaryB2Cost, h1, h2]]
        exact hBin op _ _ _ ((ih _).trans (hmono (hle _))) ((ih _).trans (hmono (hle _)))
      all_goals
        exact (hPost _ _).trans <| (ih _).trans <| hmono ((hle _).trans (Nat.le_add_right _ _))
    · exact (hCon c).trans (hmono (Nat.zero_le _))

theorem eval_b2ToDeMorgan (F : Formula (fullSignature 2 Bool) n) (x : BitString n) :
    (b2ToDeMorgan F).eval interpretation x = F.eval fullInterpretation x :=
  eval_b2Elim (fun _ _ => rfl) (fun _ _ => rfl) eval_dmPostcomp
    (fun op A B x => by
      simp only [eval_or, eval_and, eval_not, eval_dmPostcomp]
      cases A.eval interpretation x <;> simp) F x

/-- Compiling `B₂` to De Morgan multiplies binary-gate depth by at most `2`. -/
theorem depthWith_b2ToDeMorgan_le (F : Formula (fullSignature 2 Bool) n) :
    (b2ToDeMorgan F).depthWith binaryCost ≤ 2 * F.depthWith binaryB2Cost :=
  measure_b2Elim_le (μ := fun G : Formula signature n => G.depthWith binaryCost)
    (bound := fun d => 2 * d) (fun _ _ h => Nat.mul_le_mul_left 2 h)
    (fun _ => by simp) (fun _ => by simp) depthWith_dmPostcomp_le
    (fun op A B d hA hB => by
      have hp1 := depthWith_dmPostcomp_le B (fun b => op ![true, b])
      have hp0 := depthWith_dmPostcomp_le B (fun b => op ![false, b])
      simp only [depthWith_or, depthWith_and, depthWith_not, binaryCost_or, binaryCost_and,
        binaryCost_not]
      omega) F

/-! ### Section 2: `B₂` formula depth, leaf size, and Spira's theorem over `B₂` -/

/-- Every Boolean function has a `B₂` formula. -/
theorem exists_b2Formula_computes (f : BooleanFunction n) :
    ∃ F : Formula (fullSignature 2 Bool) n, F.Computes fullInterpretation f := by
  obtain ⟨F, hF⟩ := Formula.exists_computes f
  exact ⟨b2OfDeMorgan F, fun x => (eval_b2OfDeMorgan F x).trans (hF x)⟩

/-- Least `SemiCircuit.binaryB2Cost`-weighted depth of a `B₂` formula computing `f` (constants and
unary operations free, genuinely two-variable `B₂` gates cost `1`). -/
noncomputable def b2FormulaDepth (f : BooleanFunction n) : ℕ :=
  (Formula.minDepthWith fullInterpretation binaryB2Cost f).toNat

@[simp] theorem natCast_b2FormulaDepth (f : BooleanFunction n) :
    (b2FormulaDepth f : ℕ∞) = Formula.minDepthWith fullInterpretation binaryB2Cost f :=
  ENat.natCast_toNat (Formula.minDepthWith_ne_top_iff.2 (exists_b2Formula_computes f))

theorem b2FormulaDepth_le {f : BooleanFunction n} {F : Formula (fullSignature 2 Bool) n}
    (hF : F.Computes fullInterpretation f) :
    b2FormulaDepth f ≤ F.depthWith binaryB2Cost := by
  exact_mod_cast (natCast_b2FormulaDepth f).trans_le (Formula.minDepthWith_le hF)

theorem exists_computes_b2_depthWith_eq (f : BooleanFunction n) :
    ∃ F : Formula (fullSignature 2 Bool) n,
      F.Computes fullInterpretation f ∧ F.depthWith binaryB2Cost = b2FormulaDepth f := by
  obtain ⟨F, hF, hd⟩ := Formula.exists_depthWith_eq_minDepthWith (cost := binaryB2Cost)
    (exists_b2Formula_computes f)
  exact ⟨F, hF, by exact_mod_cast hd.trans (natCast_b2FormulaDepth f).symm⟩

/-- Least leaf size of a `B₂` formula computing `f`, extracted from the canonical `ℕ∞` infimum
`Formula.minLeafSize` (which is finite by `exists_b2Formula_computes`). -/
noncomputable def b2FormulaSize (f : BooleanFunction n) : ℕ :=
  (Formula.minLeafSize (fullInterpretation (k := 2)) f).toNat

/-- Casting `b2FormulaSize f` to `ℕ∞` recovers `Formula.minLeafSize fullInterpretation f`. -/
@[simp, scoped grind =]
theorem natCast_b2FormulaSize (f : BooleanFunction n) :
    (b2FormulaSize f : ℕ∞) = Formula.minLeafSize (fullInterpretation (k := 2)) f :=
  Formula.natCast_toNat_minLeafSize (exists_b2Formula_computes f)

theorem b2FormulaSize_le {f : BooleanFunction n} {F : Formula (fullSignature 2 Bool) n}
    (hF : F.Computes fullInterpretation f) :
    b2FormulaSize f ≤ F.leafSize :=
  Formula.toNat_minLeafSize_le hF

theorem exists_computes_b2_leafSize_eq (f : BooleanFunction n) :
    ∃ F : Formula (fullSignature 2 Bool) n,
      F.Computes fullInterpretation f ∧ F.leafSize = b2FormulaSize f :=
  Formula.exists_leafSize_eq_toNat_minLeafSize (exists_b2Formula_computes f)

theorem le_b2FormulaSize_iff {f : BooleanFunction n} {k : ℕ} :
    k ≤ b2FormulaSize f ↔
      ∀ F : Formula (fullSignature 2 Bool) n, F.Computes fullInterpretation f → k ≤ F.leafSize :=
  Formula.le_toNat_minLeafSize_iff (exists_b2Formula_computes f)

/-- `B₂` formula depth is at most De Morgan formula depth. -/
theorem b2FormulaDepth_le_formulaDepth (f : BooleanFunction n) :
    b2FormulaDepth f ≤ formulaDepth f := by
  obtain ⟨F, hF, hd⟩ := exists_computes_depthWith_eq_formulaDepth f
  exact (b2FormulaDepth_le fun x => (eval_b2OfDeMorgan F x).trans (hF x)).trans_eq
    ((depthWith_b2OfDeMorgan F).trans hd)

/-- De Morgan formula depth is at most twice `B₂` formula depth. -/
theorem formulaDepth_le_two_mul_b2FormulaDepth (f : BooleanFunction n) :
    formulaDepth f ≤ 2 * b2FormulaDepth f := by
  obtain ⟨F, hF, hd⟩ := exists_computes_b2_depthWith_eq f
  exact (formulaDepth_le fun x => (eval_b2ToDeMorgan F x).trans (hF x)).trans
    ((depthWith_b2ToDeMorgan_le F).trans_eq (congrArg (2 * ·) hd))

/-- `B₂` formula leaf size is at most De Morgan formula leaf size. -/
theorem b2FormulaSize_le_formulaSize (f : BooleanFunction n) :
    b2FormulaSize f ≤ formulaSize f := by
  obtain ⟨F, hF, hL⟩ := exists_computes_leafSize_eq f
  exact (b2FormulaSize_le fun x => (eval_b2OfDeMorgan F x).trans (hF x)).trans_eq
    ((leafSize_b2OfDeMorgan F).trans hL)

/-- Prune dead arguments of constant/unary `B₂` gates so `leafSize ≤ 2 ^ depthWith binaryB2Cost`. -/
private def pruneB2 : Formula (fullSignature 2 Bool) n → Formula (fullSignature 2 Bool) n :=
  b2Elim Formula.input b2Const b2Postcomp b2Gate

private theorem eval_pruneB2 (F : Formula (fullSignature 2 Bool) n) (x : BitString n) :
    (pruneB2 F).eval fullInterpretation x = F.eval fullInterpretation x :=
  eval_b2Elim (fun _ _ => rfl) (fun _ _ => rfl) eval_b2Postcomp eval_b2Gate F x

private theorem leafSize_pruneB2_le_two_pow_depthWith (F : Formula (fullSignature 2 Bool) n) :
    (pruneB2 F).leafSize ≤ 2 ^ (F.depthWith binaryB2Cost) :=
  measure_b2Elim_le (μ := Formula.leafSize) (bound := (2 ^ ·))
    (fun _ _ h => Nat.pow_le_pow_right (by decide) h) (fun _ => by simp)
    (fun _ => by simp) leafSize_b2Postcomp_le
    (fun _ _ _ _ hA hB => by simp only [leafSize_b2Gate, pow_succ, mul_two]; omega) F

/-- Every Boolean function has a `B₂` formula with at most `2 ^ (b2FormulaDepth f)` leaves. -/
theorem b2FormulaSize_le_two_pow_b2FormulaDepth (f : BooleanFunction n) :
    b2FormulaSize f ≤ 2 ^ b2FormulaDepth f := by
  obtain ⟨F, hF, hd⟩ := exists_computes_b2_depthWith_eq f
  exact (b2FormulaSize_le fun x => (eval_pruneB2 F x).trans (hF x)).trans
    (hd ▸ leafSize_pruneB2_le_two_pow_depthWith F)

/-- Base case of Spira's theorem over `B₂`: a formula with at most one leaf has an equivalent
`B₂` formula of binary-gate depth `0`. -/
private theorem exists_b2_depthWith_eq_zero (F : Formula (fullSignature 2 Bool) n)
    (hF : F.leafSize ≤ 1) :
    ∃ G : Formula (fullSignature 2 Bool) n,
      (∀ x, G.eval fullInterpretation x = F.eval fullInterpretation x) ∧
      G.depthWith binaryB2Cost = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hF with h₀ | h₁
  · exact ⟨b2Const (F.eval fullInterpretation fun _ => false),
      fun x => (eval_b2Const _ _).trans (eval_eq_of_leafSize_eq_zero h₀ fullInterpretation _ x),
      depthWith_b2Const _⟩
  obtain ⟨i, hi⟩ := exists_dependsOn_eval_of_leafSize_eq_one h₁ fullInterpretation
  exact ⟨b2Postcomp (.input i) fun v => F.eval fullInterpretation fun _ => v,
    fun x => (eval_b2Postcomp _ _ x).trans <| hi fun j hj => by
      rw [Set.mem_singleton_iff.1 hj, eval_input],
    Nat.le_zero.1 (depthWith_b2Postcomp_le _ _)⟩

/-- **Spira's theorem over the full binary basis `B₂`**: every `B₂` formula with `L` leaves has an
equivalent `B₂` formula of binary-gate depth at most `4 * Nat.clog 2 L` [Spira1971]. -/
theorem exists_b2Formula_depthWith_le_four_mul_clog (F : Formula (fullSignature 2 Bool) n) :
    ∃ G : Formula (fullSignature 2 Bool) n,
      (∀ x, G.eval fullInterpretation x = F.eval fullInterpretation x) ∧
      G.depthWith binaryB2Cost ≤ 4 * Nat.clog 2 F.leafSize := by
  refine (split_induction (p := fun k F => ∃ G : Formula (fullSignature 2 Bool) n,
      (∀ x, G.eval fullInterpretation x = F.eval fullInterpretation x) ∧
      G.depthWith binaryB2Cost ≤ 2 * k)
    (fun op => by cases op <;> simp [fullSignature])
    (fun _ F hF => (exists_b2_depthWith_eq_zero F hF).imp fun _ ⟨hG, hd⟩ => ⟨hG, by omega⟩)
    (fun k G C ⟨G', hG', hGd⟩ hC => ?_) F).imp fun _ ⟨hG, hd⟩ => ⟨hG, by omega⟩
  obtain ⟨C₁, hC₁, hC₁d⟩ := hC (b2Const true) (leafSize_b2Const _)
  obtain ⟨C₀, hC₀, hC₀d⟩ := hC (b2Const false) (leafSize_b2Const _)
  refine ⟨b2Or (b2And G' C₁) (b2Gate (fun v => !v 0 && v 1) G' C₀), fun x => ?_, ?_⟩
  · cases hG : G.eval fullInterpretation x <;>
      simp [b2Or, b2And, hG', hC₁, hC₀, eval_substLast, hG]
  · simp only [b2Or, b2And, depthWith_b2Gate, binaryB2Cost_or, binaryB2Cost_and,
      show binaryB2Cost (.fn fun v : Fin 2 → Bool => !v 0 && v 1) = 1 by decide]
    omega

/-- The `B₂` formula depth of a function is at most `4 * ⌈log₂ L_{B₂}(f)⌉`. -/
theorem b2FormulaDepth_le_four_mul_clog_b2FormulaSize (f : BooleanFunction n) :
    b2FormulaDepth f ≤ 4 * Nat.clog 2 (b2FormulaSize f) := by
  obtain ⟨F, hF, hL⟩ := exists_computes_b2_leafSize_eq f
  obtain ⟨G, hG, hd⟩ := exists_b2Formula_depthWith_le_four_mul_clog F
  exact (b2FormulaDepth_le fun x => (hG x).trans (hF x)).trans (hL ▸ hd)

/-- **Polynomial De Morgan simulation of `B₂` formulas**: balancing over `B₂` before translating to
De Morgan avoids exponential `XOR` duplication and yields
`formulaSize f ≤ 2 ^ (8 * Nat.clog 2 (b2FormulaSize f))`. -/
theorem formulaSize_le_two_pow_eight_mul_clog_b2 (f : BooleanFunction n) :
    formulaSize f ≤ 2 ^ (8 * Nat.clog 2 (b2FormulaSize f)) :=
  (formulaSize_le_two_pow_formulaDepth f).trans <| Nat.pow_le_pow_right (by decide) <|
    (formulaDepth_le_two_mul_b2FormulaDepth f).trans <|
      (Nat.mul_le_mul_left 2 (b2FormulaDepth_le_four_mul_clog_b2FormulaSize f)).trans_eq
        (Nat.mul_assoc 2 4 _).symm

/-! ### Section 3: Full binary basis class invariance (`FormulaPolyB2 = FormulaPoly = NC 1`) -/

/-- Languages whose `n`-bit slices have `B₂` formulas of polynomially bounded leaf size. -/
@[expose] def FormulaPolyB2 : Set (Language Bool) :=
  {L | PolynomiallyBounded fun n => b2FormulaSize (L.slice n)}

/-- **Basis invariance of polynomial-size formulas**: full binary basis `B₂` and De Morgan formulas
define the exact same complexity class (`FormulaPolyB2 = FormulaPoly`). -/
theorem FormulaPolyB2_eq_FormulaPoly : FormulaPolyB2 = FormulaPoly := by
  refine Set.ext fun L =>
    ⟨fun hL => ?_, fun hL => hL.mono_of_le fun _ => b2FormulaSize_le_formulaSize _⟩
  obtain ⟨a, ha⟩ := hL.exists_clog_le_mul_log
  refine (polynomiallyBounded_two_pow_mul_log (8 * a)).mono_of_le fun n =>
    (formulaSize_le_two_pow_eight_mul_clog_b2 _).trans ?_
  dsimp only
  rw [mul_assoc]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 8 (ha n))

/-- **Full binary basis characterization of `NC 1`**: `FormulaPolyB2 = NC 1`. -/
theorem FormulaPolyB2_eq_NC_one : FormulaPolyB2 = NC 1 :=
  FormulaPolyB2_eq_FormulaPoly.trans FormulaPoly_eq_NC_one

/-- Membership in `FormulaPolyB2` (and hence `NC 1`) is equally characterized by polynomial
operation-node count `Formula.size` over `B₂`. -/
theorem mem_FormulaPolyB2_iff_exists_formulas_size {L : Language Bool} :
    L ∈ FormulaPolyB2 ↔
      ∃ (F : ∀ n, Formula (fullSignature 2 Bool) n) (p : ℕ → ℕ), PolynomiallyBounded p ∧
        ∀ n, (F n).size ≤ p n ∧ (F n).Computes fullInterpretation (L.slice n) := by
  refine ⟨fun hL => ?_, fun ⟨F, p, hp, hF⟩ => (hp.add (.const 1)).mono_of_le fun n => ?_⟩
  · rw [FormulaPolyB2_eq_FormulaPoly, mem_FormulaPoly_iff_exists_formulas_size] at hL
    obtain ⟨F, p, hp, hF⟩ := hL
    exact ⟨fun n => b2OfDeMorgan (F n), fun n => 2 * p n, by fun_prop, fun n =>
      ⟨(size_b2OfDeMorgan_le _).trans (Nat.mul_le_mul_left 2 (hF n).1),
        fun x => (eval_b2OfDeMorgan _ x).trans ((hF n).2 x)⟩⟩
  · exact (b2FormulaSize_le (hF n).2).trans <|
      ((F n).leafSize_le (r := 2) (fun op => by cases op <;> simp [fullSignature])).trans
        (by simpa using Nat.add_le_add_right (hF n).1 1)

/-! ### Section 4: Exact `PARITY` separation (`n` vs. `n ^ 2` leaves, `k` vs. `2 * k` depth) -/

private def b2XorOp : (fullSignature 2 Bool).Op := FullOp.fn fun v => v 0 ^^ v 1

private theorem arity_b2XorOp : (fullSignature 2 Bool).Arity b2XorOp = 2 := rfl

/-- Balanced tree of `B₂` `XOR` gates computing `parity n` with `n` leaves and depth `⌈log₂ n⌉`. -/
private def b2ParityFormula (n : ℕ) : Formula (fullSignature 2 Bool) n :=
  Formula.balanced b2XorOp arity_b2XorOp (b2Const false) ((List.finRange n).map Formula.input)

private theorem eval_b2ParityFormula (n : ℕ) (x : BitString n) :
    (b2ParityFormula n).eval fullInterpretation x = parity n x := by
  have : Std.Associative (· ^^ ·) := ⟨Bool.xor_assoc⟩
  rw [b2ParityFormula, eval_balanced]
  change ((List.finRange n).map Formula.input).balancedFold
      (· ^^ ·) false (·.eval fullInterpretation x) = parity n x
  rw [List.balancedFold_eq_foldr, List.map_map, List.foldr_map, parity, parityOn_eq_sum,
    show (univ : Finset (Fin n)) = (List.finRange n).toFinset from Finset.ext fun _ => by simp,
    List.sum_toFinset x (List.nodup_finRange n), List.sum_eq_foldr, List.foldr_map]
  rfl

private theorem leafSize_b2ParityFormula (n : ℕ) : (b2ParityFormula n).leafSize = n := by
  cases n with
  | zero => simp [b2ParityFormula]
  | succ n => simp [b2ParityFormula, leafSize_balanced, Function.comp_def]

private theorem depthWith_b2ParityFormula_le (n : ℕ) :
    (b2ParityFormula n).depthWith binaryB2Cost ≤ Nat.clog 2 n := by
  simpa [b2ParityFormula, b2XorOp,
    show binaryB2Cost (.fn fun v : Fin 2 → Bool => v 0 ^^ v 1) = 1 by decide] using
    depthWith_balanced_le (cost := binaryB2Cost) (op := b2XorOp) (hop := arity_b2XorOp)
      (unit := (b2Const false : Formula (fullSignature 2 Bool) n))
      (l := (List.finRange n).map Formula.input) (d := 0)
      (List.forall_mem_map.2 fun _ _ => le_rfl) (fun _ => by simp)

/-- **Exact `B₂` leaf size of `parity n`**: `b2FormulaSize (parity n) = n`. -/
theorem b2FormulaSize_parity (n : ℕ) : b2FormulaSize (parity n) = n := by
  refine le_antisymm ((b2FormulaSize_le (eval_b2ParityFormula n)).trans_eq
    (leafSize_b2ParityFormula n)) (le_b2FormulaSize_iff.mpr fun F hF => ?_)
  have hpos (i : Fin n) : 1 ≤ F.leafSizeIn {i} := Nat.pos_of_ne_zero fun h0 =>
    not_dependsOn_parityOn (mem_univ i) false <|
      Finset.coe_singleton i ▸ (funext fun x => (hF x).trans (Bool.false_xor _).symm) ▸
        Formula.dependsOn_eval_of_leafSizeIn_eq_zero h0 fullInterpretation
  calc n = ∑ _ : Fin n, 1 := by simp
    _ ≤ ∑ i : Fin n, F.leafSizeIn {i} := Finset.sum_le_sum fun i _ => hpos i
    _ = F.leafSize := by rw [Formula.sum_leafSizeIn_singleton, Formula.leafSizeIn_univ]

/-- `B₂` formula depth of `parity n` is at most `⌈log₂ n⌉`. -/
theorem b2FormulaDepth_parity_le_clog (n : ℕ) : b2FormulaDepth (parity n) ≤ Nat.clog 2 n :=
  (b2FormulaDepth_le (eval_b2ParityFormula n)).trans (depthWith_b2ParityFormula_le n)

/-- **Exact `B₂` formula depth of `parity (2 ^ k)`**: equals `k` (half the De Morgan depth
`2 * k`). -/
theorem b2FormulaDepth_parity_two_pow (k : ℕ) : b2FormulaDepth (parity (2 ^ k)) = k :=
  le_antisymm ((b2FormulaDepth_parity_le_clog (2 ^ k)).trans_eq (Nat.clog_pow 2 k one_lt_two)) <|
    (Nat.pow_le_pow_iff_right one_lt_two).mp <|
      (b2FormulaSize_parity (2 ^ k)).symm.trans_le (b2FormulaSize_le_two_pow_b2FormulaDepth _)

/-- **Quadratic leaf-size separation between `B₂` and De Morgan**:
`(b2FormulaSize (parity n)) ^ 2 ≤ formulaSize (parity n)`. -/
theorem sq_b2FormulaSize_parity_le_formulaSize (n : ℕ) :
    (b2FormulaSize (parity n)) ^ 2 ≤ formulaSize (parity n) := by
  rw [b2FormulaSize_parity]
  exact le_formulaSize_iff.mpr fun _ => sq_le_leafSize_of_computes_parity

end Cslib.Circuits.Boolean
