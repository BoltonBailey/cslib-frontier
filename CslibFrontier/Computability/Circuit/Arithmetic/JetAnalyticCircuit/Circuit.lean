/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Arithmetic.JetAnalyticCircuit.AnalyticJets
import CslibFrontier.Tactic.TotalDegree

/-!
# Origin-Regular Division and Analytic Oracle Circuits

This module defines `JetAnalyticGate` and `JetAnalyticCircuit` — topologically ordered unlayered
arithmetic DAGs with constants, variables, affine sums, scaled products, origin-regular divisions,
and analytic jet oracles (`exp`, `log1p`, `pow1p`) — together with:

* Generic bottom-up DAG folding (`JetAnalyticCircuit.foldPrefix`, `JetAnalyticCircuit.foldNode`),
  size, depth, gate counts, and truncated jet semantics (`evalJetNode`, `evalJet`).
* Origin well-formedness (`JetAnalyticCircuit.IsOriginWellFormed`) and its independence from the
  truncation degree (`JetAnalyticCircuit.isOriginWellFormed_iff_of_degree`).
* Truncation monotonicity (`JetAnalyticCircuit.evalJetNode_trunc_mono`,
  `JetAnalyticCircuit.evalJet_trunc_mono`) and equivariance under field homomorphisms (`mapRing`)
  and variable renamings (`renameVars`).
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

universe u v w

/-! ## Gates -/

/-- A gate of an origin-regular division and analytic-oracle arithmetic circuit at node index
`idx`, reading only strictly earlier nodes `Fin idx`. -/
inductive JetAnalyticGate (K : Type u) (σ : Type v) (idx : ℕ) : Type max u v
  /-- A field constant `c`. -/
  | const (c : K)
  /-- An input variable `x`. -/
  | var (x : σ)
  /-- An affine linear combination `constTerm + ∑ (w, c) ∈ wires, c • val(w)`. -/
  | sum (constTerm : K) (wires : List (Fin idx × K))
  /-- A scaled product `scale • ∏ w ∈ wires, val(w)`. -/
  | prod (scale : K) (wires : List (Fin idx))
  /-- Origin-regular division `num / den`. -/
  | regDiv (num den : Fin idx)
  /-- Analytic exponential oracle `exp(arg)`. -/
  | exp (arg : Fin idx)
  /-- Analytic logarithm oracle `log(1 + arg)`. -/
  | log1p (arg : Fin idx)
  /-- Analytic power oracle `(1 + arg)^γ`. -/
  | pow1p (γ : K) (arg : Fin idx)

namespace JetAnalyticGate

variable {K : Type u} {L : Type w} {σ : Type v} {τ : Type*} {idx : ℕ}

/-- Binary addition gate `a + b` encoded as an affine sum gate. -/
def add [Zero K] [One K] (a b : Fin idx) : JetAnalyticGate K σ idx :=
  .sum 0 [(a, 1), (b, 1)]

/-- Binary multiplication gate `a * b` encoded as a scaled product gate. -/
def mul [One K] (a b : Fin idx) : JetAnalyticGate K σ idx :=
  .prod 1 [a, b]

/-- Specification of `JetAnalyticGate.add`. -/
theorem add_eq [Zero K] [One K] (a b : Fin idx) :
    (add a b : JetAnalyticGate K σ idx) = .sum 0 [(a, 1), (b, 1)] := by rfl

/-- Specification of `JetAnalyticGate.mul`. -/
theorem mul_eq [One K] (a b : Fin idx) :
    (mul a b : JetAnalyticGate K σ idx) = .prod 1 [a, b] := by rfl

/-- Indicator for origin-regular division gates. -/
def isRegDiv : JetAnalyticGate K σ idx → Bool
  | .regDiv _ _ => true
  | _ => false

/-- Indicator for analytic oracle gates (`exp`, `log1p`, `pow1p`). -/
def isAnalyticOracle : JetAnalyticGate K σ idx → Bool
  | .exp _ | .log1p _ | .pow1p _ _ => true
  | _ => false

@[simp] theorem isRegDiv_const (c : K) :
    (const c : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_var (x : σ) :
    (var x : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_sum (c : K) (w : List (Fin idx × K)) :
    (sum c w : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_prod (c : K) (w : List (Fin idx)) :
    (prod c w : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_regDiv (a b : Fin idx) :
    (regDiv a b : JetAnalyticGate K σ idx).isRegDiv = true := by rfl
@[simp] theorem isRegDiv_exp (a : Fin idx) :
    (exp a : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_log1p (a : Fin idx) :
    (log1p a : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_pow1p (γ : K) (a : Fin idx) :
    (pow1p γ a : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_add [Zero K] [One K] (a b : Fin idx) :
    (add a b : JetAnalyticGate K σ idx).isRegDiv = false := by rfl
@[simp] theorem isRegDiv_mul [One K] (a b : Fin idx) :
    (mul a b : JetAnalyticGate K σ idx).isRegDiv = false := by rfl

@[simp] theorem isAnalyticOracle_const (c : K) :
    (const c : JetAnalyticGate K σ idx).isAnalyticOracle = false := by rfl
@[simp] theorem isAnalyticOracle_var (x : σ) :
    (var x : JetAnalyticGate K σ idx).isAnalyticOracle = false := by rfl
@[simp] theorem isAnalyticOracle_sum (c : K) (w : List (Fin idx × K)) :
    (sum c w : JetAnalyticGate K σ idx).isAnalyticOracle = false := by rfl
@[simp] theorem isAnalyticOracle_prod (c : K) (w : List (Fin idx)) :
    (prod c w : JetAnalyticGate K σ idx).isAnalyticOracle = false := by rfl
@[simp] theorem isAnalyticOracle_regDiv (a b : Fin idx) :
    (regDiv a b : JetAnalyticGate K σ idx).isAnalyticOracle = false := by rfl
@[simp] theorem isAnalyticOracle_exp (a : Fin idx) :
    (exp a : JetAnalyticGate K σ idx).isAnalyticOracle = true := by rfl
@[simp] theorem isAnalyticOracle_log1p (a : Fin idx) :
    (log1p a : JetAnalyticGate K σ idx).isAnalyticOracle = true := by rfl
@[simp] theorem isAnalyticOracle_pow1p (γ : K) (a : Fin idx) :
    (pow1p γ a : JetAnalyticGate K σ idx).isAnalyticOracle = true := by rfl
@[simp] theorem isAnalyticOracle_add [Zero K] [One K] (a b : Fin idx) :
    (add a b : JetAnalyticGate K σ idx).isAnalyticOracle = false := by rfl
@[simp] theorem isAnalyticOracle_mul [One K] (a b : Fin idx) :
    (mul a b : JetAnalyticGate K σ idx).isAnalyticOracle = false := by rfl

/-- Map all scalar coefficients in a gate along a ring homomorphism `φ : K →+* L`. -/
def mapRing [Semiring K] [Semiring L] (φ : K →+* L) :
    JetAnalyticGate K σ idx → JetAnalyticGate L σ idx
  | .const c => .const (φ c)
  | .var x => .var x
  | .sum c wires => .sum (φ c) (wires.map fun p => (p.1, φ p.2))
  | .prod s wires => .prod (φ s) wires
  | .regDiv num den => .regDiv num den
  | .exp arg => .exp arg
  | .log1p arg => .log1p arg
  | .pow1p γ arg => .pow1p (φ γ) arg

/-- Rename variables in a gate along `f : σ → τ`. -/
def renameVars (f : σ → τ) : JetAnalyticGate K σ idx → JetAnalyticGate K τ idx
  | .const c => .const c
  | .var x => .var (f x)
  | .sum c wires => .sum c wires
  | .prod s wires => .prod s wires
  | .regDiv num den => .regDiv num den
  | .exp arg => .exp arg
  | .log1p arg => .log1p arg
  | .pow1p γ arg => .pow1p γ arg

@[simp] theorem isRegDiv_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (g : JetAnalyticGate K σ idx) : (g.mapRing φ).isRegDiv = g.isRegDiv := by cases g <;> rfl

@[simp] theorem isAnalyticOracle_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (g : JetAnalyticGate K σ idx) :
    (g.mapRing φ).isAnalyticOracle = g.isAnalyticOracle := by cases g <;> rfl

@[simp] theorem isRegDiv_renameVars (f : σ → τ) (g : JetAnalyticGate K σ idx) :
    (g.renameVars f).isRegDiv = g.isRegDiv := by cases g <;> rfl

@[simp] theorem isAnalyticOracle_renameVars (f : σ → τ) (g : JetAnalyticGate K σ idx) :
    (g.renameVars f).isAnalyticOracle = g.isAnalyticOracle := by cases g <;> rfl

/-- Evaluate one `JetAnalyticGate` at truncation degree `D` given values of earlier nodes. -/
noncomputable def evalJet [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K) :
    JetAnalyticGate K σ idx → MvPolynomial σ K
  | .const c => C c
  | .var x => truncateTotalDegree D (X x)
  | .sum c wires => C c + (wires.map fun p => p.2 • env p.1).sum
  | .prod s wires => truncateTotalDegree D (C s * (wires.map env).prod)
  | .regDiv num den => mulTrunc D (env num) (invTrunc D (env den))
  | .exp arg => expTrunc D (env arg)
  | .log1p arg => logOneAddTrunc D (env arg)
  | .pow1p γ arg => powOneAddTrunc D γ (env arg)

@[simp] theorem evalJet_const [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K) (c : K) :
    (const c).evalJet D env = C c := by rfl
@[simp] theorem evalJet_var [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K) (x : σ) :
    (var x).evalJet D env = truncateTotalDegree D (X x) := by rfl
@[simp] theorem evalJet_sum [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K)
    (c : K) (wires : List (Fin idx × K)) :
    (sum c wires).evalJet D env = C c + (wires.map fun p => p.2 • env p.1).sum := by rfl
@[simp] theorem evalJet_prod [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K)
    (s : K) (wires : List (Fin idx)) :
    (prod s wires).evalJet D env = truncateTotalDegree D (C s * (wires.map env).prod) := by rfl
@[simp] theorem evalJet_regDiv [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K)
    (num den : Fin idx) :
    (regDiv num den).evalJet D env = mulTrunc D (env num) (invTrunc D (env den)) := by rfl
@[simp] theorem evalJet_exp [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K) (arg : Fin idx) :
    (exp arg).evalJet D env = expTrunc D (env arg) := by rfl
@[simp] theorem evalJet_log1p [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K)
    (arg : Fin idx) :
    (log1p arg).evalJet D env = logOneAddTrunc D (env arg) := by rfl
@[simp] theorem evalJet_pow1p [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K)
    (γ : K) (arg : Fin idx) :
    (pow1p γ arg).evalJet D env = powOneAddTrunc D γ (env arg) := by rfl
@[simp] theorem evalJet_add [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K)
    (a b : Fin idx) :
    (add a b).evalJet D env = env a + env b := by simp [add_eq]
@[simp] theorem evalJet_mul [Field K] (D : ℕ) (env : Fin idx → MvPolynomial σ K)
    (a b : Fin idx) :
    (mul a b).evalJet D env = mulTrunc D (env a) (env b) := by simp [mul_eq, mulTrunc_def]

/-- Depth contribution of one `JetAnalyticGate` given depths of earlier nodes. -/
def depthStep (env : Fin idx → ℕ) : JetAnalyticGate K σ idx → ℕ
  | .const _ | .var _ => 0
  | .sum _ wires => wires.foldl (fun acc p => max acc (env p.1 + 1)) 0
  | .prod _ wires => wires.foldl (fun acc w => max acc (env w + 1)) 0
  | .regDiv num den => max (env num) (env den) + 1
  | .exp arg | .log1p arg | .pow1p _ arg => env arg + 1

@[simp] theorem depthStep_const (env : Fin idx → ℕ) (c : K) :
    (const c : JetAnalyticGate K σ idx).depthStep env = 0 := by rfl
@[simp] theorem depthStep_var (env : Fin idx → ℕ) (x : σ) :
    (var x : JetAnalyticGate K σ idx).depthStep env = 0 := by rfl
@[simp] theorem depthStep_sum (env : Fin idx → ℕ) (c : K) (wires : List (Fin idx × K)) :
    (sum c wires : JetAnalyticGate K σ idx).depthStep env =
      wires.foldl (fun acc p => max acc (env p.1 + 1)) 0 := by rfl
@[simp] theorem depthStep_prod (env : Fin idx → ℕ) (s : K) (wires : List (Fin idx)) :
    (prod s wires : JetAnalyticGate K σ idx).depthStep env =
      wires.foldl (fun acc w => max acc (env w + 1)) 0 := by rfl
@[simp] theorem depthStep_regDiv (env : Fin idx → ℕ) (num den : Fin idx) :
    (regDiv num den : JetAnalyticGate K σ idx).depthStep env =
      max (env num) (env den) + 1 := by rfl
@[simp] theorem depthStep_exp (env : Fin idx → ℕ) (arg : Fin idx) :
    (exp arg : JetAnalyticGate K σ idx).depthStep env = env arg + 1 := by rfl
@[simp] theorem depthStep_log1p (env : Fin idx → ℕ) (arg : Fin idx) :
    (log1p arg : JetAnalyticGate K σ idx).depthStep env = env arg + 1 := by rfl
@[simp] theorem depthStep_pow1p (env : Fin idx → ℕ) (γ : K) (arg : Fin idx) :
    (pow1p γ arg : JetAnalyticGate K σ idx).depthStep env = env arg + 1 := by rfl

@[simp] theorem depthStep_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (env : Fin idx → ℕ) (g : JetAnalyticGate K σ idx) :
    (g.mapRing φ).depthStep env = g.depthStep env := by
  cases g with
  | sum c wires => simp only [mapRing, depthStep, List.foldl_map]
  | _ => rfl

@[simp] theorem depthStep_renameVars (f : σ → τ) (env : Fin idx → ℕ)
    (g : JetAnalyticGate K σ idx) :
    (g.renameVars f).depthStep env = g.depthStep env := by cases g <;> rfl

/-- Analytic-oracle vanishing-constant condition on a single gate. -/
private def OracleArgsZero [Field K] (env : Fin idx → MvPolynomial σ K) :
    JetAnalyticGate K σ idx → Prop
  | .exp arg | .log1p arg | .pow1p _ arg => HasZeroConst (env arg)
  | _ => True

private theorem OracleArgsZero.of_constantCoeff_eq [Field K]
    {e₁ e₂ : Fin idx → MvPolynomial σ K} {g : JetAnalyticGate K σ idx}
    (he : ∀ j, constantCoeff (e₁ j) = constantCoeff (e₂ j))
    (hg : g.OracleArgsZero e₂) : g.OracleArgsZero e₁ := by
  cases g <;> simp_all [OracleArgsZero, hasZeroConst_iff]

/-- Constant-term (degree-`0`) evaluation of a gate given constant terms of earlier nodes. -/
private def evalConst [Field K] (env : Fin idx → K) : JetAnalyticGate K σ idx → K
  | .const c => c
  | .var _ => 0
  | .sum c wires => c + (wires.map fun p => p.2 * env p.1).sum
  | .prod s wires => s * (wires.map env).prod
  | .regDiv num den => env num * (env den)⁻¹
  | .exp _ | .pow1p _ _ => 1
  | .log1p _ => 0

private theorem constantCoeff_evalJet_eq_evalConst [Field K] (D : ℕ)
    (env : Fin idx → MvPolynomial σ K) (g : JetAnalyticGate K σ idx)
    (hg : g.OracleArgsZero env) :
    constantCoeff (g.evalJet D env) = g.evalConst (constantCoeff ∘ env) := by
  cases g with
  | const c => simp [evalConst]
  | var x => simp [evalConst]
  | sum c wires =>
    simp [evalConst, map_list_sum, List.map_map, smul_eq_C_mul, Function.comp_def]
  | prod s wires =>
    simp [evalConst, map_list_prod, List.map_map, Function.comp_def]
  | regDiv num den => simp [evalConst]
  | exp arg => exact constantCoeff_expTrunc D hg
  | log1p arg => exact (hasZeroConst_iff _).mp (hasZeroConst_logOneAddTrunc D hg)
  | pow1p γ arg => exact constantCoeff_powOneAddTrunc D γ hg

private theorem truncateTotalDegree_list_sum [CommSemiring K] (D : ℕ)
    (ps : List (MvPolynomial σ K)) :
    truncateTotalDegree D ps.sum = (ps.map (truncateTotalDegree D)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [truncateTotalDegree_add, ih]

private theorem truncateTotalDegree_evalJet [Field K] {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    (env : Fin idx → MvPolynomial σ K) (g : JetAnalyticGate K σ idx)
    (hg : g.OracleArgsZero env) :
    truncateTotalDegree D₁ (g.evalJet D₂ env) =
      g.evalJet D₁ (truncateTotalDegree D₁ ∘ env) := by
  cases g with
  | const c => exact truncateTotalDegree_C D₁ c
  | var x => exact truncateTotalDegree_truncateTotalDegree_of_le hD (X x)
  | sum c wires =>
    simp [truncateTotalDegree_add, truncateTotalDegree_C, truncateTotalDegree_list_sum,
      List.map_map, Function.comp_def, truncateTotalDegree_smul]
  | prod s wires =>
    rw [evalJet_prod, evalJet_prod, truncateTotalDegree_truncateTotalDegree_of_le hD,
      ← mulTrunc_def, ← mulTrunc_truncateTotalDegree_right, truncateTotalDegree_list_prod,
      List.map_map, mulTrunc_truncateTotalDegree_right, mulTrunc_def]
  | regDiv num den =>
    rw [evalJet_regDiv, evalJet_regDiv, truncateTotalDegree_mulTrunc_of_le hD,
      ← mulTrunc_truncateTotalDegree_right, truncateTotalDegree_invTrunc_of_le hD]
    simp
  | exp arg => simp [truncateTotalDegree_expTrunc_of_le hD hg]
  | log1p arg => simp [truncateTotalDegree_logOneAddTrunc_of_le hD hg]
  | pow1p γ arg => simp [truncateTotalDegree_powOneAddTrunc_of_le hD γ hg]

private theorem map_evalJet [Field K] [Field L] (φ : K →+* L) (D : ℕ)
    (env : Fin idx → MvPolynomial σ K) (g : JetAnalyticGate K σ idx) :
    map φ (g.evalJet D env) = (g.mapRing φ).evalJet D (map φ ∘ env) := by
  cases g <;>
    simp [mapRing, map_truncateTotalDegree, map_list_sum, map_list_prod, List.map_map,
      smul_eq_C_mul, Function.comp_def, map_mulTrunc, map_invTrunc, map_expTrunc,
      map_logOneAddTrunc, map_powOneAddTrunc]

private theorem rename_evalJet [Field K] (f : σ → τ) (D : ℕ)
    (env : Fin idx → MvPolynomial σ K) (g : JetAnalyticGate K σ idx) :
    rename f (g.evalJet D env) = (g.renameVars f).evalJet D (rename f ∘ env) := by
  cases g <;>
    simp [renameVars, rename_truncateTotalDegree, map_list_sum, map_list_prod, List.map_map,
      smul_eq_C_mul, Function.comp_def, rename_mulTrunc, rename_invTrunc, rename_expTrunc,
      rename_logOneAddTrunc, rename_powOneAddTrunc]

end JetAnalyticGate

/-! ## Circuits -/

/-- An unlayered arithmetic circuit with origin-regular division and analytic jet oracles.
Acyclicity is enforced structurally by indexing the gate at node `k` over `Fin k.val`. -/
structure JetAnalyticCircuit (K : Type u) (σ : Type v) : Type max u v where
  /-- Number of nodes in the circuit DAG. -/
  numNodes : ℕ
  /-- The gate at each topologically ordered node `k`. -/
  gates : ∀ k : Fin numNodes, JetAnalyticGate K σ k.val
  /-- The designated output node. -/
  output : Fin numNodes

namespace JetAnalyticCircuit

variable {K : Type u} {L : Type w} {σ : Type v} {τ : Type*}

/-- Generic bottom-up evaluation over the prefix `0, …, n - 1` of a `JetAnalyticCircuit`. -/
def foldPrefix {α : Type*} (C : JetAnalyticCircuit K σ)
    (step : ∀ {idx : ℕ}, (Fin idx → α) → JetAnalyticGate K σ idx → α) :
    (n : ℕ) → n ≤ C.numNodes → Fin n → α
  | 0, _, i => i.elim0
  | n + 1, hn, i =>
    let prev := foldPrefix C step n (Nat.le_of_succ_le hn)
    if h : i.val < n then prev ⟨i.val, h⟩
    else step prev (C.gates ⟨n, hn⟩)

/-- Evaluate a generic bottom-up fold at node `k` of `C`. -/
def foldNode {α : Type*} (C : JetAnalyticCircuit K σ)
    (step : ∀ {idx : ℕ}, (Fin idx → α) → JetAnalyticGate K σ idx → α)
    (k : Fin C.numNodes) : α :=
  foldPrefix C step C.numNodes le_rfl k

private theorem foldPrefix_eq_of_le {α : Type*} (C : JetAnalyticCircuit K σ)
    (step : ∀ {idx : ℕ}, (Fin idx → α) → JetAnalyticGate K σ idx → α)
    {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ C.numNodes) (i : Fin m) :
    foldPrefix C step n hn ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ =
      foldPrefix C step m (Nat.le_trans hmn hn) i := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact i.elim0
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · rfl
    · have hmn' : m ≤ n := Nat.lt_succ_iff.mp hlt
      simp only [foldPrefix, Nat.lt_of_lt_of_le i.isLt hmn', ↓reduceDIte]
      exact ih hmn' (Nat.le_of_succ_le hn)

/-- One-step unfolding equation for `foldNode`. -/
theorem foldNode_eq {α : Type*} (C : JetAnalyticCircuit K σ)
    (step : ∀ {idx : ℕ}, (Fin idx → α) → JetAnalyticGate K σ idx → α)
    (k : Fin C.numNodes) :
    C.foldNode step k =
      step (fun j : Fin k.val => C.foldNode step ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
        (C.gates k) := by
  have h1 := foldPrefix_eq_of_le C step (m := k.val + 1) (n := C.numNodes) k.isLt le_rfl
    ⟨k.val, Nat.lt_succ_self k.val⟩
  rw [foldNode, h1]
  simp only [foldPrefix, Nat.lt_irrefl, ↓reduceDIte]
  congr 1
  funext j
  exact (foldPrefix_eq_of_le C step (Nat.le_of_lt k.isLt) le_rfl j).symm

/-- Specification of `foldPrefix` at the full node count. -/
theorem foldPrefix_eq_foldNode {α : Type*} (C : JetAnalyticCircuit K σ)
    (step : ∀ {idx : ℕ}, (Fin idx → α) → JetAnalyticGate K σ idx → α)
    (k : Fin C.numNodes) :
    C.foldPrefix step C.numNodes le_rfl k = C.foldNode step k := by rfl

/-- Generic homomorphic simulation for `foldNode` across circuits with equal node counts. -/
private theorem foldNode_hom {K₁ K₂ σ₁ σ₂ α β : Type*}
    (C₁ : JetAnalyticCircuit K₁ σ₁) (C₂ : JetAnalyticCircuit K₂ σ₂)
    (hnum : C₁.numNodes = C₂.numNodes)
    (step₁ : ∀ {idx : ℕ}, (Fin idx → α) → JetAnalyticGate K₁ σ₁ idx → α)
    (step₂ : ∀ {idx : ℕ}, (Fin idx → β) → JetAnalyticGate K₂ σ₂ idx → β)
    (F : α → β)
    (hstep : ∀ k : Fin C₁.numNodes,
      F (step₁ (fun j : Fin k.val => C₁.foldNode step₁ ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
          (C₁.gates k)) =
        step₂ (F ∘ fun j : Fin k.val => C₁.foldNode step₁ ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩)
          (C₂.gates (Fin.cast hnum k)))
    (k : Fin C₁.numNodes) :
    F (C₁.foldNode step₁ k) = C₂.foldNode step₂ (Fin.cast hnum k) := by
  induction k using (measure (Fin.val : Fin C₁.numNodes → ℕ)).wf.induction with
  | h k ih =>
    rw [foldNode_eq, foldNode_eq, hstep]
    congr 1
    funext j
    exact ih ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ j.isLt

/-- Number of nodes of `C`. -/
def size (C : JetAnalyticCircuit K σ) : ℕ := C.numNodes

/-- Specification of `JetAnalyticCircuit.size`. -/
@[simp] theorem size_eq (C : JetAnalyticCircuit K σ) : C.size = C.numNodes := by rfl

/-- Depth of node `k` in `C`. -/
def nodeDepth (C : JetAnalyticCircuit K σ) (k : Fin C.numNodes) : ℕ :=
  C.foldNode (fun env g => g.depthStep env) k

/-- One-step unfolding of `nodeDepth`. -/
theorem nodeDepth_eq (C : JetAnalyticCircuit K σ) (k : Fin C.numNodes) :
    C.nodeDepth k =
      (C.gates k).depthStep
        (fun j : Fin k.val => C.nodeDepth ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
  exact C.foldNode_eq (fun env g => g.depthStep env) k

/-- Depth of `C`, measured at its designated output node. -/
def depth (C : JetAnalyticCircuit K σ) : ℕ := C.nodeDepth C.output

/-- Specification of `JetAnalyticCircuit.depth`. -/
theorem depth_eq (C : JetAnalyticCircuit K σ) : C.depth = C.nodeDepth C.output := by rfl

/-- Number of origin-regular division gates in `C`. -/
def divCount (C : JetAnalyticCircuit K σ) : ℕ :=
  ((Finset.univ : Finset (Fin C.numNodes)).filter fun k => (C.gates k).isRegDiv = true).card

/-- Number of analytic oracle gates (`exp`, `log1p`, `pow1p`) in `C`. -/
def analyticOracleCount (C : JetAnalyticCircuit K σ) : ℕ :=
  ((Finset.univ : Finset (Fin C.numNodes)).filter
    fun k => (C.gates k).isAnalyticOracle = true).card

/-- Specification of `divCount`. -/
theorem divCount_eq (C : JetAnalyticCircuit K σ) :
    C.divCount =
      ((Finset.univ : Finset (Fin C.numNodes)).filter
        fun k => (C.gates k).isRegDiv = true).card := by rfl

/-- Specification of `analyticOracleCount`. -/
theorem analyticOracleCount_eq (C : JetAnalyticCircuit K σ) :
    C.analyticOracleCount =
      ((Finset.univ : Finset (Fin C.numNodes)).filter
        fun k => (C.gates k).isAnalyticOracle = true).card := by rfl

/-- A circuit is division-free when it contains no `.regDiv` gates. -/
def IsDivFree (C : JetAnalyticCircuit K σ) : Prop := C.divCount = 0

/-- A circuit is oracle-free (regular-division / arithmetic only) when it contains no analytic
oracle gates (`exp`, `log1p`, `pow1p`). -/
def IsOracleFree (C : JetAnalyticCircuit K σ) : Prop := C.analyticOracleCount = 0

/-- Characterization of `IsDivFree`. -/
theorem isDivFree_iff (C : JetAnalyticCircuit K σ) :
    C.IsDivFree ↔ ∀ k : Fin C.numNodes, (C.gates k).isRegDiv = false := by
  simp only [IsDivFree, divCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies, Bool.not_eq_true]

/-- Characterization of `IsOracleFree`. -/
theorem isOracleFree_iff (C : JetAnalyticCircuit K σ) :
    C.IsOracleFree ↔ ∀ k : Fin C.numNodes, (C.gates k).isAnalyticOracle = false := by
  simp only [IsOracleFree, analyticOracleCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, true_implies, Bool.not_eq_true]

/-- Degree-`≤ D` truncated jet computed at node `k` of `C`. -/
noncomputable def evalJetNode [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ)
    (k : Fin C.numNodes) : MvPolynomial σ K :=
  C.foldNode (fun env g => g.evalJet D env) k

/-- One-step unfolding of `evalJetNode`. -/
theorem evalJetNode_eq [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ) (k : Fin C.numNodes) :
    C.evalJetNode D k =
      (C.gates k).evalJet D
        (fun j : Fin k.val => C.evalJetNode D ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
  exact C.foldNode_eq (fun env g => g.evalJet D env) k

/-- Degree-`≤ D` truncated jet computed at the output of `C`. -/
noncomputable def evalJet [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ) : MvPolynomial σ K :=
  C.evalJetNode D C.output

/-- Specification of `evalJet`. -/
theorem evalJet_eq [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ) :
    C.evalJet D = C.evalJetNode D C.output := by rfl

/-- A circuit is origin-well-formed at degree `D` when every `regDiv` denominator is
origin-regular (`constantCoeff ≠ 0`) and every analytic oracle argument (`exp`, `log1p`, `pow1p`)
has vanishing constant term (`constantCoeff = 0`). -/
def IsOriginWellFormed [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ) : Prop :=
  ∀ k : Fin C.numNodes,
    match C.gates k with
    | .regDiv _ den => IsOriginRegular (C.evalJetNode D ⟨den.val, Nat.lt_trans den.isLt k.isLt⟩)
    | .exp arg => HasZeroConst (C.evalJetNode D ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩)
    | .log1p arg => HasZeroConst (C.evalJetNode D ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩)
    | .pow1p _ arg => HasZeroConst (C.evalJetNode D ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩)
    | .const _ | .var _ | .sum _ _ | .prod _ _ => True

/-- Unfolding characterization of `IsOriginWellFormed`. -/
theorem isOriginWellFormed_iff [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ) :
    C.IsOriginWellFormed D ↔
      ∀ k : Fin C.numNodes,
        match C.gates k with
        | .regDiv _ den =>
            IsOriginRegular (C.evalJetNode D ⟨den.val, Nat.lt_trans den.isLt k.isLt⟩)
        | .exp arg => HasZeroConst (C.evalJetNode D ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩)
        | .log1p arg => HasZeroConst (C.evalJetNode D ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩)
        | .pow1p _ arg => HasZeroConst (C.evalJetNode D ⟨arg.val, Nat.lt_trans arg.isLt k.isLt⟩)
        | .const _ | .var _ | .sum _ _ | .prod _ _ => True := by rfl

private theorem IsOriginWellFormed.oracleArgsZero [Field K] {D : ℕ} {C : JetAnalyticCircuit K σ}
    (hWF : C.IsOriginWellFormed D) (k : Fin C.numNodes) :
    (C.gates k).OracleArgsZero
      (fun j : Fin k.val => C.evalJetNode D ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
  have hwk := hWF k
  cases hg : C.gates k <;> simp only [hg, JetAnalyticGate.OracleArgsZero] at hwk ⊢ <;> exact hwk

/-- Every division-free and oracle-free circuit is automatically origin-well-formed. -/
theorem isOriginWellFormed_of_isDivFree_of_isOracleFree [Field K] (D : ℕ)
    {C : JetAnalyticCircuit K σ} (hdiv : C.IsDivFree) (hor : C.IsOracleFree) :
    C.IsOriginWellFormed D := fun k => by
  have hd := (isDivFree_iff C).mp hdiv k
  have ho := (isOracleFree_iff C).mp hor k
  cases hg : C.gates k <;> simp [hg] at hd ho ⊢

/-- Map scalar coefficients of `C` along a ring homomorphism `φ : K →+* L`. -/
@[expose, implicit_reducible] def mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) : JetAnalyticCircuit L σ where
  numNodes := C.numNodes
  gates := fun k => (C.gates k).mapRing φ
  output := C.output

/-- Rename variables of `C` along `f : σ → τ`. -/
@[expose, implicit_reducible] def renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) :
    JetAnalyticCircuit K τ where
  numNodes := C.numNodes
  gates := fun k => (C.gates k).renameVars f
  output := C.output

@[simp] theorem numNodes_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) : (C.mapRing φ).numNodes = C.numNodes := rfl
@[simp] theorem gates_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) (k : Fin C.numNodes) :
    (C.mapRing φ).gates k = (C.gates k).mapRing φ := rfl
@[simp] theorem output_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) : (C.mapRing φ).output = C.output := rfl
theorem size_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) : (C.mapRing φ).size = C.size := by rfl
@[simp] theorem divCount_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) : (C.mapRing φ).divCount = C.divCount := by
  simp only [divCount_eq, gates_mapRing, JetAnalyticGate.isRegDiv_mapRing]
  rfl
@[simp] theorem analyticOracleCount_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) :
    (C.mapRing φ).analyticOracleCount = C.analyticOracleCount := by
  simp only [analyticOracleCount_eq, gates_mapRing, JetAnalyticGate.isAnalyticOracle_mapRing]
  rfl
@[simp] theorem depth_mapRing [Semiring K] [Semiring L] (φ : K →+* L)
    (C : JetAnalyticCircuit K σ) : (C.mapRing φ).depth = C.depth := by
  exact foldNode_hom (C.mapRing φ) C rfl (fun env g => g.depthStep env)
    (fun env g => g.depthStep env) id
    (fun k => JetAnalyticGate.depthStep_mapRing φ _ (C.gates k)) C.output

@[simp] theorem numNodes_renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) :
    (C.renameVars f).numNodes = C.numNodes := rfl
@[simp] theorem gates_renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) (k : Fin C.numNodes) :
    (C.renameVars f).gates k = (C.gates k).renameVars f := rfl
@[simp] theorem output_renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) :
    (C.renameVars f).output = C.output := rfl
theorem size_renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) :
    (C.renameVars f).size = C.size := by rfl
@[simp] theorem divCount_renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) :
    (C.renameVars f).divCount = C.divCount := by
  simp only [divCount_eq, gates_renameVars, JetAnalyticGate.isRegDiv_renameVars]
  rfl
@[simp] theorem analyticOracleCount_renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) :
    (C.renameVars f).analyticOracleCount = C.analyticOracleCount := by
  simp only [analyticOracleCount_eq, gates_renameVars, JetAnalyticGate.isAnalyticOracle_renameVars]
  rfl
@[simp] theorem depth_renameVars (f : σ → τ) (C : JetAnalyticCircuit K σ) :
    (C.renameVars f).depth = C.depth := by
  exact foldNode_hom (C.renameVars f) C rfl (fun env g => g.depthStep env)
    (fun env g => g.depthStep env) id
    (fun k => JetAnalyticGate.depthStep_renameVars f _ (C.gates k)) C.output

/-! ### Core Semantic Theorems -/

private theorem totalDegree_list_sum_le [CommSemiring K] (D : ℕ) (ps : List (MvPolynomial σ K))
    (hps : ∀ p ∈ ps, p.totalDegree ≤ D) : ps.sum.totalDegree ≤ D := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.sum_cons]
    exact (totalDegree_add p ps.sum).trans
      (max_le (hps p List.mem_cons_self) (ih fun q hq => hps q (List.mem_cons_of_mem p hq)))

/-- Every node of `C` evaluates to a polynomial of total degree at most `D`. -/
theorem totalDegree_evalJetNode_le [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ)
    (k : Fin C.numNodes) :
    (C.evalJetNode D k).totalDegree ≤ D := by
  induction k using (measure (Fin.val : Fin C.numNodes → ℕ)).wf.induction with
  | h k ih =>
    rw [evalJetNode_eq]
    cases C.gates k with
    | const c => total_degree [JetAnalyticGate.evalJet_const]
    | var x => exact totalDegree_truncateTotalDegree_le D (X x)
    | sum c wires =>
      rw [JetAnalyticGate.evalJet_sum]
      have hsum : (wires.map fun p => p.2 • C.evalJetNode D ⟨p.1.val,
          Nat.lt_trans p.1.isLt k.isLt⟩).sum.totalDegree ≤ D :=
        totalDegree_list_sum_le D _ fun q hq => by
          rcases List.mem_map.mp hq with ⟨p, _, rfl⟩
          total_degree [ih ⟨p.1.val, Nat.lt_trans p.1.isLt k.isLt⟩ p.1.isLt]
      total_degree
    | prod s wires => exact totalDegree_truncateTotalDegree_le D _
    | regDiv num den => exact totalDegree_mulTrunc_le D _ _
    | exp arg => exact totalDegree_expTrunc_le D _
    | log1p arg => exact totalDegree_logOneAddTrunc_le D _
    | pow1p γ arg => exact totalDegree_powOneAddTrunc_le D γ _

/-- The output of `C` at truncation degree `D` has total degree at most `D`. -/
theorem totalDegree_evalJet_le [Field K] (D : ℕ) (C : JetAnalyticCircuit K σ) :
    (C.evalJet D).totalDegree ≤ D := by
  exact C.totalDegree_evalJetNode_le D C.output

private theorem constantCoeff_evalJetNode_eq_of_wf [Field K] (C : JetAnalyticCircuit K σ)
    (D₁ D₂ : ℕ) (hWF : C.IsOriginWellFormed D₂) (k : Fin C.numNodes) :
    constantCoeff (C.evalJetNode D₁ k) = constantCoeff (C.evalJetNode D₂ k) := by
  induction k using (measure (Fin.val : Fin C.numNodes → ℕ)).wf.induction with
  | h k ih =>
    have h2 := hWF.oracleArgsZero k
    have he : ∀ j : Fin k.val,
        constantCoeff (C.evalJetNode D₁ ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) =
          constantCoeff (C.evalJetNode D₂ ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) :=
      fun j => ih ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ j.isLt
    rw [evalJetNode_eq, evalJetNode_eq,
      JetAnalyticGate.constantCoeff_evalJet_eq_evalConst D₁ _ _ (h2.of_constantCoeff_eq he),
      JetAnalyticGate.constantCoeff_evalJet_eq_evalConst D₂ _ _ h2]
    congr 1
    exact funext he

private theorem isOriginWellFormed_of_degree [Field K] {C : JetAnalyticCircuit K σ}
    {D₁ D₂ : ℕ} (hWF : C.IsOriginWellFormed D₂) : C.IsOriginWellFormed D₁ := fun k => by
  have hwk := hWF k
  cases hg : C.gates k <;>
    simp only [hg, isOriginRegular_iff, hasZeroConst_iff,
      constantCoeff_evalJetNode_eq_of_wf C D₁ D₂ hWF] at hwk ⊢ <;>
    exact hwk

/-- Origin well-formedness is an intrinsic property of a circuit, independent of truncation
degree. -/
theorem isOriginWellFormed_iff_of_degree [Field K] (C : JetAnalyticCircuit K σ) (D₁ D₂ : ℕ) :
    C.IsOriginWellFormed D₁ ↔ C.IsOriginWellFormed D₂ :=
  ⟨isOriginWellFormed_of_degree, isOriginWellFormed_of_degree⟩

/-- Consistency across truncation degrees for every node of a well-formed circuit. -/
theorem evalJetNode_trunc_mono [Field K] (C : JetAnalyticCircuit K σ) {D₁ D₂ : ℕ}
    (hD : D₁ ≤ D₂) (hWF : C.IsOriginWellFormed D₂) (k : Fin C.numNodes) :
    truncateTotalDegree D₁ (C.evalJetNode D₂ k) = C.evalJetNode D₁ k := by
  exact foldNode_hom C C rfl (fun env g => g.evalJet D₂ env) (fun env g => g.evalJet D₁ env)
    (truncateTotalDegree D₁)
    (fun k => JetAnalyticGate.truncateTotalDegree_evalJet hD _ _ (hWF.oracleArgsZero k)) k

/-- Consistency across truncation degrees for well-formed circuits:
`D₁ ≤ D₂ → truncateTotalDegree D₁ (C.evalJet D₂) = C.evalJet D₁`. -/
theorem evalJet_trunc_mono [Field K] (C : JetAnalyticCircuit K σ) {D₁ D₂ : ℕ}
    (hD : D₁ ≤ D₂) (hWF : C.IsOriginWellFormed D₂) :
    truncateTotalDegree D₁ (C.evalJet D₂) = C.evalJet D₁ := by
  exact C.evalJetNode_trunc_mono hD hWF C.output

/-- Base-change equivariance at every node of `C`. -/
theorem evalJetNode_mapRing [Field K] [Field L] (φ : K →+* L) (D : ℕ)
    (C : JetAnalyticCircuit K σ) (k : Fin C.numNodes) :
    map φ (C.evalJetNode D k) = (C.mapRing φ).evalJetNode D k := by
  exact foldNode_hom C (C.mapRing φ) rfl (fun env g => g.evalJet D env)
    (fun env g => g.evalJet D env) (map φ)
    (fun k => JetAnalyticGate.map_evalJet φ D _ (C.gates k)) k

/-- Base-change equivariance of `evalJet` along any field homomorphism `φ : K →+* L`. -/
theorem evalJet_mapRing [Field K] [Field L] (φ : K →+* L) (D : ℕ) (C : JetAnalyticCircuit K σ) :
    map φ (C.evalJet D) = (C.mapRing φ).evalJet D := by
  exact C.evalJetNode_mapRing φ D C.output

/-- Field homomorphisms preserve and reflect `IsOriginWellFormed`. -/
theorem isOriginWellFormed_mapRing_iff [Field K] [Field L] (φ : K →+* L) (D : ℕ)
    (C : JetAnalyticCircuit K σ) :
    (C.mapRing φ).IsOriginWellFormed D ↔ C.IsOriginWellFormed D := by
  refine forall_congr' fun k => ?_
  cases hg : C.gates k <;> simp [hg, JetAnalyticGate.mapRing, ← evalJetNode_mapRing φ D C]

/-- Variable-renaming equivariance at every node of `C`. -/
theorem evalJetNode_renameVars [Field K] (f : σ → τ) (D : ℕ) (C : JetAnalyticCircuit K σ)
    (k : Fin C.numNodes) :
    rename f (C.evalJetNode D k) = (C.renameVars f).evalJetNode D k := by
  exact foldNode_hom C (C.renameVars f) rfl (fun env g => g.evalJet D env)
    (fun env g => g.evalJet D env) (rename f)
    (fun k => JetAnalyticGate.rename_evalJet f D _ (C.gates k)) k

/-- Variable-renaming equivariance of `evalJet`. -/
theorem evalJet_renameVars [Field K] (f : σ → τ) (D : ℕ) (C : JetAnalyticCircuit K σ) :
    rename f (C.evalJet D) = (C.renameVars f).evalJet D := by
  exact C.evalJetNode_renameVars f D C.output

/-- Variable renaming preserves and reflects `IsOriginWellFormed`. -/
theorem isOriginWellFormed_renameVars_iff [Field K] (f : σ → τ) (D : ℕ)
    (C : JetAnalyticCircuit K σ) :
    (C.renameVars f).IsOriginWellFormed D ↔ C.IsOriginWellFormed D := by
  refine forall_congr' fun k => ?_
  cases hg : C.gates k <;> simp [hg, JetAnalyticGate.renameVars, ← evalJetNode_renameVars f D C]

end JetAnalyticCircuit

end Cslib.Circuits.Arithmetic
