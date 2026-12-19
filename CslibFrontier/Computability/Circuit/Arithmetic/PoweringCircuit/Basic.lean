/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Powering gates, circuits, bottom-up recursion, and semantics

Core definitions for `Cslib.Circuits.Arithmetic.PoweringGate` and
`Cslib.Circuits.Arithmetic.PoweringCircuit`, gate operations (`evalWith`, `mapRing`, `renameVars`,
`assignVars`, `reindex`), bottom-up node recursion (`foldNodes`, `node_induction`), and
generic/formal/pointwise evaluation (`evalNodeWith`, `evalNode`, `eval`, `evalAtNode`, `evalAt`).
-/

public section

namespace Cslib.Circuits.Arithmetic

open MvPolynomial

universe u v w u' v'

/-- Node in an unlayered unbounded-fan-in powering algebraic DAG over `R` in variables `σ`,
referencing strictly earlier nodes indexed by `Fin idx`. -/
inductive PoweringGate (R : Type u) (σ : Type v) (idx : ℕ) : Type (max u v)
  /-- A constant scalar node `val : R`. -/
  | const (val : R)
  /-- An input variable node `x : σ`. -/
  | var (x : σ)
  /-- An affine sum gate computing `constTerm + ∑ (j, c) ∈ wires, c * val(j)`. -/
  | sum (constTerm : R) (wires : List (Fin idx × R))
  /-- A scaled powering-product gate computing `scale * ∏ (j, e) ∈ wires, val(j) ^ e`. -/
  | prodPow (scale : R) (wires : List (Fin idx × ℕ))

/-- Topologically ordered unlayered unbounded-fan-in powering DAG circuit over `R[σ]`. -/
structure PoweringCircuit (R : Type u) (σ : Type v) : Type (max u v) where
  /-- Total number of nodes (constants, variables, sum gates, and product/powering gates). -/
  numNodes : ℕ
  /-- Gate specification at each node `k : Fin numNodes`, referencing only strictly earlier nodes
  in `Fin k.val`. -/
  gates : (k : Fin numNodes) → PoweringGate R σ k.val
  /-- Designated output node. -/
  output : Fin numNodes

/-! ### Gate-level helpers and semantics -/

namespace PoweringGate

variable {R : Type u} {S : Type u'} {σ : Type v} {τ : Type v'} {idx : ℕ}

/-- Whether a gate is an internal operation node (`.sum` or `.prodPow`), as opposed to a leaf
(`.const` or `.var`). -/
def isInternal : PoweringGate R σ idx → Bool
  | .const _ | .var _ => false
  | .sum _ _ | .prodPow _ _ => true

/-- Whether a gate is a `.sum` gate. -/
def isSum : PoweringGate R σ idx → Bool
  | .sum _ _ => true
  | .const _ | .var _ | .prodPow _ _ => false

/-- Whether a gate is a `.prodPow` gate. -/
def isProdPow : PoweringGate R σ idx → Bool
  | .prodPow _ _ => true
  | .const _ | .var _ | .sum _ _ => false

/-- The list of strictly earlier node indices read by a gate. -/
def wireTargets : PoweringGate R σ idx → List (Fin idx)
  | .const _ | .var _ => []
  | .sum _ wires => wires.map Prod.fst
  | .prodPow _ wires => wires.map Prod.fst

/-- The number of incoming wires read by a gate. -/
def wireCount : PoweringGate R σ idx → ℕ
  | .const _ | .var _ => 0
  | .sum _ wires => wires.length
  | .prodPow _ wires => wires.length

/-- The effective fan-in of a gate: `0` for leaves, wire count for `.sum`, and the maximum of wire
count and total exponent sum for `.prodPow`. -/
def effFanIn : PoweringGate R σ idx → ℕ
  | .const _ | .var _ => 0
  | .sum _ wires => wires.length
  | .prodPow _ wires => max wires.length (wires.map Prod.snd).sum

@[simp] theorem isInternal_const (c : R) :
    (const (σ := σ) (idx := idx) c).isInternal = false := by rfl

@[simp] theorem isInternal_var (x : σ) :
    (var (R := R) (idx := idx) x).isInternal = false := by rfl

@[simp] theorem isInternal_sum (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).isInternal = true := by rfl

@[simp] theorem isInternal_prodPow (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).isInternal = true := by rfl

@[simp] theorem isSum_const (c : R) :
    (const (σ := σ) (idx := idx) c).isSum = false := by rfl

@[simp] theorem isSum_var (x : σ) :
    (var (R := R) (idx := idx) x).isSum = false := by rfl

@[simp] theorem isSum_sum (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).isSum = true := by rfl

@[simp] theorem isSum_prodPow (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).isSum = false := by rfl

@[simp] theorem isProdPow_const (c : R) :
    (const (σ := σ) (idx := idx) c).isProdPow = false := by rfl

@[simp] theorem isProdPow_var (x : σ) :
    (var (R := R) (idx := idx) x).isProdPow = false := by rfl

@[simp] theorem isProdPow_sum (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).isProdPow = false := by rfl

@[simp] theorem isProdPow_prodPow (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).isProdPow = true := by rfl

@[simp] theorem wireTargets_const (c : R) :
    (const (σ := σ) (idx := idx) c).wireTargets = [] := by rfl

@[simp] theorem wireTargets_var (x : σ) :
    (var (R := R) (idx := idx) x).wireTargets = [] := by rfl

@[simp] theorem wireTargets_sum (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).wireTargets = wires.map Prod.fst := by rfl

@[simp] theorem wireTargets_prodPow (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).wireTargets = wires.map Prod.fst := by rfl

@[simp] theorem wireCount_const (c : R) :
    (const (σ := σ) (idx := idx) c).wireCount = 0 := by rfl

@[simp] theorem wireCount_var (x : σ) :
    (var (R := R) (idx := idx) x).wireCount = 0 := by rfl

@[simp] theorem wireCount_sum (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).wireCount = wires.length := by rfl

@[simp] theorem wireCount_prodPow (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).wireCount = wires.length := by rfl

@[simp] theorem length_wireTargets (g : PoweringGate R σ idx) :
    g.wireTargets.length = g.wireCount := by cases g <;> simp

@[simp] theorem effFanIn_const (c : R) :
    (const (σ := σ) (idx := idx) c).effFanIn = 0 := by rfl

@[simp] theorem effFanIn_var (x : σ) :
    (var (R := R) (idx := idx) x).effFanIn = 0 := by rfl

@[simp] theorem effFanIn_sum (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).effFanIn = wires.length := by rfl

@[simp] theorem effFanIn_prodPow (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).effFanIn = max wires.length (wires.map Prod.snd).sum := by rfl

/-- The wire count of any gate is bounded by its effective fan-in. -/
theorem wireCount_le_effFanIn (g : PoweringGate R σ idx) : g.wireCount ≤ g.effFanIn := by
  cases g with
  | const _ | var _ | sum _ _ => exact le_rfl
  | prodPow _ _ => exact le_max_left _ _

/-- Evaluate a `PoweringGate` in a commutative semiring `A` given interpretations of constants
`constMap : R → A`, variables `varMap : σ → A`, and earlier nodes `val : Fin idx → A`. -/
def evalWith {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (val : Fin idx → A) : PoweringGate R σ idx → A
  | .const c => constMap c
  | .var x => varMap x
  | .sum c wires => constMap c + (wires.map fun p => constMap p.snd * val p.fst).sum
  | .prodPow s wires => constMap s * (wires.map fun p => val p.fst ^ p.snd).prod

@[simp] theorem evalWith_const {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (val : Fin idx → A) (c : R) :
    (const (σ := σ) c).evalWith constMap varMap val = constMap c := by rfl

@[simp] theorem evalWith_var {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (val : Fin idx → A) (x : σ) :
    (var (R := R) x).evalWith constMap varMap val = varMap x := by rfl

@[simp] theorem evalWith_sum {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (val : Fin idx → A) (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).evalWith constMap varMap val =
      constMap c + (wires.map fun p => constMap p.snd * val p.fst).sum := by rfl

@[simp] theorem evalWith_prodPow {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (val : Fin idx → A) (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).evalWith constMap varMap val =
      constMap s * (wires.map fun p => val p.fst ^ p.snd).prod := by rfl

/-- Evaluating a gate commutes with every semiring homomorphism. -/
theorem map_evalWith {A B : Type*} [CommSemiring A] [CommSemiring B] (ψ : A →+* B)
    (constMap : R → A) (varMap : σ → A) (val : Fin idx → A) (g : PoweringGate R σ idx) :
    ψ (g.evalWith constMap varMap val) =
      g.evalWith (ψ ∘ constMap) (ψ ∘ varMap) (ψ ∘ val) := by
  cases g <;> simp [evalWith, map_list_sum, map_list_prod, List.map_map, Function.comp_def]

/-- Apply a coefficient map `φ : R → S` to all constants and sum-edge weights in a gate. -/
def mapRing (φ : R → S) : PoweringGate R σ idx → PoweringGate S σ idx
  | .const c => .const (φ c)
  | .var x => .var x
  | .sum c wires => .sum (φ c) (wires.map fun p => (p.fst, φ p.snd))
  | .prodPow s wires => .prodPow (φ s) wires

@[simp] theorem mapRing_const (φ : R → S) (c : R) :
    (const (σ := σ) (idx := idx) c).mapRing φ = const (φ c) := by rfl

@[simp] theorem mapRing_var (φ : R → S) (x : σ) :
    (var (R := R) (idx := idx) x).mapRing φ = var x := by rfl

@[simp] theorem mapRing_sum (φ : R → S) (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).mapRing φ = sum (φ c) (wires.map fun p => (p.fst, φ p.snd)) := by rfl

@[simp] theorem mapRing_prodPow (φ : R → S) (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).mapRing φ = prodPow (φ s) wires := by rfl

@[simp] theorem isInternal_mapRing (φ : R → S) (g : PoweringGate R σ idx) :
    (g.mapRing φ).isInternal = g.isInternal := by cases g <;> rfl

@[simp] theorem isSum_mapRing (φ : R → S) (g : PoweringGate R σ idx) :
    (g.mapRing φ).isSum = g.isSum := by cases g <;> rfl

@[simp] theorem isProdPow_mapRing (φ : R → S) (g : PoweringGate R σ idx) :
    (g.mapRing φ).isProdPow = g.isProdPow := by cases g <;> rfl

@[simp] theorem wireTargets_mapRing (φ : R → S) (g : PoweringGate R σ idx) :
    (g.mapRing φ).wireTargets = g.wireTargets := by
  cases g <;> simp [mapRing, List.map_map, Function.comp_def]

@[simp] theorem wireCount_mapRing (φ : R → S) (g : PoweringGate R σ idx) :
    (g.mapRing φ).wireCount = g.wireCount := by cases g <;> simp [mapRing]

@[simp] theorem effFanIn_mapRing (φ : R → S) (g : PoweringGate R σ idx) :
    (g.mapRing φ).effFanIn = g.effFanIn := by cases g <;> simp [mapRing]

@[simp] theorem evalWith_mapRing {A : Type w} [CommSemiring A] (φ : R → S) (constMap : S → A)
    (varMap : σ → A) (val : Fin idx → A) (g : PoweringGate R σ idx) :
    (g.mapRing φ).evalWith constMap varMap val = g.evalWith (constMap ∘ φ) varMap val := by
  cases g <;> simp [mapRing, List.map_map, Function.comp_def]

theorem mapRing_eq_sum_iff {φ : R → S} {g : PoweringGate R σ idx} {c : S}
    {wires : List (Fin idx × S)} :
    g.mapRing φ = .sum c wires ↔
      ∃ c₀ wires₀, g = .sum c₀ wires₀ ∧ φ c₀ = c ∧
        wires₀.map (fun p => (p.fst, φ p.snd)) = wires := by
  cases g <;> simp [mapRing]

theorem mapRing_eq_prodPow_iff {φ : R → S} {g : PoweringGate R σ idx} {s : S}
    {wires : List (Fin idx × ℕ)} :
    g.mapRing φ = .prodPow s wires ↔ ∃ s₀, g = .prodPow s₀ wires ∧ φ s₀ = s := by
  cases g <;> simp [mapRing, eq_comm, and_comm]

/-- Rename input variables in a gate along `f : σ → τ`. -/
def renameVars (f : σ → τ) : PoweringGate R σ idx → PoweringGate R τ idx
  | .const c => .const c
  | .var x => .var (f x)
  | .sum c wires => .sum c wires
  | .prodPow s wires => .prodPow s wires

@[simp] theorem renameVars_const (f : σ → τ) (c : R) :
    (const (σ := σ) (idx := idx) c).renameVars f = const c := by rfl

@[simp] theorem renameVars_var (f : σ → τ) (x : σ) :
    (var (R := R) (idx := idx) x).renameVars f = var (f x) := by rfl

@[simp] theorem renameVars_sum (f : σ → τ) (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).renameVars f = sum c wires := by rfl

@[simp] theorem renameVars_prodPow (f : σ → τ) (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).renameVars f = prodPow s wires := by rfl

@[simp] theorem isInternal_renameVars (f : σ → τ) (g : PoweringGate R σ idx) :
    (g.renameVars f).isInternal = g.isInternal := by cases g <;> rfl

@[simp] theorem isSum_renameVars (f : σ → τ) (g : PoweringGate R σ idx) :
    (g.renameVars f).isSum = g.isSum := by cases g <;> rfl

@[simp] theorem isProdPow_renameVars (f : σ → τ) (g : PoweringGate R σ idx) :
    (g.renameVars f).isProdPow = g.isProdPow := by cases g <;> rfl

@[simp] theorem wireTargets_renameVars (f : σ → τ) (g : PoweringGate R σ idx) :
    (g.renameVars f).wireTargets = g.wireTargets := by cases g <;> rfl

@[simp] theorem wireCount_renameVars (f : σ → τ) (g : PoweringGate R σ idx) :
    (g.renameVars f).wireCount = g.wireCount := by cases g <;> rfl

@[simp] theorem effFanIn_renameVars (f : σ → τ) (g : PoweringGate R σ idx) :
    (g.renameVars f).effFanIn = g.effFanIn := by cases g <;> rfl

@[simp] theorem evalWith_renameVars {A : Type w} [CommSemiring A] (f : σ → τ) (constMap : R → A)
    (varMap : τ → A) (val : Fin idx → A) (g : PoweringGate R σ idx) :
    (g.renameVars f).evalWith constMap varMap val = g.evalWith constMap (varMap ∘ f) val := by
  cases g <;> rfl

@[simp] theorem renameVars_eq_sum_iff {f : σ → τ} {g : PoweringGate R σ idx} {c : R}
    {wires : List (Fin idx × R)} :
    g.renameVars f = .sum c wires ↔ g = .sum c wires := by cases g <;> simp [renameVars]

@[simp] theorem renameVars_eq_prodPow_iff {f : σ → τ} {g : PoweringGate R σ idx} {s : R}
    {wires : List (Fin idx × ℕ)} :
    g.renameVars f = .prodPow s wires ↔ g = .prodPow s wires := by cases g <;> simp [renameVars]

/-- Simultaneously specialize variables to constants in `R` (`Sum.inl`) or renamed variables in
`τ` (`Sum.inr`). -/
def assignVars (h : σ → R ⊕ τ) : PoweringGate R σ idx → PoweringGate R τ idx
  | .const c => .const c
  | .var x => (h x).elim .const .var
  | .sum c wires => .sum c wires
  | .prodPow s wires => .prodPow s wires

@[simp] theorem assignVars_const (h : σ → R ⊕ τ) (c : R) :
    (const (σ := σ) (idx := idx) c).assignVars h = const c := by rfl

@[simp] theorem assignVars_var_inl {h : σ → R ⊕ τ} {x : σ} {c : R} (hx : h x = .inl c) :
    (var (R := R) (idx := idx) x).assignVars h = const c := by simp [assignVars, hx]

@[simp] theorem assignVars_var_inr {h : σ → R ⊕ τ} {x : σ} {y : τ} (hx : h x = .inr y) :
    (var (R := R) (idx := idx) x).assignVars h = var y := by simp [assignVars, hx]

@[simp] theorem assignVars_sum (h : σ → R ⊕ τ) (c : R) (wires : List (Fin idx × R)) :
    (sum (σ := σ) c wires).assignVars h = sum c wires := by rfl

@[simp] theorem assignVars_prodPow (h : σ → R ⊕ τ) (s : R) (wires : List (Fin idx × ℕ)) :
    (prodPow (σ := σ) s wires).assignVars h = prodPow s wires := by rfl

@[simp] theorem isInternal_assignVars (h : σ → R ⊕ τ) (g : PoweringGate R σ idx) :
    (g.assignVars h).isInternal = g.isInternal := by
  cases g with | var x => cases hx : h x <;> simp [assignVars, hx] | _ => rfl

@[simp] theorem isSum_assignVars (h : σ → R ⊕ τ) (g : PoweringGate R σ idx) :
    (g.assignVars h).isSum = g.isSum := by
  cases g with | var x => cases hx : h x <;> simp [assignVars, hx] | _ => rfl

@[simp] theorem isProdPow_assignVars (h : σ → R ⊕ τ) (g : PoweringGate R σ idx) :
    (g.assignVars h).isProdPow = g.isProdPow := by
  cases g with | var x => cases hx : h x <;> simp [assignVars, hx] | _ => rfl

@[simp] theorem wireTargets_assignVars (h : σ → R ⊕ τ) (g : PoweringGate R σ idx) :
    (g.assignVars h).wireTargets = g.wireTargets := by
  cases g with | var x => cases hx : h x <;> simp [assignVars, hx] | _ => rfl

@[simp] theorem wireCount_assignVars (h : σ → R ⊕ τ) (g : PoweringGate R σ idx) :
    (g.assignVars h).wireCount = g.wireCount := by
  cases g with | var x => cases hx : h x <;> simp [assignVars, hx] | _ => rfl

@[simp] theorem effFanIn_assignVars (h : σ → R ⊕ τ) (g : PoweringGate R σ idx) :
    (g.assignVars h).effFanIn = g.effFanIn := by
  cases g with | var x => cases hx : h x <;> simp [assignVars, hx] | _ => rfl

@[simp] theorem evalWith_assignVars {A : Type w} [CommSemiring A] (h : σ → R ⊕ τ)
    (constMap : R → A) (varMap : τ → A) (val : Fin idx → A) (g : PoweringGate R σ idx) :
    (g.assignVars h).evalWith constMap varMap val =
      g.evalWith constMap (Sum.elim constMap varMap ∘ h) val := by
  cases g with | var x => cases hx : h x <;> simp [assignVars, hx] | _ => rfl

@[simp] theorem assignVars_eq_sum_iff {h : σ → R ⊕ τ} {g : PoweringGate R σ idx} {c : R}
    {wires : List (Fin idx × R)} :
    g.assignVars h = .sum c wires ↔ g = .sum c wires := by
  cases g with | var x => cases hx : h x <;> simp [assignVars, hx] | _ => simp [assignVars]

@[simp] theorem assignVars_eq_prodPow_iff {h : σ → R ⊕ τ} {g : PoweringGate R σ idx} {s : R}
    {wires : List (Fin idx × ℕ)} :
    g.assignVars h = .prodPow s wires ↔ g = .prodPow s wires := by
  cases g with | var x => cases hx : h x <;> simp [assignVars, hx] | _ => simp [assignVars]

/-- Map a function across a reindexed wire list, collapsing the `attach` proof witness. -/
private theorem map_attach_reindex_eq {m : ℕ} {β γ : Type*} (f : Fin m → Fin m)
    (wires : List (Fin m × β)) (h : ∀ u ∈ wires.map Prod.fst, (f u).val < idx)
    (g₁ : Fin idx × β → γ) (g₂ : Fin m × β → γ)
    (hg : ∀ (p : Fin m × β) (hp : p ∈ wires),
      g₁ (⟨(f p.fst).val, h p.fst (List.mem_map_of_mem hp)⟩, p.snd) = g₂ p) :
    (wires.attach.map fun p =>
      ((⟨(f p.val.fst).val, h p.val.fst (List.mem_map_of_mem p.property)⟩ : Fin idx),
        p.val.snd)).map g₁ =
    wires.map g₂ := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simpa using hg (wires[i]'(by simpa using hi₂)) (List.getElem_mem _)

/-- Reindex wire targets of a gate from `Fin m` into `Fin idx` along `f : Fin m → Fin m`, given
that every target occurring in the gate maps strictly below `idx`. -/
@[expose] def reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) : PoweringGate R σ idx :=
  match g, h with
  | .const c, _ => .const c
  | .var x, _ => .var x
  | .sum c wires, h =>
    .sum c (wires.attach.map fun p =>
      ((⟨(f p.val.fst).val,
        h p.val.fst ((wireTargets_sum c wires).symm ▸ List.mem_map_of_mem p.property)⟩ : Fin idx),
        p.val.snd))
  | .prodPow s wires, h =>
    .prodPow s (wires.attach.map fun p =>
      ((⟨(f p.val.fst).val,
        h p.val.fst ((wireTargets_prodPow s wires).symm ▸ List.mem_map_of_mem p.property)⟩ :
          Fin idx),
        p.val.snd))

@[simp] theorem reindex_const {m : ℕ} (f : Fin m → Fin m) (c : R)
    (h : ∀ u ∈ (const (σ := σ) (idx := m) c).wireTargets, (f u).val < idx) :
    (const (σ := σ) (idx := m) c).reindex f h = const c := rfl

@[simp] theorem reindex_var {m : ℕ} (f : Fin m → Fin m) (x : σ)
    (h : ∀ u ∈ (var (R := R) (idx := m) x).wireTargets, (f u).val < idx) :
    (var (R := R) (idx := m) x).reindex f h = var x := rfl

@[simp] theorem reindex_sum {m : ℕ} (f : Fin m → Fin m) (c : R) (wires : List (Fin m × R))
    (h : ∀ u ∈ (sum (σ := σ) c wires).wireTargets, (f u).val < idx) :
    (sum (σ := σ) c wires).reindex f h =
      sum c (wires.attach.map fun p =>
        ((⟨(f p.val.fst).val,
          h p.val.fst
            ((wireTargets_sum c wires).symm ▸ List.mem_map_of_mem p.property)⟩ : Fin idx),
          p.val.snd)) := rfl

@[simp] theorem reindex_prodPow {m : ℕ} (f : Fin m → Fin m) (s : R) (wires : List (Fin m × ℕ))
    (h : ∀ u ∈ (prodPow (σ := σ) s wires).wireTargets, (f u).val < idx) :
    (prodPow (σ := σ) s wires).reindex f h =
      prodPow s (wires.attach.map fun p =>
        ((⟨(f p.val.fst).val,
          h p.val.fst
            ((wireTargets_prodPow s wires).symm ▸ List.mem_map_of_mem p.property)⟩ : Fin idx),
          p.val.snd)) := rfl

@[simp] theorem wireTargets_reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) :
    (g.reindex f h).wireTargets =
      g.wireTargets.attach.map fun u => (⟨(f u.val).val, h u.val u.property⟩ : Fin idx) := by
  cases g with
  | const _ | var _ => simp
  | sum _ _ | prodPow _ _ => exact List.ext_getElem (by simp) fun i hi₁ hi₂ => by simp [reindex]

@[simp] theorem isInternal_reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) :
    (g.reindex f h).isInternal = g.isInternal := by cases g <;> rfl

@[simp] theorem isSum_reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) :
    (g.reindex f h).isSum = g.isSum := by cases g <;> rfl

@[simp] theorem isProdPow_reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) :
    (g.reindex f h).isProdPow = g.isProdPow := by cases g <;> rfl

@[simp] theorem wireCount_reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) :
    (g.reindex f h).wireCount = g.wireCount := by cases g <;> simp [reindex]

@[simp] theorem effFanIn_reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) :
    (g.reindex f h).effFanIn = g.effFanIn := by
  cases g with
  | const _ | var _ => rfl
  | sum _ _ => simp [reindex]
  | prodPow s wires =>
    simp only [reindex_prodPow, effFanIn_prodPow, List.length_map, List.length_attach,
      map_attach_reindex_eq f wires h Prod.snd Prod.snd (fun _ _ => rfl)]

/-- Reindexing wire targets preserves gate evaluation when the new valuation agrees with the old
valuation at every wire target. -/
theorem evalWith_reindex {A : Type w} [CommSemiring A] {m : ℕ} (f : Fin m → Fin m)
    (constMap : R → A) (varMap : σ → A) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) (val : Fin idx → A) (val' : Fin m → A)
    (hval : ∀ (u : Fin m) (hu : u ∈ g.wireTargets), val ⟨(f u).val, h u hu⟩ = val' u) :
    (g.reindex f h).evalWith constMap varMap val = g.evalWith constMap varMap val' := by
  cases g with
  | const _ | var _ => rfl
  | sum c wires =>
    simp only [reindex_sum, evalWith_sum]
    rw [map_attach_reindex_eq f wires h (fun p => constMap p.snd * val p.fst)
      (fun p => constMap p.snd * val' p.fst)
      fun p hp => by rw [hval p.fst (List.mem_map_of_mem hp)]]
  | prodPow s wires =>
    simp only [reindex_prodPow, evalWith_prodPow]
    rw [map_attach_reindex_eq f wires h (fun p => val p.fst ^ p.snd)
      (fun p => val' p.fst ^ p.snd)
      fun p hp => by rw [hval p.fst (List.mem_map_of_mem hp)]]

/-- Any wire target of a reindexed gate comes from a wire target of the original gate. -/
theorem exists_mem_wireTargets_of_mem_reindex {m : ℕ} (f : Fin m → Fin m) (g : PoweringGate R σ m)
    (h : ∀ u ∈ g.wireTargets, (f u).val < idx) {j : Fin idx}
    (hj : j ∈ (g.reindex f h).wireTargets) : ∃ u ∈ g.wireTargets, (f u).val = j.val := by
  rw [wireTargets_reindex] at hj
  obtain ⟨⟨u, hu⟩, _, hEq⟩ := List.mem_map.mp hj
  exact ⟨u, hu, congrArg Fin.val hEq⟩

end PoweringGate

/-! ### Bottom-up node recursion and semantics -/

namespace PoweringCircuit

variable {R : Type u} {S : Type u'} {σ : Type v} {τ : Type v'}

/-- Compute values on the prefix `Fin m` of `C` by structural recursion on `m`. -/
private def foldNodesPrefix {α : Type*} (C : PoweringCircuit R σ)
    (step : (k : Fin C.numNodes) → (Fin k.val → α) → α) :
    (m : ℕ) → m ≤ C.numNodes → Fin m → α
  | 0, _, j => j.elim0
  | m + 1, hm, j =>
    let prev := foldNodesPrefix C step m (Nat.le_of_succ_le hm)
    Fin.lastCases (step ⟨m, hm⟩ prev) prev j

private theorem foldNodesPrefix_eq {α : Type*} (C : PoweringCircuit R σ)
    (step : (k : Fin C.numNodes) → (Fin k.val → α) → α)
    {m₁ m₂ : ℕ} (h₁ : m₁ ≤ C.numNodes) (h₂ : m₂ ≤ C.numNodes)
    (hle : m₁ ≤ m₂) (i : Fin m₁) :
    foldNodesPrefix C step m₂ h₂ ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩ =
      foldNodesPrefix C step m₁ h₁ i := by
  induction hle with
  | refl => rfl
  | @step m hle ih =>
    change foldNodesPrefix C step (m + 1) h₂
      (⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩ : Fin m).castSucc = _
    rw [foldNodesPrefix, Fin.lastCases_castSucc]
    exact ih (Nat.le_of_succ_le h₂)

/-- Bottom-up structural recursion computing a value at every node `k : Fin C.numNodes` from the
values at all strictly earlier nodes `Fin k.val`. -/
def foldNodes {α : Type*} (C : PoweringCircuit R σ)
    (step : (k : Fin C.numNodes) → (Fin k.val → α) → α) (k : Fin C.numNodes) : α :=
  foldNodesPrefix C step C.numNodes le_rfl k

/-- Unfolding equation for `foldNodes` at node `k`. -/
theorem foldNodes_eq {α : Type*} (C : PoweringCircuit R σ)
    (step : (k : Fin C.numNodes) → (Fin k.val → α) → α) (k : Fin C.numNodes) :
    C.foldNodes step k =
      step k (fun j => C.foldNodes step ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) := by
  have h1 := foldNodesPrefix_eq C step k.isLt le_rfl k.isLt (Fin.last k.val)
  rw [foldNodes, show k = ⟨(Fin.last k.val).val, Nat.lt_of_lt_of_le (Fin.last k.val).isLt k.isLt⟩
    from Fin.ext rfl, h1, foldNodesPrefix, Fin.lastCases_last]
  exact congrArg (step k) (funext fun j =>
    (foldNodesPrefix_eq C step (Nat.le_of_lt k.isLt) le_rfl (Nat.le_of_lt k.isLt) j).symm)

/-- Strong induction over the topologically ordered nodes of a `PoweringCircuit`. -/
@[elab_as_elim]
theorem node_induction (C : PoweringCircuit R σ) {motive : Fin C.numNodes → Prop}
    (step : ∀ k : Fin C.numNodes,
      (∀ j : Fin k.val, motive ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) → motive k)
    (k : Fin C.numNodes) : motive k := by
  induction hn : k.val using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    exact step k fun j => ih j.val (hn ▸ j.isLt) ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩ rfl

/-- Generic bottom-up evaluation of each node of `C` in a commutative semiring `A`. -/
def evalNodeWith {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (C : PoweringCircuit R σ) (k : Fin C.numNodes) : A :=
  C.foldNodes (fun k prev => (C.gates k).evalWith constMap varMap prev) k

/-- Unfolding equation for `evalNodeWith`. -/
theorem evalNodeWith_eq {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    C.evalNodeWith constMap varMap k =
      (C.gates k).evalWith constMap varMap
        (fun j => C.evalNodeWith constMap varMap ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) :=
  C.foldNodes_eq _ k

theorem evalNodeWith_const {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R} (hk : C.gates k = .const c) :
    C.evalNodeWith constMap varMap k = constMap c := by
  rw [evalNodeWith_eq, hk, PoweringGate.evalWith_const]

theorem evalNodeWith_var {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (C : PoweringCircuit R σ) {k : Fin C.numNodes} {x : σ} (hk : C.gates k = .var x) :
    C.evalNodeWith constMap varMap k = varMap x := by
  rw [evalNodeWith_eq, hk, PoweringGate.evalWith_var]

theorem evalNodeWith_sum {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R} {wires : List (Fin k.val × R)}
    (hk : C.gates k = .sum c wires) :
    C.evalNodeWith constMap varMap k =
      constMap c + (wires.map fun p =>
        constMap p.snd *
          C.evalNodeWith constMap varMap ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).sum := by
  rw [evalNodeWith_eq, hk, PoweringGate.evalWith_sum]

theorem evalNodeWith_prodPow {A : Type w} [CommSemiring A] (constMap : R → A) (varMap : σ → A)
    (C : PoweringCircuit R σ) {k : Fin C.numNodes} {s : R} {wires : List (Fin k.val × ℕ)}
    (hk : C.gates k = .prodPow s wires) :
    C.evalNodeWith constMap varMap k =
      constMap s * (wires.map fun p =>
        C.evalNodeWith constMap varMap
          ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ ^ p.snd).prod := by
  rw [evalNodeWith_eq, hk, PoweringGate.evalWith_prodPow]

/-- Semiring homomorphisms commute with `evalNodeWith` at every node. -/
theorem map_evalNodeWith {A B : Type*} [CommSemiring A] [CommSemiring B] (ψ : A →+* B)
    (constMap : R → A) (varMap : σ → A) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    ψ (C.evalNodeWith constMap varMap k) =
      C.evalNodeWith (ψ ∘ constMap) (ψ ∘ varMap) k := by
  induction k using C.node_induction with
  | step k ih =>
    rw [evalNodeWith_eq, PoweringGate.map_evalWith, evalNodeWith_eq]
    congr 1
    exact funext ih

section Semantics

variable [CommSemiring R]

/-- The formal multivariate polynomial computed at node `k` of `C`. -/
noncomputable def evalNode (C : PoweringCircuit R σ) (k : Fin C.numNodes) : MvPolynomial σ R :=
  C.evalNodeWith MvPolynomial.C MvPolynomial.X k

/-- The formal multivariate polynomial computed by `C` at its designated output node. -/
noncomputable def eval (C : PoweringCircuit R σ) : MvPolynomial σ R :=
  C.evalNode C.output

/-- Pointwise evaluation of node `k` of `C` at an assignment `x : σ → R`. -/
def evalAtNode (C : PoweringCircuit R σ) (x : σ → R) (k : Fin C.numNodes) : R :=
  C.evalNodeWith id x k

/-- Pointwise evaluation of `C` at an assignment `x : σ → R`. -/
def evalAt (C : PoweringCircuit R σ) (x : σ → R) : R :=
  C.evalAtNode x C.output

theorem eval_eq (C : PoweringCircuit R σ) : C.eval = C.evalNode C.output := by rfl

theorem evalAt_eq (C : PoweringCircuit R σ) (x : σ → R) :
    C.evalAt x = C.evalAtNode x C.output := by rfl

theorem evalNode_eq (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    C.evalNode k = (C.gates k).evalWith MvPolynomial.C MvPolynomial.X
      (fun j => C.evalNode ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) :=
  C.evalNodeWith_eq MvPolynomial.C MvPolynomial.X k

theorem evalNode_const (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R}
    (hk : C.gates k = .const c) : C.evalNode k = MvPolynomial.C c :=
  C.evalNodeWith_const MvPolynomial.C MvPolynomial.X hk

theorem evalNode_var (C : PoweringCircuit R σ) {k : Fin C.numNodes} {x : σ}
    (hk : C.gates k = .var x) : C.evalNode k = MvPolynomial.X x :=
  C.evalNodeWith_var MvPolynomial.C MvPolynomial.X hk

theorem evalNode_sum (C : PoweringCircuit R σ) {k : Fin C.numNodes} {c : R}
    {wires : List (Fin k.val × R)} (hk : C.gates k = .sum c wires) :
    C.evalNode k = MvPolynomial.C c + (wires.map fun p =>
      MvPolynomial.C p.snd * C.evalNode ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).sum :=
  C.evalNodeWith_sum MvPolynomial.C MvPolynomial.X hk

theorem evalNode_prodPow (C : PoweringCircuit R σ) {k : Fin C.numNodes} {s : R}
    {wires : List (Fin k.val × ℕ)} (hk : C.gates k = .prodPow s wires) :
    C.evalNode k = MvPolynomial.C s * (wires.map fun p =>
      C.evalNode ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ ^ p.snd).prod :=
  C.evalNodeWith_prodPow MvPolynomial.C MvPolynomial.X hk

theorem evalAtNode_eq (C : PoweringCircuit R σ) (x : σ → R) (k : Fin C.numNodes) :
    C.evalAtNode x k = (C.gates k).evalWith id x
      (fun j => C.evalAtNode x ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩) :=
  C.evalNodeWith_eq id x k

theorem evalAtNode_const (C : PoweringCircuit R σ) (x : σ → R) {k : Fin C.numNodes} {c : R}
    (hk : C.gates k = .const c) : C.evalAtNode x k = c :=
  C.evalNodeWith_const id x hk

theorem evalAtNode_var (C : PoweringCircuit R σ) (x : σ → R) {k : Fin C.numNodes} {v : σ}
    (hk : C.gates k = .var v) : C.evalAtNode x k = x v :=
  C.evalNodeWith_var id x hk

theorem evalAtNode_sum (C : PoweringCircuit R σ) (x : σ → R) {k : Fin C.numNodes} {c : R}
    {wires : List (Fin k.val × R)} (hk : C.gates k = .sum c wires) :
    C.evalAtNode x k = c + (wires.map fun p =>
      p.snd * C.evalAtNode x ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩).sum :=
  C.evalNodeWith_sum id x hk

theorem evalAtNode_prodPow (C : PoweringCircuit R σ) (x : σ → R) {k : Fin C.numNodes} {s : R}
    {wires : List (Fin k.val × ℕ)} (hk : C.gates k = .prodPow s wires) :
    C.evalAtNode x k = s * (wires.map fun p =>
      C.evalAtNode x ⟨p.fst.val, Nat.lt_trans p.fst.isLt k.isLt⟩ ^ p.snd).prod :=
  C.evalNodeWith_prodPow id x hk

/-- Evaluating `C.evalNode k` via `MvPolynomial.eval₂ φ x` agrees with `C.evalNodeWith φ x k`. -/
theorem eval₂_evalNode {A : Type w} [CommSemiring A] (φ : R →+* A) (x : σ → A)
    (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    MvPolynomial.eval₂ φ x (C.evalNode k) = C.evalNodeWith φ x k := by
  have h := C.map_evalNodeWith (MvPolynomial.eval₂Hom φ x) MvPolynomial.C MvPolynomial.X k
  simpa only [evalNode, MvPolynomial.coe_eval₂Hom, Function.comp_def,
    MvPolynomial.eval₂_C, MvPolynomial.eval₂_X] using h

/-- Evaluating `C.eval` via `MvPolynomial.eval₂ φ x` agrees with `C.evalNodeWith φ x C.output`. -/
theorem eval₂_eval {A : Type w} [CommSemiring A] (φ : R →+* A) (x : σ → A)
    (C : PoweringCircuit R σ) :
    MvPolynomial.eval₂ φ x C.eval = C.evalNodeWith φ x C.output :=
  C.eval₂_evalNode φ x C.output

/-- Evaluating `C.evalNode k` in any commutative `R`-algebra agrees with `evalNodeWith`. -/
theorem aeval_evalNode {A : Type w} [CommSemiring A] [Algebra R A] (x : σ → A)
    (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    MvPolynomial.aeval x (C.evalNode k) = C.evalNodeWith (algebraMap R A) x k :=
  C.eval₂_evalNode (algebraMap R A) x k

/-- Evaluating `C.eval` in any commutative `R`-algebra agrees with `evalNodeWith`. -/
theorem aeval_eval {A : Type w} [CommSemiring A] [Algebra R A] (x : σ → A)
    (C : PoweringCircuit R σ) :
    MvPolynomial.aeval x C.eval = C.evalNodeWith (algebraMap R A) x C.output :=
  C.eval₂_eval (algebraMap R A) x

/-- Evaluating `C.evalNode k` at `x : σ → R` agrees with pointwise evaluation `C.evalAtNode x k`. -/
@[simp] theorem eval_evalNode (x : σ → R) (C : PoweringCircuit R σ) (k : Fin C.numNodes) :
    MvPolynomial.eval x (C.evalNode k) = C.evalAtNode x k :=
  C.eval₂_evalNode (RingHom.id R) x k

/-- Evaluating `C.eval` at `x : σ → R` agrees with pointwise evaluation `C.evalAt x`. -/
@[simp] theorem eval_eval (x : σ → R) (C : PoweringCircuit R σ) :
    MvPolynomial.eval x C.eval = C.evalAt x :=
  C.eval_evalNode x C.output

end Semantics

end PoweringCircuit

end Cslib.Circuits.Arithmetic
