/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.CountingExponents
public import CslibFrontier.Computability.Complexity.FineGrained.RandomizedPowerTime
public import CslibFrontier.Computability.Complexity.FineGrained.CountingSparsificationUniform
public import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingQuantitative
public import CslibFrontier.Computability.Complexity.Problems.SAT.Declared
import CslibFrontier.Computability.Complexity.FineGrained.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingParametersPolyTime
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PolyTime

/-!
# Native search with an input-dependent counting budget

For a fixed width and inverse saving denominator, one deterministic multitape search computes
the disjoint sparse-leaf sum over the original declared variables. The certificate charges
the encoded input, including the unary declared size, and the supplied leaf computation.
Its round factor uses the power saving from [MITHardnessGroup2026SH, Lemma 2.2, §2.2].
A size-based power saving transfers to the occurring variable count for both counting
and decision after polynomial-time dense relabeling. For bounded-error decision, majority
amplification supplies sufficiently accurate leaf verifiers for a shared-seed search.

## Main results

* `cappedLeafCount_powerExpTime`: cap seeded leaf counts without raising the exponent power
  or the exact-count error.
* `polyBounded_nodeBound_powerBudget`: a polynomial bound on the encoded leaf formulas.
* `exists_computableInO_searchDeclared_powerBudget`: exact declared counting and separate time
  and workspace bounds from a certified leaf counter.
* `exists_computableInO_seededSearch_powerBudget` and
  `exists_computableInO_seededCount_powerBudget`: native shared-seed machines and error bounds
  for decision and declared-variable counting, respectively.
* `solvesWithErrorInPowerExpTime_of_powerBudgetLeaves` and
  `computesWithErrorInPowerExpTime_of_powerBudgetLeaves`: allocate a shared seed and combine
  leaf verifiers whose clocks, seed widths, and errors meet the sparsification bounds.
* `ComputableInPowerExpTime.SharpKSAT_numVars_of_size`: transfer a size-based power saving
  to a power saving in occurring variables.
* `DecidableInPowerExpTime.KSAT_numVars_of_size`: the decision transfer using positive
  answers from the same sparse-leaf traversal.
* `SolvesWithErrorInPowerExpTime.KSAT_numVars_of_size`: the bounded-error decision transfer
  using amplified leaf verifiers and a single shared seed.
* `ComputesWithErrorInPowerExpTime.SharpKSAT_numVars_of_size`: the bounded-error exact counting
  transfer using amplified and capped leaf counts.

## References

* [MITHardnessGroup2026SH], §2.2, Lemma 2.2 and Corollary 2.3.
-/

public section

namespace Cslib.Complexity.CountingSparsify

open Cslib.Logic.PL Cslib.Logic.PL.CNF.Sparsification Cslib.Logic.PL.ClauseSet.Sparsification
open Cslib.Logic.PL.CNF (validDeclaredInput validDeclaredInput_eq_true_iff)
open Turing.MultiTapeTM
open Sparsify (rounds rounds_add_one_le)

/-- Cap a seeded leaf counter at the number of assignments to its occurring variables.
The cap fits every answer, including on erroneous seeds. Correct answers stay correct, and
the native clock retains its exponent power. -/
theorem cappedLeafCount_powerExpTime {V : DeclaredCNF × List Bool → ℕ}
    {μ : DeclaredCNF × List Bool → ℕ} {p : ℝ} (hp : 0 ≤ p)
    (hV : ComputableInPowerExpTime V (encProd encDeclaredCNF encBits) encNat μ p) :
    let cap (x : DeclaredCNF × List Bool) := 2 ^ x.1.formula.numVars
    let W (x : DeclaredCNF × List Bool) := min (V x) (cap x)
    ComputableInPowerExpTime W (encProd encDeclaredCNF encBits) encNat μ p ∧
      (∀ x, W x ≤ cap x) ∧
      ∀ a n, acceptCount (fun x => W x != x.1.formula.modelCount) a n ≤
        acceptCount (fun x => V x != x.1.formula.modelCount) a n := by
  intro cap W
  refine ⟨?_, fun x => min_le_right _ _, ?_⟩
  · let encInput := encProd encDeclaredCNF encBits
    let encOutput := encProd encNat encNat
    have hcap : ComputableInPolyTime cap encInput encNat := by polytime [cap]
    have hmin : ComputableInPolyTime (fun x : ℕ × ℕ => min x.1 x.2) encOutput encNat :=
      ComputableInPolyTime.binary_min' (by polytime) (by polytime)
    obtain ⟨e, he⟩ := ComputableInExpTime.of_computableInPolyTime (μ := fun _ => 0) hcap
    obtain ⟨d, hd⟩ := ComputableInExpTime.of_computableInPolyTime (μ := fun _ => 0) hmin
    have hcap' : ComputableInPowerExpTime cap encInput encNat μ p :=
      ⟨0, e, by simpa only [Nat.cast_zero, zero_mul] using he⟩
    have hmin' : ComputableInPowerExpTime (fun x : ℕ × ℕ => min x.1 x.2)
        encOutput encNat (fun _ => 0) 0 :=
      ⟨0, d, by simpa only [Nat.cast_zero, zero_mul] using hd⟩
    simpa only [W, Function.comp_def, mul_zero, max_eq_left hp] using
      hmin'.comp (hV.prod hcap') (b := 0) (K := 0) (fun _ => by simp) le_rfl
  · intro a n
    unfold acceptCount
    apply Finset.card_le_card
    intro bits hbits
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, bne_iff_ne] at hbits ⊢
    intro heq
    apply hbits
    change min (V (a, List.ofFn bits)) (2 ^ a.formula.numVars) = a.formula.modelCount
    rw [heq, min_eq_left a.formula.modelCount_le_two_pow_numVars]

private abbrev budget {C : Type} (d : ℕ) (p : C × ℕ) :=
  countingPowerBudget d p.2

private abbrev base {C : Type} (k d : ℕ) (p : C × ℕ) :=
  countingThresholdBase k (budget d p)

private theorem depth_polyBounded {C : Type} (encC : C ↪ List Bool)
    {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    PolyBounded (fun x : C × ℕ × CNF ℕ => (encProd encC (encProd encUnary encCNF) x).length)
      (fun x => countingDepthCoeff k (base k d (x.1, x.2.1))) := by
  have hB (n : ℕ) : countingPowerBudget d n ≤ 2 * (n + 1) :=
    (Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)).trans
      (Nat.pow_clog_le_mul (by decide) (Nat.succ_ne_zero _))
  obtain ⟨A, hA⟩ := exists_countingThresholdBase_le_mul_clog hk
  have hM (p : C × ℕ) : base k d p ≤ A * budget d p * (Nat.clog 2 (budget d p) + 1) :=
    hA _ (one_le_countingPowerBudget d p.2)
  have hD (p : C × ℕ) : countingDepthCoeff k (base k d p) ≤
      countingBChoiceCoeff k * (base k d p) ^ (k - 2) :=
    countingDepthCoeff_le_mul_pow ((by decide : 1 ≤ 2).trans (two_le_countingThresholdBase _ _))
  growth_poly [hD, hM, hB]

/-- The bit length bound for each active leaf formula is polynomial in the full encoded input,
including its unary declared variable count. -/
theorem polyBounded_nodeBound_powerBudget {C : Type} (encC : C ↪ List Bool)
    {k : ℕ} (hk : 2 ≤ k) (d : ℕ) :
    PolyBounded (fun x => (encProd encC (encProd encUnary encCNF) x).length)
      (fun (_, declared, formula) => nodeBound k
        (countingDepthCoeff k (countingThresholdBase k (countingPowerBudget d declared)))
        formula) :=
  nodeBound_polyBounded k (φ := fun x => x.2.2) (by growth_poly) (depth_polyBounded encC hk d)

private theorem rounds_bound {d : ℕ} (hd : 1 ≤ d) {φ : CNF ℕ} {n : ℕ}
    (hn : φ.numVars ≤ n) :
    ((rounds (countingPowerBudget d n) φ + 1 : ℕ) : ℝ) ≤
      5 * 2 ^ (3 * (n + 1 : ℝ) ^ (1 - (d : ℝ)⁻¹)) := by
  have hq : ((φ.numVars / countingPowerBudget d n : ℕ) : ℝ) ≤
      3 * (n + 1 : ℝ) ^ (1 - (d : ℝ)⁻¹) :=
    (Nat.cast_le.mpr ((Nat.div_le_div_right hn).trans (Nat.le_succ _))).trans
      (countingPowerBudget_quotient_le hd n)
  calc ((rounds (countingPowerBudget d n) φ + 1 : ℕ) : ℝ)
      ≤ ((5 * 2 ^ (φ.numVars / countingPowerBudget d n) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (rounds_add_one_le _ _)
    _ = 5 * (2 : ℝ) ^ ((φ.numVars / countingPowerBudget d n : ℕ) : ℝ) := by
        push_cast
        rw [Real.rpow_natCast]
    _ ≤ 5 * 2 ^ (3 * (n + 1 : ℝ) ^ (1 - (d : ℝ)⁻¹)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two hq) (by norm_num)

private abbrev declaredSearch {C : Type} (k d : ℕ) (g : (C × ℕ) × CNF ℕ → ℕ)
    (x : C × ℕ × CNF ℕ) : ℕ :=
  searchDeclaredWith Prod.snd (base k d) (budget d) k k g (x.1, x.2.1) x.2.2

private theorem declaredSearch_resources {C : Type} (encC : C ↪ List Bool)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    {g t s : (C × ℕ) × CNF ℕ → ℕ} {R Q : C × ℕ × CNF ℕ → ℕ}
    (hcounter : ComputableInOWithOutput g (encProd (encProd encC encUnary) encCNF) encNat t s)
    (hcap : ∀ (p : C × ℕ) (ψ : CNF ℕ),
      let (_, declared) := p
      let M := countingThresholdBase k (countingPowerBudget d declared)
      (∀ c ∈ ψ, c.length ≤ k) → isSparse (countingThreshold M) k ψ = true →
      ψ.vars.toFinset ⊆ Finset.range declared → ψ.length ≤ occBound k M * declared + 1 →
      g (p, ψ) ≤ 2 ^ ψ.numVars)
    (hresources : ∀ (x : C × ℕ × CNF ℕ) (ψ : CNF ℕ),
      let (context, declared, formula) := x
      let M := countingThresholdBase k (countingPowerBudget d declared)
      (∀ c ∈ ψ, c.length ≤ k) → isSparse (countingThreshold M) k ψ = true →
      ψ.vars.toFinset ⊆ Finset.range declared → ψ.length ≤ occBound k M * declared + 1 →
      (encCNF ψ).length ≤ nodeBound k (countingDepthCoeff k M) formula →
      t ((context, declared), ψ) ≤ R x ∧ s ((context, declared), ψ) ≤ Q x) :
    let encInput := encProd encC (encProd encUnary encCNF)
    ∃ (T S : C × ℕ × CNF ℕ → ℕ) (c e : ℕ),
      ComputableInOWithOutput (declaredSearch k d g) encInput encNat T S ∧
      (PolyBounded (fun x => (encInput x).length) Q →
        PolyBounded (fun x => (encInput x).length) S) ∧
      ∀ x, let (_, declared, _) := x
        (T x : ℝ) ≤ 6 * 2 ^ (3 * (declared + 1 : ℝ) ^ (1 - (d : ℝ)⁻¹)) *
          (c * (((encInput x).length : ℝ) + 1) ^ e + R x) := by
  intro encInput
  have hB : ComputableInPolyTime (budget (C := C) d) (encProd encC encUnary) encNat :=
    (computableInPolyTime_countingPowerBudget d).comp (by polytime)
  have hθ : ComputableInPolyTime
      (fun x : (C × ℕ) × ℕ × ℕ => decide (countingThreshold (base k d x.1) x.2.1 ≤ x.2.2))
      (encProd (encProd encC encUnary) (encProd encUnary encUnary)) encBool :=
    computableInPolyTime_countingThreshold_le_binary.comp
      ((((computableInPolyTime_countingThresholdBase k).comp hB).comp (by polytime)).prod
        (by polytime))
  have hM2 (p : C × ℕ) : 2 ≤ base k d p := two_le_countingThresholdBase _ _
  have hK : 1 ≤ k := by omega
  have hM (p : C × ℕ) : 1 ≤ base k d p := (by decide : 1 ≤ 2).trans (hM2 p)
  have htree (p : C × ℕ) := countingTreeBound_countingThresholdBase hK
    (one_le_countingPowerBudget d p.2)
  have hvars (x : C × ℕ × CNF ℕ) (hx : validDeclaredInput k x.2.1 x.2.2 = true) :
      x.2.2.numVars ≤ x.2.1 := by
    simpa only [CNF.numVars, Finset.card_range] using
      Finset.card_le_card (validDeclaredInput_eq_true_iff.mp hx).2
  have hleaf (x : C × ℕ × CNF ℕ) (hx : validDeclaredInput k x.2.1 x.2.2 = true) (i : ℕ) :
      let p := (x.1, x.2.1)
      let st := (step (base k d p) k (fun ψ => g (p, ψ)))^[i] (init k x.2.2)
      st.stack.isEmpty = false ∧ isSparse (countingThreshold (base k d p)) k (st.stack.headD []) =
        true →
      let ψ := st.stack.headD []
      g (p, ψ) ≤ 2 ^ ψ.numVars ∧ t (p, ψ) ≤ R x ∧ s (p, ψ) ≤ Q x := by
    intro p st hactive ψ
    obtain ⟨hw, hv, _, hl, hlen⟩ := (iterate_step_prefix_bounds
      (hM p) hK (hM2 p) le_rfl (htree p) (fun ψ => g (p, ψ)) x.2.2 i).2.2.2 hactive
    have hsupport := hv.trans (validDeclaredInput_eq_true_iff.mp hx).2
    have hclause := hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (hvars x hx)) 1)
    exact ⟨hcap p ψ hw hactive.2 hsupport hclause,
      hresources x ψ hw hactive.2 hsupport hclause hlen⟩
  obtain ⟨c, e, hc, hs⟩ := exists_computableInO_searchDeclaredWith (MOf := base k d) hB hθ
    hM hK hM2 le_rfl htree (depth_polyBounded encC hk d) hcounter
    (fun x hx i _ hi => (hleaf x hx i hi).1)
    (fun x hx i _ hi => (hleaf x hx i hi).2.1)
    (fun x hx i _ hi => (hleaf x hx i hi).2.2)
  refine ⟨_, _, c, e, hc, hs, ?_⟩
  rintro ⟨context, declared, formula⟩
  let x : C × ℕ × CNF ℕ := (context, declared, formula)
  let W := c * ((encInput x).length + 1) ^ e
  let Y : ℝ := 2 ^ (3 * (declared + 1 : ℝ) ^ (1 - (d : ℝ)⁻¹))
  let E : ℝ := (W : ℝ) + R x
  have hY : 1 ≤ Y := Real.one_le_rpow one_le_two (by positivity)
  have hE : 0 ≤ E := add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hfirst : (W : ℝ) ≤ Y * E :=
    (le_add_of_nonneg_right (Nat.cast_nonneg (R x))).trans (le_mul_of_one_le_left hE hY)
  have hE_eq : E = (c : ℝ) * (((encInput x).length : ℝ) + 1) ^ e + R x := by
    dsimp only [E, W]
    push_cast
    rfl
  change ((W + (if validDeclaredInput k declared formula then
    (rounds (budget d (context, declared)) formula + 1) * (W + R x) else 0) : ℕ) : ℝ) ≤ 6 * Y * _
  rw [← hE_eq]
  split_ifs with hx
  · have hr : ((rounds (budget d (context, declared)) formula + 1 : ℕ) : ℝ) ≤ 5 * Y :=
      rounds_bound hd (hvars x hx)
    push_cast at hr ⊢
    nlinarith [show (W : ℝ) + R x = E from rfl]
  · rw [Nat.add_zero]
    nlinarith [mul_nonneg (zero_le_one.trans hY) hE]

/-- For unary declared variable counts, a fixed power budget gives a native counter from
a certified leaf counter exact on sparse, supported leaves. The time bound holds on all inputs:
a polynomial-time guard rejects invalid formulas before incurring traversal costs. Workspace is
polynomial whenever the leaf workspace allowance is polynomial. -/
theorem exists_computableInO_searchDeclared_powerBudget {C : Type} (encC : C ↪ List Bool)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    {g t s : (C × ℕ) × CNF ℕ → ℕ} {R Q : C × ℕ × CNF ℕ → ℕ}
    (hcounter : ComputableInOWithOutput g (encProd (encProd encC encUnary) encCNF) encNat t s)
    (hcorrect : ∀ (p : C × ℕ) (ψ : CNF ℕ),
      let (_, declared) := p
      let M := countingThresholdBase k (countingPowerBudget d declared)
      (∀ c ∈ ψ, c.length ≤ k) → isSparse (countingThreshold M) k ψ = true →
      ψ.vars.toFinset ⊆ Finset.range declared → ψ.length ≤ occBound k M * declared + 1 →
      g (p, ψ) = ψ.modelCount)
    (hresources : ∀ (x : C × ℕ × CNF ℕ) (ψ : CNF ℕ),
      let (context, declared, formula) := x
      let M := countingThresholdBase k (countingPowerBudget d declared)
      (∀ c ∈ ψ, c.length ≤ k) → isSparse (countingThreshold M) k ψ = true →
      ψ.vars.toFinset ⊆ Finset.range declared → ψ.length ≤ occBound k M * declared + 1 →
      (encCNF ψ).length ≤ nodeBound k (countingDepthCoeff k M) formula →
      t ((context, declared), ψ) ≤ R x ∧ s ((context, declared), ψ) ≤ Q x) :
    let encInput := encProd encC (encProd encUnary encCNF)
    ∃ (count T S : C × ℕ × CNF ℕ → ℕ) (c e : ℕ),
      ComputableInOWithOutput count encInput encNat T S ∧
      (PolyBounded (fun x => (encInput x).length) Q →
        PolyBounded (fun x => (encInput x).length) S) ∧
      (∀ x, let (_, declared, formula) := x
        count x = if validDeclaredInput k declared formula then
          formula.modelCountOn (Finset.range declared) else 0) ∧
      ∀ x, let (_, declared, _) := x
        (T x : ℝ) ≤ 6 * 2 ^ (3 * (declared + 1 : ℝ) ^ (1 - (d : ℝ)⁻¹)) *
          (c * (((encInput x).length : ℝ) + 1) ^ e + R x) := by
  intro encInput
  obtain ⟨T, S, c, e, h, hs, ht⟩ := declaredSearch_resources encC hk hd
    (g := g) (t := t) (s := s) (R := R) (Q := Q) hcounter
    (fun p ψ hw hsp hsub hlen => by
      rw [hcorrect p ψ hw hsp hsub hlen]
      exact CNF.modelCount_le_two_pow_numVars ψ) hresources
  refine ⟨declaredSearch k d g, T, S, c, e, h, hs, ?_, ht⟩
  rintro ⟨context, declared, formula⟩
  have hK : 1 ≤ k := by omega
  have hM2 := two_le_countingThresholdBase k (countingPowerBudget d declared)
  exact searchDeclaredWith_eq_ite_modelCountOn_of_normalized
    (NOf := Prod.snd) (MOf := base k d) (BOf := budget d) (p := (context, declared)) (g := g)
    ((by decide : 1 ≤ 2).trans hM2) hK hM2 le_rfl
    (countingTreeBound_countingThresholdBase hK (one_le_countingPowerBudget d declared))
    (fun ψ _ hw hsp hsub hlen => hcorrect _ ψ hw hsp hsub hlen) formula

private abbrev seededLeaf (width : DeclaredCNF → ℕ) (V : DeclaredCNF × List Bool → ℕ)
    (x : (List Bool × ℕ) × CNF ℕ) : ℕ :=
  let a : DeclaredCNF := ⟨x.1.2, x.2⟩
  V (a, x.1.1.take (width a))

private abbrev seededCount (k d : ℕ) (width : DeclaredCNF → ℕ)
    (V : DeclaredCNF × List Bool → ℕ) (p : DeclaredCNF × List Bool) : ℕ :=
  declaredSearch k d (seededLeaf width V) (p.2, p.1.numVars, p.1.formula)

private theorem seededSearch_resources {γ : Type} {encOut : γ ↪ List Bool}
    {readout : ℕ → γ} (hreadout : ComputableInPolyTime readout encNat encOut)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    {width : DeclaredCNF → ℕ} {V : DeclaredCNF × List Bool → ℕ}
    {Tw Sw : DeclaredCNF → ℕ} {Tv Sv : DeclaredCNF × List Bool → ℕ}
    (hwidth : ComputableInOWithOutput width encDeclaredCNF encUnary Tw Sw)
    (hV : ComputableInOWithOutput V (encProd encDeclaredCNF encBits) encNat Tv Sv)
    (hcap : ∀ p, V p ≤ 2 ^ p.1.formula.numVars)
    {R Q : DeclaredCNF × List Bool → ℕ}
    (hresources : ∀ (seed : List Bool) (a : DeclaredCNF) (ψ : CNF ℕ),
      let M := countingThresholdBase k (countingPowerBudget d a.numVars)
      let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
      let leafSize := (encProd encDeclaredCNF encBits (leaf, seed)).length
      let query := (leaf, seed.take (width leaf))
      (∀ c ∈ ψ, c.length ≤ k) → isSparse (countingThreshold M) k ψ = true →
      ψ.vars.toFinset ⊆ Finset.range a.numVars → ψ.length ≤ occBound k M * a.numVars + 1 →
      (encCNF ψ).length ≤ nodeBound k (countingDepthCoeff k M) a.formula →
      20 * leafSize + Tw leaf + Tv query ≤ R (a, seed) ∧
      20 * leafSize + Sw leaf + Sv query ≤ Q (a, seed)) :
    let encInput := encProd encDeclaredCNF encBits
    ∃ (T S : DeclaredCNF × List Bool → ℕ) (c e : ℕ),
      ComputableInOWithOutput (readout ∘ seededCount k d width V) encInput encOut T S ∧
      ∀ p, (T p : ℝ) ≤ 6 * 2 ^ (3 * (p.1.numVars + 1 : ℝ) ^ (1 - (d : ℝ)⁻¹)) *
        (c * (((encInput p).length : ℝ) + 1) ^ e + R p) := by
  intro encInput
  let encContext := encProd encBits encUnary
  let encLeaf := encProd encContext encCNF
  let input (x : (List Bool × ℕ) × CNF ℕ) : DeclaredCNF :=
    let ((_, declared), formula) := x
    ⟨declared, formula⟩
  let seed (x : (List Bool × ℕ) × CNF ℕ) := x.1.1
  let query (x : (List Bool × ℕ) × CNF ℕ) :=
    (input x, (seed x).take (width (input x)))
  let g := seededLeaf width V
  have hinput : ComputableInOWithOutput input encLeaf encDeclaredCNF
      (fun x => 2 * (encLeaf x).length) (fun x => 2 * (encLeaf x).length) := by
    have hctx := ComputableInOWithOutput.fst encContext encCNF
    have hf := ComputableInOWithOutput.snd encContext encCNF
    simpa only [two_mul] using (hctx.snd'.prod hf).of_enc_eq (g := input) fun _ => rfl
  have hseed : ComputableInOWithOutput seed encLeaf encBits
      (fun x => (encLeaf x).length) (fun x => (encLeaf x).length) :=
    (ComputableInOWithOutput.fst encContext encCNF).fst'
  have htake := ComputableInOWithOutput.of_linear ComputableInDegree.bitsTake
  have hquery := hinput.prod (htake.comp_linear (hseed.prod (hwidth.comp hinput)))
  have hg : ComputableInOWithOutput g encLeaf encNat
      (fun x => 5 * (encLeaf x).length + Tw (input x) + Tv (query x))
      (fun x => 5 * (encLeaf x).length + Sw (input x) + Sv (query x)) := by
    convert hV.comp hquery using 1 <;> funext x <;> dsimp [query] <;> omega
  let toSearch (p : DeclaredCNF × List Bool) :=
    (p.2, p.1.numVars, p.1.formula)
  let fromSearch (x : List Bool × ℕ × CNF ℕ) : DeclaredCNF × List Bool :=
    let (seed, declared, formula) := x
    (⟨declared, formula⟩, seed)
  obtain ⟨Tc, Sc, c, e, hcount, _, htime⟩ := declaredSearch_resources encBits hk hd
    (R := R ∘ fromSearch) (Q := Q ∘ fromSearch) hg
    (fun p ψ _ _ _ _ => hcap (query (p, ψ))) (by
      rintro ⟨seed, declared, formula⟩ ψ hw hs hv hl hlen
      have h := hresources seed ⟨declared, formula⟩ ψ hw hs hv hl hlen
      have hsize : 5 * (encLeaf ((seed, declared), ψ)).length ≤
          20 * (encInput (⟨declared, ψ⟩, seed)).length := by
        enc_len [encLeaf, encContext, encInput, encDeclaredCNF_apply, encDeclaredCNFFields]
      exact ⟨(Nat.add_le_add_right (Nat.add_le_add_right hsize _) _).trans h.1,
        (Nat.add_le_add_right (Nat.add_le_add_right hsize _) _).trans h.2⟩)
  have hunpack : ComputableInOWithOutput (fun a : DeclaredCNF => (a.numVars, a.formula))
      encDeclaredCNF (encProd encUnary encCNF) (fun a => (encDeclaredCNF a).length)
      (fun a => (encDeclaredCNF a).length) := ComputableInOWithOutput.of_eq fun _ => rfl
  have hprep : ComputableInOWithOutput toSearch encInput (encProd encBits (encProd encUnary encCNF))
      (fun p => 2 * (encInput p).length) (fun p => 2 * (encInput p).length) := by
    simpa only [two_mul, toSearch, Function.comp_apply] using
      (ComputableInOWithOutput.snd encDeclaredCNF encBits).prod
        (hunpack.comp_linear (ComputableInOWithOutput.fst encDeclaredCNF encBits))
  obtain ⟨b, _, hdecode⟩ := hreadout.exists_degree
  let E := max e (max b 1)
  refine ⟨_, _, c * 2 ^ e + 3, E, (hdecode.inO.comp hcount).comp hprep, ?_⟩
  intro p
  let L : ℝ := (encInput p).length + 1
  let factor : ℝ := 6 * 2 ^ (3 * (p.1.numVars + 1 : ℝ) ^ (1 - (d : ℝ)⁻¹))
  let x := toSearch p
  have hL : 1 ≤ L := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hfactor : 1 ≤ factor := by
    have : (1 : ℝ) ≤ 2 ^ (3 * (p.1.numVars + 1 : ℝ) ^ (1 - (d : ℝ)⁻¹)) :=
      Real.one_le_rpow one_le_two (by positivity)
    dsimp only [factor]; linarith
  have hM2 := two_le_countingThresholdBase k (countingPowerBudget d p.1.numVars)
  have hK : 1 ≤ k := by omega
  have hlen := length_encNat_searchDeclaredWith_le
    (NOf := Prod.snd) (MOf := base k d) (BOf := budget d) (p := (p.2, p.1.numVars))
    hK hM2 le_rfl
    (countingTreeBound_countingThresholdBase hK (one_le_countingPowerBudget d p.1.numVars))
    g p.1.formula
  have hnative : ((encProd encBits (encProd encUnary encCNF) x).length + 1 : ℕ) ≤
      2 * ((encInput p).length + 1) := by
    enc_len [x, toSearch, encInput, encDeclaredCNF_apply, encDeclaredCNFFields]
  have hnum : p.1.numVars + 2 ≤ (encInput p).length + 1 := by
    enc_len [encInput, encDeclaredCNF_apply, encDeclaredCNFFields]
  have hLpow : L ≤ L ^ E := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ E by omega)
  have hreadoutClock : ((encNat (declaredSearch k d g x)).length + 1 : ℝ) ^ b ≤ L ^ E := calc
    _ ≤ L ^ b := by
      gcongr; dsimp only [L, declaredSearch]
      exact_mod_cast (Nat.add_le_add_right hlen 1).trans hnum
    _ ≤ L ^ E := pow_le_pow_right₀ hL (by omega)
  have hpoly : (c : ℝ) * ((encProd encBits (encProd encUnary encCNF) x).length + 1 : ℝ) ^ e ≤
      (c : ℝ) * 2 ^ e * L ^ E := calc
    _ ≤ (c : ℝ) * (2 * L) ^ e := by gcongr; dsimp only [L]; exact_mod_cast hnative
    _ = (c : ℝ) * 2 ^ e * L ^ e := by rw [mul_pow, mul_assoc]
    _ ≤ (c : ℝ) * 2 ^ e * L ^ E := by gcongr; exact le_max_left e _
  have ht : (Tc x : ℝ) ≤ factor *
      (c * ((encProd encBits (encProd encUnary encCNF) x).length + 1 : ℝ) ^ e + R p) := htime x
  have hsearch : (Tc x : ℝ) ≤ factor * ((c : ℝ) * 2 ^ e * L ^ E + R p) :=
    ht.trans (by gcongr)
  change ((2 * (encInput p).length + (Tc x +
    ((encNat (declaredSearch k d g x)).length + 1) ^ b) : ℕ) : ℝ) ≤
    factor * (((c * 2 ^ e + 3 : ℕ) : ℝ) * L ^ E + R p)
  push_cast
  nlinarith [show ((encInput p).length : ℝ) ≤ L ^ E by dsimp only [L]; linarith,
    pow_nonneg (zero_le_one.trans hL) E]

/-- Compile a declared-variable verifier with a shared seed into the power-budget search.
The machine truncates the shared seed to the width requested by each leaf and tests the search
output for positivity. The clock includes the framed seed length and the allowance for computing
a leaf width and running the leaf verifier. Invalid declared formulas are rejected, and on valid
formulas the error fraction is bounded by the leaf error times the leaf-count bound. -/
theorem exists_computableInO_seededSearch_powerBudget {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    {width : DeclaredCNF → ℕ} {V : DeclaredCNF × List Bool → Bool}
    {Tw Sw : DeclaredCNF → ℕ} {Tv Sv : DeclaredCNF × List Bool → ℕ}
    (hwidth : ComputableInOWithOutput width encDeclaredCNF encUnary Tw Sw)
    (hV : ComputableInOWithOutput V (encProd encDeclaredCNF encBits) encBool Tv Sv)
    {R Q : DeclaredCNF × List Bool → ℕ}
    (hresources : ∀ (seed : List Bool) (a : DeclaredCNF) (ψ : CNF ℕ),
      let M := countingThresholdBase k (countingPowerBudget d a.numVars)
      let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
      let leafSize := (encProd encDeclaredCNF encBits (leaf, seed)).length
      let query := (leaf, seed.take (width leaf))
      (∀ c ∈ ψ, c.length ≤ k) → isSparse (countingThreshold M) k ψ = true →
      ψ.vars.toFinset ⊆ Finset.range a.numVars → ψ.length ≤ occBound k M * a.numVars + 1 →
      (encCNF ψ).length ≤ nodeBound k (countingDepthCoeff k M) a.formula →
      20 * leafSize + Tw leaf + Tv query ≤ R (a, seed) ∧
      20 * leafSize + Sw leaf + Sv query ≤ Q (a, seed)) :
    let encInput := encProd encDeclaredCNF encBits
    ∃ (verify : DeclaredCNF × List Bool → Bool) (T S : DeclaredCNF × List Bool → ℕ) (c e : ℕ),
      ComputableInOWithOutput verify encInput encBool T S ∧
      (∀ p, (T p : ℝ) ≤ 6 * 2 ^ (3 * (p.1.numVars + 1 : ℝ) ^ (1 - (d : ℝ)⁻¹)) *
        (c * (((encInput p).length : ℝ) + 1) ^ e + R p)) ∧
      (∀ p, validDeclaredInput k p.1.numVars p.1.formula = false → verify p = false) ∧
      ∀ (a : DeclaredCNF) (n : ℕ) (ε : ℝ), 0 ≤ ε →
        validDeclaredInput k a.numVars a.formula = true →
        (∀ ψ : CNF ℕ,
          let M := countingThresholdBase k (countingPowerBudget d a.numVars)
          let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
          CountingNormalized k ψ → (∀ c ∈ ψ, c.length ≤ k) →
          isSparse (countingThreshold M) k ψ = true →
          ψ.vars.toFinset ⊆ Finset.range a.numVars → ψ.length ≤ occBound k M * a.numVars + 1 →
          (encCNF ψ).length ≤ nodeBound k (countingDepthCoeff k M) a.formula →
          width leaf ≤ n ∧
            (acceptCount (fun p => V p != decide (0 < p.1.formula.modelCount))
              leaf (width leaf) : ℝ) ≤ ε * (2 : ℝ) ^ width leaf) →
        (acceptCount (fun p => verify p !=
          decide (0 < p.1.formula.modelCount)) a n : ℝ) ≤
          (2 : ℝ) ^ (a.formula.numVars / countingPowerBudget d a.numVars + 1) *
            (ε * (2 : ℝ) ^ n) := by
  intro encInput
  have hnat : ComputableInOWithOutput Bool.toNat encBool encNat
      (fun x => (encBool x).length) (fun x => (encBool x).length) :=
    ComputableInOWithOutput.of_linear (ComputableInDegree.of_finite Bool.toNat)
  obtain ⟨T, S, c, e, ht, hclock⟩ := seededSearch_resources ComputableInPolyTime.binary_pos
    hk hd hwidth (hnat.comp_linear hV)
    (fun p => (Bool.toNat_le (V p)).trans Nat.one_le_two_pow) hresources
  let verify (p : DeclaredCNF × List Bool) :=
    decide (0 < seededCount k d width (Bool.toNat ∘ V) p)
  refine ⟨verify, T, S, c, e, ht, hclock, ?_, ?_⟩
  · intro p ha
    simp only [verify, seededCount, declaredSearch, searchDeclaredWith_eq_ite_mul, ha,
      Bool.false_eq_true, ite_false, lt_self_iff_false, decide_false]
  · intro a n ε hε ha hleaf
    obtain ⟨hw, hv⟩ := validDeclaredInput_eq_true_iff.mp ha
    have hK : 1 ≤ k := by omega
    have hM2 := two_le_countingThresholdBase k (countingPowerBudget d a.numVars)
    have hvars : a.formula.numVars ≤ a.numVars := by
      simpa only [CNF.numVars, Finset.card_range] using Finset.card_le_card hv
    let W (p : CNF ℕ × List Bool) := decide (0 < search
      (countingThresholdBase k (countingPowerBudget d a.numVars)) k k
      (countingPowerBudget d a.numVars) (fun ψ =>
        (V (⟨a.numVars, ψ⟩, p.2.take (width ⟨a.numVars, ψ⟩))).toNat) p.1) !=
      decide (0 < p.1.modelCount)
    have hW := acceptCount_search_pos_error_le ((by decide : 1 ≤ 2).trans hM2) hK hM2 le_rfl
      (countingTreeBound_countingThresholdBase hK (one_le_countingPowerBudget d a.numVars)) hw
      (fun p => (V (⟨a.numVars, p.1⟩, p.2)).toNat) (fun ψ => width ⟨a.numVars, ψ⟩)
      n hε (by
        intro ψ hnorm hw hsp hsub hl hlen
        obtain ⟨hwidth', herr⟩ := hleaf ψ hnorm hw hsp (hsub.trans hv)
          (hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hvars) 1)) hlen
        refine ⟨hwidth', ?_⟩
        have hcountEq : acceptCount (fun p : CNF ℕ × List Bool =>
            decide (0 < (V (⟨a.numVars, p.1⟩, p.2)).toNat) != decide (0 < p.1.modelCount))
            ψ (width ⟨a.numVars, ψ⟩) =
            acceptCount (fun p => V p != decide (0 < p.1.formula.modelCount))
              ⟨a.numVars, ψ⟩ (width ⟨a.numVars, ψ⟩) := by
          unfold acceptCount
          congr 1
          ext bits
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          cases V (⟨a.numVars, ψ⟩, List.ofFn bits) <;> rfl
        rw [hcountEq]
        exact herr)
    have hcongr : acceptCount (fun p => verify p !=
        decide (0 < p.1.formula.modelCount)) a n = acceptCount W a.formula n := by
      unfold acceptCount
      congr 1
      ext bits
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, verify, seededCount, declaredSearch,
        searchDeclaredWith_eq_ite_mul, ha, ↓reduceIte, CanonicallyOrderedAdd.mul_pos,
        Nat.two_pow_pos, W, seededLeaf, Function.comp_apply, base, budget]
    rw [hcongr]
    exact hW

/-- Run the native power-budget search with shared-seed verifiers for occurring-variable
counts. Leaf values must fit their occurring-variable count bounds, including on incorrect
answers. The search returns a declared-variable count, or zero on an invalid formula.
The error on valid formulas is at most the per-leaf error times the leaf-count bound. -/
theorem exists_computableInO_seededCount_powerBudget {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    {width : DeclaredCNF → ℕ} {V : DeclaredCNF × List Bool → ℕ}
    {Tw Sw : DeclaredCNF → ℕ} {Tv Sv : DeclaredCNF × List Bool → ℕ}
    (hwidth : ComputableInOWithOutput width encDeclaredCNF encUnary Tw Sw)
    (hV : ComputableInOWithOutput V (encProd encDeclaredCNF encBits) encNat Tv Sv)
    (hcap : ∀ p, V p ≤ 2 ^ p.1.formula.numVars)
    {R Q : DeclaredCNF × List Bool → ℕ}
    (hresources : ∀ (seed : List Bool) (a : DeclaredCNF) (ψ : CNF ℕ),
      let M := countingThresholdBase k (countingPowerBudget d a.numVars)
      let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
      let leafSize := (encProd encDeclaredCNF encBits (leaf, seed)).length
      let query := (leaf, seed.take (width leaf))
      (∀ c ∈ ψ, c.length ≤ k) → isSparse (countingThreshold M) k ψ = true →
      ψ.vars.toFinset ⊆ Finset.range a.numVars → ψ.length ≤ occBound k M * a.numVars + 1 →
      (encCNF ψ).length ≤ nodeBound k (countingDepthCoeff k M) a.formula →
      20 * leafSize + Tw leaf + Tv query ≤ R (a, seed) ∧
      20 * leafSize + Sw leaf + Sv query ≤ Q (a, seed)) :
    let encInput := encProd encDeclaredCNF encBits
    ∃ (verify : DeclaredCNF × List Bool → ℕ) (T S : DeclaredCNF × List Bool → ℕ) (c e : ℕ),
      ComputableInOWithOutput verify encInput encNat T S ∧
      (∀ p, (T p : ℝ) ≤ 6 * 2 ^ (3 * (p.1.numVars + 1 : ℝ) ^ (1 - (d : ℝ)⁻¹)) *
        (c * (((encInput p).length : ℝ) + 1) ^ e + R p)) ∧
      (∀ p, validDeclaredInput k p.1.numVars p.1.formula = false → verify p = 0) ∧
      ∀ (a : DeclaredCNF) (n : ℕ) (ε : ℝ), 0 ≤ ε →
        validDeclaredInput k a.numVars a.formula = true →
        (∀ ψ : CNF ℕ,
          let M := countingThresholdBase k (countingPowerBudget d a.numVars)
          let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
          CountingNormalized k ψ → (∀ c ∈ ψ, c.length ≤ k) →
          isSparse (countingThreshold M) k ψ = true →
          ψ.vars.toFinset ⊆ Finset.range a.numVars → ψ.length ≤ occBound k M * a.numVars + 1 →
          (encCNF ψ).length ≤ nodeBound k (countingDepthCoeff k M) a.formula →
          width leaf ≤ n ∧
            (acceptCount (fun p => V p != p.1.formula.modelCount)
              leaf (width leaf) : ℝ) ≤ ε * (2 : ℝ) ^ width leaf) →
        (acceptCount (fun p => verify p !=
          p.1.formula.modelCountOn (Finset.range p.1.numVars)) a n : ℝ) ≤
          (2 : ℝ) ^ (a.formula.numVars / countingPowerBudget d a.numVars + 1) *
            (ε * (2 : ℝ) ^ n) := by
  intro encInput
  obtain ⟨T, S, c, e, ht, hclock⟩ :=
    seededSearch_resources ComputableInPolyTime.id' hk hd hwidth hV hcap hresources
  refine ⟨seededCount k d width V, T, S, c, e, ht, hclock, ?_, ?_⟩
  · intro p ha
    simp only [seededCount, declaredSearch, searchDeclaredWith_eq_ite_mul, ha,
      Bool.false_eq_true, ite_false]
  · intro a n ε hε ha hleaf
    obtain ⟨hw, hv⟩ := validDeclaredInput_eq_true_iff.mp ha
    have hK : 1 ≤ k := by omega
    have hM2 := two_le_countingThresholdBase k (countingPowerBudget d a.numVars)
    have hvars : a.formula.numVars ≤ a.numVars := by
      simpa only [CNF.numVars, Finset.card_range] using Finset.card_le_card hv
    let W (p : CNF ℕ × List Bool) := search
      (countingThresholdBase k (countingPowerBudget d a.numVars)) k k
      (countingPowerBudget d a.numVars) (fun ψ =>
        V (⟨a.numVars, ψ⟩, p.2.take (width ⟨a.numVars, ψ⟩))) p.1 != p.1.modelCount
    have hW := acceptCount_search_error_le ((by decide : 1 ≤ 2).trans hM2) hK hM2 le_rfl
      (countingTreeBound_countingThresholdBase hK (one_le_countingPowerBudget d a.numVars)) hw
      (fun p => V (⟨a.numVars, p.1⟩, p.2)) (fun ψ => width ⟨a.numVars, ψ⟩)
      n hε (by
        intro ψ hnorm hw hsp hsub hl hlen
        exact hleaf ψ hnorm hw hsp (hsub.trans hv)
          (hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hvars) 1)) hlen)
    have hcongr : acceptCount (fun p => seededCount k d width V p !=
        p.1.formula.modelCountOn (Finset.range p.1.numVars)) a n = acceptCount W a.formula n := by
      unfold acceptCount
      congr 1
      ext bits
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, seededCount, declaredSearch,
        searchDeclaredWith_eq_ite_mul, ha, ↓reduceIte, CNF.modelCountOn_eq_mul_modelCount _ _ hv,
        Finset.card_range, W, seededLeaf, base, budget, bne_iff_ne]
      exact (Nat.mul_left_cancel_iff (Nat.two_pow_pos _)).not
    rw [hcongr]
    exact hW

private theorem seededSearch_powerBudget {γ : Type} {encOut : γ ↪ List Bool}
    {verify : DeclaredCNF × List Bool → γ} {T S : DeclaredCNF × List Bool → ℕ}
    {d A e c f : ℕ} {p : ℝ}
    (hverify : ComputableInOWithOutput verify (encProd encDeclaredCNF encBits) encOut T S)
    (hT : ∀ x, let L : ℝ := (encProd encDeclaredCNF encBits x).length + 1
      (T x : ℝ) ≤ 6 * 2 ^ (3 * (x.1.numVars + 1 : ℝ) ^ (1 - (d : ℝ)⁻¹)) *
        (c * L ^ f + (⌈(2 : ℝ) ^ (A * (x.1.numVars + 1 : ℝ) ^ p) * L ^ e⌉₊ : ℕ))) :
    ComputableInPowerExpTime verify (encProd encDeclaredCNF encBits) encOut
      (DeclaredCNF.numVars ∘ Prod.fst) (max (1 - (d : ℝ)⁻¹) p) := by
  let L (x : DeclaredCNF × List Bool) : ℝ := (encProd encDeclaredCNF encBits x).length + 1
  let rate (a : DeclaredCNF) : ℝ := 2 ^ (A * (a.numVars + 1 : ℝ) ^ p)
  let R (x : DeclaredCNF × List Bool) := ⌈rate x.1 * L x ^ e⌉₊
  let q : ℝ := max (1 - (d : ℝ)⁻¹) p
  have hpq : p ≤ q := le_max_right _ _
  let E := max e f
  let F (x : DeclaredCNF × List Bool) : ℝ :=
    2 ^ (((3 + A : ℕ) : ℝ) * (x.1.numVars + 1 : ℝ) ^ q) * L x ^ E
  have hbound (x : DeclaredCNF × List Bool) : (T x : ℝ) ≤ (6 * (c + 2) : ℕ) * F x := by
    let X : ℝ := x.1.numVars + 1
    let Y : ℝ := 2 ^ (3 * X ^ (1 - (d : ℝ)⁻¹))
    let Z := rate x.1
    have hX : 1 ≤ X := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hL : 1 ≤ L x := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hZ : 1 ≤ Z := Real.one_le_rpow one_le_two (by positivity)
    have hZE : 1 ≤ Z * L x ^ E := one_le_mul_of_one_le_of_one_le hZ (one_le_pow₀ hL)
    have hRf : (R x : ℝ) ≤ 2 * (Z * L x ^ E) := by
      have h1 := (Nat.ceil_lt_add_one (show 0 ≤ Z * L x ^ e by positivity)).le
      have h2 : Z * L x ^ e ≤ Z * L x ^ E := by gcongr; exact le_max_left e f
      linarith
    have hf' : L x ^ f ≤ Z * L x ^ E :=
      (pow_le_pow_right₀ hL (le_max_right e f)).trans (le_mul_of_one_le_left (by positivity) hZ)
    have hrate : Y * Z ≤ (2 : ℝ) ^ (((3 + A : ℕ) : ℝ) * X ^ q) := by
      change 2 ^ (3 * X ^ (1 - (d : ℝ)⁻¹)) * 2 ^ (A * X ^ p) ≤ _
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      have h₁ : X ^ (1 - (d : ℝ)⁻¹) ≤ X ^ q := Real.rpow_le_rpow_of_exponent_le hX (le_max_left ..)
      have h₂ : X ^ p ≤ X ^ q := Real.rpow_le_rpow_of_exponent_le hX hpq
      cast_nlinarith [Nat.cast_nonneg (α := ℝ) A]
    calc (T x : ℝ) ≤ 6 * Y * (c * L x ^ f + R x) := hT x
      _ ≤ 6 * Y * (c * (Z * L x ^ E) + 2 * (Z * L x ^ E)) := by gcongr
      _ = ((6 * (c + 2) : ℕ) : ℝ) * ((Y * Z) * L x ^ E) := by push_cast; ring
      _ ≤ _ := by dsimp only [F]; gcongr
  refine ⟨3 + A, E, (ComputableInTimeO.of_computableInO hverify hbound).mono
    (6 * (c + 2)) (fun _ => le_add_of_nonneg_right (Nat.cast_nonneg _)) (fun _ => by positivity)⟩

private theorem nat_le_ceil_of_cast_le_and {a b : ℕ} {r : ℝ}
    (h : (a : ℝ) ≤ r ∧ (b : ℝ) ≤ r) : a ≤ ⌈r⌉₊ ∧ b ≤ ⌈r⌉₊ :=
  ⟨Nat.cast_le.mp (h.1.trans (Nat.le_ceil _)), Nat.cast_le.mp (h.2.trans (Nat.le_ceil _))⟩

private theorem seededPowerBudget_assemble {γ : Type} {encOut : γ ↪ List Bool}
    {k d A e : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : p < 1)
    {width : DeclaredCNF → ℕ} {admissible : DeclaredCNF → CNF ℕ → Prop}
    {V W : DeclaredCNF × List Bool → Bool}
    {verify : DeclaredCNF × List Bool → γ} {T S : DeclaredCNF × List Bool → ℕ} {c f : ℕ}
    (hverify : ComputableInOWithOutput verify (encProd encDeclaredCNF encBits) encOut T S)
    (hT : ∀ x, let L : ℝ := (encProd encDeclaredCNF encBits x).length + 1
      (T x : ℝ) ≤ 6 * 2 ^ (3 * (x.1.numVars + 1 : ℝ) ^ (1 - (d : ℝ)⁻¹)) *
        (c * L ^ f + (⌈(2 : ℝ) ^ (A * (x.1.numVars + 1 : ℝ) ^ p) * L ^ e⌉₊ : ℕ)))
    (herror : ∀ (a : DeclaredCNF) (n : ℕ) (ε : ℝ), 0 ≤ ε →
      validDeclaredInput k a.numVars a.formula = true →
      (∀ ψ : CNF ℕ, CountingNormalized k ψ → admissible a ψ →
        let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
        width leaf ≤ n ∧ (acceptCount V leaf (width leaf) : ℝ) ≤ ε * (2 : ℝ) ^ width leaf) →
      (acceptCount W a n : ℝ) ≤
        (2 : ℝ) ^ (a.formula.numVars / countingPowerBudget d a.numVars + 1) * (ε * (2 : ℝ) ^ n))
    (hleaf : ∀ (a : DeclaredCNF) (ψ : CNF ℕ), CountingNormalized k ψ → admissible a ψ →
      let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
      (width leaf : ℝ) ≤ (2 : ℝ) ^ (A * (a.numVars + 1 : ℝ) ^ p) *
          ((encDeclaredCNF a).length + 1) ^ e ∧
        (acceptCount V leaf (width leaf) : ℝ) ≤
          ((1 / 3 : ℝ) / 2 ^ (a.numVars / countingPowerBudget d a.numVars + 1)) *
            (2 : ℝ) ^ width leaf) :
    let q : ℝ := max (1 - (d : ℝ)⁻¹) p
    q < 1 ∧
      ComputableInPowerExpTime verify (encProd encDeclaredCNF encBits) encOut
        (DeclaredCNF.numVars ∘ Prod.fst) q ∧
      ∀ (a : DeclaredCNF) (n : ℕ), validDeclaredInput k a.numVars a.formula = true →
        (2 : ℝ) ^ (A * (a.numVars + 1 : ℝ) ^ q) * ((encDeclaredCNF a).length + 1) ^ e ≤ n →
        (acceptCount W a n : ℝ) ≤ (1 / 3 : ℝ) * 2 ^ n := by
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨max_lt_iff.mpr ⟨sub_lt_self _ (inv_pos.mpr hd₀), hp⟩,
    seededSearch_powerBudget (d := d) (A := A) (e := e) (p := p) hverify hT, ?_⟩
  intro a n hv hn
  let N := a.numVars / countingPowerBudget d a.numVars + 1
  have he := herror a n ((1 / 3 : ℝ) / 2 ^ N) (by positivity) hv (by
    intro ψ hnorm hψ
    obtain ⟨hseed, hcount⟩ := hleaf a ψ hnorm hψ
    refine ⟨Nat.cast_le.mp (hseed.trans ?_), hcount⟩
    have hx : 1 ≤ (a.numVars + 1 : ℝ) := le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact (two_rpow_mul_pow_le_two_rpow_mul_pow
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _))
        (Nat.cast_nonneg A)) le_rfl).trans hn)
  have hvars : a.formula.numVars ≤ a.numVars := by
    simpa only [CNF.numVars, Finset.card_range] using
      Finset.card_le_card (validDeclaredInput_eq_true_iff.mp hv).2
  have hle : a.formula.numVars / countingPowerBudget d a.numVars + 1 ≤ N :=
    Nat.succ_le_succ (Nat.div_le_div_right hvars)
  refine (he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hle)
    (by positivity))).trans_eq ?_
  change (2 : ℝ) ^ N * ((1 / 3 / 2 ^ N) * 2 ^ n) = _
  field_simp

/-- The shared-seed assembly step of [MITHardnessGroup2026SH, v2, §7, Theorem 7.1(a)].
Given leaf verifiers with a power-saving clock, a common bound on their seed widths, and
error at most one third of the reciprocal leaf-count bound, the native sparsifier decides
declared width-`k` satisfiability with bounded error. The leaf error allowance depends on the
declared variable count. The unary seed allocation and the full seeded search both run
with a fixed power saving in that count. -/
theorem solvesWithErrorInPowerExpTime_of_powerBudgetLeaves {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    {width : DeclaredCNF → ℕ} {V : DeclaredCNF × List Bool → Bool}
    {Tw Sw : DeclaredCNF → ℕ} {Tv Sv : DeclaredCNF × List Bool → ℕ}
    (hwidth : ComputableInOWithOutput width encDeclaredCNF encUnary Tw Sw)
    (hV : ComputableInOWithOutput V (encProd encDeclaredCNF encBits) encBool Tv Sv)
    {p : ℝ} (hp : p < 1) (A e : ℕ) :
    let encInput := encProd encDeclaredCNF encBits
    let rate (a : DeclaredCNF) := (2 : ℝ) ^ (A * (a.numVars + 1 : ℝ) ^ p)
    let admissible (a : DeclaredCNF) (ψ : CNF ℕ) :=
      let M := countingThresholdBase k (countingPowerBudget d a.numVars)
      (∀ c ∈ ψ, c.length ≤ k) ∧ isSparse (countingThreshold M) k ψ = true ∧
        ψ.vars.toFinset ⊆ Finset.range a.numVars ∧ ψ.length ≤ occBound k M * a.numVars + 1 ∧
        (encCNF ψ).length ≤ nodeBound k (countingDepthCoeff k M) a.formula
    (∀ (a : DeclaredCNF) (ψ : CNF ℕ) (seed : List Bool), admissible a ψ →
      let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
      let cost := 20 * (encInput (leaf, seed)).length
      let query := (leaf, seed.take (width leaf))
      let bound := rate a * ((encInput (a, seed)).length + 1 : ℝ) ^ e
      ((cost + Tw leaf + Tv query : ℕ) : ℝ) ≤ bound ∧
        ((cost + Sw leaf + Sv query : ℕ) : ℝ) ≤ bound) →
    (∀ (a : DeclaredCNF) (ψ : CNF ℕ), CountingNormalized k ψ → admissible a ψ →
      let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
      (width leaf : ℝ) ≤ rate a * ((encDeclaredCNF a).length + 1 : ℝ) ^ e ∧
        (acceptCount (fun x => V x != decide (0 < x.1.formula.modelCount))
          leaf (width leaf) : ℝ) ≤
          ((1 / 3 : ℝ) / 2 ^ (a.numVars / countingPowerBudget d a.numVars + 1)) *
            (2 : ℝ) ^ width leaf) →
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ SolvesWithErrorInPowerExpTime
      (PromiseProblem.ofSet {a : DeclaredCNF |
        validDeclaredInput k a.numVars a.formula = true ∧ a.formula.Satisfiable})
      encDeclaredCNF ErrorModel.bounded DeclaredCNF.numVars q := by
  intro encInput rate admissible hresources hleaf
  let R (x : DeclaredCNF × List Bool) := ⌈rate x.1 * ((encInput x).length + 1 : ℝ) ^ e⌉₊
  obtain ⟨verify, T, S, c, f, hverify, hT, hreject, herror⟩ :=
    exists_computableInO_seededSearch_powerBudget hk hd hwidth hV (R := R) (Q := R)
      (fun seed a ψ hw hs hv hl hlen =>
        nat_le_ceil_of_cast_le_and (hresources a ψ seed ⟨hw, hs, hv, hl, hlen⟩))
  obtain ⟨hq₁, hverify', herr⟩ := seededPowerBudget_assemble hd hp hverify hT
    (fun a n ε hε hv herr => herror a n ε hε hv
      (fun ψ hnorm hw hs hsub hl hlen => herr ψ hnorm ⟨hw, hs, hsub, hl, hlen⟩)) hleaf
  let Q := PromiseProblem.ofSet {a : DeclaredCNF |
    validDeclaredInput k a.numVars a.formula = true ∧ a.formula.Satisfiable}
  obtain ⟨q', _, hq'₀, hq'₁, h⟩ := SolvesWithErrorInPowerExpTime.of_seededVerifier
    (Q := Q) (E := ErrorModel.bounded) (encDeclaredCNF_numVars_polyTime ComputableInPolyTime.id')
    hq₁ hverify' A e (by
      intro a ha n hn
      have ha' : validDeclaredInput k a.numVars a.formula = true ∧ a.formula.Satisfiable := ha
      have htruth : decide (0 < a.formula.modelCount) = true :=
        decide_eq_true (CNF.modelCount_pos_iff.mpr ha'.2)
      have he := herr a n ha'.1 hn
      rw [acceptCount_congr (W := fun x => !verify x) (fun w => by
        simpa only [Bool.bne_true] using congrArg (fun b => verify (a, w) != b) htruth) n] at he
      exact he)
    (by
      intro a ha n hn
      cases hv : validDeclaredInput k a.numVars a.formula with
      | false =>
        rw [acceptCount_eq_zero_iff.mpr fun w => hreject (a, List.ofFn w) hv, Nat.cast_zero]
        exact mul_nonneg ErrorModel.bounded.noErr_nonneg (by positivity)
      | true =>
        have htruth : decide (0 < a.formula.modelCount) = false :=
          decide_eq_false fun hpos => ha ⟨hv, CNF.modelCount_pos_iff.mp hpos⟩
        have he := herr a n hv hn
        rw [acceptCount_congr (W := verify) (fun w => by
          simpa only [Bool.bne_false] using congrArg (fun b => verify (a, w) != b) htruth) n] at he
        exact he)
  exact ⟨q', hq'₀, hq'₁, h⟩

/-- Assemble bounded-error leaf counters into a solver for declared-variable model counts.
The same shared seed supplies all leaf prefixes. The clock and seed-width bounds give a fixed
power saving in declared variables, and the accuracy bound on each leaf gives error at most
one third for the final count. Invalid declared formulas have output zero. -/
theorem computesWithErrorInPowerExpTime_of_powerBudgetLeaves {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d)
    {width : DeclaredCNF → ℕ} {V : DeclaredCNF × List Bool → ℕ}
    {Tw Sw : DeclaredCNF → ℕ} {Tv Sv : DeclaredCNF × List Bool → ℕ}
    (hwidth : ComputableInOWithOutput width encDeclaredCNF encUnary Tw Sw)
    (hV : ComputableInOWithOutput V (encProd encDeclaredCNF encBits) encNat Tv Sv)
    (hcap : ∀ p, V p ≤ 2 ^ p.1.formula.numVars)
    {p : ℝ} (hp : p < 1) (A e : ℕ) :
    let encInput := encProd encDeclaredCNF encBits
    let rate (a : DeclaredCNF) := (2 : ℝ) ^ (A * (a.numVars + 1 : ℝ) ^ p)
    let admissible (a : DeclaredCNF) (ψ : CNF ℕ) :=
      let M := countingThresholdBase k (countingPowerBudget d a.numVars)
      (∀ c ∈ ψ, c.length ≤ k) ∧ isSparse (countingThreshold M) k ψ = true ∧
        ψ.vars.toFinset ⊆ Finset.range a.numVars ∧ ψ.length ≤ occBound k M * a.numVars + 1 ∧
        (encCNF ψ).length ≤ nodeBound k (countingDepthCoeff k M) a.formula
    (∀ (a : DeclaredCNF) (ψ : CNF ℕ) (seed : List Bool), admissible a ψ →
      let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
      let cost := 20 * (encInput (leaf, seed)).length
      let query := (leaf, seed.take (width leaf))
      let bound := rate a * ((encInput (a, seed)).length + 1 : ℝ) ^ e
      ((cost + Tw leaf + Tv query : ℕ) : ℝ) ≤ bound ∧
        ((cost + Sw leaf + Sv query : ℕ) : ℝ) ≤ bound) →
    (∀ (a : DeclaredCNF) (ψ : CNF ℕ), CountingNormalized k ψ → admissible a ψ →
      let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
      (width leaf : ℝ) ≤ rate a * ((encDeclaredCNF a).length + 1 : ℝ) ^ e ∧
        (acceptCount (fun x => V x != x.1.formula.modelCount)
          leaf (width leaf) : ℝ) ≤
          ((1 / 3 : ℝ) / 2 ^ (a.numVars / countingPowerBudget d a.numVars + 1)) *
            (2 : ℝ) ^ width leaf) →
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ComputesWithErrorInPowerExpTime
      (fun a : DeclaredCNF => if validDeclaredInput k a.numVars a.formula then
        a.formula.modelCountOn (Finset.range a.numVars) else 0)
      encDeclaredCNF encNat (1 / 3) DeclaredCNF.numVars q := by
  intro encInput rate admissible hresources hleaf
  let R (x : DeclaredCNF × List Bool) := ⌈rate x.1 * ((encInput x).length + 1 : ℝ) ^ e⌉₊
  obtain ⟨verify, T, S, c, f, hverify, hT, hreject, herror⟩ :=
    exists_computableInO_seededCount_powerBudget hk hd hwidth hV hcap (R := R) (Q := R)
      (fun seed a ψ hw hs hv hl hlen =>
        nat_le_ceil_of_cast_le_and (hresources a ψ seed ⟨hw, hs, hv, hl, hlen⟩))
  obtain ⟨hq₁, hverify', herr⟩ := seededPowerBudget_assemble hd hp hverify hT
    (fun a n ε hε hv herr => herror a n ε hε hv
      (fun ψ hnorm hw hs hsub hl hlen => herr ψ hnorm ⟨hw, hs, hsub, hl, hlen⟩)) hleaf
  let answer (a : DeclaredCNF) := if validDeclaredInput k a.numVars a.formula then
    a.formula.modelCountOn (Finset.range a.numVars) else 0
  obtain ⟨q', _, hq'₀, hq'₁, h⟩ := ComputesWithErrorInPowerExpTime.of_seededVerifier
    (f := answer) (ε := 1 / 3) (by polytime) hq₁ hverify' A e (by
      intro a n hn
      cases hv : validDeclaredInput k a.numVars a.formula with
      | false =>
        rw [acceptCount_eq_zero_iff.mpr (fun w => by
          simp only [answer, hv, Bool.false_eq_true, ite_false, hreject (a, List.ofFn w) hv,
            bne_self_eq_false]), Nat.cast_zero]
        positivity
      | true =>
        rw [acceptCount_congr (W := fun x => verify x !=
          x.1.formula.modelCountOn (Finset.range x.1.numVars))
          (fun _ => by simp only [answer, hv, ↓reduceIte]) n]
        exact herr a n hv hn)
  exact ⟨q', hq'₀, hq'₁, h⟩

private theorem exists_budget_power_lt_one {p : ℝ} (hp1 : p < 1) (k : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ (1 + (2 * k : ℝ) / d) * p < 1 := by
  obtain ⟨d, hd⟩ := exists_nat_gt (max 1 ((2 * k : ℝ) * p / (1 - p)))
  have h1 : (1 : ℝ) < d := (le_max_left _ _).trans_lt hd
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans h1
  have hprod := (div_lt_iff₀ (sub_pos.mpr hp1)).mp ((le_max_right _ _).trans_lt hd)
  have hfrac : (2 * k : ℝ) * p / d < 1 - p :=
    (div_lt_iff₀ hd0).mpr (by simpa only [mul_comm] using hprod)
  refine ⟨d, by exact_mod_cast h1.le, ?_⟩
  rw [add_mul, one_mul, div_mul_eq_mul_div]
  linarith

private theorem sparseLeaf_size_le {ψ : CNF ℕ} {declared A : ℕ} {b : ℝ}
    (hb : 1 ≤ b) (hsupport : ψ.vars.toFinset ⊆ Finset.range declared)
    (hclauses : (ψ.length : ℝ) ≤ A * (declared + 1 : ℝ) ^ b) :
    (ψ.numVars + ψ.length + 1 : ℝ) ≤ (A + 1 : ℝ) * (declared + 1 : ℝ) ^ b := by
  have hvars : ψ.numVars ≤ declared := by
    simpa only [CNF.numVars, Finset.card_range] using Finset.card_le_card hsupport
  have hbase : (1 : ℝ) ≤ declared + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hn : (declared + 1 : ℝ) ≤ (declared + 1 : ℝ) ^ b := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hbase hb
  have hn' : (ψ.numVars + 1 : ℝ) ≤ (declared + 1 : ℝ) :=
    add_le_add_left (Nat.cast_le.mpr hvars) 1
  linarith [hn'.trans hn]

private theorem computableInPowerExpTime_declaredSearch_of_size {k : ℕ} (hk : 2 ≤ k)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {g : CNF ℕ → ℕ}
    (hcap : ∀ φ, g φ ≤ 2 ^ φ.numVars)
    (h : ComputableInPowerExpTime g encCNF encNat (fun φ => φ.numVars + φ.length) p) :
    ∃ (d : ℕ) (q : ℝ), 1 ≤ d ∧ 0 < q ∧ q < 1 ∧
      ComputableInPowerExpTime (declaredSearch k d (g ∘ Prod.snd))
        (encProd encUnit (encProd encUnary encCNF)) encNat
        (fun x : Unit × ℕ × CNF ℕ => x.2.1) q := by
  let encInput := encProd encUnit (encProd encUnary encCNF)
  let encLeaf := encProd (encProd encUnit encUnary) encCNF
  obtain ⟨d, hd, hdensity⟩ := exists_budget_power_lt_one hp1 k
  let b : ℝ := 1 + (2 * k : ℝ) / d
  let q : ℝ := max (1 - (d : ℝ)⁻¹) (b * p)
  have hb : (1 : ℝ) ≤ b := le_add_of_nonneg_right (by positivity)
  have hd0 : (0 : ℝ) < d := zero_lt_one.trans_le (by exact_mod_cast hd)
  refine ⟨d, q, hd, (mul_pos (zero_lt_one.trans_le hb) hp).trans_le (le_max_right _ _),
    max_lt_iff.mpr ⟨sub_lt_self _ (inv_pos.mpr hd0), hdensity⟩, ?_⟩
  have hleaf : ComputableInPowerExpTime (g ∘ Prod.snd) encLeaf encNat
      (fun x => x.2.numVars + x.2.length) p := by
    simpa only [one_mul] using h.comp_polyTime (ComputableInPolyTime.snd _ _) (K := 0) (b := 1)
      (μA := fun x => x.2.numVars + x.2.length) (fun _ => by simp) zero_le_one hp.le
  obtain ⟨C, e, hleaf⟩ := hleaf
  obtain ⟨t, a, hclock, ht⟩ := hleaf.exists_computableInO
  obtain ⟨A, hA⟩ := exists_countingPowerBudget_clauseBound_le hk
  let D : ℕ := ⌈(C : ℝ) * (A + 1 : ℝ) ^ p⌉₊
  let X (x : Unit × ℕ × CNF ℕ) : ℝ := x.2.1 + 1
  let Z (x : Unit × ℕ × CNF ℕ) : ℝ := 2 ^ ((D : ℝ) * (X x) ^ (b * p))
  let B (x : Unit × ℕ × CNF ℕ) : ℕ :=
    let (context, declared, formula) := x
    2 * ((encProd encUnit encUnary) (context, declared)).length + 1 +
      nodeBound k (countingDepthCoeff k (base k d (context, declared))) formula
  let L (x : Unit × ℕ × CNF ℕ) := (encInput x).length
  let P (x : Unit × ℕ × CNF ℕ) := a * (B x + 1) ^ e + a + 1
  let E (x : Unit × ℕ × CNF ℕ) : ℝ := (a : ℝ) * Z x * ((B x : ℝ) + 1) ^ e + a
  let R (x : Unit × ℕ × CNF ℕ) := ⌈E x⌉₊
  have hZ (x : Unit × ℕ × CNF ℕ) : 1 ≤ Z x :=
    Real.one_le_rpow one_le_two (by positivity)
  have hX (x : Unit × ℕ × CNF ℕ) : 1 ≤ X x :=
    le_add_of_nonneg_left (Nat.cast_nonneg _)
  obtain ⟨T, S, c, f, hm, _, htime⟩ :=
    declaredSearch_resources encUnit hk hd (R := R) (Q := R)
      hclock (fun _ ψ _ _ _ _ => hcap ψ) (by
        rintro ⟨context, declared, formula⟩ ψ _ _ hsupport hclauses hbits
        let x : Unit × ℕ × CNF ℕ := (context, declared, formula)
        have hsize : (ψ.numVars + ψ.length + 1 : ℝ) ≤ (A + 1 : ℝ) * (X x) ^ b :=
          sparseLeaf_size_le hb hsupport ((Nat.cast_le.mpr hclauses).trans (hA hd declared))
        have hexp : (2 : ℝ) ^ (C * (ψ.numVars + ψ.length + 1 : ℝ) ^ p) ≤ Z x := by
          have hpow := Real.rpow_le_rpow (by positivity) hsize hp.le
          rw [Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (zero_le_one.trans (hX x))] at hpow
          have hce : (C : ℝ) * (A + 1 : ℝ) ^ p ≤ D := Nat.le_ceil _
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          calc (C : ℝ) * (ψ.numVars + ψ.length + 1 : ℝ) ^ p
              ≤ (C : ℝ) * ((A + 1 : ℝ) ^ p * (X x) ^ (b * p)) := by gcongr
            _ = ((C : ℝ) * (A + 1 : ℝ) ^ p) * (X x) ^ (b * p) := by ring
            _ ≤ (D : ℝ) * (X x) ^ (b * p) := by gcongr
        have hlen' : ((encLeaf ((context, declared), ψ)).length : ℝ) + 1 ≤ (B x : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right
            ((length_encProd .. ▸ Nat.add_le_add_left hbits _) :
              (encLeaf ((context, declared), ψ)).length ≤ B x) 1
        have hrun : (t ((context, declared), ψ) : ℝ) ≤ E x := by
          refine (ht ((context, declared), ψ)).trans ?_
          change (a : ℝ) * ((2 : ℝ) ^ (C * ((↑(ψ.numVars + ψ.length) : ℝ) + 1) ^ p) *
            (((encLeaf ((context, declared), ψ)).length : ℝ) + 1) ^ e) + a ≤ E x
          rw [Nat.cast_add]
          dsimp only [E]
          rw [mul_assoc]
          gcongr
        have hR : t ((context, declared), ψ) ≤ R x := Nat.cast_le.mp (hrun.trans (Nat.le_ceil _))
        exact ⟨hR, hR⟩)
  have hPR (x : Unit × ℕ × CNF ℕ) : (R x : ℝ) ≤ Z x * P x := by
    have hceil := (Nat.ceil_lt_add_one (show 0 ≤ E x by
      dsimp only [E]
      positivity)).le
    dsimp only [E, P] at hceil ⊢
    cast_nlinarith [hZ x]
  have hB : PolyBounded L B := by
    have hnode := polyBounded_nodeBound_powerBudget encUnit hk d
    dsimp only [B, L, encInput]
    growth_poly [hnode]
  obtain ⟨m, f', hpoly⟩ := (by
    dsimp only [P]
    growth_poly : PolyBounded L (fun x => c * (L x + 1) ^ f + P x)).exists_le
  let F (x : Unit × ℕ × CNF ℕ) : ℝ := 2 ^ ((3 + D : ℝ) * (X x) ^ q) * ((L x : ℝ) + 1) ^ f'
  have htime' (x : Unit × ℕ × CNF ℕ) : (T x : ℝ) ≤ (6 * m : ℕ) * F x := by
    obtain ⟨context, declared, formula⟩ := x
    let x : Unit × ℕ × CNF ℕ := (context, declared, formula)
    let Y : ℝ := 2 ^ (3 * (X x) ^ (1 - (d : ℝ)⁻¹))
    let W : ℝ := c * ((L x : ℝ) + 1) ^ f
    have hW : W ≤ Z x * W :=
      le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg c) (by positivity)) (hZ x)
    have hWP : W + P x ≤ m * ((L x : ℝ) + 1) ^ f' := by
      dsimp only [W]
      exact_mod_cast hpoly x
    have hYZ : Y * Z x ≤ (2 : ℝ) ^ ((3 + D : ℝ) * (X x) ^ q) := by
      dsimp only [Y, Z]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      have h₁ : (X x) ^ (1 - (d : ℝ)⁻¹) ≤ (X x) ^ q :=
        Real.rpow_le_rpow_of_exponent_le (hX x) (le_max_left ..)
      have h₂ : (X x) ^ (b * p) ≤ (X x) ^ q :=
        Real.rpow_le_rpow_of_exponent_le (hX x) (le_max_right ..)
      nlinarith [Nat.cast_nonneg (α := ℝ) D]
    calc (T x : ℝ) ≤ 6 * Y * (W + R x) := htime (context, declared, formula)
      _ ≤ 6 * Y * (Z x * (W + P x)) :=
          mul_le_mul_of_nonneg_left (by linarith [hPR x]) (by positivity)
      _ ≤ 6 * Y * (Z x * (m * ((L x : ℝ) + 1) ^ f')) := by gcongr
      _ = ((6 * m : ℕ) : ℝ) * ((Y * Z x) * ((L x : ℝ) + 1) ^ f') := by
          push_cast
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hYZ (by positivity)) (Nat.cast_nonneg _)
  exact ⟨3 + D, f', (ComputableInTimeO.of_computableInO hm htime').mono (6 * m)
    (fun _ => by
      push_cast
      exact le_add_of_nonneg_right (by positivity)) (fun _ => by positivity)⟩

/-- A power-saving counter for fixed-width CNF measured by variables plus clauses gives a
power-saving counter measured by the unary declared variable count. The formula may omit
declared variables. Invalid width or support yields zero, with the same time bound.

This is the declared-input counting step of [MITHardnessGroup2026SH, §2.2, Corollary 2.3].
The polynomial factor uses the complete binary encoding with a unary declared count. -/
private theorem computableInPowerExpTime_declaredCount_of_size {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (h : ComputableInPowerExpTime (SharpKSAT k) encCNF encNat (fun φ => φ.numVars + φ.length) p) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ComputableInPowerExpTime
      (fun x : Unit × ℕ × CNF ℕ =>
        let (_, declared, formula) := x
        if validDeclaredInput k declared formula then formula.modelCountOn (Finset.range declared)
        else 0)
      (encProd encUnit (encProd encUnary encCNF)) encNat
      (fun x : Unit × ℕ × CNF ℕ => x.2.1) q := by
  obtain ⟨d, q, _, hq, hq1, hsearch⟩ :=
    computableInPowerExpTime_declaredSearch_of_size hk hp hp1 (SharpKSAT_le_two_pow_numVars k) h
  refine ⟨q, hq, hq1, ?_⟩
  have hK : 1 ≤ k := by omega
  have hcorrect : declaredSearch k d (SharpKSAT k ∘ Prod.snd) =
      (fun x : Unit × ℕ × CNF ℕ =>
        let (_, declared, formula) := x
        if validDeclaredInput k declared formula then formula.modelCountOn (Finset.range declared)
        else 0) := by
    funext x
    obtain ⟨context, declared, formula⟩ := x
    have hM2 := two_le_countingThresholdBase k (countingPowerBudget d declared)
    exact searchDeclaredWith_eq_ite_modelCountOn
      (NOf := Prod.snd) (MOf := base k d) (BOf := budget d) (p := (context, declared))
      (g := SharpKSAT k ∘ Prod.snd) ((by decide : 1 ≤ 2).trans hM2) hK hM2 le_rfl
      (countingTreeBound_countingThresholdBase hK (one_le_countingPowerBudget d declared))
      (fun _ hw _ _ => SharpKSAT_of_width hw) formula
  rwa [hcorrect] at hsearch

private abbrev declaredSat (k : ℕ) : Set (Unit × ℕ × CNF ℕ) :=
  {x | let (_, declared, formula) := x
       validDeclaredInput k declared formula = true ∧ formula.Satisfiable}

private theorem decidableInPowerExpTime_declaredSat_of_size {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (h : DecidableInPowerExpTime (KSAT k) encCNF (fun φ => φ.numVars + φ.length) p) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ DecidableInPowerExpTime (declaredSat k)
      (encProd encUnit (encProd encUnary encCNF)) (fun x => x.2.1) q := by
  let encInput := encProd encUnit (encProd encUnary encCNF)
  obtain ⟨C, e, h⟩ := h
  obtain ⟨answer, hanswer, ha⟩ := decidableInTimeO_iff_exists_computableInTimeO.mp h
  obtain ⟨f, hf⟩ := ComputableInExpTime.of_computableInPolyTime (μ := fun _ => 0)
    (ComputableInPolyTime.of_finite Bool.toNat : ComputableInPolyTime Bool.toNat encBool encNat)
  have hnat : ComputableInPowerExpTime Bool.toNat encBool encNat (fun _ => 0) 0 :=
    ⟨0, f, by simpa [ComputableInExpTime] using hf⟩
  let g := Bool.toNat ∘ answer
  have hg : ComputableInPowerExpTime g encCNF encNat (fun φ => φ.numVars + φ.length) p := by
    simpa only [mul_zero, max_eq_left hp.le] using
      hnat.comp ⟨C, e, ha⟩ (K := 0) (b := 0) (fun _ => by norm_num) le_rfl
  obtain ⟨d, q, _, hq, hq1, D, f, hsearch⟩ :=
    computableInPowerExpTime_declaredSearch_of_size hk hp hp1
      (fun φ => (Bool.toNat_le (answer φ)).trans Nat.one_le_two_pow) hg
  let search := declaredSearch (C := Unit) k d (g ∘ Prod.snd)
  have hK : 1 ≤ k := by omega
  have hlen : PolyBounded (fun x => (encInput x).length)
      (fun x => (encNat (search x)).length) :=
    (PolyBounded.self.add (.const 1)).mono fun ⟨context, declared, formula⟩ =>
      (length_encNat_searchDeclaredWith_le (NOf := Prod.snd) (MOf := base k d) (BOf := budget d)
        (p := (context, declared)) hK (two_le_countingThresholdBase k _) le_rfl
        (countingTreeBound_countingThresholdBase hK (one_le_countingPowerBudget d declared))
        (g ∘ Prod.snd) formula).trans (by enc_len [encInput])
  have hset : {x | decide (0 < search x) = true} = declaredSat k := by
    ext ⟨context, declared, formula⟩
    have hM2 := two_le_countingThresholdBase k (countingPowerBudget d declared)
    simpa only [Set.mem_ofPred_eq, decide_eq_true_eq, declaredSat] using
      searchDeclaredWith_pos_iff_of_normalized (NOf := Prod.snd) (MOf := base k d)
        (BOf := budget d) (p := (context, declared)) ((by decide : 1 ≤ 2).trans hM2) hK hM2 le_rfl
        (countingTreeBound_countingThresholdBase hK (one_le_countingPowerBudget d declared))
        (g := g ∘ Prod.snd) (fun ψ _ hw _ _ _ => by
          have hpos : 0 < (answer ψ).toNat ↔ answer ψ = true := by cases answer ψ <;> decide
          exact (hpos.trans (hanswer ψ).symm).trans (and_iff_right hw)) formula
  obtain ⟨f', hdec⟩ := DecidableInTimeO.of_computableInTimeO_polyBounded
    (fun _ => by positivity) hsearch hlen ComputableInPolyTime.binary_pos
  exact ⟨q, hq, hq1, D, f', hset ▸ hdec⟩

private theorem exists_declaredPowerBudgetLeafResources {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hp : 0 < p) (hp₁ : p < 1) {γ : Type} {encOut : γ ↪ List Bool}
    {width : DeclaredCNF → ℕ} {V : DeclaredCNF × List Bool → γ} :
    let μ (a : DeclaredCNF) := a.formula.numVars + a.formula.length
    ComputableInPowerExpTime width encDeclaredCNF encUnary μ p →
    ComputableInPowerExpTime V (encProd encDeclaredCNF encBits) encOut (μ ∘ Prod.fst) p →
    ∃ (d A f : ℕ) (Tw : DeclaredCNF → ℕ) (Tv : DeclaredCNF × List Bool → ℕ),
      1 ≤ d ∧ (1 + (2 * k : ℝ) / d) * p < 1 ∧
      ComputableInOWithOutput width encDeclaredCNF encUnary Tw Tw ∧
      ComputableInOWithOutput V (encProd encDeclaredCNF encBits) encOut Tv Tv ∧
      let encSeeded := encProd encDeclaredCNF encBits
      let rate (a : DeclaredCNF) :=
        (2 : ℝ) ^ (A * (a.numVars + 1 : ℝ) ^ ((1 + (2 * k : ℝ) / d) * p))
      let admissible (a : DeclaredCNF) (ψ : CNF ℕ) :=
        let M := countingThresholdBase k (countingPowerBudget d a.numVars)
        ψ.vars.toFinset ⊆ Finset.range a.numVars ∧ ψ.length ≤ occBound k M * a.numVars + 1 ∧
          (encCNF ψ).length ≤ nodeBound k (countingDepthCoeff k M) a.formula
      (∀ (a : DeclaredCNF) (ψ : CNF ℕ) (seed : List Bool), admissible a ψ →
        let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
        let cost := 20 * (encSeeded (leaf, seed)).length
        let query := (leaf, seed.take (width leaf))
        ((cost + Tw leaf + Tv query : ℕ) : ℝ) ≤
          rate a * ((encSeeded (a, seed)).length + 1 : ℝ) ^ f) ∧
      ∀ (a : DeclaredCNF) (ψ : CNF ℕ), admissible a ψ →
        (width ⟨a.numVars, ψ⟩ : ℝ) ≤ rate a * ((encDeclaredCNF a).length + 1 : ℝ) ^ f := by
  intro μ hwidth hV
  obtain ⟨Cw, ew, hw⟩ := hwidth
  obtain ⟨Cv, ev, hv⟩ := hV
  obtain ⟨Tw, cw, hw, htw⟩ := hw.exists_computableInO
  obtain ⟨Tv, cv, hv, htv⟩ := hv.exists_computableInO
  obtain ⟨cl, hlenWidth⟩ := hw.length_le_time
  obtain ⟨d, hd, hdensity⟩ := exists_budget_power_lt_one hp₁ k
  obtain ⟨J, hJ⟩ := exists_countingPowerBudget_clauseBound_le hk
  let b : ℝ := 1 + (2 * k : ℝ) / d
  let D : ℕ := ⌈((max Cw Cv : ℕ) : ℝ) * (J + 1 : ℝ) ^ p⌉₊
  let X (a : DeclaredCNF) : ℝ := (2 : ℝ) ^ (D * (a.numVars + 1 : ℝ) ^ (b * p))
  have hX (a : DeclaredCNF) : 1 ≤ X a := Real.one_le_rpow one_le_two (by positivity)
  have hb : 1 ≤ b := le_add_of_nonneg_right (by positivity)
  let encSeeded := encProd encDeclaredCNF encBits
  let L (x : DeclaredCNF × List Bool) := (encSeeded x).length
  let N (a : DeclaredCNF) :=
    nodeBound k (countingDepthCoeff k (countingThresholdBase k (countingPowerBudget d a.numVars)))
      a.formula
  let B (x : DeclaredCNF × List Bool) := 2 * N x.1 + 5 * L x + 3
  have hnode : PolyBounded L (fun x => N x.1) :=
    (polyBounded_nodeBound_powerBudget encBits hk d).comp
      (g := fun x : DeclaredCNF × List Bool => (x.2, x.1.numVars, x.1.formula)) (by growth_poly)
  let E := max ew ev
  let P (x : DeclaredCNF × List Bool) := 20 * B x + (cw + cv) * (B x + 1) ^ E + (cw + cv) + 1
  obtain ⟨M, f, hM⟩ := (by
    dsimp only [B, P]
    growth_poly : PolyBounded L (fun x => (2 * cl + 1) * P x)).exists_le
  let A := D + M * 2 ^ f
  have habsorb (a : DeclaredCNF) : X a * (M * 2 ^ f : ℕ) ≤
      (2 : ℝ) ^ (A * (a.numVars + 1 : ℝ) ^ (b * p)) := by
    have hpow : (1 : ℝ) ≤ (a.numVars + 1 : ℝ) ^ (b * p) :=
      Real.one_le_rpow (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by positivity)
    calc X a * (M * 2 ^ f : ℕ) ≤ X a * (2 : ℝ) ^ ((M * 2 ^ f : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left
            ((Real.rpow_natCast 2 _).symm ▸ (by exact_mod_cast Nat.lt_two_pow_self.le))
            (by positivity)
      _ = (2 : ℝ) ^ (D * (a.numVars + 1 : ℝ) ^ (b * p) + (M * 2 ^ f : ℕ)) :=
          (Real.rpow_add (by norm_num) ..).symm
      _ ≤ (2 : ℝ) ^ (A * (a.numVars + 1 : ℝ) ^ (b * p)) := by
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          dsimp only [A]
          cast_nlinarith [show (0 : ℝ) ≤ (M : ℝ) * 2 ^ f by positivity]
  have hcharge (a : DeclaredCNF) (ψ : CNF ℕ) (seed : List Bool)
      (hsupport : ψ.vars.toFinset ⊆ Finset.range a.numVars)
      (hclauses : ψ.length ≤ occBound k
        (countingThresholdBase k (countingPowerBudget d a.numVars)) * a.numVars + 1)
      (hlen : (encCNF ψ).length ≤ N a) :
      let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
      ((20 * (encSeeded (leaf, seed)).length + Tw leaf +
        Tv (leaf, seed.take (width leaf)) : ℕ) : ℝ) ≤ X a * P (a, seed) := by
    intro leaf
    have hsize : (μ leaf + 1 : ℝ) ≤ (J + 1 : ℝ) * (a.numVars + 1 : ℝ) ^ b := by
      simp only [μ, leaf, Nat.cast_add]
      exact sparseLeaf_size_le hb hsupport ((Nat.cast_le.mpr hclauses).trans (hJ hd a.numVars))
    have hrate (C : ℕ) (hC : C ≤ max Cw Cv) : (2 : ℝ) ^ (C * (μ leaf + 1 : ℝ) ^ p) ≤ X a :=
      (two_rpow_mul_rpow_le_of_le_mul_rpow (C := C)
        (by positivity) (by positivity) (by positivity) hsize hp.le).trans <| by
        apply Real.rpow_le_rpow_of_exponent_le one_le_two
        gcongr
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hC) (by positivity)).trans
          (Nat.le_ceil _)
    have hlenSeed : (encSeeded (leaf, seed)).length ≤ B (a, seed) := by
      enc_len [B, L, encSeeded, leaf, encDeclaredCNF_apply, encDeclaredCNFFields]
    have hlenLeaf := (length_le_encProd_left encDeclaredCNF encBits (leaf, seed)).trans hlenSeed
    have hlenQuery : (encSeeded (leaf, seed.take (width leaf))).length ≤ B (a, seed) := by
      have := List.length_take_le' (width leaf) seed
      enc_len [encSeeded] at hlenSeed ⊢
    have hpoly (l j : ℕ) (hl : l ≤ B (a, seed)) (hj : j ≤ E) :
        (l + 1 : ℝ) ^ j ≤ (B (a, seed) + 1 : ℝ) ^ E :=
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hl 1) j).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) hj)
    have hwidth' : (Tw leaf : ℝ) ≤ cw * (X a * (B (a, seed) + 1 : ℝ) ^ E) + cw :=
      (htw leaf).trans (add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul (hrate Cw (le_max_left ..)) (hpoly _ _ hlenLeaf (le_max_left ..))
          (by positivity) (by positivity)) (Nat.cast_nonneg cw)) le_rfl)
    have hverify' : (Tv (leaf, seed.take (width leaf)) : ℝ) ≤
        cv * (X a * (B (a, seed) + 1 : ℝ) ^ E) + cv :=
      (htv (leaf, seed.take (width leaf))).trans (add_le_add (mul_le_mul_of_nonneg_left
        (mul_le_mul (hrate Cv (le_max_right ..)) (hpoly _ _ hlenQuery (le_max_right ..))
          (by positivity) (by positivity)) (Nat.cast_nonneg cv)) le_rfl)
    dsimp only [P]
    cast_nlinarith [hX a, show (0 : ℝ) ≤ 20 * (B (a, seed) : ℝ) + cw + cv + 1 by positivity]
  have hmajor (a : DeclaredCNF) (seed : List Bool) :
      ((2 * cl + 1) * P (a, seed) : ℝ) ≤ M * (L (a, seed) + 1 : ℝ) ^ f := by
    exact_mod_cast hM (a, seed)
  refine ⟨d, A, f, Tw, Tv, hd, hdensity, hw, hv, fun a ψ seed ha => ?_, fun a ψ ha => ?_⟩
  · have hP' : (P (a, seed) : ℝ) ≤ M * (L (a, seed) + 1 : ℝ) ^ f :=
      (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (le_add_of_nonneg_left (by positivity))).trans (hmajor a seed)
    have hM' : (M : ℝ) ≤ (M * 2 ^ f : ℕ) := by
      exact_mod_cast Nat.le_mul_of_pos_right _ (Nat.two_pow_pos f)
    calc _ ≤ X a * (M * (L (a, seed) + 1 : ℝ) ^ f) :=
          (hcharge a ψ seed ha.1 ha.2.1 ha.2.2).trans
            (mul_le_mul_of_nonneg_left hP' (by positivity))
      _ ≤ (X a * (M * 2 ^ f : ℕ)) * (L (a, seed) + 1 : ℝ) ^ f :=
          (mul_assoc ..).symm.trans_le
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM' (by positivity))
              (by positivity))
      _ ≤ _ := mul_le_mul_of_nonneg_right (habsorb a) (by positivity)
  · let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
    have hwork := hcharge a ψ [] ha.1 ha.2.1 ha.2.2
    have ht : (Tw leaf : ℝ) ≤ X a * P (a, []) := by
      dsimp only at hwork
      cast_linarith
    have hU : 1 ≤ X a * P (a, []) :=
      one_le_mul_of_one_le_of_one_le (hX a) (by exact_mod_cast Nat.le_add_left 1 _)
    have hwidth' : (width leaf : ℝ) ≤ cl * ((Tw leaf : ℝ) + 1) := by
      exact_mod_cast (by simpa only [encUnary_apply, List.length_replicate] using hlenWidth leaf)
    have hW : (width leaf : ℝ) ≤ X a * ((2 * (cl : ℝ) + 1) * P (a, [])) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) cl]
    have hframe : (L (a, []) : ℝ) + 1 = 2 * ((encDeclaredCNF a).length + 1 : ℝ) := by
      simp only [L, encSeeded, length_encProd, encBits_apply, List.length_nil, Nat.add_zero]
      push_cast
      ring
    calc (width leaf : ℝ) ≤ X a * (M * (L (a, []) + 1 : ℝ) ^ f) :=
          hW.trans (mul_le_mul_of_nonneg_left (hmajor a []) (by positivity))
      _ = (X a * (M * 2 ^ f : ℕ)) * ((encDeclaredCNF a).length + 1 : ℝ) ^ f := by
          rw [hframe, mul_pow]
          push_cast
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (habsorb a) (by positivity)

private theorem declaredErrorAllowance_le (d n : ℕ) :
    (1 / 3 : ℝ) / 2 ^ (n + 1) ≤ (1 / 3 : ℝ) / 2 ^ (n / countingPowerBudget d n + 1) := by
  gcongr
  · norm_num
  · exact Nat.div_le_self ..

private theorem solvesWithErrorInPowerExpTime_declaredSat_of_size {k : ℕ} (hk : 2 ≤ k)
    {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (h : SolvesWithErrorInPowerExpTime (PromiseProblem.ofSet (KSAT k)) encCNF ErrorModel.bounded
      (fun φ => φ.numVars + φ.length) p) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ SolvesWithErrorInPowerExpTime
      (PromiseProblem.ofSet {a : DeclaredCNF |
        validDeclaredInput k a.numVars a.formula = true ∧ a.formula.Satisfiable})
      encDeclaredCNF ErrorModel.bounded DeclaredCNF.numVars q := by
  let μ (a : DeclaredCNF) := a.formula.numVars + a.formula.length
  let Q := PromiseProblem.ofSet {a : DeclaredCNF | a.formula ∈ KSAT k}
  have hbase : SolvesWithErrorInPowerExpTime Q encDeclaredCNF ErrorModel.bounded μ p := by
    have hsize (a : DeclaredCNF) : (μ a + 1 : ℝ) ≤
        (↑(0 : ℕ) + 1 : ℝ) * (μ a + 1 : ℝ) ^ (1 : ℝ) := by
      simp only [Nat.cast_zero, zero_add, one_mul, Real.rpow_one, le_refl]
    simpa only [one_mul] using h.of_polyTime_promiseReduction (A := Q)
      (r := DeclaredCNF.formula) (by polytime)
      (fun _ ha => ha) (fun _ ha => ha) (K := 0) hsize zero_le_one hp.le
  obtain ⟨width, V, hw, hv, hyes, hno⟩ :=
    hbase.exists_amplifiedVerifier (target := fun a : DeclaredCNF => a.numVars + 1) (by polytime)
  obtain ⟨d, A, f, _, _, hd, hdensity, hw, hv, hresources, hwidth⟩ :=
    exists_declaredPowerBudgetLeafResources hk hp hp₁ hw hv
  apply solvesWithErrorInPowerExpTime_of_powerBudgetLeaves hk hd hw hv hdensity A f
  · intro a ψ seed ha
    exact ⟨hresources a ψ seed ha.2.2, hresources a ψ seed ha.2.2⟩
  · intro a ψ _ ha
    let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
    refine ⟨hwidth a ψ ha.2.2, ?_⟩
    have herr : (acceptCount (fun x => V x != decide (0 < x.1.formula.modelCount))
      leaf (width leaf) : ℝ) ≤ ((1 / 3 : ℝ) / 2 ^ (a.numVars + 1)) * 2 ^ width leaf := by
      by_cases ht : 0 < ψ.modelCount
      · have htruth : decide (0 < leaf.formula.modelCount) = true := decide_eq_true ht
        rw [acceptCount_congr (W := fun x => !V x) (fun w => by
          simpa only [Bool.bne_true] using congrArg (fun z => V (leaf, w) != z) htruth) _]
        exact hyes leaf ⟨ha.1, CNF.modelCount_pos_iff.mp ht⟩
      · have htruth : decide (0 < leaf.formula.modelCount) = false := decide_eq_false ht
        rw [acceptCount_congr (W := V) (fun w => by
          simpa only [Bool.bne_false] using congrArg (fun z => V (leaf, w) != z) htruth) _]
        exact hno leaf (fun hyes => ht (CNF.modelCount_pos_iff.mpr hyes.2))
    exact herr.trans (mul_le_mul_of_nonneg_right
      (declaredErrorAllowance_le d a.numVars) (by positivity))

private theorem computesWithErrorInPowerExpTime_declaredCount_of_size {k : ℕ} (hk : 2 ≤ k)
    {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (h : ComputesWithErrorInPowerExpTime (SharpKSAT k) encCNF encNat (1 / 3)
      (fun φ => φ.numVars + φ.length) p) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ComputesWithErrorInPowerExpTime
      (fun a : DeclaredCNF => if validDeclaredInput k a.numVars a.formula then
        a.formula.modelCountOn (Finset.range a.numVars) else 0)
      encDeclaredCNF encNat (1 / 3) DeclaredCNF.numVars q := by
  let μ (a : DeclaredCNF) := a.formula.numVars + a.formula.length
  have hbase : ComputesWithErrorInPowerExpTime (fun a : DeclaredCNF => SharpKSAT k a.formula)
      encDeclaredCNF encNat (1 / 3) μ p := by
    simpa only [one_mul, Function.comp_def] using h.of_polyTime_reduction
      (μ := μ) (by polytime) (K := 0) (b := 1) (fun _ => by simp [μ]) zero_le_one hp.le
  obtain ⟨width, V, hw, hv, herr⟩ :=
    hbase.exists_amplifiedVerifier (target := fun a : DeclaredCNF => a.numVars + 1) (by polytime)
  obtain ⟨hcapped, hcap, hcapError⟩ := cappedLeafCount_powerExpTime hp.le hv
  obtain ⟨d, A, f, _, _, hd, hdensity, hw, hv, hresources, hwidth⟩ :=
    exists_declaredPowerBudgetLeafResources hk hp hp₁ hw hcapped
  apply computesWithErrorInPowerExpTime_of_powerBudgetLeaves hk hd hw hv hcap hdensity A f
  · intro a ψ seed ha
    exact ⟨hresources a ψ seed ha.2.2, hresources a ψ seed ha.2.2⟩
  · intro a ψ _ ha
    let leaf : DeclaredCNF := ⟨a.numVars, ψ⟩
    refine ⟨hwidth a ψ ha.2.2, ?_⟩
    have htruth : SharpKSAT k leaf.formula = leaf.formula.modelCount := SharpKSAT_of_width ha.1
    have he := herr leaf
    rw [acceptCount_congr (W := fun x => V x != x.1.formula.modelCount) (fun w => by
      change (V (leaf, w) != SharpKSAT k leaf.formula) = _
      rw [htruth]) _] at he
    have hbudget := mul_le_mul_of_nonneg_right (declaredErrorAllowance_le d a.numVars)
      (by positivity : 0 ≤ (2 : ℝ) ^ width leaf)
    exact (Nat.cast_le.mpr (hcapError leaf (width leaf))).trans (he.trans hbudget)

end Cslib.Complexity.CountingSparsify

namespace Cslib.Complexity

open Cslib.Logic.PL Turing.MultiTapeTM

private abbrev prepareDense (φ : CNF ℕ) : Unit × ℕ × CNF ℕ :=
  ((), φ.numVars, φ.denseRelabel)

private theorem computableInPolyTime_prepareDense :
    ComputableInPolyTime prepareDense encCNF (encProd encUnit (encProd encUnary encCNF)) := by
  polytime [prepareDense]

private theorem valid_dense_iff_width {k : ℕ} (φ : CNF ℕ) :
    CNF.validDeclaredInput k φ.numVars φ.denseRelabel = true ↔
      ∀ c ∈ φ, c.length ≤ k := by
  rw [CNF.validDeclaredInput_eq_true_iff, CNF.vars_denseRelabel_toFinset,
    and_iff_left (Finset.Subset.refl _), CNF.all_length_le_denseRelabel]

private theorem guardedCount_denseRelabel (k : ℕ) (φ : CNF ℕ) :
    (if CNF.validDeclaredInput k φ.numVars φ.denseRelabel then
      φ.denseRelabel.modelCountOn (Finset.range φ.numVars) else 0) = SharpKSAT k φ := by
  have hv := valid_dense_iff_width (k := k) φ
  by_cases hw : ∀ c ∈ φ, c.length ≤ k
  · rw [ite_eq_left (hv.mpr hw), CNF.modelCountOn_denseRelabel, SharpKSAT_of_width hw]
  · rw [ite_eq_right (fun hvalid => hw (hv.mp hvalid)), SharpKSAT_of_not_width hw]

/-- The contrapositive size-to-variable counting step of
[MITHardnessGroup2026SH, v2, §2.2, Corollary 2.3], extended to fixed widths `k ≥ 2`.
A power saving in variables plus clauses yields a power saving in occurring variables.

Polynomial-time dense relabeling preserves clause width and model count. The polynomial factor
charges the original encoded length, including large labels and repeated clauses. -/
theorem ComputableInPowerExpTime.SharpKSAT_numVars_of_size {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (h : ComputableInPowerExpTime (SharpKSAT k) encCNF encNat (fun φ => φ.numVars + φ.length) p) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ComputableInPowerExpTime (SharpKSAT k) encCNF encNat CNF.numVars q := by
  obtain ⟨q, hq, hq1, hcount⟩ := CountingSparsify.computableInPowerExpTime_declaredCount_of_size
    hk hp hp1 h
  have hcomp := hcount.comp_polyTime computableInPolyTime_prepareDense
    (K := 0) (b := 1) (μA := CNF.numVars) (fun _ => by simp) zero_le_one hq.le
  have hcount_eq : (fun x : Unit × ℕ × CNF ℕ =>
      let (_, declared, formula) := x
      if CNF.validDeclaredInput k declared formula then
        formula.modelCountOn (Finset.range declared) else 0) ∘ prepareDense = SharpKSAT k := by
    exact funext (guardedCount_denseRelabel k)
  refine ⟨q, hq, hq1, ?_⟩
  simpa only [one_mul, hcount_eq] using hcomp

/-- The contrapositive size-to-variable decision step of
[MITHardnessGroup2026SH, v2, §2.2, Corollary 2.3], for fixed widths `k ≥ 2`.
A solver with a fixed power saving in occurring variables plus clauses yields a solver with a
fixed power saving in occurring variables. The polynomial factor charges the original encoded
length. -/
theorem DecidableInPowerExpTime.KSAT_numVars_of_size {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hp : 0 < p) (hp1 : p < 1)
    (h : DecidableInPowerExpTime (KSAT k) encCNF (fun φ => φ.numVars + φ.length) p) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ DecidableInPowerExpTime (KSAT k) encCNF CNF.numVars q := by
  obtain ⟨q, hq, hq1, hdec⟩ := CountingSparsify.decidableInPowerExpTime_declaredSat_of_size
    hk hp hp1 h
  have hmem (φ : CNF ℕ) : φ ∈ KSAT k ↔ prepareDense φ ∈ CountingSparsify.declaredSat k := by
    change ((∀ c ∈ φ, c.length ≤ k) ∧ φ.Satisfiable) ↔
      (CNF.validDeclaredInput k φ.numVars φ.denseRelabel = true ∧ φ.denseRelabel.Satisfiable)
    rw [valid_dense_iff_width, CNF.satisfiable_denseRelabel]
  refine ⟨q, hq, hq1, ?_⟩
  simpa only [one_mul] using DecidableInPowerExpTime.of_polyTime_reduction
    (μA := CNF.numVars) computableInPolyTime_prepareDense hmem (K := 0) (b := 1)
    (fun _ => by simp) zero_le_one hq.le hdec


private def prepareDeclaredDense (φ : CNF ℕ) : DeclaredCNF :=
  ⟨φ.numVars, φ.denseRelabel⟩

private theorem computableInPolyTime_prepareDeclaredDense :
    ComputableInPolyTime prepareDeclaredDense encCNF encDeclaredCNF := by
  polytime [prepareDeclaredDense]

/-- The randomized size-to-variable decision transfer in
[MITHardnessGroup2026SH, v2, §7, Theorem 7.1(a)] for fixed widths `k ≥ 2`.
Dense relabeling preserves satisfiability and width. On the sparse leaves, amplification uses
a number of repetitions linear in the declared variable count, which preserves the power
saving. Every leaf reads a prefix of a single shared seed, and a union bound controls the
total error. The time bound charges the original encoded length. -/
theorem SolvesWithErrorInPowerExpTime.KSAT_numVars_of_size {k : ℕ} (hk : 2 ≤ k)
    {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (h : SolvesWithErrorInPowerExpTime (PromiseProblem.ofSet (KSAT k)) encCNF ErrorModel.bounded
      (fun φ => φ.numVars + φ.length) p) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ SolvesWithErrorInPowerExpTime
      (PromiseProblem.ofSet (KSAT k)) encCNF ErrorModel.bounded CNF.numVars q := by
  obtain ⟨q, hq, hq₁, hsolver⟩ := CountingSparsify.solvesWithErrorInPowerExpTime_declaredSat_of_size
    hk hp hp₁ h
  have hmem (φ : CNF ℕ) : φ ∈ KSAT k ↔ CNF.validDeclaredInput k (prepareDeclaredDense φ).numVars
      (prepareDeclaredDense φ).formula = true ∧ (prepareDeclaredDense φ).formula.Satisfiable := by
    change ((∀ c ∈ φ, c.length ≤ k) ∧ φ.Satisfiable) ↔
      (CNF.validDeclaredInput k φ.numVars φ.denseRelabel = true ∧ φ.denseRelabel.Satisfiable)
    rw [valid_dense_iff_width, CNF.satisfiable_denseRelabel]
  refine ⟨q, hq, hq₁, ?_⟩
  simpa only [one_mul] using hsolver.of_polyTime_promiseReduction
    (A := PromiseProblem.ofSet (KSAT k)) (μ := CNF.numVars)
    computableInPolyTime_prepareDeclaredDense
    (fun φ hφ => (hmem φ).mp hφ) (fun φ hφ hmem' => hφ ((hmem φ).mpr hmem'))
    (K := 0) (b := 1) (fun _ => by simp [prepareDeclaredDense]) zero_le_one hq.le

/-- The size-to-variable step for bounded-error exact counting in
[MITHardnessGroup2026SH, v2, §7, Theorem 7.1(a)], for fixed widths `k ≥ 2`.
On each sparse leaf, amplification makes the error small enough that a shared random seed gives
all counts correctly with probability at least `2 / 3`. The disjoint leaf contributions sum to
the original count.

The paper counts all declared variables, including unused ones (v2, footnote 2). Here
`SharpKSAT` counts assignments to the occurring variables, and `CNF.numVars` measures
their number. Dense relabeling preserves clause width and model count. The declared range
initially consists of exactly those relabeled variables and is kept fixed for every leaf,
including when its support shrinks. The polynomial factor charges the original encoded
length. -/
theorem ComputesWithErrorInPowerExpTime.SharpKSAT_numVars_of_size {k : ℕ} (hk : 2 ≤ k)
    {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    (h : ComputesWithErrorInPowerExpTime (SharpKSAT k) encCNF encNat (1 / 3)
      (fun φ => φ.numVars + φ.length) p) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧
      ComputesWithErrorInPowerExpTime (SharpKSAT k) encCNF encNat (1 / 3) CNF.numVars q := by
  obtain ⟨q, hq, hq₁, hcount⟩ :=
    CountingSparsify.computesWithErrorInPowerExpTime_declaredCount_of_size hk hp hp₁ h
  have heq : (fun a : DeclaredCNF => if CNF.validDeclaredInput k a.numVars a.formula then
      a.formula.modelCountOn (Finset.range a.numVars) else 0) ∘ prepareDeclaredDense =
      SharpKSAT k :=
    funext (guardedCount_denseRelabel k)
  refine ⟨q, hq, hq₁, ?_⟩
  simpa only [one_mul, heq] using hcount.of_polyTime_reduction (μ := CNF.numVars)
    (K := 0) (b := 1) computableInPolyTime_prepareDeclaredDense
    (fun _ => by simp [prepareDeclaredDense]) zero_le_one hq.le

end Cslib.Complexity
