/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.EncodedEndpoint
public import CslibFrontier.Computability.LogSpaceDerandomization.HierarchyNumExpr
public import CslibFrontier.Foundations.Analysis.SignedDigitStream.NumStream

/-!
# The value digits of a descriptor

The digits of the value operand of a descriptor's term, in the common port unit `2 ^ c`, from
earlier answers. An exact line reads the weight of a base port, which is one or one half and lies
in bin zero or bin one. A preparation, direct or negative line reads one earlier row. A product
reads its right row at the midpoint reached by its left row, and multiplies by the midpoint
factor. A copy reads its row and the source detectors at the parent of the cursor, and multiplies
by the copy weight.
The midpoint factor times two normalized operands, without the change of unit, also gives the
terms of the midpoint lines of rewards.

## Main definitions

* `DescriptorRead`: earlier answers on natural-number representatives: base ports and weights,
  row port positions, and the digits of row ports and vectors.
* `DescriptorRead.Agrees`: the answers agree with a port system and its estimates below a budget.
* `Desc.portDigits`: the digits of the value operand of a descriptor.
* `midpointProductDigits`: the digits of the midpoint factor times two normalized operands.

## Main results

* `Desc.portDigits_value`: the digits represent the value of the term, in the unit `2 ^ c`, at
  every descriptor with an endpoint.
* `midpointProductDigits_value`: the digits of a midpoint product represent it.
-/

public section

namespace Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
open Matrix

open Cslib Cslib.Probability Cslib.SignedDigitStream NormalizedMoments
open Cslib.LogSpaceDerandomization.FourthRootHierarchyParams

/-! ### Exact lines -/

/-- The digits of the bin `k` of a base entry of weight `n / 2`, in units of `2 ^ c`. -/
@[expose] def exactBinDigit (c k n t : ℕ) : Dig :=
  if k = 0 ∧ n = 2 then unitBitDigit c t
  else if k = 1 ∧ n = 1 then unitBitDigit (c - 3) t else zeroDig

/-- The digits of a base bin represent its value. -/
theorem exactBinDigit_value (HP : FourthRootHierarchyParams 16 1 16 32 8) {c k n : ℕ}
    (hc : 3 ≤ c) (hn : n ≤ 2) :
    (2 : ℝ) ^ c * streamVal (fun t => (exactBinDigit c k n t).val) =
      binFn HP k (fun _ => 1) (((n : ℝ) / 2) / rate k) := by
  rw [binFn_half HP k n hn]
  by_cases h₀ : k = 0 ∧ n = 2
  · obtain ⟨rfl, rfl⟩ := h₀
    simp only [exactBinDigit, and_self, ↓reduceIte, streamVal_unitBitDigit]
    exact mul_inv_cancel₀ (by positivity)
  by_cases h₁ : k = 1 ∧ n = 1
  · obtain ⟨rfl, rfl⟩ := h₁
    have he : (fun t => (exactBinDigit c 1 1 t).val) = fun t => (unitBitDigit (c - 3) t).val := by
      funext t
      simp [exactBinDigit]
    rw [he, streamVal_unitBitDigit]
    have hpow : (2 : ℝ) ^ c = 2 ^ 3 * 2 ^ (c - 3) := by
      rw [← pow_add, show 3 + (c - 3) = c by omega]
    rw [hpow, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    norm_num
  · simp [exactBinDigit, h₀, h₁, zeroDig, streamVal]

/-! ### Products -/

/-- The product of the midpoint factor `P ^ 4 / (2 ^ l * side P l) ^ 4` with the two operands, in
their unit. -/
@[expose] def midpointProductExpr (P l : ℕ) : NumExpr Bool :=
  .mul (.const (P ^ 4) ((2 ^ l * sideData P l) ^ 4)) (.mul (.leaf false) (.leaf true))

/-- The product of the midpoint factor with the two operands, in the unit `2 ^ c` of the
operands. -/
@[expose] def productExpr (c P l : ℕ) : NumExpr Bool :=
  .add (c + 1) 1 (midpointProductExpr P l) (.const 0 1)

private theorem midScale_eq (P l : ℕ) [Fact P.Prime] :
    ((P ^ 4 : ℕ) : ℝ) / (((2 ^ l * sideData P l) ^ 4 : ℕ) : ℝ) = midScale P l := by
  have hP : (0 : ℝ) < P := by exact_mod_cast (Fact.out : P.Prime).pos
  have hl : (0 : ℝ) < side P l := by exact_mod_cast side_pos P l (Fact.out : P.Prime).pos
  rw [midScale, rate, gridMass, sideData_eq_side]
  push_cast
  field_simp

/-- The midpoint product is normalized for normalized operands, with the value of the midpoint
factor times their product. -/
private theorem midpointProductExpr_spec (P l : ℕ) [Fact P.Prime] {f : Bool → ℝ}
    (hl : |f false| ≤ 1) (hr : |f true| ≤ 1) :
    (midpointProductExpr P l).Valid f ∧
      (midpointProductExpr P l).eval f = midScale P l * (f false * f true) := by
  have hs : 0 < sideData P l := by
    rw [sideData_eq_side]
    exact side_pos P l (Fact.out : P.Prime).pos
  have hden' : 0 < (2 ^ l * sideData P l) ^ 4 := by positivity
  have hden : (0 : ℝ) < (((2 ^ l * sideData P l) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hden'
  have hmid : ((P ^ 4 : ℕ) : ℝ) ≤ (((2 ^ l * sideData P l) ^ 4 : ℕ) : ℝ) := by
    rw [← div_le_one hden, midScale_eq]
    exact (midScale_mem (P := P) l).2
  refine ⟨⟨⟨by exact_mod_cast hmid, hden'⟩, hl, hr⟩, ?_⟩
  change ((P ^ 4 : ℕ) : ℝ) / (((2 ^ l * sideData P l) ^ 4 : ℕ) : ℝ) * (f false * f true) = _
  rw [midScale_eq]

/-- The digits of the product of a product line. -/
@[expose] def productDigits (c P l : ℕ) (left right : ℕ → Dig) : ℕ → Dig :=
  (productExpr c P l).digits fun b => if b then right else left

/-- The digits of a product represent the midpoint factor times the product of the two operands,
in their unit `2 ^ c`, when the operands and the result fit the unit. -/
theorem productDigits_value (c P l : ℕ) [Fact P.Prime] {left right : ℕ → Dig} {a b : ℝ}
    (ha : (2 : ℝ) ^ c * streamVal (fun t => (left t).val) = a)
    (hb : (2 : ℝ) ^ c * streamVal (fun t => (right t).val) = b)
    (ha' : |a| ≤ 2 ^ c) (hb' : |b| ≤ 2 ^ c) (hab : |midScale P l * (a * b)| ≤ 2 ^ c) :
    (2 : ℝ) ^ c * streamVal (fun t => (productDigits c P l left right t).val) =
      midScale P l * (a * b) := by
  have hU : (0 : ℝ) < 2 ^ c := by positivity
  let f : Bool → ℝ := fun o => streamVal fun t => ((if o then right else left) t).val
  have hf : f false = a / 2 ^ c ∧ f true = b / 2 ^ c := by
    rw [eq_div_iff hU.ne', eq_div_iff hU.ne', mul_comm, mul_comm (f true)]
    exact ⟨ha, hb⟩
  have hn {z : ℝ} (hz : |z| ≤ 2 ^ c) : |z / 2 ^ c| ≤ 1 := by
    rw [abs_div, abs_of_pos hU, div_le_one hU]
    exact hz
  obtain ⟨hmv, hme⟩ := midpointProductExpr_spec P l (f := f) (hf.1 ▸ hn ha')
    (hf.2 ▸ hn hb')
  have heval : (productExpr c P l).eval f = midScale P l * (a * b) / 2 ^ c := by
    simp only [productExpr, NumExpr.eval, hme, hf.1, hf.2, Nat.cast_zero, Nat.cast_one,
      zero_div, add_zero]
    field_simp
    ring
  have hvalid : (productExpr c P l).Valid f := by
    refine ⟨hmv, ⟨zero_le_one, one_pos⟩, le_rfl, ?_⟩
    change |(productExpr c P l).eval f| ≤ 1
    rw [heval]
    exact hn hab
  unfold productDigits
  rw [NumExpr.streamVal_digits _ hvalid]
  change (2 : ℝ) ^ c * (productExpr c P l).eval f = _
  rw [heval]
  field_simp

/-- The digits of the product of the midpoint factor with two operands, in their unit. -/
@[expose] def midpointProductDigits (P l : ℕ) (left right : ℕ → Dig) : ℕ → Dig :=
  (midpointProductExpr P l).digits fun b => if b then right else left

/-- The digits of a midpoint product represent the midpoint factor times the product of the two
operands, when the operands are normalized. -/
theorem midpointProductDigits_value (P l : ℕ) [Fact P.Prime] {left right : ℕ → Dig} {a b : ℝ}
    (ha : streamVal (fun t => (left t).val) = a) (hb : streamVal (fun t => (right t).val) = b)
    (ha' : |a| ≤ 1) (hb' : |b| ≤ 1) :
    streamVal (fun t => (midpointProductDigits P l left right t).val) =
      midScale P l * (a * b) := by
  let f : Bool → ℝ := fun o => streamVal fun t => ((if o then right else left) t).val
  have hl : f false = a := ha
  have hr : f true = b := hb
  obtain ⟨hvalid, heval⟩ := midpointProductExpr_spec P l (f := f) (hl ▸ ha') (hr ▸ hb')
  unfold midpointProductDigits
  rw [NumExpr.streamVal_digits _ hvalid, heval, hl, hr]

/-! ### Copies -/

/-- The maximum of zero and the first `n` detector leaves `some i`. -/
@[expose] def detectorMaxExpr : ℕ → NumExpr (Option ℕ)
  | 0 => .const 0 1
  | n + 1 => .maximum (detectorMaxExpr n) (.leaf (some n))

/-- The maximum expression is normalized and computes the running maximum of normalized
values. -/
theorem detectorMaxExpr_spec {P : ℕ} {a : Option ℕ → ℝ}
    (v : ℕ → Environment P 3 → ZMod P → ℝ) (σ : Environment P 3) (z : ZMod P) (n : ℕ)
    (hv : ∀ i < n, a (some i) = v i σ z ∧ |a (some i)| ≤ 1) :
    (detectorMaxExpr n).Valid a ∧ (detectorMaxExpr n).eval a = maxVec v n σ z := by
  induction n with
  | zero => norm_num [detectorMaxExpr, NumExpr.Valid, NumExpr.eval, maxVec]
  | succ n ih =>
    obtain ⟨hvalid, hval⟩ := ih fun i hi => hv i (Nat.lt_succ_of_lt hi)
    obtain ⟨h, hb⟩ := hv n (Nat.lt_succ_self n)
    refine ⟨⟨hvalid, hb⟩, ?_⟩
    simp only [detectorMaxExpr, NumExpr.eval, hval, h, maxVec]
    rw [Finset.range_add_one, Finset.fold_insert Finset.notMem_range_self, max_comm]

/-- The maximum of the first `n` detectors is plain with the detector leaves below `n`. -/
theorem plain_detectorMaxExpr (n : ℕ) :
    (detectorMaxExpr n).Plain fun o => ∃ l < n, o = some l := by
  induction n with
  | zero => trivial
  | succ n ih =>
    exact ⟨ih.mono fun o ⟨l, hl, ho⟩ => ⟨l, hl.trans (Nat.lt_succ_self n), ho⟩,
      n, Nat.lt_succ_self n, rfl⟩

/-- The maximum of the first `n` detectors is normalized if these detectors are. -/
theorem valid_detectorMaxExpr {a : Option ℕ → ℝ} (n : ℕ) (h : ∀ l < n, |a (some l)| ≤ 1) :
    (detectorMaxExpr n).Valid a := by
  induction n with
  | zero => exact ⟨Nat.zero_le 1, Nat.one_pos⟩
  | succ n ih =>
    exact ⟨ih fun l hl => h l (hl.trans (Nat.lt_succ_self n)), h n (Nat.lt_succ_self n)⟩

/-- The value leaf `none` times the copy weight: one for the primary copy, and otherwise the copy
cutoff of the maximum of the first `rounds` detector leaves. -/
@[expose] def copyExpr (primary : Bool) (rounds : ℕ) : NumExpr (Option ℕ) :=
  .mul (.leaf none) (if primary then .const 1 1 else exprκ 0 (detectorMaxExpr rounds))

/-- The digits of a value times the copy weight, in the unit of the value. -/
@[expose] def copyDigits (primary : Bool) (rounds : ℕ) (value : ℕ → Dig)
    (detector : ℕ → ℕ → Dig) : ℕ → Dig :=
  (copyExpr primary rounds).digits fun o => o.elim value detector

/-- The digits of a copy represent the copy weight times the value. The detectors are read only
for a copy other than the primary one. -/
theorem copyDigits_value {P : ℕ} (i : Fin (concreteParams.m + 1)) (σ : Environment P 3)
    (z : ZMod P) (V : ℕ → Environment P 3 → ZMod P → ℝ) {value : ℕ → Dig}
    {detector : ℕ → ℕ → Dig} {U v : ℝ}
    (hv : U * streamVal (fun t => (value t).val) = v) (hv' : |v| ≤ U)
    (hdet : i ≠ 0 → ∀ l < concreteParams.k,
      (streamVal fun t => (detector l t).val) = V l σ z ∧ |V l σ z| ≤ 1) :
    U * streamVal (fun t => (copyDigits (decide (i = 0)) concreteParams.k value detector t).val) =
      detectorWeight concreteParams.κ (maxVec V concreteParams.k σ) i z * v := by
  rcases ((abs_nonneg v).trans hv').eq_or_lt with rfl | hU
  · rw [← hv, zero_mul, zero_mul, mul_zero]
  let a : Option ℕ → ℝ := fun o => streamVal fun t => (o.elim value detector t).val
  let W : NumExpr (Option ℕ) :=
    if decide (i = 0) then .const 1 1 else exprκ 0 (detectorMaxExpr concreteParams.k)
  have hw : W.Valid a ∧ W.eval a = detectorWeight concreteParams.κ (maxVec V concreteParams.k σ)
      i z := by
    by_cases hi : i = 0
    · simp [W, hi, NumExpr.Valid, NumExpr.eval, detectorWeight]
    · obtain ⟨hvalid, hval⟩ := detectorMaxExpr_spec (a := a) V σ z concreteParams.k
        fun l hl => by
          obtain ⟨h, hm⟩ := hdet hi l hl
          exact ⟨h, by rwa [← h] at hm⟩
      obtain ⟨hκ, hκval⟩ := exprκ_spec 0 hvalid
      simp only [W, hi, decide_false, Bool.false_eq_true, ↓reduceIte, detectorWeight]
      exact ⟨hκ, by rw [hκval, hval, pow_zero, one_mul]⟩
  have hav : |a none| ≤ 1 := by
    change |streamVal fun t => (value t).val| ≤ 1
    rw [← mul_le_mul_iff_right₀ hU, mul_one, ← abs_of_pos hU, ← abs_mul, abs_of_pos hU, hv]
    exact hv'
  have hvalid : (copyExpr (decide (i = 0)) concreteParams.k).Valid a := ⟨hav, hw.1⟩
  unfold copyDigits
  rw [NumExpr.streamVal_digits _ hvalid]
  change U * (a none * W.eval a) = _
  rw [hw.2, ← mul_assoc, show U * a none = v from hv, mul_comm]

/-! ### Descriptor reads -/

/-- Earlier answers used by a descriptor, on natural-number representatives: the targets and
weights `n / 2` of the base ports, and the positions and digits of row ports and the digits of
vectors at a cursor. -/
structure DescriptorRead (m : ℕ) where
  /-- The target of an outgoing base port. -/
  basePort : ℕ → ℕ → Option ℕ
  /-- Twice the weight of an outgoing base port. -/
  baseCount : ℕ → ℕ → ℕ
  /-- The position of a row port at a cursor. -/
  position : RowCallData m → ℕ → Option ℕ
  /-- The digits of a row port at a cursor, in the common port unit. -/
  row : RowCallData m → ℕ → ℕ → Dig
  /-- The digits of a vector at a cursor. -/
  vector : VecCallData → ℕ → ℕ → Dig

/-- Earlier answers agree with a port system and its estimates: the base ports and their
weights at every vertex, and the rows and vectors at budgets below `M` by at least the slack `d`,
with row ports in the unit `2 ^ c`. -/
structure DescriptorRead.Agrees {HP : FourthRootHierarchyParams 16 1 16 32 8} {P N : ℕ}
    [Fact P.Prime] {B : HierarchyBase HP}
    (read : DescriptorRead HP.m) (Q : PortSystem P B N) (E : ℕ → Estimates P HP) (c M d : ℕ) :
    Prop where
  basePort (x : ZMod P) (q : Fin N) : (Q.base x q).map ZMod.val = read.basePort x.val q.val
  baseCount_le (x : ZMod P) (q : Fin N) : read.baseCount x.val q.val ≤ 2
  stage (x : ZMod P) (q : Fin N) (y : ZMod P) (h : Q.base x q = some y) :
    B.stage P 0 x y = read.baseCount x.val q.val / 2
  position : Q.PositionReadAgrees M d read.position
  row (task : RowTask P HP) (clock : ℕ) (env : Environment P 3) (port : Fin N) (x : ZMod P)
      (hclock : clock + d ≤ M) :
    (2 : ℝ) ^ c * streamVal (fun t => (read.row ⟨.ofTask task, clock, ofEnv env, port.val⟩
      x.val t).val) = Q.val E task clock env x port
  vector (task : VecTask P) (clock : ℕ) (env : Environment P 3) (x : ZMod P)
      (hclock : clock + d ≤ M) :
    (streamVal fun t => (read.vector ⟨.ofTask task, clock, ofEnv env⟩ x.val t).val) =
      (E clock).vec task env x

namespace Desc

variable {m : ℕ}

/-- The digits of the value operand of the line of a descriptor at the cursor `x`, given the
visit data of the descriptor, in the unit `2 ^ c`. Missing answers give the zero stream. -/
@[expose] def lineDigits (D : Desc m) (read : DescriptorRead m) (c : ℕ) (τ : RowTaskData m)
    (rounds N d P : ℕ) (visit : DescVisitData) (x : ℕ) : ℕ → Dig :=
  let k := D.exponent τ.frame.a d
  let call (task : RowTaskData m) (q : ℕ) : RowCallData m :=
    ⟨task, visit.tableBudget, visit.environment, q⟩
  match D.kind with
  | .exact => exactBinDigit c k (read.baseCount x (D.left % N))
  | .product =>
    (((τ.resolveLeft rounds).bind fun left =>
      (read.position (call left (D.left % N)) x).map fun z =>
        productDigits c P τ.stage (read.row (call left (D.left % N)) x)
          (read.row (call (τ.right k) (D.right % N)) z))).getD fun _ => zeroDig
  | .copy i j =>
    let r := call (τ.copy P k i j) (D.left % N)
    copyDigits (decide (i = 0)) rounds (read.row r (x / (m + 1)))
      fun l => read.vector (r.sourceDetectorCall l) (x / (m + 1))
  | kind =>
    (kind.firstRowTask τ rounds P k).elim (fun _ => zeroDig) fun task =>
      read.row (call task (D.left % N)) x

/-- The digits of the value operand of a descriptor at the cursor `x`, in the unit `2 ^ c`, or the
zero stream if the descriptor or its source fails the tests of the visit prelude. -/
@[expose] noncomputable def portDigits (D : Desc m) (read : DescriptorRead m) (c : ℕ)
    (p : EstimatorParams) (τ : RowTaskData m) (rounds N M d P : ℕ) (σ : EnvData 3) (x : ℕ) :
    ℕ → Dig :=
  (D.visitPrelude p τ M d P σ x).elim (fun _ => zeroDig) fun visit =>
    D.lineDigits read c τ rounds N d P visit x

section Value

variable {P N : ℕ} [Fact P.Prime] [NeZero N] {B : HierarchyBase concreteParams}
  {E : ℕ → Estimates P concreteParams} (Q : PortSystem P B N) (D : Desc concreteParams.m)
  (τ : RowTask P concreteParams) {M d c : ℕ} {read : DescriptorRead concreteParams.m}

open Classical in
include Q in
/-- At a visit whose budget leaves the slack, the digits of the line of a descriptor with an
endpoint represent the value of its term at that budget and environment. -/
theorem lineDigits_value (hread : read.Agrees Q E c M d)
    (hcap : lineCap concreteParams ≤ (2 : ℝ) ^ c) (b clock : ℕ) (w : List (Letter 3))
    (σ : Environment P 3) (hE : (E clock).Shaped) (hclock : clock + d ≤ M) {x y : ZMod P}
    (hpt : Q.termPt τ (D.line τ.frame.a d) clock σ x (D.ports N) = some y) :
    (2 : ℝ) ^ c * streamVal (fun t => (D.lineDigits read c (.ofTask τ) concreteParams.k N d P
      ⟨b, clock, w, ofEnv σ⟩ x.val t).val) =
      Q.termVal E τ (D.line τ.frame.a d) clock σ x (D.ports N) := by
  have hleft : (D.ports N).1.val = D.left % N := rfl
  have hright : (D.ports N).2.val = D.right % N := rfl
  have hscale : (RowTaskData.ofTask τ).frame.a = τ.frame.a := rfl
  have hfirst (κ : DescKind (Fin (concreteParams.m + 1))) :=
    DescKind.firstRowTask_ofTask κ τ (D.exponent τ.frame.a d) (P := P)
  have hrow (task : RowTask P concreteParams) (q : Fin N) (z : ZMod P) :=
    hread.row task clock σ q z hclock
  have hcap' {v : ℝ} (h : 0 ≤ v ∧ v ≤ lineCap concreteParams) : |v| ≤ 2 ^ c :=
    (abs_of_nonneg h.1).trans_le (h.2.trans hcap)
  have hbound (task : RowTask P concreteParams) (q : Fin N) (z : ZMod P) :
      |Q.val E task clock σ z q| ≤ 2 ^ c :=
    hcap' ((Q.val_mem hE task σ z q).imp_right (·.trans tableCap_le_lineCap))
  have hm := Q.termVal_mem τ hE (D.line τ.frame.a d) σ x (D.ports N)
  cases hk : D.kind with
  | prep | direct | neg =>
    simp only [lineDigits, hk, hscale, hfirst, Desc.line, DescKind.line, PortSystem.termPt,
      PortSystem.termVal, PortSystem.lineVal, ← hleft] at hpt ⊢
    try split_ifs at hpt ⊢
    simpa only [Option.map_some, Option.elim_some] using hrow _ _ x
  | exact =>
    simp only [Desc.line, hk, DescKind.line, PortSystem.termPt, PortSystem.linePt,
      PortSystem.single] at hpt
    split_ifs at hpt <;> try simp only [Option.filter_none, reduceCtorEq] at hpt
    obtain ⟨hy, -⟩ := Option.filter_eq_some_iff.mp hpt
    simp only [lineDigits, hk, hscale, Desc.line, DescKind.line, PortSystem.termVal,
      PortSystem.lineVal, hy, Option.elim_some, hread.stage x _ y hy, ← hleft]
    exact exactBinDigit_value concreteParams (by linarith [(caps_le_of_lineCap_le hcap).1])
      (hread.baseCount_le x _)
  | product =>
    simp only [Desc.line, hk, DescKind.line, PortSystem.termPt, PortSystem.linePt] at hpt
    cases hl : τ.leftKind with
    | none => simp [hl] at hpt
    | some κ =>
      simp only [hl] at hpt
      obtain ⟨z, hz, -⟩ := Option.bind_eq_some_iff.mp hpt
      obtain ⟨hz, hY⟩ := Option.filter_eq_some_iff.mp hz
      have hpos := hread.position (τ.left κ) clock σ (D.ports N).1 x hclock
      rw [hz, Option.map_some] at hpos
      simp only [lineDigits, hk, hscale, ← RowTaskData.ofTask_resolveLeft, hl, Option.map_some,
        Option.bind_some, hpos, Option.getD_some, ← RowTaskData.ofTask_right, Desc.line,
        DescKind.line, PortSystem.termVal, PortSystem.lineVal, hz, Option.filter_some, hY,
        ↓reduceIte, Option.elim_some, ← hleft, ← hright] at hm ⊢
      exact productDigits_value c P τ.stage (hrow _ _ x) (hrow _ _ z) (hbound _ _ _)
        (hbound _ _ _) (hcap' hm)
  | copy i j =>
    have hparent : x.val / (concreteParams.m + 1) = (HierarchyBase.parent concreteParams x).val :=
      (parent_val x).symm
    have hcall := RowCallData.sourceDetectorCall_ofTask
      (τ.copy (D.exponent τ.frame.a d) i j) clock (D.ports N).1.val
    simp only [lineDigits, hk, hscale, ← RowTaskData.ofTask_copy, hparent, hcall, Desc.line,
      DescKind.line, PortSystem.termVal, PortSystem.lineVal, ← hleft]
    refine copyDigits_value i σ (HierarchyBase.parent concreteParams x) _ (hrow _ _ _)
      (hbound _ _ _) fun _ l _ => ⟨hread.vector _ clock σ _ hclock,
        abs_le.mpr ⟨(neg_nonpos.mpr zero_le_one).trans (hE.vec _ _ _).1, (hE.vec _ _ _).2⟩⟩

open Classical in
include Q in
/-- **The digits of the value operand** of a descriptor with an endpoint represent the value of
its term, in the unit `2 ^ c`. -/
theorem portDigits_value (hread : read.Agrees Q E c M d)
    (hcap : lineCap concreteParams ≤ (2 : ℝ) ^ c) (p : EstimatorParams) (σ : Environment P 3)
    (hE : (E (D.budget τ.frame.a M d)).Shaped) {x y : ZMod P}
    (hpos : D.pos Q p τ M d σ x = some y) :
    (2 : ℝ) ^ c * streamVal (fun t => (D.portDigits read c p (.ofTask τ) concreteParams.k N M d P
      (ofEnv σ) x.val t).val) =
      Q.termVal E τ (D.line τ.frame.a d) (D.budget τ.frame.a M d) (D.move τ p.walk M d σ) x
        (D.ports N) := by
  unfold Desc.pos at hpos
  split_ifs at hpos with h
  obtain ⟨hpt, -⟩ := Option.filter_eq_some_iff.mp hpos
  rw [portDigits, D.visitPrelude_ofTask, ite_eq_left h, Option.elim_some]
  exact D.lineDigits_value Q τ hread hcap _ _ _ _ hE h.1.budget_add_slack_le hpt

end Value

end Desc

end Cslib.LogSpaceDerandomization.HierarchyParams.H4RankEnvironment
