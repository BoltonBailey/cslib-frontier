/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Program.Assemble
public import CslibFrontier.Probability.PMF.LoopExit
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Compositional distributional execution and assembly layout for structured programs

Universe-polymorphic flat-program control-flow layouts (`Cslib.Program.CodeControlLayout`) and
compositional distributional execution judgments (`Cslib.Program.DistCodeExec`) over
`Cslib.Program.Code`, together with generic invariant preservation, finite-horizon Bellman
expected-step bounds, horizon-bounded safety transfer, and superharmonic reachability soundness for
assembled flat programs (including unbounded geometric `while` loops via
`Cslib.Probability.PMF.loopExit`).

## Main definitions

* `Cslib.Program.CodeControlLayout`: abstract flat-program assembly containment and single-step
  pure control-flow transitions for `Cslib.Program.Code`.
* `Cslib.Program.DistCodeExec`: universe-polymorphic compositional distributional execution
  judgment pairing structured code with an exit `PMF` and `ℝ≥0∞` expected-step bound.

## Main results

* `Cslib.Program.CodeControlLayout.ofFlatMachine`: build a `CodeControlLayout` for any flat program
  containing assembled blocks of a `Cslib.Program.FlatMachine`.
* `Cslib.Program.DistCodeExec.good_init`: initial-state invariant propagation from leaves.
* `Cslib.Program.DistCodeExec.support_preserves`,
  `Cslib.Program.DistCodeExec.support_preserves_of_leaf`: support invariant preservation across
  `DistCodeExec` derivations.
* `Cslib.Program.DistCodeExec.expectedStepsWithin_assemble`: finite-horizon Bellman upper bound for
  embedded `DistCodeExec` derivations.
* `Cslib.Program.DistCodeExec.safeWithin_assemble`: horizon-bounded safety transfer across
  embedded `DistCodeExec` derivations.
* `Cslib.Program.DistCodeExec.le_reach_assemble`: superharmonic reachability transfer across
  embedded `DistCodeExec` derivations.
-/

public section

open scoped ENNReal

namespace Cslib.Program

/-- Abstract flat-program assembly layout and single-step pure control-flow transitions for
`Cslib.Program.Code Op Cond`. -/
structure CodeControlLayout {Op Cond σ : Type*} (holds : Cond → σ → Prop)
    (Contains : ℕ → Code Op Cond → Prop)
    (PureStep : ℕ → ℕ → σ → Prop) : Prop where
  /-- Left subblock of `Code.seq` starts at `pc`. -/
  seq_left : ∀ {pc c₁ c₂}, Contains pc (.seq c₁ c₂) → Contains pc c₁
  /-- Right subblock of `Code.seq` starts at `pc + c₁.size`. -/
  seq_right : ∀ {pc c₁ c₂}, Contains pc (.seq c₁ c₂) → Contains (pc + c₁.size) c₂
  /-- Positive branch jumps to `pos` at `pc + neg.size + 2`. -/
  branch_pos_enter : ∀ {pc cond pos neg x},
    Contains pc (.branch cond pos neg) → holds cond x → PureStep pc (pc + neg.size + 2) x
  /-- Positive branch subblock starts at `pc + neg.size + 2`. -/
  branch_pos_contains : ∀ {pc cond pos neg},
    Contains pc (.branch cond pos neg) → Contains (pc + neg.size + 2) pos
  /-- Negative branch falls through to `neg` at `pc + 1`. -/
  branch_neg_enter : ∀ {pc cond pos neg x},
    Contains pc (.branch cond pos neg) → ¬holds cond x → PureStep pc (pc + 1) x
  /-- Negative branch subblock starts at `pc + 1`. -/
  branch_neg_contains : ∀ {pc cond pos neg},
    Contains pc (.branch cond pos neg) → Contains (pc + 1) neg
  /-- Trailing jump after `neg` skips `pos` to `pc + (Code.branch cond pos neg).size`. -/
  branch_neg_jump : ∀ {pc cond pos neg x},
    Contains pc (.branch cond pos neg) →
      PureStep (pc + 1 + neg.size) (pc + (Code.branch cond pos neg).size) x
  /-- Active `Code.loop` guard jumps to the body at `pc + 2`. -/
  loop_enter : ∀ {pc cond body x},
    Contains pc (.loop cond body) → holds cond x → PureStep pc (pc + 2) x
  /-- `Code.loop` body subblock starts at `pc + 2`. -/
  loop_body : ∀ {pc cond body}, Contains pc (.loop cond body) → Contains (pc + 2) body
  /-- Back-jump after `Code.loop` body returns to `pc`. -/
  loop_back : ∀ {pc cond body x},
    Contains pc (.loop cond body) → PureStep (pc + 2 + body.size) pc x
  /-- Exiting `Code.loop` falls through to `pc + 1`. -/
  loop_exit_enter : ∀ {pc cond body x},
    Contains pc (.loop cond body) → ¬holds cond x → PureStep pc (pc + 1) x
  /-- Exit jump of `Code.loop` transfers from `pc + 1` to `pc + (Code.loop cond body).size`. -/
  loop_exit_jump : ∀ {pc cond body x},
    Contains pc (.loop cond body) →
      PureStep (pc + 1) (pc + (Code.loop cond body).size) x
  /-- Active `Code.loopUntil` guard falls through to the body at `pc + 1`. -/
  loopUntil_enter : ∀ {pc cond body x},
    Contains pc (.loopUntil cond body) → ¬holds cond x → PureStep pc (pc + 1) x
  /-- `Code.loopUntil` body subblock starts at `pc + 1`. -/
  loopUntil_body : ∀ {pc cond body}, Contains pc (.loopUntil cond body) → Contains (pc + 1) body
  /-- Back-jump after `Code.loopUntil` body returns to `pc`. -/
  loopUntil_back : ∀ {pc cond body x},
    Contains pc (.loopUntil cond body) → PureStep (pc + 1 + body.size) pc x

/-- Build a `CodeControlLayout` for any flat program `p` containing assembled blocks of a
`Cslib.Program.FlatMachine`, requiring only the three one-step jump/branch laws. -/
theorem CodeControlLayout.ofFlatMachine {I : InstructionSet}
    (F : FlatMachine I) {σ : Type*} (holds : I.Test → σ → Prop)
    (p : List F.Instr) (PureStep : ℕ → ℕ → σ → Prop)
    {assemble : Code I.Op I.Test → ℕ → List F.Instr}
    (hasm : ∀ c pc, assemble c pc = c.assemble F pc)
    (hgoto : ∀ {pc label x}, p[pc]? = some (F.goto label) → PureStep pc label x)
    (hjumpIf_pos : ∀ {pc label t x},
      p[pc]? = some (F.jumpIf t label) → holds t x → PureStep pc label x)
    (hjumpIf_neg : ∀ {pc label t x},
      p[pc]? = some (F.jumpIf t label) → ¬holds t x → PureStep pc (pc + 1) x) :
    CodeControlLayout holds (fun pc c => Contains p pc (assemble c pc))
      PureStep := by
  have heq : assemble = fun c pc => c.assemble F pc := funext fun c => funext (hasm c)
  subst heq
  refine ⟨fun hp => hp.append_left,
    fun hp => by simpa only [Code.length_assemble F] using hp.append_right,
    fun hp hc => hjumpIf_pos hp.head hc,
    fun {pc _ _ neg} hp => by
      have hc := (hp.cons_tail.append_right (q₁ := neg.assemble F (pc + 1))).cons_tail
      rwa [Code.length_assemble F,
        show pc + 1 + neg.size + 1 = pc + neg.size + 2 by omega] at hc,
    fun hp hc => hjumpIf_neg hp.head hc,
    fun hp => hp.cons_tail.append_left,
    fun {pc _ pos neg _} hp => by
      have hj := (hp.cons_tail.append_right (q₁ := neg.assemble F (pc + 1))).head
      rw [Code.length_assemble F] at hj
      simpa only [Code.size,
        show pc + neg.size + pos.size + 2 = pc + (neg.size + pos.size + 2) by omega] using
        hgoto hj,
    fun hp hc => hjumpIf_pos hp.head hc,
    fun hp => by simpa only [Nat.add_assoc] using hp.cons_tail.cons_tail.append_left,
    fun {pc _ body _} hp => hgoto (by
      have hj := (hp.cons_tail.cons_tail.append_right (q₁ := body.assemble F (pc + 2))).head
      rwa [Code.length_assemble F, show pc + 1 + 1 = pc + 2 by omega] at hj),
    fun hp hc => hjumpIf_neg hp.head hc,
    fun hp => by
      simpa only [Code.size, Nat.add_assoc] using hgoto hp.cons_tail.head,
    fun hp hc => hjumpIf_neg hp.head hc,
    fun hp => hp.cons_tail.append_left,
    fun {pc _ body _} hp => hgoto (by
      simpa only [Code.length_assemble F] using
        (hp.cons_tail.append_right (q₁ := body.assemble F (pc + 1))).head)⟩

/-- Universe-polymorphic compositional distributional execution judgment over
`Cslib.Program.Code Op Cond` with guard semantics `holds`, entry/state invariant `Good`, and leaf
relation `leaf`. -/
inductive DistCodeExec {Op Cond σ : Type*} (holds : Cond → σ → Prop) (Good : σ → Prop)
    (leaf : Code Op Cond → σ → PMF σ → ℝ≥0∞ → Prop) :
    Code Op Cond → σ → PMF σ → ℝ≥0∞ → Prop where
  /-- Embed a leaf execution certificate. -/
  | of_leaf {c : Code Op Cond} {x : σ} {μ : PMF σ} {T : ℝ≥0∞} :
      leaf c x μ T → DistCodeExec holds Good leaf c x μ T
  /-- Relax the expected running-time upper bound. -/
  | mono {c : Code Op Cond} {x : σ} {μ : PMF σ} {T₁ T₂ : ℝ≥0∞} :
      DistCodeExec holds Good leaf c x μ T₁ → T₁ ≤ T₂ →
      DistCodeExec holds Good leaf c x μ T₂
  /-- Sequential composition averaging continuation time over `μ₁`. -/
  | seq {c₁ c₂ : Code Op Cond} {x : σ} {μ₁ : PMF σ} {μ₂ : σ → PMF σ}
      {T₁ : ℝ≥0∞} {T₂ : σ → ℝ≥0∞} :
      DistCodeExec holds Good leaf c₁ x μ₁ T₁ →
      (∀ y ∈ μ₁.support, DistCodeExec holds Good leaf c₂ y (μ₂ y) (T₂ y)) →
      DistCodeExec holds Good leaf (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y)
  /-- Positive branch of `Code.branch` (`+1` control step). -/
  | branch_pos {cond : Cond} {pos neg : Code Op Cond} {x : σ} {μ : PMF σ}
      {T : ℝ≥0∞} :
      holds cond x → DistCodeExec holds Good leaf pos x μ T →
      DistCodeExec holds Good leaf (.branch cond pos neg) x μ (T + 1)
  /-- Negative branch of `Code.branch` (`+2` control steps). -/
  | branch_neg {cond : Cond} {pos neg : Code Op Cond} {x : σ} {μ : PMF σ}
      {T : ℝ≥0∞} :
      ¬holds cond x → DistCodeExec holds Good leaf neg x μ T →
      DistCodeExec holds Good leaf (.branch cond pos neg) x μ (T + 2)
  /-- Active iteration of `Code.loop` (`+2` control steps). -/
  | loop_iter {cond : Cond} {body : Code Op Cond} {x : σ} {μ₁ : PMF σ}
      {μ₂ : σ → PMF σ} {T₁ : ℝ≥0∞} {T₂ : σ → ℝ≥0∞} :
      holds cond x → DistCodeExec holds Good leaf body x μ₁ T₁ →
      (∀ y ∈ μ₁.support, DistCodeExec holds Good leaf (.loop cond body) y (μ₂ y) (T₂ y)) →
      DistCodeExec holds Good leaf (.loop cond body) x (μ₁.bind μ₂)
        (T₁ + 2 + ∑' y, μ₁ y * T₂ y)
  /-- Active iteration of `Code.loopUntil` (`+2` control steps). -/
  | loopUntil_iter {cond : Cond} {body : Code Op Cond} {x : σ} {μ₁ : PMF σ}
      {μ₂ : σ → PMF σ} {T₁ : ℝ≥0∞} {T₂ : σ → ℝ≥0∞} :
      ¬holds cond x → DistCodeExec holds Good leaf body x μ₁ T₁ →
      (∀ y ∈ μ₁.support, DistCodeExec holds Good leaf (.loopUntil cond body) y (μ₂ y) (T₂ y)) →
      DistCodeExec holds Good leaf (.loopUntil cond body) x (μ₁.bind μ₂)
        (T₁ + 2 + ∑' y, μ₁ y * T₂ y)
  /-- Geometric exit rule for `Code.loop` realizing `loopExit`. -/
  | loop_geometric {cond : Cond} {body : Code Op Cond} (I Q : σ → Prop)
      {μ_body : σ → PMF σ} {T_body : σ → ℝ≥0∞} {B_body p_exit : ℝ≥0∞} {x : σ} :
      0 < p_exit →
      (∀ z, I z → holds cond z → DistCodeExec holds Good leaf body z (μ_body z) (T_body z)) →
      (∀ z, I z → holds cond z → T_body z ≤ B_body) →
      (∀ z, I z → holds cond z →
        ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv (holds cond) I Q y) →
      (∀ z, I z → holds cond z →
        p_exit ≤ (μ_body z).toOuterMeasure {y | ¬holds cond y}) →
      (¬holds cond x → Good x) →
      Probability.PMF.LoopStateInv (holds cond) I Q x →
      DistCodeExec holds Good leaf (.loop cond body) x
        (Probability.PMF.loopExit (holds cond) μ_body x) ((B_body + 2) / p_exit + 2)

namespace DistCodeExec

variable {Op Cond σ : Type*} {holds : Cond → σ → Prop} {Good : σ → Prop}
  {leaf : Code Op Cond → σ → PMF σ → ℝ≥0∞ → Prop}

/-- If every leaf enforces `Good` on its initial state, then every `DistCodeExec` derivation
enforces `Good` on its initial state. -/
theorem good_init {c x μ T} (h : DistCodeExec holds Good leaf c x μ T)
    (hgood : ∀ {c x μ T}, leaf c x μ T → Good x) : Good x := by
  induction h with
  | of_leaf hl => exact hgood hl
  | mono _ _ ih | seq _ _ ih _ | branch_pos _ _ ih | branch_neg _ _ ih
  | loop_iter _ _ _ ih _ | loopUntil_iter _ _ _ ih _ => exact ih
  | loop_geometric _ _ _ _ _ _ _ hfr hx ih_body =>
    exact hx.elim (fun ⟨hc, hI⟩ => ih_body _ hI hc) (fun ⟨hc, _⟩ => hfr hc)

/-- Propagate a state predicate `S` across the support of a `DistCodeExec` derivation whenever
every leaf under code predicate `R` preserves `S`. -/
theorem support_preserves {R : Code Op Cond → Prop} {S : σ → Prop}
    (h_leaf : ∀ {c u μ T}, leaf c u μ T → R c → S u → ∀ y ∈ μ.support, S y)
    (h_seq : ∀ {c₁ c₂}, R (.seq c₁ c₂) → R c₁ ∧ R c₂)
    (h_bpos : ∀ {cond pos neg}, R (.branch cond pos neg) → R pos)
    (h_bneg : ∀ {cond pos neg}, R (.branch cond pos neg) → R neg)
    (h_loop : ∀ {cond body}, R (.loop cond body) → R body)
    (h_loopUntil : ∀ {cond body}, R (.loopUntil cond body) → R body)
    {c x μ T} (h : DistCodeExec holds Good leaf c x μ T) (hR : R c) (hS : S x) :
    ∀ y ∈ μ.support, S y := by
  induction h with
  | of_leaf hl => exact h_leaf hl hR hS
  | mono _ _ ih => exact ih hR hS
  | seq _ _ ih₁ ih₂ =>
    intro y hy
    obtain ⟨z, hz, hyz⟩ := (PMF.mem_support_bind_iff ..).mp hy
    exact ih₂ z hz (h_seq hR).2 (ih₁ (h_seq hR).1 hS z hz) y hyz
  | branch_pos _ _ ih => exact ih (h_bpos hR) hS
  | branch_neg _ _ ih => exact ih (h_bneg hR) hS
  | loop_iter _ _ _ ihb ihl =>
    intro y hy
    obtain ⟨z, hz, hyz⟩ := (PMF.mem_support_bind_iff ..).mp hy
    exact ihl z hz hR (ihb (h_loop hR) hS z hz) y hyz
  | loopUntil_iter _ _ _ ihb ihl =>
    intro y hy
    obtain ⟨z, hz, hyz⟩ := (PMF.mem_support_bind_iff ..).mp hy
    exact ihl z hz hR (ihb (h_loopUntil hR) hS z hz) y hyz
  | loop_geometric _ _ hp_pos _ _ hinv hp_exit _ hx_inv ih_body =>
    intro y hy
    obtain ⟨_, K, hK⟩ := Probability.PMF.mem_support_loopExit hp_pos hinv hp_exit hx_inv hy
    exact Probability.PMF.loopIter_support_of_preserves hinv
      (fun z hIz hcz hz => ih_body z hIz hcz (h_loop hR) hz) K hx_inv hS y hK

/-- Specialization of `DistCodeExec.support_preserves` without a syntactic code predicate `R`. -/
theorem support_preserves_of_leaf {S : σ → Prop}
    (h_leaf : ∀ {c u μ T}, leaf c u μ T → S u → ∀ y ∈ μ.support, S y)
    {c x μ T} (h : DistCodeExec holds Good leaf c x μ T) (hS : S x) :
    ∀ y ∈ μ.support, S y :=
  h.support_preserves (R := fun _ => True) (fun hl _ => h_leaf hl)
    (fun _ => ⟨trivial, trivial⟩) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
    (fun _ => trivial) trivial hS

/-- Finite-horizon Bellman upper bound for any `DistCodeExec` derivation embedded in a flat
program satisfying `CodeControlLayout`. -/
theorem expectedStepsWithin_assemble
    {Contains : ℕ → Code Op Cond → Prop} {PureStep : ℕ → ℕ → σ → Prop}
    (L : CodeControlLayout holds Contains PureStep)
    {F : ℕ → ℕ → σ → ℝ≥0∞}
    (hzero : ∀ pc x, F 0 pc x = 0)
    (hmono : ∀ pc x, Monotone fun N => F N pc x)
    (hstep : ∀ {pc₁ pc₂ x}, PureStep pc₁ pc₂ x → ∀ n, F (n + 1) pc₁ x ≤ 1 + F n pc₂ x)
    (hleaf : ∀ {c x μ T pc}, leaf c x μ T → Contains pc c → ∀ N,
      F N pc x ≤ T + ∑' z, μ z * F N (pc + c.size) z)
    {c x μ T} (h : DistCodeExec holds Good leaf c x μ T)
    {pc} (hp : Contains pc c) (N : ℕ) :
    F N pc x ≤ T + ∑' z, μ z * F N (pc + c.size) z := by
  have hstep_le {pc₁ pc₂ x} (hs : PureStep pc₁ pc₂ x) : ∀ n, F n pc₁ x ≤ 1 + F n pc₂ x
    | 0 => by simp [hzero]
    | n + 1 => (hstep hs n).trans (add_le_add le_rfl (hmono pc₂ x (Nat.le_succ n)))
  have htsum_step {pc₁ pc₂} (hs : ∀ z, PureStep pc₁ pc₂ z) (ν : PMF σ) (n : ℕ) :
      (∑' z, ν z * F n pc₁ z) ≤ 1 + ∑' z, ν z * F n pc₂ z :=
    (Cslib.Probability.PMF.tsum_mul_mono_support ν fun z _ => hstep_le (hs z) n).trans_eq
      (Cslib.Probability.PMF.tsum_mul_add_of_support ν fun _ _ => rfl)
  have hiter {pc bodyPc bodySize loopSize n : ℕ} {x : σ} {T₁ : ℝ≥0∞} {T₂ : σ → ℝ≥0∞}
      {μ₁ : PMF σ} {μ₂ : σ → PMF σ}
      (henter : PureStep pc bodyPc x) (hback : ∀ z, PureStep (bodyPc + bodySize) pc z)
      (ihb : F n bodyPc x ≤ T₁ + ∑' u, μ₁ u * F n (bodyPc + bodySize) u)
      (ihr : ∀ u ∈ μ₁.support, F n pc u ≤ T₂ u + ∑' z, μ₂ u z * F n (pc + loopSize) z) :
      F n pc x ≤ T₁ + 2 + (∑' u, μ₁ u * T₂ u) +
        ∑' z, (μ₁.bind μ₂) z * F n (pc + loopSize) z := by
    have hrest := Cslib.Probability.PMF.tsum_mul_mono_support μ₁ ihr
    simp_rw [mul_add, tsum_add, ← Cslib.Probability.PMF.tsum_bind_mul] at hrest
    exact ((hstep_le henter n).trans (add_le_add le_rfl (ihb.trans (add_le_add le_rfl
      ((htsum_step hback μ₁ n).trans (add_le_add le_rfl hrest)))))).trans_eq <| by
      rw [← one_add_one_eq_two]
      ac_rfl
  induction h generalizing pc N with
  | of_leaf hl => exact hleaf hl hp N
  | mono _ hT ih => exact (ih hp N).trans (add_le_add hT le_rfl)
  | seq _ _ ih₁ ih₂ =>
    refine (ih₁ (L.seq_left hp) N).trans <|
      (add_le_add le_rfl ?_).trans_eq (add_assoc _ _ _).symm
    refine (Cslib.Probability.PMF.tsum_mul_mono_support _ fun u hu =>
      ih₂ u hu (L.seq_right hp) N).trans_eq ?_
    simp_rw [mul_add, tsum_add, Code.size, Nat.add_assoc, ← Cslib.Probability.PMF.tsum_bind_mul]
  | @branch_pos _ pos neg _ _ _ hc _ ih =>
    have hpc : pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) := by omega
    refine ((hstep_le (L.branch_pos_enter hp hc) N).trans
      (add_le_add le_rfl (ih (L.branch_pos_contains hp) N))).trans_eq ?_
    simp only [Code.size, hpc]
    ac_rfl
  | @branch_neg _ _ _ _ ν _ hc _ ih =>
    refine ((hstep_le (L.branch_neg_enter hp hc) N).trans
      (add_le_add le_rfl ((ih (L.branch_neg_contains hp) N).trans
        (add_le_add le_rfl (htsum_step (fun _ => L.branch_neg_jump hp) ν N))))).trans_eq ?_
    rw [← one_add_one_eq_two]
    ac_rfl
  | loop_iter hc _ _ ihb ihr =>
    exact hiter (L.loop_enter hp hc) (fun _ => L.loop_back hp)
      (ihb (L.loop_body hp) N) (fun u hu => ihr u hu hp N)
  | loopUntil_iter hc _ _ ihb ihr =>
    exact hiter (L.loopUntil_enter hp hc) (fun _ => L.loopUntil_back hp)
      (ihb (L.loopUntil_body hp) N) (fun u hu => ihr u hu hp N)
  | @loop_geometric cond _ _ _ μ_body _ _ _ _ hp_pos _ hB hinv hp_exit _ hx_inv ih_body =>
    refine Probability.PMF.loopExit_bellman_le (F := fun n z => F n pc z) hp_pos hinv hp_exit
      (hzero pc) (fun n _ z hIz hcz => ?_) (fun n hn z hcz _ =>
        (((hstep_le (L.loop_exit_enter hp hcz) (n + 1)).trans
          (add_le_add le_rfl (hstep_le (L.loop_exit_jump hp) (n + 1)))).trans_eq
            (by rw [← add_assoc, one_add_one_eq_two])).trans
          (add_le_add le_rfl (hmono _ z hn))) hx_inv
    exact ((hstep (L.loop_enter hp hcz) n).trans (add_le_add le_rfl
      (((ih_body z hIz hcz (L.loop_body hp) n).trans
        (add_le_add (hB z hIz hcz) le_rfl)).trans (add_le_add le_rfl
          (htsum_step (fun _ => L.loop_back hp) (μ_body z) n))))).trans_eq
      (by rw [add_left_comm, ← add_assoc (1 : ℝ≥0∞), one_add_one_eq_two, ← add_assoc])

/-- Horizon-bounded safety transfer for any `DistCodeExec` derivation embedded in a flat program
satisfying `CodeControlLayout`. -/
theorem safeWithin_assemble
    {Contains : ℕ → Code Op Cond → Prop} {PureStep : ℕ → ℕ → σ → Prop}
    (L : CodeControlLayout holds Contains PureStep)
    {Safe : ℕ → σ → ℕ → Prop}
    (hanti : ∀ {pc x h₁ h₂}, h₁ ≤ h₂ → Safe pc x h₂ → Safe pc x h₁)
    (hgood_safe : ∀ {pc x H}, Safe pc x H → Good x)
    (hgood_leaf : ∀ {c x μ T}, leaf c x μ T → Good x ∧ ∀ z ∈ μ.support, Good z)
    (hstep : ∀ {pc₁ pc₂ x H}, Good x → PureStep pc₁ pc₂ x →
      (∀ k, k + 1 ≤ H → Safe pc₂ x k) → Safe pc₁ x H)
    (hleaf : ∀ {c x μ T pc H}, leaf c x μ T → Contains pc c →
      (∀ z ∈ μ.support, Safe (pc + c.size) z H) → Safe pc x H)
    {c x μ T} (h : DistCodeExec holds Good leaf c x μ T)
    {pc H} (hp : Contains pc c)
    (hcont : ∀ z ∈ μ.support, Safe (pc + c.size) z H) :
    Safe pc x H := by
  have hgood_start : ∀ {c x μ T}, leaf c x μ T → Good x := fun hl => (hgood_leaf hl).1
  have hiter {pc bodyPc bodySize loopSize H : ℕ} {x : σ} {μ₁ : PMF σ} {μ₂ : σ → PMF σ}
      (hgx : Good x) (hgu : ∀ u ∈ μ₁.support, Good u)
      (henter : PureStep pc bodyPc x) (hback : ∀ u, PureStep (bodyPc + bodySize) pc u)
      (ihb : ∀ k, (∀ u ∈ μ₁.support, Safe (bodyPc + bodySize) u k) → Safe bodyPc x k)
      (ihr : ∀ u ∈ μ₁.support, ∀ k,
        (∀ z ∈ (μ₂ u).support, Safe (pc + loopSize) z k) → Safe pc u k)
      (hc : ∀ z ∈ (μ₁.bind μ₂).support, Safe (pc + loopSize) z H) : Safe pc x H :=
    hstep hgx henter fun k hk => ihb k fun u hu =>
      hstep (hgu u hu) (hback u) fun k' hk' =>
        ihr u hu k' fun z hz =>
          hanti (by omega) (hc z ((PMF.mem_support_bind_iff ..).mpr ⟨u, hu, hz⟩))
  induction h generalizing pc H with
  | of_leaf hl => exact hleaf hl hp hcont
  | mono _ _ ih => exact ih hp hcont
  | seq _ _ ih₁ ih₂ =>
    exact ih₁ (L.seq_left hp) fun u hu =>
      ih₂ u hu (L.seq_right hp) fun z hz => by
        simpa only [Code.size, Nat.add_assoc] using
          hcont z ((PMF.mem_support_bind_iff ..).mpr ⟨u, hu, hz⟩)
  | @branch_pos _ pos neg _ _ _ hc hpos ih =>
    have hpc : pc + neg.size + 2 + pos.size = pc + (neg.size + pos.size + 2) := by omega
    exact hstep (hpos.good_init hgood_start) (L.branch_pos_enter hp hc) fun _ hk =>
      ih (L.branch_pos_contains hp) fun z hz => by
        simpa only [Code.size, hpc] using hanti (by omega) (hcont z hz)
  | branch_neg hc hneg ih =>
    exact hstep (hneg.good_init hgood_start) (L.branch_neg_enter hp hc) fun _ hk =>
      ih (L.branch_neg_contains hp) fun z hz =>
        hstep (hgood_safe (hcont z hz)) (L.branch_neg_jump hp) fun _ hk' =>
          hanti (by omega) (hcont z hz)
  | loop_iter hc hbody hrest ihb ihr =>
    exact hiter (hbody.good_init hgood_start)
      (fun u hu => (hrest u hu).good_init hgood_start)
      (L.loop_enter hp hc) (fun _ => L.loop_back hp)
      (fun _ => ihb (L.loop_body hp)) (fun u hu _ => ihr u hu hp) hcont
  | loopUntil_iter hc hbody hrest ihb ihr =>
    exact hiter (hbody.good_init hgood_start)
      (fun u hu => (hrest u hu).good_init hgood_start)
      (L.loopUntil_enter hp hc) (fun _ => L.loopUntil_back hp)
      (fun _ => ihb (L.loopUntil_body hp)) (fun u hu _ => ihr u hu hp) hcont
  | @loop_geometric _ _ _ _ _ _ _ _ _ hp_pos hbody _ hinv hp_exit _ hx_inv ih_body =>
    refine Probability.PMF.loopExit_safe_within hp_pos hinv hp_exit
      (fun _ _ z hIz hcz ih =>
        hstep ((hbody z hIz hcz).good_init hgood_start)
          (L.loop_enter hp hcz) fun _ hk =>
          ih_body z hIz hcz (L.loop_body hp) fun u hu =>
            hstep ((hbody z hIz hcz).support_preserves_of_leaf (fun hl _ => (hgood_leaf hl).2)
                ((hbody z hIz hcz).good_init hgood_start) u hu)
              (L.loop_back hp) fun k' hk' => ih k' (by omega) u hu)
      (fun _ hn z hcz _ hz =>
        hstep (hgood_safe hz) (L.loop_exit_enter hp hcz) fun _ _ =>
          hstep (hgood_safe hz) (L.loop_exit_jump hp) fun _ _ => hanti (by omega) hz)
      hx_inv hcont H le_rfl

/-- Superharmonic reachability transfer for any `DistCodeExec` derivation embedded in a flat
program satisfying `CodeControlLayout`. -/
theorem le_reach_assemble
    {Contains : ℕ → Code Op Cond → Prop} {PureStep : ℕ → ℕ → σ → Prop}
    (L : CodeControlLayout holds Contains PureStep)
    {R : ℕ → σ → ℝ≥0∞}
    (hstep : ∀ {pc₁ pc₂ x}, PureStep pc₁ pc₂ x → R pc₂ x ≤ R pc₁ x)
    (hleaf : ∀ {c x μ T pc}, leaf c x μ T → Contains pc c →
      (∑' z, μ z * R (pc + c.size) z) ≤ R pc x)
    {c x μ T} (h : DistCodeExec holds Good leaf c x μ T)
    {pc} (hp : Contains pc c) :
    (∑' z, μ z * R (pc + c.size) z) ≤ R pc x := by
  induction h generalizing pc with
  | of_leaf hl => exact hleaf hl hp
  | mono _ _ ih => exact ih hp
  | seq _ _ ih₁ ih₂ =>
    simp only [Code.size, ← Nat.add_assoc]
    rw [Cslib.Probability.PMF.tsum_bind_mul]
    exact (Cslib.Probability.PMF.tsum_mul_mono_support _ fun u hu =>
      ih₂ u hu (L.seq_right hp)).trans (ih₁ (L.seq_left hp))
  | @branch_pos _ pos neg _ _ _ hc _ ih =>
    have hpc : pc + (neg.size + pos.size + 2) = pc + neg.size + 2 + pos.size := by omega
    simpa only [Code.size, hpc] using
      (ih (L.branch_pos_contains hp)).trans (hstep (L.branch_pos_enter hp hc))
  | branch_neg hc _ ih =>
    exact (tsum_le_tsum fun z => mul_le_mul_right (hstep (L.branch_neg_jump hp)) _).trans
      ((ih (L.branch_neg_contains hp)).trans (hstep (L.branch_neg_enter hp hc)))
  | loop_iter hc _ _ ihb ihr =>
    rw [Cslib.Probability.PMF.tsum_bind_mul]
    exact (Cslib.Probability.PMF.tsum_mul_mono_support _ fun u hu =>
      (ihr u hu hp).trans (hstep (L.loop_back hp))).trans
      ((ihb (L.loop_body hp)).trans (hstep (L.loop_enter hp hc)))
  | loopUntil_iter hc _ _ ihb ihr =>
    rw [Cslib.Probability.PMF.tsum_bind_mul]
    exact (Cslib.Probability.PMF.tsum_mul_mono_support _ fun u hu =>
      (ihr u hu hp).trans (hstep (L.loopUntil_back hp))).trans
      ((ihb (L.loopUntil_body hp)).trans (hstep (L.loopUntil_enter hp hc)))
  | @loop_geometric _ _ _ _ _ _ _ _ _ hp_pos _ _ hinv hp_exit _ hx_inv ih_body =>
    exact Probability.PMF.tsum_loopExit_mul_le hp_pos hinv hp_exit
      (fun z hIz hcz =>
        (tsum_le_tsum fun u => mul_le_mul_right (hstep (L.loop_back hp)) _).trans <|
          (ih_body z hIz hcz (L.loop_body hp)).trans (hstep (L.loop_enter hp hcz)))
      (fun z hcz _ => (hstep (L.loop_exit_jump hp)).trans (hstep (L.loop_exit_enter hp hcz)))
      hx_inv

end DistCodeExec

end Cslib.Program
