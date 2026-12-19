/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Bounded
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
import CslibFrontier.Computability.WordRAM.Randomized.Rename
import CslibFrontier.Tactic.SuppCases

/-!
# Frontier-bounded compositional distributional execution (`ExecCodeDistBounded`)

Instantiates `Cslib.WordRAM.ExecCodeDistBy` with `Cslib.WordRAM.ExecRandBounded w L`,
requiring every load and store inside its base randomized leaves to address memory strictly below
`L`.
-/

public section

namespace Cslib.WordRAM

open scoped ENNReal

/-- Access-bounded compositional distributional execution requiring all leaf loads and stores to
stay strictly below address `L`. -/
abbrev ExecCodeDistBounded {B : Basis} {r : ℕ} (w L : ℕ) :
    Code B r → Data r → PMF (Data r) → ℝ≥0∞ → Prop :=
  ExecCodeDistBy (ExecRandBounded w L)

namespace ExecCodeDistBounded

variable {B : Basis} {r w L : ℕ} {c c₁ c₂ pos neg body : Code B r} {cond : Cond r} {x y : Data r}
  {μ μ₁ μ' : PMF (Data r)} {T T' T₁ T₂ : ℝ≥0∞}

/-- Alias for `ExecCodeDistBy.of_execRand` specialized to `ExecRandBounded w L`. -/
theorem of_execRandBounded {m : ProbComp (Data r × ℕ)} (h : ExecRandBounded w L c x m) :
    ExecCodeDistBounded w L c x (Prod.fst <$> m).eval (ProbComp.expect m fun z => (z.2 : ℝ≥0∞)) :=
  ExecCodeDistBy.of_execRand h

/-- Alias for `ExecCodeDistBy.mono` specialized to `ExecCodeDistBounded w L`. -/
theorem mono (h : ExecCodeDistBounded w L c x μ T) (hle : T ≤ T') :
    ExecCodeDistBounded w L c x μ T' :=
  ExecCodeDistBy.mono h hle

/-- Alias for `ExecCodeDistBy.seq` specialized to `ExecCodeDistBounded w L`. -/
theorem seq {μ₂ : Data r → PMF (Data r)} {T₂ : Data r → ℝ≥0∞}
    (h₁ : ExecCodeDistBounded w L c₁ x μ₁ T₁)
    (h₂ : ∀ y ∈ μ₁.support, ExecCodeDistBounded w L c₂ y (μ₂ y) (T₂ y)) :
    ExecCodeDistBounded w L (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + ∑' y, μ₁ y * T₂ y) :=
  ExecCodeDistBy.seq h₁ h₂

/-- Alias for `ExecCodeDistBy.branch_pos` specialized to `ExecCodeDistBounded w L`. -/
theorem branch_pos (hc : cond.Holds x) (h : ExecCodeDistBounded w L pos x μ T) :
    ExecCodeDistBounded w L (.branch cond pos neg) x μ (T + 1) :=
  ExecCodeDistBy.branch_pos hc h

/-- Alias for `ExecCodeDistBy.branch_neg` specialized to `ExecCodeDistBounded w L`. -/
theorem branch_neg (hc : ¬cond.Holds x) (h : ExecCodeDistBounded w L neg x μ T) :
    ExecCodeDistBounded w L (.branch cond pos neg) x μ (T + 2) :=
  ExecCodeDistBy.branch_neg hc h

/-- Alias for `ExecCodeDistBy.loop_iter` specialized to `ExecCodeDistBounded w L`. -/
theorem loop_iter {μb : PMF (Data r)} {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞}
    {Tl : Data r → ℝ≥0∞} (hc : cond.Holds x) (hb : ExecCodeDistBounded w L body x μb Tb)
    (hl : ∀ y ∈ μb.support, ExecCodeDistBounded w L (.loop cond body) y (μl y) (Tl y)) :
    ExecCodeDistBounded w L (.loop cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y) :=
  ExecCodeDistBy.loop_iter hc hb hl

/-- Alias for `ExecCodeDistBy.loopUntil_iter` specialized to `ExecCodeDistBounded w L`. -/
theorem loopUntil_iter {μb : PMF (Data r)} {μl : Data r → PMF (Data r)} {Tb : ℝ≥0∞}
    {Tl : Data r → ℝ≥0∞} (hc : ¬cond.Holds x) (hb : ExecCodeDistBounded w L body x μb Tb)
    (hl : ∀ y ∈ μb.support, ExecCodeDistBounded w L (.loopUntil cond body) y (μl y) (Tl y)) :
    ExecCodeDistBounded w L (.loopUntil cond body) x (μb.bind μl) (Tb + 2 + ∑' y, μb y * Tl y) :=
  ExecCodeDistBy.loopUntil_iter hc hb hl

/-- Alias for `ExecCodeDistBy.loop_geometric` specialized to `ExecCodeDistBounded w L`. -/
theorem loop_geometric (I Q : Data r → Prop) {μ_body : Data r → PMF (Data r)}
    {T_body : Data r → ℝ≥0∞} {B_body p_exit : ℝ≥0∞}
    (hp_pos : 0 < p_exit) (hp_top : p_exit ≠ ⊤)
    (hb : ∀ z, I z → cond.Holds z → ExecCodeDistBounded w L body z (μ_body z) (T_body z))
    (hB : ∀ z, I z → cond.Holds z → T_body z ≤ B_body)
    (hinv : ∀ z, I z → cond.Holds z →
      ∀ y ∈ (μ_body z).support, Probability.PMF.LoopStateInv cond.Holds I Q y)
    (hp_exit : ∀ z, I z → cond.Holds z → p_exit ≤ (μ_body z).toOuterMeasure {y | ¬cond.Holds y})
    (hx : Probability.PMF.LoopStateInv cond.Holds I Q x) :
    ExecCodeDistBounded w L (.loop cond body) x (Probability.PMF.loopExit cond.Holds μ_body x)
      ((B_body + 2) / p_exit + 2) :=
  ExecCodeDistBy.loop_geometric I Q hp_pos hp_top hb hB hinv hp_exit hx

/-- Rewrite the output distribution and weaken the expected-time bound. -/
theorem congr_dist (h : ExecCodeDistBounded w L c x μ T) (hμ : μ = μ') (hT : T ≤ T') :
    ExecCodeDistBounded w L c x μ' T' :=
  ExecCodeDistBy.congr_dist h hμ hT

/-- Sequencing after a deterministic first stage (`PMF.pure y`). -/
theorem seq_pure (h₁ : ExecCodeDistBounded w L c₁ x (PMF.pure y) T₁)
    (h₂ : ExecCodeDistBounded w L c₂ y μ T₂) :
    ExecCodeDistBounded w L (.seq c₁ c₂) x μ (T₁ + T₂) :=
  ExecCodeDistBy.seq_pure h₁ h₂

/-- Forget the address bound of an `ExecCodeDistBounded` derivation. -/
theorem toExecCodeDist (h : ExecCodeDistBounded w L c x μ T) : ExecCodeDist w c x μ T :=
  h.mono_leaf fun hm => hm.toExecRand

/-- Lift an `ExecBoundedExact` deterministic derivation into `ExecCodeDistBounded`. -/
theorem of_execBoundedExact {n : ℕ} (h : ExecBoundedExact w L c x y n) :
    ExecCodeDistBounded w L c x (PMF.pure y) (n : ℝ≥0∞) := by
  simpa [ProbComp.expect_pure, map_pure, ProbComp.eval_pure] using
    of_execRandBounded (ExecRandBounded.of_execBoundedExact h)

/-- Lift a deterministic `ExecBounded` derivation into `ExecCodeDistBounded`. -/
theorem of_execBounded {T : ℕ} (h : ExecBounded w L c x y T) :
    ExecCodeDistBounded w L c x (PMF.pure y) (T : ℝ≥0∞) :=
  let ⟨_, hn, hex⟩ := h
  (of_execBoundedExact hex).mono (Nat.cast_le.mpr hn)

/-- Exiting a loop immediately when `¬cond.Holds x` takes `2` steps at any address bound `L`. -/
theorem loop_exit (hc : ¬cond.Holds x) :
    ExecCodeDistBounded w L (.loop cond body) x (PMF.pure x) 2 := by
  simpa using of_execBounded (ExecBounded.loop_exit hc)

/-- Exiting an until-loop immediately when `cond.Holds x` takes `1` step at any address bound `L`.
-/
theorem loopUntil_exit (hc : cond.Holds x) :
    ExecCodeDistBounded w L (.loopUntil cond body) x (PMF.pure x) 1 := by
  simpa [ProbComp.expect_pure, map_pure, ProbComp.eval_pure] using
    of_execRandBounded (ExecRandBounded.loopUntil_exit (B := B) (w := w) (L := L) (body := body)
      hc)

/-- Sequencing with a uniform continuation expected-step bound `B₂`. -/
theorem seq_const {μ₂ : Data r → PMF (Data r)} {T₂ : Data r → ℝ≥0∞} {B₂ : ℝ≥0∞}
    (h₁ : ExecCodeDistBounded w L c₁ x μ₁ T₁)
    (h₂ : ∀ y ∈ μ₁.support, ExecCodeDistBounded w L c₂ y (μ₂ y) (T₂ y))
    (hB₂ : ∀ y ∈ μ₁.support, T₂ y ≤ B₂) :
    ExecCodeDistBounded w L (.seq c₁ c₂) x (μ₁.bind μ₂) (T₁ + B₂) :=
  ExecCodeDistBy.seq_const h₁ h₂ hB₂

/-- Weaken the memory-access frontier `L₁` to any `L₂ ≥ L₁`. -/
theorem mono_bound {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) (h : ExecCodeDistBounded w L₁ c x μ T) :
    ExecCodeDistBounded w L₂ c x μ T :=
  h.mono_leaf fun hm => by
    induction hm with
    | skip => exact Cslib.Program.ExecRand.skip
    | op hb ho => exact .op (hb.mono hL) ho
    | rand hf => exact .rand hf
    | seq _ _ ih₁ ih₂ => exact Cslib.Program.ExecRand.seq ih₁ ih₂
    | branch_pos hc _ ih => exact Cslib.Program.ExecRand.branch_pos hc ih
    | branch_neg hc _ ih => exact Cslib.Program.ExecRand.branch_neg hc ih
    | loop_exit hc => exact Cslib.Program.ExecRand.loop_exit hc
    | loop_iter hc _ _ ih₁ ih₂ => exact Cslib.Program.ExecRand.loop_iter hc ih₁ ih₂
    | loopUntil_exit hc => exact Cslib.Program.ExecRand.loopUntil_exit hc
    | loopUntil_iter hc _ _ ih₁ ih₂ => exact Cslib.Program.ExecRand.loopUntil_iter hc ih₁ ih₂

/-- Every state in the support of an `ExecCodeDistBounded w L` derivation matches initial memory
at all addresses `a ≥ L`. -/
theorem mem_eq_of_ge (h : ExecCodeDistBounded w L c x μ T) :
    ∀ y ∈ μ.support, ∀ a, L ≤ a → y.mem a = x.mem a :=
  fun y hy a ha =>
    h.support_preserves (R := fun _ => True) (S := fun u => u.mem a = x.mem a)
      (fun hm _ hu z hz => (execRandBounded_mem_tail hm z hz a ha).trans hu)
      (fun _ => ⟨trivial, trivial⟩) (fun _ => trivial) (fun _ => trivial) (fun _ => trivial)
      (fun _ => trivial) trivial rfl y hy

/-- Rename registers in an `ExecCodeDistBounded w L` derivation along an injective embedding `f`. -/
theorem rename {r' : ℕ} {f : Fin r → Fin r'} (hf : f.Injective) {x : Data r'}
    (h : ExecCodeDistBounded w L c (x.comap f) μ T) :
    ExecCodeDistBounded w L (c.rename f) x (μ.map fun y => y.extend f x) T :=
  ExecCodeDistBy.rename hf (fun hm => hm.rename hf) h

private theorem execRandBounded_of_inv (Inv : Data r → Prop)
    (hOp : ∀ (o : Op B r) x y, Inv x → o.eval w x = some y → o.BoundedAccess L x ∧ Inv y)
    (hRand : ∀ x (dst src : Fin r) v, Inv x → v ≤ x.regs src → Inv (x.set dst v))
    {m : ProbComp (Data r × ℕ)} (hx : Inv x) (h : ExecRand w c x m) :
    ExecRandBounded w L c x m ∧ ∀ z ∈ m.support, Inv z.1 := by
  have hpure {y : Data r} {n : ℕ} (hy : Inv y) :
      ∀ z ∈ (pure (y, n) : ProbComp _).support, Inv z.1 := fun _ hz => by
    supp_cases hz
    exact hy
  have hmap {m : ProbComp (Data r × ℕ)} {k : ℕ} (hm : ∀ z ∈ m.support, Inv z.1) :
      ∀ z ∈ ((fun z => (z.1, z.2 + k)) <$> m).support, Inv z.1 := fun _ hz => by
    supp_cases hz with ⟨u, hu, rfl⟩
    exact hm u hu
  have hbind {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
      (step : ℕ → ℕ → ℕ)
      (h₂ : ∀ z ∈ m₁.support, ∀ u ∈ (m₂ z.1).support, Inv u.1) :
      ∀ z ∈ (m₁ >>= fun a => m₂ a.1 >>= fun b => pure (b.1, step a.2 b.2)).support,
        Inv z.1 := fun _ hz => by
    supp_cases hz with ⟨a, ha, b, hb, rfl⟩
    exact h₂ a ha b hb
  induction h with
  | skip => exact ⟨.skip, hpure hx⟩
  | @op op a y hy =>
    obtain ⟨hb, hyi⟩ := hOp op a y hx hy
    exact ⟨.op hb hy, hpure hyi⟩
  | @rand dst src a hfit =>
    refine ⟨.rand hfit, fun z hz => ?_⟩
    supp_cases hz with ⟨k, rfl⟩
    exact hRand a dst src k.val hx (Nat.lt_succ_iff.mp k.isLt)
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨h1, hi1⟩ := ih₁ hx
    exact ⟨.seq h1 fun z hz => (ih₂ z hz (hi1 z hz)).1,
      hbind (· + ·) fun z hz => (ih₂ z hz (hi1 z hz)).2⟩
  | branch_pos ht _ ih =>
    obtain ⟨h1, hi1⟩ := ih hx
    exact ⟨.branch_pos ht h1, hmap hi1⟩
  | branch_neg ht _ ih =>
    obtain ⟨h1, hi1⟩ := ih hx
    exact ⟨.branch_neg ht h1, hmap hi1⟩
  | loop_exit ht => exact ⟨.loop_exit ht, hpure hx⟩
  | loop_iter ht _ _ ih₁ ih₂ =>
    obtain ⟨h1, hi1⟩ := ih₁ hx
    exact ⟨.loop_iter ht h1 fun z hz => (ih₂ z hz (hi1 z hz)).1,
      hbind (fun a b => a + b + 2) fun z hz => (ih₂ z hz (hi1 z hz)).2⟩
  | loopUntil_exit ht => exact ⟨.loopUntil_exit ht, hpure hx⟩
  | loopUntil_iter ht _ _ ih₁ ih₂ =>
    obtain ⟨h1, hi1⟩ := ih₁ hx
    exact ⟨.loopUntil_iter ht h1 fun z hz => (ih₂ z hz (hi1 z hz)).1,
      hbind (fun a b => a + b + 2) fun z hz => (ih₂ z hz (hi1 z hz)).2⟩

/-- Convert an `ExecCodeDist` derivation preserved by an invariant `Inv` enforcing `BoundedAccess L`
into `ExecCodeDistBounded w L` (useful unconditionally at `L = 2 ^ w` with `Inv := Data.Bounded w`).
-/
theorem of_inv (Inv : Data r → Prop)
    (hOp : ∀ (o : Op B r) x y, Inv x → o.eval w x = some y → o.BoundedAccess L x ∧ Inv y)
    (hRand : ∀ x (dst src : Fin r) v, Inv x → v ≤ x.regs src → Inv (x.set dst v))
    (hx : Inv x) (h : ExecCodeDist w c x μ T) :
    ExecCodeDistBounded w L c x μ T ∧ ∀ y ∈ μ.support, Inv y := by
  have hbind {μ₁ : PMF (Data r)} {μ₂ : Data r → PMF (Data r)}
      (h₂ : ∀ y ∈ μ₁.support, ∀ z ∈ (μ₂ y).support, Inv z) :
      ∀ z ∈ (μ₁.bind μ₂).support, Inv z := fun z hz => by
    supp_cases hz with ⟨y, hy, hzy⟩
    exact h₂ y hy z hzy
  induction h with
  | of_execRand hm =>
    obtain ⟨hmb, hi⟩ := execRandBounded_of_inv Inv hOp hRand hx hm
    refine ⟨.of_execRandBounded hmb, fun y hy => ?_⟩
    rw [ProbComp.support_eval] at hy
    supp_cases hy
    exact hi _ ‹_›
  | mono _ hle ih => exact ⟨.mono (ih hx).1 hle, (ih hx).2⟩
  | seq _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    exact ⟨.seq h1 fun y hy => (ih2 y hy (hi1 y hy)).1,
      hbind fun y hy => (ih2 y hy (hi1 y hy)).2⟩
  | branch_pos hc _ ih => exact ⟨.branch_pos hc (ih hx).1, (ih hx).2⟩
  | branch_neg hc _ ih => exact ⟨.branch_neg hc (ih hx).1, (ih hx).2⟩
  | loop_iter hc _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    exact ⟨.loop_iter hc h1 fun y hy => (ih2 y hy (hi1 y hy)).1,
      hbind fun y hy => (ih2 y hy (hi1 y hy)).2⟩
  | loopUntil_iter hc _ _ ih1 ih2 =>
    obtain ⟨h1, hi1⟩ := ih1 hx
    exact ⟨.loopUntil_iter hc h1 fun y hy => (ih2 y hy (hi1 y hy)).1,
      hbind fun y hy => (ih2 y hy (hi1 y hy)).2⟩
  | @loop_geometric t _ I Q μ_body _ _ _ a hp hpt _ hB hinv hpx ha ihb =>
    have liftS {z} (hs : Probability.PMF.LoopStateInv t.Holds I Q z) (hi : Inv z) :
        Probability.PMF.LoopStateInv t.Holds (fun u => I u ∧ Inv u) (fun u => Q u ∧ Inv u) z :=
      hs.imp (fun h => ⟨h.1, h.2, hi⟩) (fun h => ⟨h.1, h.2, hi⟩)
    have hinv' : ∀ z, I z ∧ Inv z → t.Holds z → ∀ y ∈ (μ_body z).support,
        Probability.PMF.LoopStateInv t.Holds (fun u => I u ∧ Inv u) (fun u => Q u ∧ Inv u) y :=
      fun z ⟨hzI, hzInv⟩ hc y hy => liftS (hinv z hzI hc y hy) ((ihb z hzI hc hzInv).2 y hy)
    exact ⟨.loop_geometric (fun u => I u ∧ Inv u) (fun u => Q u ∧ Inv u) hp hpt
      (fun z ⟨hzI, hzInv⟩ hc => (ihb z hzI hc hzInv).1) (fun z ⟨hzI, _⟩ => hB z hzI)
      hinv' (fun z ⟨hzI, _⟩ => hpx z hzI) (liftS ha hx),
      fun y hy => (Probability.PMF.mem_support_loopExit hp hinv' (fun z ⟨hzI, _⟩ => hpx z hzI)
        (liftS ha hx) hy).1.2.2⟩

end ExecCodeDistBounded

end Cslib.WordRAM
end
