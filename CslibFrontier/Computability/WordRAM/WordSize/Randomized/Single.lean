/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.WordSize.Randomized.MultiRand
import CslibFrontier.Computability.WordRAM.Randomized.Rename
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Tactic.SuppCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Trace simulation and growing-path single-word bidirectional lifting

Execution-trace machinery (`HasTrace`, `traceSim_bind_pick`, `traceSim_seq`), multi-limb loop
synchronization (`MultiLoopSynced`, `multiLoopCode`), exact-width dispatch
(`bidir_exactWidth_step`), and growing-path (`w₁ ≤ w₂`) bidirectional lifting
(`single_bidir_execRandBounded`).

## Main definitions

* `Cslib.WordRAM.WordSize.HasTrace`, `MultiLoopSynced`, `multiLoopCode`.

## Main results

* `traceSim_bind_pick`, `traceSim_seq`, `bidir_exactWidth_step`, `single_bidir_execRandBounded`,
  `single_bidir_execCodeDistBounded`.
-/

public section

namespace Cslib.WordRAM.WordSize

open Cslib.WordRAM
open Cslib.WordRAM.Multiword (radix value Bounded value_congr one_lt_radix)
open scoped ENNReal

private def decodeSingleData (r base S w₁ w₂ : ℕ) (tailMem : ℕ → ℕ)
    (tgt : Data (singleRegs r)) : Data r :=
  ⟨fun i => tgt.regs (singleReg r i),
    fun a => if a < S then readWord base w₁ w₂ tgt.mem a else tailMem a⟩

private theorem decodeSingle_eq {r base S w₁ w₂ : ℕ} {tailMem : ℕ → ℕ} {src : Data r}
    {tgt : Data (singleRegs r)} (hrel : SingleRel r base S w₁ w₂ src tgt)
    (htail : ∀ a, S ≤ a → src.mem a = tailMem a) :
    decodeSingleData r base S w₁ w₂ tailMem tgt = src := by
  ext i
  · exact hrel.reg_eq i
  · dsimp only [decodeSingleData]
    split_ifs with hi
    · exact hrel.packed.read_eq i hi
    · exact (htail i (Nat.not_lt.mp hi)).symm

/-! ## Section 3: Trace scaling and dyadic worst-case lifting -/

/-- Execution trace witnessing output `z` and query count `q` of a `ProbComp`. -/
inductive HasTrace {α : Type} : ProbComp α → α → ℕ → Prop where
  | pure (a : α) : HasTrace (pure a) a 0
  | step {b : ℕ} {cont : Fin (b + 1) → ProbComp α} (k : Fin (b + 1)) {a : α} {q : ℕ} :
      HasTrace (cont k) a q → HasTrace (.liftBind b cont) a (q + 1)

/-- Every traced outcome lies in the computation's support. -/
theorem HasTrace.mem_support {α : Type} {m : ProbComp α} {a : α} {q : ℕ}
    (h : HasTrace m a q) : a ∈ m.support := by
  induction h with
  | pure a => rfl
  | step k _ ih =>
    exact OracleComp.mem_supportWith_bind_iff.mpr ⟨k, ProbComp.mem_support_unifFin _ k, ih⟩

/-- Every outcome in the support admits a `HasTrace` witness. -/
theorem exists_hasTrace_of_mem_support {α : Type} {m : ProbComp α} {a : α}
    (ha : a ∈ m.support) : ∃ q, HasTrace m a q := by
  induction m using OracleComp.induction with
  | pure b =>
    have := OracleComp.eq_of_mem_supportWith_pure ha
    subst this
    exact ⟨0, .pure _⟩
  | query_bind b cont ih =>
    obtain ⟨k, -, hk⟩ := OracleComp.mem_supportWith_bind_iff.mp ha
    obtain ⟨q, hq⟩ := ih k hk
    exact ⟨q + 1, .step k hq⟩

/-- Query boundedness is equivalent to bounding all trace query counts. -/
theorem isQueryBounded_iff_hasTrace {α : Type} {m : ProbComp α} {R : ℕ} :
    m.IsQueryBounded R ↔ ∀ a q, HasTrace m a q → q ≤ R := by
  induction m using OracleComp.induction generalizing R with
  | pure a =>
    refine ⟨fun _ b q h => ?_, fun _ => .pure a R⟩
    cases h
    exact Nat.zero_le R
  | query_bind b cont ih =>
    constructor
    · intro hb a q h
      cases h with
      | step k hk =>
        obtain ⟨h1, hcont⟩ := OracleComp.IsCostBounded.liftBind_iff.mp hb
        have := (ih k).mp (hcont k) a _ hk
        omega
    · intro h
      have h1 : 1 ≤ R := by
        obtain ⟨a, ha⟩ := ProbComp.support_nonempty (cont ⟨0, Nat.succ_pos b⟩)
        obtain ⟨q, hq⟩ := exists_hasTrace_of_mem_support ha
        have := h a (q + 1) (.step ⟨0, Nat.succ_pos b⟩ hq)
        omega
      rw [show R = (R - 1) + 1 by omega]
      exact .liftBind b cont (R - 1) fun k => (ih k).mpr fun a q hq => by
        have := h a (q + 1) (.step k hq)
        omega

/-- Characterization of `HasTrace` through monadic `bind`. -/
theorem hasTrace_bind_iff {α β : Type} {m : ProbComp α} {k : α → ProbComp β}
    {c : β} {q : ℕ} :
    HasTrace (m >>= k) c q ↔ ∃ a q₁ q₂, HasTrace m a q₁ ∧ HasTrace (k a) c q₂ ∧ q = q₁ + q₂ := by
  induction m using OracleComp.induction generalizing q with
  | pure a =>
    simp only [pure_bind]
    constructor
    · intro hc
      exact ⟨a, 0, q, .pure a, hc, (Nat.zero_add q).symm⟩
    · rintro ⟨a', q₁, q₂, h1, h2, rfl⟩
      cases h1
      simpa using h2
  | query_bind b cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, bind_assoc]
    constructor
    · intro h
      cases h with
      | step j hj =>
        obtain ⟨a, q₁, q₂, h1, h2, rfl⟩ := (ih j).mp hj
        exact ⟨a, q₁ + 1, q₂, .step j h1, h2, by omega⟩
    · rintro ⟨a, q₁, q₂, h1, h2, rfl⟩
      cases h1 with
      | @step _ _ j _ q₁' hj =>
        rw [show q₁' + 1 + q₂ = (q₁' + q₂) + 1 by omega]
        exact .step j ((ih j).mpr ⟨a, q₁', q₂, hj, h2, rfl⟩)

/-- Characterization of `HasTrace` through `Functor.map`. -/
theorem hasTrace_map_iff {α β : Type} {f : α → β} {m : ProbComp α} {b : β} {q : ℕ} :
    HasTrace (f <$> m) b q ↔ ∃ a, HasTrace m a q ∧ f a = b := by
  rw [← bind_pure_comp, hasTrace_bind_iff]
  constructor
  · rintro ⟨a, q₁, q₂, h1, h2, rfl⟩
    cases h2
    exact ⟨a, h1, rfl⟩
  · rintro ⟨a, h1, rfl⟩
    exact ⟨a, q, 0, h1, .pure _, rfl⟩

/-- Choose a target continuation `pick u` whenever a source support witness satisfies `R z u`,
using uniqueness of the decoded source state (`hdec`) to lift `P z.1 u (pick u)`. -/
theorem traceSim_bind_pick {α β γ : Type*} (dec : β → α) (R : α × ℕ → β → Prop)
    (P : α → β → γ → Prop) (hdec : ∀ z u, R z u → z.1 = dec u)
    (hchoose : ∀ z u, R z u → ∃ v, P z.1 u v) (fallback : β → γ) :
    ∃ pick : β → γ, ∀ z u, R z u → P z.1 u (pick u) := by
  classical
  refine ⟨fun u => if h : ∃ z, R z u then (hchoose h.choose u h.choose_spec).choose else fallback u,
    fun z u hru => ?_⟩
  have hex : ∃ z', R z' u := ⟨z, hru⟩
  have heq : hex.choose.1 = z.1 := (hdec hex.choose u hex.choose_spec).trans (hdec z u hru).symm
  simpa only [hex, ↓reduceDIte, heq] using (hchoose hex.choose u hex.choose_spec).choose_spec

/-- Compositional trace and distribution simulation across sequential binds. -/
theorem traceSim_seq {n r w L F K extra : ℕ} {Rel : Data r → Data n → Prop}
    {dec : Data n → Data r} {c₂ : Code .exact n}
    {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
    {m₁' : ProbComp (Data n × ℕ)} {m₂' : Data n → ProbComp (Data n × ℕ)}
    (hdec : ∀ s u, Rel s u → dec u = s)
    (h₁t : ∀ z' q', HasTrace m₁' z' q' →
      ∃ z q, HasTrace m₁ z q ∧ Rel z.1 z'.1 ∧ z'.2 ≤ F * z.2 ∧ q' ≤ K * q)
    (h₁d : (Prod.fst <$> m₁').eval.map dec = (Prod.fst <$> m₁).eval)
    (h₂' : ∀ u, (∃ z ∈ m₁.support, Rel z.1 u) → ExecRandBounded w L c₂ u (m₂' u))
    (h₂t : ∀ u, ∀ z₁ ∈ m₁.support, Rel z₁.1 u → ∀ z' q', HasTrace (m₂' u) z' q' →
      ∃ z q, HasTrace (m₂ z₁.1) z q ∧ Rel z.1 z'.1 ∧ z'.2 ≤ F * z.2 ∧ q' ≤ K * q)
    (h₂d : ∀ u, ∀ z₁ ∈ m₁.support, Rel z₁.1 u →
      (Prod.fst <$> m₂' u).eval.map dec = (Prod.fst <$> m₂ z₁.1).eval)
    (hex : extra ≤ F * extra) :
    let m := m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + extra)
    let m' := m₁' >>= fun z₁ => m₂' z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + extra)
    (∀ z' ∈ m₁'.support, ExecRandBounded w L c₂ z'.1 (m₂' z'.1)) ∧
    (∀ (z' : Data n × ℕ) (q' : ℕ), HasTrace m' z' q' →
      ∃ (z : Data r × ℕ) (q : ℕ), HasTrace m z q ∧ Rel z.1 z'.1 ∧ z'.2 ≤ F * z.2 ∧ q' ≤ K * q) ∧
    (Prod.fst <$> m').eval.map dec = (Prod.fst <$> m).eval := by
  have hsup₁ (z₁') (hz₁' : z₁' ∈ m₁'.support) : ∃ z₁ ∈ m₁.support, Rel z₁.1 z₁'.1 := by
    obtain ⟨q₁', hq₁'⟩ := exists_hasTrace_of_mem_support hz₁'
    obtain ⟨z₁, _, hz₁, hr₁, -⟩ := h₁t z₁' q₁' hq₁'
    exact ⟨z₁, hz₁.mem_support, hr₁⟩
  refine ⟨fun z₁' hz₁' => h₂' z₁'.1 (hsup₁ z₁' hz₁'), fun z' q' htr => ?_, ?_⟩
  · obtain ⟨z₁', q₁', q₂', htr₁, hrest, rfl⟩ := hasTrace_bind_iff.mp htr
    obtain ⟨z₂', q₂, q₃, htr₂, hpure, rfl⟩ := hasTrace_bind_iff.mp hrest
    cases hpure
    obtain ⟨z₁, r₁, hr₁t, hrel₁, hs₁, hq₁⟩ := h₁t z₁' q₁' htr₁
    obtain ⟨z₂, r₂, hr₂t, hrel₂, hs₂, hq₂⟩ := h₂t z₁'.1 z₁ hr₁t.mem_support hrel₁ z₂' q₂ htr₂
    refine ⟨(z₂.1, z₁.2 + z₂.2 + extra), r₁ + r₂,
      hasTrace_bind_iff.mpr ⟨z₁, r₁, r₂, hr₁t,
        hasTrace_bind_iff.mpr ⟨z₂, r₂, 0, hr₂t, .pure _, rfl⟩, rfl⟩, hrel₂, ?_, ?_⟩
    · change z₁'.2 + z₂'.2 + extra ≤ F * (z₁.2 + z₂.2 + extra)
      nlinarith
    · nlinarith
  · simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map]
    have hl : m₁'.eval.bind (fun z₁' => (m₂' z₁'.1).eval.bind fun z₂' => PMF.pure (dec z₂'.1)) =
        ((Prod.fst <$> m₁').eval.map dec).bind fun s => (Prod.fst <$> m₂ s).eval := by
      simp only [ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
      refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun z₁' hz₁' => ?_
      obtain ⟨z₁, hz₁, hrel₁⟩ := hsup₁ z₁' (ProbComp.support_eval _ ▸ hz₁')
      have hd := h₂d z₁'.1 z₁ hz₁ hrel₁
      rw [hdec _ _ hrel₁]
      simpa only [ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def] using hd
    rw [hl, h₁d]
    simp only [ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]

private theorem traceSim_seq_expect {n r F extra : ℕ} {Rel : Data r → Data n → Prop}
    {dec : Data n → Data r} {m₁ : ProbComp (Data r × ℕ)} {m₂ : Data r → ProbComp (Data r × ℕ)}
    {m₁' : ProbComp (Data n × ℕ)} {m₂' : Data n → ProbComp (Data n × ℕ)}
    (hdec : ∀ s u, Rel s u → dec u = s)
    (hsup₁ : ∀ z₁' ∈ m₁'.support, ∃ z₁ ∈ m₁.support, Rel z₁.1 z₁'.1)
    (h₁d : (Prod.fst <$> m₁').eval.map dec = (Prod.fst <$> m₁).eval)
    (h₁e : ProbComp.expect m₁' (fun z => (z.2 : ℝ≥0∞)) ≤
      F * ProbComp.expect m₁ (fun z => (z.2 : ℝ≥0∞)))
    (h₂e : ∀ u, ∀ z₁ ∈ m₁.support, Rel z₁.1 u →
      ProbComp.expect (m₂' u) (fun z => (z.2 : ℝ≥0∞)) ≤
        F * ProbComp.expect (m₂ z₁.1) (fun z => (z.2 : ℝ≥0∞)))
    (hex : extra ≤ F * extra) :
    ProbComp.expect (m₁' >>= fun z₁ => m₂' z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + extra))
      (fun z => (z.2 : ℝ≥0∞)) ≤
    F * ProbComp.expect (m₁ >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + extra))
      (fun z => (z.2 : ℝ≥0∞)) := by
  let g (s : Data r) : ℝ≥0∞ := ProbComp.expect (m₂ s) fun z₂ => (z₂.2 : ℝ≥0∞)
  have hstep : ProbComp.expect m₁' (fun z₁' => ProbComp.expect (m₂' z₁'.1) fun z₂' =>
      (z₂'.2 : ℝ≥0∞)) ≤ (F : ℝ≥0∞) * ProbComp.expect m₁ (fun z₁ => g z₁.1) := by
    refine (ProbComp.expect_mono_on_support (g := fun z₁' => (F : ℝ≥0∞) * g (dec z₁'.1))
      fun z₁' hz₁' => ?_).trans ?_
    · obtain ⟨z₁, hz₁, hrel₁⟩ := hsup₁ z₁' hz₁'
      rw [hdec _ _ hrel₁]
      exact h₂e z₁'.1 z₁ hz₁ hrel₁
    · refine le_of_eq ?_
      rw [show ProbComp.expect m₁' (fun z₁' => (F : ℝ≥0∞) * g (dec z₁'.1)) =
          (F : ℝ≥0∞) * ProbComp.expect m₁' (fun z₁' => g (dec z₁'.1)) from by
          simp only [ProbComp.expect, ← ENNReal.tsum_mul_left]
          congr 1
          ext z
          ring]
      congr 1
      calc ProbComp.expect m₁' (fun z₁' => g (dec z₁'.1))
          = ProbComp.expect (Prod.fst <$> m₁') (fun u => g (dec u)) :=
            (ProbComp.expect_map Prod.fst m₁' (fun u => g (dec u))).symm
        _ = ∑' s, ((Prod.fst <$> m₁').eval.map dec) s * g s :=
            (Cslib.Probability.PMF.tsum_map_mul (Prod.fst <$> m₁').eval dec g).symm
        _ = ∑' s, (Prod.fst <$> m₁).eval s * g s := by rw [h₁d]
        _ = ProbComp.expect (Prod.fst <$> m₁) g := rfl
        _ = ProbComp.expect m₁ (fun z₁ => g z₁.1) := ProbComp.expect_map Prod.fst m₁ g
  have hex' : (extra : ℝ≥0∞) ≤ (F : ℝ≥0∞) * (extra : ℝ≥0∞) := by exact_mod_cast hex
  simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_add, ProbComp.expect_add,
    ProbComp.expect_const, add_assoc]
  calc ProbComp.expect m₁' (fun z => (z.2 : ℝ≥0∞)) +
        (ProbComp.expect m₁' (fun z₁' => ProbComp.expect (m₂' z₁'.1) fun z₂' => (z₂'.2 : ℝ≥0∞)) +
          extra)
      ≤ F * ProbComp.expect m₁ (fun z => (z.2 : ℝ≥0∞)) +
        (F * ProbComp.expect m₁ (fun z₁ => g z₁.1) + F * extra) :=
        add_le_add h₁e (add_le_add hstep hex')
    _ = F * (ProbComp.expect m₁ (fun z => (z.2 : ℝ≥0∞)) +
        (ProbComp.expect m₁ (fun z₁ => g z₁.1) + extra)) := by ring

private theorem singleExec_bind {isExact : Bool} {r base S w₁ w₂ extra : ℕ}
    {tailMem : ℕ → ℕ} {c₁ c₂ : Code (wordBasis isExact) r} {src : Data r}
    {tgt : Data (singleRegs r)} {m₁ : ProbComp (Data r × ℕ) × ProbComp (Data (singleRegs r) × ℕ)}
    {m₂ : Data r → ProbComp (Data r × ℕ)}
    (L : ℕ) (htail : ∀ a, S ≤ a → src.mem a = tailMem a) (h₁ : ExecRandBounded w₁ S c₁ src m₁.1)
    (ht₁ : ∀ z' q', HasTrace m₁.2 z' q' → ∃ z q, HasTrace m₁.1 z q ∧
      (SingleRel r base S w₁ w₂ z.1 z'.1 ∧ (∀ a, S ≤ a → z.1.mem a = tailMem a) ∧
        ∀ a < base, z'.1.mem a = tgt.mem a) ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q)
    (hd₁ : (Prod.fst <$> m₁.2).eval.map (decodeSingleData r base S w₁ w₂ tailMem) =
      (Prod.fst <$> m₁.1).eval)
    (he₁ : ProbComp.expect m₁.2 (fun z => (z.2 : ℝ≥0∞)) ≤
      singleStepFactor * ProbComp.expect m₁.1 (fun z => (z.2 : ℝ≥0∞)))
    (hextra : extra ≤ singleStepFactor * extra)
    (ih₂ : ∀ z₁ ∈ m₁.1.support, (∀ a, S ≤ a → z₁.1.mem a = tailMem a) →
      ∀ u, SingleRel r base S w₁ w₂ z₁.1 u →
        ∃ m₂', ExecRandBounded w₂ L (compileCodeSingleWithRand isExact (singleRandCode r) c₂) u
          m₂' ∧
          (∀ z' q', HasTrace m₂' z' q' → ∃ z q, HasTrace (m₂ z₁.1) z q ∧
            (SingleRel r base S w₁ w₂ z.1 z'.1 ∧ (∀ a, S ≤ a → z.1.mem a = tailMem a) ∧
              ∀ a < base, z'.1.mem a = u.mem a) ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q) ∧
          (Prod.fst <$> m₂').eval.map (decodeSingleData r base S w₁ w₂ tailMem) =
            (Prod.fst <$> m₂ z₁.1).eval ∧
          ProbComp.expect m₂' (fun z => (z.2 : ℝ≥0∞)) ≤
            singleStepFactor * ProbComp.expect (m₂ z₁.1) (fun z => (z.2 : ℝ≥0∞))) :
    let dec := decodeSingleData r base S w₁ w₂ tailMem
    let RelS (s : Data r) (u : Data (singleRegs r)) :=
      SingleRel r base S w₁ w₂ s u ∧ (∀ a, S ≤ a → s.mem a = tailMem a) ∧
        ∀ a < base, u.mem a = tgt.mem a
    ∃ pick : Data (singleRegs r) → ProbComp (Data (singleRegs r) × ℕ),
      (∀ z' ∈ m₁.2.support,
        ExecRandBounded w₂ L (compileCodeSingleWithRand isExact (singleRandCode r) c₂) z'.1
          (pick z'.1)) ∧
      (∀ z' q', HasTrace
        (m₁.2 >>= fun z₁ => pick z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + extra)) z'
        q' →
        ∃ z q, HasTrace
          (m₁.1 >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + extra)) z q ∧
          RelS z.1 z'.1 ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q) ∧
      (Prod.fst <$> (m₁.2 >>= fun z₁ => pick z₁.1 >>= fun z₂ =>
        pure (z₂.1, z₁.2 + z₂.2 + extra))).eval.map dec =
        (Prod.fst <$> (m₁.1 >>= fun z₁ => m₂ z₁.1 >>= fun z₂ =>
          pure (z₂.1, z₁.2 + z₂.2 + extra))).eval ∧
      ProbComp.expect (m₁.2 >>= fun z₁ => pick z₁.1 >>= fun z₂ =>
          pure (z₂.1, z₁.2 + z₂.2 + extra))
          (fun z => (z.2 : ℝ≥0∞)) ≤
        singleStepFactor * ProbComp.expect
          (m₁.1 >>= fun z₁ => m₂ z₁.1 >>= fun z₂ => pure (z₂.1, z₁.2 + z₂.2 + extra))
          (fun z => (z.2 : ℝ≥0∞)) := by
  set dec := decodeSingleData r base S w₁ w₂ tailMem
  let tailOf (z₁ : Data r × ℕ) (hz₁ : z₁ ∈ m₁.1.support) (a : ℕ) (ha : S ≤ a) :=
    (execRandBounded_mem_tail h₁ z₁ hz₁ a ha).trans (htail a ha)
  obtain ⟨pick, hpick⟩ := traceSim_bind_pick dec
    (fun z u => z ∈ m₁.1.support ∧ SingleRel r base S w₁ w₂ z.1 u)
    (fun s u p =>
      ExecRandBounded w₂ L (compileCodeSingleWithRand isExact (singleRandCode r) c₂) u p ∧
      (∀ z' q', HasTrace p z' q' → ∃ z q, HasTrace (m₂ s) z q ∧
        (SingleRel r base S w₁ w₂ z.1 z'.1 ∧ (∀ a, S ≤ a → z.1.mem a = tailMem a) ∧
          ∀ a < base, z'.1.mem a = u.mem a) ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q) ∧
      (Prod.fst <$> p).eval.map dec = (Prod.fst <$> m₂ s).eval ∧
      ProbComp.expect p (fun z => (z.2 : ℝ≥0∞)) ≤
        singleStepFactor * ProbComp.expect (m₂ s) (fun z => (z.2 : ℝ≥0∞)))
    (fun z u hru => (decodeSingle_eq hru.2 (tailOf z hru.1)).symm)
    (fun z u hru => ih₂ z hru.1 (tailOf z hru.1) u hru.2)
    (fun u => pure (u, 0))
  let RelS (s : Data r) (u : Data (singleRegs r)) :=
    SingleRel r base S w₁ w₂ s u ∧ (∀ a, S ≤ a → s.mem a = tailMem a) ∧
      ∀ a < base, u.mem a = tgt.mem a
  obtain ⟨hc₂, hts, hds⟩ := traceSim_seq (extra := extra) (F := singleStepFactor) (K := 1)
    (Rel := RelS) (dec := dec) (fun _ _ hr => decodeSingle_eq hr.1 hr.2.1)
    (by simpa using ht₁) hd₁ (fun u ⟨z₁, hz₁, hru⟩ => (hpick z₁ u ⟨hz₁, hru.1⟩).1)
    (fun u z₁ hz₁ hru z' q' htr => by
      obtain ⟨z, q, hzt, hzr, hzs, hzq⟩ := (hpick z₁ u ⟨hz₁, hru.1⟩).2.1 z' q' htr
      exact ⟨z, q, hzt, ⟨hzr.1, hzr.2.1, fun a ha => (hzr.2.2 a ha).trans (hru.2.2 a ha)⟩,
        hzs, by simpa using hzq⟩)
    (fun u z₁ hz₁ hru => (hpick z₁ u ⟨hz₁, hru.1⟩).2.2.1) hextra
  have hes := traceSim_seq_expect (extra := extra) (F := singleStepFactor) (Rel := RelS)
    (dec := dec) (fun _ _ hr => decodeSingle_eq hr.1 hr.2.1) (fun z₁' hz₁' => by
      obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz₁'
      obtain ⟨z₁, _, hzt, hzr, -⟩ := ht₁ z₁' q' hq'
      exact ⟨z₁, hzt.mem_support, hzr⟩) hd₁ he₁
    (fun u z₁ hz₁ hru => (hpick z₁ u ⟨hz₁, hru.1⟩).2.2.2) hextra
  exact ⟨pick, hc₂, by simpa using hts, hds, hes⟩

private theorem single_execRandBounded {isExact : Bool} {r base S w₁ w₂ : ℕ}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {tailMem : ℕ → ℕ} {c : Code (wordBasis isExact) r} {src : Data r}
    {tgt : Data (singleRegs r)} {m : ProbComp (Data r × ℕ)}
    (htail : ∀ a, S ≤ a → src.mem a = tailMem a) (hrel : SingleRel r base S w₁ w₂ src tgt)
    (h : ExecRandBounded w₁ S c src m) :
    let L := base + packedWords S w₁ w₂
    let Rel (s : Data r) (u : Data (singleRegs r)) : Prop :=
      SingleRel r base S w₁ w₂ s u ∧ (∀ a, S ≤ a → s.mem a = tailMem a) ∧
        ∀ a < base, u.mem a = tgt.mem a
    ∃ m', ExecRandBounded w₂ L (compileCodeSingleWithRand isExact (singleRandCode r) c) tgt m' ∧
      (∀ z' q', HasTrace m' z' q' →
        ∃ z q, HasTrace m z q ∧ Rel z.1 z'.1 ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q) ∧
      (Prod.fst <$> m').eval.map (decodeSingleData r base S w₁ w₂ tailMem) =
        (Prod.fst <$> m).eval ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) := by
  set L := base + packedWords S w₁ w₂
  have hcd := @cond_holds_single r base S w₁ w₂
  induction h generalizing tgt with
  | skip =>
    refine ⟨pure (tgt, 0), by simpa [compileCodeSingleWithRand_skip] using ExecRandBounded.skip,
      fun z' q' htr => by
        cases htr
        exact ⟨(_, 0), 0, .pure _, ⟨hrel, htail, fun _ _ => rfl⟩, by omega, le_rfl⟩,
      by simp [decodeSingle_eq hrel htail], by simp⟩
  | @op o x₀ y₀ hb ho =>
    obtain ⟨y, ⟨ny, hny, hey⟩, hry, hmy⟩ := compileOpSingle_execBounded hw₂ hle hfit hrel hb ho
    have hst : ∀ a, S ≤ a → y₀.mem a = tailMem a := fun a ha =>
      (execRandBounded_mem_tail (.op hb ho) (y₀, 1) rfl a ha).trans (htail a ha)
    refine ⟨pure (y, ny), by simpa only [compileCodeSingleWithRand_op] using
      ExecRandBounded.of_execBoundedExact hey, fun z' q' htr => by
        cases htr
        exact ⟨(y₀, 1), 0, .pure _, ⟨hry, hst, hmy⟩, by omega, le_rfl⟩,
      by simp [decodeSingle_eq hry hst], by
        simpa only [ProbComp.expect_pure, Nat.cast_one, mul_one] using Nat.cast_le.mpr hny⟩
  | @rand d s x hwf =>
    have hre := hrel.reg_eq s
    refine ⟨_, by simpa only [compileCodeSingleWithRand_rand, singleRandCode] using
      ExecRandBounded.rand (L := L) (dst := singleReg r d) (hre ▸ hwf.mono hle),
      fun z' q' htr => ?_, ?_, by
        simp only [ProbComp.expect_bind, ProbComp.expect_pure, Nat.cast_one, ProbComp.expect_const,
          mul_one]
        exact_mod_cast (by decide : 1 ≤ singleStepFactor)⟩
    · obtain ⟨k, _, _, hk, ⟨⟩, rfl⟩ := hasTrace_bind_iff.mp htr
      cases hk with
      | step j hj =>
        cases hj
        let j' : Fin (x.regs s + 1) := ⟨k.val, hre ▸ k.isLt⟩
        exact ⟨(x.set d j'.val, 1), 1,
          hasTrace_bind_iff.mpr ⟨j', 1, 0, .step j' (.pure j'), .pure _, rfl⟩,
          ⟨singleRel_set hle hrel d (hwf.of_le (Nat.le_of_lt_succ j'.isLt)), htail, fun _ _ => rfl⟩,
          show 1 ≤ singleStepFactor * 1 by decide, le_rfl⟩
    · generalize hrv : tgt.regs (singleReg r s) = b₂ at hre ⊢
      subst hre
      simp only [ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
        PMF.pure_map]
      exact Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun k _ => congrArg PMF.pure
        (decodeSingle_eq (singleRel_set hle hrel d (hwf.of_le (Nat.le_of_lt_succ k.isLt))) htail)
  | @seq c₁ c₂ _ m₁ m₂ h₁ _ ih₁ ih₂ =>
    obtain ⟨m₁', hm₁', ht₁, hd₁, he₁⟩ := ih₁ htail hrel
    obtain ⟨pick, hc₂, hts, hds, hes⟩ := singleExec_bind (c₂ := c₂) (m₁ := (m₁, m₁')) (extra := 0)
      L htail h₁ ht₁ hd₁ he₁ (by omega) fun z₁ hz₁ ht' u hu => ih₂ z₁ hz₁ ht' hu
    exact ⟨_, by simpa only [compileCodeSingleWithRand_seq] using ExecRandBounded.seq hm₁' hc₂,
      by simpa using hts, by simpa using hds, by simpa using hes⟩
  | @branch_pos _ _ _ _ _ hc _ ih | @branch_neg _ _ _ _ _ hc _ ih =>
    obtain ⟨m', hm', ht, hd, he⟩ := ih htail hrel
    first
      | refine ⟨_, by simpa [compileCodeSingleWithRand_branch] using
          hm'.branch_pos ((hcd hrel _).mpr hc), ?_, by simpa [Functor.map_map] using hd, ?_⟩
      | refine ⟨_, by simpa [compileCodeSingleWithRand_branch] using
          hm'.branch_neg (mt (hcd hrel _).mp hc), ?_, by simpa [Functor.map_map] using hd, ?_⟩
    · intro z' q' htr
      obtain ⟨z₀', htr₀, rfl⟩ := hasTrace_map_iff.mp htr
      obtain ⟨z₀, q, htz, hzr, hzs, hzq⟩ := ht z₀' q' htr₀
      exact ⟨(_, _), q, hasTrace_map_iff.mpr ⟨z₀, htz, rfl⟩, hzr,
        by simpa only [Nat.mul_add] using
          Nat.add_le_add hzs (Nat.le_mul_of_pos_left _ (by decide : 0 < singleStepFactor)), hzq⟩
    · simp only [ProbComp.expect_map, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
        ProbComp.expect_add, ProbComp.expect_const, mul_add]
      exact add_le_add he (by norm_num [singleStepFactor])
  | @loop_exit _ _ _ hc | @loopUntil_exit _ _ _ hc =>
    first
      | refine ⟨pure (tgt, 2), by simpa [compileCodeSingleWithRand_loop] using
          ExecRandBounded.loop_exit (mt (hcd hrel _).mp hc), ?_, ?_, ?_⟩
      | refine ⟨pure (tgt, 1), by simpa [compileCodeSingleWithRand_loopUntil] using
          ExecRandBounded.loopUntil_exit ((hcd hrel _).mpr hc), ?_, ?_, ?_⟩
    · intro _ _ htr
      cases htr
      exact ⟨_, 0, .pure _, ⟨hrel, htail, fun _ _ => rfl⟩, by norm_num [singleStepFactor], le_rfl⟩
    · simp [decodeSingle_eq hrel htail]
    · simp only [ProbComp.expect_pure, Nat.cast_one, Nat.cast_ofNat]
      norm_num [singleStepFactor]
  | @loop_iter cond body _ m₁ m₂ hc h₁ _ ih₁ ih₂ =>
    obtain ⟨m₁', hm₁', ht₁, hd₁, he₁⟩ := ih₁ htail hrel
    obtain ⟨pick, hc₂, hts, hds, hes⟩ := singleExec_bind (c₂ := .loop cond body) (m₁ := (m₁, m₁'))
      (extra := 2) L htail h₁ ht₁ hd₁ he₁ (by decide) fun z₁ hz₁ ht' u hu => ih₂ z₁ hz₁ ht' hu
    exact ⟨_, (compileCodeSingleWithRand_loop ..).symm ▸ hm₁'.loop_iter ((hcd hrel _).mpr hc)
      fun z' hz' => compileCodeSingleWithRand_loop .. ▸ hc₂ z' hz', hts, hds, hes⟩
  | @loopUntil_iter cond body _ m₁ m₂ hc h₁ _ ih₁ ih₂ =>
    obtain ⟨m₁', hm₁', ht₁, hd₁, he₁⟩ := ih₁ htail hrel
    obtain ⟨pick, hc₂, hts, hds, hes⟩ := singleExec_bind (c₂ := .loopUntil cond body)
      (m₁ := (m₁, m₁')) (extra := 2) L htail h₁ ht₁ hd₁ he₁ (by decide)
      fun z₁ hz₁ ht' u hu => ih₂ z₁ hz₁ ht' hu
    exact ⟨_, (compileCodeSingleWithRand_loopUntil ..).symm ▸ hm₁'.loopUntil_iter
      (mt (hcd hrel _).mp hc) fun z' hz' => compileCodeSingleWithRand_loopUntil .. ▸ hc₂ z' hz',
      hts, hds, hes⟩

/-- Lift a `QueriesSatisfy` invariant through a `ProbComp` bind. -/
theorem queriesSatisfy_bind_inv {α β : Type} {P : ℕ → Prop} {m : ProbComp α}
    {k : α → ProbComp β} (h : OracleComp.QueriesSatisfy P (m >>= k)) :
    OracleComp.QueriesSatisfy P m ∧ ∀ a ∈ m.support, OracleComp.QueriesSatisfy P (k a) := by
  induction m using OracleComp.induction with
  | pure a =>
    exact ⟨.pure a, fun b hb => (OracleComp.eq_of_mem_supportWith_pure hb).symm ▸ h⟩
  | query_bind b cont ih =>
    have h' : OracleComp.QueriesSatisfy P (PFunctor.FreeM.liftBind b fun j => cont j >>= k) := h
    obtain ⟨hpb, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp h'
    refine ⟨OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hpb, fun j => (ih j (hcont j)).1⟩,
        fun a ha => ?_⟩
    obtain ⟨j, -, hj⟩ := OracleComp.mem_supportWith_bind_iff.mp ha
    exact (ih j (hcont j)).2 a hj

/-- Invariant linking a source loop condition to the materialized condition/one registers. -/
@[expose] def MultiLoopSynced (r d : ℕ) (cond : Cond r) (src : Data r) (u : Data (multiRegs r d)) :
    Prop :=
  u.regs (multiOneReg r d) = 1 ∧ (u.regs (multiCondReg r d) = 1 ↔ cond.Holds src)

/-- Compiled multi-limb loop body for `.loop` or `.loopUntil`. -/
@[expose] def multiLoopCode {isExact : Bool} {r : ℕ} (C a : ℕ) (isUntil : Bool) (cond : Cond r)
    (body : Code (wordBasis isExact) r) : Code .exact (multiRegs r (3 * oversampleCap C a)) :=
  let cap := oversampleCap C a
  let D := 3 * cap
  let guard : Cond (multiRegs r D) := .eq (multiCondReg r D) (multiOneReg r D)
  let step := Code.seq (compileCodeMultiWithRand isExact cap (multiRandCode C a) body)
    (compileCondMulti r D cond)
  if isUntil then .loopUntil guard step else .loop guard step


/-- Read target width `w₂` into the dispatch slot while preserving `MultiRel`. -/
theorem bidir_exactWidth_step {r C a base S w₁ w₂ L : ℕ} {src : Data r}
    {tgt : Data (randBidirRegs r C a)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r))) :
    let D := 3 * oversampleCap C a
    let wSlot := Fin.castAdd r (multiScratch r D ⟨0, Nat.succ_pos _⟩)
    let t₁ := tgt.set wSlot w₂
    ExecBoundedExact (B := .exact) w₂ L (.op (.exactWidth wSlot)) tgt t₁ 1 ∧
      t₁.Bounded w₂ ∧ MultiRel r D base S w₁ w₂ src (t₁.comap (Fin.castAdd r)) ∧
      t₁.regs wSlot = w₂ ∧ t₁.regs (Fin.castAdd r (multiWidthReg r D)) = w₁ ∧
      t₁.mem = tgt.mem := by
  set D := 3 * oversampleCap C a
  set wSlot := Fin.castAdd r (multiScratch r D ⟨0, Nat.succ_pos _⟩)
  set t₁ := tgt.set wSlot w₂
  have h1 : ExecBoundedExact (B := .exact) w₂ L (.op (.exactWidth wSlot)) tgt t₁ 1 :=
    .of_exec_regOnly trivial (.op (by
      simp [Op.exactWidth, Op.eval, StandardOp.evalExact, Data.put, fits_self, t₁]))
  have ht₁b : t₁.Bounded w₂ := htb.set (fits_self w₂)
  have hrel₁ : MultiRel r D base S w₁ w₂ src (t₁.comap (Fin.castAdd r)) :=
    multiRel_frame_ge hrel (Data.Bounded.comap ht₁b _) (fun _ _ => by grind) rfl
  exact ⟨h1, ht₁b, hrel₁, by simp, hrel₁.width_eq, rfl⟩

private theorem single_bidir_pack_step {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hC : w₁ ≤ C * w₂) {c : Code (wordBasis isExact) r} {src : Data r}
    {m : ProbComp (Data r × ℕ)} {u : Data (randBidirRegs r C a)}
    {ms : ProbComp (Data (singleRegs r) × ℕ)} {baseMem : ℕ → ℕ}
    (h : ExecRandBounded w₁ S c src m) (hub : u.Bounded w₂) (hum : ∀ j < base, u.mem j = baseMem j)
    (hts : ∀ z' q', HasTrace ms z' q' → ∃ z q, HasTrace m z q ∧
      (SingleRel r base S w₁ w₂ z.1 z'.1 ∧ (∀ addr, S ≤ addr → z.1.mem addr = src.mem addr) ∧
        ∀ addr < base, z'.1.mem addr = u.mem addr) ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q)
    (hds : (Prod.fst <$> ms).eval.map (decodeSingleData r base S w₁ w₂ src.mem) =
      (Prod.fst <$> m).eval) :
    let cap := oversampleCap C a
    let D := 3 * cap
    ∃ packFn : Data (singleRegs r) × ℕ → Data (randBidirRegs r C a) × ℕ,
      ∃ packOne : Data (randBidirRegs r C a) → ProbComp (Data (randBidirRegs r C a) × ℕ),
        (∀ v ∈ ((fun z => (z.1.extend (bidirSingleMap r cap) u, z.2)) <$> ms).support,
          ExecRandBounded w₂ (base + packedWords S w₁ w₂) (packAllRegsCode r D) v.1 (packOne v.1)) ∧
        (∀ z' : Data (singleRegs r) × ℕ,
          (packOne (z'.1.extend (bidirSingleMap r cap) u) >>= fun w₂ => pure (w₂.1, z'.2 + w₂.2)) =
            pure (packFn z')) ∧
        (∀ z' q', HasTrace ms z' q' → ∃ z q, HasTrace m z q ∧ (packFn z').1.Bounded w₂ ∧
          MultiRel r D base S w₁ w₂ z.1 ((packFn z').1.comap (Fin.castAdd r)) ∧
          (∀ j, S ≤ j → z.1.mem j = src.mem j) ∧ (∀ j < base, (packFn z').1.mem j = baseMem j) ∧
          (packFn z').2 ≤ z'.2 + r * (3 * D + 8) ∧ z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q) ∧
        (Prod.fst <$> (packFn <$> ms)).eval.map (fun y => decodeMultiData r D base S w₁ w₂ src.mem
          (y.comap (Fin.castAdd r))) = (Prod.fst <$> m).eval := by
  let cap := oversampleCap C a
  let D := 3 * cap
  have hinj := bidirSingleMap_injective r cap
  obtain ⟨packStep, hpackStep⟩ := traceSim_bind_pick
    (fun v : Data (randBidirRegs r C a) =>
      decodeSingleData r base S w₁ w₂ src.mem (v.comap (bidirSingleMap r cap)))
    (fun z v => z ∈ m.support ∧ v.Bounded w₂ ∧
      SingleRel r base S w₁ w₂ z.1 (v.comap (bidirSingleMap r cap)))
    (fun s v (res : Data (randBidirRegs r C a) × ℕ) =>
      res.2 ≤ r * (3 * D + 8) ∧ Exec w₂ (packAllRegsCode r D) v res.1 res.2 ∧
      res.1.Bounded w₂ ∧ res.1.mem = v.mem ∧
      MultiRel r D base S w₁ w₂ s (res.1.comap (Fin.castAdd r)))
    (fun z v hzv => (decodeSingle_eq hzv.2.2 (execRandBounded_mem_tail h _ hzv.1)).symm)
    (fun z v hzv =>
      let ⟨w, ⟨t, ht, hex⟩, hwb, hwm, hwr⟩ :=
        packAllRegsCode_exec hw₂ (cap_mul_le hC) hzv.2.1 hzv.2.2
      ⟨(w, t), ht, hex, hwb, hwm, hwr⟩)
    (fun v => (v, 0))
  let packOne (v : Data (randBidirRegs r C a)) : ProbComp (Data (randBidirRegs r C a) × ℕ) :=
    pure (packStep v)
  let packFn (z' : Data (singleRegs r) × ℕ) : Data (randBidirRegs r C a) × ℕ :=
    let res := packStep (z'.1.extend (bidirSingleMap r cap) u)
    (res.1, z'.2 + res.2)
  have hpk (z' : Data (singleRegs r) × ℕ) (q' : ℕ) (hq' : HasTrace ms z' q') :
      ∃ z q, HasTrace m z q ∧ SingleRel r base S w₁ w₂ z.1 z'.1 ∧
        (∀ j, S ≤ j → z.1.mem j = src.mem j) ∧ (∀ j < base, z'.1.mem j = u.mem j) ∧
        z'.2 ≤ singleStepFactor * z.2 ∧ q' ≤ q ∧
        let res := packStep (z'.1.extend (bidirSingleMap r cap) u)
        res.2 ≤ r * (3 * D + 8) ∧
          Exec w₂ (packAllRegsCode r D) (z'.1.extend (bidirSingleMap r cap) u) res.1 res.2 ∧
          res.1.Bounded w₂ ∧ res.1.mem = (z'.1.extend (bidirSingleMap r cap) u).mem ∧
          MultiRel r D base S w₁ w₂ z.1 (res.1.comap (Fin.castAdd r)) := by
    obtain ⟨z, q, hzt, ⟨hrs, hst, hsm⟩, hzs, hzq⟩ := hts z' q' hq'
    have hr' := hpackStep z (z'.1.extend (bidirSingleMap r cap) u)
      ⟨hzt.mem_support, Data.Bounded.extend hinj hrs.tgt_bounded hub, by
        simpa only [Data.comap_extend hinj] using hrs⟩
    exact ⟨z, q, hzt, hrs, hst, hsm, hzs, hzq, hr'⟩
  refine ⟨packFn, packOne, fun v hv => ?_, fun _ => pure_bind _ _, fun z' q' hq' => ?_, ?_⟩
  · supp_cases hv with ⟨z', hz', rfl⟩
    obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz'
    obtain ⟨_, _, _, _, _, _, _, _, _, hex, -⟩ := hpk z' q' hq'
    exact ExecRandBounded.of_execBoundedExact
      (.of_exec_regOnly (packAllRegsCode_isRegOnlyCode r D) hex)
  · obtain ⟨z, q, hzt, _, hst, hsm, hzs, hzq, ht, _, hwb, hwm, hwr⟩ := hpk z' q' hq'
    exact ⟨z, q, hzt, hwb, hwr, hst,
      fun j hj => (congrFun hwm j).trans ((hsm j hj).trans (hum j hj)),
      Nat.add_le_add_left ht _, hzs, hzq⟩
  · rw [← hds]
    simp only [ProbComp.eval_map, PMF.map_comp, Function.comp_def]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun z' hz' => ?_
    obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support (ProbComp.support_eval _ ▸ hz')
    obtain ⟨z, _, _, hrs, hst, _, _, _, _, _, _, _, hwr⟩ := hpk z' q' hq'
    exact (decodeMulti_eq hwr hst).trans (decodeSingle_eq hrs hst).symm

/-- Growing-path (`w₁ ≤ w₂`) bidirectional worst-case and expected-time simulation. -/
theorem single_bidir_execRandBounded {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hle : w₁ ≤ w₂) (hC : w₁ ≤ C * w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {m : ProbComp (Data r × ℕ)} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecRandBounded w₁ S c src m) :
    let D := 3 * oversampleCap C a
    let L := base + packedWords S w₁ w₂
    ∃ m', ExecRandBounded w₂ L (compileCodeRand isExact C a c) tgt m' ∧
      (∀ z' q', HasTrace m' z' q' → ∃ z q, HasTrace m z q ∧ z'.1.Bounded w₂ ∧
        MultiRel r D base S w₁ w₂ z.1 (z'.1.comap (Fin.castAdd r)) ∧
        (∀ addr, S ≤ addr → z.1.mem addr = src.mem addr) ∧
        (∀ addr < base, z'.1.mem addr = tgt.mem addr) ∧
        z'.2 ≤ singleStepFactor * z.2 + randBidirOverhead r C a ∧ q' ≤ q) ∧
      (Prod.fst <$> m').eval.map (fun y => decodeMultiData r D base S w₁ w₂ src.mem
          (y.comap (Fin.castAdd r))) =
        (Prod.fst <$> m).eval ∧
      ProbComp.expect m' (fun z => (z.2 : ℝ≥0∞)) ≤
        singleStepFactor * ProbComp.expect m (fun z => (z.2 : ℝ≥0∞)) +
          randBidirOverhead r C a := by
  let cap := oversampleCap C a
  let D := 3 * cap
  set L := base + packedWords S w₁ w₂
  set wSlot := Fin.castAdd r (multiScratch r D ⟨0, Nat.succ_pos _⟩)
  set t₁ := tgt.set wSlot w₂
  obtain ⟨h1, ht₁b, hrel₁, hwSlot, hw₁eq, -⟩ := bidir_exactWidth_step (L := L) htb hrel
  obtain ⟨u, ⟨nu, hnu, heu⟩, hub, hum, hru⟩ := unpackAllRegsCode_exec hw₂ hle hrel₁
  obtain ⟨ms, hms, hts, hds, hes⟩ :=
    single_execRandBounded (by omega) hle hfit (fun _ _ => rfl) hru h
  obtain ⟨packFn, packOne, hpo, hpeq, hptr, hpds⟩ :=
    single_bidir_pack_step hw₂ hC h hub (fun j _ => congrFun hum j) hts hds
  have hps := ExecRandBounded.seq (hms.rename (bidirSingleMap_injective r cap)) hpo
  have hbody := ExecRandBounded.seq (m₂ := fun _ => _)
      (ExecRandBounded.of_execBoundedExact (.of_exec_regOnly
    (unpackAllRegsCode_isRegOnlyCode r D) heu)) fun _ hw => by
      supp_cases hw
      exact hps
  have hfull := ExecRandBounded.seq (m₂ := fun _ => _) (ExecRandBounded.of_execBoundedExact h1)
      fun _ hw => by
    supp_cases hw
    exact ExecRandBounded.branch_neg
      (cond := Cond.lt wSlot (Fin.castAdd r (multiWidthReg r D)))
      (pos := (compileCodeMultiWithRand isExact cap (multiRandCode C a) c).rename (Fin.castAdd r))
      (by grind [Cond.Holds]) hbody
  let stepFn z' := ((packFn z').1, 1 + (nu + (packFn z').2 + 2))
  have hinner : (do
      let w₁ ← (fun z => (z.1.extend (bidirSingleMap r cap) u, z.2)) <$> ms
      let w₂ ← packOne w₁.1
      pure (w₂.1, w₁.2 + w₂.2)) = packFn <$> ms := by
    simp only [← bind_pure_comp, bind_assoc, pure_bind]
    exact bind_congr hpeq
  have hm_eq : (do
      let z₁ ← pure (t₁, 1)
      let z₂ ← (fun z => (z.1, z.2 + 2)) <$> (do
        let z₁' ← pure (u, nu)
        let z₂' ← (do
          let w₁ ← (fun z => (z.1.extend (bidirSingleMap r cap) u, z.2)) <$> ms
          let w₂ ← packOne w₁.1
          pure (w₂.1, w₁.2 + w₂.2))
        pure (z₂'.1, z₁'.2 + z₂'.2))
      pure (z₂.1, z₁.2 + z₂.2)) = stepFn <$> ms := by
    rw [hinner]
    simp only [pure_bind, ← bind_pure_comp, bind_assoc, stepFn]
  have hov_le {k np : ℕ} (hnp : np ≤ k + r * (3 * D + 8)) :
      1 + (nu + np + 2) ≤ k + randBidirOverhead r C a := by
    have hsum : 1 + (r * (10 * D + 17) + (r * (3 * D + 8) + 2)) = randBidirOverhead r C a := by
      dsimp only [randBidirOverhead, D, cap]
      ring
    change nu ≤ r * (10 * D + 17) at hnu
    omega
  rw [compileCodeRand_def, compileCodeWithRand_def]
  rw [hm_eq] at hfull
  refine ⟨stepFn <$> ms, hfull, fun _ q' htr => ?_, ?_, ?_⟩
  · obtain ⟨z', hz', rfl⟩ := hasTrace_map_iff.mp htr
    obtain ⟨z, q, hzt, hpb, hpr, hst, hpm, hps', hzs, hzq⟩ := hptr z' q' hz'
    exact ⟨z, q, hzt, hpb, hpr, hst, hpm, (hov_le hps').trans (Nat.add_le_add_right hzs _), hzq⟩
  · simpa only [Functor.map_map, Function.comp_def, stepFn] using hpds
  · rw [ProbComp.expect_map]
    refine (ProbComp.expect_mono_on_support (g := fun z' =>
      (z'.2 : ℝ≥0∞) + randBidirOverhead r C a) fun z' hz' => by
        obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz'
        obtain ⟨_, _, _, _, _, _, _, hps', -⟩ := hptr z' q' hq'
        exact_mod_cast hov_le hps').trans
      (by
        rw [ProbComp.expect_add, ProbComp.expect_const]
        exact add_le_add hes le_rfl)

private theorem single_execCodeDistBounded {isExact : Bool} {r base S w₁ w₂ : ℕ}
    (hw₂ : 0 < w₂) (hle : w₁ ≤ w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {tailMem : ℕ → ℕ} {c : Code (wordBasis isExact) r} {src : Data r}
    {μ : PMF (Data r)} {T : ℝ≥0∞}
    (htail : ∀ a, S ≤ a → src.mem a = tailMem a)
    (h : ExecCodeDistBounded w₁ S c src μ T) :
    ∀ tgt, SingleRel r base S w₁ w₂ src tgt →
      let L := base + packedWords S w₁ w₂
      let dec := decodeSingleData r base S w₁ w₂ tailMem
      ∃ μ', ExecCodeDistBounded w₂ L (compileCodeSingleWithRand isExact (singleRandCode r) c)
          tgt μ' ((singleStepFactor : ℝ≥0∞) * T) ∧
        (∀ u ∈ μ'.support, SingleRel r base S w₁ w₂ (dec u) u ∧
          ∀ a < base, u.mem a = tgt.mem a) ∧
        μ'.map dec = μ := by
  set L := base + packedWords S w₁ w₂
  set dec := decodeSingleData r base S w₁ w₂ tailMem
  have htail_dec (u : Data (singleRegs r)) (a : ℕ) (ha : S ≤ a) : (dec u).mem a = tailMem a := by
    simp [dec, decodeSingleData, Nat.not_lt.mpr ha]
  have hscale (T₁ extra : ℝ≥0∞) (μ₁ : PMF (Data r)) (T₂ : Data r → ℝ≥0∞)
      (he : extra ≤ (singleStepFactor : ℝ≥0∞) * extra) :
      (singleStepFactor : ℝ≥0∞) * T₁ + extra + ∑' y, μ₁ y * ((singleStepFactor : ℝ≥0∞) * T₂ y) ≤
        (singleStepFactor : ℝ≥0∞) * (T₁ + extra + ∑' y, μ₁ y * T₂ y) := by
    have hsum : (∑' y, μ₁ y * ((singleStepFactor : ℝ≥0∞) * T₂ y)) =
        (singleStepFactor : ℝ≥0∞) * ∑' y, μ₁ y * T₂ y := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => by ac_rfl
    rw [hsum, mul_add, mul_add]
    exact add_le_add (add_le_add le_rfl he) le_rfl
  let Ok (baseMem : ℕ → ℕ) (u : Data (singleRegs r)) :=
    SingleRel r base S w₁ w₂ (dec u) u ∧ ∀ a < base, u.mem a = baseMem a
  have liftBind {c₂ : Code (wordBasis isExact) r} {μ₁ : PMF (Data r)} {μ₂ : Data r → PMF (Data r)}
      {T₂ : Data r → ℝ≥0∞} {tgt : Data (singleRegs r)} {μ₁' : PMF (Data (singleRegs r))}
      (hs₁ : ∀ u ∈ μ₁'.support, Ok tgt.mem u) (hm₁ : μ₁'.map dec = μ₁)
      (ih₂ : ∀ y ∈ μ₁.support, (∀ a, S ≤ a → y.mem a = tailMem a) → ∀ u,
        SingleRel r base S w₁ w₂ y u → ∃ μ₂', ExecCodeDistBounded w₂ L
          (compileCodeSingleWithRand isExact (singleRandCode r) c₂) u μ₂'
          ((singleStepFactor : ℝ≥0∞) * T₂ y) ∧ (∀ v ∈ μ₂'.support, Ok u.mem v) ∧
          μ₂'.map dec = μ₂ y) :=
    ExecCodeDistBy.bind_pick_of_proj (leaf' := ExecRandBounded w₂ L)
      (T₂' := fun y => (singleStepFactor : ℝ≥0∞) * T₂ y) dec (Ok tgt.mem) (Ok tgt.mem) hs₁ hm₁
      fun u hu hok =>
        let ⟨μ₂', hμ₂', hs₂, hm₂⟩ := ih₂ (dec u) hu (htail_dec u) u hok.1
        ⟨μ₂', hμ₂', fun v hv => ⟨(hs₂ v hv).1, fun a ha => (hs₂ v hv).2 a ha |>.trans (hok.2 a ha)⟩,
          hm₂⟩
  intro tgt hrel
  induction h generalizing tgt with
  | @of_execRand _ _ m hm =>
    obtain ⟨m', hm', htr, hd, he⟩ := single_execRandBounded hw₂ hle hfit htail hrel hm
    refine ⟨(Prod.fst <$> m').eval, (ExecCodeDistBounded.of_execRandBounded hm').mono he,
      fun u hu => ?_, hd⟩
    rw [ProbComp.eval_map, PMF.support_map, Set.mem_image, ProbComp.support_eval] at hu
    obtain ⟨z', hz', rfl⟩ := hu
    obtain ⟨q', hq'⟩ := exists_hasTrace_of_mem_support hz'
    obtain ⟨_, _, _, ⟨hr, ht, hmem⟩, -⟩ := htr z' q' hq'
    exact ⟨by dsimp only [dec]; rwa [decodeSingle_eq hr ht], hmem⟩
  | mono _ hleT ih =>
    obtain ⟨μ', hμ', hs, hm⟩ := ih htail tgt hrel
    exact ⟨μ', hμ'.mono (mul_le_mul_right hleT _), hs, hm⟩
  | @seq _ _ _ μ₁ _ T₁ T₂ _ _ ih₁ ih₂ =>
    obtain ⟨μ₁', hμ₁', hs₁, hm₁⟩ := ih₁ htail tgt hrel
    obtain ⟨pick, hc₂, hsup, hmap, hsum⟩ := liftBind hs₁ hm₁ ih₂
    exact ⟨μ₁'.bind pick, by
      rw [compileCodeSingleWithRand_seq]
      exact (hμ₁'.seq hc₂).mono
        (hsum.symm ▸ by simpa only [add_zero] using hscale T₁ 0 μ₁ T₂ (by simp)),
      hsup, hmap⟩
  | @branch_pos _ _ _ _ _ _ hc _ ih | @branch_neg _ _ _ _ _ _ hc _ ih =>
    obtain ⟨μ', hμ', hs, hm⟩ := ih htail tgt hrel
    refine ⟨μ', ?_, hs, hm⟩
    rw [compileCodeSingleWithRand_branch]
    first
      | exact (hμ'.branch_pos ((cond_holds_single hrel _).mpr hc)).mono (by
          rw [mul_add, mul_one]
          exact add_le_add le_rfl (by norm_num [singleStepFactor]))
      | exact (hμ'.branch_neg (mt (cond_holds_single hrel _).mp hc)).mono (by
          rw [mul_add]
          exact add_le_add le_rfl (by norm_num [singleStepFactor]))
  | @loop_iter _ _ _ μb _ Tb Tl hc _ _ ihb ihl
  | @loopUntil_iter _ _ _ μb _ Tb Tl hc _ _ ihb ihl =>
    obtain ⟨μb', hμb', hsb, hmb⟩ := ihb htail tgt hrel
    obtain ⟨pick, hcl, hsup, hmap, hsum⟩ := liftBind hsb hmb ihl
    have hcost := hsum.symm ▸ hscale Tb 2 μb Tl (by norm_num [singleStepFactor])
    refine ⟨μb'.bind pick, ?_, hsup, hmap⟩
    first
      | (rw [compileCodeSingleWithRand_loop]
         exact (ExecCodeDistBounded.loop_iter ((cond_holds_single hrel _).mpr hc) hμb'
           fun u hu => by simpa only [compileCodeSingleWithRand_loop] using hcl u hu).mono hcost)
      | (rw [compileCodeSingleWithRand_loopUntil]
         exact (ExecCodeDistBounded.loopUntil_iter (mt (cond_holds_single hrel _).mp hc) hμb'
           fun u hu => by
             simpa only [compileCodeSingleWithRand_loopUntil] using hcl u hu).mono hcost)
  | @loop_geometric cond body I Q μ_body T_body B_body p_exit _ hp_pos hp_top _ hB hinv hp_exit
      hx ihb =>
    have hdec_tgt : dec tgt = _ := decodeSingle_eq hrel htail
    obtain ⟨μ', hμ', hsup, hmap⟩ := ExecCodeDistBy.loop_geometric_of_proj
      (leaf' := ExecRandBounded w₂ L) (cond := cond.Holds) (cond' := cond.rename (singleReg r))
      (body' := compileCodeSingleWithRand isExact (singleRandCode r) body) dec (Ok tgt.mem)
      (fun hu => cond_holds_single hu.1 cond)
      (T_body' := fun z => (singleStepFactor : ℝ≥0∞) * T_body z)
      (B_body' := (singleStepFactor : ℝ≥0∞) * B_body) hp_pos hp_top
      (fun u hu hIu hcu =>
        let ⟨ν, hν, hs, hm⟩ := ihb (dec u) hIu hcu (htail_dec u) u hu.1
        ⟨ν, hν, fun v hv => ⟨(hs v hv).1, fun a ha => (hs v hv).2 a ha |>.trans (hu.2 a ha)⟩, hm⟩)
      (fun z hIz hcz => mul_le_mul_right (hB z hIz hcz) _) hinv hp_exit
      ⟨hdec_tgt.symm ▸ hrel, fun _ _ => rfl⟩ (hdec_tgt.symm ▸ hx)
    refine ⟨μ', ?_, hsup, by rwa [hdec_tgt] at hmap⟩
    rw [compileCodeSingleWithRand_loop]
    refine hμ'.mono ?_
    rw [mul_add, ← mul_div_assoc, mul_add]
    exact add_le_add (ENNReal.div_le_div_right (add_le_add le_rfl (by norm_num [singleStepFactor]))
      _) (by norm_num [singleStepFactor])

/-- Growing-path (`w₁ ≤ w₂`) bidirectional compositional `ExecCodeDistBounded` lifting (including
`loopUntil` and unbounded `loop_geometric`). -/
theorem single_bidir_execCodeDistBounded {isExact : Bool} {C a r base S w₁ w₂ : ℕ}
    (hw₂ : 2 ≤ w₂) (hle : w₁ ≤ w₂) (hfit : base + packedWords S w₁ w₂ ≤ 2 ^ w₂)
    {c : Code (wordBasis isExact) r} {src : Data r} {tgt : Data (randBidirRegs r C a)}
    {μ_src : PMF (Data r)} {T_src : ℝ≥0∞} (htb : tgt.Bounded w₂)
    (hrel : MultiRel r (3 * oversampleCap C a) base S w₁ w₂ src (tgt.comap (Fin.castAdd r)))
    (h : ExecCodeDistBounded w₁ S c src μ_src T_src) :
    let D := 3 * oversampleCap C a
    let L := base + packedWords S w₁ w₂
    ∃ μ, ExecCodeDistBounded w₂ L (compileCodeRand isExact C a c) tgt μ
        ((singleStepFactor : ℝ≥0∞) * T_src + randBidirOverhead r C a) ∧
      (∀ z ∈ μ.support, z.Bounded w₂ ∧
        (∀ addr < base, z.mem addr = tgt.mem addr) ∧
        (∀ addr, L ≤ addr → z.mem addr = tgt.mem addr) ∧
        MultiRel r D base S w₁ w₂
          (decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r)))
          (z.comap (Fin.castAdd r))) ∧
      μ.map (fun z => decodeMultiData r D base S w₁ w₂ src.mem (z.comap (Fin.castAdd r))) =
        μ_src := by
  classical
  let cap := oversampleCap C a
  let D := 3 * cap
  set L := base + packedWords S w₁ w₂
  have hcap : w₁ ≤ cap * w₂ :=
    hle.trans (Nat.le_mul_of_pos_left w₂ (by simp [cap, oversampleCap]))
  set wSlot := Fin.castAdd r (multiScratch r D ⟨0, Nat.succ_pos _⟩)
  set t₁ := tgt.set wSlot w₂
  have hinj := bidirSingleMap_injective r cap
  obtain ⟨h1, ht₁b, hrel₁, hwSlot, hw₁eq, -⟩ := bidir_exactWidth_step (L := L) htb hrel
  obtain ⟨u, heu, hub, hum, hru⟩ := unpackAllRegsCode_exec hw₂ hle hrel₁
  obtain ⟨μs, hμs, hss, hms⟩ :=
    single_execCodeDistBounded (by omega) hle hfit (fun _ _ => rfl) h
      (u.comap (bidirSingleMap r cap)) hru
  set decS := decodeSingleData r base S w₁ w₂ src.mem
  let packStep (v : Data (randBidirRegs r C a)) : Data (randBidirRegs r C a) :=
    if hv : v.Bounded w₂ ∧ SingleRel r base S w₁ w₂ (decS (v.comap (bidirSingleMap r cap)))
        (v.comap (bidirSingleMap r cap)) then
      (packAllRegsCode_exec hw₂ hcap hv.1 hv.2).choose
    else v
  have hpk {s : Data (singleRegs r)} (hs : s ∈ μs.support) :
      let v := s.extend (bidirSingleMap r cap) u
      ExecWithin w₂ (packAllRegsCode r D) v (packStep v) (r * (3 * D + 8)) ∧
        (packStep v).Bounded w₂ ∧ (packStep v).mem = v.mem ∧
        MultiRel r D base S w₁ w₂ (decS s) ((packStep v).comap (Fin.castAdd r)) := by
    have hv : (s.extend (bidirSingleMap r cap) u).Bounded w₂ ∧
        SingleRel r base S w₁ w₂
          (decS ((s.extend (bidirSingleMap r cap) u).comap (bidirSingleMap r cap)))
          ((s.extend (bidirSingleMap r cap) u).comap (bidirSingleMap r cap)) := by
      rw [Data.comap_extend hinj]
      exact ⟨Data.Bounded.extend hinj (hss s hs).1.tgt_bounded hub, (hss s hs).1⟩
    dsimp only [packStep]
    rw [dite_eq_left hv]
    simpa only [Data.comap_extend hinj] using
      (packAllRegsCode_exec hw₂ hcap hv.1 hv.2).choose_spec
  have hmid : ExecCodeDistBounded w₂ L
      (.seq ((compileCodeSingleWithRand isExact (singleRandCode r) c).rename (bidirSingleMap r cap))
        (packAllRegsCode r D)) u ((μs.map fun s => s.extend (bidirSingleMap r cap) u).map packStep)
      ((singleStepFactor : ℝ≥0∞) * T_src + ((r * (3 * D + 8) : ℕ) : ℝ≥0∞)) :=
    (hμs.rename hinj).seq_const (μ₂ := fun v => PMF.pure (packStep v))
      (T₂ := fun _ => ((r * (3 * D + 8) : ℕ) : ℝ≥0∞))
      (fun v hv => by
        supp_cases hv with ⟨s, hs, rfl⟩
        exact ExecCodeDistBounded.of_execBounded
          (.of_execWithin_regOnly (packAllRegsCode_isRegOnlyCode r D) (hpk hs).1))
      (fun _ _ => le_rfl)
  have hbody := (ExecCodeDistBounded.of_execBounded (L := L)
    (.of_execWithin_regOnly (unpackAllRegsCode_isRegOnlyCode r D) heu)).seq_pure hmid
  have hbr := ExecCodeDistBounded.branch_neg
    (cond := Cond.lt wSlot (Fin.castAdd r (multiWidthReg r D)))
    (pos := (compileCodeMultiWithRand isExact cap (multiRandCode C a) c).rename (Fin.castAdd r))
    (by grind [Cond.Holds]) hbody
  have hfull : ExecCodeDistBounded w₂ L (compileCodeRand isExact C a c) tgt
      ((μs.map fun s => s.extend (bidirSingleMap r cap) u).map packStep)
      ((singleStepFactor : ℝ≥0∞) * T_src + randBidirOverhead r C a) := by
    rw [compileCodeRand_def, compileCodeWithRand_def]
    refine ((ExecCodeDistBounded.of_execBoundedExact h1).seq_pure hbr).mono (le_of_eq ?_)
    have hov : (1 : ℝ≥0∞) + (((r * (10 * D + 17) : ℕ) : ℝ≥0∞) +
        ((r * (3 * D + 8) : ℕ) : ℝ≥0∞) + 2) = (randBidirOverhead r C a : ℝ≥0∞) := by
      exact_mod_cast (by
        dsimp only [randBidirOverhead, D, cap]
        ring : 1 + (r * (10 * D + 17) + r * (3 * D + 8) + 2) = randBidirOverhead r C a)
    rw [Nat.cast_one, ← hov]
    dsimp only [D, cap]
    ac_rfl
  refine ⟨_, hfull, fun z hz => ?_, ?_⟩
  · have hhi := hfull.mem_eq_of_ge z hz
    supp_cases hz with ⟨_, ⟨s, hs, rfl⟩, rfl⟩
    obtain ⟨-, hzb, hzm, hzr⟩ := hpk hs
    have htail_s : ∀ addr, S ≤ addr → (decS s).mem addr = src.mem addr := fun addr ha => by
      simp [decS, decodeSingleData, Nat.not_lt.mpr ha]
    exact ⟨hzb, fun addr ha => (congrFun hzm addr).trans
      (((hss s hs).2 addr ha).trans (congrFun hum addr)), hhi,
      by rwa [decodeMulti_eq hzr htail_s]⟩
  · rw [PMF.map_comp, PMF.map_comp, ← hms]
    refine Cslib.Probability.PMF.map_congr_on_support _ _ _ fun s hs => ?_
    dsimp only [Function.comp_apply]
    exact decodeMulti_eq (hpk hs).2.2.2 fun addr ha => by
      simp [decS, decodeSingleData, Nat.not_lt.mpr ha]

end Cslib.WordRAM.WordSize
