/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Hardwire
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.RE
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.SMN
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.UnboundedSearch
import CslibFrontier.Tactic.PolyTime

/-!
# Uniform Machine-Grounded `Π₁⁰`, `Σ₂⁰`, and `Π₂⁰` Sentences and Syntactic Checkers

This module defines the machine-grounded arithmetical sentence representations underlying
`CslibFrontier.Computability.Complexity.ProofSystem.BenDavidHaleviBridge`:
* `Pi1Form`, `Pi1True`, `ComputesBool`, `Sigma2Form`, `encSigma2Form`, `Sigma2Form.FiberTrue`,
  `Sigma2Form.Holds`, `Pi2NegHolds`, and `Sigma2Form.fiber`;
* bounded contradiction search `hasBoundedRefutation` and recursive enumerability of `¬ Pi1True`;
* syntactic `Π₁⁰`/`Π₂⁰` checkers `noFalseEmit` and `emitsFalseStep1` with polynomial-time
  certificates and `Universal.hardwire` invariance;
* reusable `ComputesBool`, compiled `Pi1Form`/`Sigma2Form` constructors (`hardwirePi1Family`,
  `compileSigma2Form`), and bounded-range `IsComputable` combinators.
-/

public section

namespace Cslib.Complexity.Independence

open Cslib Filter
open _root_.Turing.MultiTapeTM
open _root_.Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Uniform machine-grounded `Π₁⁰`, `Σ₂⁰`, and `Π₂⁰` sentences -/

/-- A machine-grounded `Π₁⁰` sentence: a universal multi-tape machine description `d` representing
the universal claim that `d` never halts with `[false]` on any binary-encoded natural number. -/
abbrev Pi1Form := Universal.Desc

/-- Semantic truth in `ℕ` for a `Pi1Form`: no input `n` and step budget `t` causes `d` to halt
with output `[false]`. -/
@[expose] def Pi1True (d : Pi1Form) : Prop :=
  ∀ n t : ℕ, Universal.runBool d (encNat n) t ≠ some false

/-- Pointwise clocked soundness and eventual completeness of `d : Universal.Desc` for a total
Boolean checker `f : α → Bool` under encoding `enc`: `d` never halts with a wrong bit on `enc a`,
and halts with `some (f a)` from some step budget `T` onward. -/
@[expose] def ComputesBool {α : Type} (enc : α ↪ List Bool) (d : Universal.Desc)
    (f : α → Bool) : Prop :=
  (∀ a t b, Universal.runBool d (enc a) t = some b → b = f a) ∧
    (∀ a, ∃ T, ∀ t ≥ T, Universal.runBool d (enc a) t = some (f a))

/-- Any universal machine description `d` computes at most one total Boolean function under `enc`;
consequently, two pointwise distinct checkers always have distinct `Universal.Desc` witnesses. -/
theorem eq_of_computesBool {α : Type} {enc : α ↪ List Bool} {d : Universal.Desc}
    {f₁ f₂ : α → Bool} (h₁ : ComputesBool enc d f₁) (h₂ : ComputesBool enc d f₂) :
    f₁ = f₂ := by
  funext a
  obtain ⟨T₁, hT₁⟩ := h₁.2 a
  obtain ⟨T₂, hT₂⟩ := h₂.2 a
  exact h₂.1 a (max T₁ T₂) (f₁ a) (hT₁ (max T₁ T₂) (le_max_left _ _))

/-- A uniform machine-grounded `Σ₂⁰` sentence
`∃ c : ℕ, ∀ n t : ℕ, Universal.runBool desc (encProd encNat encNat (c, n)) t ≠ some false`
(whose negation is the `Π₂⁰` sentence `∀ c : ℕ, ¬ ...`), represented by a single universal
multi-tape machine description `desc` taking binary-encoded pairs `(c, n)`. -/
structure Sigma2Form where
  /-- Single universal machine description checking `(c, n)` via `encProd encNat encNat`. -/
  desc : Universal.Desc

/-- Encoding of a `Sigma2Form` by its underlying universal machine description `Universal.eDesc`. -/
enc_structure encSigma2Form : Sigma2Form where
  desc : Universal.eDesc

attribute [fun_prop] encSigma2Form_mk_polyTime encSigma2Form_desc_polyTime

/-- Semantic truth in `ℕ` of the `c`-th `Π₁⁰` fiber of `s : Sigma2Form`: no input `n` and step
budget `t` causes `s.desc` to halt with `[false]` on `encProd encNat encNat (c, n)`. -/
@[expose] def Sigma2Form.FiberTrue (s : Sigma2Form) (c : ℕ) : Prop :=
  ∀ n t : ℕ, Universal.runBool s.desc (encProd encNat encNat (c, n)) t ≠ some false

/-- Semantic truth of a uniform `Σ₂⁰` sentence: some index `c` satisfies `s.FiberTrue c`. -/
@[expose] def Sigma2Form.Holds (s : Sigma2Form) : Prop :=
  ∃ c : ℕ, s.FiberTrue c

/-- Semantic truth of the negated (`Π₂⁰`) sentence: every index `c` fails `s.FiberTrue c`. -/
@[expose] def Pi2NegHolds (s : Sigma2Form) : Prop :=
  ∀ c : ℕ, ¬ s.FiberTrue c

/-! ### `ComputesBool` and hardwiring API -/

private theorem table_ne_nil_of_exists_runBool_some {d : Universal.Desc} {w : List Bool} {t : ℕ}
    {b : Bool} (h : Universal.runBool d w t = some b) : d.table ≠ [] := fun htab =>
  Universal.runBool_ne_some_of_stepOut_halt
    (c := ⟨none, 1, List.replicate d.tapes Universal.Tape.blank⟩) (out := [])
    (by simp [Universal.stepOut, Universal.step, Universal.init, Universal.Tape.blank, htab])
    rfl (by simp) t h

/-- Any machine with empty transition table never halts with `[false]`, so it is `Pi1True`. -/
theorem pi1True_of_table_eq_nil {d : Pi1Form} (htab : d.table = []) : Pi1True d :=
  fun _ _ h => table_ne_nil_of_exists_runBool_some h htab

private theorem hardwire_table_ne_nil (d : Universal.Desc) (p : List Bool) :
    (Universal.hardwire d p).table ≠ [] := fun h =>
  List.not_mem_nil (h ▸ (by simp [Universal.hardwire, Universal.Hardwire.copyEntries] :
    ((⟨4, none, none :: List.replicate d.tapes none⟩ : Universal.Key),
      (⟨.zero, [], none, some 2⟩ : Universal.Act)) ∈ (Universal.hardwire d p).table))

private theorem exists_runBool_hardwire_iff (d : Universal.Desc) (p w : List Bool) (b : Bool) :
    (∃ t, Universal.runBool (Universal.hardwire d p) w t = some b) ↔
      ∃ t, Universal.runBool d (p ++ w) t = some b := by
  simp only [Universal.runBool_eq_some_iff]
  exact Universal.Desc.computes_hardwire d p w [Universal.eBit b]

private theorem ComputesBool.table_ne_nil {α : Type} [Inhabited α] {enc : α ↪ List Bool}
    {d : Universal.Desc} {f : α → Bool} (hd : ComputesBool enc d f) : d.table ≠ [] :=
  let ⟨T, hT⟩ := hd.2 default
  table_ne_nil_of_exists_runBool_some (hT T le_rfl)

/-- If `d` computes `f : ℕ → Bool` under `encNat`, then `Pi1True d ↔ ∀ n, f n = true`. -/
theorem ComputesBool.pi1True_iff {d : Pi1Form} {f : ℕ → Bool} (hd : ComputesBool encNat d f) :
    Pi1True d ↔ ∀ n : ℕ, f n = true := by
  refine ⟨fun htrue n => ?_, fun hall n t hfalse => ?_⟩
  · obtain ⟨T, hT⟩ := hd.2 n
    cases hfn : f n with
    | true => rfl
    | false => exact absurd (hfn ▸ hT T le_rfl) (htrue n T)
  · have hEq := hd.1 n t false hfalse; rw [hall n] at hEq; cases hEq

/-- Hardwiring a delimited `encA a` prefix into a description computing `f : α × β → Bool`
yields a description computing `fun b => f (a, b)` under `encB`. -/
theorem ComputesBool.hardwire {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f : α × β → Bool} {d : Universal.Desc}
    (hd : ComputesBool (encProd encA encB) d f) (a : α) :
    ComputesBool encB (Universal.hardwire d (delimit (encA a))) (fun b => f (a, b)) :=
  ⟨fun b t r hrun =>
      let ⟨t', ht'⟩ := (exists_runBool_hardwire_iff d (delimit (encA a)) (encB b) r).mp ⟨t, hrun⟩
      hd.1 (a, b) t' r ht',
    fun b =>
      let ⟨T₀, hT₀⟩ := hd.2 (a, b)
      let ⟨T, hT⟩ := (exists_runBool_hardwire_iff d (delimit (encA a)) (encB b) (f (a, b))).mpr
        ⟨T₀, hT₀ T₀ le_rfl⟩
      ⟨T, fun _ ht => Universal.runBool_mono ht hT⟩⟩

/-- Every computable Boolean predicate `f : ℕ → Bool` is computed by a non-empty-table `Pi1Form`
retaining pointwise `Universal.runBool` soundness and eventual completeness, whose `Pi1True`
semantics is equivalent to `∀ n, f n = true`. -/
theorem exists_pi1Form_ne_nil_of_isComputable {f : ℕ → Bool}
    (hf : IsComputable f encNat encBool) :
    ∃ d : Pi1Form, d.table ≠ [] ∧
      (∀ n t b, Universal.runBool d (encNat n) t = some b → b = f n) ∧
      (∀ n, ∃ T, ∀ t ≥ T, Universal.runBool d (encNat n) t = some (f n)) ∧
      (Pi1True d ↔ ∀ n : ℕ, f n = true) := by
  obtain ⟨d, hsound, hcomp⟩ := hf.exists_runBool
  have hd : ComputesBool encNat d f := ⟨hsound, hcomp⟩
  exact ⟨d, hd.table_ne_nil, hsound, hcomp, hd.pi1True_iff⟩

/-- The `c`-th `Π₁⁰` fiber description of a uniform `s : Sigma2Form`, obtained computably by
hardwiring the delimited binary prefix `delimit (encNat c)` into `s.desc` via
`Universal.hardwire`. -/
@[expose] def Sigma2Form.fiber (s : Sigma2Form) (c : ℕ) : Pi1Form :=
  Universal.hardwire s.desc (delimit (encNat c))

/-- Every fiber `s.fiber c` has a non-empty transition table. -/
theorem Sigma2Form.fiber_table_ne_nil (s : Sigma2Form) (c : ℕ) :
    (s.fiber c).table ≠ [] :=
  hardwire_table_ne_nil s.desc (delimit (encNat c))

/-- `Pi1True (s.fiber c)` is equivalent to `s.FiberTrue c` for every `s : Sigma2Form` and `c : ℕ`.
-/
@[simp, scoped grind =]
theorem Sigma2Form.pi1True_fiber_iff (s : Sigma2Form) (c : ℕ) :
    Pi1True (s.fiber c) ↔ s.FiberTrue c := by
  simp only [Pi1True, Sigma2Form.FiberTrue, Sigma2Form.fiber]
  exact forall_congr' fun n => by
    rw [← not_exists, ← not_exists, exists_runBool_hardwire_iff]; rfl

/-- If `s.desc` computes `f : ℕ × ℕ → Bool`, then `s.FiberTrue c ↔ ∀ n, f (c, n) = true`. -/
theorem ComputesBool.fiberTrue_iff {s : Sigma2Form} {f : ℕ × ℕ → Bool}
    (hs : ComputesBool (encProd encNat encNat) s.desc f) (c : ℕ) :
    s.FiberTrue c ↔ ∀ n : ℕ, f (c, n) = true :=
  (s.pi1True_fiber_iff c).symm.trans (hs.hardwire c).pi1True_iff

/-- Every computable binary Boolean predicate `f : ℕ × ℕ → Bool` is computed by a uniform
non-empty-table `Sigma2Form` retaining pointwise `Universal.runBool` soundness and eventual
completeness on `encProd encNat encNat`, whose fibers satisfy `s.FiberTrue c ↔ ∀ n, f (c, n) = true`
and whose truth satisfies `s.Holds ↔ ∃ c, ∀ n, f (c, n) = true`. -/
theorem exists_sigma2Form_ne_nil_of_isComputable {f : ℕ × ℕ → Bool}
    (hf : IsComputable f (encProd encNat encNat) encBool) :
    ∃ s : Sigma2Form, s.desc.table ≠ [] ∧
      (∀ p t b, Universal.runBool s.desc (encProd encNat encNat p) t = some b → b = f p) ∧
      (∀ p, ∃ T, ∀ t ≥ T, Universal.runBool s.desc (encProd encNat encNat p) t = some (f p)) ∧
      (∀ c : ℕ, s.FiberTrue c ↔ ∀ n : ℕ, f (c, n) = true) ∧
      (s.Holds ↔ ∃ c : ℕ, ∀ n : ℕ, f (c, n) = true) := by
  obtain ⟨d, hsound, hcomp⟩ := hf.exists_runBool
  have hd : ComputesBool (encProd encNat encNat) d f := ⟨hsound, hcomp⟩
  have hfib : ∀ c : ℕ, (⟨d⟩ : Sigma2Form).FiberTrue c ↔ ∀ n : ℕ, f (c, n) = true :=
    hd.fiberTrue_iff
  exact ⟨⟨d⟩, hd.table_ne_nil, hsound, hcomp, hfib, exists_congr hfib⟩

/-- Compile a computable binary checker `f : ℕ × ℕ → Bool` into a non-empty-table `Sigma2Form`
retaining pointwise `Universal.runBool` soundness and completeness. -/
noncomputable def compileSigma2Form {f : ℕ × ℕ → Bool}
    (hf : IsComputable f (encProd encNat encNat) encBool) : Sigma2Form :=
  ⟨hf.exists_runBool.choose⟩

/-- Non-empty-table and `ComputesBool` specification of `compileSigma2Form hf`. -/
theorem runBool_compileSigma2Form_spec {f : ℕ × ℕ → Bool}
    (hf : IsComputable f (encProd encNat encNat) encBool) :
    (compileSigma2Form hf).desc.table ≠ [] ∧
      ComputesBool (encProd encNat encNat) (compileSigma2Form hf).desc f :=
  ⟨ComputesBool.table_ne_nil hf.exists_runBool.choose_spec, hf.exists_runBool.choose_spec⟩

/-- Compile a computable family `f : ℕ × ℕ → Bool` into a polynomial-time family of non-empty-table
`Pi1Form` sentences by hardwiring `M` into a single universal checker for `f`. -/
noncomputable def hardwirePi1Family {f : ℕ × ℕ → Bool}
    (hf : IsComputable f (encProd encNat encNat) encBool) (M : ℕ) : Pi1Form :=
  Universal.hardwire hf.exists_runBool.choose (delimit (encNat M))

/-- `M ↦ hardwirePi1Family hf M` is computable in polynomial time. -/
theorem computableInPolyTime_hardwirePi1Family {f : ℕ × ℕ → Bool}
    (hf : IsComputable f (encProd encNat encNat) encBool) :
    ComputableInPolyTime (hardwirePi1Family hf) encNat Universal.eDesc := by
  have _ : ComputableInPolyTime encNat encNat encBits := encoding_comp id'
  polytime [hardwirePi1Family]

/-- Non-empty-table and `ComputesBool` specification of `hardwirePi1Family hf M`. -/
theorem runBool_hardwirePi1Family_spec {f : ℕ × ℕ → Bool}
    (hf : IsComputable f (encProd encNat encNat) encBool) (M : ℕ) :
    (hardwirePi1Family hf M).table ≠ [] ∧
      ComputesBool encNat (hardwirePi1Family hf M) (fun k => f (M, k)) :=
  ⟨hardwire_table_ne_nil _ _, (ComputesBool.hardwire hf.exists_runBool.choose_spec M)⟩

/-- Fiber specialization `(s, c) ↦ s.fiber c` is computable in polynomial time. -/
theorem computableInPolyTime_fiber :
    ComputableInPolyTime (fun p : Sigma2Form × ℕ => p.1.fiber p.2)
      (encProd encSigma2Form encNat) Universal.eDesc := by
  have _ : ComputableInPolyTime (fun p : Sigma2Form × ℕ => encNat p.2)
      (encProd encSigma2Form encNat) encBits := encoding_comp (by polytime)
  polytime [Sigma2Form.fiber]

/-! ### Bounded refutation search and `IsRE` of `¬ Pi1True` -/

/-- Bounded contradiction search up to length `n`: returns `true` iff some `m < n` refutes `d_con`
within `n` steps. -/
@[expose] def hasBoundedRefutation (d_con : Pi1Form) (n : ℕ) : Bool :=
  (List.range n).any fun m => decide (Universal.runBool d_con (encNat m) n = some false)

/-- Characterization of `hasBoundedRefutation d_con n = true`. -/
@[scoped grind =]
theorem hasBoundedRefutation_eq_true_iff {d_con : Pi1Form} {n : ℕ} :
    hasBoundedRefutation d_con n = true ↔
      ∃ m < n, Universal.runBool d_con (encNat m) n = some false := by
  simp only [hasBoundedRefutation, List.any_eq_true, List.mem_range, decide_eq_true_eq]

private theorem computableInPolyTime_hasBoundedRefutation_pair :
    ComputableInPolyTime (fun p : Pi1Form × ℕ => hasBoundedRefutation p.1 p.2)
      (encProd Universal.eDesc encUnary) encBool := by
  have _ : ComputableInPolyTime (fun q : (Pi1Form × ℕ) × ℕ => encNat q.2)
      (encProd (encProd Universal.eDesc encUnary) encUnary) encBits :=
    encoding_comp (unary_to_binary.comp (snd _ _))
  polytime [hasBoundedRefutation]

/-- `hasBoundedRefutation d_con` is computable in polynomial time on unary lengths `encUnary`. -/
theorem computableInPolyTime_hasBoundedRefutation (d_con : Pi1Form) :
    ComputableInPolyTime (hasBoundedRefutation d_con) encUnary encBool :=
  computableInPolyTime_hasBoundedRefutation_pair.comp ((ComputableInPolyTime.const d_con).prod id')

/-- The set of true `Σ₁⁰` sentences `{d : Pi1Form | ¬ Pi1True d}` is recursively enumerable
(`IsRE`) under `Universal.eDesc` (via bounded refutation search `hasBoundedRefutation`). -/
theorem isRE_not_pi1True : IsRE {d : Pi1Form | ¬ Pi1True d} Universal.eDesc := by
  have hEq : {d : Pi1Form | ¬ Pi1True d} =
      {d : Pi1Form | ∃ n : ℕ, hasBoundedRefutation d n = true} := by
    ext d
    refine ⟨fun hnot => ?_, fun ⟨n, hn⟩ htrue => ?_⟩
    · simp only [Pi1True, not_forall, Classical.not_not] at hnot
      obtain ⟨m, t, hm⟩ := hnot
      exact ⟨max (m + 1) t, hasBoundedRefutation_eq_true_iff.mpr
        ⟨m, by omega, Universal.runBool_mono (le_max_right (m + 1) t) hm⟩⟩
    · obtain ⟨m, _, hm⟩ := hasBoundedRefutation_eq_true_iff.mp hn
      exact htrue m n hm
  exact hEq ▸ isRE_setOf_exists computableInPolyTime_hasBoundedRefutation_pair

/-! ### Reusable `ComputableInPolyTime` and `IsComputable` combinators -/

/-- Polynomial budget `(k, m) ↦ k * (m + 1) ^ k` is polynomial-time from unary `k` and binary `m`
to binary `encNat`. -/
@[scoped fun_prop]
theorem computableInPolyTime_polyBudget {α : Type} {enc : α ↪ List Bool} {k m : α → ℕ}
    (hk : ComputableInPolyTime k enc encUnary) (hm : ComputableInPolyTime m enc encNat) :
    ComputableInPolyTime (fun a => k a * (m a + 1) ^ k a) enc encNat := by
  have _ : ComputableInPolyTime (fun a => m a + 1) enc encNat := by polytime
  polytime

/-- Binary-to-unary conversion `id : ℕ → ℕ` is computable. -/
theorem isComputable_natToUnary : IsComputable (fun n : ℕ => n) encNat encUnary :=
  let ⟨_, h, _⟩ := ComputableInOWithOutput.natToUnary
  h.isComputable

/-- Product of two computable functions under `encProd`. -/
theorem isComputable_prodMap {α₁ α₂ β₁ β₂ : Type}
    {eA₁ : α₁ ↪ List Bool} {eA₂ : α₂ ↪ List Bool}
    {eB₁ : β₁ ↪ List Bool} {eB₂ : β₂ ↪ List Bool}
    {f : α₁ → β₁} {g : α₂ → β₂}
    (hf : IsComputable f eA₁ eB₁) (hg : IsComputable g eA₂ eB₂) :
    IsComputable (Prod.map f g) (encProd eA₁ eA₂) (encProd eB₁ eB₂) :=
  (hf.comp (fst eA₁ eA₂).isComputable).prod (enc := encProd eB₁ eB₂)
    (hg.comp (snd eA₁ eA₂).isComputable)

/-- Identity conversion from binary pairs to unary pairs is computable. -/
theorem isComputable_natPair_to_unary :
    IsComputable (id : ℕ × ℕ → ℕ × ℕ) (encProd encNat encNat) (encProd encUnary encUnary) := by
  have h := isComputable_prodMap isComputable_natToUnary isComputable_natToUnary
  rwa [show Prod.map (fun n : ℕ => n) (fun n : ℕ => n) = id from funext fun ⟨_, _⟩ => rfl] at h

/-- Any function computable on unary pairs is computable on binary pairs. -/
theorem isComputable_of_unaryPair {β : Type} {encOut : β ↪ List Bool} {f : ℕ × ℕ → β}
    (hf : IsComputable f (encProd encUnary encUnary) encOut) :
    IsComputable f (encProd encNat encNat) encOut := by
  simpa only [Function.comp_id] using hf.comp isComputable_natPair_to_unary

private def mapRangeStage {α : Type} (encA : α ↪ List Bool) (d : Universal.Desc) (count : α → ℕ)
    (a : α) (t : ℕ) : Option (List Bool) :=
  let os := (List.range (min t (count a))).map fun i =>
    Universal.runBool d (encProd encA encNat (a, i)) t
  if decide (count a ≤ t) && os.all Option.isSome then some (os.map fun o => o.getD false) else none

private theorem computableInPolyTime_mapRangeStage {α : Type} {encA : α ↪ List Bool}
    (d : Universal.Desc) {count : α → ℕ} (hcount : ComputableInPolyTime count encA encNat) :
    ComputableInPolyTime (fun p : α × ℕ => mapRangeStage encA d count p.1 p.2)
      (encProd encA encUnary) (encSilentOption encBits) := by
  let encP := encProd encA encUnary
  let os (p : α × ℕ) :=
    (List.range (min p.2 (count p.1))).map fun i =>
      Universal.runBool d (encProd encA encNat (p.1, i)) p.2
  have _ : ComputableInPolyTime (fun p : α × ℕ => min p.2 (count p.1)) encP encUnary :=
    binary_min_unary' (by polytime) (by polytime)
  have _ : ComputableInPolyTime (fun q : (α × ℕ) × ℕ => encProd encA encNat (q.1.1, q.2))
      (encProd encP encUnary) encBits := encoding_comp (by polytime)
  have hos : ComputableInPolyTime os encP (encList (encOption encBool)) := by polytime [os]
  have _ : ComputableInPolyTime (fun p => (os p).map fun o => o.getD false) encP encBits :=
    listToBits.comp (by polytime)
  exact (by polytime : ComputableInPolyTime
    (fun p : α × ℕ => decide (count p.1 ≤ p.2) && (os p).all Option.isSome) encP encBool
    ).ite' ((optionSome encBits).comp (by polytime)) (.const none)

/-- Bounded computability combinator: mapping a computable Boolean predicate `f (a, i)` over
`i ∈ [0, count a)` (with `count a` in binary `encNat`) is computable via `exists_unboundedSearch`.
-/
theorem isComputable_map_range_binary {α : Type} {encA : α ↪ List Bool}
    {count : α → ℕ} {f : α × ℕ → Bool}
    (hcount : ComputableInPolyTime count encA encNat)
    (hf : IsComputable f (encProd encA encNat) encBool) :
    IsComputable (fun a => (List.range (count a)).map fun i => f (a, i)) encA encBits := by
  classical
  obtain ⟨d, hsound, hcomp⟩ := hf.exists_runBool
  refine isComputable_of_first_unboundedSearch
    (computableInPolyTime_mapRangeStage d hcount) fun a => ?_
  choose T hT using fun i => hcomp (a, i)
  let t₀ := max (count a) ((Finset.range (count a)).sup T)
  have hex : ∃ t, (mapRangeStage encA d count a t).isSome := by
    have hle : count a ≤ t₀ := le_max_left _ _
    have hall : (((List.range (min t₀ (count a))).map fun i =>
        Universal.runBool d (encProd encA encNat (a, i)) t₀).all Option.isSome) = true := by
      simp only [Nat.min_eq_right hle, List.all_eq_true, List.mem_map, List.mem_range]
      rintro _ ⟨i, hi, rfl⟩
      rw [hT i t₀ (le_trans (Finset.le_sup (Finset.mem_range.mpr hi)) (le_max_right _ _))]; rfl
    exact ⟨t₀, by simp only [mapRangeStage, hle, decide_true, hall, Bool.and_self, ↓reduceIte,
      Option.isSome_some]⟩
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hex)
  set t := Nat.find hex
  refine ⟨t, fun s hs => Option.not_isSome_iff_eq_none.mp (Nat.find_min hex hs), ?_⟩
  have hEq : bs = (List.range (count a)).map fun i => f (a, i) := by
    dsimp only [mapRangeStage] at hbs
    split_ifs at hbs with hc
    obtain ⟨hle, hall⟩ := Bool.and_eq_true _ _ |>.mp hc
    have hmin : min t (count a) = count a := Nat.min_eq_right (of_decide_eq_true hle)
    rw [← Option.some.inj hbs, hmin, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall _
      (List.mem_map.mpr ⟨i, by rwa [hmin], rfl⟩))
    simpa only [Function.comp_apply, hb, Option.getD_some] using hsound (a, i) t b hb
  exact hEq ▸ hbs

/-- Bounded existential computability combinator: testing `((List.range (count a)).map ...).any id`
for a polynomial-time binary `count` and computable predicate `f` is computable. -/
theorem isComputable_any_range_binary {α : Type} {encA : α ↪ List Bool}
    {count : α → ℕ} {f : α × ℕ → Bool}
    (hcount : ComputableInPolyTime count encA encNat)
    (hf : IsComputable f (encProd encA encNat) encBool) :
    IsComputable (fun a => ((List.range (count a)).map fun i => f (a, i)).any id) encA encBool := by
  have hany : ComputableInPolyTime (fun bs : List Bool => bs.any id) encBits encBool :=
    anyWithInput (bitsToList.comp id') (snd encBits encBool)
  exact hany.isComputable.comp (isComputable_map_range_binary hcount hf)

/-! ### Syntactic `Π₁⁰` / `Π₂⁰` checkers: `noFalseEmit` and `emitsFalseStep1` -/

/-- Syntactic `Π₁⁰` checker: no transition in `d.table` reachable on binary inputs (i.e. with input
symbol other than the internal hardwire marker `Universal.Redirect.marker`) emits
`Universal.eBit false`. Holds for infinitely many non-empty-table descriptions while leaving
true `Π₁⁰` machines with unreachable `eBit false` transitions unproved. -/
@[expose] def noFalseEmit (d : Pi1Form) : Bool :=
  d.table.all fun e =>
    decide (e.1.input = some Universal.Redirect.marker) ||
      (e.2.output != some (Universal.eBit false))

private theorem inputSymbol_map_eBit_ne_marker (w : List Bool) (p : ℕ) :
    Universal.inputSymbol (w.map Universal.eBit) p ≠ some Universal.Redirect.marker := by
  have hsym := Universal.Redirect.inputSymbol_map_eBit_mem w p
  simp only [Universal.Redirect.bitSyms, List.mem_cons, List.not_mem_nil, or_false] at hsym
  rcases hsym with h | h | h <;> simp [h, Universal.Redirect.marker]

/-- Soundness of `noFalseEmit`: every `d` with `noFalseEmit d = true` satisfies `Pi1True d`. -/
theorem pi1True_of_noFalseEmit {d : Pi1Form} (h : noFalseEmit d = true) : Pi1True d := by
  have hall : ∀ e ∈ d.table,
      e.1.input ≠ some Universal.Redirect.marker → e.2.output ≠ some (Universal.eBit false) :=
    fun e he hne => by
      have h1 := List.all_eq_true.mp h e he
      simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h1
      exact h1.resolve_left hne
  have hstep (w : List Bool) (t : ℕ) :
      Universal.eBit false ∉ ((Universal.stepOut d (w.map Universal.eBit))^[t]
        (Universal.init d, [])).2 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      rcases hcur : (Universal.stepOut d (w.map Universal.eBit))^[t] (Universal.init d, []) with
        ⟨c, out⟩
      rw [hcur] at ih
      dsimp only [Universal.stepOut, Universal.step]
      cases hc : c.state with
      | none => simpa [hc] using ih
      | some q =>
        rcases hf : d.table.find? (fun x => decide (x.1 = c.key (w.map Universal.eBit) q)) with
          _ | e
        · simpa [hf] using ih
        · have hkey : e.1 = c.key (w.map Universal.eBit) q := by simpa using List.find?_some hf
          have hnout := hall e (List.mem_of_find?_eq_some hf)
            (hkey ▸ inputSymbol_map_eBit_ne_marker w c.inputPos)
          cases hout : e.2.output with
          | none => simpa [hf, hout] using ih
          | some sym =>
            simp only [hf, hout, Option.toList_some, List.mem_append, List.mem_singleton, not_or]
            exact ⟨ih, fun heq => hnout (hout ▸ heq ▸ rfl)⟩
  intro n t hfalse
  have hout : ((Universal.stepOut d ((encNat n).map Universal.eBit))^[t]
      (Universal.init d, [])).2 = [Universal.eBit false] :=
    congrArg Prod.fst (Universal.runBool_eq_some_iff.mp hfalse)
  exact hstep (encNat n) t (by rw [hout]; simp)

/-- `noFalseEmit` is invariant under `Universal.hardwire`. -/
@[simp, scoped grind =]
theorem noFalseEmit_hardwire (d : Pi1Form) (p : List Bool) :
    noFalseEmit (Universal.hardwire d p) = noFalseEmit d := by
  rw [Bool.eq_iff_iff]
  simp only [noFalseEmit, Universal.Hardwire.table_hardwire, List.all_eq_true, List.mem_append,
    Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Universal.Redirect.redirect, List.mem_flatMap, List.mem_map]
  constructor
  · intro hall e he
    by_cases hmk : e.1.input = some Universal.Redirect.marker
    · exact Or.inl hmk
    · have ⟨s, hs⟩ : ∃ s, s ∈ Universal.Redirect.vlift e.1.input := by
        cases h : e.1.input with
        | none => exact ⟨some Universal.Redirect.marker, by simp [Universal.Redirect.vlift]⟩
        | some b =>
          have hb : b ≠ Universal.Redirect.marker := fun hb => hmk (h ▸ congrArg some hb)
          exact ⟨some b, by simp [Universal.Redirect.vlift, hb]⟩
      rcases hall _ (Or.inr ⟨e, he, s, hs, rfl⟩) with hbad | hok
      · simp [Universal.Redirect.redirectEntry] at hbad
      · exact Or.inr (by simpa [Universal.Redirect.redirectEntry] using hok)
  · rintro hall e (hprep | ⟨e', he', s, hs, rfl⟩)
    · refine Or.inr ?_
      rw [(Universal.Hardwire.prep_spec hprep).2]
      dsimp only [Universal.Hardwire.act]
      split_ifs <;> simp
      split <;> simp
    · have hne : e'.1.input ≠ some Universal.Redirect.marker := fun hbad => by
        rw [hbad] at hs; simp [Universal.Redirect.vlift] at hs
      exact Or.inr (by
        simpa [Universal.Redirect.redirectEntry] using (hall e' he').resolve_left hne)

/-- `noFalseEmit` is computable in polynomial time under `Universal.eDesc`. -/
theorem computableInPolyTime_noFalseEmit :
    ComputableInPolyTime noFalseEmit Universal.eDesc encBool := by
  let encQ := encProd Universal.eDesc (encProd Universal.eKey Universal.eAct)
  have _ : ComputableInPolyTime
      (fun q : Universal.Desc × (Universal.Key × Universal.Act) =>
        q.2.2.output != some (Universal.eBit false)) encQ encBool :=
    bool_not.comp (ComputableInPolyTime.beq (by polytime) (.const (some (Universal.eBit false))))
  polytime [noFalseEmit]

/-- 1-step falsification checker: `d` halts in 1 step emitting `[false]` on all three first-symbol
cases `[]`, `[false]`, `[true]`, which forces `Universal.runBool d w 1 = some false` on every
binary input `w`. -/
@[expose] def emitsFalseStep1 (d : Universal.Desc) : Bool :=
  (Universal.runBool d [] 1 == some false) &&
  (Universal.runBool d [false] 1 == some false) &&
  (Universal.runBool d [true] 1 == some false)

/-- Soundness of `emitsFalseStep1`: if `emitsFalseStep1 d = true`, then `d` halts in 1 step with
`[false]` on every binary input `w`. -/
theorem runBool_one_of_emitsFalseStep1 {d : Universal.Desc} (h : emitsFalseStep1 d = true)
    (w : List Bool) : Universal.runBool d w 1 = some false := by
  simp only [emitsFalseStep1, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h0, hf⟩, ht⟩ := h
  have hcons (b : Bool) (bs : List Bool) :
      Universal.runBool d (b :: bs) 1 = Universal.runBool d [b] 1 := by
    have hin : Universal.inputSymbol (Universal.eBit b :: bs.map Universal.eBit) 1 =
        Universal.inputSymbol [Universal.eBit b] 1 := rfl
    have hkey : (Universal.init d).key ((b :: bs).map Universal.eBit) d.q₀ =
        (Universal.init d).key ([b].map Universal.eBit) d.q₀ := by
      simp [Universal.SCfg.key, Universal.init, hin]
    have hst : Universal.step d ((b :: bs).map Universal.eBit) (Universal.init d) =
        Universal.step d ([b].map Universal.eBit) (Universal.init d) := by
      dsimp only [Universal.step, Universal.init] at hkey ⊢
      rw [hkey]; cases d.table.find? _ <;> simp [Universal.Act.apply, Universal.moveInput, hin]
    simp only [Universal.runBool, Universal.universal, Universal.simulate, Function.iterate_one,
      Universal.stepOut, hst]
  cases w with
  | nil => exact h0
  | cons b bs => cases b <;> exact (hcons _ bs).trans ‹_›

/-- If `emitsFalseStep1 s.desc = true`, then `Pi2NegHolds s`. -/
theorem pi2NegHolds_of_emitsFalseStep1 {s : Sigma2Form} (h : emitsFalseStep1 s.desc = true) :
    Pi2NegHolds s :=
  fun _ hc => hc 0 1 (runBool_one_of_emitsFalseStep1 h _)

/-- `emitsFalseStep1` is computable in polynomial time under `Universal.eDesc`. -/
theorem computableInPolyTime_emitsFalseStep1 :
    ComputableInPolyTime emitsFalseStep1 Universal.eDesc encBool := by
  have hcase (w : List Bool) :
      ComputableInPolyTime (fun d => Universal.runBool d w 1 == some false)
        Universal.eDesc encBool :=
    ComputableInPolyTime.beq (by polytime) (.const (some false))
  exact bool_and.comp ((bool_and.comp ((hcase []).prod (hcase [false]))).prod (hcase [true]))

end Cslib.Complexity.Independence
