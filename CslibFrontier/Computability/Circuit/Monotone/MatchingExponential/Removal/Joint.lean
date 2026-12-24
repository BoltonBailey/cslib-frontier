/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Uladzislau Artsemyeu
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.FDivergence.Basic
public import CslibFrontier.Probability.Product
public import CslibFrontier.Probability.PMF.RealExpect
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
import CslibFrontier.Probability.Divergence.Finite
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Two-step experiments and bounded divergences

The divergence `D[μ, ν]` of finite distributions is the library's Kullback–Leibler divergence
`klDiv μ.toMeasure ν.toMeasure`, written `efDiv klFun ⊤ μ ν` so that it needs no measurable
structure (`Cslib.Probability.PMF.klDiv_toMeasure_eq_efDiv`), and read as a real number. On a
finite type that number is the divergence exactly when the support of `μ` lies in that of `ν`.
`KLAtMost` and the contraction bounds are therefore stated on finite types and carry that
inclusion. On an infinite type the divergence can be infinite although the supports agree, and
its real value is then `0`. A pair drawn in two steps is `joint μ C`, and its reverse kernel comes
from `Cslib.Probability.PMF.conditionalSnd`.

## References

* [Anthropic, *crypto-notes*, note 000153][AnthropicCryptoNotes2026MonotoneMatching]
-/

@[expose] public noncomputable section

namespace Cslib.CryptoNotes

namespace MonotoneMatching.Removal

open Cslib.Probability InformationTheory

/-- The Kullback–Leibler divergence of `μ` from `ν`, in nats, as a real number. -/
scoped notation "D[" μ ", " ν "]" =>
  ENNReal.toReal (Cslib.Probability.PMF.efDiv InformationTheory.klFun ⊤ μ ν)

variable {α β : Type}

theorem support_map_mono {μ ν : PMF α} (h : μ.support ⊆ ν.support) (f : α → β) :
    (μ.map f).support ⊆ (ν.map f).support := fun b hb => by
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨a, h ha, rfl⟩

theorem support_bind_mono {μ ν : PMF α} (h : μ.support ⊆ ν.support) {f g : α → PMF β}
    (h' : ∀ a ∈ μ.support, (f a).support ⊆ (g a).support) :
    (μ.bind f).support ⊆ (ν.bind g).support := fun b hb => by
  obtain ⟨a, ha, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨a, h ha, h' a ha hb⟩

/-- On a finite type, `D(μ ‖ ν)` is finite, because the support of `μ` lies in that of `ν`, and it
is at most `c` nats. -/
-- The finite type makes the real value `D[μ, ν]` the divergence; on an infinite type the divergence
-- can be infinite although the supports are nested, and its real value is then `0`.
@[nolint unusedArguments]
def KLAtMost [Finite α] (μ ν : PMF α) (c : ℝ) : Prop := μ.support ⊆ ν.support ∧ D[μ, ν] ≤ c

namespace KLAtMost

variable {μ ν : PMF α} {c d : ℝ}

theorem refl [Finite α] (μ : PMF α) : KLAtMost μ μ 0 :=
  ⟨subset_rfl, by simp [PMF.efDiv_self klFun_one]⟩

theorem mono [Finite α] (h : KLAtMost μ ν c) (le : c ≤ d) : KLAtMost μ ν d := ⟨h.1, h.2.trans le⟩

theorem map [Finite α] [Finite β] (h : KLAtMost μ ν c) (f : α → β) :
    KLAtMost (μ.map f) (ν.map f) c :=
  ⟨support_map_mono h.1 f, (PMF.toReal_efDiv_klFun_map_le h.1 f).trans h.2⟩

/-- The chain rule followed by data processing. -/
theorem bind [Fintype α] [Finite β] (h : KLAtMost μ ν c) {f g : α → PMF β} {e : α → ℝ}
    (h' : ∀ a ∈ μ.support, KLAtMost (f a) (g a) (e a)) :
    KLAtMost (μ.bind f) (ν.bind g) (c + PMF.expect μ e) := by
  refine ⟨support_bind_mono h.1 fun a ha => (h' a ha).1, ?_⟩
  have sub : (μ.bind fun a => (f a).map (a, ·)).support ⊆
      (ν.bind fun a => (g a).map (a, ·)).support :=
    support_bind_mono h.1 fun a ha => support_map_mono (h' a ha).1 _
  rw [← PMF.map_snd_bind_pair μ f, ← PMF.map_snd_bind_pair ν g]
  refine (PMF.toReal_efDiv_klFun_map_le sub Prod.snd).trans ?_
  rw [PMF.toReal_efDiv_klFun_bind_pair h.1 fun a ha => (h' a ha).1]
  exact add_le_add h.2 (PMF.sum_toReal_mul_mono_support μ fun a ha => (h' a ha).2)

/-- Independent pairs add their divergences. -/
theorem prod [Finite α] [Finite β] (h : KLAtMost μ ν c) {μ' ν' : PMF β}
    (h' : KLAtMost μ' ν' d) :
    KLAtMost (μ.bind fun a => μ'.map (a, ·)) (ν.bind fun a => ν'.map (a, ·)) (c + d) := by
  have := Fintype.ofFinite α
  refine ⟨support_bind_mono h.1 fun a _ => support_map_mono h'.1 _, ?_⟩
  rw [PMF.toReal_efDiv_klFun_bind_pair h.1 fun _ _ => h'.1, PMF.expect_const]
  exact add_le_add h.2 h'.2

end KLAtMost

variable {X Y : Type} {μ μ' : PMF Y} {C C' : Y → PMF X} {D : X → PMF Y}

/-- The law of `(y, x)`, where `y` is drawn from `μ` and then `x` from `C y`. -/
def joint (μ : PMF Y) (C : Y → PMF X) : PMF (Y × X) := μ.bind fun y => (C y).map (y, ·)

theorem joint_apply (μ : PMF Y) (C : Y → PMF X) (y : Y) (x : X) :
    joint μ C (y, x) = μ y * C y x :=
  PMF.bind_map_prodMk_apply μ C (y, x)

theorem mem_support_joint {y : Y} {x : X} :
    (y, x) ∈ (joint μ C).support ↔ y ∈ μ.support ∧ x ∈ (C y).support := by
  simp only [PMF.mem_support_iff, joint_apply, ne_eq, mul_eq_zero, not_or]

theorem joint_map_fst (μ : PMF Y) (C : Y → PMF X) : (joint μ C).map Prod.fst = μ :=
  PMF.map_fst_bind_pair μ C

theorem joint_map_snd (μ : PMF Y) (C : Y → PMF X) : (joint μ C).map Prod.snd = μ.bind C :=
  PMF.map_snd_bind_pair μ C

theorem support_joint_subset (h : (joint μ' C').support ⊆ (joint μ C).support) :
    μ'.support ⊆ μ.support ∧ ∀ y ∈ μ'.support, (C' y).support ⊆ (C y).support := by
  refine ⟨fun y hy => ?_,
    fun y hy x hx => (mem_support_joint.1 (h (mem_support_joint.2 ⟨hy, hx⟩))).2⟩
  obtain ⟨x, hx⟩ := (C' y).support_nonempty
  exact (mem_support_joint.1 (h (mem_support_joint.2 ⟨hy, hx⟩))).1

/-- The chain rule for relative entropy. -/
theorem klDiv_joint [Fintype Y] [Finite X] (h : (joint μ' C').support ⊆ (joint μ C).support) :
    D[joint μ' C', joint μ C] = D[μ', μ] + PMF.expect μ' fun y => D[C' y, C y] :=
  PMF.toReal_efDiv_klFun_bind_pair (support_joint_subset h).1 (support_joint_subset h).2

/-- `D x` is the law of `y` given `x`: the same pair is obtained by drawing `x` first, and then `y`
from `D x`. -/
def IsReverse (μ : PMF Y) (C : Y → PMF X) (D : X → PMF Y) : Prop :=
  joint (μ.bind C) D = (joint μ C).map Prod.swap

/-- The conditional law of `y` given `x` is a reverse kernel. -/
theorem exists_isReverse (μ : PMF Y) (C : Y → PMF X) : ∃ D, IsReverse μ C D := by
  refine ⟨PMF.conditionalSnd ((joint μ C).map Prod.swap), ?_⟩
  have := PMF.bind_conditionalSnd ((joint μ C).map Prod.swap)
  rw [PMF.map_comp, show Prod.fst ∘ Prod.swap = (Prod.snd : Y × X → X) from rfl, joint_map_snd]
    at this
  exact this

/-- A two-step experiment may be run backwards, through the reverse kernel. -/
theorem IsReverse.bind_eq {γ : Type} (h : IsReverse μ C D) (F : Y → X → PMF γ) :
    ((μ.bind C).bind fun x => (D x).bind fun y => F y x) = μ.bind fun y => (C y).bind fun x => F y x
    := by
  have := congrArg (fun R : PMF (X × Y) => R.bind fun e => F e.2 e.1) h
  simpa only [joint, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.map_bind,
    Prod.snd_swap, Prod.fst_swap] using this

theorem IsReverse.expect_eq [Fintype X] [Fintype Y] (h : IsReverse μ C D) (φ : Y → X → ℝ) :
    (PMF.expect (μ.bind C) fun x => PMF.expect (D x) fun y => φ y x) =
      PMF.expect μ fun y => PMF.expect (C y) fun x => φ y x := by
  simpa only [joint, PMF.expect, PMF.sum_bind_mul, PMF.sum_map_mul, Prod.snd_swap,
    Prod.fst_swap] using
    congrArg (fun R : PMF (X × Y) => PMF.expect R fun e => φ e.2 e.1) h

theorem IsReverse.mem_support (h : IsReverse μ C D) {x : X} {y : Y}
    (hx : x ∈ (μ.bind C).support) (hy : y ∈ (D x).support) : y ∈ μ.support := by
  have : (x, y) ∈ ((joint μ C).map Prod.swap).support := h ▸ mem_support_joint.2 ⟨hx, hy⟩
  obtain ⟨⟨y', x'⟩, mem, eq⟩ := (PMF.mem_support_map_iff _ _ _).1 this
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl⟩ := eq
  exact (mem_support_joint.1 mem).1

/-- Independent experiments are reversed one by one. -/
theorem IsReverse.pi {V : Type} [Fintype V] {X Y : V → Type} [∀ u, Finite (X u)]
    [∀ u, Finite (Y u)] {μ : ∀ u, PMF (Y u)} {C : ∀ u, Y u → PMF (X u)}
    {D : ∀ u, X u → PMF (Y u)} (h : ∀ u, IsReverse (μ u) (C u) (D u)) :
    IsReverse (PMF.pi μ) (fun y => PMF.pi fun u => C u (y u)) fun x =>
      PMF.pi fun u => D u (x u) := by
  have all := congrArg (fun R : ∀ u, PMF (X u × Y u) => (PMF.pi R).map fun e =>
    (fun u => (e u).1, fun u => (e u).2)) (funext h)
  simp only [joint, PMF.pi_bind_pair] at all
  rw [IsReverse]
  simp only [joint]
  rw [← PMF.pi_bind, all, PMF.pi_map, PMF.map_comp, ← PMF.pi_bind_pair, PMF.map_comp]
  rfl

end MonotoneMatching.Removal

end Cslib.CryptoNotes
