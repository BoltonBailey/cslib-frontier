/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Randomized
public import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Computability.DecisionTree.Composition
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Simon's problem: the classical randomized lower bound

**Simon's problem** [Simon][Simon1997], in the decision form of [de Wolf, §3.1, §3.3.2][deWolf2019]:
the input is a function `f : {0,1}^n → {0,1}^n` with the promise that for some `s ∈ {0,1}^n`,
`f(a) = f(b)` exactly when `b ∈ {a, a ⊕ s}` (`Cslib.QueryComplexity.SimonPromise f s`); the task is
to decide whether `s ≠ 0`. With `s = 0` the promise says that `f` is injective
(`Cslib.QueryComplexity.simonPromise_zero_iff`), and the hidden string is unique
(`Cslib.QueryComplexity.SimonPromise.eq`).

**The model.** We work with bit queries: the input is the truth table `X : Fin N → Bool` of the
`N = n · 2^n` output bits of `f`, with the positions identified with the pairs `(a, j)` (input `a`,
output bit `j`) by an equivalence `E : Fin N ≃ ({0,1}^n) × Fin n`, and
`Cslib.QueryComplexity.simonFun E X` is the function with `f(a)_j = X(E⁻¹(a, j))` (de Wolf §3.1
views the problem in the same way, as a function of `n 2^n` binary variables). The matching quantum
upper bound, in the same bit-query model, is in
`CslibFrontier/Computability/QueryComplexity/Quantum/Simon.lean`. Both sides count bit queries, so
the comparison is like for like. Simulating a value query `f(a)` by `n` bit queries transfers the
lower bound below to value queries only up to that factor (`q_v ≥ 2^{n/2} / n`); the coupling
argument, which uses only that `q` queries touch at most `q` inputs `a`, would give `2^n ≤ q_v²`
directly, but that is not formalized here.

**The lower bound.** A randomized decision tree that decides whether `s ≠ 0` with error `ε` on every
promise input has depth `q` with `2 (2^n - 1) (1 - 2ε) ≤ (q² - q)(1 - ε)`
(`Cslib.QueryComplexity.simon_randomized_lower_bound`); at `ε = 1/3` this gives `2^n ≤ q²`
(`Cslib.QueryComplexity.simon_two_pow_le_depth_sq`), so `q ≥ 2^{n/2}`. In terms of the input
length `N = n 2^n` this is `q ≥ (N / n)^{1/2} = N^{1/2 - o(1)}`.

**Search versions.** The search problem of [de Wolf, §3.1][deWolf2019] promises `s ≠ 0` and asks
for `s`. A randomized decision tree that finds `s` with error `1/3` on every promise input with
`s ≠ 0`, with no requirement when `s = 0`, has depth `q` with `2^n ≤ (q + 2n)²`
(`Cslib.QueryComplexity.simon_search_ne_zero_two_pow_le_sq`): appending to every leaf `s'` the `2n`
bit queries of `f(0)` and `f(s')` and answering whether `s' ≠ 0` and `f(0) = f(s')` decides Simon's
problem with no larger error, since it answers `false` on every injective input. The variant that
also requires the output `0` on injective inputs (`s = 0`) has the cleaner bound `2^n ≤ q²`
(`Cslib.QueryComplexity.simon_search_two_pow_le_depth_sq`), by answering whether the output is
nonzero; as a requirement on more inputs, that is a weaker lower bound.

The proof is the birthday argument of de Wolf §3.3.2, arranged as a coupling. The hard inputs are
`f = π ∘ rep_s` for a permutation `π` of `{0,1}^n` and `rep_s(a)` the representative of the pair
`{a, a ⊕ s}` (`Cslib.QueryComplexity.simonHard`); for `s = 0` these are the injective inputs. Fix a
deterministic tree `t` of depth at most `q` and a nonzero `s`. If the set `A` of inputs `a` that `t`
queries on `π ∘ rep_s` contains no pair `{a, a ⊕ s}`, then the involution that swaps `a` and `a ⊕ s`
exactly when `A` meets `{a, a ⊕ s}` in an element other than the representative turns `π` into a
permutation `ρ` with `π ∘ rep_s = ρ` on `A`; so `t` behaves identically on both inputs, and this is
a bijection. Since `|A| ≤ q`, at most `(q² - q)/2` nonzero strings `s` have a pair in `A`. Summing
over `s` and `π`, a tree that answers `false` on `c₀` injective hard inputs answers `false`
(wrongly) on at least `(2^n - 1 - (q² - q)/2) c₀` hard inputs with nonzero hidden strings.
Averaging over the trees of the randomized tree, the answer `false` has probability at least
`1 - ε` on each injective input and at most `ε` on each input with a nonzero hidden string, which
gives the inequality.

## Main definitions

* `Cslib.QueryComplexity.simonFun`: the function `{0,1}^n → {0,1}^n` with a given truth table.
* `Cslib.QueryComplexity.SimonPromise`: Simon's promise with hidden string `s`.
* `Cslib.QueryComplexity.simonInput`: the truth table of a function.
* `Cslib.QueryComplexity.simonHard`: the hard inputs `π ∘ rep_s`.

## Main results

* `Cslib.QueryComplexity.simonPromise_zero_iff`: the promise with `s = 0` is injectivity.
* `Cslib.QueryComplexity.SimonPromise.eq`: the hidden string is unique.
* `Cslib.QueryComplexity.simonPromise_simonHard`: the hard inputs satisfy the promise.
* `Cslib.QueryComplexity.simon_randomized_lower_bound`:
  `2 (2^n - 1) (1 - 2ε) ≤ (q² - q)(1 - ε)`.
* `Cslib.QueryComplexity.simon_randomized_lower_bound_third`: `2^n - 1 ≤ q² - q` at `ε = 1/3`.
* `Cslib.QueryComplexity.simon_two_pow_le_depth_sq`: `2^n ≤ q²` at `ε = 1/3`, for `n ≥ 1`.
* `Cslib.QueryComplexity.simon_two_pow_le_randomizedComplexity_sq`: `2^n ≤ R_{1/3}(F)²` for every
  total function `F` that answers Simon's problem on the promise inputs.
* `Cslib.QueryComplexity.simon_search_ne_zero_two_pow_le_sq`: `2^n ≤ (q + 2n)²` for the search
  problem with `s ≠ 0` at `ε = 1/3`, for `n ≥ 1`.
* `Cslib.QueryComplexity.simon_search_two_pow_le_depth_sq`: `2^n ≤ q²` at `ε = 1/3` for the search
  variant that also requires the output `0` when `s = 0`, for `n ≥ 1`.

## References

* [D. R. Simon, *On the Power of Quantum Computation*][Simon1997]
* [R. de Wolf, *Quantum Computing: Lecture Notes*][deWolf2019], §3.1 and §3.3.2
-/

public section

namespace Cslib

open Finset

namespace QueryComplexity

variable {N n : ℕ}

/-- The Simon function whose truth table is `X`: `f(a)_j = X(E⁻¹(a, j))`. -/
@[expose] def simonFun (E : Fin N ≃ (Fin n → Bool) × Fin n) (X : Fin N → Bool)
    (a : Fin n → Bool) : Fin n → Bool := fun j => X (E.symm (a, j))

/-- Simon's promise with hidden string `s`: `f a = f b` exactly when `b ∈ {a, a + s}`, where `+`
is bitwise exclusive or. -/
@[expose] def SimonPromise (f : (Fin n → Bool) → Fin n → Bool) (s : Fin n → Bool) : Prop :=
  ∀ a b, f a = f b ↔ b = a ∨ b = a + s

/-- The truth table of `g`: position `i` holds the bit `g(a)_j` for `(a, j) = E i`. -/
def simonInput (E : Fin N ≃ (Fin n → Bool) × Fin n)
    (g : (Fin n → Bool) → Fin n → Bool) : Fin N → Bool := fun i => g (E i).1 (E i).2

@[simp] theorem simonInput_apply (E : Fin N ≃ (Fin n → Bool) × Fin n)
    (g : (Fin n → Bool) → Fin n → Bool) (i : Fin N) :
    simonInput E g i = g (E i).1 (E i).2 := by
  unfold simonInput
  rfl

@[simp] theorem simonFun_simonInput (E : Fin N ≃ (Fin n → Bool) × Fin n)
    (g : (Fin n → Bool) → Fin n → Bool) : simonFun E (simonInput E g) = g :=
  funext fun _ => funext fun _ => by simp [simonFun, simonInput]

/-- Simon's promise with hidden string `0` says that `f` is injective. -/
theorem simonPromise_zero_iff (f : (Fin n → Bool) → Fin n → Bool) :
    SimonPromise f 0 ↔ Function.Injective f := by
  simp only [SimonPromise, add_zero, or_self]
  exact ⟨fun h _ _ hab => ((h _ _).mp hab).symm, fun h _ _ => ⟨fun hab => (h hab).symm, (· ▸ rfl)⟩⟩

/-- The hidden string of Simon's promise is unique. -/
theorem SimonPromise.eq {f : (Fin n → Bool) → Fin n → Bool} {s s' : Fin n → Bool}
    (h : SimonPromise f s) (h' : SimonPromise f s') : s = s' := by
  rcases (h' 0 s).mp ((h 0 s).mpr (Or.inr (zero_add s).symm)) with rfl | hs
  · exact ((h 0 s').mp ((h' 0 s').mpr (Or.inr (zero_add s').symm))).elim Eq.symm
      fun hs => (hs.trans (add_zero 0)).symm
  · exact hs.trans (zero_add s')

/-- The representative of `{a, a + s}`: the one that comes first in a fixed order. -/
private noncomputable def simonRep (s a : Fin n → Bool) : Fin n → Bool :=
  if Fintype.equivFin _ a ≤ Fintype.equivFin _ (a + s) then a else a + s

private theorem simonRep_add (s a : Fin n → Bool) : simonRep s (a + s) = simonRep s a := by
  unfold simonRep
  rw [BitString.add_cancel_right]
  split_ifs <;> first | rfl | exact (Fintype.equivFin _).injective (by omega)

private theorem simonRep_mem (s a : Fin n → Bool) : simonRep s a = a ∨ simonRep s a = a + s :=
  ite_eq_or_eq _ _ _

/-- The hard input with permutation `π` and hidden string `s`: `f = π ∘ rep_s`. -/
noncomputable def simonHard (E : Fin N ≃ (Fin n → Bool) × Fin n) (π : Equiv.Perm (Fin n → Bool))
    (s : Fin n → Bool) : Fin N → Bool :=
  simonInput E fun a => π (simonRep s a)

theorem simonPromise_simonHard (E : Fin N ≃ (Fin n → Bool) × Fin n)
    (π : Equiv.Perm (Fin n → Bool)) (s : Fin n → Bool) :
    SimonPromise (simonFun E (simonHard E π s)) s := fun a b => by
  simp only [simonHard, simonFun_simonInput, EmbeddingLike.apply_eq_iff_eq]
  refine ⟨fun h => ?_, fun h => h.elim (· ▸ rfl) (· ▸ (simonRep_add s a).symm)⟩
  rcases simonRep_mem s a with ha | ha <;> rcases simonRep_mem s b with hb | hb <;> rw [ha, hb] at h
  · exact .inl h.symm
  · exact .inr (by rw [h, BitString.add_cancel_right])
  · exact .inr h.symm
  · exact .inl (add_right_cancel h).symm

/-- The inputs `a` of `f` some bit of whose value `f(a)` the tree queries on `X`. -/
private def queriedInputs (E : Fin N ≃ (Fin n → Bool) × Fin n) (t : DecisionTree (Fin N) Bool)
    (X : Fin N → Bool) : Finset (Fin n → Bool) :=
  (t.queries X).image fun i => (E i).1

/-- `A` contains no pair `{a, a + s}`. -/
private abbrev PairFree (s : Fin n → Bool) (A : Finset (Fin n → Bool)) : Prop :=
  ∀ a ∈ A, a + s ∉ A

open Classical in
/-- An involution of the inputs that agrees with `rep_s` on `A` when `A` is `s`-free. -/
private noncomputable def simonFixFun (s : Fin n → Bool) (A : Finset (Fin n → Bool))
    (x : Fin n → Bool) : Fin n → Bool :=
  if (x ∈ A ∧ simonRep s x ≠ x) ∨ (x + s ∈ A ∧ simonRep s (x + s) ≠ x + s) then x + s else x

private theorem simonFixFun_involutive (s : Fin n → Bool) (A : Finset (Fin n → Bool)) :
    Function.Involutive (simonFixFun s A) := fun x => by
  classical
  unfold simonFixFun
  split_ifs <;> simp_all [BitString.add_cancel_right]
  tauto

/-- The permutation `simonFixFun s A`. -/
private noncomputable def simonFix (s : Fin n → Bool) (A : Finset (Fin n → Bool)) :
    Equiv.Perm (Fin n → Bool) :=
  (simonFixFun_involutive s A).toPerm

private theorem simonFix_apply_of_mem {s : Fin n → Bool} {A : Finset (Fin n → Bool)}
    (hA : PairFree s A) {a : Fin n → Bool} (ha : a ∈ A) : simonFix s A a = simonRep s a := by
  classical
  change simonFixFun s A a = _
  unfold simonFixFun
  rcases simonRep_mem s a with h | h <;> rw [h]
  · exact ite_eq_right fun h' => h'.elim (·.2 rfl) fun h' => hA a ha h'.1
  · refine ite_eq_left (.inl ⟨ha, fun h' => hA a ha ?_⟩)
    simpa [add_left_cancel (h'.trans (add_zero a).symm)] using ha

variable (E : Fin N ≃ (Fin n → Bool) × Fin n) (t : DecisionTree (Fin N) Bool)

/-- **The coupling count**: as many permutations give output `b` with an `s`-free query set on the
hard inputs with hidden string `s` as on the injective inputs. -/
private theorem card_simonHard_eq (s : Fin n → Bool) (b : Bool) :
    #{π : Equiv.Perm (Fin n → Bool) | t.eval (simonHard E π s) = b ∧
      PairFree s (queriedInputs E t (simonHard E π s))} =
    #{ρ : Equiv.Perm (Fin n → Bool) | t.eval (simonHard E ρ 0) = b ∧
      PairFree s (queriedInputs E t (simonHard E ρ 0))} := by
  have heq {π₁ π₂ : Equiv.Perm (Fin n → Bool)} {s₁ s₂ : Fin n → Bool}
      (h : ∀ a ∈ queriedInputs E t (simonHard E π₁ s₁), π₂ (simonRep s₂ a) = π₁ (simonRep s₁ a)) :
      t.eval (simonHard E π₂ s₂) = t.eval (simonHard E π₁ s₁) ∧
        queriedInputs E t (simonHard E π₂ s₂) = queriedInputs E t (simonHard E π₁ s₁) :=
    have hag : ∀ i ∈ t.queries (simonHard E π₁ s₁), simonHard E π₂ s₂ i = simonHard E π₁ s₁ i :=
      fun i hi => by simp only [simonHard, simonInput_apply, h _ (mem_image_of_mem _ hi)]
    ⟨t.eval_eq_of_forall_mem_queries hag,
      congrArg (image fun i => (E i).1) (t.queries_eq_of_forall_mem_queries hag)⟩
  let fwd π := π * simonFix s (queriedInputs E t (simonHard E π s))
  let bwd ρ := ρ * simonFix s (queriedInputs E t (simonHard E ρ 0))
  have h0 (a : Fin n → Bool) : simonRep 0 a = a := by simp [simonRep]
  have hfix {π} (hA : PairFree s (queriedInputs E t (simonHard E π s))) :=
    heq (π₁ := π) (π₂ := fwd π) (s₁ := s) (s₂ := 0) fun a ha => by
      simp [fwd, h0, simonFix_apply_of_mem hA ha]
  have hunfix {ρ} (hA : PairFree s (queriedInputs E t (simonHard E ρ 0))) :=
    heq (π₁ := ρ) (π₂ := bwd ρ) (s₁ := 0) (s₂ := s) fun a ha => by
      simp only [bwd, h0, Equiv.Perm.mul_apply, ← simonFix_apply_of_mem hA ha]
      exact congrArg ρ (simonFixFun_involutive s _ a)
  have hsq A : simonFix s A * simonFix s A = 1 := Equiv.ext (simonFixFun_involutive s A)
  refine card_nbij' fwd bwd ?_ ?_ ?_ ?_ <;>
    intro x hx <;> simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx ⊢
  · rwa [(hfix hx.2).1, (hfix hx.2).2]
  · rwa [(hunfix hx.2).1, (hunfix hx.2).2]
  · simp only [bwd, (hfix hx.2).2, fwd, mul_assoc, hsq, mul_one]
  · simp only [fwd, (hunfix hx.2).2, bwd, mul_assoc, hsq, mul_one]

/-- **Few hidden strings collide**: at most `(|A|² - |A|) / 2` nonzero `s` have `a, a + s ∈ A`. -/
private theorem two_mul_card_not_pairFree_le (A : Finset (Fin n → Bool)) :
    2 * #{s ∈ univ.erase (0 : Fin n → Bool) | ¬PairFree s A} ≤ #A * #A - #A := by
  classical
  rw [← offDiag_card, card_eq_sum_card_fiberwise
    (f := fun p : (Fin n → Bool) × (Fin n → Bool) => p.1 + p.2) (t := univ) fun _ _ => mem_univ _]
  refine le_trans ?_ (sum_le_sum_of_subset (subset_univ {s ∈ univ.erase 0 | ¬PairFree s A}))
  rw [mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs0, a, ha, has⟩ : s ≠ 0 ∧ ∃ a ∈ A, a + s ∈ A := by simpa [PairFree] using hs
  have hne : a ≠ a + s := fun h => hs0 (by simpa using congrArg (a + ·) h.symm)
  refine (card_pair (a := (a, a + s)) (b := (a + s, a)) fun h =>
    hne (Prod.ext_iff.mp h).1).symm.trans_le (card_le_card fun p hp => ?_)
  simp only [mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl
  · simp [ha, has, hs0]
  · simp [ha, has, hs0, add_right_comm a s a]

/-- **The per-tree inequality**: a tree of depth at most `q` that answers `false` on `c₀` injective
hard inputs answers `false` (wrongly) on at least `(2^n - 1 - (q² - q)/2) c₀` hard inputs with
nonzero hidden strings. -/
private theorem card_simonHard_le {q : ℕ} (ht : t.depth ≤ q) :
    2 * (2 ^ n - 1) * #{ρ : Equiv.Perm (Fin n → Bool) | t.eval (simonHard E ρ 0) = false} ≤
      2 * ∑ s ∈ univ.erase (0 : Fin n → Bool),
          #{π : Equiv.Perm (Fin n → Bool) | t.eval (simonHard E π s) = false} +
        (q * q - q) * #{ρ : Equiv.Perm (Fin n → Bool) | t.eval (simonHard E ρ 0) = false} := by
  classical
  set S := univ.erase (0 : Fin n → Bool)
  set T0 : Finset (Equiv.Perm (Fin n → Bool)) :=
    univ.filter fun ρ => t.eval (simonHard E ρ 0) = false
  let A (ρ : Equiv.Perm (Fin n → Bool)) := queriedInputs E t (simonHard E ρ 0)
  have h1 : ∑ ρ ∈ T0, #{s ∈ S | PairFree s (A ρ)} ≤
      ∑ s ∈ S, #{π : Equiv.Perm (Fin n → Bool) | t.eval (simonHard E π s) = false} := by
    rw [← show ∑ s ∈ S, #{ρ ∈ univ | t.eval (simonHard E ρ 0) = false ∧ PairFree s (A ρ)} =
        ∑ ρ ∈ T0, #{s ∈ S | PairFree s (A ρ)} by
      simpa only [T0, bipartiteAbove, bipartiteBelow, filter_filter, and_comm] using
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := T0)
          (fun s ρ => PairFree s (A ρ))]
    exact sum_le_sum fun s _ => (card_simonHard_eq E t s false).symm ▸
      card_le_card (monotone_filter_right _ fun _ _ h => h.1)
  calc 2 * (2 ^ n - 1) * #T0 = ∑ _ρ ∈ T0, 2 * (2 ^ n - 1) := by
        rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ ρ ∈ T0, (2 * #{s ∈ S | PairFree s (A ρ)} + (q * q - q)) := sum_le_sum fun ρ _ => by
        have hsplit := card_filter_add_card_filter_not (s := S) (PairFree · (A ρ))
        have hA : #(A ρ) ≤ q := card_image_le.trans ((t.card_queries_le_depth _).trans ht)
        have hbad : 2 * #{s ∈ S | ¬PairFree s (A ρ)} ≤ q * q - q :=
          (two_mul_card_not_pairFree_le (A ρ)).trans <| by
            rw [← Nat.mul_sub_one, ← Nat.mul_sub_one]
            gcongr
        have hcard : #S = 2 ^ n - 1 := by simp [S]
        omega
    _ = 2 * (∑ ρ ∈ T0, #{s ∈ S | PairFree s (A ρ)}) + (q * q - q) * #T0 := by
        rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul, mul_comm (#T0)]
    _ ≤ _ := by gcongr

/-- The number of wrong answers (`false`) of `t` on the hard inputs with nonzero hidden strings. -/
private noncomputable def numFalse1 (t : DecisionTree (Fin N) Bool) : ℕ :=
  ∑ s ∈ univ.erase (0 : Fin n → Bool),
    #{π : Equiv.Perm (Fin n → Bool) | t.eval (simonHard E π s) = false}

/-- The number of `false` answers of `t` on the injective hard inputs; these answers are correct. -/
private noncomputable def numFalse0 (t : DecisionTree (Fin N) Bool) : ℕ :=
  #{ρ : Equiv.Perm (Fin n → Bool) | t.eval (simonHard E ρ 0) = false}

/-- **The classical randomized lower bound for Simon's problem**: a randomized decision tree that
decides whether the hidden string is nonzero with error `ε` on every promise input has depth `q`
with `2 (2^n - 1) (1 - 2ε) ≤ (q² - q)(1 - ε)`. -/
theorem simon_randomized_lower_bound (μ : RandomizedDecisionTree (Fin N) Bool)
    (F : (Fin N → Bool) → Bool) {ε : ℝ}
    (hF : ∀ X s, SimonPromise (simonFun E X) s → F X = decide (s ≠ 0))
    (hμ : ∀ X s, SimonPromise (simonFun E X) s → μ.errorProb F X ≤ ε) (hε : ε ≤ 1) :
    2 * (2 ^ n - 1) * (1 - 2 * ε) ≤ ((μ.depth * μ.depth - μ.depth : ℕ) : ℝ) * (1 - ε) := by
  classical
  set S := univ.erase (0 : Fin n → Bool)
  set K : ℝ := (Fintype.card (Equiv.Perm (Fin n → Bool)) : ℝ)
  set Q : ℝ := ((μ.depth * μ.depth - μ.depth : ℕ) : ℝ)
  set W0 : ℝ := ∑ t ∈ μ.weights.support, μ.weights t * (numFalse0 E t : ℝ)
  set W1 : ℝ := ∑ t ∈ μ.weights.support, μ.weights t * (numFalse1 E t : ℝ)
  have hM : ((2 ^ n - 1 : ℕ) : ℝ) = 2 ^ n - 1 := by simp [Nat.cast_sub Nat.one_le_two_pow]
  have hK : 0 < K := Nat.cast_pos.mpr Fintype.card_pos
  have hS1 : W1 ≤ (2 ^ n - 1) * K * ε :=
    calc W1 = ∑ s ∈ S, ∑ π : Equiv.Perm (Fin n → Bool), μ.errorProb F (simonHard E π s) := by
          simp only [W1, numFalse1, Nat.cast_sum, natCast_card_filter, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun s hs => sum_comm.trans <| sum_congr rfl fun π _ => by
            rw [RandomizedDecisionTree.errorProb_eq_sum, Finsupp.sum,
              hF _ s (simonPromise_simonHard E π s), decide_eq_true (mem_erase.mp hs).1]
            exact sum_congr rfl fun t _ => by cases t.eval (simonHard E π s) <;> simp
      _ ≤ ∑ _s ∈ S, ∑ _π : Equiv.Perm (Fin n → Bool), ε :=
          sum_le_sum fun s _ => sum_le_sum fun π _ => hμ _ _ (simonPromise_simonHard E π s)
      _ = (2 ^ n - 1) * K * ε := by
          simp only [sum_const, card_univ, nsmul_eq_mul, S, card_erase_of_mem (mem_univ _),
            Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hM, K]
          ring
  have hS0 : K * (1 - ε) ≤ W0 := by
    have hadd : (∑ ρ : Equiv.Perm (Fin n → Bool), μ.errorProb F (simonHard E ρ 0)) + W0 = K := by
      simp only [W0, numFalse0, natCast_card_filter, mul_sum,
        RandomizedDecisionTree.errorProb_eq_sum, Finsupp.sum]
      rw [sum_comm (s := μ.weights.support), ← sum_add_distrib]
      refine (sum_congr (g := fun _ => (1 : ℝ)) rfl fun ρ _ => ?_).trans (by simp [K])
      rw [hF _ 0 (simonPromise_simonHard E ρ 0), ← sum_add_distrib]
      exact (sum_congr (g := fun t => μ.weights t) rfl fun t _ => by
        cases t.eval (simonHard E ρ 0) <;> simp).trans μ.total
    have hle : ∑ ρ : Equiv.Perm (Fin n → Bool), μ.errorProb F (simonHard E ρ 0) ≤ K * ε :=
      (sum_le_sum fun ρ _ => hμ _ _ (simonPromise_simonHard E ρ 0)).trans_eq (by simp [K])
    linarith
  have hcomb : 2 * (2 ^ n - 1) * W0 ≤ 2 * W1 + Q * W0 := by
    simp only [W0, W1, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun t ht => ?_
    have hpt : 2 * (2 ^ n - 1) * (numFalse0 E t : ℝ) ≤
        2 * (numFalse1 E t : ℝ) + Q * (numFalse0 E t : ℝ) := by
      rw [← hM, numFalse0, numFalse1]
      dsimp only [Q]
      exact_mod_cast card_simonHard_le E t (RandomizedDecisionTree.depth_le_depth ht)
    linarith [mul_le_mul_of_nonneg_left hpt (μ.weights_nonneg t)]
  have hε0 : 0 ≤ ε :=
    RandomizedDecisionTree.errorProb_nonneg.trans (hμ _ _ (simonPromise_simonHard E 1 0))
  have hM0 : (0 : ℝ) ≤ 2 ^ n - 1 := sub_nonneg.2 (one_le_pow₀ (by norm_num))
  rcases le_or_gt (2 * (2 ^ n - 1)) Q with hsign | hsign <;> nlinarith

/-- **The classical lower bound at error `1/3`**: `2^n - 1 ≤ q² - q`. -/
theorem simon_randomized_lower_bound_third (μ : RandomizedDecisionTree (Fin N) Bool)
    (F : (Fin N → Bool) → Bool)
    (hF : ∀ X s, SimonPromise (simonFun E X) s → F X = decide (s ≠ 0))
    (hμ : ∀ X s, SimonPromise (simonFun E X) s → μ.errorProb F X ≤ 1 / 3) :
    2 ^ n - 1 ≤ μ.depth * μ.depth - μ.depth := by
  have h := simon_randomized_lower_bound E μ F hF hμ (by norm_num)
  suffices ((2 ^ n - 1 : ℕ) : ℝ) ≤ ((μ.depth * μ.depth - μ.depth : ℕ) : ℝ) from mod_cast this
  simp only [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  linarith

/-- **Exponential classical lower bound**: for `n ≥ 1`, a randomized decision tree that decides
Simon's problem with error `1/3` has depth `q` with `2^n ≤ q²`, so `q ≥ 2^{n/2}`. -/
theorem simon_two_pow_le_depth_sq (μ : RandomizedDecisionTree (Fin N) Bool)
    (F : (Fin N → Bool) → Bool)
    (hF : ∀ X s, SimonPromise (simonFun E X) s → F X = decide (s ≠ 0))
    (hμ : ∀ X s, SimonPromise (simonFun E X) s → μ.errorProb F X ≤ 1 / 3) (hn : 1 ≤ n) :
    2 ^ n ≤ μ.depth ^ 2 := by
  have h := simon_randomized_lower_bound_third E μ F hF hμ
  have h2 : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hle := Nat.le_mul_self μ.depth
  rw [sq]
  rcases eq_or_ne μ.depth 0 with hd | hd <;> simp_all <;> omega

/-- **Exponential classical lower bound, as a randomized query complexity**: for `n ≥ 1` and every
total function `F` that answers Simon's problem on the promise inputs, `2^n ≤ R_{1/3}(F)²`. -/
theorem simon_two_pow_le_randomizedComplexity_sq (F : (Fin N → Bool) → Bool)
    (hF : ∀ X s, SimonPromise (simonFun E X) s → F X = decide (s ≠ 0)) (hn : 1 ≤ n) :
    2 ^ n ≤ randomizedComplexity (1 / 3) F ^ 2 := by
  obtain ⟨μ, hμ, hd⟩ := exists_computes_depth_eq_randomizedComplexity (ε := 1 / 3) F
  exact hd ▸ simon_two_pow_le_depth_sq E μ F hF (fun X _ _ => hμ X) hn

/-- **Exponential classical lower bound for the search variant including `s = 0`**: for `n ≥ 1`,
a randomized decision tree that finds the hidden string with error `1/3` on every promise input,
including the injective inputs, where it must output `0` (as the restriction to the promise inputs
of a total function `S`), has depth `q` with `2^n ≤ q²`. Answering whether its output is nonzero
decides Simon's problem with no further queries and no larger error
(`Cslib.RandomizedDecisionTree.errorProb_mapOutput_le`). This does not cover trees that only find
nonzero hidden strings, as in the search problem of [de Wolf, §3.1][deWolf2019]; for those see
`Cslib.QueryComplexity.simon_search_ne_zero_two_pow_le_sq`. -/
theorem simon_search_two_pow_le_depth_sq (μ : RandomizedDecisionTree (Fin N) (Fin n → Bool))
    (S : (Fin N → Bool) → Fin n → Bool)
    (hS : ∀ X s, SimonPromise (simonFun E X) s → S X = s)
    (hμ : ∀ X s, SimonPromise (simonFun E X) s → μ.errorProb S X ≤ 1 / 3) (hn : 1 ≤ n) :
    2 ^ n ≤ μ.depth ^ 2 := by
  let g := fun s : Fin n → Bool => decide (s ≠ 0)
  exact (simon_two_pow_le_depth_sq E (μ.mapOutput g) (g ∘ S) (fun X s hX => congrArg g (hS X s hX))
    (fun X s hX => (μ.errorProb_mapOutput_le g S X).trans (hμ X s hX)) hn).trans
    (Nat.pow_le_pow_left (μ.depth_mapOutput_le g) 2)

/-- The tree that reads `f(0)` and `f(s')` (`2n` bit queries) and answers whether `s' ≠ 0` and
`f(0) = f(s')`: on a promise input it answers `true` exactly when `s'` is the nonzero hidden
string. -/
private def simonCheck (E : Fin N ≃ (Fin n → Bool) × Fin n) (s' : Fin n → Bool) :
    DecisionTree (Fin N) Bool :=
  DecisionTree.queryAll (fun b => decide (s' ≠ 0 ∧ simonFun E b 0 = simonFun E b s'))
    (List.ofFn (fun j => E.symm (0, j)) ++ List.ofFn (fun j => E.symm (s', j))) fun _ => false

/-- **Exponential classical lower bound for the search problem with a nonzero hidden string**, as
stated by [de Wolf, §3.1][deWolf2019]: for `n ≥ 1`, a randomized decision tree that finds the
hidden string with error `1/3` on every promise input with `s ≠ 0` (as the restriction of a total
function `S`) has depth `q` with `2^n ≤ (q + 2n)²`, so `q ≥ 2^{n/2} - 2n`. Nothing is required on
the inputs with `s = 0`. The proof appends to every leaf `s'` the `2n` bit queries of `f(0)` and
`f(s')` and answers whether `s' ≠ 0` and `f(0) = f(s')`
(`Cslib.RandomizedDecisionTree.mapTree`); this answers `false` on every injective input and is
correct whenever the output `s'` is, so it decides Simon's problem with error `1/3`. -/
theorem simon_search_ne_zero_two_pow_le_sq (μ : RandomizedDecisionTree (Fin N) (Fin n → Bool))
    (S : (Fin N → Bool) → Fin n → Bool)
    (hS : ∀ X s, SimonPromise (simonFun E X) s → s ≠ 0 → S X = s)
    (hμ : ∀ X s, SimonPromise (simonFun E X) s → s ≠ 0 → μ.errorProb S X ≤ 1 / 3)
    (hn : 1 ≤ n) : 2 ^ n ≤ (μ.depth + 2 * n) ^ 2 := by
  classical
  let φ := fun t : DecisionTree (Fin N) (Fin n → Bool) => t.bind (simonCheck E)
  have heval (t : DecisionTree (Fin N) (Fin n → Bool)) (X : Fin N → Bool) :
      (φ t).eval X = decide (t.eval X ≠ 0 ∧ simonFun E X 0 = simonFun E X (t.eval X)) := by
    rw [DecisionTree.eval_bind, simonCheck, DecisionTree.eval_queryAll]
    congr 3 <;> funext j <;> simp [simonFun]
  have hzero (X : Fin N → Bool) (hX : SimonPromise (simonFun E X) 0) (y : Fin n → Bool) :
      decide (y ≠ 0 ∧ simonFun E X 0 = simonFun E X y) = false :=
    decide_eq_false fun ⟨hy, he⟩ => hy ((simonPromise_zero_iff _).mp hX he).symm
  let F (X : Fin N → Bool) : Bool := decide (S X ≠ 0 ∧ simonFun E X 0 = simonFun E X (S X))
  have hF : ∀ X s, SimonPromise (simonFun E X) s → F X = decide (s ≠ 0) := fun X s hX => by
    rcases eq_or_ne s 0 with rfl | hs
    · simpa [F] using hzero X hX (S X)
    · simp [F, hS X s hX hs, hs, (hX 0 s).mpr (.inr (zero_add s).symm)]
  refine (simon_two_pow_le_depth_sq E (RandomizedDecisionTree.mapTree φ μ) F hF (fun X s hX => ?_)
    hn).trans <| Nat.pow_le_pow_left
      (RandomizedDecisionTree.depth_mapTree_le φ μ fun t => DecisionTree.depth_bind_le t _ fun _ =>
        (DecisionTree.depth_queryAll_le _ _ _).trans_eq (by simp [two_mul])) 2
  rcases eq_or_ne s 0 with rfl | hs
  · exact (RandomizedDecisionTree.errorProb_mapTree_eq_zero φ μ F X fun t => by
      simp [heval, hzero X hX (t.eval X), hF X 0 hX]).trans_le (by norm_num)
  · exact (RandomizedDecisionTree.errorProb_mapTree_le φ μ S F X fun t ht => by
      rw [heval, ht]).trans (hμ X s hX hs)

end QueryComplexity

end Cslib
