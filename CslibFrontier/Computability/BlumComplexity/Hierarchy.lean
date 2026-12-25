/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BlumComplexity.Basic
import CslibFrontier.Computability.BlumComplexity.Cancellation

/-!
# Arbitrarily complex functions and the hierarchy of complexity classes

For every Blum complexity measure `Φ` and every computable bound `t`, there is a computable
`0`/`1`-valued function `f` such that every program `c` for `f` has cost `t n < Φ c n` for all
sufficiently large `n`. This is the standard measure-independent form of the theorem on
arbitrarily complex functions, in the axiomatic setting of Blum
[Blum, *A machine-independent theory of the complexity of recursive functions*][Blum1967]. The
result is commonly credited to Rabin (1960) and to Blum's paper. Neither attribution nor any
theorem locator has been checked against the original texts.

## Construction

The proof is a priority construction without the recursion theorem, uniform in a program `i` for
the bound `t`. Stages are pairs `y = ⟨n, k⟩`. A cancellation run
(`Cslib.BlumComplexity.Cancellation.canc`) calls the program numbered `j` *eligible* at stage `y`
when `i` has cost exactly `k` on `n` and `j` halts on `n` with cost at most the value of `i` on `n`.
By Blum's second axiom eligibility is decidable, even when `i` computes a partial function: the
value of `i` on `n` is only needed once `i` is known to halt. At each stage the least eligible
program not cancelled earlier is cancelled. On input `n`, the diagonal program computes the cost `k`
of `i` on `n`, and outputs `1 - φ_j n` if stage `⟨n, k⟩` cancels `j`, so that `φ_j` differs from `f`
at `n`, and `0` if it cancels nothing. A program for `f` is never cancelled, so it is eligible only
finitely often (`Cslib.BlumComplexity.Cancellation.eventually_not_eligible`).

## Strength

The lower bound `t n < Φ c n` holds almost everywhere, for every program `c` for `f`, which is the
almost-everywhere form of the source. It is strictly stronger than `f ∉ C_t`, which only says that
each program for `f` exceeds `t` infinitely often. The statement is not vacuous: `f` is computable,
so it has a program, and every program for `f` has its cost defined everywhere.

## Main results

* `Cslib.BlumComplexity.BlumMeasure.exists_computable_arbitrarilyComplex`: a program for an
  arbitrarily complex function is computable from a program for the bound.
* `Cslib.BlumComplexity.BlumMeasure.exists_arbitrarilyComplex`: arbitrarily complex `0`/`1`-valued
  functions.
* `Cslib.BlumComplexity.BlumMeasure.exists_not_mem_complexityClass`: every complexity class of a
  computable bound misses a computable `0`/`1`-valued function.
* `Cslib.BlumComplexity.BlumMeasure.not_forall_mem_complexityClass`: no complexity class of a
  computable bound contains every computable function.
* `Cslib.BlumComplexity.BlumMeasure.exists_complexityClass_ssubset`: every computable bound `t` is
  dominated by a computable bound `t'` with `C_t ⊂ C_{t'}`.

## References

* [M. Blum, *A machine-independent theory of the complexity of recursive functions*][Blum1967]
-/
public section

namespace Cslib.BlumComplexity.BlumMeasure

open Encodable Denumerable Filter Cancellation
open Nat.Partrec (Code)
open Cslib.ForMathlib.Nat.Partrec.Code (exists_computable_eval_eq)

variable (Φ : BlumMeasure)

namespace Hierarchy

/-- Eligibility at stage `y = ⟨n, k⟩` of the run for the program `i`: the cost of `i` on `n` is
`k`, and the program numbered `j` halts on `n` with cost at most the value of `i` on `n`. -/
private def Elig (i : Code) (j y : ℕ) : Prop :=
  y.unpair.2 ∈ Φ.cost i y.unpair.1 ∧
    ∃ b ∈ i.eval y.unpair.1, ∃ m ∈ Φ.cost (ofNat Code j) y.unpair.1, m ≤ b

private noncomputable def elig (i : Code) (j y : ℕ) : Bool :=
  @decide (Elig Φ i j y) (Classical.dec _)

private theorem elig_eq_true {i : Code} {j y : ℕ} : elig Φ i j y = true ↔ Elig Φ i j y :=
  @decide_eq_true_iff _ (Classical.dec _)

/-- Eligibility is decidable, also when `i` is partial: once the cost of `i` on `n` is known to be
`k`, the program `i` halts on `n` and its value can be computed. -/
private theorem computable_elig : Computable fun p : Code × ℕ × ℕ => elig Φ p.1 p.2.1 p.2.2 := by
  have hn : Computable fun p : Code × ℕ × ℕ => p.2.2.unpair.1 :=
    Computable.fst.comp (Computable.unpair.comp (Computable.snd.comp Computable.snd))
  have hk : Computable fun p : Code × ℕ × ℕ => p.2.2.unpair.2 :=
    Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp Computable.snd))
  obtain ⟨d, hd, hdp⟩ := ComputablePred.computable_iff.1
    (Φ.computablePred_mem_cost_comp Computable.fst hn hk)
  obtain ⟨e, he, hep⟩ := ComputablePred.computable_iff.1 Φ.computablePred_cost_le
  have hj : Computable fun p : Code × ℕ × ℕ => ofNat Code p.2.1 :=
    (Computable.ofNat Code).comp (Computable.fst.comp Computable.snd)
  refine (Partrec.cond hd (Partrec.map (Code.eval_part.comp Computable.fst hn)
    (he.comp (((hj.pair hn).comp Computable.fst).pair Computable.snd)).to₂)
    (Partrec.const' (Part.some false))).of_eq_tot fun p => ?_
  have hd' : p.2.2.unpair.2 ∈ Φ.cost p.1 p.2.2.unpair.1 ↔ d p = true := (congrFun hdp p).to_iff
  have he' (b : ℕ) : (∃ m ∈ Φ.cost (ofNat Code p.2.1) p.2.2.unpair.1, m ≤ b) ↔
      e ((ofNat Code p.2.1, p.2.2.unpair.1), b) = true :=
    (congrFun hep ((ofNat Code p.2.1, p.2.2.unpair.1), b)).to_iff
  cases hdc : d p with
  | false =>
    have : elig Φ p.1 p.2.1 p.2.2 = false :=
      Bool.eq_false_iff.2 fun h => by simp [hd'.1 ((elig_eq_true Φ).1 h).1] at hdc
    simp [this]
  | true =>
    obtain ⟨b, hb⟩ := Part.dom_iff_mem.1
      ((Φ.dom_cost_iff _ _).1 (Part.dom_iff_mem.2 ⟨_, hd'.2 hdc⟩))
    refine (Part.mem_map_iff _).2 ⟨b, hb, Bool.eq_iff_iff.2 ?_⟩
    rw [← he', elig_eq_true]
    exact ⟨fun h => ⟨hd'.2 hdc, b, hb, h⟩, fun ⟨_, b', hb', h⟩ => Part.mem_unique hb' hb ▸ h⟩

/-- The run for the program `i`, as a function of the stage. -/
private noncomputable def run (i : Code) (y : ℕ) : Option ℕ :=
  canc (elig Φ i) (fun _ => false) 0 y

private theorem computable_run : Computable₂ (run Φ) := by
  have hE := (computable_elig Φ).comp
    ((Computable.fst.comp (Computable.fst (α := Code × ℕ) (β := ℕ × ℕ))).pair Computable.snd)
  exact computable_canc (α := Code × ℕ) (E := fun a => elig Φ a.1) (ov := fun _ _ => false) hE
    (Computable.const false).to₂ (Computable.const 0) Computable.snd

/-- The output at stage `y`: `1 - w` if the run cancels a program with output `w` on `n`, and `0`
if it cancels nothing. -/
private noncomputable def out (i : Code) (n y : ℕ) : Part ℕ :=
  ((((run Φ i y).map (ofNat Code)).getD Code.zero).eval n).map fun w =>
    ((run Φ i y).map fun _ => 1 - w).getD 0

/-- The diagonal function of the program `i`, as a partial function. On `n` it computes the cost
`k` of `i` and answers according to stage `⟨n, k⟩`. -/
private noncomputable def diag (i : Code) (n : ℕ) : Part ℕ :=
  (Φ.cost i n).bind fun k => out Φ i n (Nat.pair n k)

private theorem partrec_diag : Partrec₂ (diag Φ) := by
  have hrun : Computable fun p : (Code × ℕ) × ℕ => run Φ p.1.1 (Nat.pair p.1.2 p.2) :=
    (computable_run Φ).comp (Computable.fst.comp Computable.fst)
      (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  have hsel : Partrec fun p : (Code × ℕ) × ℕ =>
      (((run Φ p.1.1 (Nat.pair p.1.2 p.2)).map (ofNat Code)).getD Code.zero).eval p.1.2 :=
    Code.eval_part.comp (Computable.option_getD (Computable.option_map hrun
      ((Computable.ofNat Code).comp Computable.snd).to₂) (Computable.const Code.zero))
      (Computable.snd.comp Computable.fst)
  exact Partrec.bind Φ.partrec_cost (Partrec.map hsel (Computable.option_getD
    (Computable.option_map (hrun.comp Computable.fst) (Primrec.nat_sub.to_comp.comp
      (Computable.const 1) (Computable.snd.comp Computable.fst)).to₂) (Computable.const 0)).to₂)

/-- Where `i` halts, the diagonal function has a value in `{0, 1}`, which differs from the output
of the program cancelled at the corresponding stage. -/
private theorem exists_mem_diag {i : Code} {n k : ℕ} (hk : k ∈ Φ.cost i n) :
    ∃ v ∈ diag Φ i n, v ≤ 1 ∧
      ∀ j, run Φ i (Nat.pair n k) = some j → v ∉ (ofNat Code j).eval n := by
  suffices h : ∃ v ∈ out Φ i n (Nat.pair n k), v ≤ 1 ∧
      ∀ j, run Φ i (Nat.pair n k) = some j → v ∉ (ofNat Code j).eval n from
    h.imp fun v hv => ⟨Part.mem_bind hk hv.1, hv.2⟩
  unfold out
  cases hc : run Φ i (Nat.pair n k) with
  | none => exact ⟨0, (Part.mem_map_iff _).2 ⟨0, Part.mem_some 0, rfl⟩, by simp⟩
  | some j =>
    obtain ⟨-, -, -, hE, -⟩ := canc_eq_some.1 hc
    obtain ⟨-, -, -, m, hm, -⟩ := (elig_eq_true Φ).1 hE
    rw [Nat.unpair_pair] at hm
    obtain ⟨w, hw⟩ := Part.dom_iff_mem.1 ((Φ.dom_cost_iff _ _).1 (Part.dom_iff_mem.2 ⟨m, hm⟩))
    refine ⟨1 - w, (Part.mem_map_iff _).2 ⟨w, hw, rfl⟩, Nat.sub_le 1 w, fun j' hj' hv => ?_⟩
    obtain rfl := Option.some_injective _ hj'
    have := Part.mem_unique hv hw
    omega

end Hierarchy

open Hierarchy

/-- **Uniform diagonalization.** There is a computable map `q` on programs such that `q i` halts
exactly where `i` does and, whenever `i` computes a total function `t`, the program `q i` computes
a function `f` with values in `{0, 1}` such that every program `c` for `f` has cost `t n < Φ c n`
for all sufficiently large `n`. -/
theorem exists_computable_arbitrarilyComplex :
    ∃ q : Code → Code, Computable q ∧ (∀ i n, ((q i).eval n).Dom ↔ (i.eval n).Dom) ∧
      ∀ (i : Code) (t : ℕ → ℕ), (∀ n, t n ∈ i.eval n) →
        ∃ f : ℕ → ℕ, (∀ n, f n ∈ (q i).eval n) ∧ (∀ n, f n ≤ 1) ∧
          ∀ c : Code, (∀ n, f n ∈ c.eval n) → ∀ᶠ n in atTop, ∀ m ∈ Φ.cost c n, t n < m := by
  obtain ⟨q, hqc, hq⟩ := exists_computable_eval_eq (partrec_diag Φ)
  refine ⟨q, hqc, fun i n => ?_, fun i t ht => ?_⟩
  · rw [hq, ← Φ.dom_cost_iff]
    refine ⟨fun h => h.1, fun h => ?_⟩
    obtain ⟨v, hv, -⟩ := exists_mem_diag Φ (Part.get_mem h)
    exact Part.dom_iff_mem.2 ⟨v, hv⟩
  choose k hk using fun n => Part.dom_iff_mem.1 (Φ.dom_cost_of_total ht n)
  choose f hf hf1 hne using fun n => exists_mem_diag Φ (hk n)
  refine ⟨f, fun n => hq i n ▸ hf n, hf1, fun c hc => ?_⟩
  -- A program for `f` is never cancelled: only the stages `⟨n, k n⟩` cancel anything.
  have hnc (y : ℕ) : run Φ i y ≠ some (encode c) := fun hy => by
    obtain ⟨-, -, -, hE, -⟩ := canc_eq_some.1 hy
    have hky := Part.mem_unique ((elig_eq_true Φ).1 hE).1 (hk y.unpair.1)
    refine hne y.unpair.1 (encode c) ?_ (by simpa using hc _)
    rw [← hky, Nat.pair_unpair, hy]
  have hlim : Tendsto (fun n => Nat.pair n (k n)) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.left_le_pair n (k n)) tendsto_id
  filter_upwards [hlim.eventually (eventually_not_eligible hnc)] with n hn m hm
  by_contra! hle
  refine Bool.false_ne_true (hn ▸ (elig_eq_true Φ).2 ?_)
  simpa [Elig, hk n] using ⟨t n, ht n, m, hm, hle⟩

/-- **Arbitrarily complex functions**, in Blum's axiomatic setting [Blum1967]. For every
computable bound `t` there is a computable function `f` with values in `{0, 1}` such that every
program `c` for `f` has cost `t n < Φ c n` for all sufficiently large `n`. The attribution (to
Rabin and to Blum's paper) is the customary one; no theorem locator has been verified. -/
theorem exists_arbitrarilyComplex {t : ℕ → ℕ} (ht : Computable t) :
    ∃ f : ℕ → ℕ, Computable f ∧ (∀ n, f n ≤ 1) ∧
      ∀ c : Code, (∀ n, f n ∈ c.eval n) → ∀ᶠ n in atTop, ∀ m ∈ Φ.cost c n, t n < m := by
  obtain ⟨q, -, -, hq⟩ := Φ.exists_computable_arbitrarilyComplex
  obtain ⟨i, hi⟩ := Code.exists_code.1 (Partrec.nat_iff.1 ht)
  obtain ⟨f, hf, h⟩ := hq i t fun n => hi ▸ Part.mem_some _
  exact ⟨f, (Code.eval_part.comp (Computable.const (q i)) Computable.id).of_eq_tot hf, h⟩

/-- For every computable bound `t`, some computable `0`/`1`-valued function lies outside
`C_t`. -/
theorem exists_not_mem_complexityClass {t : ℕ → ℕ} (ht : Computable t) :
    ∃ f : ℕ → ℕ, Computable f ∧ (∀ n, f n ≤ 1) ∧ f ∉ Φ.complexityClass t := by
  obtain ⟨f, hf, hf1, hc⟩ := Φ.exists_arbitrarilyComplex ht
  exact ⟨f, hf, hf1, notMem_complexityClass_of_forall_lt hc⟩

/-- No complexity class of a computable bound contains every computable function. -/
theorem not_forall_mem_complexityClass {t : ℕ → ℕ} (ht : Computable t) :
    ¬∀ f : ℕ → ℕ, Computable f → f ∈ Φ.complexityClass t := fun h => by
  obtain ⟨f, hf, -, hn⟩ := Φ.exists_not_mem_complexityClass ht
  exact hn (h f hf)

/-- **Hierarchy**: every computable bound `t` is dominated by a computable bound `t'` with
`C_t ⊂ C_{t'}`. The bound `t'` is obtained non-uniformly, from a program for the function of
`exists_arbitrarilyComplex`; no computable map from programs for `t` to programs for `t'` is
claimed. This corollary is derived here and is not attributed to a source. -/
theorem exists_complexityClass_ssubset {t : ℕ → ℕ} (ht : Computable t) :
    ∃ t' : ℕ → ℕ, Computable t' ∧ t ≤ t' ∧ Φ.complexityClass t ⊂ Φ.complexityClass t' := by
  obtain ⟨f, hf, -, hn⟩ := Φ.exists_not_mem_complexityClass ht
  obtain ⟨t₀, ht₀, hft₀⟩ := exists_computable_mem_complexityClass (Φ := Φ) hf
  refine ⟨fun n => max (t n) (t₀ n), Primrec.nat_max.to_comp.comp ht ht₀,
    fun n => le_max_left _ _, ?_⟩
  refine (Set.ssubset_iff_of_subset (complexityClass_mono
    (Eventually.of_forall fun n => le_max_left _ _))).2 ⟨f, ?_, hn⟩
  exact complexityClass_mono (Eventually.of_forall fun n => le_max_right _ _) hft₀

end Cslib.BlumComplexity.BlumMeasure
