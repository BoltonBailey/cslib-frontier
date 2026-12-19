/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.Probabilistic.Oracle.CachedSampler
public import CslibFrontier.Crypto.Computational.Encryption.KEM
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Crypto.Game.CloseTo.RandomOracle
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Lazy Bit-String Random Oracles, Bit-String Sampling, and KEM Helpers

Protocol-agnostic lazy random-oracle, fixed-width `BitString` sampling/splitting, concrete KEM
`IND-CPA` advantage/challenge-encoding, and fixed-parameter `IsPPTOn`/`ComputableInPolyTime`
helpers shared across concrete ROM protocol security proofs.

## Main definitions

* `indCpaAdvantage`, `encKemChallenge`: concrete KEM `IND-CPA` distinguishing advantage (over
  `Cslib.Crypto.KEM.cpaExperiment`) and framed tuple encoding of `KEM.Challenge`.
* `sampleBits`: sample a uniform fixed-width `BitString m` from `m` fair coins.
* `roHandler`, `roDistHandler`: program- and distribution-level lazy `w`-bit random-oracle
  handlers backed by an association-list cache (`cachedSamplerOracle` / `memoize`).

## Main results

* `eval_sampleBits`, `map_ofList_uniformList`, `map_splitBits_uniformList`: exact uniformity of
  `sampleBits` and fixed-width prefix/pair projections of `BitString.uniformList w`.
* `eval_roHandler`, `runWith_roDistHandler_lookup_congr`: evaluation equivalence between `roHandler`
  and `roDistHandler`, and output-marginal invariance under `List.lookup`-equivalent caches.
* `coe_nat_div_eq_mul_inv`, `coe_nat_div_pow_eq_mul_inv`: `ℝ≥0` to `ℝ≥0∞` division coercions.
* `closeTo_drop_cache_entries`, `closeTo_drop_cache_entry`, `closeTo_drop_two_cache_entries`:
  `CloseTo` bounds for dropping secret-keyed initial entries from a lazy-RO cache against a
  `qMax`-query program.
* `ro_bind_check_le_with_init`, `ro_prefix_target_search_le`: forgery/postprocessing bound in the
  lazy ROM from secret-keyed initial entries, and `(qMax + 1) / 2 ^ m` prefix-target search bound.
* `computable_ofList`, `computable_bitString_add`, `computable_bitString_append`,
  `isPPTOn_sampleBits`, `isPPTOn_runState_roHandler`: fixed-parameter polynomial-time and
  `IsPPTOn` certificates for `BitString` operations, `sampleBits`, and `roHandler` execution.
-/

@[expose] public section

namespace Cslib.Crypto.ROBitString

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Section 1: Concrete KEM `IND-CPA` Advantage and Challenge Encoding -/

/-- Concrete KEM `IND-CPA` advantage reusing `Cslib.Crypto.KEM.cpaExperiment`. -/
noncomputable abbrev indCpaAdvantage {PK SK CT K : Type} (E : KEM PK SK CT K)
    (sampleKey : ProbComp K) (D : KEM.Challenge PK CT K → Experiment) : ℝ≥0 :=
  Experiment.advantage (E.cpaExperiment sampleKey D false) (E.cpaExperiment sampleKey D true)

section KemChallengeEncoding
variable {PK CT K : Type}

/-- Framed tuple encoding of `KEM.Challenge`. -/
enc_structure encKemChallenge (encPK : PK ↪ List Bool) (encCT : CT ↪ List Bool)
    (encK : K ↪ List Bool) : KEM.Challenge PK CT K where
  pk : encPK, ct : encCT, key : encK

end KemChallengeEncoding

/-! ### Section 2: Uniform `BitString` Sampling and Splitting -/

/-- Sample a uniform `m`-bit string `BitString m` using `m` independent fair coins. -/
noncomputable def sampleBits (m : ℕ) : ProbComp (BitString m) :=
  BitString.ofList m <$> BitString.sampleList m

/-- `sampleBits m` has the exact uniform distribution on `BitString m`. -/
@[simp] theorem eval_sampleBits (m : ℕ) :
    ProbComp.eval (sampleBits m) = PMF.uniformOfFintype (BitString m) := by
  simp only [sampleBits, ProbComp.eval_map, BitString.eval_sampleList, BitString.uniformList,
    PMF.map_comp]
  rw [show BitString.ofList m ∘ List.ofFn = id from funext BitString.ofList_ofFn, PMF.map_id]

/-- Projecting a uniform `w`-bit list to its first `m` bits (`m ≤ w`) gives `U(BitString m)`. -/
theorem map_ofList_uniformList {m w : ℕ} (hmw : m ≤ w) :
    (BitString.uniformList w).map (BitString.ofList m) = PMF.uniformOfFintype (BitString m) := by
  rw [show BitString.ofList m = BitString.ofList m ∘ List.take m from
      funext fun l => (BitString.ofList_take m l).symm,
    ← PMF.map_comp, BitString.uniformList_take hmw, BitString.uniformList, PMF.map_comp,
    show BitString.ofList m ∘ List.ofFn = id from funext BitString.ofList_ofFn, PMF.map_id]

/-- Projecting a uniform `w`-bit list to `(0..a)` and `(a..a+b)` (`a + b ≤ w`) yields independent
uniform `BitString a × BitString b`. -/
theorem map_splitBits_uniformList {a b w : ℕ} (habw : a + b ≤ w) :
    (BitString.uniformList w).map
        (fun raw => (BitString.ofList a raw, BitString.ofList b (raw.drop a))) =
      (PMF.uniformOfFintype (BitString a)).bind fun x =>
        (PMF.uniformOfFintype (BitString b)).map (x, ·) := by
  have htake : (fun raw : List Bool => (BitString.ofList a raw, BitString.ofList b (raw.drop a))) =
      (fun u : List Bool => (BitString.ofList a (u.take a), BitString.ofList b (u.drop a))) ∘
        List.take (a + b) := by
    funext raw
    ext i
    · simp only [Function.comp_apply, BitString.ofList, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt i.isLt,
        List.getElem?_take_of_lt (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b))]
    · simp only [Function.comp_apply, BitString.ofList, List.getD_eq_getElem?_getD,
        List.getElem?_drop, List.getElem?_take_of_lt (Nat.add_lt_add_left i.isLt a)]
  rw [htake, ← PMF.map_comp, BitString.uniformList_take habw]
  simp only [PMF.map, Function.comp_def]
  rw [BitString.uniformList_bind_split (next := fun u v =>
      PMF.pure (BitString.ofList a u, BitString.ofList b v))]
  simp only [BitString.uniformList, PMF.bind_map, Function.comp_def, BitString.ofList_ofFn]

/-! ### Section 3: Lazy Bit-String Random-Oracle Handlers and Cache-Drop Bounds -/

/-- Lazy random-oracle handler returning uniform `w`-bit replies memoized in a list cache. -/
noncomputable def roHandler (w : ℕ) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  cachedSamplerOracle (fun _ => true) (BitString.sampleList w) req.2

/-- Distribution-level counterpart of `roHandler w`. -/
noncomputable def roDistHandler (w : ℕ) (req : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) PMF (List Bool) :=
  memoize (fun _ => BitString.uniformList w) req.2

/-- Evaluating `roHandler w` gives `roDistHandler w`. -/
@[simp] theorem eval_roHandler (w : ℕ) (req : Unit × List Bool)
    (cache : List (List Bool × List Bool)) :
    ProbComp.eval (roHandler w req cache) = roDistHandler w req cache := by
  simp only [roHandler, roDistHandler, eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte,
    BitString.eval_sampleList]

private def cacheOfList (c : List (List Bool × List Bool)) :
    RandomOracle.Cache (fun _ : Unit × List Bool => List Bool) :=
  fun q => c.lookup q.2

private theorem runWith_roDistHandler_eq_answer (w : ℕ) {α : Type}
    (prog : FunctionOracleComp Unit α) (c : List (List Bool × List Bool)) :
    (ProbOracleComp.runWith (roDistHandler w) prog c).map Prod.fst =
      (ProbOracleComp.runWith
        (RandomOracle.answer fun _ : Unit × List Bool => BitString.uniformList w)
        prog (cacheOfList c)).map Prod.fst := by
  have hmap : (ProbOracleComp.runWith (roDistHandler w) prog c).map (Prod.map id cacheOfList) =
      ProbOracleComp.runWith
        (RandomOracle.answer fun _ : Unit × List Bool => BitString.uniformList w)
        prog (cacheOfList c) := by
    refine ProbOracleComp.runWith_map_state (roDistHandler w)
      (RandomOracle.answer fun _ : Unit × List Bool => BitString.uniformList w) cacheOfList
      (fun q cache => ?_) prog c
    dsimp only [roDistHandler]
    cases h : cache.lookup q.2 with
    | none =>
      rw [Cslib.memoize_of_none _ _ _ h, RandomOracle.answer_of_none _ (cacheOfList cache) q h]
      change ((BitString.uniformList w).map fun v => (v, (q.2, v) :: cache)).map _ = _
      rw [PMF.map_comp]
      congr 1
      funext v
      refine Prod.ext rfl (funext fun q' => ?_)
      by_cases hq : q' = q
      · subst hq
        simp [cacheOfList]
      · simp [cacheOfList, List.lookup_cons,
          beq_eq_false_iff_ne.mpr (fun h2 => hq (Prod.ext rfl h2)), Function.update_of_ne hq]
    | some v =>
      rw [Cslib.memoize_of_some _ _ _ _ h,
        RandomOracle.answer_of_some _ (cacheOfList cache) q v h]
      simp only [pure, PMF.pure_map]
  have hfst : Prod.fst ∘ Prod.map (@id α) cacheOfList = Prod.fst := rfl
  simpa only [PMF.map_comp, hfst] using congrArg (PMF.map Prod.fst) hmap

/-- Running `roDistHandler w` from two initial caches with identical `List.lookup` maps produces
the exact same output marginal. -/
theorem runWith_roDistHandler_lookup_congr (w : ℕ) {α : Type}
    (prog : FunctionOracleComp Unit α) {c₁ c₂ : List (List Bool × List Bool)}
    (h : ∀ x, c₁.lookup x = c₂.lookup x) :
    (ProbOracleComp.runWith (roDistHandler w) prog c₁).map Prod.fst =
      (ProbOracleComp.runWith (roDistHandler w) prog c₂).map Prod.fst := by
  rw [runWith_roDistHandler_eq_answer, runWith_roDistHandler_eq_answer,
    show cacheOfList c₁ = cacheOfList c₂ from funext fun q => h q.2]

/-- Coercion of `q / d` in `ℝ≥0` to `ℝ≥0∞` as `q * d⁻¹` for nonzero `d : ℕ`. -/
theorem coe_nat_div_eq_mul_inv {q d : ℕ} (hd : d ≠ 0) :
    (((q : ℝ≥0) / (d : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = (q : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ := by
  rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr hd), ENNReal.coe_natCast, ENNReal.coe_natCast,
    div_eq_mul_inv]

/-- Coercion of `q / 2 ^ k` in `ℝ≥0` to `ℝ≥0∞` as `q * (2 ^ k)⁻¹`. -/
theorem coe_nat_div_pow_eq_mul_inv (q k : ℕ) :
    (((q : ℝ≥0) / (2 ^ k : ℝ≥0) : ℝ≥0) : ℝ≥0∞) = (q : ℝ≥0∞) * (2 ^ k : ℝ≥0∞)⁻¹ := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    coe_nat_div_eq_mul_inv (q := q) (d := 2 ^ k) (pow_ne_zero k two_ne_zero)

/-- Dropping a secret-keyed batch `entries a` (`a ← U(α)`) prepended to `base` shifts any
`qMax`-query program's visible output by at most `qMax / |α|`, provided each key appears in
`entries a` for at most one `a : α`. -/
theorem closeTo_drop_cache_entries {α β : Type} [Fintype α] [Nonempty α] (w : ℕ)
    (entries : α → List (List Bool × List Bool))
    (hsub : ∀ k, {a : α | ∃ e ∈ entries a, e.1 = k}.Subsingleton)
    (base : List (List Bool × List Bool)) (prog : FunctionOracleComp Unit β)
    {qMax : ℕ} (hQ : prog.IsQueryBounded qMax) :
    CloseTo
      ((PMF.uniformOfFintype α).bind fun a =>
        (ProbOracleComp.runWith (roDistHandler w) prog (entries a ++ base)).map Prod.fst)
      ((ProbOracleComp.runWith (roDistHandler w) prog base).map Prod.fst)
      ((qMax : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) := by
  simp_rw [runWith_roDistHandler_eq_answer]
  refine RandomOracle.closeTo_runWith_answer_of_hit_le (fun _ => BitString.uniformList w)
    (PMF.uniformOfFintype α) (fun a => cacheOfList (entries a ++ base)) (cacheOfList base)
    (fun a => {q | ∃ e ∈ entries a, e.1 = q.2}) (Fintype.card α : ℝ≥0∞)⁻¹ ?_ ?_ prog hQ
  · intro a _ q hq
    have hnone : (entries a).lookup q.2 = none :=
      List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun h => hq ⟨e, he, h.symm⟩
    simp [cacheOfList, List.lookup_append, hnone]
  · intro q
    exact PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton (hsub q.2)

/-- Dropping one secret-keyed entry `(tgt a, v)` (`a ← U(α)`) from a lazy-RO cache shifts any
`qMax`-query program's visible output by at most `qMax / |α|`. -/
theorem closeTo_drop_cache_entry {α β : Type} [Fintype α] [Nonempty α] (w : ℕ)
    (tgt : α → List Bool) (hinj : Function.Injective tgt) (v : List Bool)
    (base : List (List Bool × List Bool)) (prog : FunctionOracleComp Unit β)
    {qMax : ℕ} (hQ : prog.IsQueryBounded qMax) :
    CloseTo
      ((PMF.uniformOfFintype α).bind fun a =>
        (ProbOracleComp.runWith (roDistHandler w) prog ((tgt a, v) :: base)).map Prod.fst)
      ((ProbOracleComp.runWith (roDistHandler w) prog base).map Prod.fst)
      ((qMax : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) :=
  closeTo_drop_cache_entries w (fun a => [(tgt a, v)])
    (fun _ a₁ ⟨_, h₁, e₁⟩ a₂ ⟨_, h₂, e₂⟩ => by
      simp only [List.mem_singleton] at h₁ h₂
      exact hinj ((h₁ ▸ e₁).trans (h₂ ▸ e₂).symm))
    base prog hQ

/-- Dropping two disjoint secret-keyed entries `[(k₁ a, v₁), (k₂ a, v₂)]` (`a ← U(α)`) prepended to
`base` shifts any `qMax`-query program's visible output by at most `qMax / |α|`. -/
theorem closeTo_drop_two_cache_entries {α β : Type} [Fintype α] [Nonempty α] (w : ℕ)
    (k₁ k₂ : α → List Bool) (h₁ : Function.Injective k₁) (h₂ : Function.Injective k₂)
    (hdisj : ∀ a₁ a₂, k₁ a₁ ≠ k₂ a₂) (v₁ v₂ : List Bool) (base : List (List Bool × List Bool))
    (prog : FunctionOracleComp Unit β) {qMax : ℕ} (hQ : prog.IsQueryBounded qMax) :
    CloseTo
      ((PMF.uniformOfFintype α).bind fun a =>
        (ProbOracleComp.runWith (roDistHandler w) prog
          ((k₁ a, v₁) :: (k₂ a, v₂) :: base)).map Prod.fst)
      ((ProbOracleComp.runWith (roDistHandler w) prog base).map Prod.fst)
      ((qMax : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹) :=
  closeTo_drop_cache_entries w (fun a => [(k₁ a, v₁), (k₂ a, v₂)])
    (fun _ a₁ ⟨_, hm₁, e₁⟩ a₂ ⟨_, hm₂, e₂⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
      rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
      · exact h₁ (e₁.trans e₂.symm)
      · exact (hdisj a₁ a₂ (e₁.trans e₂.symm)).elim
      · exact (hdisj a₂ a₁ (e₂.trans e₁.symm)).elim
      · exact h₂ (e₁.trans e₂.symm))
    base prog hQ

private theorem tsum_avg_bind_le {α ι : Type} (ν : PMF α) (d : PMF ι) (f : ι → α → ℝ≥0∞)
    {B : ℝ≥0∞} (hf : ∀ i, ∑' a, ν a * f i a ≤ B) :
    ∑' a, ν a * (∑' i, d i * f i a) ≤ B := by
  rw [show (∑' a, ν a * ∑' i, d i * f i a) = ∑' i, d i * ∑' a, ν a * f i a by
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _]
  exact PMF.tsum_mul_le_of_forall_le d hf

open Classical in
private noncomputable def roCheckVal {α β : Type} (w : ℕ)
    (init : α → List (List Bool × List Bool)) (check : α → β → List (List Bool × List Bool) → Game)
    (pred : List Bool → α → Prop) (prog : FunctionOracleComp Unit β)
    (pre : List (List Bool × List Bool)) (a : α) : ℝ≥0∞ :=
  if ∃ e ∈ pre, pred e.1 a then 0
  else ((ProbOracleComp.runWith (roDistHandler w) prog (pre ++ init a)).bind
    fun (y, c) => check a y c) true

open Classical in
private theorem ro_bind_check_step_le {α β : Type} (w : ℕ)
    (init : α → List (List Bool × List Bool)) (check : α → β → List (List Bool × List Bool) → Game)
    (pred : List Bool → α → Prop) (hinit : ∀ a, ∀ e ∈ init a, pred e.1 a)
    (cont : List Bool → FunctionOracleComp Unit β) (xq : List Bool)
    (pre : List (List Bool × List Bool)) (a : α) :
    roCheckVal w init check pred (OracleComp.query (.inr ((), xq)) >>= cont) pre a ≤
      (if pred xq a then (1 : ℝ≥0∞) else 0) +
        match pre.lookup xq with
        | some v => roCheckVal w init check pred (cont v) pre a
        | none => ∑' v, BitString.uniformList w v *
            roCheckVal w init check pred (cont v) ((xq, v) :: pre) a := by
  dsimp only [roCheckVal]
  by_cases hpre : ∃ e ∈ pre, pred e.1 a
  · simp [hpre]
  · by_cases hhit : pred xq a
    · simp only [hpre, hhit, ↓reduceIte]
      exact (PMF.coe_le_one _ _).trans le_self_add
    · simp only [hpre, hhit, ↓reduceIte, zero_add]
      have hlki : (init a).lookup xq = none :=
        List.lookup_eq_none_iff.2 fun e he => bne_iff_ne.2 fun h => hhit (h ▸ hinit a e he)
      have hlk : (pre ++ init a).lookup xq = pre.lookup xq := by
        rw [List.lookup_append, hlki, Option.or_none]
      change ((ProbOracleComp.runWith (roDistHandler w) (ProbOracleComp.query ((), xq) >>= cont)
        (pre ++ init a)).bind fun (y, c) => check a y c) true ≤ _
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind,
        roDistHandler]
      cases hl : pre.lookup xq with
      | some v =>
        rw [Cslib.memoize_of_some _ _ _ v (hlk.trans hl)]
        simp only [pmf_norm, le_rfl]
      | none =>
        rw [Cslib.memoize_of_none _ _ _ (hlk.trans hl)]
        simp only [pmf_norm, PMF.bind_apply]
        exact tsum_le_tsum fun v => by
          have hcons : ¬ ∃ e ∈ (xq, v) :: pre, pred e.1 a := by simp [hhit, hpre]
          simp only [hcons, ↓reduceIte, List.cons_append, le_rfl]

open Classical in
private theorem ro_bind_check_le_with_init_aux {α β : Type} [Fintype α] [Nonempty α] (w : ℕ)
    (init : α → List (List Bool × List Bool)) (check : α → β → List (List Bool × List Bool) → Game)
    (pred : List Bool → α → Prop) (hsub : ∀ k, {a : α | pred k a}.Subsingleton)
    (hinit : ∀ a, ∀ e ∈ init a, pred e.1 a) {p₀ : ℝ≥0∞}
    (hmiss : ∀ a y pre, (∀ e ∈ pre, ¬ pred e.1 a) → check a y (pre ++ init a) true ≤ p₀)
    {prog : FunctionOracleComp Unit β} {qMax : ℕ} (hQ : prog.IsQueryBounded qMax)
    (pre : List (List Bool × List Bool)) :
    ∑' a, PMF.uniformOfFintype α a * roCheckVal w init check pred prog pre a ≤
      (qMax : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ + p₀ := by
  induction hQ generalizing pre with
  | pure y n =>
    simp only [roCheckVal, ProbOracleComp.runWith_pure, PMF.pure_bind]
    refine (PMF.tsum_mul_le_of_forall_le (PMF.uniformOfFintype α) fun a => ?_).trans le_add_self
    split_ifs with h
    · exact zero_le
    · exact hmiss a y pre fun e he hp => h ⟨e, he, hp⟩
  | liftBind q cont k _ ih =>
    rcases q with n | ⟨⟨⟩, xq⟩
    · simp only [Sum.elim_inl, add_zero]
      rw [← ProbOracleComp.sample_unifFin]
      refine (tsum_congr fun a => ?_).trans_le
        (tsum_avg_bind_le (PMF.uniformOfFintype α) (ProbComp.eval (ProbComp.unifFin n)) _
          fun i => ih i pre)
      by_cases h : ∃ e ∈ pre, pred e.1 a
      · simp [roCheckVal, h]
      · simp only [roCheckVal, h, ↓reduceIte, ProbOracleComp.runWith_sample_bind, PMF.bind_bind,
          PMF.bind_apply]
    · simp only [Sum.elim_inr]
      have htail : ∑' a, PMF.uniformOfFintype α a * (match pre.lookup xq with
          | some v => roCheckVal w init check pred (cont v) pre a
          | none => ∑' v, BitString.uniformList w v *
              roCheckVal w init check pred (cont v) ((xq, v) :: pre) a) ≤
          (k : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ + p₀ := by
        cases hl : pre.lookup xq with
        | some v => exact ih v pre
        | none =>
          exact tsum_avg_bind_le (PMF.uniformOfFintype α) (BitString.uniformList w)
            (fun v a => roCheckVal w init check pred (cont v) ((xq, v) :: pre) a)
            fun v => ih v ((xq, v) :: pre)
      have hhit : ∑' a, PMF.uniformOfFintype α a * (if pred xq a then (1 : ℝ≥0∞) else 0) ≤
          (Fintype.card α : ℝ≥0∞)⁻¹ := by
        convert PMF.toOuterMeasure_uniformOfFintype_le_of_subsingleton (hsub xq) using 1
        simp only [PMF.toOuterMeasure_apply, Set.indicator, Set.mem_ofPred_eq]
        exact tsum_congr fun a => by split_ifs <;> simp
      refine (tsum_le_tsum fun a => ?_).trans ((tsum_add.trans_le (add_le_add hhit htail)).trans_eq
        (by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc,
          add_comm (Fintype.card α : ℝ≥0∞)⁻¹]))
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left
        (ro_bind_check_step_le w init check pred hinit cont xq pre a) zero_le

/-- Forgery/postprocessing bound in the lazy ROM with secret-keyed initial entries `init a`: if
every entry of `init a` satisfies `pred · a`, each key satisfies `pred` for at most one `a : α`,
and `check a y (pre ++ init a)` accepts with probability `≤ p₀` whenever no entry of `pre` satisfies
`pred · a`, then running a `qMax`-query program from `init a` and applying `check a` accepts with
probability `≤ qMax / |α| + p₀`. -/
theorem ro_bind_check_le_with_init {α β : Type} [Fintype α] [Nonempty α] (w : ℕ)
    (init : α → List (List Bool × List Bool)) (check : α → β → List (List Bool × List Bool) → Game)
    (pred : List Bool → α → Prop) (hsub : ∀ k, {a : α | pred k a}.Subsingleton)
    (hinit : ∀ a, ∀ e ∈ init a, pred e.1 a) {p₀ : ℝ≥0∞}
    (hmiss : ∀ a y pre, (∀ e ∈ pre, ¬ pred e.1 a) → check a y (pre ++ init a) true ≤ p₀)
    (prog : FunctionOracleComp Unit β) {qMax : ℕ} (hQ : prog.IsQueryBounded qMax) :
    ((PMF.uniformOfFintype α).bind fun a =>
      (ProbOracleComp.runWith (roDistHandler w) prog (init a)).bind fun (y, c) => check a y c)
        true ≤ (qMax : ℝ≥0∞) * (Fintype.card α : ℝ≥0∞)⁻¹ + p₀ := by
  simpa only [roCheckVal, PMF.bind_apply, List.not_mem_nil, false_and, exists_false, ↓reduceIte,
    List.nil_append] using
    ro_bind_check_le_with_init_aux w init check pred hsub hinit hmiss hQ []

private theorem uniformList_hit_target_le {w m : ℕ} (hmw : m ≤ w) (target : BitString m) :
    ((BitString.uniformList w).map fun raw => decide (BitString.ofList m raw = target)) true ≤
      (2 ^ m : ℝ≥0∞)⁻¹ := by
  change ((BitString.uniformList w).map
    ((fun x => decide (x = target)) ∘ BitString.ofList m)) true ≤ _
  simp only [← PMF.map_comp, map_ofList_uniformList hmw, PMF.map_decide_eq_apply_true,
    PMF.uniformOfFintype_apply, BitString.card, Nat.cast_pow, Nat.cast_ofNat, le_rfl]

private theorem tsum_uniformList_hit_target_le {w m : ℕ} (hmw : m ≤ w) (target : BitString m) :
    (∑' v, (BitString.uniformList w) v *
      (if BitString.ofList m v = target then (1 : ℝ≥0∞) else 0)) ≤ (2 ^ m : ℝ≥0∞)⁻¹ := by
  convert uniformList_hit_target_le hmw target using 1
  simp only [PMF.map_apply]
  refine tsum_congr fun v => by by_cases hv : BitString.ofList m v = target <;> simp [hv]

/-- **Lazy-ROM Prefix Target Search Bound:** starting from any cache `pre` containing no entry whose
`m`-bit digest prefix equals `target`, any `qMax`-query ROM algorithm outputs a preimage `xStar`
whose `m`-bit RO prefix hits `target` with probability at most `(qMax + 1) / 2 ^ m`. -/
theorem ro_prefix_target_search_le (w m : ℕ) (hmw : m ≤ w) (target : BitString m)
    {prog : FunctionOracleComp Unit (List Bool)} {qMax : ℕ} (hQ : prog.IsQueryBounded qMax) :
    ∀ pre : List (List Bool × List Bool),
      (∀ e ∈ pre, BitString.ofList m e.2 ≠ target) →
      ((ProbOracleComp.runWith (roDistHandler w) prog pre).bind fun (xStar, cache) =>
        ((roDistHandler w ((), xStar)).run cache).map fun (raw, _) =>
          decide (BitString.ofList m raw = target)) true ≤
        ((qMax + 1 : ℕ) : ℝ≥0∞) * (2 ^ m : ℝ≥0∞)⁻¹ := by
  induction hQ with
  | pure x k =>
    intro pre hpre
    simp only [ProbOracleComp.runWith_pure, PMF.pure_bind]
    dsimp only [roDistHandler, StateT.run]
    cases hlk : pre.lookup x with
    | some v =>
      rw [Cslib.memoize_of_some _ _ _ v hlk]
      simp [hpre (x, v) (List.mem_of_lookup_eq_some hlk)]
    | none =>
      rw [Cslib.memoize_of_none _ _ _ hlk]
      simp only [pmf_norm, PMF.map, Function.comp_def]
      have hk : (1 : ℝ≥0∞) ≤ ((k + 1 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      exact (uniformList_hit_target_le hmw target).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk zero_le)
  | liftBind q cont k _ ih =>
    intro pre hpre
    rcases q with n | ⟨⟨⟩, xq⟩
    · simp only [Sum.elim_inl, add_zero]
      rw [← ProbOracleComp.sample_unifFin, ProbOracleComp.runWith_sample_bind, PMF.bind_bind,
        PMF.bind_apply]
      refine (tsum_le_tsum fun i => mul_le_mul_of_nonneg_left (ih i pre hpre) zero_le).trans ?_
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · simp only [Sum.elim_inr]
      change ((ProbOracleComp.runWith (roDistHandler w) (ProbOracleComp.query ((), xq) >>= cont)
        pre).bind fun (xStar, cache) =>
          ((roDistHandler w ((), xStar)).run cache).map fun (raw, _) =>
            decide (BitString.ofList m raw = target)) true ≤ _
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.bind_bind]
      dsimp only [roDistHandler]
      cases hlk : pre.lookup xq with
      | some v =>
        rw [Cslib.memoize_of_some _ _ _ v hlk]
        simp only [pmf_norm]
        exact (ih v pre hpre).trans
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ (k + 1)) zero_le)
      | none =>
        rw [Cslib.memoize_of_none _ _ _ hlk]
        simp only [pmf_norm, PMF.bind_apply]
        have hstep : ∀ v, (BitString.uniformList w) v *
            ((ProbOracleComp.runWith (roDistHandler w) (cont v) ((xq, v) :: pre)).bind
              fun (xStar, cache) => ((roDistHandler w ((), xStar)).run cache).map
                fun (raw, _) => decide (BitString.ofList m raw = target)) true ≤
            (BitString.uniformList w) v * (if BitString.ofList m v = target then 1 else 0) +
            (BitString.uniformList w) v * (((k + 1 : ℕ) : ℝ≥0∞) * (2 ^ m : ℝ≥0∞)⁻¹) := fun v => by
          by_cases hv : BitString.ofList m v = target
          · simp only [hv, ↓reduceIte, mul_one]
            exact (mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le).trans
              (by simpa only [mul_one] using le_self_add)
          · simp only [hv, ↓reduceIte, mul_zero, zero_add]
            exact mul_le_mul_of_nonneg_left (ih v ((xq, v) :: pre) fun e he =>
              (List.mem_cons.mp he).elim (fun h => h ▸ hv) (hpre e)) zero_le
        refine (tsum_le_tsum hstep).trans ?_
        rw [Summable.tsum_add CompleteLattice.summable CompleteLattice.summable,
          ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
        refine (add_le_add (tsum_uniformList_hit_target_le hmw target) le_rfl).trans_eq ?_
        push_cast
        ring

/-! ### Section 4: Fixed-Parameter `ComputableInPolyTime` and `IsPPTOn` Certificates -/

/-- Polynomial-time view of a bit list as a fixed-width `BitString m`. -/
@[fun_prop] theorem computable_ofList {α : Type} {enc : α ↪ List Bool} (m : ℕ) {f : α → List Bool}
    (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a => BitString.ofList m (f a)) enc (encBitString m) :=
  (ComputableInPolyTime.bitsTakeWithInput
    (ComputableInPolyTime.bitsAppend hf (ComputableInPolyTime.const (List.replicate m false)))
    (ComputableInPolyTime.const m)).of_enc_eq fun a => by
    simp only [encBitString_apply, encBits_apply, BitString.ofFn_ofList_eq_take]

/-- Polynomial-time coordinatewise XOR (`+`) on `BitString m`. -/
@[fun_prop] theorem computable_bitString_add {α : Type} {enc : α ↪ List Bool} {m : ℕ}
    {f g : α → BitString m} (hf : ComputableInPolyTime f enc (encBitString m))
    (hg : ComputableInPolyTime g enc (encBitString m)) :
    ComputableInPolyTime (fun a => f a + g a) enc (encBitString m) := by
  have hf' : ComputableInPolyTime (List.ofFn ∘ f) enc encBits := hf.of_enc_eq fun _ => rfl
  have hg' : ComputableInPolyTime (List.ofFn ∘ g) enc encBits := hg.of_enc_eq fun _ => rfl
  refine (ComputableInPolyTime.bitsZipWithInput Bool.xor hf' hg').of_enc_eq fun a => ?_
  simp only [encBitString_apply, encBits_apply]
  apply List.ext_getElem (by
    simp only [Function.comp_apply, List.length_ofFn, List.length_zipWith, min_self])
  intro i hi _
  simp only [Function.comp_apply, List.getElem_zipWith, List.getElem_ofFn]
  rfl

/-- Polynomial-time concatenation `Fin.append` on `BitString`. -/
@[fun_prop] theorem computable_bitString_append {α : Type} {enc : α ↪ List Bool} {m n : ℕ}
    {f : α → BitString m} {g : α → BitString n}
    (hf : ComputableInPolyTime f enc (encBitString m))
    (hg : ComputableInPolyTime g enc (encBitString n)) :
    ComputableInPolyTime (fun a => Fin.append (f a) (g a)) enc (encBitString (m + n)) := by
  have hf' : ComputableInPolyTime (fun a => List.ofFn (f a)) enc encBits :=
    hf.of_enc_eq fun a => by simp only [encBitString_apply, encBits_apply]
  have hg' : ComputableInPolyTime (fun a => List.ofFn (g a)) enc encBits :=
    hg.of_enc_eq fun a => by simp only [encBitString_apply, encBits_apply]
  refine (ComputableInPolyTime.bitsAppend hf' hg').of_enc_eq fun a => ?_
  simp only [encBitString_apply, encBits_apply]
  apply List.ext_getElem (by simp only [List.length_ofFn, List.length_append])
  intro i hi _
  simp only [List.getElem_append, List.length_ofFn, List.getElem_ofFn, Fin.append]
  split_ifs with hlt <;> simp [Fin.addCases, hlt]

/-- Fixed-parameter strict-PPT certificate for `sampleBits m`. -/
@[fun_prop] theorem isPPTOn_sampleBits {α : Type} {enc : α ↪ List Bool} (m : ℕ) :
    IsPPTOn enc (encBitString m) (fun _ : α => sampleBits m) :=
  (ComputableInPolyTime.const m).sampleList.map (by fun_prop)

/-- Fixed-parameter strict-PPT realization of running an oracle-PPT program against `roHandler w`.
-/
theorem isPPTOn_runState_roHandler {Caller α β : Type}
    {input : Caller ↪ List Bool} {source : α ↪ List Bool} {output : β ↪ List Bool}
    {program : α → FunctionOracleComp Unit β} {prepare : Caller → α}
    {initial : Caller → List (List Bool × List Bool)} (w : ℕ)
    (hprogram : IsOraclePPTOn source output program)
    (hprepare : ComputableInPolyTime prepare input source)
    (hinitial : ComputableInPolyTime initial input (encMemoCache encBits encBits)) :
    IsPPTOn input (encProd output (encMemoCache encBits encBits)) (fun a =>
      ((program (prepare a)).runState (roHandler w)).run (initial a)) := by
  obtain ⟨cS, dS, hlenS⟩ := ((ComputableInPolyTime.const (encIn := input) w).sampleList).length_le
  refine hprogram.run_interpret_preprocess_of_cons_le (operationEncoding := encFinEnum Unit)
    (entryEncoding := encProd encBits encBits)
    (entryBound := fun a query => 2 * query.length + cS * ((input a).length + 1) ^ dS + 1)
    hprepare (isPPTOn_cachedSamplerOracle (valid := fun _ _ => true)
      (sampleReply := fun _ => BitString.sampleList w) (ComputableInPolyTime.const true)
      (ComputableInPolyTime.const w).sampleList (by polytime) (by polytime))
    hinitial (by growth_poly) fun a request cache result hresult => ?_
  simp only [roHandler, cachedSamplerOracle, ↓reduceIte, ProbComp.eval_memoize] at hresult
  rcases (RandomOracle.mem_support_memoize_iff _ _ _ _).mp hresult with ⟨_, heq⟩ | ⟨_, hval, heq⟩
  · exact Or.inl heq
  · have hlen := hlenS a result.1 hval
    exact Or.inr ⟨(request.2, result.1), heq, by enc_len at hlen ⊢⟩

end Cslib.Crypto.ROBitString
