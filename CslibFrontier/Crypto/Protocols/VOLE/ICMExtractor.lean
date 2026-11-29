/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.VOLE.ROExtractor
public import CslibFrontier.Languages.Probabilistic.IdealCipher
public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
public import CslibFrontier.Languages.Probabilistic.Oracle.Vector
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Two-block VOLE leaf commitments in an ideal cipher

A bounded step toward #7068 and #4987. The key is a query argument to a mathematical
oracle for independent random permutations. Keys are not inferred from ciphertexts alone.
The two counter blocks are public and fixed before the experiment. This models neither
concrete AES nor a multi-tree protocol with grinding.

## Main definitions

* `icmMemoizeProg`, `icmCommitLeaf`: the bidirectional lazy table and two forward queries.
* `extractKeyFromICMTrace`, `extractWitnessFromICMTrace`: straight-line extraction.

## Main results

* `icmMemoizeProg_perKey`, `icmMemoizeProg_fresh_answer_le`, `icmCommitLeaf_guess_le`: exact
  per-key lazy semantics and a prescribed two-block opening bound, even for a partial cache hit.
* `icmMemoizeProg_preserves`, `icmHandler_reachable_inv`: a transition and a whole run preserve
  the partial-bijection invariant, initially supplied by `icmStateInv_nil`.
* `icmProveLeafFS_cost`, `icmVerifyCall_cost`, `icmSingleGame_cost`: prover, verifier and
  prover-to-composite budget bounds.
* `icmHonestGame_eq_pure_true`, `icmVerify_agrees_with_gate`: honest acceptance and agreement
  of ordinary verification with the application gate, including its pre-verifier snapshot.
* `icmKnowledgeSoundness_bound`, `icmMultiVerify_sound_bound`,
  `toOuterMeasure_runWith_icmVerifyGatedHandler_le`: single-proof and adaptive multi-verify
  extraction, and application transfer, conditional only on `VOLEITHSoundnessError` for the
  underlying relation check and the stated query budgets. With `N` blocks, `Q < N` cipher
  probes and `F` hash probes, the bound is `Q*(Q + 2*2^d*F + 2)/(N-Q) + F*ε`.

`icmTable` projects the ordered list used by the extractor to the per-key tables of
`IdealCipher.answer`; `icmMemoizeProg_perKey` proves these transitions agree.
A cache hit adds no edge. On a fresh forward probe, charge old ciphertexts and both coordinates
of prior FS targets; on an inverse probe the ciphertext is adversary-selected, so charge the two
counter inputs instead. Off these events a first-counter match identifies at most one seen key,
and rows at every prior FS request are frozen. A fabricated hidden commitment gets a zero
candidate row: only the fixed-row relation challenge error, not IC guessing, protects this case.
A transcript search does not solve key recovery in a concrete cipher.

## References

Kim, Lee and Son [KimLeeSon2025] use ideal-cipher query lists for a different, one-block
vector semi-commitment (Section 3.1, Lemma 1; Section 5.1, Lemma 3).
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open Cslib Cslib.Probability Cslib.OracleComp Cslib.RandomPermutation
open scoped ENNReal NNReal

variable {Key Block : Type}

/-- Newest first, in input-output orientation irrespective of query direction. -/
abbrev ICMState (K B : Type) := List (K × B × B)

/-- One key's partial permutation. Other keys' entries do not constrain it. -/
@[expose] def icmTable [DecidableEq Key] (t : ICMState Key Block) (k : Key) : Cache Block :=
  t.filterMap fun (k', e) => if k' = k then some e else none

/-- Each per-key table is a partial bijection. -/
@[expose] def icmStateInv (t : ICMState Key Block) [DecidableEq Key] :=
  ∀ k, IsPartialBijection (icmTable t k)

/-- The empty trace consists of empty, consistent per-key permutation tables. -/
theorem icmStateInv_nil [DecidableEq Key] : icmStateInv ([] : ICMState Key Block) :=
  fun _ => isPartialBijection_nil

private theorem table_cons [DecidableEq Key] (t : ICMState Key Block) (k j : Key)
    (e : Block × Block) :
    icmTable ((k, e) :: t) j = if k = j then e :: icmTable t j else icmTable t j := by
  by_cases h : k = j <;> simp [icmTable, h]

section Lazy
variable [DecidableEq Key] [DecidableEq Block] [Fintype Block] [Nonempty Block]

/-- Exact lazy bidirectional ICM kernel. A hit leaves the trace alone; a fresh edge is prepended.
The imported permutation kernel samples uniformly without replacement on reachable states. -/
@[expose] noncomputable def icmMemoizeProg (q : IdealCipher.Query Key Block) :
    StateT (ICMState Key Block) PMF Block := fun t =>
  (RandomPermutation.answer q.2 (icmTable t q.1)).map fun (a, _) =>
    (a, if (cachedAnswer (icmTable t q.1) q.2).isSome then t else
      (q.1, PermQuery.toCacheEntry ⟨q.2, a⟩) :: t)

/-- Consistency step: starting from partial bijections, a sample preserves them. -/
theorem icmMemoizeProg_preserves {q : IdealCipher.Query Key Block} {t t' : ICMState Key Block}
    {a : Block}
    (h : icmStateInv t) (ha : (a, t') ∈ (icmMemoizeProg q t).support) : icmStateInv t' := by
  rw [icmMemoizeProg, PMF.mem_support_map_iff] at ha
  obtain ⟨⟨b, c⟩, hb, he⟩ := ha
  cases hh : cachedAnswer (icmTable t q.1) q.2 with
  | some v =>
    have ht : t = t' := by simpa [hh] using congrArg Prod.snd he
    exact ht ▸ h
  | none =>
    rw [answer_of_cachedAnswer_eq_none hh ((h q.1).freshAnswers_nonempty hh),
      PMF.mem_support_map_iff] at hb
    obtain ⟨z, hz, hez⟩ := hb
    cases hez
    simp only [hh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    intro j
    rw [table_cons]
    split_ifs with hj
    · subst j
      refine answer_preserve_isPartialBijection q.2 _ (h q.1) b _ ?_
      rw [answer_of_cachedAnswer_eq_none hh ((h q.1).freshAnswers_nonempty hh),
        PMF.mem_support_map_iff]
      exact ⟨_, hz, rfl⟩
    · exact h j

omit [Nonempty Block] in
private theorem fresh_card (c : Cache Block) (p : PermQuery Block) :
    Fintype.card Block - c.length ≤ (freshAnswers c p).card := by
  classical
  have h (l : Cache Block) : Fintype.card Block - l.length ≤
      (Finset.univ.filter fun x : Block => l.lookup x = none).card := by
    have hle := Cslib.RandomOracle.card_filter_lookup_isSome_le l
    have heq := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Block)) (fun x => l.lookup x = none)
    simp only [Finset.card_univ, Option.ne_none_iff_isSome] at heq
    omega
  cases p with
  | forward _ => simpa [freshAnswers, unusedRange, invLookup] using h (c.map Prod.swap)
  | inverse _ => simpa [freshAnswers, unusedDomain] using h c

/-- Counting step: for either query direction, only the unsampled endpoint is random. The set
of targets may depend on the old transcript but not on the answer to this query. -/
theorem icmMemoizeProg_fresh_targets_le (t : ICMState Key Block) (q : IdealCipher.Query Key Block)
    (targets : List Block) {Q : ℕ} (hQ : Q < Fintype.card Block)
    (hlen : (icmTable t q.1).length ≤ Q) (hf : cachedAnswer (icmTable t q.1) q.2 = none) :
    (icmMemoizeProg q t).toOuterMeasure {r | r.1 ∈ targets} ≤
      (targets.length : ℝ≥0∞) * ((Fintype.card Block - Q : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let s := freshAnswers (icmTable t q.1) q.2
  have hcard : Fintype.card Block - Q ≤ s.card :=
    (Nat.sub_le_sub_left hlen _).trans (fresh_card _ _)
  have hs : s.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (Nat.sub_pos_of_lt hQ) hcard)
  rw [icmMemoizeProg, answer_of_cachedAnswer_eq_none hf hs, PMF.map_comp,
    PMF.toOuterMeasure_map_apply]
  change (PMF.uniformOfFinset s hs).toOuterMeasure {b | b ∈ targets} ≤ _
  rw [Probability.PMF.toOuterMeasure_uniformOfFinset]
  gcongr
  · exact_mod_cast (Finset.card_le_card (t := targets.toFinset) fun x hx =>
      List.mem_toFinset.mpr (Finset.mem_filter.mp hx).2).trans (List.toFinset_card_le _)

/-- A singleton specialization for the first fresh verifier block of a committed opening. -/
theorem icmMemoizeProg_fresh_answer_le (t : ICMState Key Block) (q : IdealCipher.Query Key Block)
    (target : Block) {Q : ℕ} (hQ : Q < Fintype.card Block) (hlen : (icmTable t q.1).length ≤ Q)
    (hf : cachedAnswer (icmTable t q.1) q.2 = none) :
    (icmMemoizeProg q t).toOuterMeasure {r | r.1 = target} ≤
      ((Fintype.card Block - Q : ℕ) : ℝ≥0∞)⁻¹ := by
  simpa using icmMemoizeProg_fresh_targets_le t q [target] hQ hlen hf

/-- The chronological sampler projects to the library's exact ideal-cipher kernel on per-key
partial bijections (not to the forgetful random-function approximation). -/
theorem icmMemoizeProg_perKey (q : IdealCipher.Query Key Block) (t : ICMState Key Block)
    (ht : icmStateInv t) :
    (icmMemoizeProg q t).map (fun (b, u) => (b, icmTable u)) =
      IdealCipher.answer q (icmTable t) := by
  rw [icmMemoizeProg, IdealCipher.answer, PMF.map_comp]
  apply Probability.PMF.map_congr_on_support
  rintro ⟨b, c⟩ hb
  cases h : cachedAnswer (icmTable t q.1) q.2 with
  | some v =>
    rw [answer_of_cachedAnswer_eq_some h, PMF.mem_support_pure_iff] at hb
    cases hb
    simp [Function.update_eq_self]
  | none =>
    rw [answer_of_cachedAnswer_eq_none h ((ht _).freshAnswers_nonempty h),
      PMF.mem_support_map_iff] at hb
    obtain ⟨_, _, he⟩ := hb
    cases he
    simp only [Function.comp_apply, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      Prod.mk.injEq, true_and]
    funext k
    by_cases hk : k = q.1 <;> simp [table_cons, hk, Ne.symm]

end Lazy

/-- Two forward queries under the same key. CTR applications choose distinct counter inputs. -/
@[expose] def icmCommitLeaf (iv0 iv1 : Block) (k : Key) :
    OracleComp (IdealCipher.Spec Key Block) (Block × Block) := do
  let c₀ ← OracleComp.query (k, .forward iv0)
  let c₁ ← OracleComp.query (k, .forward iv1)
  return (c₀, c₁)

/-- Fixed-opening step for the actual two-query commitment. If at least one counter input is
unexposed for this key, hitting a prescribed ordered pair costs at most one fresh target hit.
An already cached coordinate need not be random. No independence between the two outputs is used. -/
theorem icmCommitLeaf_guess_le [DecidableEq Key] [DecidableEq Block] [Fintype Block]
    [Nonempty Block] (t : ICMState Key Block) (k : Key) (x₀ x₁ : Block) (c : Block × Block)
    {Q : ℕ} (hQ : Q < Fintype.card Block) (ht : (icmTable t k).length ≤ Q)
    (hmiss : (icmTable t k).lookup x₀ = none ∨ (icmTable t k).lookup x₁ = none) :
    (OracleComp.runWith icmMemoizeProg (icmCommitLeaf x₀ x₁ k) t).toOuterMeasure
      {r | r.1 = c} ≤ ((Fintype.card Block - Q : ℕ) : ℝ≥0∞)⁻¹ := by
  simp only [icmCommitLeaf, OracleComp.runWith_bind, OracleComp.runWith_query,
    OracleComp.runWith_pure]
  let μ := icmMemoizeProg (k, .forward x₀) t
  let next (r : Block × ICMState Key Block) :=
    (icmMemoizeProg (k, .forward x₁) r.2).map fun (v, t') => ((r.1, v), t')
  change (μ.bind next).toOuterMeasure _ ≤ _
  cases h : (icmTable t k).lookup x₀ with
  | some y =>
    have h₂ : (icmTable t k).lookup x₁ = none := hmiss.resolve_left (by simp [h])
    have he : μ = PMF.pure (y, t) := by
      simp [μ, icmMemoizeProg, answer_of_cachedAnswer_eq_some (q := .forward x₀) h,
        cachedAnswer, h]
    rw [he, PMF.pure_bind]
    simp only [next, PMF.toOuterMeasure_map_apply]
    refine le_trans (MeasureTheory.measure_mono ?_) (icmMemoizeProg_fresh_answer_le t
      (k, .forward x₁) c.2 hQ ht h₂)
    intro v hv
    exact congrArg Prod.snd hv
  | none =>
    have hm := icmMemoizeProg_fresh_answer_le t (k, .forward x₀) c.1 hQ ht h
    refine (Probability.PMF.toOuterMeasure_bind_le_add μ next {r | r.1 = c.1} _ 0 ?_).trans ?_
    · intro v _ hv
      simp only [next, PMF.toOuterMeasure_map_apply]
      have he : (fun (p : Block × ICMState Key Block) => ((v.1, p.1), p.2)) ⁻¹'
          {r | r.1 = c} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ he =>
        hv (congrArg Prod.fst he)
      simp [he]
    · simpa only [add_zero] using hm

/-- The two queries of a commitment are both charged, even if they hit. -/
theorem icmCommitLeaf_cost (iv0 iv1 : Block) (k : Key) (c : ℕ) :
    IsCostBounded (fun _ => c) (icmCommitLeaf iv0 iv1 k) (c + c) :=
  (IsCostBounded.query _).bind fun _ =>
    (IsCostBounded.query _).bind fun _ => IsCostBounded.pure _ 0

/-- Search first-counter records with a matching second-counter record under the same key.
No search over the (potentially exponentially large) key space is involved. -/
@[expose] def extractKeyFromICMTrace [DecidableEq Key] [DecidableEq Block]
    (t : ICMState Key Block) (x₀ x₁ : Block) (c : Block × Block) : Option Key :=
  (t.find? fun (k, e) => decide (e = (x₀, c.1) ∧ (k, x₁, c.2) ∈ t)).map Prod.fst

/-- Live pre-challenge data; all commitments and both correction messages enter the FS query. -/
structure ICMRequest (d n : ℕ) (Stmt Block Msg : Type) where
  /-- Public statement. -/
  stmt : Stmt
  /-- Ordered vector of two-block commitments. -/
  coms : Fin (2 ^ d) → Block × Block
  /-- Witness correction. -/
  dCorr : BitString n
  /-- Remaining pre-challenge check data. -/
  corrMsg : Msg
  deriving DecidableEq

/-- Flat one-repetition proof: the key at the hidden index is a dummy. -/
structure ICMProof (d n : ℕ) (Stmt Key Block Msg : Type) where
  /-- Data fixed at the hash query. -/
  request : ICMRequest d n Stmt Block Msg
  /-- All but one of these keys are disclosed. -/
  openKeys : Fin (2 ^ d) → Key

/-- Keyed bidirectional ideal cipher on the left, Fiat–Shamir hash on the right. -/
abbrev VOLEITHICMSpec (d n : ℕ) (Stmt Key Block Msg Chal : Type) :=
  IdealCipher.Spec Key Block ⊕ₒ (fun _ : ICMRequest d n Stmt Block Msg => Chal)

variable {d n : ℕ} {Stmt Msg Chal Wit : Type}

/-- Use zero only as a candidate row when neither trace orientation identifies a full key.
This is not a claim that a missing leaf has an opening. -/
@[expose] def icmRows [DecidableEq Key] [DecidableEq Block] (expand : Key → BitString n)
    (t : ICMState Key Block) (x₀ x₁ : Block) (r : ICMRequest d n Stmt Block Msg) :
    Fin (2 ^ d) → BitString n := fun i =>
  (extractKeyFromICMTrace t x₀ x₁ (r.coms i)).elim 0 expand

/-- Straight-line reconstruction of the full conversion and corrected candidate witness. -/
@[expose] def extractWitnessFromICMTrace [DecidableEq Key] [DecidableEq Block]
    (expand : Key → BitString n) (decode : BitString n → Wit) (t : ICMState Key Block)
    (x₀ x₁ : Block) (r : ICMRequest d n Stmt Block Msg) : Wit :=
  decode (r.dCorr + (FAEST.convertExpandedRows d (icmRows expand t x₀ x₁ r)).u)

/-- Public parameters of the flat experiment. In particular, neither counter can be chosen
in response to an inverse query. Seed expansion is a fixed function, not another IC channel. -/
structure ICMParameters (d n : ℕ) (Stmt Key Block Msg Chal Wit : Type) where
  /-- First counter input. -/
  x₀ : Block
  /-- Second counter input. -/
  x₁ : Block
  /-- Expand a leaf key into a VOLE row. -/
  expand : Key → BitString n
  /-- Decode the corrected row sum. -/
  decode : BitString n → Wit
  /-- Challenge-to-hidden-index decoding. -/
  hide : Chal → Fin (2 ^ d)
  /-- Underlying VOLE check, including all pre-challenge data. -/
  check : Stmt → (Fin d → BitString n) → BitString n → Msg → Chal → Bool
  /-- Witness relation. -/
  rel : Stmt → Wit → Bool

private theorem vector_eval {ι A : Type} {S : OracleSpec ι} (H : (i : ι) → S i)
    (m : ℕ) (f : Fin m → OracleComp S A) :
    evalPure H (OracleComp.pi f) = fun i => evalPure H (f i) := by
  induction m with
  | zero => exact funext fun i => i.elim0
  | succ m ih =>
    simp only [pi_succ, evalPure_bind, evalPure_map, ih]
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

variable (P : ICMParameters d n Stmt Key Block Msg Chal Wit)

/-- Check the relation on verifier columns, with the hidden row omitted and indices XOR-shifted. -/
@[expose] def icmRowCheck (r : ICMRequest d n Stmt Block Msg)
    (rows : Fin (2 ^ d) → BitString n) (z : Chal) : Bool :=
  P.check r.stmt (FAEST.convertExpandedRows d (FAEST.verifierRows rows (P.hide z))).columns
    r.dCorr r.corrMsg z

private theorem check_congr (r : ICMRequest d n Stmt Block Msg) (z : Chal)
    {a b : Fin (2 ^ d) → BitString n} (h : ∀ i, i ≠ P.hide z → a i = b i) :
    icmRowCheck P r a z = icmRowCheck P r b z := by
  suffices he : FAEST.verifierRows a (P.hide z) = FAEST.verifierRows b (P.hide z) by
    simp only [icmRowCheck, he]
  funext i
  unfold FAEST.verifierRows
  split_ifs with hi
  · rfl
  · apply h
    intro he
    apply hi
    apply Fin.ext
    have he' : i.val ^^^ (P.hide z).val = (P.hide z).val := congrArg Fin.val he
    calc i.val = (i.val ^^^ (P.hide z).val) ^^^ (P.hide z).val := by simp [Nat.xor_assoc]
         _ = 0 := by rw [he', Nat.xor_self]

/-- The honest prover binds the entire ordered vector, correction and pre-message before hashing. -/
@[expose] def icmProveLeafFS (encode : Wit → BitString n)
    (pre : (Fin d → BitString n) → BitString n → BitString n → Msg) (dummy : Key)
    (keys : Fin (2 ^ d) → Key) (stmt : Stmt) (w : Wit) :
    OracleComp (VOLEITHICMSpec d n Stmt Key Block Msg Chal) (ICMProof d n Stmt Key Block Msg) := do
  let c ← liftLeft (OracleComp.pi fun i => icmCommitLeaf P.x₀ P.x₁ (keys i))
  let v := FAEST.convertExpandedRows d (P.expand ∘ keys)
  let corr := encode w + v.u
  let r : ICMRequest d n Stmt Block Msg := ⟨stmt, c, corr, pre v.columns v.u corr⟩
  let z ← liftRight (query r)
  return ⟨r, fun i => if i = P.hide z then dummy else keys i⟩

/-- The honest prover makes both counter probes per key before its sole challenge probe. -/
theorem icmProveLeafFS_cost (encode : Wit → BitString n)
    (pre : (Fin d → BitString n) → BitString n → BitString n → Msg) (dummy : Key)
    (keys : Fin (2 ^ d) → Key) (stmt : Stmt) (w : Wit) (c f : ℕ) :
    IsCostBounded (Sum.elim (fun _ => c) (fun _ => f))
      (icmProveLeafFS P encode pre dummy keys stmt w) (2 ^ d * (c + c) + f) := by
  unfold icmProveLeafFS
  refine ((isCostBounded_pi fun i => icmCommitLeaf_cost P.x₀ P.x₁ (keys i) c).liftLeft
    fun _ => le_rfl).bind fun _ => ?_
  change IsCostBounded _ _ (f + 0)
  exact ((IsCostBounded.query (cost := fun _ => f) _).liftRight fun _ => le_rfl).bind
    fun _ => IsCostBounded.pure _ 0

/-- Query the shared FS hash, check each disclosed pair under its opening, and check the relation.
The hidden key is never queried. -/
@[expose] def icmVerify [DecidableEq Block] (p : ICMProof d n Stmt Key Block Msg) :
    OracleComp (VOLEITHICMSpec d n Stmt Key Block Msg Chal) Bool := do
  let z ← liftRight (query p.request)
  let c ← liftLeft (OracleComp.pi fun i => if i = P.hide z then pure (p.request.coms i)
    else icmCommitLeaf P.x₀ P.x₁ (p.openKeys i))
  return decide (c = p.request.coms) && icmRowCheck P p.request (P.expand ∘ p.openKeys) z

/-- Honest game against a shared, fixed permutation family and FS function, averaged over any
joint law for these tables (in particular the independent uniform ideal tables). -/
@[expose] noncomputable def icmHonestGame [DecidableEq Block] (encode : Wit → BitString n)
    (pre : (Fin d → BitString n) → BitString n → BitString n → Msg) (dummy : Key)
    (keys : Fin (2 ^ d) → Key) (stmt : Stmt) (w : Wit)
    (law : PMF ((Key → Equiv.Perm Block) × (ICMRequest d n Stmt Block Msg → Chal))) : PMF Bool :=
  law.map fun (E, H) => evalPure
    (sumPure (spec₁ := IdealCipher.Spec Key Block) (spec₂ := fun _ => Chal)
      (fun q => evalPerm (E q.1) q.2) H) (do
        let p ← icmProveLeafFS P encode pre dummy keys stmt w
        icmVerify P p)

/-- Completeness step: if honest VOLE rows pass the underlying check for every challenge,
verification accepts with probability one, even when keys repeat. -/
theorem icmHonestGame_eq_pure_true [DecidableEq Block] (encode : Wit → BitString n)
    (pre : (Fin d → BitString n) → BitString n → BitString n → Msg) (dummy : Key)
    (keys : Fin (2 ^ d) → Key) (stmt : Stmt) (w : Wit)
    (law : PMF ((Key → Equiv.Perm Block) × (ICMRequest d n Stmt Block Msg → Chal)))
    (hc : ∀ z, let rows := P.expand ∘ keys; let v := FAEST.convertExpandedRows d rows
      P.check stmt (FAEST.convertExpandedRows d (FAEST.verifierRows rows (P.hide z))).columns
        (encode w + v.u) (pre v.columns v.u (encode w + v.u)) z = true) :
    icmHonestGame P encode pre dummy keys stmt w law = PMF.pure true := by
  unfold icmHonestGame
  suffices he : ∀ t ∈ law.support, evalPure
      (sumPure (spec₁ := IdealCipher.Spec Key Block) (spec₂ := fun _ => Chal)
        (fun q => evalPerm (t.1 q.1) q.2) t.2) (do
          let p ← icmProveLeafFS P encode pre dummy keys stmt w; icmVerify P p) = true by
    exact (Probability.PMF.map_congr_on_support law _ (Function.const _ true) he).trans
      (PMF.map_const _ _)
  rintro ⟨E, H⟩ _
  simp only [icmProveLeafFS, icmVerify, evalPure_bind, evalPure_pure, evalPure_liftLeft,
    evalPure_liftRight, vector_eval, evalPure_query, icmCommitLeaf, evalPerm_forward]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · funext i
    split_ifs with hi
    · rfl
    · simp only [evalPure_bind, evalPure_query, evalPure_pure, evalPerm_forward,
        evalPure_liftLeft, evalPure_liftRight, vector_eval,
        ite_eq_right hi]
  · refine (check_congr P _ _ (b := P.expand ∘ keys) ?_).trans (hc _)
    intro i hi
    exact congrArg P.expand (ite_eq_right hi)

/-- First coordinates are unique among exposed keys, including still-incomplete pairs. -/
private def ICMUnique (x : Block) (t : ICMState Key Block) : Prop :=
  ∀ {k j y}, (k, x, y) ∈ t → (j, x, y) ∈ t → k = j

/-- A complete two-edge record pins down the key on collision-free traces. -/
private theorem extractKeyFromICMTrace_of_unique [DecidableEq Key] [DecidableEq Block]
    {t : ICMState Key Block} {x₀ x₁ : Block} {k : Key} {c : Block × Block}
    (hu : ICMUnique x₀ t) (h₀ : (k, x₀, c.1) ∈ t) (h₁ : (k, x₁, c.2) ∈ t) :
    extractKeyFromICMTrace t x₀ x₁ c = some k := by
  unfold extractKeyFromICMTrace
  generalize hp : List.find? _ t = opt
  cases opt with
  | none => exact False.elim ((List.find?_eq_none.mp hp _ h₀) (by simpa using h₁))
  | some p =>
    obtain ⟨j, e⟩ := p
    have hh := List.find?_some hp
    simp only [decide_eq_true_eq] at hh
    obtain ⟨rfl, _⟩ := hh
    simp [hu (List.mem_of_find?_eq_some hp) h₀]

private theorem extract_cons_stable [DecidableEq Key] [DecidableEq Block]
    (t : ICMState Key Block) (k : Key) (e : Block × Block) (x₀ x₁ : Block) (c : Block × Block)
    (h₀ : e ≠ (x₀, c.1)) (h₁ : e ≠ (x₁, c.2)) :
    extractKeyFromICMTrace ((k, e) :: t) x₀ x₁ c = extractKeyFromICMTrace t x₀ x₁ c := by
  have hmem (j : Key) : (j, x₁, c.2) ∈ (k, e) :: t ↔ (j, x₁, c.2) ∈ t := by
    simp [Ne.symm h₁]
  simp [extractKeyFromICMTrace, h₀, hmem]

/-- State of both ideal oracles. Only fresh FS requests and fresh cipher edges are stored. -/
abbrev ICMWorld (d n : ℕ) (Stmt Key Block Msg Chal : Type) :=
  ICMState Key Block × List (ICMRequest d n Stmt Block Msg × Chal × ICMState Key Block)

local notation "World" => ICMWorld d n Stmt Key Block Msg Chal

section Shared
variable [DecidableEq Key] [DecidableEq Block] [DecidableEq Stmt] [DecidableEq Msg]
variable [Fintype Block] [Nonempty Block] [Fintype Chal] [Nonempty Chal]

/-- Memoized shared FS channel and the actual bidirectional cipher kernel. -/
@[expose] noncomputable def icmHandler
(q : IdealCipher.Query Key Block ⊕ ICMRequest d n Stmt Block Msg) :
    StateT World PMF (VOLEITHICMSpec d n Stmt Key Block Msg Chal q) := fun s =>
  match q with
  | .inl a => (icmMemoizeProg a s.1).map fun (b, t) => (b, t, s.2)
  | .inr r => match s.2.lookup r with
    | some (z, _) => PMF.pure (z, s)
    | none => (PMF.uniformOfFintype Chal).map fun z => (z, s.1, (r, z, s.1) :: s.2)

private def lucky (t : ICMState Key Block) (r : ICMRequest d n Stmt Block Msg) (z : Chal) :=
  P.rel r.stmt (extractWitnessFromICMTrace P.expand P.decode t P.x₀ P.x₁ r) = false ∧
    icmRowCheck P r (icmRows P.expand t P.x₀ P.x₁ r) z = true

private def good (s : World) : Prop :=
  ICMUnique P.x₀ s.1 ∧ ∀ rz ∈ s.2,
    icmRows P.expand s.1 P.x₀ P.x₁ rz.1 = icmRows P.expand rz.2.2 P.x₀ P.x₁ rz.1 ∧
    ¬lucky P rz.2.2 rz.1 rz.2.1

private def targets (s : World) : PermQuery Block → List Block
  | .forward _ => s.1.map (fun e => e.2.2) ++ s.2.flatMap fun (r, _) =>
      (List.ofFn fun i => (r.coms i).1) ++ (List.ofFn fun i => (r.coms i).2)
  | .inverse _ => [P.x₀, P.x₁]

omit [DecidableEq Key] [DecidableEq Block] [DecidableEq Stmt] [DecidableEq Msg]
  [Fintype Block] [Nonempty Block] [Fintype Chal] [Nonempty Chal] in
private theorem targets_length (s : World) (q : PermQuery Block) :
    (targets P s q).length ≤ s.1.length + 2 * 2 ^ d * s.2.length + 2 := by
  rcases s with ⟨t, fs⟩
  cases q with
  | inverse => simp [targets]
  | forward =>
    simp only [targets, List.length_append, List.length_map]
    suffices he : (fs.flatMap fun (r, _) => (List.ofFn fun i => (r.coms i).1) ++
        (List.ofFn fun i => (r.coms i).2)).length = 2 * 2 ^ d * fs.length by
      simpa only [he] using Nat.le_add_right _ 2
    induction fs with
    | nil => simp
    | cons e fs ih => simp [ih, Nat.mul_add]; omega

omit [DecidableEq Stmt] [DecidableEq Msg] [Fintype Block] [Nonempty Block]
  [Fintype Chal] [Nonempty Chal] in
private theorem good_cons (s : World) (hg : good P s) (q : IdealCipher.Query Key Block) (b : Block)
    (hb : b ∉ targets P s q.2) :
    good P ((q.1, PermQuery.toCacheEntry ⟨q.2, b⟩) :: s.1, s.2) := by
  let e := PermQuery.toCacheEntry ⟨q.2, b⟩
  have hdup : e.1 = P.x₀ → ∀ k, (k, P.x₀, e.2) ∉ s.1 := by
    rcases q with ⟨j, x | y⟩
    · intro _ k hk
      apply hb
      exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hk, rfl⟩)
    · intro h
      apply (hb ?_).elim
      simp only [targets, List.mem_cons, List.not_mem_nil, or_false]
      exact Or.inl h
  have hstab {r : ICMRequest d n Stmt Block Msg} {z} (hr : (r, z) ∈ s.2) :
      icmRows P.expand ((q.1, e) :: s.1) P.x₀ P.x₁ r = icmRows P.expand s.1 P.x₀ P.x₁ r := by
    funext i
    unfold icmRows
    rw [extract_cons_stable]
    all_goals
      intro h
      apply hb
      rcases q with ⟨j, x | y⟩
      · apply List.mem_append_right
        apply List.mem_flatMap.mpr
        refine ⟨(r, z), hr, ?_⟩
        first | exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i, (congrArg Prod.snd h).symm⟩)
              | exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, (congrArg Prod.snd h).symm⟩)
      · simpa [targets, e] using (show b = P.x₀ ∨ b = P.x₁ from by
          first | exact Or.inl (congrArg Prod.fst h) | exact Or.inr (congrArg Prod.fst h))
  constructor
  · rintro k j y hk hj
    change (k, P.x₀, y) ∈ (q.1, e) :: s.1 at hk
    change (j, P.x₀, y) ∈ (q.1, e) :: s.1 at hj
    rcases List.mem_cons.mp hk with h | h <;> rcases List.mem_cons.mp hj with g | g
    · exact congrArg Prod.fst (h.trans g.symm)
    · obtain ⟨-, he⟩ := Prod.mk.inj h
      exact (hdup (congrArg Prod.fst he).symm j (by simpa [← he] using g)).elim
    · obtain ⟨-, he⟩ := Prod.mk.inj g
      exact (hdup (congrArg Prod.fst he).symm k (by simpa [← he] using h)).elim
    · exact hg.1 h g
  · rintro ⟨r, z⟩ hr
    exact ⟨(hstab hr).trans (hg.2 (r, z) hr).1, (hg.2 (r, z) hr).2⟩

/-- The application gate checks only an already queried FS challenge and already queried opened
edges. To implement an ordinary verification call, evaluate `icmVerify` first. -/
@[expose] def icmTranscriptVerify (s : World) (p : ICMProof d n Stmt Key Block Msg) : Bool :=
  match s.2.lookup p.request with
  | none => false
  | some (z, _) =>
    decide (∀ i, i ≠ P.hide z →
      (p.openKeys i, P.x₀, (p.request.coms i).1) ∈ s.1 ∧
      (p.openKeys i, P.x₁, (p.request.coms i).2) ∈ s.1) &&
    icmRowCheck P p.request (P.expand ∘ p.openKeys) z

omit [Fintype Block] [Nonempty Block] [Fintype Chal] [Nonempty Chal] in
private theorem gate_sound (s : World) (p : ICMProof d n Stmt Key Block Msg)
    (hg : good P s) (ha : icmTranscriptVerify P s p = true) :
    P.rel p.request.stmt (extractWitnessFromICMTrace P.expand P.decode s.1 P.x₀ P.x₁ p.request) =
      true := by
  unfold icmTranscriptVerify at ha
  cases h : s.2.lookup p.request with
  | none => simp [h] at ha
  | some v =>
    obtain ⟨z, t⟩ := v
    simp only [h, Bool.and_eq_true, decide_eq_true_eq] at ha
    obtain ⟨hl, hc⟩ := ha
    have hm : (p.request, z, t) ∈ s.2 := by
      obtain ⟨_, _, he, _⟩ := List.lookup_eq_some_iff.mp h
      simp [he]
    obtain ⟨hrows, hgood⟩ := hg.2 _ hm
    have hv := check_congr P p.request z (a := P.expand ∘ p.openKeys)
      (b := icmRows P.expand s.1 P.x₀ P.x₁ p.request) (fun i hi => by
        obtain ⟨h₀, h₁⟩ := hl i hi
        simp [icmRows, extractKeyFromICMTrace_of_unique hg.1 h₀ h₁])
    change icmRows P.expand s.1 P.x₀ P.x₁ p.request = _ at hrows
    unfold extractWitnessFromICMTrace
    rw [hrows]
    apply Bool.eq_true_of_not_eq_false
    intro hrel
    exact hgood ⟨hrel, by rw [← hrows, ← hv]; exact hc⟩

private theorem good_step (ε : ℝ≥0)
    (hsound : VOLEITHSoundnessError P.decode P.hide P.rel P.check ε) (s : World)
    (hg : good P s) (q : IdealCipher.Query Key Block ⊕ ICMRequest d n Stmt Block Msg) {Q F : ℕ}
    (hQ : Q < Fintype.card Block) (ht : s.1.length ≤ Q) (hf : s.2.length ≤ F) :
    (icmHandler q s).toOuterMeasure {p | ¬good P p.2} ≤
      Sum.elim (fun _ => ((Q + 2 * 2 ^ d * F + 2 : ℕ) : ℝ≥0∞) *
        ((Fintype.card Block - Q : ℕ) : ℝ≥0∞)⁻¹) (fun _ => (ε : ℝ≥0∞)) q := by
  classical
  cases q with
  | inl q =>
    simp only [icmHandler, Sum.elim_inl, PMF.toOuterMeasure_map_apply]
    cases hh : cachedAnswer (icmTable s.1 q.1) q.2 with
    | some a => simp [icmMemoizeProg, answer_of_cachedAnswer_eq_some hh, hh,
        PMF.toOuterMeasure_pure_apply, hg]
    | none =>
      have hl := (List.length_filterMap_le (l := s.1) (f := fun (k, e) =>
        if k = q.1 then some e else none)).trans ht
      have hc := (icmMemoizeProg_fresh_targets_le s.1 q (targets P s q.2) hQ hl hh)
      have hne : (freshAnswers (icmTable s.1 q.1) q.2).Nonempty := Finset.card_pos.mp <|
        lt_of_lt_of_le (Nat.sub_pos_of_lt (lt_of_le_of_lt hl hQ)) (fresh_card _ _)
      simp only [icmMemoizeProg, answer_of_cachedAnswer_eq_none hh hne, hh, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, PMF.map_comp, PMF.toOuterMeasure_map_apply] at hc ⊢
      refine (MeasureTheory.measure_mono (fun b hb => by
        by_contra hnot
        exact hb (good_cons P s hg q b hnot))).trans (hc.trans ?_)
      gcongr
      exact_mod_cast (targets_length P s q.2).trans (by gcongr)
  | inr r =>
    simp only [icmHandler, Sum.elim_inr]
    cases hh : s.2.lookup r with
    | some a => simp [PMF.toOuterMeasure_pure_apply, hg]
    | none =>
      rw [PMF.toOuterMeasure_map_apply]
      have hsub : (fun z => (z, s.1, (r, z, s.1) :: s.2)) ⁻¹' {p | ¬good P p.2} ⊆
          {z | lucky P s.1 r z} := by
        intro z hz
        by_contra hn
        exact hz ⟨hg.1, fun rz hr => by
          rcases List.mem_cons.mp hr with rfl | hr
          · exact ⟨rfl, hn⟩
          · exact hg.2 rz hr⟩
      refine (MeasureTheory.measure_mono hsub).trans ?_
      by_cases hv : P.rel r.stmt (extractWitnessFromICMTrace P.expand P.decode s.1 P.x₀ P.x₁ r) =
          false
      · refine le_trans ?_ (hsound r.stmt (icmRows P.expand s.1 P.x₀ P.x₁ r) r.dCorr r.corrMsg hv)
        exact MeasureTheory.measure_mono fun _ h => h.2
      · simp [lucky, hv]

/-- Coarse but adaptive loss: `Q` IC probes, `F` FS probes, including verifier calls.
The `Q` inside the parentheses charges collisions with old queried edges, not unseen keys. -/
@[expose] noncomputable def icmKSBound (d N Q F : ℕ) (ε : ℝ≥0) : ℝ≥0∞ :=
  (Q : ℝ≥0∞) * (((Q + 2 * 2 ^ d * F + 2 : ℕ) : ℝ≥0∞) * ((N - Q : ℕ) : ℝ≥0∞)⁻¹) + F * ε

private theorem shared_growth (s : World)
    (q : IdealCipher.Query Key Block ⊕ ICMRequest d n Stmt Block Msg)
    (p) (hp : p ∈ (icmHandler q s).support) :
    p.2.1.length ≤ s.1.length + Sum.elim (fun _ => 1) (fun _ => 0) q ∧
    p.2.2.length ≤ s.2.length + Sum.elim (fun _ => 0) (fun _ => 1) q := by
  cases q with
  | inl q =>
    simp only [icmHandler, icmMemoizeProg, PMF.mem_support_map_iff] at hp
    obtain ⟨_, ⟨⟨b, c⟩, _, rfl⟩, rfl⟩ := hp
    split_ifs <;> simp
  | inr r =>
    cases h : s.2.lookup r with
    | some v => simp [icmHandler, h] at hp; subst p; simp
    | none =>
      simp only [icmHandler, h, PMF.mem_support_map_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp
      simp

/-- Residual-budget variant of the two-cost until-bad induction: unlike a global step bound,
the reciprocal `1/(N-Q)` only holds for states reachable within the original `Q` probes. -/
private theorem transfer {ι σ α : Type} {S : OracleSpec ι}
    (A B : (q : ι) → σ → PMF (S q × σ)) (G : σ → Prop) (a b : Set (α × σ))
    (c f : ι → ℕ) (used hashes : σ → ℕ) (Q F : ℕ) (δ ε : ℝ≥0∞)
    (term : ∀ x, G x.2 → x ∈ a → x ∈ b)
    (agree : ∀ q s, G s → A q s = B q s)
    (step : ∀ q s, G s → used s ≤ Q → hashes s ≤ F →
      (A q s).toOuterMeasure {r | ¬G r.2} ≤ c q * δ + f q * ε)
    (grow : ∀ q s r, r ∈ (A q s).support →
      used r.2 ≤ used s + c q ∧ hashes r.2 ≤ hashes s + f q)
    {prog : OracleComp S α} {k l : ℕ} (hc : IsCostBounded c prog k) (hf : IsCostBounded f prog l)
    (s : σ) (hg : G s) (hk : used s + k ≤ Q) (hl : hashes s + l ≤ F) :
    (OracleComp.runWith A prog s).toOuterMeasure a ≤
      (OracleComp.runWith B prog s).toOuterMeasure b + k * δ + l * ε := by
  classical
  induction hc generalizing s l with
  | pure v k =>
    simp only [OracleComp.runWith_pure, PMF.toOuterMeasure_pure_apply]
    split_ifs <;> first | positivity | exact le_self_add.trans le_self_add
                         | exact False.elim (by solve_by_elim)
  | liftBind q cont k _ ih =>
    obtain ⟨hle, hc'⟩ := IsCostBounded.liftBind_iff.mp hf
    simp only [OracleComp.runWith_bind, OracleComp.runWith_query]
    rw [← agree q s hg]
    refine (Probability.PMF.toOuterMeasure_bind_le_add_of_le _ _
      (fun x => OracleComp.runWith B (cont x.1) x.2) a b
      {r | ¬G r.2} (k * δ + (l - f q : ℕ) * ε) ?_).trans ?_
    · rintro ⟨x, t⟩ hx ht
      obtain ⟨h₁, h₂⟩ := grow q s (x, t) hx
      have hgood : G t := Classical.not_not.mp ht
      simpa [add_assoc] using ih x (hc' x) t hgood (by dsimp at h₁; omega) (by dsimp at h₂; omega)
    · refine (add_le_add_right (step q s hg (by omega) (by omega)) _).trans_eq ?_
      have he : ((l - f q : ℕ) : ℝ≥0∞) + f q = l := by
        exact_mod_cast Nat.sub_add_cancel hle
      conv_rhs => rw [← he, Nat.cast_add]
      ring

/-- Direct cipher/FS access together with an application gate. -/
abbrev ICMGateSpec (d n : ℕ) (Stmt Key Block Msg Chal Req Resp : Type) :=
  (fun _ : Req => Resp) ⊕ₒ VOLEITHICMSpec d n Stmt Key Block Msg Chal

variable {Req Resp Log α : Type}

/-- Generic application handler. Reject uses only the request and log. On acceptance the callback
receives the straight-line witness fixed at the first FS query (before fresh verifier edges). -/
@[expose] noncomputable def icmVerifyGatedHandler (parse : Req → ICMProof d n Stmt Key Block Msg)
    (reject : Req → Log → Resp × Log) (accept : Wit → Req → Log → Resp × Log) :
    (q : Req ⊕
      (IdealCipher.Query Key Block ⊕ ICMRequest d n Stmt Block Msg)) →
    StateT (World × Log) PMF (ICMGateSpec d n Stmt Key Block Msg Chal Req Resp q) :=
  fun q (world, log) =>
    match q with
    | .inr q => (icmHandler q world).map fun (b, t) => (b, t, log)
    | .inl req =>
      let p := parse req
      let (_, fs) := world
      let ans := match fs.lookup p.request with
        | none => reject req log
        | some (_, t) => if icmTranscriptVerify P world p then
            accept (extractWitnessFromICMTrace P.expand P.decode t P.x₀ P.x₁ p.request) req log
          else reject req log
      PMF.pure (ans.1, world, ans.2)

/-- Charge a raw cipher probe, not private randomness, FS or a cache-only gate. -/
@[expose] def icmCipherCost {ι ρ κ φ : Type} : ι ⊕ (ρ ⊕ (κ ⊕ φ)) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))

/-- Charge an FS probe, not private randomness, the cipher or a cache-only gate. -/
@[expose] def icmHashCost {ι ρ κ φ : Type} : ι ⊕ (ρ ⊕ (κ ⊕ φ)) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1)))

omit [Fintype Block] [Nonempty Block] [Fintype Chal] [Nonempty Chal] in
private theorem gate_snapshot (s : World) (p : ICMProof d n Stmt Key Block Msg) {z t}
    (h : s.2.lookup p.request = some (z, t)) (hg : good P s)
    (ha : icmTranscriptVerify P s p = true) :
    P.rel p.request.stmt (extractWitnessFromICMTrace P.expand P.decode t P.x₀ P.x₁ p.request) =
      true := by
  have hm : (p.request, z, t) ∈ s.2 := by
    obtain ⟨_, _, he, _⟩ := List.lookup_eq_some_iff.mp h
    simp [he]
  have hr := (hg.2 _ hm).1
  simpa only [extractWitnessFromICMTrace, hr] using gate_sound P s p hg ha

/-- Two-cost, bounded conditional step toward #7068 and #4987. Queries may depend on all earlier
answers. The callbacks need agree only for actual relation witnesses. Cipher and FS budgets
include all verifier queries; a cache-only checkpoint neither samples nor incurs another loss. -/
theorem toOuterMeasure_runWith_icmVerifyGatedHandler_le (ε : ℝ≥0)
    (hs : VOLEITHSoundnessError P.decode P.hide P.rel P.check ε)
    (parse : Req → ICMProof d n Stmt Key Block Msg) (reject : Req → Log → Resp × Log)
    (a b : Wit → Req → Log → Resp × Log)
    (hab : ∀ w req l, P.rel (parse req).request.stmt w = true → a w req l = b w req l)
    (prog : ProbOracleComp (ICMGateSpec d n Stmt Key Block Msg Chal Req Resp) α)
    {Q F : ℕ} (hQ : Q < Fintype.card Block) (hc : IsCostBounded icmCipherCost prog Q)
    (hf : IsCostBounded icmHashCost prog F) (log : Log) (event : Set (α × World × Log)) :
    (ProbOracleComp.runWith (icmVerifyGatedHandler P parse reject a) prog
      (([], []), log)).toOuterMeasure
        event ≤
      (ProbOracleComp.runWith (icmVerifyGatedHandler P parse reject b) prog
        (([], []), log)).toOuterMeasure
        event + icmKSBound d (Fintype.card Block) Q F ε := by
  classical
  unfold ProbOracleComp.runWith
  rw [icmKSBound, ← add_assoc]
  refine transfer _ _ (fun s => good P s.1) _ _ _ _ (fun s => s.1.1.length)
    (fun s => s.1.2.length) Q F _ _ (fun _ _ => id) ?_ ?_ ?_ hc hf _ ?_ (by simp) (by simp)
  · rintro (coin | (req | q)) ⟨s, l⟩ hg
    · rfl
    · simp only [sumHandler, icmVerifyGatedHandler]
      cases h : s.2.lookup (parse req).request with
      | none => rfl
      | some v =>
        rcases v with ⟨z, t⟩
        split_ifs with ha
        · simp only [hab _ _ l (gate_snapshot P s _ h hg ha)]
        · rfl
    · rfl
  · rintro (coin | (req | q)) ⟨s, l⟩ hg ht hfs
    · simp [sumHandler, icmCipherCost, icmHashCost, PMF.toOuterMeasure_map_apply, hg]
    · simp [sumHandler, icmVerifyGatedHandler, icmCipherCost, icmHashCost,
        PMF.toOuterMeasure_pure_apply, hg]
    · simp only [sumHandler, icmVerifyGatedHandler, PMF.toOuterMeasure_map_apply]
      have hb := good_step P ε hs s hg q hQ ht hfs
      cases q <;> simpa [icmCipherCost, icmHashCost, Set.preimage] using hb
  · rintro (coin | (req | q)) ⟨s, l⟩ r hr
    · simp only [sumHandler, PMF.mem_support_map_iff] at hr
      obtain ⟨_, _, rfl⟩ := hr
      simp [icmCipherCost, icmHashCost]
    · simp only [sumHandler, icmVerifyGatedHandler, PMF.mem_support_pure_iff] at hr
      subst r
      simp [icmCipherCost, icmHashCost]
    · simp only [sumHandler, icmVerifyGatedHandler, PMF.mem_support_map_iff] at hr
      obtain ⟨⟨v, t⟩, hv, rfl⟩ := hr
      have hh := shared_growth s q (v, t) hv
      cases q <;> simpa [icmCipherCost, icmHashCost] using hh
  · simp [good, ICMUnique]

/-- Warm the real FS and cipher tables for this proof, then ask the application gate. All
randomness-consuming verifier actions remain visible in the client's two budgets. -/
@[expose] def icmVerifyCall (parse : Req → ICMProof d n Stmt Key Block Msg) (req : Req) :
    OracleComp (ICMGateSpec d n Stmt Key Block Msg Chal Req Resp) Resp := do
  let _ ← liftRight (spec₁ := fun _ : Req => Resp) (icmVerify P (parse req))
  OracleComp.query (spec := ICMGateSpec d n Stmt Key Block Msg Chal Req Resp) (.inl req)

/-- A gate flag recording whether any accepted proof failed extraction. -/
@[expose] noncomputable def icmAuditHandler :
    (q : ICMProof d n Stmt Key Block Msg ⊕
      (IdealCipher.Query Key Block ⊕ ICMRequest d n Stmt Block Msg)) →
    StateT (World × Bool) PMF
      (ICMGateSpec d n Stmt Key Block Msg Chal (ICMProof d n Stmt Key Block Msg) Bool q) :=
  icmVerifyGatedHandler P id (fun _ l => (false, l))
    (fun w p l => (true, l || !P.rel p.request.stmt w))

/-- Adaptive multi-verify step toward #7068 and #4987: even if previous verification answers
are used to choose future queries, the audit flag records any gate-accepted proof whose
first-FS snapshot witness fails the relation. The probability that this flag is set is at most
`icmKSBound`. Counts include the verifier's forward probes and rehashes. -/
theorem icmMultiVerify_sound_bound (ε : ℝ≥0)
    (hs : VOLEITHSoundnessError P.decode P.hide P.rel P.check ε)
    (prog : ProbOracleComp
      (ICMGateSpec d n Stmt Key Block Msg Chal (ICMProof d n Stmt Key Block Msg) Bool) α)
    {Q F : ℕ} (hQ : Q < Fintype.card Block) (hc : IsCostBounded icmCipherCost prog Q)
    (hf : IsCostBounded icmHashCost prog F) :
    (ProbOracleComp.runWith (icmAuditHandler P) prog (([], []), false)).toOuterMeasure
        {r | match r with | (_, _, bad) => bad = true} ≤
      icmKSBound d (Fintype.card Block) Q F ε := by
  let reject := fun (_ : ICMProof d n Stmt Key Block Msg) (l : Bool) => (false, l)
  let accept := fun (_ : Wit) (_ : ICMProof d n Stmt Key Block Msg) (l : Bool) => (true, l)
  let ideal := icmVerifyGatedHandler P id reject accept
  have clean : (ProbOracleComp.runWith ideal prog (([], []), false)).toOuterMeasure
      {r | match r with | (_, _, bad) => bad = true} = 0 := by
    apply (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr
    apply Set.disjoint_left.mpr
    rintro ⟨v, s, l⟩ hv hl
    have hinv : l = false := ProbOracleComp.runWith_invariant ideal (fun st => st.2 = false)
      (fun q st h a st' hmem => by
        rcases st with ⟨t, l⟩
        cases q with
        | inl req =>
          simp only [ideal, icmVerifyGatedHandler, PMF.mem_support_pure_iff] at hmem
          have he := congrArg (fun x => x.2.2) hmem
          split at he <;> (try split_ifs at he) <;> exact he.trans h
        | inr q =>
          simp only [ideal, icmVerifyGatedHandler, PMF.mem_support_map_iff] at hmem
          obtain ⟨⟨_, _⟩, _, he⟩ := hmem
          exact (congrArg (fun x => x.2.2) he) ▸ h)
      prog _ rfl v (s, l) hv
    exact Bool.noConfusion (hinv.symm.trans hl)
  have hb := toOuterMeasure_runWith_icmVerifyGatedHandler_le P ε hs id reject
    (fun w p l => (true, l || !P.rel p.request.stmt w)) accept
    (fun w p l h => by change P.rel p.request.stmt w = true at h; simp [accept, h])
    prog hQ hc hf false {r | match r with | (_, _, bad) => bad = true}
  exact hb.trans_eq (by rw [show ProbOracleComp.runWith _ prog _ =
    ProbOracleComp.runWith ideal prog (([], []), false) from rfl, clean, zero_add])

/-- Single-proof game: after adaptive private, cipher and FS queries, a proof is fixed and
verification warms both oracle channels before checking its openings. -/
@[expose] def icmSingleGame
    (A : ProbOracleComp (VOLEITHICMSpec d n Stmt Key Block Msg Chal)
      (ICMProof d n Stmt Key Block Msg)) :
    ProbOracleComp (ICMGateSpec d n Stmt Key Block Msg Chal (ICMProof d n Stmt Key Block Msg) Bool)
      Bool := do
  let p ← OracleComp.interpret
    (sumHandler (fun q => query (.inl q)) (fun q => query (.inr (.inr q)))) A
  liftRight (spec₁ := unifSpec) (icmVerifyCall P id p)

/-- Single-proof conditional step toward #7068 and #4987. An unopened leaf need not exist:
its zero candidate row is handled by the VOLE relation challenge premise, not by claiming a
cipher preimage was sampled. The audit flag records an accepted proof whose witness from
the first-FS snapshot fails the relation. -/
theorem icmKnowledgeSoundness_bound (ε : ℝ≥0)
    (hs : VOLEITHSoundnessError P.decode P.hide P.rel P.check ε)
    (A : ProbOracleComp (VOLEITHICMSpec d n Stmt Key Block Msg Chal)
      (ICMProof d n Stmt Key Block Msg)) {Q F : ℕ} (hQ : Q < Fintype.card Block)
    (hc : IsCostBounded icmCipherCost (icmSingleGame P A) Q)
    (hf : IsCostBounded icmHashCost (icmSingleGame P A) F) :
    (ProbOracleComp.runWith (icmAuditHandler P) (icmSingleGame P A)
      (([], []), false)).toOuterMeasure
        {r | match r with | (_, _, bad) => bad = true} ≤
      icmKSBound d (Fintype.card Block) Q F ε :=
  icmMultiVerify_sound_bound P ε hs _ hQ hc hf

omit [DecidableEq Block] [Fintype Block] [Nonempty Block] in
private theorem table_mem (t : ICMState Key Block) (k : Key) (v : Block × Block) :
    v ∈ icmTable t k ↔ (k, v) ∈ t := by
  induction t with
  | nil => simp [icmTable]
  | cons e t ih =>
    rcases e with ⟨j, w⟩
    rw [table_cons]
    by_cases h : j = k <;> simp_all [eq_comm]

private noncomputable abbrev cipherOnly (q : IdealCipher.Query Key Block) (s : World) :=
  icmHandler (Chal := Chal) (Stmt := Stmt) (Msg := Msg) (d := d) (n := n) (.inl q) s

private theorem edge_recorded (q : IdealCipher.Query Key Block) (s u : World) (b : Block)
    (hinv : icmStateInv s.1) (hb : (b, u) ∈ (cipherOnly q s).support) :
    icmStateInv u.1 ∧ s.1 ⊆ u.1 ∧ u.2 = s.2 ∧
      (q.1, PermQuery.toCacheEntry ⟨q.2, b⟩) ∈ u.1 := by
  simp only [cipherOnly, icmHandler, PMF.mem_support_map_iff] at hb
  obtain ⟨⟨b', t⟩, ht, he⟩ := hb
  cases he
  refine ⟨icmMemoizeProg_preserves hinv ht, ?_⟩
  simp only [icmMemoizeProg, PMF.mem_support_map_iff] at ht
  obtain ⟨⟨a, c⟩, ha, he⟩ := ht
  cases hh : cachedAnswer (icmTable s.1 q.1) q.2 with
  | none =>
    simp only [hh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨List.subset_cons_self _ _, rfl, List.mem_cons_self⟩
  | some v =>
    rw [answer_of_cachedAnswer_eq_some hh, PMF.mem_support_pure_iff] at ha
    cases ha
    simp only [hh, Option.isSome_some, ↓reduceIte, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨fun _ h => h, rfl, (table_mem _ _ _).mp (toCacheEntry_mem_of_cachedAnswer_eq_some hh)⟩

/-- Reachable shared-oracle worlds have per-key partial bijections, regardless of query direction
or adversarial scheduling. The FS query never modifies the cipher trace. -/
theorem icmHandler_reachable_inv
    (A : ProbOracleComp (VOLEITHICMSpec d n Stmt Key Block Msg Chal) α)
    (v : α) (s : World) (h : (v, s) ∈ (ProbOracleComp.runWith icmHandler A ([], [])).support) :
    icmStateInv s.1 := by
  refine ProbOracleComp.runWith_invariant icmHandler (fun st : World => icmStateInv st.1)
    ?_ A ([], []) icmStateInv_nil v s h
  rintro (q | r) t ht b u hu
  · exact (edge_recorded q t u b ht hu).1
  · cases hh : t.2.lookup r with
    | none =>
      simp only [icmHandler, hh, PMF.mem_support_map_iff] at hu
      obtain ⟨_, _, he⟩ := hu
      cases he
      exact ht
    | some z =>
      simp only [icmHandler, hh, PMF.mem_support_pure_iff] at hu
      cases hu
      exact ht

private theorem pair_recorded (k : Key) (s u : World) (v : Block × Block) (hinv : icmStateInv s.1)
    (hv : (v, u) ∈ (OracleComp.runWith cipherOnly (icmCommitLeaf P.x₀ P.x₁ k) s).support) :
    icmStateInv u.1 ∧ s.1 ⊆ u.1 ∧ u.2 = s.2 ∧
      (k, P.x₀, v.1) ∈ u.1 ∧ (k, P.x₁, v.2) ∈ u.1 := by
  simp only [icmCommitLeaf, OracleComp.runWith_bind, OracleComp.runWith_query,
    OracleComp.runWith_pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
  obtain ⟨⟨a, t⟩, ha, ⟨b, w⟩, hb, he⟩ := hv
  cases he
  obtain ⟨ht, hst, hft, h₀⟩ := edge_recorded _ _ _ _ hinv ha
  obtain ⟨hw, htw, hfw, h₁⟩ := edge_recorded _ _ _ _ ht hb
  exact ⟨hw, fun _ h => htw (hst h), hfw.trans hft, htw h₀, h₁⟩

private theorem vector_recorded {m : ℕ}
    (act : Fin m → OracleComp (IdealCipher.Spec Key Block) (Block × Block))
    (post : Fin m → Block × Block → ICMState Key Block → Prop)
    (mono : ∀ i v t t', t ⊆ t' → post i v t → post i v t')
    (step : ∀ i (s u : World) v, icmStateInv s.1 →
      (v, u) ∈ (OracleComp.runWith cipherOnly (act i) s).support →
      icmStateInv u.1 ∧ s.1 ⊆ u.1 ∧ u.2 = s.2 ∧ post i v u.1)
    (s u : World) (v : Fin m → Block × Block) (hs : icmStateInv s.1)
    (hv : (v, u) ∈ (OracleComp.runWith cipherOnly (OracleComp.pi act) s).support) :
    icmStateInv u.1 ∧ s.1 ⊆ u.1 ∧ u.2 = s.2 ∧ ∀ i, post i (v i) u.1 := by
  induction m generalizing s u with
  | zero =>
    simp only [pi_zero, OracleComp.runWith_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq] at hv
    obtain ⟨_, rfl⟩ := hv
    exact ⟨hs, fun _ h => h, rfl, fun i => i.elim0⟩
  | succ m ih =>
    simp only [pi_succ, OracleComp.runWith_bind, OracleComp.runWith_map,
      PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hv
    obtain ⟨⟨a, t⟩, ha, ⟨as, u'⟩, has, he⟩ := hv
    cases he
    obtain ⟨ht, hst, hft, h₀⟩ := step 0 _ _ _ hs ha
    obtain ⟨hu, htu, hfu, hrest⟩ := ih _ (fun j => post j.succ) (fun i => mono i.succ)
      (fun i => step i.succ) t u' as ht has
    exact ⟨hu, fun _ h => htu (hst h), hfu.trans hft, Fin.cases (mono _ _ _ _ htu h₀) hrest⟩

/-- The extraction transcript available before verification: use the previously cached FS
snapshot, or the current cipher transcript if the verifier will hash this request first. -/
@[expose] def icmEntrySnapshot (s : World) (r : ICMRequest d n Stmt Block Msg) :
    ICMState Key Block :=
  (s.2.lookup r).elim s.1 Prod.snd

/-- Verifier-to-gate step: on every supported ordinary verification from a consistent cipher
trace, its Boolean is exactly the post-query gate check. This includes a first-ever FS query. -/
theorem icmVerify_agrees_with_gate (s u : World) (p : ICMProof d n Stmt Key Block Msg)
    (hs : icmStateInv s.1) (result : Bool)
    (hr : (result, u) ∈ (OracleComp.runWith icmHandler (icmVerify P p) s).support) :
    result = icmTranscriptVerify P u p ∧
      ∃ z, u.2.lookup p.request = some (z, icmEntrySnapshot s p.request) := by
  simp only [icmVerify, OracleComp.runWith_bind, OracleComp.liftRight_query,
    OracleComp.runWith_query, OracleComp.runWith_pure, PMF.mem_support_bind_iff,
    PMF.mem_support_pure_iff] at hr
  obtain ⟨⟨z, t⟩, hz, ⟨v, w⟩, hv, he⟩ := hr
  cases he
  have hfs : t.1 = s.1 ∧ t.2.lookup p.request = some (z, icmEntrySnapshot s p.request) := by
    cases h : s.2.lookup p.request with
    | some pair =>
      rcases pair with ⟨z', atHash⟩
      simp only [icmHandler, h, PMF.mem_support_pure_iff] at hz
      cases hz
      exact ⟨rfl, by simp [icmEntrySnapshot, h]⟩
    | none =>
      simp only [icmHandler, h, PMF.mem_support_map_iff] at hz
      obtain ⟨_, _, he⟩ := hz
      cases he
      exact ⟨rfl, by simp [icmEntrySnapshot, h]⟩
  simp only [liftLeft, OracleComp.runWith_substitute, OracleComp.runWith_query] at hv
  let post (i : Fin (2 ^ d)) (b : Block × Block) (tr : ICMState Key Block) :=
    (i = P.hide z → b = p.request.coms i) ∧ (i ≠ P.hide z →
      (p.openKeys i, P.x₀, b.1) ∈ tr ∧ (p.openKeys i, P.x₁, b.2) ∈ tr)
  obtain ⟨hw, _, hlog, hv'⟩ := vector_recorded _ post
    (fun _ _ _ _ ht h => ⟨h.1, fun hi => ⟨ht (h.2 hi).1, ht (h.2 hi).2⟩⟩)
    (fun i s u b hinv hi => by
      split_ifs at hi with h
      · simp only [OracleComp.runWith_pure, PMF.mem_support_pure_iff] at hi
        cases hi
        exact ⟨hinv, fun _ hj => hj, rfl, fun _ => rfl, fun g => (g h).elim⟩
      · obtain ⟨hu, hsu, hfsu, hh⟩ := pair_recorded P _ _ _ _ hinv hi
        exact ⟨hu, hsu, hfsu, fun g => (h g).elim, fun _ => hh⟩)
    t w v (hfs.1 ▸ hs) hv
  refine ⟨?_, z, hlog ▸ hfs.2⟩
  simp only [icmTranscriptVerify, hlog, hfs.2]
  congr 1
  apply decide_eq_decide.mpr
  constructor
  · rintro rfl i hi
    exact (hv' i).2 hi
  · intro hall
    funext i
    by_cases hi : i = P.hide z
    · exact (hv' i).1 hi
    obtain ⟨E, hE⟩ := hw (p.openKeys i)
    have unique {x y y'} (h₁ : (p.openKeys i, x, y) ∈ w.1)
        (h₂ : (p.openKeys i, x, y') ∈ w.1) : y = y' :=
      (hE _ ((table_mem _ _ _).mpr h₁)).symm.trans (hE _ ((table_mem _ _ _).mpr h₂))
    exact Prod.ext (unique ((hv' i).2 hi).1 (hall i hi).1)
      (unique ((hv' i).2 hi).2 (hall i hi).2)

omit [DecidableEq Key] [DecidableEq Stmt] [DecidableEq Msg] [Fintype Block] [Nonempty Block]
  [Fintype Chal] [Nonempty Chal] in
/-- A warmed verification costs at most `2 * 2^d` IC probes and one FS probe. The coarser
cipher bound charges even the skipped hidden index. Gate checkpoints are deterministic. -/
theorem icmVerifyCall_cost (parse : Req → ICMProof d n Stmt Key Block Msg) (req : Req)
    (c f : ℕ) : IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => c) (fun _ => f)))
      (icmVerifyCall (Resp := Resp) P parse req) (f + (2 ^ d) * (c + c)) := by
  unfold icmVerifyCall
  change IsCostBounded _ _ ((f + (2 ^ d) * (c + c)) + 0)
  apply IsCostBounded.bind _ (fun _ => IsCostBounded.query _)
  apply IsCostBounded.liftRight (cost₂ := Sum.elim (fun _ => c) (fun _ => f)) _ (fun _ => le_rfl)
  unfold icmVerify
  refine ((IsCostBounded.query (cost := fun _ => f) _).liftRight (fun _ => le_rfl)).bind fun z => ?_
  change IsCostBounded _ _ (((2 ^ d) * (c + c)) + 0)
  apply IsCostBounded.bind _ (fun _ => IsCostBounded.pure _ 0)
  apply IsCostBounded.liftLeft (cost₁ := fun _ => c) _ (fun _ => le_rfl)
  apply isCostBounded_pi
  intro i
  split_ifs
  · exact .pure _ _
  · exact icmCommitLeaf_cost _ _ _ c

omit [DecidableEq Key] [DecidableEq Stmt] [DecidableEq Msg] [Fintype Block] [Nonempty Block]
  [Fintype Chal] [Nonempty Chal] in
/-- Lift the prover's own weighted budget into the single-proof game: private coins and the
cache-only gate are free, and one verification adds at most `f + 2^d * (c + c)`. -/
theorem icmSingleGame_cost
    (A : ProbOracleComp (VOLEITHICMSpec d n Stmt Key Block Msg Chal)
      (ICMProof d n Stmt Key Block Msg)) (c f : ℕ) {k : ℕ}
    (hA : IsCostBounded (Sum.elim (fun _ => 0) (Sum.elim (fun _ => c) (fun _ => f))) A k) :
    IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => c) (fun _ => f))))
      (icmSingleGame P A) (k + (f + 2 ^ d * (c + c))) := by
  unfold icmSingleGame
  refine (IsCostBounded.interpret ?_ hA).bind fun p => ?_
  · rintro (q | q | q) <;> exact IsCostBounded.query _
  · exact (icmVerifyCall_cost (Resp := Bool) P id p c f).liftRight fun _ => le_rfl

end Shared

end Cslib.Crypto.Protocols.VOLE
