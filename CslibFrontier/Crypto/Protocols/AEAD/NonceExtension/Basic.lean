/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased
public import CslibFrontier.Init
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators

/-!
# Foundations for extended-nonce AEAD via subkey derivation

This module supplies the core definitions and shared lemmas for subkey-derivation nonce extension
over `Cslib.Crypto.NonceCipher`, leaving direct Turing-machine encodings and strict oracle-PPT
certificates to `CslibFrontier.Crypto.Protocols.AEAD.NonceExtension.PolyTime` (while importing
`Cslib.Crypto.NonceCipher` from `CslibFrontier.Crypto.Computational.Encryption.NonceBased`):

1. **Nonce-based ciphertext integrity (`NonceCipher.EncQuery`, `NonceCipher.Forgery`,
   `NonceCipher.IntCtxtState`, `NonceCipher.intCtxtOracle`, `NonceCipher.intCtxtExperiment`,
   `NonceCipher.intCtxtAdvantage`)** and concrete CPA advantage (`NonceCipher.cpaAdvantage`),
   totalizing [BonehShoup2023], Section 9.5, Attack Game 9.3 (printed p. 379) without requiring
   `[Inhabited C]`.
2. **Subkey-derivation nonce extension (`validNoncePair`, `extendNonceCipher`,
   `correct_extendNonceCipher`)**: derives `k' = kdf k n₁` and invokes `E` with `(k', n₂)`,
   preserving decryption correctness unconditionally.
3. **Adaptive distinct-prefix budgets (`PrefixBudgeted`)**: a pathwise inductive predicate bounding
   the number `q₁` of distinct prefixes `n₁` touched across oracle queries and terminal output,
   with constructors for query-bounded programs (`of_isQueryBounded`, `of_isQueryBounded_succ`) and
   fixed prefix sets (`of_queriesSatisfy_finset`, quantifying over reachable outputs in
   `OracleComp.support prog`).
4. **Discovery-order prefix slot lookup (`lookupSlot`)** and shared internal query-bound and
   simulation-transport helpers (`NonceExtension.Internal`).

## Main definitions

* `Cslib.Crypto.NonceCipher.EncQuery`, `Cslib.Crypto.NonceCipher.Forgery`,
  `Cslib.Crypto.NonceCipher.IntCtxtState`: typed query, forgery, and challenger state structures
  for nonce-based ciphertext integrity.
* `Cslib.Crypto.NonceCipher.cpaAdvantage`, `Cslib.Crypto.NonceCipher.intCtxtOracle`,
  `Cslib.Crypto.NonceCipher.intCtxtWins`, `Cslib.Crypto.NonceCipher.intCtxtExperiment`,
  `Cslib.Crypto.NonceCipher.intCtxtAdvantage`: concrete CPA advantage and nonce-based
  ciphertext-integrity game.
* `Cslib.Crypto.Protocols.AEAD.validNoncePair`,
  `Cslib.Crypto.Protocols.AEAD.extendNonceCipher`: subkey-derivation nonce-extension construction.
* `Cslib.Crypto.Protocols.AEAD.cpaQueryPrefix`, `Cslib.Crypto.Protocols.AEAD.encQueryPrefix`,
  `Cslib.Crypto.Protocols.AEAD.forgeryPrefix`, `Cslib.Crypto.Protocols.AEAD.PrefixBudgeted`:
  prefix extractors and adaptive distinct-prefix budget predicate.
* `Cslib.Crypto.Protocols.AEAD.lookupSlot`: discovery-order prefix slot lookup.

## Main results

* `Cslib.Crypto.NonceCipher.eval_intCtxtExperiment`: `ProbOracleComp.runWith` law of
  `intCtxtExperiment`.
* `Cslib.Crypto.Protocols.AEAD.correct_extendNonceCipher`: `extendNonceCipher` preserves
  decryption correctness.
* `Cslib.Crypto.Protocols.AEAD.PrefixBudgeted.mono`,
  `Cslib.Crypto.Protocols.AEAD.PrefixBudgeted.of_isQueryBounded`,
  `Cslib.Crypto.Protocols.AEAD.PrefixBudgeted.of_isQueryBounded_succ`,
  `Cslib.Crypto.Protocols.AEAD.PrefixBudgeted.of_queriesSatisfy_finset`: monotonicity and
  constructors for `PrefixBudgeted`.
* `Cslib.Crypto.Protocols.AEAD.lookupSlot_lt`, `Cslib.Crypto.Protocols.AEAD.lookupSlot_inj`,
  `Cslib.Crypto.Protocols.AEAD.lookupSlot_snd_eq_lookup`,
  `Cslib.Crypto.Protocols.AEAD.lookupSlot_map_snd`: discovery-order slot invariants.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 5.5 (Attack Game 5.3, printed pp. 201–202) and Section 9.5 (associated-data syntax,
  Definition 9.7, Attack Game 9.3, and Definition 9.8, printed pp. 378–379).
* [F. Valsorda, C2SP Contributors, *The XAES-256-GCM Extended-Nonce AEAD*][C2SPXAES256GCM]
  (2026, commit `036496465e60816d209d67dbf550e5f3d7c79d81`).
-/

public section

namespace Cslib.Crypto

open scoped NNReal ENNReal

/-! ### 1. Nonce-based ciphertext integrity (`INT-CTXT`) and concrete advantages -/

namespace NonceCipher

/-- An encryption query `(msg, ad, nonce)` submitted to a nonce-based INT-CTXT challenger
([BonehShoup2023], Section 9.5, Attack Game 9.3, printed p. 379). -/
structure EncQuery (M D N : Type) where
  /-- Plaintext message to encrypt. -/
  msg : M
  /-- Associated data bound to the ciphertext. -/
  ad : D
  /-- Explicit nonce for this encryption query. -/
  nonce : N
  deriving DecidableEq

/-- A ciphertext-associated-data-nonce triple `(ct, ad, nonce)` logged by encryption or submitted
as a candidate forgery in nonce-based INT-CTXT ([BonehShoup2023], Section 9.5, Attack Game 9.3,
printed p. 379). -/
structure Forgery (C D N : Type) where
  /-- Candidate or logged ciphertext. -/
  ct : C
  /-- Associated data paired with the ciphertext. -/
  ad : D
  /-- Nonce paired with the ciphertext. -/
  nonce : N
  deriving DecidableEq

/-- Challenger state for `NonceCipher.intCtxtExperiment`. -/
structure IntCtxtState (C D N : Type) where
  /-- `true` while every encryption query so far was admissible and used a fresh nonce. -/
  ok : Bool
  /-- Nonces already used in admitted encryption queries. -/
  seen : List N
  /-- Transcript of admitted `(ct, ad, nonce)` encryption replies. -/
  log : List (Forgery C D N)
  deriving DecidableEq

section ConcreteGames

variable {K M D C N : Type}

/-- Concrete left-or-right chosen-plaintext distinguishing advantage of `adversary` against `E`
under key sampler `sampleKey`. -/
@[expose] noncomputable def cpaAdvantage [DecidableEq N] (E : NonceCipher K M D C N)
    (sampleKey : ProbComp K) (valid : M → M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : MessagePair M × D × N => Option C) Bool) : ℝ≥0 :=
  Game.advantage
    (ProbComp.eval (E.cpaExperiment sampleKey valid validNonce adversary false))
    (ProbComp.eval (E.cpaExperiment sampleKey valid validNonce adversary true))

/-- Stateful encryption oracle for nonce-based ciphertext integrity ([BonehShoup2023], Section 9.5,
Attack Game 9.3, printed p. 379). Admits `q` when `st.ok`, `validMsg q.msg`, `validNonce q.nonce`,
and `q.nonce ∉ st.seen`; otherwise latches `ok := false` and returns `none` without invoking
`E.encrypt`. -/
@[expose] def intCtxtOracle [DecidableEq N] (E : NonceCipher K M D C N)
    (validMsg : M → Bool) (validNonce : N → Bool) (k : K) (q : EncQuery M D N) :
    StateT (IntCtxtState C D N) ProbComp (Option C)
  | st =>
    if st.ok && validMsg q.msg && validNonce q.nonce && decide (q.nonce ∉ st.seen) then
      let c := E.encrypt k q.msg q.ad q.nonce
      pure (some c, ⟨true, q.nonce :: st.seen, ⟨c, q.ad, q.nonce⟩ :: st.log⟩)
    else
      pure (none, ⟨false, st.seen, st.log⟩)

/-- Predicate checking whether a candidate forgery `opt` wins nonce-based INT-CTXT under key `k`
and final challenger state `st`. -/
@[expose] def intCtxtWins [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validNonce : N → Bool) (k : K)
    (opt : Option (Forgery C D N)) (st : IntCtxtState C D N) : Bool :=
  match opt with
  | none => false
  | some f =>
    st.ok && validNonce f.nonce && decide (f ∉ st.log) && (E.decrypt k f.ct f.ad f.nonce).isSome

/-- Aborting without a candidate forgery (`none`) never wins INT-CTXT. -/
@[simp, scoped grind =]
theorem intCtxtWins_none [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validNonce : N → Bool) (k : K) (st : IntCtxtState C D N) :
    E.intCtxtWins validNonce k none st = false := rfl

/-- Evaluating `intCtxtWins` on a concrete candidate forgery `some f`. -/
@[simp, scoped grind =]
theorem intCtxtWins_some [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validNonce : N → Bool) (k : K) (f : Forgery C D N)
    (st : IntCtxtState C D N) :
    E.intCtxtWins validNonce k (some f) st =
      (st.ok && validNonce f.nonce && decide (f ∉ st.log) &&
        (E.decrypt k f.ct f.ad f.nonce).isSome) := rfl

/-- Nonce-based ciphertext-integrity (`INT-CTXT`) experiment ([BonehShoup2023], Section 9.5,
Attack Game 9.3, printed p. 379). Samples `k ← sampleKey`, runs `adversary` against
`E.intCtxtOracle`, and accepts iff `adversary` outputs `some f` with `ok = true`,
`validNonce f.nonce = true`, `f ∉ log`, and `(E.decrypt k f.ct f.ad f.nonce).isSome`. Returning
`none` models aborting with no forgery attempt and requires no `[Inhabited C]`. -/
@[expose] def intCtxtExperiment [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : EncQuery M D N => Option C) (Option (Forgery C D N))) :
    ProbComp Bool := do
  let k ← sampleKey
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.intCtxtOracle validMsg validNonce k))
      adversary).run ⟨true, [], []⟩
  return E.intCtxtWins validNonce k out st

/-- Concrete nonce-based ciphertext-integrity forgery probability of `adversary` against `E`. -/
@[expose] noncomputable def intCtxtAdvantage [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : EncQuery M D N => Option C) (Option (Forgery C D N))) :
    ℝ≥0 :=
  Game.succProbability (ProbComp.eval (E.intCtxtExperiment sampleKey validMsg validNonce adversary))

/-- Output distribution of `NonceCipher.intCtxtExperiment` via `ProbOracleComp.runWith`. -/
theorem eval_intCtxtExperiment [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : EncQuery M D N => Option C) (Option (Forgery C D N))) :
    ProbComp.eval (E.intCtxtExperiment sampleKey validMsg validNonce adversary) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval (E.intCtxtOracle validMsg validNonce k q st))
          adversary ⟨true, [], []⟩).map fun (out, st) => E.intCtxtWins validNonce k out st := by
  simp only [intCtxtExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

end ConcreteGames

end NonceCipher

/-! ### 2. Subkey-derivation nonce extension and adaptive distinct-prefix budgets -/

namespace Protocols.AEAD

section Construction

variable {K K' M D C N₁ N₂ : Type}

/-- Product nonce-validity predicate `validN₁ n.1 && validN₂ n.2` on split nonces `N₁ × N₂`. -/
@[expose] def validNoncePair (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool) (n : N₁ × N₂) : Bool :=
  validN₁ n.1 && validN₂ n.2

/-- Evaluating `validNoncePair` on a pair `(n₁, n₂)`. -/
@[simp, scoped grind =]
theorem validNoncePair_apply (validN₁ : N₁ → Bool) (validN₂ : N₂ → Bool) (n₁ : N₁) (n₂ : N₂) :
    validNoncePair validN₁ validN₂ (n₁, n₂) = (validN₁ n₁ && validN₂ n₂) := rfl

/-- Generic subkey-derivation nonce extension: derive a per-prefix subkey `kdf k n₁` and invoke
`E` with nonce suffix `n₂` (`(K, N₁ × N₂) ↦ E(kdf K N₁, M, D, N₂)`). -/
@[expose] def extendNonceCipher (kdf : K → N₁ → K') (E : NonceCipher K' M D C N₂) :
    NonceCipher K M D C (N₁ × N₂) where
  encrypt k m d n := E.encrypt (kdf k n.1) m d n.2
  decrypt k c d n := E.decrypt (kdf k n.1) c d n.2

/-- Encryption under `extendNonceCipher` derives the subkey from `n₁` and calls `E.encrypt`. -/
@[simp, scoped grind =]
theorem extendNonceCipher_encrypt (kdf : K → N₁ → K') (E : NonceCipher K' M D C N₂)
    (k : K) (m : M) (d : D) (n₁ : N₁) (n₂ : N₂) :
    (extendNonceCipher kdf E).encrypt k m d (n₁, n₂) = E.encrypt (kdf k n₁) m d n₂ := rfl

/-- Decryption under `extendNonceCipher` derives the subkey from `n₁` and calls `E.decrypt`. -/
@[simp, scoped grind =]
theorem extendNonceCipher_decrypt (kdf : K → N₁ → K') (E : NonceCipher K' M D C N₂)
    (k : K) (c : C) (d : D) (n₁ : N₁) (n₂ : N₂) :
    (extendNonceCipher kdf E).decrypt k c d (n₁, n₂) = E.decrypt (kdf k n₁) c d n₂ := rfl

/-- Subkey-derivation nonce extension preserves perfect decryption correctness unconditionally. -/
theorem correct_extendNonceCipher {kdf : K → N₁ → K'} {E : NonceCipher K' M D C N₂}
    (hE : E.Correct) : (extendNonceCipher kdf E).Correct :=
  fun k m d ⟨n₁, n₂⟩ => hE (kdf k n₁) m d n₂

/-- Extract the prefix `n₁` from an extended-nonce CPA query `(pair, d, (n₁, n₂))`. -/
@[expose] def cpaQueryPrefix (q : MessagePair M × D × (N₁ × N₂)) : N₁ :=
  match q with
  | (_, _, (n₁, _)) => n₁

/-- Evaluating `cpaQueryPrefix` on `(pair, d, (n₁, n₂))`. -/
@[simp, scoped grind =]
theorem cpaQueryPrefix_apply (pair : MessagePair M) (d : D) (n₁ : N₁) (n₂ : N₂) :
    cpaQueryPrefix (pair, d, (n₁, n₂)) = n₁ := rfl

/-- Extract the prefix `n₁` from an extended-nonce INT-CTXT encryption query. -/
@[expose] def encQueryPrefix (q : NonceCipher.EncQuery M D (N₁ × N₂)) : N₁ := q.nonce.1

/-- Evaluating `encQueryPrefix` on `⟨m, d, (n₁, n₂)⟩`. -/
@[simp, scoped grind =]
theorem encQueryPrefix_apply (m : M) (d : D) (n₁ : N₁) (n₂ : N₂) :
    encQueryPrefix ⟨m, d, (n₁, n₂)⟩ = n₁ := rfl

/-- Extract the prefix `n₁` from an optional candidate forgery. -/
@[expose] def forgeryPrefix (opt : Option (NonceCipher.Forgery C D (N₁ × N₂))) : Option N₁ :=
  opt.map fun f => f.nonce.1

/-- An absent forgery (`none`) carries no prefix. -/
@[simp, scoped grind =]
theorem forgeryPrefix_none :
    forgeryPrefix (C := C) (D := D) (N₁ := N₁) (N₂ := N₂) none = none := rfl

/-- A candidate forgery `some f` carries prefix `some f.nonce.1`. -/
@[simp, scoped grind =]
theorem forgeryPrefix_some (f : NonceCipher.Forgery C D (N₁ × N₂)) :
    forgeryPrefix (some f) = some f.nonce.1 := rfl

end Construction

section PrefixBudget

/-- Pathwise adaptive distinct-prefix budget: along every execution path (under arbitrary oracle
replies and private coin draws), `prog` touches at most `budget` distinct prefixes outside `seen`
across all oracle queries (via `prefixOf`) and its terminal output (via `outPrefix`). -/
inductive PrefixBudgeted {N₁ Q α : Type} {spec : Q → Type}
    (prefixOf : Q → N₁) (outPrefix : α → Option N₁) :
    List N₁ → ℕ → ProbOracleComp spec α → Prop where
  /-- A terminal output with no prefix, or an already-seen prefix, consumes zero budget. -/
  | pureSeen {a : α} {seen : List N₁} {budget : ℕ}
      (h : ∀ p, outPrefix a = some p → p ∈ seen) :
      PrefixBudgeted prefixOf outPrefix seen budget (pure a)
  /-- A terminal output introducing a fresh prefix consumes one unit of budget. -/
  | pureFresh {a : α} {seen : List N₁} {budget : ℕ} :
      PrefixBudgeted prefixOf outPrefix seen (budget + 1) (pure a)
  /-- Private randomness preserves the seen prefixes and remaining distinct-prefix budget. -/
  | sample {k : ℕ} {cont : Fin (k + 1) → ProbOracleComp spec α} {seen : List N₁} {budget : ℕ}
      (h : ∀ r, PrefixBudgeted prefixOf outPrefix seen budget (cont r)) :
      PrefixBudgeted prefixOf outPrefix seen budget
        (ProbOracleComp.sample (ProbComp.unifFin k) >>= cont)
  /-- Querying an already-seen prefix consumes zero additional budget. -/
  | querySeen {q : Q} {cont : spec q → ProbOracleComp spec α} {seen : List N₁} {budget : ℕ}
      (hmem : prefixOf q ∈ seen)
      (h : ∀ r, PrefixBudgeted prefixOf outPrefix seen budget (cont r)) :
      PrefixBudgeted prefixOf outPrefix seen budget (ProbOracleComp.query q >>= cont)
  /-- Querying a (possibly fresh) prefix records it in `seen` and consumes one unit of budget. -/
  | queryFresh {q : Q} {cont : spec q → ProbOracleComp spec α} {seen : List N₁} {budget : ℕ}
      (h : ∀ r, PrefixBudgeted prefixOf outPrefix (prefixOf q :: seen) budget (cont r)) :
      PrefixBudgeted prefixOf outPrefix seen (budget + 1) (ProbOracleComp.query q >>= cont)

/-- Weakening a `PrefixBudgeted` witness to a larger budget or superset of seen prefixes. -/
theorem PrefixBudgeted.mono {N₁ Q α : Type} {spec : Q → Type}
    {prefixOf : Q → N₁} {outPrefix : α → Option N₁}
    {seen seen' : List N₁} {b b' : ℕ} {prog : ProbOracleComp spec α}
    (h : PrefixBudgeted prefixOf outPrefix seen b prog)
    (hsub : ∀ p ∈ seen, p ∈ seen') (hle : b ≤ b') :
    PrefixBudgeted prefixOf outPrefix seen' b' prog := by
  induction h generalizing seen' b' with
  | pureSeen ha => exact .pureSeen fun p hp => hsub p (ha p hp)
  | pureFresh =>
    cases b' with
    | zero => omega
    | succ _ => exact .pureFresh
  | sample _ ih => exact .sample fun r => ih r hsub hle
  | querySeen hmem _ ih => exact .querySeen (hsub _ hmem) fun r => ih r hsub hle
  | queryFresh _ ih =>
    cases b' with
    | zero => omega
    | succ _ =>
      refine .queryFresh fun r => ih r (fun p hp => ?_) (Nat.le_of_succ_le_succ hle)
      rcases List.mem_cons.mp hp with rfl | htail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hsub p htail)

/-- Every `q`-query-bounded program with `outPrefix = fun _ => none` touches at most `q` distinct
prefixes. -/
theorem PrefixBudgeted.of_isQueryBounded {N₁ Q α : Type} {spec : Q → Type}
    (prefixOf : Q → N₁) {q : ℕ} {prog : ProbOracleComp spec α} (hq : prog.IsQueryBounded q) :
    PrefixBudgeted prefixOf (fun _ => none) [] q prog := by
  have hgen : ∀ seen, PrefixBudgeted prefixOf (fun _ => none) seen q prog := by
    induction hq with
    | pure _ _ => intro _; exact .pureSeen fun _ h => by cases h
    | liftBind req cont n _ ih =>
      intro seen
      cases req with
      | inl k =>
        rw [← ProbOracleComp.sample_unifFin]
        simpa only [Sum.elim_inl, add_zero] using PrefixBudgeted.sample fun r => ih r seen
      | inr req' =>
        change PrefixBudgeted prefixOf (fun _ => none) seen
          (n + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inr req'))
          (ProbOracleComp.query req' >>= cont)
        simp only [Sum.elim_inr]
        exact PrefixBudgeted.queryFresh fun r => ih r (prefixOf req' :: seen)
  exact hgen []

/-- Every `q`-query-bounded program with an arbitrary output-prefix extractor touches at most
`q + 1` distinct prefixes in total (across queries and output). -/
theorem PrefixBudgeted.of_isQueryBounded_succ {N₁ Q α : Type} {spec : Q → Type}
    (prefixOf : Q → N₁) (outPrefix : α → Option N₁) {q : ℕ} {prog : ProbOracleComp spec α}
    (hq : prog.IsQueryBounded q) :
    PrefixBudgeted prefixOf outPrefix [] (q + 1) prog := by
  have hgen : ∀ seen, PrefixBudgeted prefixOf outPrefix seen (q + 1) prog := by
    induction hq with
    | pure _ _ => intro _; exact .pureFresh
    | liftBind req cont n _ ih =>
      intro seen
      cases req with
      | inl k =>
        rw [← ProbOracleComp.sample_unifFin]
        simpa only [Sum.elim_inl, add_zero] using PrefixBudgeted.sample fun r => ih r seen
      | inr req' =>
        change PrefixBudgeted prefixOf outPrefix seen
          (n + Sum.elim (fun _ => 0) (fun _ => 1) (Sum.inr req') + 1)
          (ProbOracleComp.query req' >>= cont)
        simp only [Sum.elim_inr]
        exact PrefixBudgeted.queryFresh fun r => ih r (prefixOf req' :: seen)
  exact hgen []

/-- Any program whose queries and reachable terminal outputs (`a ∈ OracleComp.support prog`) draw
prefixes from a finite set `S : Finset N₁` satisfies `PrefixBudgeted` with budget `S.card`,
regardless of how many total queries it makes (including `S.card = 1` for arbitrary-query
single-prefix CPA and INT-CTXT adversaries). -/
theorem PrefixBudgeted.of_queriesSatisfy_finset {N₁ Q α : Type}
    {spec : Q → Type} (prefixOf : Q → N₁) (outPrefix : α → Option N₁) (S : Finset N₁)
    {prog : ProbOracleComp spec α}
    (hq : prog.QueriesSatisfy fun q => prefixOf q ∈ S)
    (hout : ∀ a ∈ OracleComp.support prog, ∀ p, outPrefix a = some p → p ∈ S) :
    PrefixBudgeted prefixOf outPrefix [] S.card prog := by
  classical
  have hgen : ∀ (seen : List N₁),
      PrefixBudgeted prefixOf outPrefix seen (S.filter (· ∉ seen)).card prog := by
    induction prog using ProbOracleComp.induction with
    | pure a =>
      intro seen
      by_cases hex : ∃ p, outPrefix a = some p ∧ p ∉ seen
      · obtain ⟨p, hp, hnot⟩ := hex
        have hpos : 0 < (S.filter (· ∉ seen)).card :=
          Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hout a rfl p hp, hnot⟩⟩
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        rw [hm]
        exact .pureFresh
      · refine .pureSeen fun p hp => ?_
        by_contra hnot
        exact hex ⟨p, hp, hnot⟩
    | sample_bind k cont ih =>
      intro seen
      rw [ProbOracleComp.sample_unifFin] at hq
      have hcont := (OracleComp.QueriesSatisfy.liftBind_iff.mp hq).2
      change ∀ r, ProbOracleComp.QueriesSatisfy (fun q => prefixOf q ∈ S) (cont r) at hcont
      refine .sample fun r => ih r (hcont r) (fun a ha => ?_) seen
      exact hout a (OracleComp.mem_supportWith_bind_iff.mpr
        ⟨r, by simp [ProbOracleComp.sample_unifFin], ha⟩)
    | query_bind req' cont ih =>
      intro seen
      obtain ⟨hreq, hcont⟩ := OracleComp.QueriesSatisfy.liftBind_iff.mp hq
      change ∀ r, ProbOracleComp.QueriesSatisfy (fun q => prefixOf q ∈ S) (cont r) at hcont
      have hout' (r : spec req') :
          ∀ a ∈ OracleComp.support (cont r), ∀ p, outPrefix a = some p → p ∈ S := fun a ha =>
        hout a (OracleComp.mem_supportWith_bind_iff.mpr ⟨r, by simp [ProbOracleComp.query], ha⟩)
      by_cases hmem : prefixOf req' ∈ seen
      · exact .querySeen hmem fun r => ih r (hcont r) (hout' r) seen
      · have hmemF : prefixOf req' ∈ S.filter (· ∉ seen) :=
          Finset.mem_filter.mpr ⟨hreq, hmem⟩
        have hsub : S.filter (· ∉ prefixOf req' :: seen) =
            (S.filter (· ∉ seen)).erase (prefixOf req') := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, not_or]
          tauto
        have hcard : (S.filter (· ∉ prefixOf req' :: seen)).card + 1 =
            (S.filter (· ∉ seen)).card := by
          rw [hsub, Finset.card_erase_add_one hmemF]
        rw [← hcard]
        exact .queryFresh fun r => ih r (hcont r) (hout' r) (prefixOf req' :: seen)
  simpa only [List.not_mem_nil, not_false_eq_true, Finset.filter_true] using hgen []

end PrefixBudget

/-! ### 3. Discovery-order slot lookup -/

section PrefixSlots

/-- Look up `n₁` in a discovery-order association list `slots : List (N₁ × V)` (where each newly
discovered prefix is prepended), returning `(idx, v)` with immutable discovery index
`idx < slots.length`. -/
@[expose] def lookupSlot {N₁ V : Type} [DecidableEq N₁] :
    List (N₁ × V) → N₁ → Option (ℕ × V)
  | [], _ => none
  | (p, v) :: tl, n₁ => if n₁ == p then some (tl.length, v) else lookupSlot tl n₁

/-- Looking up any prefix in the empty slot list returns `none`. -/
@[simp, scoped grind =]
theorem lookupSlot_nil {N₁ V : Type} [DecidableEq N₁] (n₁ : N₁) :
    lookupSlot ([] : List (N₁ × V)) n₁ = none := rfl

/-- Looking up the newly prepended prefix returns slot index `tl.length` and its stored value. -/
@[simp, scoped grind =]
theorem lookupSlot_cons_self {N₁ V : Type} [DecidableEq N₁] (n₁ : N₁) (v : V)
    (tl : List (N₁ × V)) :
    lookupSlot ((n₁, v) :: tl) n₁ = some (tl.length, v) := by
  simp [lookupSlot]

/-- Prepending a distinct prefix leaves `lookupSlot` unchanged. -/
@[scoped grind =]
theorem lookupSlot_cons_ne {N₁ V : Type} [DecidableEq N₁] {p n₁ : N₁} (h : n₁ ≠ p) (v : V)
    (tl : List (N₁ × V)) :
    lookupSlot ((p, v) :: tl) n₁ = lookupSlot tl n₁ := by
  simp [lookupSlot, beq_eq_false_iff_ne.mpr h]

/-- Every discovery slot index returned by `lookupSlot` is strictly less than `slots.length`. -/
theorem lookupSlot_lt {N₁ V : Type} [DecidableEq N₁] {slots : List (N₁ × V)} {n₁ : N₁} {idx : ℕ}
    {v : V} (h : lookupSlot slots n₁ = some (idx, v)) : idx < slots.length := by
  induction slots with
  | nil => cases h
  | cons hd tl ih =>
    rcases hd with ⟨p, w⟩
    unfold lookupSlot at h
    split_ifs at h with hEq
    · cases h
      simp
    · exact Nat.lt_succ_of_lt (ih h)

/-- Discovery slot indices uniquely determine both the prefix and its stored value. -/
theorem lookupSlot_inj {N₁ V : Type} [DecidableEq N₁] {slots : List (N₁ × V)} {n₁ n₂ : N₁}
    {idx : ℕ} {v₁ v₂ : V}
    (h₁ : lookupSlot slots n₁ = some (idx, v₁)) (h₂ : lookupSlot slots n₂ = some (idx, v₂)) :
    n₁ = n₂ ∧ v₁ = v₂ := by
  induction slots with
  | nil => cases h₁
  | cons hd tl ih =>
    rcases hd with ⟨p, w⟩
    unfold lookupSlot at h₁ h₂
    by_cases hp₁ : (n₁ == p) = true <;> by_cases hp₂ : (n₂ == p) = true
    · simp only [hp₁, hp₂, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      exact ⟨(beq_iff_eq.mp hp₁).trans (beq_iff_eq.mp hp₂).symm, h₁.2.symm.trans h₂.2⟩
    · simp only [hp₁, hp₂, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      exact absurd (lookupSlot_lt h₂) (by omega)
    · simp only [hp₁, hp₂, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      exact absurd (lookupSlot_lt h₁) (by omega)
    · simp only [hp₁, hp₂] at h₁ h₂
      exact ih h₁ h₂

/-- Projecting the value from `lookupSlot` agrees with `List.lookup`. -/
@[scoped grind =]
theorem lookupSlot_snd_eq_lookup {N₁ V : Type} [DecidableEq N₁] (slots : List (N₁ × V)) (n₁ : N₁) :
    (lookupSlot slots n₁).map Prod.snd = slots.lookup n₁ := by
  induction slots with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, w⟩
    simp only [lookupSlot, List.lookup_cons]
    by_cases h : (n₁ == p) = true <;> simp [h, ih]

/-- Mapping the stored values of an association list commutes with `lookupSlot`. -/
theorem lookupSlot_map_snd {N₁ V W : Type} [DecidableEq N₁] (f : V → W) (slots : List (N₁ × V))
    (n₁ : N₁) :
    lookupSlot (slots.map fun p => (p.1, f p.2)) n₁ =
      (lookupSlot slots n₁).map fun r => (r.1, f r.2) := by
  induction slots with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨p, w⟩
    simp only [List.map_cons, lookupSlot, List.length_map]
    by_cases h : (n₁ == p) = true <;> simp [h, ih]

end PrefixSlots

/-! ### 4. Shared internal helpers for `CPA`, `IntCtxt`, and `PolyTime` -/

namespace NonceExtension.Internal

/-- A key found by `List.lookup` belongs to the first-projection list `l.map Prod.fst`. -/
private theorem mem_fst_of_lookup_eq_some {α β : Type} [DecidableEq α]
    {l : List (α × β)} {a : α} {b : β} (h : l.lookup a = some b) : a ∈ l.map Prod.fst := by
  obtain ⟨_, _, hlist, _⟩ := List.lookup_eq_some_iff.mp h
  exact List.mem_map.mpr ⟨(a, b), by simp [hlist], rfl⟩

/-- A prefix found by `lookupSlot` belongs to `slots.map Prod.fst`. -/
theorem mem_fst_of_lookupSlot_eq_some {N₁ V : Type} [DecidableEq N₁]
    {slots : List (N₁ × V)} {n₁ : N₁} {idx : ℕ} {v : V}
    (h : lookupSlot slots n₁ = some (idx, v)) : n₁ ∈ slots.map Prod.fst := by
  have hl : slots.lookup n₁ = some v := by
    rw [← lookupSlot_snd_eq_lookup, h]
    rfl
  exact mem_fst_of_lookup_eq_some hl

/-- Any prefix occurring in `slots.map Prod.fst` is found by `lookupSlot`. -/
theorem lookupSlot_ne_none_of_mem_fst {N₁ V : Type} [DecidableEq N₁]
    {slots : List (N₁ × V)} {n₁ : N₁} (h : n₁ ∈ slots.map Prod.fst) :
    lookupSlot slots n₁ ≠ none := by
  intro hnone
  have hl : slots.lookup n₁ = none := by
    rw [← lookupSlot_snd_eq_lookup, hnone]
    rfl
  obtain ⟨⟨_, v⟩, hm, rfl⟩ := List.mem_map.mp h
  exact absurd (List.lookup_eq_none_iff.mp hl _ hm) (by simp)

/-- Any prefix occurring in `slots.map Prod.fst` is found by `List.lookup`. -/
theorem lookup_ne_none_of_mem_fst {N₁ V : Type} [DecidableEq N₁]
    {slots : List (N₁ × V)} {n₁ : N₁} (h : n₁ ∈ slots.map Prod.fst) :
    slots.lookup n₁ ≠ none := by
  intro hnone
  obtain ⟨⟨_, v⟩, hm, rfl⟩ := List.mem_map.mp h
  exact absurd (List.lookup_eq_none_iff.mp hnone _ hm) (by simp)

/-- Prepending a previously absent prefix `p` preserves existing `lookupSlot` entries. -/
theorem lookupSlot_cons_of_none {N₁ V : Type} [DecidableEq N₁]
    {slots : List (N₁ × V)} {p n₁ : N₁} {idx : ℕ} {v w : V}
    (hp : lookupSlot slots p = none) (hn : lookupSlot slots n₁ = some (idx, v)) :
    lookupSlot ((p, w) :: slots) n₁ = some (idx, v) := by
  have hne : n₁ ≠ p := fun h => by
    rw [h, hp] at hn
    cases hn
  rw [lookupSlot_cons_ne hne, hn]

/-- Filling `none` entries of `slots` with `kStar` commutes with `lookupSlot`. -/
theorem lookupSlot_map_getD {N₁ K' : Type} [DecidableEq N₁] (slots : List (N₁ × Option K'))
    (kStar : K') (n₁ : N₁) :
    lookupSlot (slots.map fun p => (p.1, p.2.getD kStar)) n₁ =
      (lookupSlot slots n₁).map fun r => (r.1, r.2.getD kStar) :=
  lookupSlot_map_snd (fun o => o.getD kStar) slots n₁

/-- Prepending `(n₁, o₀)` preserves the slot-`j` `none`-marker invariant when
`o₀ = none ↔ slots.length = j`. -/
theorem lookupSlot_cons_none_iff {N₁ K' : Type} [DecidableEq N₁]
    {slots : List (N₁ × Option K')} {j : ℕ} {n₁ : N₁} {o₀ : Option K'}
    (hnone : ∀ p i o, lookupSlot slots p = some (i, o) → (o = none ↔ i = j))
    (hnew : o₀ = none ↔ slots.length = j) :
    ∀ p i o, lookupSlot ((n₁, o₀) :: slots) p = some (i, o) → (o = none ↔ i = j) := by
  intro p i o hm
  by_cases hp : p = n₁
  · subst hp
    rw [lookupSlot_cons_self] at hm
    cases hm
    exact hnew
  · rw [lookupSlot_cons_ne hp] at hm
    exact hnone p i o hm

/-- Prepending `(n₁, g n₁)` preserves cache agreement with a deterministic function `g`. -/
theorem lookup_cons_eq_g {N₁ K' : Type} [DecidableEq N₁] {cache : List (N₁ × K')} {g : N₁ → K'}
    {n₁ : N₁} (hinv : ∀ x y, cache.lookup x = some y → y = g x) :
    ∀ x y, ((n₁, g n₁) :: cache).lookup x = some y → y = g x := by
  intro x y hxy
  by_cases hxn : x = n₁
  · subst hxn
    simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hxy
    exact hxy.symm
  · simp only [List.lookup_cons, beq_eq_false_iff_ne.mpr hxn] at hxy
    exact hinv x y hxy

/-- Unfolding `StateT.run` of `OracleComp.interpret` on a private uniform coin draw. -/
private theorem run_interpret_sample_bind {Q₁ Q₂ S α : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}
    (h : (q : Q₁) → StateT S (ProbOracleComp spec₂) (spec₁ q))
    (m : ℕ) (cont : Fin (m + 1) → ProbOracleComp spec₁ α) (s : S) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h)
      (ProbOracleComp.sample (ProbComp.unifFin m) >>= cont)).run s =
    ProbOracleComp.sample (ProbComp.unifFin m) >>= fun r =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h)
        (cont r)).run s := by
  rw [ProbOracleComp.sample_unifFin, OracleComp.interpret_bind, OracleComp.interpret_query]
  simp only [StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]

/-- Unfolding `StateT.run` of `OracleComp.interpret` on an external oracle query. -/
private theorem run_interpret_query_bind {Q₁ Q₂ S α : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}
    (h : (q : Q₁) → StateT S (ProbOracleComp spec₂) (spec₁ q))
    (q : Q₁) (cont : spec₁ q → ProbOracleComp spec₁ α) (s : S) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h)
      (ProbOracleComp.query q >>= cont)).run s =
    h q s >>= fun res =>
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))) h)
        (cont res.1)).run res.2 := by
  rw [OracleComp.interpret_bind]
  simp only [ProbOracleComp.query, OracleComp.interpret_query, StateT.run_bind]
  rfl

/-- Commuting stateless `ProbOracleComp.simulate` into a stateful `StateT.run` interpretation. -/
theorem simulate_run_interpret {Q₁ Q₂ Q₃ S α : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type} {spec₃ : Q₃ → Type}
    (sim : (q : Q₂) → ProbOracleComp spec₃ (spec₂ q))
    (h : (q : Q₁) → StateT S (ProbOracleComp spec₂) (spec₁ q))
    (A : ProbOracleComp spec₁ α) (s : S) :
    ProbOracleComp.simulate sim
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          h) A).run s) =
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (fun q st => ProbOracleComp.simulate sim (h q st))) A).run s := by
  induction A using ProbOracleComp.induction generalizing s with
  | pure a => rfl
  | sample_bind m cont ih =>
    rw [run_interpret_sample_bind, run_interpret_sample_bind, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample]
    exact congrArg (Bind.bind _) (funext fun r => ih r s)
  | query_bind q cont ih =>
    rw [run_interpret_query_bind, run_interpret_query_bind, ProbOracleComp.simulate_bind]
    exact congrArg (Bind.bind _) (funext fun ⟨r, s'⟩ => ih r s')

/-- Interpreting a stateful `ProbOracleComp` run under a deterministic oracle equals `runWith`. -/
theorem eval_run_interpret_deterministic {Q₁ Q₂ S α : Type}
    {spec₁ : Q₁ → Type} {spec₂ : Q₂ → Type}
    (g : (q : Q₂) → spec₂ q)
    (h : (q : Q₁) → StateT S (ProbOracleComp spec₂) (spec₁ q))
    (A : ProbOracleComp spec₁ α) (s : S) :
    OracleComp.interpret (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (g q))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) h) A).run s) =
    ProbOracleComp.runWith
      (fun q st => OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q' => PMF.pure (g q')) (h q st)) A s := by
  rw [← OracleComp.evalWith_eq_interpret, ProbOracleComp.evalWith_run_interpret]
  simp only [OracleComp.evalWith_eq_interpret]
  rfl

/-- Shared query-budget induction for caching KDF reductions (`kdfCPAReduction` and
`kdfIntCtxtReduction`): if a stateful handler queries the PRF oracle only on cache misses for
`prefixOf q` (and prepends `(prefixOf q, k')` to the cache) while latching `okOf = false` on
inadmissible queries, then any `PrefixBudgeted` adversary induces at most `budget` PRF queries. -/
theorem isQueryBounded_kdfLoop {N₁ K' Q α β St : Type} [DecidableEq N₁] {spec : Q → Type}
    (prefixOf : Q → N₁) (outPrefix : α → Option N₁)
    (okOf : St → Bool) (cacheOf : St → List (N₁ × K'))
    (guard : Q → St → Bool)
    (onHit : (q : Q) → St → K' → spec q × St)
    (onMiss : (q : Q) → St → K' → spec q × St)
    (onFail : (q : Q) → St → spec q × St)
    (handler : (q : Q) → StateT St (ProbOracleComp (fun _ : N₁ => K')) (spec q))
    (finish : α → St → ProbOracleComp (fun _ : N₁ => K') β)
    (hHandler : ∀ q st, handler q st =
      if guard q st then
        match (cacheOf st).lookup (prefixOf q) with
        | some k' => pure (onHit q st k')
        | none => onMiss q st <$> ProbOracleComp.query (spec := fun _ : N₁ => K') (prefixOf q)
      else pure (onFail q st))
    (hGuardOk : ∀ q st, guard q st = true → okOf st = true)
    (hHitCache : ∀ q st k', cacheOf (onHit q st k').2 = cacheOf st)
    (hMissCache : ∀ q st k', cacheOf (onMiss q st k').2 = (prefixOf q, k') :: cacheOf st)
    (hFailOk : ∀ q st, okOf (onFail q st).2 = false)
    (hFinishSeen : ∀ a st (seen : List N₁) budget,
      (∀ p, outPrefix a = some p → p ∈ seen) →
      (okOf st = true → ∀ p ∈ seen, p ∈ (cacheOf st).map Prod.fst) →
      (finish a st).IsQueryBounded budget)
    (hFinishFresh : ∀ a st budget, (finish a st).IsQueryBounded (budget + 1))
    {seen : List N₁} {budget : ℕ} {prog : ProbOracleComp spec α}
    (hbud : PrefixBudgeted prefixOf outPrefix seen budget prog)
    (st : St) (hinv : okOf st = true → ∀ p ∈ seen, p ∈ (cacheOf st).map Prod.fst) :
    (((OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m))) handler)
      prog).run st) >>= fun (a, st') => finish a st').IsQueryBounded budget := by
  induction hbud generalizing st with
  | pureSeen ha =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, pure_bind]
    exact hFinishSeen _ st _ _ ha hinv
  | pureFresh =>
    simp only [OracleComp.interpret_pure, StateT.run_pure, pure_bind]
    exact hFinishFresh _ st _
  | sample _ ih =>
    rw [run_interpret_sample_bind, bind_assoc]
    exact ProbOracleComp.isCostBounded_sample_bind fun r => ih r st hinv
  | querySeen hmem _ ih =>
    rename_i q _ _ _ _
    rw [run_interpret_query_bind, bind_assoc, hHandler]
    split_ifs with hcond
    · have hok := hGuardOk q st hcond
      cases hlook : (cacheOf st).lookup (prefixOf q) with
      | none => exact absurd hlook (lookup_ne_none_of_mem_fst (hinv hok (prefixOf q) hmem))
      | some k' =>
        simp only [pure_bind]
        exact ih _ _ fun _ p hp => by rw [hHitCache]; exact hinv hok p hp
    · simp only [pure_bind]
      exact ih _ _ fun h => by rw [hFailOk] at h; exact Bool.noConfusion h
  | queryFresh _ ih =>
    rename_i q _ _ budget' _
    rw [run_interpret_query_bind, bind_assoc, hHandler]
    split_ifs with hcond
    · have hok := hGuardOk q st hcond
      cases hlook : (cacheOf st).lookup (prefixOf q) with
      | some k' =>
        simp only [pure_bind]
        refine (ih _ _ fun _ p hp => ?_).mono (Nat.le_succ _)
        rw [hHitCache]
        rcases List.mem_cons.mp hp with rfl | htail
        · exact mem_fst_of_lookup_eq_some hlook
        · exact hinv hok p htail
      | none =>
        rw [map_eq_bind_pure_comp, bind_assoc, Nat.add_comm budget' 1]
        refine (ProbOracleComp.IsQueryBounded.query (prefixOf q)).bind fun k' => ?_
        simp only [Function.comp_apply, pure_bind]
        refine ih _ _ fun _ p hp => ?_
        rw [hMissCache]
        rcases List.mem_cons.mp hp with rfl | htail
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hinv hok p htail)
    · simp only [pure_bind]
      exact (ih _ _ fun h => by rw [hFailOk] at h; exact Bool.noConfusion h).mono (Nat.le_succ _)

/-- Shared one-query step bound for discovery-slot handlers (`hybridCPAHandler` and
`slotIntCtxtHandler`). -/
theorem isQueryBounded_slotHandler_step {N₁ K' Q₂ R₂ α : Type} [DecidableEq N₁]
    (cond : Bool) (slots : List (N₁ × Option K')) (n₁ : N₁) (j : ℕ)
    (q₂ : Q₂) (sampleKey' : ProbComp K')
    (fQuery : R₂ → α) (fHit : ℕ → K' → α) (fNewQuery : R₂ → α) (fNewSample : K' → α) (fFail : α) :
    (if cond then
      match lookupSlot slots n₁ with
      | some (idx, some k') => pure (fHit idx k')
      | some (_, none) =>
        fQuery <$> ProbOracleComp.query (spec := fun _ : Q₂ => R₂) q₂
      | none =>
        if slots.length = j then
          fNewQuery <$> ProbOracleComp.query (spec := fun _ : Q₂ => R₂) q₂
        else do
          let k' ← ProbOracleComp.sample sampleKey'
          return fNewSample k'
    else pure fFail).IsQueryBounded 1 := by
  by_cases hcond : cond = true
  · simp only [hcond, ↓reduceIte]
    cases lookupSlot slots n₁ with
    | some val =>
      rcases val with ⟨idx, _ | k'⟩
      · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query q₂)
      · exact .pure _ 1
    | none =>
      by_cases hj : slots.length = j
      · simp only [hj, ↓reduceIte]
        exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query q₂)
      · simp only [hj, ↓reduceIte]
        exact (ProbOracleComp.isCostBounded_sample_bind fun _ => .pure _ 0).mono (Nat.zero_le 1)
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact .pure _ 1

end NonceExtension.Internal

end Protocols.AEAD

end Cslib.Crypto
