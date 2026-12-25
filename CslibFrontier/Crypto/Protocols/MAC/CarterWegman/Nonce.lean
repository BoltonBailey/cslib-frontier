/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.BitString
public import CslibFrontier.Crypto.Computational.MAC
public import CslibFrontier.Crypto.Computational.MAC.Counter
public import CslibFrontier.Crypto.Primitives.UHF.Difference
public import CslibFrontier.Crypto.Protocols.MAC.CarterWegman
public import CslibFrontier.Foundations.Data.BitString.List.Operations
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.BitString.Neg
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.HashFamily.UniformOffset
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Stateful nonce-based Carter–Wegman message authentication codes

This module formalizes Boneh–Shoup Attack Game 7.4 and Theorem 7.10 ([BonehShoup2023], v0.6,
Section 7.5.1, p. 274) for fixed-width words and XOR tags. The PRF reduction replaces the pad
function with a uniform random function. At a reused forgery nonce, the DUF reduction predicts
a digest difference using a key-independent signing transcript. At an unused nonce the forger
must guess a uniform pad. The game rejects transcripts with repeated signing nonces.

The statistical-DUF bounds also give finite-type SUF-CMA and EUF-CMA estimates and the
counter-nonce specialization. Concrete hash instantiations, including Boolean-matrix hashing,
are in `CslibFrontier.Crypto.Protocols.MAC.CarterWegman.Instantiations`.

## Main definitions

* `Cslib.Crypto.Protocols.CarterWegman.nonceDifferenceGuess`,
  `Cslib.Crypto.Protocols.CarterWegman.checkNonceDifference`: predict and check the digest
  difference associated with a reused nonce.
* `Cslib.Crypto.Protocols.CarterWegman.NonceForger`,
  `Cslib.Crypto.Protocols.CarterWegman.nonceFnHandler`,
  `Cslib.Crypto.Protocols.CarterWegman.nonceSimHandler`,
  `Cslib.Crypto.Protocols.CarterWegman.reconstructPadFn`,
  `Cslib.Crypto.Protocols.CarterWegman.checkNonceSUF`,
  `Cslib.Crypto.Protocols.CarterWegman.checkNonceEUF`,
  `Cslib.Crypto.Protocols.CarterWegman.maskedNonceStrongGame`,
  `Cslib.Crypto.Protocols.CarterWegman.maskedNonceGame`,
  `Cslib.Crypto.Protocols.CarterWegman.nonceStrongGame`,
  `Cslib.Crypto.Protocols.CarterWegman.nonceGame`: nonce-based Carter–Wegman handlers, pad
  reconstruction, verification predicates, and experiments (Boneh–Shoup Attack Game 7.4).
* `Cslib.Crypto.Protocols.CarterWegman.carterWegmanValidKey`,
  `Cslib.Crypto.Protocols.CarterWegman.carterWegmanNonceSign?`,
  `Cslib.Crypto.Protocols.CarterWegman.carterWegmanNonceMAC`,
  `Cslib.Crypto.Protocols.CarterWegman.prfNonceToPrfDistinguisher`: canonical key-framing check,
  optional deterministic tagger, word-level `NonceMACScheme` packaging, and `OracleDistinguisher`
  PRF reduction.
* `Cslib.Crypto.Protocols.CarterWegman.nonceToDUF`: the word-level reduction to Attack Game 7.3.

## Main results

* `Cslib.Crypto.PseudorandomFunction.sufCma_carterWegmanNonceMAC_of_computationalDUF`,
  `Cslib.Crypto.Protocols.CarterWegman.sufCmaGame_carterWegmanNonceMAC_toReal_le_computationalDUF`:
  asymptotic security and the quantitative bound of Theorem 7.10 in the word model.
* `Cslib.Crypto.Protocols.CarterWegman.seed_uniform_probOracleComp_checkNonceSUF_le_add_prediction`:
  the ideal-game bound in terms of the transcript's prediction against an independent key.
* `Cslib.Crypto.Protocols.CarterWegman.probOracleComp_uniform_bind_run_interpret_nonceFnHandler`,
  `Cslib.Crypto.Protocols.CarterWegman.uniform_bind_run_interpret_nonceFnHandler`,
  `Cslib.Crypto.Protocols.CarterWegman.seed_uniform_checkNonceSUF_le`,
  `Cslib.Crypto.Protocols.CarterWegman.nonceStrongGame_le_max`,
  `Cslib.Crypto.Protocols.CarterWegman.nonceStrongGame_le`,
  `Cslib.Crypto.Protocols.CarterWegman.nonceGame_le_max`,
  `Cslib.Crypto.Protocols.CarterWegman.nonceGame_le`: ideal random-function simulation and bounds
  (Boneh–Shoup Attack Game 7.4, after Theorem 7.10).
* `Cslib.Crypto.Protocols.CarterWegman.isPPTOn_nonceToDUF`: the strict-PPT certificate for the
  difference-prediction reduction.
* `Cslib.Crypto.Protocols.CarterWegman.differenceGame_eq_bind_checkNonceDifference`: shared
  `UHF.differenceGame` reduction lemma reused by `CarterWegman.RandomNonce`.
* `Cslib.Crypto.Protocols.CarterWegman.carterWegmanValidKey_delimit_append`,
  `Cslib.Crypto.Protocols.CarterWegman.carterWegmanValidKey_eq_true_iff`,
  `Cslib.Crypto.Protocols.CarterWegman.carterWegmanNonceSign?_eq_none_of_invalid`,
  `Cslib.Crypto.Protocols.CarterWegman.carterWegmanNonceMAC_sign_eq_reject_of_invalid`,
  `Cslib.Crypto.Protocols.CarterWegman.carterWegmanNonceMAC_verify_eq_false_of_invalid`:
  canonical key- and tag-framing soundness lemmas for `carterWegmanNonceMAC`.
* `Cslib.Crypto.Protocols.CarterWegman.isOraclePPT_prfNonceToPrfDistinguisher`,
  `Cslib.Crypto.Protocols.CarterWegman.eval_prfRealGame_prfNonceToPrfDistinguisher`,
  `Cslib.Crypto.Protocols.CarterWegman.eval_prfIdealGame_prfNonceToPrfDistinguisher_le`,
  `Cslib.Crypto.Protocols.CarterWegman.sufCmaGame_carterWegmanNonceMAC_toReal_le`: `IsOraclePPT`
  admissibility and quantitative SUF-CMA reduction bounds for `carterWegmanNonceMAC`.
* `Cslib.Crypto.PseudorandomFunction.sufCma_carterWegmanNonceMAC_of_statisticalDUF`:
  the statistical-DUF SUF-CMA bound for a general seed distribution.

## References

* [M. N. Wegman, J. L. Carter, *New Hash Functions and Their Use in Authentication and Set
  Equality*][WegmanCarter1981]
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 7.4–7.5.
-/

public section

namespace Cslib.Crypto.Protocols.CarterWegman

open Cslib.Probability Cslib.Probability.PMF Turing.MultiTapeTM
open scoped NNReal

/-! ### Full nonce-based Carter–Wegman MAC (Boneh–Shoup Attack Game 7.4 and Theorem 7.10) -/

section Nonce

variable {K M N Y : Type} [AddGroup Y]

/-- An adaptive multi-query forger in the nonce-based MAC game ([BonehShoup2023], Section 7.5.1,
Attack Game 7.4, p. 274): it draws private coins `s ← coins`, makes adaptive signing queries
`(m, x) : M × N` (receiving tag `t : Y`), and outputs a candidate forgery
`((m', x'), t') : (M × N) × Y`. -/
structure NonceForger (M N Y : Type) where
  /-- Type of the forger's private coins. -/
  Coins : Type
  /-- Distribution of the forger's private coins. -/
  coins : PMF Coins
  /-- Adaptive oracle program making signing queries `(m, x) : M × N` and outputting a candidate
  forgery `((m', x'), t') : (M × N) × Y`. -/
  forge : Coins → OracleComp (fun _ : M × N => Y) ((M × N) × Y)

/-- Nonce-based Carter–Wegman signing handler driven by a pad function `padFn : N → Y`:
on signing query `q = (m, x)`, compute `t = sign hash k (padFn x) m`, append `(q, t)` to the
query–tag transcript `tr`, and return `t`. -/
@[expose]
noncomputable def nonceFnHandler (hash : K → M → Y) (k : K) (padFn : N → Y) (q : M × N) :
    StateT (List ((M × N) × Y)) PMF Y := fun tr =>
  let t := sign hash k (padFn q.2) q.1
  PMF.pure (t, tr ++ [(q, t)])

/-- Simulated key-independent nonce signing handler: on query `q = (m, x)`, sample a uniform tag
`t ← PMF.uniformOfFintype Y`, append `(q, t)` to the query–tag transcript `tr`, and return `t`. -/
@[expose]
noncomputable def nonceSimHandler [Fintype Y] [Nonempty Y] (q : M × N) :
    StateT (List ((M × N) × Y)) PMF Y := fun tr => do
  let t ← PMF.uniformOfFintype Y
  return (t, tr ++ [(q, t)])

/-- Reconstruct a pad function `N → Y` from a query–tag transcript `tr : List ((M × N) × Y)` and a
background table `table : N → Y`, setting the pad at each queried nonce `x_i` to
`-hash k m_i + t_i` while retaining `table x` at all unqueried nonces `x`. -/
def reconstructPadFn [DecidableEq N] (hash : K → M → Y) (k : K)
    (tr : List ((M × N) × Y)) (table : N → Y) : N → Y :=
  tr.foldl (fun fn ((m, x), t) => Function.update fn x (-hash k m + t)) table

@[simp]
theorem reconstructPadFn_nil [DecidableEq N] (hash : K → M → Y) (k : K) (table : N → Y) :
    reconstructPadFn hash k [] table = table := by rfl

@[simp]
theorem reconstructPadFn_cons [DecidableEq N] (hash : K → M → Y) (k : K)
    (m : M) (x : N) (t : Y) (tr : List ((M × N) × Y)) (table : N → Y) :
    reconstructPadFn hash k (((m, x), t) :: tr) table =
      reconstructPadFn hash k tr (Function.update table x (-hash k m + t)) := by rfl

@[simp]
theorem reconstructPadFn_append_singleton [DecidableEq N] (hash : K → M → Y) (k : K)
    (tr : List ((M × N) × Y)) (m : M) (x : N) (t : Y) (table : N → Y) :
    reconstructPadFn hash k (tr ++ [((m, x), t)]) table =
      Function.update (reconstructPadFn hash k tr table) x (-hash k m + t) := by
  simp [reconstructPadFn]

/-- At any nonce `x` not appearing in `tr`, `reconstructPadFn hash k tr table x = table x`. -/
theorem reconstructPadFn_apply_of_not_mem [DecidableEq N] (hash : K → M → Y) (k : K)
    {tr : List ((M × N) × Y)} {x : N} (hx : x ∉ tr.map (fun ((_, x'), _) => x'))
    (table : N → Y) :
    reconstructPadFn hash k tr table x = table x := by
  induction tr generalizing table with
  | nil => rfl
  | cons e _ ih =>
    rcases e with ⟨⟨_, _⟩, _⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [reconstructPadFn_cons, ih hx.2, Function.update_of_ne hx.1]

private theorem reconstructPadFn_append_update_self [DecidableEq N] (hash : K → M → Y) (k : K)
    (tr : List ((M × N) × Y)) (m : M) (x : N) (t r : Y) (table : N → Y) :
    reconstructPadFn hash k (tr ++ [((m, x), t)]) (Function.update table x r) =
      reconstructPadFn hash k (tr ++ [((m, x), t)]) table := by
  induction tr generalizing table with
  | nil => simp [Function.update_idem]
  | cons e _ ih =>
    rcases e with ⟨⟨_, x'⟩, _⟩
    rcases eq_or_ne x' x with rfl | hne
    · simp [Function.update_idem]
    · simp only [List.cons_append, reconstructPadFn_cons, Function.update_comm hne.symm, ih]

/-- For any entry `((m, x), t) ∈ tr` in a transcript with distinct nonces
`(tr.map (fun ((_, x), _) => x)).Nodup`, `reconstructPadFn` evaluates at `x` to
`-hash k m + t`. -/
theorem reconstructPadFn_apply_of_mem_of_nodup [DecidableEq N] (hash : K → M → Y) (k : K)
    {tr : List ((M × N) × Y)} {m : M} {x : N} {t : Y} (he : ((m, x), t) ∈ tr)
    (hnodup : (tr.map (fun ((_, x), _) => x)).Nodup) (table : N → Y) :
    reconstructPadFn hash k tr table x = -hash k m + t := by
  induction tr generalizing table with
  | nil => contradiction
  | cons _ _ ih =>
    rcases List.mem_cons.mp he with rfl | htl
    · simp [reconstructPadFn_apply_of_not_mem hash k (List.nodup_cons.mp hnodup).1]
    · exact ih htl (List.nodup_cons.mp hnodup).2 _

omit [AddGroup Y] in
private theorem runWith_bind_of_not_nodup {Query : Type} {spec : Query → Type} {α β : Type}
    {oracle : (q : Query) → StateT (List ((M × N) × Y)) PMF (spec q)}
    (happ : ∀ q tr res, res ∈ (oracle q tr).support → ∃ s, res.2 = tr ++ s)
    (prog : ProbOracleComp spec α) {tr : List ((M × N) × Y)}
    (hnot : ¬ (tr.map (fun e => e.1.2)).Nodup)
    (g : α → List ((M × N) × Y) → PMF β) (c : PMF β)
    (hg : ∀ a tr', ¬ (tr'.map (fun e => e.1.2)).Nodup → g a tr' = c) :
    (ProbOracleComp.runWith oracle prog tr).bind (fun res => g res.1 res.2) = c :=
  (PMF.bind_congr_on_support _ _ (fun _ => c) fun ⟨a, tr'⟩ hres =>
    hg a tr' (ProbOracleComp.runWith_invariant oracle (fun s => ¬ (s.map (·.1.2)).Nodup)
      (fun q s hs _ _ ha => fun h => hs ((happ q s _ ha).elim fun _ he =>
        ((by simpa only using he : _ = _) ▸ h).sublist (by simp))) prog tr hnot a tr' hres)).trans
    (PMF.bind_const _ _)

/-- **Multi-query simulation equivalence for `nonceFnHandler` on `ProbOracleComp`**:
for any post-processing `post` that collapses to a constant distribution `c` whenever the transcript
has a repeated nonce (`¬ (tr'.map (fun ((_, x), _) => x)).Nodup`), running `prog` with private coin
flips against `nonceFnHandler hash k (reconstructPadFn hash k tr table)` over
`table ← PMF.uniformOfFintype (N → Y)` has the exact same distribution as running `prog` against the
key-independent `nonceSimHandler` and reconstructing `reconstructPadFn hash k res.2 table` at the
end. -/
theorem probOracleComp_uniform_bind_run_interpret_nonceFnHandler {α β : Type}
    [Fintype N] [DecidableEq N] [Fintype Y] [Nonempty Y] (hash : K → M → Y) (k : K)
    (prog : ProbOracleComp (fun _ : M × N => Y) α) (tr : List ((M × N) × Y))
    (post : α → List ((M × N) × Y) → (N → Y) → PMF β) (c : PMF β)
    (hpost : ∀ a tr' padFn, ¬ (tr'.map (fun ((_, x), _) => x)).Nodup → post a tr' padFn = c) :
    ((PMF.uniformOfFintype (N → Y)).bind fun table =>
      (ProbOracleComp.runWith (nonceFnHandler hash k (reconstructPadFn hash k tr table))
          prog tr).bind
        fun res => post res.1 res.2 (reconstructPadFn hash k tr table)) =
    ((ProbOracleComp.runWith nonceSimHandler prog tr).bind fun res =>
      (PMF.uniformOfFintype (N → Y)).bind fun table =>
        post res.1 res.2 (reconstructPadFn hash k res.2 table)) := by
  have hlhs {p tr₁} (hnot : ¬ (tr₁.map (·.1.2)).Nodup) (padFn) :=
    runWith_bind_of_not_nodup (oracle := nonceFnHandler hash k padFn) (tr := tr₁)
      (fun _ _ _ h => ⟨_, congrArg Prod.snd (by simpa [nonceFnHandler] using h)⟩)
      p hnot (fun a tr' => post a tr' padFn) c fun a tr' => hpost a tr' padFn
  have hrhs {p tr₁} (hnot : ¬ (tr₁.map (·.1.2)).Nodup) :=
    runWith_bind_of_not_nodup (oracle := nonceSimHandler) (tr := tr₁)
      (fun _ _ _ h => by
        supp_cases h [nonceSimHandler] with ⟨_, rfl⟩
        exact ⟨_, rfl⟩)
      p hnot (fun a tr' => (PMF.uniformOfFintype (N → Y)).bind fun table =>
        post a tr' (reconstructPadFn hash k tr' table))
      c fun a tr' h => by simp only [hpost a tr' _ h, PMF.bind_const]
  induction prog using ProbOracleComp.induction generalizing tr with
  | pure a => simp
  | sample_bind m cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
    pmf_swap with i
    exact ih i tr
  | query_bind q cont ih =>
    rcases q with ⟨m, x⟩
    by_cases hnodup : (tr.map (fun e => e.1.2)).Nodup
    · simp only [pmf_norm, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        nonceFnHandler, nonceSimHandler]
      by_cases hx : x ∈ tr.map (fun e => e.1.2)
      · have hnot (t : Y) : ¬ ((tr ++ [((m, x), t)]).map (·.1.2)).Nodup :=
          fun h => (List.nodup_append.mp (by simpa using h)).2.2 x hx x (.head _) rfl
        simp only [fun t => hlhs (p := cont t) (hnot t), fun t => hrhs (p := cont t) (hnot t),
          PMF.bind_const]
      · have hstep (table) :
            reconstructPadFn hash k (tr ++ [((m, x), sign hash k (table x) m)]) table =
              reconstructPadFn hash k tr table := by
          simp [sign, ← reconstructPadFn_apply_of_not_mem hash k hx table]
        conv_lhs =>
          enter [2, table]
          rw [reconstructPadFn_apply_of_not_mem hash k hx table, ← hstep table]
        rw [PMF.bind_uniformOfFintype_update x]
        simp only [Function.update_self, reconstructPadFn_append_update_self]
        conv_rhs => rw [← map_sign_eq_uniform hash k m, PMF.bind_map]
        exact congrArg (PMF.bind _) (funext fun r => ih _ (tr ++ [((m, x), _)]))
    · simp only [hlhs (p := ProbOracleComp.query (m, x) >>= cont) hnodup,
        hrhs (p := ProbOracleComp.query (m, x) >>= cont) hnodup, PMF.bind_const]

/-- **Multi-query simulation equivalence for `nonceFnHandler` under a random function**:
specialization of `probOracleComp_uniform_bind_run_interpret_nonceFnHandler` to deterministic
`OracleComp` programs. -/
theorem uniform_bind_run_interpret_nonceFnHandler {α β : Type} [Fintype N] [DecidableEq N]
    [Fintype Y] [Nonempty Y] (hash : K → M → Y) (k : K)
    (prog : OracleComp (fun _ : M × N => Y) α) (tr : List ((M × N) × Y))
    (post : α → List ((M × N) × Y) → (N → Y) → PMF β) (c : PMF β)
    (hpost : ∀ a tr' padFn, ¬ (tr'.map (fun ((_, x), _) => x)).Nodup → post a tr' padFn = c) :
    ((PMF.uniformOfFintype (N → Y)).bind fun table =>
      ((OracleComp.interpret
        (nonceFnHandler hash k (reconstructPadFn hash k tr table)) prog).run tr).bind
        fun res => post res.1 res.2 (reconstructPadFn hash k tr table)) =
    (((OracleComp.interpret nonceSimHandler prog).run tr).bind fun res =>
      (PMF.uniformOfFintype (N → Y)).bind fun table =>
        post res.1 res.2 (reconstructPadFn hash k res.2 table)) := by
  simpa only [ProbOracleComp.runWith_liftRight, OracleComp.runWith_eq_run_interpret] using
    probOracleComp_uniform_bind_run_interpret_nonceFnHandler hash k (OracleComp.liftRight prog)
      tr post c hpost

variable [DecidableEq M] [DecidableEq N] [DecidableEq Y]

/-- Read the first signing response at the candidate nonce and predict the digest difference
from the two tags. An unused nonce yields no prediction. -/
@[expose] def nonceDifferenceGuess (tr : List ((M × N) × Y)) :
    (M × N) × Y → Option (UHF.DifferenceGuess M Y)
  | ((msg, nonce), tag) =>
    (tr.find? fun ((_, priorNonce), _) => priorNonce == nonce).map fun ((priorMsg, _), priorTag) =>
      { first := priorMsg, second := msg, difference := tag - priorTag }

/-- Check a transcript prediction against the keyed hash, requiring distinct messages. -/
@[expose] def checkNonceDifference (hash : K → M → Y) (k : K) (tr : List ((M × N) × Y))
    (out : (M × N) × Y) : Bool :=
  (nonceDifferenceGuess tr out).any fun guess => guess.check (hash k)

/-- Nonce-based SUF-CMA verification predicate on a query–tag transcript `tr` and pad function
`padFn` ([BonehShoup2023], Section 7.5.1, Attack Game 7.4, p. 274): all signing queries in `tr` used
distinct nonces (`(tr.map (fun ((_, x), _) => x)).Nodup`), the candidate `out = ((m', x'), t')` was
not returned by any signing query (`!tr.contains out`), and
`verify hash k (padFn x') m' t' = true`. -/
@[expose]
def checkNonceSUF (hash : K → M → Y) (k : K) (padFn : N → Y) (tr : List ((M × N) × Y))
    (out : (M × N) × Y) : Bool :=
  let ((m', x'), t') := out
  decide (tr.map (fun ((_, x), _) => x)).Nodup &&
    !tr.contains out &&
    verify hash k (padFn x') m' t'

/-- Nonce-based EUF-CMA (message-freshness) verification predicate on a query–tag transcript `tr`
and pad function `padFn`: all signing queries in `tr` used distinct nonces, the message
`m'` was never queried (`!(tr.map (fun ((m, _), _) => m)).contains m'`), and
`verify hash k (padFn x') m' t' = true`. -/
def checkNonceEUF (hash : K → M → Y) (k : K) (padFn : N → Y) (tr : List ((M × N) × Y))
    (out : (M × N) × Y) : Bool :=
  let ((m', x'), t') := out
  decide (tr.map (fun ((_, x), _) => x)).Nodup &&
    !(tr.map (fun ((m, _), _) => m)).contains m' &&
    verify hash k (padFn x') m' t'

/-- Global message freshness (`checkNonceEUF`) implies pair freshness (`checkNonceSUF`). -/
theorem checkNonceEUF_imp_checkNonceSUF (hash : K → M → Y) (k : K) (padFn : N → Y)
    (tr : List ((M × N) × Y)) (out : (M × N) × Y) :
    checkNonceEUF hash k padFn tr out = true → checkNonceSUF hash k padFn tr out = true := by
  simpa only [checkNonceEUF, checkNonceSUF, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map] using
    fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, fun hout => h2 ⟨_, hout, rfl⟩⟩, h3⟩

/-- After reconstructing the pad from a transcript with distinct nonces, an accepted forgery
at a previously used nonce predicts the digest difference between two distinct messages. -/
theorem difference_of_checkNonceSUF_reusedNonce (hash : K → M → Y) (k : K)
    (tr : List ((M × N) × Y)) (table : N → Y) {m m' : M} {x : N} {t t' : Y}
    (he : ((m, x), t) ∈ tr)
    (hcheck : checkNonceSUF hash k (reconstructPadFn hash k tr table) tr ((m', x), t') = true) :
    m' ≠ m ∧ hash k m' - hash k m = t' - t := by
  simp only [checkNonceSUF, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, decide_eq_true_iff, verify_eq_true_iff] at hcheck
  rw [reconstructPadFn_apply_of_mem_of_nodup hash k he hcheck.1.1] at hcheck
  exact ⟨fun h => hcheck.1.2 ((by simpa [h] using hcheck.2 : t = t') ▸ h ▸ he),
    (add_recovered_offset_eq_iff (hash k m) (hash k m') t t').mp hcheck.2⟩

/-- The nonce-based Carter–Wegman SUF-CMA experiment under an arbitrary pad-function distribution
`rfDist : PMF (N → Y)`. -/
noncomputable def maskedNonceStrongGame (seed : PMF K) (rfDist : PMF (N → Y))
    (hash : K → M → Y) (forger : NonceForger M N Y) : PMF Bool := do
  let k ← seed
  let rf ← rfDist
  let s ← forger.coins
  let res ← (OracleComp.interpret (nonceFnHandler hash k rf) (forger.forge s)).run []
  return checkNonceSUF hash k rf res.2 res.1

/-- Equation lemma unfolding `maskedNonceStrongGame`. -/
theorem maskedNonceStrongGame_eq (seed : PMF K) (rfDist : PMF (N → Y))
    (hash : K → M → Y) (forger : NonceForger M N Y) :
    maskedNonceStrongGame seed rfDist hash forger = do
      let k ← seed
      let rf ← rfDist
      let s ← forger.coins
      let res ← (OracleComp.interpret (nonceFnHandler hash k rf) (forger.forge s)).run []
      return checkNonceSUF hash k rf res.2 res.1 := by rfl

/-- The nonce-based Carter–Wegman EUF-CMA (message-freshness) experiment under an arbitrary
pad-function distribution `rfDist : PMF (N → Y)`. -/
noncomputable def maskedNonceGame (seed : PMF K) (rfDist : PMF (N → Y))
    (hash : K → M → Y) (forger : NonceForger M N Y) : PMF Bool := do
  let k ← seed
  let rf ← rfDist
  let s ← forger.coins
  let res ← (OracleComp.interpret (nonceFnHandler hash k rf) (forger.forge s)).run []
  return checkNonceEUF hash k rf res.2 res.1

/-- Monotonicity from message-freshness (`maskedNonceGame`) to triple-freshness
(`maskedNonceStrongGame`). -/
theorem maskedNonceGame_le_maskedNonceStrongGame (seed : PMF K) (rfDist : PMF (N → Y))
    (hash : K → M → Y) (forger : NonceForger M N Y) :
    Pr[maskedNonceGame seed rfDist hash forger] ≤
      Pr[maskedNonceStrongGame seed rfDist hash forger] :=
  ENNReal.toReal_mono (PMF.apply_ne_top _ _) <|
    bind_apply_mono_on_support seed true fun k _ =>
      bind_apply_mono_on_support rfDist true fun rf _ =>
        bind_apply_mono_on_support forger.coins true fun s _ =>
          map_true_mono ((OracleComp.interpret (nonceFnHandler hash k rf) (forger.forge s)).run [])
            fun res _ => checkNonceEUF_imp_checkNonceSUF hash k rf res.2 res.1

variable [Fintype N] [Fintype Y] [Nonempty Y]

/-- A candidate at an unused nonce must guess the independent uniform pad. This bound on the
ideal verification step uses no assumption on the hash family. -/
theorem seed_uniform_checkNonceSUF_freshNonce_le (seed : PMF K) (hash : K → M → Y)
    (tr : List ((M × N) × Y)) {m : M} {x : N} {t : Y}
    (hx : x ∉ tr.map (fun ((_, nonce), _) => nonce)) :
    Pr[seed.bind fun k =>
      (PMF.uniformOfFintype (N → Y)).bind fun table =>
        PMF.pure (checkNonceSUF hash k (reconstructPadFn hash k tr table) tr ((m, x), t))] ≤
      (Fintype.card Y : ℝ)⁻¹ := by
  refine (ENNReal.toReal_mono
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Y)))) <|
    bind_apply_le_on_support seed fun k _ =>
      (bind_apply_mono_on_support (PMF.uniformOfFintype (N → Y))
        (g := fun table => PMF.pure (verify hash k (table x) m t)) true fun table _ => by
          simp only [checkNonceSUF, reconstructPadFn_apply_of_not_mem hash k hx]
          cases decide (tr.map (·.1.2)).Nodup && !tr.contains ((m, x), t) <;> simp).trans_eq (by
        rw [PMF.bind_uniformOfFintype_update x]
        simp only [Function.update_self, PMF.bind_const]
        ennreal_to_real
        exact uniform_bind_verify_apply_true hash k m t)).trans_eq (by simp)

private theorem seed_uniform_checkNonceSUF_reusedNonce_le_prediction (seed : PMF K)
    (hash : K → M → Y) (tr : List ((M × N) × Y)) (out : (M × N) × Y)
    (hx : out.1.2 ∈ tr.map (fun e => e.1.2)) :
    (seed.bind fun k =>
      (PMF.uniformOfFintype (N → Y)).bind fun table =>
        PMF.pure (checkNonceSUF hash k (reconstructPadFn hash k tr table) tr out)) true ≤
      (seed.bind fun k => PMF.pure (checkNonceDifference hash k tr out)) true :=
  bind_apply_mono_on_support seed true fun k _ => by
    simpa only [PMF.map, Function.comp_def, PMF.bind_const] using
      map_true_mono (PMF.uniformOfFintype (N → Y))
        (F := fun _ => checkNonceDifference hash k tr out) fun table _ hcheck => by
          obtain ⟨⟨m', x'⟩, t'⟩ := out
          cases hfind : tr.find? (fun ((_, priorNonce), _) => priorNonce == x') with
          | none =>
            exact (List.mem_map.mp hx).elim fun e ⟨he, h⟩ =>
              absurd (beq_iff_eq.mpr h) (List.find?_eq_none.mp hfind e he)
          | some e =>
            obtain ⟨⟨m, x⟩, t⟩ := e
            obtain rfl : x = x' := beq_iff_eq.mp (by simpa using List.find?_some hfind)
            obtain ⟨hne, hdiff⟩ := difference_of_checkNonceSUF_reusedNonce hash k tr table
              (List.mem_of_find?_eq_some hfind) hcheck
            simp [checkNonceDifference, nonceDifferenceGuess, hfind, UHF.DifferenceGuess.check,
              hne.symm, hdiff]

/-- Given a fixed transcript and candidate, ideal verification either guesses a fresh pad or
predicts a digest difference. The prediction is tested under the seed distribution without access
to the independent pad table. -/
theorem seed_uniform_checkNonceSUF_le_add_prediction (seed : PMF K) (hash : K → M → Y)
    (tr : List ((M × N) × Y)) (out : (M × N) × Y) :
    Pr[seed.bind fun k =>
      (PMF.uniformOfFintype (N → Y)).bind fun table =>
        PMF.pure (checkNonceSUF hash k (reconstructPadFn hash k tr table) tr out)] ≤
      Pr[seed.bind fun k => PMF.pure (checkNonceDifference hash k tr out)] +
        (Fintype.card Y : ℝ)⁻¹ :=
  if hx : out.1.2 ∈ tr.map (fun e => e.1.2) then
    (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (seed_uniform_checkNonceSUF_reusedNonce_le_prediction seed hash tr out hx)).trans
      (le_add_of_nonneg_right (by positivity))
  else
    (seed_uniform_checkNonceSUF_freshNonce_le seed hash tr hx).trans
      (le_add_of_nonneg_left ENNReal.toReal_nonneg)

/-- Under `IsDeltaUniversalHash seed hash ε`, for any fixed transcript `tr` and candidate forgery
`out = ((m', x'), t')`, the probability over `k ← seed` and `table ← PMF.uniformOfFintype (N → Y)`
that `checkNonceSUF hash k (reconstructPadFn hash k tr table) tr out = true` is at most
`max (ε : ℝ) (Fintype.card Y : ℝ)⁻¹`: at most `ε` when `x'` is an issued nonce in `tr`, and at
most `(Fintype.card Y : ℝ)⁻¹` when `x'` is an unissued nonce. -/
theorem seed_uniform_checkNonceSUF_le {seed : PMF K} {hash : K → M → Y} {ε : ℝ≥0}
    (hh : IsDeltaUniversalHash seed hash ε)
    (tr : List ((M × N) × Y)) (out : (M × N) × Y) :
    Pr[seed.bind fun k =>
      (PMF.uniformOfFintype (N → Y)).bind fun table =>
        PMF.pure (checkNonceSUF hash k (reconstructPadFn hash k tr table) tr out)] ≤
      max (ε : ℝ) (Fintype.card Y : ℝ)⁻¹ := by
  by_cases hx : out.1.2 ∈ tr.map (fun e => e.1.2)
  · refine (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (seed_uniform_checkNonceSUF_reusedNonce_le_prediction seed hash tr out hx)).trans
      (le_trans ?_ (le_max_left (ε : ℝ) _))
    cases hguess : nonceDifferenceGuess tr out with
    | none => simp [checkNonceDifference, hguess]
    | some g =>
      by_cases hne : g.first ≠ g.second
      · simp only [checkNonceDifference, hguess, Option.any_some, UHF.DifferenceGuess.check,
          PMF.bind_pure_decide_apply_true]
        rw [show {k | g.first ≠ g.second ∧ hash k g.second - hash k g.first = g.difference} =
            {k | hash k g.second - hash k g.first = g.difference} from
          Set.ext fun _ => and_iff_right hne]
        ennreal_to_real using hh g.second g.first hne.symm g.difference
      · simp [checkNonceDifference, hguess, UHF.DifferenceGuess.check, hne]
  · exact (seed_uniform_checkNonceSUF_freshNonce_le seed hash tr hx).trans (le_max_right _ _)

private theorem seed_uniform_probOracleComp_checkNonceSUF_eq_simulated {α : Type}
    (seed : PMF K) (hash : K → M → Y)
    (prog : ProbOracleComp (fun _ : M × N => Y) α) (out : α → (M × N) × Y) :
    (seed.bind fun k =>
      (PMF.uniformOfFintype (N → Y)).bind fun rf =>
        (ProbOracleComp.runWith (nonceFnHandler hash k rf) prog []).bind
          fun res => PMF.pure (checkNonceSUF hash k rf res.2 (out res.1))) =
      ((ProbOracleComp.runWith nonceSimHandler prog []).bind fun res =>
        seed.bind fun k =>
          (PMF.uniformOfFintype (N → Y)).bind fun table =>
            PMF.pure (checkNonceSUF hash k (reconstructPadFn hash k res.2 table)
              res.2 (out res.1))) := by
  simp only [fun k => by
    simpa only [reconstructPadFn_nil] using
      probOracleComp_uniform_bind_run_interpret_nonceFnHandler hash k prog []
        (fun a tr padFn => PMF.pure (checkNonceSUF hash k padFn tr (out a))) (PMF.pure false)
        (fun a tr padFn hnot => by simp [checkNonceSUF, hnot])]
  pmf_hoist (ProbOracleComp.runWith nonceSimHandler prog [])

private theorem seed_uniform_probOracleComp_checkNonceSUF_le_max {α : Type}
    {seed : PMF K} {hash : K → M → Y} {ε : ℝ≥0} (hh : IsDeltaUniversalHash seed hash ε)
    (prog : ProbOracleComp (fun _ : M × N => Y) α) (out : α → (M × N) × Y) :
    Pr[seed.bind fun k =>
      (PMF.uniformOfFintype (N → Y)).bind fun rf =>
        (ProbOracleComp.runWith (nonceFnHandler hash k rf) prog []).bind
          fun res => PMF.pure (checkNonceSUF hash k rf res.2 (out res.1))] ≤
      max (ε : ℝ) (Fintype.card Y : ℝ)⁻¹ := by
  rw [seed_uniform_probOracleComp_checkNonceSUF_eq_simulated]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (bind_apply_le_on_support _ fun ⟨a, tr⟩ _ => by
      ennreal_to_real
      exact seed_uniform_checkNonceSUF_le hh tr (out a))

/-- In the ideal nonce-based Carter–Wegman game, acceptance is bounded by the probability of
predicting a hash difference using the key-independent signing transcript plus the probability
of guessing an independent pad at a fresh nonce. The game rejects transcripts with repeated
signing nonces. This is the ideal-game step toward [BonehShoup2023], v0.6, Theorem 7.10
(§7.5.1, p. 274). -/
theorem seed_uniform_probOracleComp_checkNonceSUF_le_add_prediction {α : Type}
    (seed : PMF K) (hash : K → M → Y)
    (prog : ProbOracleComp (fun _ : M × N => Y) α) (out : α → (M × N) × Y) :
    Pr[seed.bind fun k =>
      (PMF.uniformOfFintype (N → Y)).bind fun rf =>
        (ProbOracleComp.runWith (nonceFnHandler hash k rf) prog []).bind
          fun res => PMF.pure (checkNonceSUF hash k rf res.2 (out res.1))] ≤
      Pr[(ProbOracleComp.runWith nonceSimHandler prog []).bind fun res =>
        seed.bind fun k => PMF.pure (checkNonceDifference hash k res.2 (out res.1))] +
          (Fintype.card Y : ℝ)⁻¹ := by
  rw [seed_uniform_probOracleComp_checkNonceSUF_eq_simulated]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast]
  exact bind_apply_le_add_const_on_support _ true fun res _ => by
    ennreal_to_real
    exact seed_uniform_checkNonceSUF_le_add_prediction seed hash res.2 (out res.1)

/-- The ideal nonce-based Carter–Wegman SUF-CMA experiment ([BonehShoup2023], Section 7.5.1,
Attack Game 7.4 and Theorem 7.10, p. 274) under a truly random function
`rf ← PMF.uniformOfFintype (N → Y)`. -/
noncomputable def nonceStrongGame (seed : PMF K) (hash : K → M → Y)
    (forger : NonceForger M N Y) : PMF Bool :=
  maskedNonceStrongGame seed (PMF.uniformOfFintype (N → Y)) hash forger

/-- Equation lemma unfolding `nonceStrongGame` into `maskedNonceStrongGame`. -/
theorem nonceStrongGame_eq (seed : PMF K) (hash : K → M → Y) (forger : NonceForger M N Y) :
    nonceStrongGame seed hash forger =
      maskedNonceStrongGame seed (PMF.uniformOfFintype (N → Y)) hash forger := by rfl

/-- The ideal nonce-based Carter–Wegman EUF-CMA (message-freshness) experiment implied by the SUF
game (`nonceStrongGame`) under a truly random function `rf ← PMF.uniformOfFintype (N → Y)`. -/
noncomputable def nonceGame (seed : PMF K) (hash : K → M → Y)
    (forger : NonceForger M N Y) : PMF Bool :=
  maskedNonceGame seed (PMF.uniformOfFintype (N → Y)) hash forger

/-- Monotonicity from the message-freshness variant (`nonceGame`) to `nonceStrongGame`. -/
theorem nonceGame_le_nonceStrongGame (seed : PMF K) (hash : K → M → Y)
    (forger : NonceForger M N Y) :
    Pr[nonceGame seed hash forger] ≤ Pr[nonceStrongGame seed hash forger] :=
  maskedNonceGame_le_maskedNonceStrongGame seed (PMF.uniformOfFintype (N → Y)) hash forger

/-- **Ideal nonce-based Carter–Wegman SUF-CMA security (`max` bound)**, a step of the proof of
[BonehShoup2023], Theorem 7.10 (Section 7.5.1, p. 274), with a truly random function in place of
the PRF: under `IsDeltaUniversalHash seed hash ε`, every adaptive `NonceForger` wins
`nonceStrongGame` with probability at most `max (ε : ℝ) (Fintype.card Y : ℝ)⁻¹`. -/
theorem nonceStrongGame_le_max {seed : PMF K} {hash : K → M → Y} {ε : ℝ≥0}
    (hh : IsDeltaUniversalHash seed hash ε) (forger : NonceForger M N Y) :
    Pr[nonceStrongGame seed hash forger] ≤ max (ε : ℝ) (Fintype.card Y : ℝ)⁻¹ := by
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  simp only [pmf_norm, nonceStrongGame, maskedNonceStrongGame]
  pmf_hoist forger.coins
  exact bind_apply_le_on_support forger.coins fun s _ => by
    ennreal_to_real
    simpa only [ProbOracleComp.runWith_liftRight, OracleComp.runWith_eq_run_interpret, id_eq] using
      seed_uniform_probOracleComp_checkNonceSUF_le_max hh (OracleComp.liftRight (forger.forge s)) id

/-- **Ideal nonce-based Carter–Wegman SUF-CMA security (`+` bound)**, a step of the proof of
[BonehShoup2023], Theorem 7.10 (Section 7.5.1, p. 274), with a truly random function in place of
the PRF: winning probability is at most `(ε : ℝ) + (Fintype.card Y : ℝ)⁻¹`. -/
theorem nonceStrongGame_le {seed : PMF K} {hash : K → M → Y} {ε : ℝ≥0}
    (hh : IsDeltaUniversalHash seed hash ε) (forger : NonceForger M N Y) :
    Pr[nonceStrongGame seed hash forger] ≤ (ε : ℝ) + (Fintype.card Y : ℝ)⁻¹ :=
  (nonceStrongGame_le_max hh forger).trans
    (max_le_add_of_nonneg (NNReal.coe_nonneg _) (inv_nonneg.mpr (Nat.cast_nonneg _)))

/-- **Ideal nonce-based Carter–Wegman EUF-CMA (message-freshness) security (`max` bound)**. -/
theorem nonceGame_le_max {seed : PMF K} {hash : K → M → Y} {ε : ℝ≥0}
    (hh : IsDeltaUniversalHash seed hash ε) (forger : NonceForger M N Y) :
    Pr[nonceGame seed hash forger] ≤ max (ε : ℝ) (Fintype.card Y : ℝ)⁻¹ :=
  (nonceGame_le_nonceStrongGame seed hash forger).trans (nonceStrongGame_le_max hh forger)

/-- **Ideal nonce-based Carter–Wegman EUF-CMA (message-freshness) security (`+` bound)**. -/
theorem nonceGame_le {seed : PMF K} {hash : K → M → Y} {ε : ℝ≥0}
    (hh : IsDeltaUniversalHash seed hash ε) (forger : NonceForger M N Y) :
    Pr[nonceGame seed hash forger] ≤ (ε : ℝ) + (Fintype.card Y : ℝ)⁻¹ :=
  (nonceGame_le_nonceStrongGame seed hash forger).trans (nonceStrongGame_le hh forger)

/-- Canonical key-framing check for `carterWegmanNonceMAC`: returns `true` iff `sk` equals
`encProd encBits encBits (undelimit sk, dropDelimited sk)`. -/
@[expose] def carterWegmanValidKey (sk : List Bool) : Bool :=
  encProd encBits encBits (undelimit sk, dropDelimited sk) == sk

/-- Every delimited key pair `delimit k ++ prfKey` (i.e., `encProd encBits encBits (k, prfKey)`)
satisfies `carterWegmanValidKey`. -/
@[simp] theorem carterWegmanValidKey_delimit_append (k prfKey : List Bool) :
    carterWegmanValidKey (delimit k ++ prfKey) = true := by
  simp [carterWegmanValidKey]

/-- `carterWegmanValidKey sk = true` iff `sk` equals the canonical `encProd encBits encBits`
framing of its decoded components. -/
theorem carterWegmanValidKey_eq_true_iff (sk : List Bool) :
    carterWegmanValidKey sk = true ↔
      encProd encBits encBits (undelimit sk, dropDelimited sk) = sk := by
  simp [carterWegmanValidKey]

/-- Deterministic nonce-based Carter-Wegman tag computation returning `Option (List Bool)`:
returns `none` on non-canonical secret keys (`!carterWegmanValidKey sk`) or length-mismatched
messages or nonces, and `some` of the `n`-bit XOR tag (`n = (dropDelimited sk).length`)
otherwise. -/
@[expose] def carterWegmanNonceSign? (msgLen : ℕ → ℕ)
    (hash : ℕ → List Bool → List Bool → List Bool)
    (family : List Bool → List Bool → List Bool)
    (sk msg nonce : List Bool) : Option (List Bool) :=
  let k := undelimit sk
  let prfKey := dropDelimited sk
  let n := prfKey.length
  if carterWegmanValidKey sk && (msg.length == msgLen n) && (nonce.length == n) then
    some (BitString.listXor n [hash n k msg, (prfOracle family n prfKey nonce).take n])
  else
    none

/-- `carterWegmanNonceSign?` returns `none` whenever `sk` is non-canonical or the message or nonce
length does not match `(msgLen n, n)` where `n = (dropDelimited sk).length`. -/
theorem carterWegmanNonceSign?_eq_none_of_invalid (msgLen : ℕ → ℕ)
    (hash : ℕ → List Bool → List Bool → List Bool)
    (family : List Bool → List Bool → List Bool)
    (sk msg nonce : List Bool)
    (hbad : carterWegmanValidKey sk = false ∨
      msg.length ≠ msgLen (dropDelimited sk).length ∨
      nonce.length ≠ (dropDelimited sk).length) :
    carterWegmanNonceSign? msgLen hash family sk msg nonce = none := by
  dsimp only [carterWegmanNonceSign?]
  rcases hbad with hsk | hmsg | hnonce
  · simp [hsk]
  · simp [hmsg]
  · simp [hnonce]

private theorem computableInPolyTime_carterWegmanValidKey :
    ComputableInPolyTime carterWegmanValidKey encBits encBool :=
  (ComputableInPolyTime.encoding_comp (by fun_prop)).beq ComputableInPolyTime.id'

private theorem isPPTOn_carterWegmanNonceSign {msgLen : ℕ → ℕ}
    {hash : ℕ → List Bool → List Bool → List Bool} {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    IsPPTOn encBitsTriple encBits (fun p =>
      (pure (Cslib.Encoding.encOption encBits
        (carterWegmanNonceSign? msgLen hash family p.1 p.2.1 p.2.2)) : ProbComp (List Bool))) := by
  have hvk := computableInPolyTime_carterWegmanValidKey
  have hEq :
      (fun p : List Bool × List Bool × List Bool =>
        (pure (Cslib.Encoding.encOption encBits
          (carterWegmanNonceSign? msgLen hash family p.1 p.2.1 p.2.2)) : ProbComp (List Bool))) =
      (fun p : List Bool × List Bool × List Bool =>
        pure (if carterWegmanValidKey p.1 &&
            (p.2.1.length == msgLen (dropDelimited p.1).length) &&
            (p.2.2.length == (dropDelimited p.1).length) then
          true :: BitString.listXor (dropDelimited p.1).length
            [hash (dropDelimited p.1).length (undelimit p.1) p.2.1,
              (prfOracle family (dropDelimited p.1).length (dropDelimited p.1) p.2.2).take
                (dropDelimited p.1).length]
        else
          [false])) := by
    funext p
    dsimp only [carterWegmanNonceSign?]
    split_ifs <;> rfl
  rw [hEq]
  realize_ppt

private theorem computableInPolyTime_carterWegmanNonceVerify {msgLen : ℕ → ℕ}
    {hash : ℕ → List Bool → List Bool → List Bool} {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime
      (fun p : List Bool × List Bool × List Bool × List Bool =>
        match carterWegmanNonceSign? msgLen hash family p.1 p.2.1 p.2.2.1 with
        | some rawTag => Cslib.Encoding.encOption encBits (some rawTag) == p.2.2.2
        | none => false)
      (encProd encBits encBitsTriple) encBool := by
  have hvk := computableInPolyTime_carterWegmanValidKey
  have hEq :
      (fun p : List Bool × List Bool × List Bool × List Bool =>
        match carterWegmanNonceSign? msgLen hash family p.1 p.2.1 p.2.2.1 with
        | some rawTag => Cslib.Encoding.encOption encBits (some rawTag) == p.2.2.2
        | none => false) =
      (fun p : List Bool × List Bool × List Bool × List Bool =>
        carterWegmanValidKey p.1 &&
          (p.2.1.length == msgLen (dropDelimited p.1).length) &&
          (p.2.2.1.length == (dropDelimited p.1).length) &&
          (true :: BitString.listXor (dropDelimited p.1).length
            [hash (dropDelimited p.1).length (undelimit p.1) p.2.1,
              (prfOracle family (dropDelimited p.1).length (dropDelimited p.1) p.2.2.1).take
                (dropDelimited p.1).length] == p.2.2.2)) := by
    funext p
    dsimp only [carterWegmanNonceSign?]
    split_ifs with hc <;> simp [hc, Cslib.Encoding.encOption_some]
  rw [hEq]
  realize_ppt

/-- **Computational nonce-based Carter-Wegman MAC (`NonceMACScheme`)**
([BonehShoup2023], Section 7.5.1, Attack Game 7.4 and Theorem 7.10, p. 274):
given a polynomial-time message-length schedule `msgLen : ℕ → ℕ`, a strict-PPT hash-key sampler
`seed : ℕ → ProbComp (List Bool)`, a polynomial-time hash evaluator
`hash : ℕ → List Bool → List Bool → List Bool`, and a polynomial-time PRF family
`family : List Bool → List Bool → List Bool`:
* `keyGen n` samples `k ← seed n` and `prfKey ← BitString.sampleList n`, returning the framed pair
  `encProd encBits encBits (k, prfKey)`.
* `sign sk msg nonce` evaluates `carterWegmanNonceSign? msgLen hash family sk msg nonce` and
  encodes the result with `Cslib.Encoding.encOption encBits`: when `carterWegmanValidKey sk`,
  `msg.length == msgLen n`, and `nonce.length == n` (`n := (dropDelimited sk).length`), it returns
  the `(n + 1)`-bit framed tag
  `true :: BitString.listXor n [hash n k msg, (prfOracle family n prfKey nonce).take n]`, and
  otherwise it returns the explicit rejection sentinel `[false]`.
* `verify sk msg nonce tag` checks `carterWegmanNonceSign? msgLen hash family sk msg nonce` and
  accepts iff it produces `some rawTag` with `true :: rawTag == tag`. In particular, non-canonical
  keys, unframed or empty tags `[]`, and rejection sentinels `[false]` are always rejected. At
  security parameter `n = 0`, canonical keys `encProd encBits encBits (k, [])` have `0`-bit
  payload tags framed as `[true]`, matching `NonceMACScheme.verify_sign` and the `(2 ^ 0)⁻¹ = 1`
  security bound. -/
@[expose] noncomputable def carterWegmanNonceMAC (msgLen : ℕ → ℕ)
    (seed : ℕ → ProbComp (List Bool))
    (hash : ℕ → List Bool → List Bool → List Bool)
    (family : List Bool → List Bool → List Bool)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits) : NonceMACScheme where
  msgLen := msgLen
  nonceLen n := n
  msgLen_polyTime := hmsgLen
  nonceLen_polyTime := by fun_prop
  keyGen := carterWegmanKeyGen seed
  sign sk msg nonce :=
    pure (Cslib.Encoding.encOption encBits (carterWegmanNonceSign? msgLen hash family sk msg nonce))
  verify sk msg nonce tag :=
    match carterWegmanNonceSign? msgLen hash family sk msg nonce with
    | some rawTag => Cslib.Encoding.encOption encBits (some rawTag) == tag
    | none => false
  keyGen_ppt := isPPTOn_carterWegmanKeyGen hseed
  sign_ppt := by exact isPPTOn_carterWegmanNonceSign hmsgLen hhash hfamily
  verify_polyTime := by exact computableInPolyTime_carterWegmanNonceVerify hmsgLen hhash hfamily
  verify_sign := by
    intro n sk hsk msg hmsg nonce hnonce tag htag
    simp only [carterWegmanKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsk
    rcases hsk with ⟨k, -, prfKey, hprfKey, rfl⟩
    have hprfLen : prfKey.length = n := BitString.length_of_mem_support_uniformList hprfKey
    simp only [carterWegmanNonceSign?, encProd_apply, encBits_apply,
      carterWegmanValidKey_delimit_append, dropDelimited_delimit_append, hprfLen, hmsg, hnonce,
      beq_self_eq_true, Bool.and_self, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at htag ⊢
    subst htag
    simp

/-- On any non-canonical secret key or length-mismatched message or nonce,
`carterWegmanNonceMAC.sign` emits the explicit rejection sentinel `[false]`
(`Cslib.Encoding.encOption encBits none`), never the empty word `[]` and never a valid framed
tag `true :: _`. -/
theorem carterWegmanNonceMAC_sign_eq_reject_of_invalid (msgLen : ℕ → ℕ)
    (seed : ℕ → ProbComp (List Bool))
    (hash : ℕ → List Bool → List Bool → List Bool)
    (family : List Bool → List Bool → List Bool)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (sk msg nonce : List Bool)
    (hbad : carterWegmanValidKey sk = false ∨
      msg.length ≠ msgLen (dropDelimited sk).length ∨
      nonce.length ≠ (dropDelimited sk).length) :
    (carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily).sign
      sk msg nonce = pure [false] := by
  simp only [carterWegmanNonceMAC,
    carterWegmanNonceSign?_eq_none_of_invalid msgLen hash family sk msg nonce hbad,
    Cslib.Encoding.encOption_none]

/-- `carterWegmanNonceMAC.verify` returns `false` whenever `sk` fails canonical key framing,
the message or nonce length does not match `(msgLen n, n)` (`n = (dropDelimited sk).length`),
or `tag` does not begin with the canonical `true` tag-framing bit. -/
theorem carterWegmanNonceMAC_verify_eq_false_of_invalid (msgLen : ℕ → ℕ)
    (seed : ℕ → ProbComp (List Bool))
    (hash : ℕ → List Bool → List Bool → List Bool)
    (family : List Bool → List Bool → List Bool)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (sk msg nonce tag : List Bool)
    (hbad : carterWegmanValidKey sk = false ∨
      msg.length ≠ msgLen (dropDelimited sk).length ∨
      nonce.length ≠ (dropDelimited sk).length ∨
      tag.head? ≠ some true) :
    (carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily).verify
      sk msg nonce tag = false := by
  simp only [carterWegmanNonceMAC]
  rcases hbad with hsk | hmsg | hnonce | htag
  · rw [carterWegmanNonceSign?_eq_none_of_invalid _ _ _ _ _ _ (.inl hsk)]
  · rw [carterWegmanNonceSign?_eq_none_of_invalid _ _ _ _ _ _ (.inr (.inl hmsg))]
  · rw [carterWegmanNonceSign?_eq_none_of_invalid _ _ _ _ _ _ (.inr (.inr hnonce))]
  · cases carterWegmanNonceSign? msgLen hash family sk msg nonce with
    | none => rfl
    | some rawTag =>
      cases tag with
      | nil => rfl
      | cons b bs =>
        simp only [List.head?_cons] at htag
        cases b
        · simp [Cslib.Encoding.encOption_some]
        · exact absurd rfl htag

private def cwNonceLogHandler (msgLen : ℕ → ℕ) (hash : ℕ → List Bool → List Bool → List Bool)
    (n : ℕ) (k : List Bool) (request : Unit × List Bool) :
    StateT (List NonceTaggedMessage) (FunctionOracleComp Unit) (List Bool) :=
  fun queriedTriples =>
    let msg := undelimit request.2
    let nonce := dropDelimited request.2
    if (msg.length == msgLen n) && (nonce.length == n) then
      (fun pad =>
        let tag := true :: BitString.listXor n [hash n k msg, pad]
        (tag, ⟨⟨msg, nonce⟩, tag⟩ :: queriedTriples)) <$>
        (List.take n <$> ProbOracleComp.query ((), nonce))
    else
      pure ([], queriedTriples)

/-- Oracle reduction turning an adaptive word-level `NonceMACForger` into an `OracleDistinguisher`
for the PRF security game ([BonehShoup2023], Section 7.5.1, Theorem 7.10, p. 274) via
`prfLogDistinguisher`. -/
def prfNonceToPrfDistinguisher (msgLen : ℕ → ℕ) (seed : ℕ → ProbComp (List Bool))
    (hash : ℕ → List Bool → List Bool → List Bool) (adversary : NonceMACForger) :
    OracleDistinguisher :=
  prfLogDistinguisher seed (cwNonceLogHandler msgLen hash) adversary
    (fun (cand, _) => cand.nonce)
    (fun n k (cand, tr) pad =>
      (cand.msg.length == msgLen n) && (cand.nonce.length == n) &&
        decide (tr.map (·.nonce)).Nodup && !tr.contains cand &&
        (true :: BitString.listXor n [hash n k cand.msg, pad] == cand.tag))

/-- `prfNonceToPrfDistinguisher` is uniformly strict oracle-PPT (`IsOraclePPT encBool`) whenever
`msgLen`, `seed`, `hash`, and `adversary` are uniformly polynomial-time / strict PPT. -/
theorem isOraclePPT_prfNonceToPrfDistinguisher
    {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool} {adversary : NonceMACForger}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    IsOraclePPT encBool (prfNonceToPrfDistinguisher msgLen seed hash adversary) :=
  isOraclePPT_prfLogDistinguisher (encOp := encFinite Unit) (encEntry := encNonceTaggedMessage)
    hseed hadversary (by realize_ppt [cwNonceLogHandler])
    (fun caller query => 2 * caller.1.1 + 4 * query.length + 16) (by fun_prop)
    (fun np k req _ _ h => by
      dsimp only [cwNonceLogHandler] at h
      have hsplit := length_undelimit_add_dropDelimited_le req.2
      split at h
      · supp_cases h with ⟨pad, -, rfl⟩
        exact ⟨by simp [BitString.length_listXor]; omega,
          by enc_len [BitString.length_listXor, encNonceTaggedMessage_apply, encNonceMessage_apply]⟩
      · supp_cases h
        exact ⟨by simp, by enc_len⟩)
    (by realize_ppt) (by realize_ppt)

/-- Running `prfNonceToPrfDistinguisher msgLen seed hash adversary` in `prfRealGame id family`
produces the exact same Boolean distribution as `(carterWegmanNonceMAC ...).sufCmaGame adversary n`.
-/
theorem eval_prfRealGame_prfNonceToPrfDistinguisher
    {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool}
    {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    (adversary : NonceMACForger) (n : ℕ) :
    ProbComp.eval
        (prfRealGame id family (prfNonceToPrfDistinguisher msgLen seed hash adversary) n) =
      ProbComp.eval
        ((carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily).sufCmaGame
          adversary n) :=
  eval_prfRealGame_prfLogDistinguisher family seed (cwNonceLogHandler msgLen hash) adversary _ _
    ((carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily).signingPairOracle n)
    _ n
    (fun k prfKey hprfLen request state => by
      simp only [cwNonceLogHandler, NonceMACScheme.signingPairOracle, carterWegmanNonceMAC,
        carterWegmanNonceSign?, encProd_apply, encBits_apply, carterWegmanValidKey_delimit_append,
        undelimit_delimit_append, dropDelimited_delimit_append, hprfLen, Bool.true_and]
      split_ifs with hcond
      · simp [Cslib.Encoding.encOption_some, OracleComp.interpret_map,
          ProbOracleComp.interpret_query, pmf_norm, Functor.map_map]
      · simp [pmf_norm])
    fun k prfKey hprfLen ⟨cand, tr⟩ => by
      simp only [carterWegmanNonceMAC, carterWegmanNonceSign?, encProd_apply, encBits_apply,
        carterWegmanValidKey_delimit_append, undelimit_delimit_append,
        dropDelimited_delimit_append, hprfLen, Bool.true_and]
      cases cand.msg.length == msgLen n <;> cases cand.nonce.length == n <;>
        simp [Cslib.Encoding.encOption_some]

open scoped List

private def toBitTriple (m n : ℕ) (e : NonceTaggedMessage) :
    (BitString m × BitString n) × BitString n :=
  ((BitString.ofList m e.msg, BitString.ofList n e.nonce), BitString.ofList n e.tag.tail)

private def ofBitTriple {m n : ℕ} :
    (BitString m × BitString n) × BitString n → NonceTaggedMessage
  | ((msg, nonce), tag) => ⟨⟨List.ofFn msg, List.ofFn nonce⟩, true :: List.ofFn tag⟩

private def adaptNonceStep (msgLen : ℕ → ℕ) (n : ℕ) (request : Unit × List Bool) :
    StateT (List NonceTaggedMessage)
      (ProbOracleComp (fun _ : BitString (msgLen n) × BitString n => BitString n)) (List Bool) :=
  fun queriedTriples =>
    let msg := undelimit request.2
    let nonce := dropDelimited request.2
    if (msg.length == msgLen n) && (nonce.length == n) then
      (fun t =>
        let tag := true :: List.ofFn t
        (tag, ⟨⟨msg, nonce⟩, tag⟩ :: queriedTriples)) <$>
        ProbOracleComp.query (BitString.ofList (msgLen n) msg, BitString.ofList n nonce)
    else
      pure ([], queriedTriples)

/-- Predict a digest difference from a nonce-tagged word transcript stored most recent first.
The first signing response at the candidate nonce determines the XOR difference. If the nonce
does not appear, submit the normalized candidate message twice. -/
@[expose]
def noncePredictWord (width n : ℕ) (out : NonceTaggedMessage) (log : List NonceTaggedMessage) :
    UHF.DifferenceGuess (List Bool) (List Bool) :=
  let x := BitString.listRow n 0 out.nonce
  let msg := BitString.listRow width 0 out.msg
  (log.reverse.find? (fun entry => entry.nonce == x)).elim
    ⟨⟨msg, msg⟩, []⟩ fun prior =>
      ⟨⟨prior.msg, msg⟩, BitString.listXor n [out.tag, prior.tag]⟩

attribute [local fun_prop] UHF.encDifferenceGuess_mk_polyTime UHF.encCollisionGuess_mk_polyTime

/-- The transcript lookup and XOR prediction take polynomial time in the parameter and the
encoded candidate and transcript. -/
theorem polyTime_noncePredictWord {msgLen : ℕ → ℕ}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary) :
    ComputableInPolyTime
      (fun (n, out, log) => noncePredictWord (msgLen n) n out log)
      (encProd encUnary (encProd encNonceTaggedMessage (encList encNonceTaggedMessage)))
      (UHF.encDifferenceGuess encBits encBits) := by
  realize_ppt [noncePredictWord]

/-- The word predictor agrees with the typed transcript prediction after converting messages,
nonces and tags to their fixed widths. Equal messages represent the absence of a prediction. -/
theorem noncePredictWord_eq_typed (width n : ℕ) (out : NonceTaggedMessage)
    (tr : List ((BitString width × BitString n) × BitString n)) :
    let wordLog := (tr.map fun ((m, x), t) =>
      (⟨⟨List.ofFn m, List.ofFn x⟩, List.ofFn t⟩ : NonceTaggedMessage)).reverse
    noncePredictWord width n out wordLog =
      match nonceDifferenceGuess tr
          ((BitString.ofList width out.msg, BitString.ofList n out.nonce),
            BitString.ofList n out.tag) with
      | none =>
        let m := List.ofFn (BitString.ofList width out.msg)
        ⟨⟨m, m⟩, []⟩
      | some g => ⟨⟨List.ofFn g.first, List.ofFn g.second⟩, List.ofFn g.difference⟩ := by
  let ofRawTriple :
      (BitString width × BitString n) × BitString n → NonceTaggedMessage
    | ((msg, nonce), tag) => ⟨⟨List.ofFn msg, List.ofFn nonce⟩, List.ofFn tag⟩
  change noncePredictWord width n out (tr.map ofRawTriple).reverse = _
  simp only [noncePredictWord, nonceDifferenceGuess, BitString.listRow_zero, List.reverse_reverse,
    List.find?_map, show (fun entry : NonceTaggedMessage =>
      entry.nonce == List.ofFn (BitString.ofList n out.nonce)) ∘ ofRawTriple =
      fun (entry : (BitString width × BitString n) × BitString n) =>
        entry.1.2 == BitString.ofList n out.nonce from
      funext fun ⟨⟨_, _⟩, _⟩ => by simp [ofRawTriple, Bool.beq_eq_decide_eq, List.ofFn_inj]]
  cases tr.find? _ <;>
    simp [ofRawTriple, BitString.listXor_pair, BitString.ofList_ofFn, BitString.sub_eq_add]

private noncomputable def cwNonceSimWordStep (msgLen : ℕ → ℕ) (n : ℕ)
    (request : Unit × List Bool) (log : List NonceTaggedMessage) :
    ProbComp (List Bool × List NonceTaggedMessage) :=
  let msg := undelimit request.2
  let nonce := dropDelimited request.2
  if (msg.length == msgLen n) && (nonce.length == n) then
    (fun rawTag => (true :: rawTag, ⟨⟨msg, nonce⟩, true :: rawTag⟩ :: log)) <$>
      BitString.sampleList n
  else
    pure ([], log)

private noncomputable def nonceSimulateForger (msgLen : ℕ → ℕ) (adversary : NonceMACForger)
    (n : ℕ) : ProbComp (NonceTaggedMessage × List NonceTaggedMessage) :=
  ((adversary n []).runState (cwNonceSimWordStep msgLen n)).run []

private theorem isPPTOn_nonceSimulateForger {msgLen : ℕ → ℕ} {adversary : NonceMACForger}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    IsPPTOn encUnary (encProd encNonceTaggedMessage (encList encNonceTaggedMessage))
      (nonceSimulateForger msgLen adversary) :=
  hadversary.on.run_interpret_preprocess_of_cons_le (operationEncoding := encFinite Unit)
    (prepare := fun n => (n, [])) (initial := fun _ => [])
    (entryBound := fun n request => 4 * request.length + n + 5) (by fun_prop)
    (by realize_ppt [cwNonceSimWordStep, encHandlerCall]) (by fun_prop) (by growth_poly)
    fun n request log result hresult => by
      have hsplit := length_undelimit_add_dropDelimited_le request.2
      simp only [cwNonceSimWordStep] at hresult
      split_ifs at hresult
      · supp_cases hresult [BitString.eval_sampleList] with ⟨tag, htag, rfl⟩
        have ht := BitString.length_of_mem_support_uniformList htag
        exact .inr ⟨_, rfl, by enc_len [ht, encNonceTaggedMessage_apply, encNonceMessage_apply]⟩
      · exact .inl (congrArg Prod.snd (by simpa using hresult))

private noncomputable def adaptNonceForger (msgLen : ℕ → ℕ) (adversary : NonceMACForger) (n : ℕ) :=
  (ProbOracleComp.simulateState (adaptNonceStep msgLen n) (adversary n [])).run []

private theorem eval_nonceSimulateForger_eq_typed (msgLen : ℕ → ℕ)
    (adversary : NonceMACForger) (n : ℕ) :
    let run := ProbOracleComp.runWith nonceSimHandler (adaptNonceForger msgLen adversary n) []
    run.map Prod.fst = ProbComp.eval (nonceSimulateForger msgLen adversary n) ∧
      ∀ out log tr, ((out, log), tr) ∈ run.support → log = (tr.map ofBitTriple).reverse := by
  rw [nonceSimulateForger, ProbOracleComp.eval_runState]
  refine ProbOracleComp.runWith_run_interpret_map_fst_of_rep (adaptNonceStep msgLen n)
    nonceSimHandler (fun q log => ProbComp.eval (cwNonceSimWordStep msgLen n q log))
    (fun tr => (tr.map ofBitTriple).reverse) (fun q tr => ?_) (adversary n []) []
  dsimp only [adaptNonceStep, cwNonceSimWordStep]
  split_ifs with hvalid
  · obtain ⟨hm, hx⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hvalid
    refine ⟨by simp [runWith_norm, nonceSimHandler, PMF.map, pmf_norm, BitString.eval_sampleList,
        BitString.uniformList], fun _ _ _ hres => ?_⟩
    supp_cases hres [runWith_norm, nonceSimHandler]
    simp_all [ofBitTriple, BitString.ofFn_ofList hm, BitString.ofFn_ofList hx]
  · simp +contextual

/-- Simulate chosen-nonce signing with independent uniform tags, then predict the digest
difference at the candidate nonce from the first signing response there. -/
noncomputable def nonceToDUF (msgLen : ℕ → ℕ) (adversary : NonceMACForger) (n : ℕ) :
    ProbComp (UHF.DifferenceGuess (List Bool) (List Bool)) :=
  (fun (out, log) =>
    noncePredictWord (msgLen n) n
      ⟨out.toNonceMessage, out.tag.tail⟩
      (log.map fun e => ⟨e.toNonceMessage, e.tag.tail⟩)) <$>
    nonceSimulateForger msgLen adversary n

/-- The nonce-based Carter-Wegman difference predictor runs in uniform strict PPT. -/
theorem isPPTOn_nonceToDUF {msgLen : ℕ → ℕ} {adversary : NonceMACForger}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    IsPPTOn encUnary (UHF.encDifferenceGuess encBits encBits) (nonceToDUF msgLen adversary) := by
  have hprep : ComputableInPolyTime
      (fun (n, out, log) =>
        (n, (⟨out.toNonceMessage, out.tag.tail⟩ : NonceTaggedMessage),
          log.map fun e : NonceTaggedMessage =>
            (⟨e.toNonceMessage, e.tag.tail⟩ : NonceTaggedMessage)))
      (encProd encUnary (encProd encNonceTaggedMessage (encList encNonceTaggedMessage)))
      (encProd encUnary (encProd encNonceTaggedMessage (encList encNonceTaggedMessage))) := by
    realize_ppt
  exact (isPPTOn_nonceSimulateForger hmsgLen hadversary).map_with
    ((polyTime_noncePredictWord hmsgLen).comp hprep)

/-- Evaluate `UHF.differenceGame` on a word-level predictor induced by mapping `predict` over the
`(out, log)` marginal of a coupled typed simulation `run`: whenever `log = rep tr` on `run`'s
support, `predict out (rep tr)` abstains with equal messages when `nonceDifferenceGuess` is `none`,
and outputs `g`'s fixed-width bitstrings on `some g`, the game reduces to testing
`checkNonceDifference` on `run` under a fresh uniform hash key. -/
theorem differenceGame_eq_bind_checkNonceDifference
    {K : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)] {Out Log : Type}
    (msgLen : ℕ → ℕ) (keyCode : ∀ n, K n ↪ List Bool)
    (hash : ℕ → List Bool → List Bool → List Bool)
    (predictor : ℕ → ProbComp (UHF.DifferenceGuess (List Bool) (List Bool))) (n : ℕ)
    (run : PMF ((Out × Log) × List ((BitString (msgLen n) × BitString n) × BitString n)))
    (predict : Out → Log → UHF.DifferenceGuess (List Bool) (List Bool))
    (rep : List ((BitString (msgLen n) × BitString n) × BitString n) → Log)
    (cand : Out → (BitString (msgLen n) × BitString n) × BitString n)
    (heval : ProbComp.eval (predictor n) = (run.map Prod.fst).map fun (out, log) => predict out log)
    (hrepr : ∀ out log tr, ((out, log), tr) ∈ run.support → log = rep tr)
    (hword : ∀ out tr,
      match nonceDifferenceGuess tr (cand out) with
      | none => (predict out (rep tr)).first = (predict out (rep tr)).second
      | some g =>
        predict out (rep tr) = ⟨⟨List.ofFn g.first, List.ofFn g.second⟩, List.ofFn g.difference⟩) :
    UHF.differenceGame (fun d => pure d) (fun sec _ msg => msg.length == msgLen sec)
      (fun sec d (k : K d) msg => BitString.ofList d (hash sec (keyCode d k) msg))
      encBitString (fun p => predictor p.1) n =
      run.bind fun ((out, _), tr) =>
        ((PMF.uniformOfFintype (K n)).map (keyCode n)).bind fun k =>
          PMF.pure (checkNonceDifference
            (fun k msg => BitString.ofList n (hash n k (List.ofFn msg)))
            k tr (cand out)) := by
  simp only [UHF.differenceGame, Game.withSetup_pure, ProbComp.eval_uniform, heval, pmf_norm,
    Function.comp_def, encBitString_apply]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨out, log⟩, tr⟩ hmem => ?_
  have hw := hword out tr
  rw [hrepr out log tr hmem]
  cases hguess : nonceDifferenceGuess tr (cand out) <;>
    simp_all [checkNonceDifference, UHF.DifferenceGuess.check, List.ofFn_inj]

private theorem eval_prfIdealGame_prfNonceToPrfDistinguisher_le_typed
    (msgLen : ℕ → ℕ) (seed : ℕ → ProbComp (List Bool))
    (hash : ℕ → List Bool → List Bool → List Bool) (adversary : NonceMACForger) (n : ℕ) :
    let hashBit := fun k (msg : BitString (msgLen n)) =>
      BitString.ofList n (hash n k (List.ofFn msg))
    Pr[prfIdealGame id id (prfNonceToPrfDistinguisher msgLen seed hash adversary) n] ≤
      Pr[(ProbComp.eval (seed n)).bind fun k =>
        (PMF.uniformOfFintype (BitString n → BitString n)).bind fun table =>
          (ProbOracleComp.runWith (nonceFnHandler hashBit k table)
            (adaptNonceForger msgLen adversary n) []).bind fun ((out, _), tr) =>
              PMF.pure (checkNonceSUF hashBit k table tr (toBitTriple (msgLen n) n out))] :=
  eval_prfIdealGame_prfLogDistinguisher_le seed (cwNonceLogHandler msgLen hash) adversary _ _ n
    (nonceFnHandler _) (adaptNonceStep msgLen n) []
    (fun tr init => tr.map ofBitTriple <+ init.reverse)
    (fun k table res => checkNonceSUF _ k table res.2 (toBitTriple (msgLen n) n res.1.1))
    (List.Sublist.refl [])
    (fun k table req _ tr hsub => by
      dsimp only [cwNonceLogHandler, adaptNonceStep]
      split_ifs with hc
      · obtain ⟨hm, hx⟩ := by simpa only [Bool.and_eq_true, beq_iff_eq] using hc
        refine ⟨by simp [runWith_norm, nonceFnHandler, pmf_norm, Functor.map_map,
            OracleComp.interpret_map, ProbOracleComp.interpret_query, sign,
            BitString.ofFn_ofList hm, randomFunctionOracle, hx, BitString.listXor_pair,
            BitString.ofList_take], fun _ _ _ hmem => ?_⟩
        supp_cases hmem [runWith_norm, nonceFnHandler]
        simpa only [List.map_append, List.map_singleton, List.reverse_cons] using hsub.append
          (by simp [ofBitTriple, BitString.ofFn_ofList hm, BitString.ofFn_ofList hx])
      · refine ⟨by simp [runWith_norm, pmf_norm, OracleComp.interpret_pure], fun _ _ _ hmem => ?_⟩
        supp_cases hmem [runWith_norm]
        exact hsub)
    fun k table ⟨⟨m, x⟩, t⟩ _ tr hsub hcheck => by
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, beq_iff_eq,
        decide_eq_true_eq, decide_eq_false_iff_not, checkNonceSUF] at hcheck ⊢
      obtain ⟨⟨⟨⟨hm, hx⟩, hnodup⟩, hnotmem⟩, htag⟩ := hcheck
      have htail : BitString.listXor n [hash n k m, (randomFunctionOracle n table x).take n] =
          t.tail := congrArg List.tail htag
      have hround : ofBitTriple (toBitTriple (msgLen n) n ⟨⟨m, x⟩, t⟩) = ⟨⟨m, x⟩, t⟩ := by
        simp only [ofBitTriple, toBitTriple, BitString.ofFn_ofList hm, BitString.ofFn_ofList hx,
          ← htail, BitString.ofFn_ofList (BitString.length_listXor n _), htag]
      refine ⟨⟨.of_map List.ofFn ((List.nodup_reverse.mpr hnodup).sublist
        (by simpa [List.map_map, Function.comp_def, ofBitTriple] using hsub.map (·.nonce))),
        fun hmem => hnotmem (List.mem_reverse.mp
          (hsub.subset (hround ▸ List.mem_map_of_mem hmem)))⟩, ?_⟩
      simpa only [verify, toBitTriple, BitString.ofFn_ofList hm, decide_eq_true_eq,
        randomFunctionOracle, hx, ↓reduceIte, BitString.listXor_pair, BitString.ofList_take,
        BitString.ofList_ofFn] using congrArg (BitString.ofList n) htail

/-- **Ideal-game bound for `prfNonceToPrfDistinguisher`**, a step of the proof of
[BonehShoup2023], Theorem 7.10 (Section 7.5.1, p. 274): under
`IsDeltaUniversalHash (ProbComp.eval (seed n)) ... ε`, the ideal-game acceptance probability of
`prfNonceToPrfDistinguisher msgLen seed hash adversary` at parameter `n` is at most
`max (ε : ℝ) ((2 : ℝ) ^ n)⁻¹`. -/
theorem eval_prfIdealGame_prfNonceToPrfDistinguisher_le
    {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool} {n : ℕ} {ε : ℝ≥0}
    (hh : IsDeltaUniversalHash (ProbComp.eval (seed n))
      (fun k (m : BitString (msgLen n)) => BitString.ofList n (hash n k (List.ofFn m))) ε)
    (adversary : NonceMACForger) :
    Pr[prfIdealGame id id (prfNonceToPrfDistinguisher msgLen seed hash adversary) n] ≤
      max (ε : ℝ) ((2 : ℝ) ^ n)⁻¹ :=
  (eval_prfIdealGame_prfNonceToPrfDistinguisher_le_typed msgLen seed hash adversary n).trans <| by
    simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
      seed_uniform_probOracleComp_checkNonceSUF_le_max hh (adaptNonceForger msgLen adversary n)
        (fun out => toBitTriple (msgLen n) n out.1)

/-- **Quantitative SUF-CMA bound for `carterWegmanNonceMAC`** (after [BonehShoup2023],
Theorem 7.10, Section 7.5.1, p. 274, for a hash that is an `ε`-DUF at parameter `n`, with `ε` in
place of the theorem's DUF advantage): at security parameter `n`, the SUF-CMA forgery probability of
any `NonceMACForger` against `carterWegmanNonceMAC` is at most `(ε : ℝ) + (2 ^ n)⁻¹` plus the PRF
distinguishing advantage of `prfNonceToPrfDistinguisher msgLen seed hash adversary`. -/
theorem sufCmaGame_carterWegmanNonceMAC_toReal_le
    {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool}
    {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {n : ℕ} {ε : ℝ≥0}
    (hh : IsDeltaUniversalHash (ProbComp.eval (seed n))
      (fun k (m : BitString (msgLen n)) => BitString.ofList n (hash n k (List.ofFn m))) ε)
    (adversary : NonceMACForger) :
    Pr[(carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily).sufCmaGame
        adversary n] ≤
      (ε : ℝ) + ((2 : ℝ) ^ n)⁻¹ +
        (Game.advantage
          (ProbComp.eval
            (prfRealGame id family (prfNonceToPrfDistinguisher msgLen seed hash adversary) n))
          (ProbComp.eval (prfIdealGame id id
            (prfNonceToPrfDistinguisher msgLen seed hash adversary) n)) : ℝ) := by
  rw [← eval_prfRealGame_prfNonceToPrfDistinguisher hmsgLen hseed hhash hfamily adversary n,
    ← Game.coe_succProbability]
  exact (Game.coe_succProbability_le_add_of_advantage_le le_rfl).trans
    (add_le_add ((eval_prfIdealGame_prfNonceToPrfDistinguisher_le hh adversary).trans
      (max_le_add_of_nonneg (NNReal.coe_nonneg _) (by positivity))) le_rfl)

/-- The quantitative nonce-based Carter–Wegman bound of [BonehShoup2023], v0.6, §7.5.1,
Theorem 7.10, for fixed-width message words and XOR tags. The DUF term is the success probability
of the explicit predictor `nonceToDUF` in Attack Game 7.3. -/
theorem sufCmaGame_carterWegmanNonceMAC_toReal_le_computationalDUF
    {K : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (keyCode : ∀ n, K n ↪ List Bool) {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool} {family : List Bool → List Bool → List Bool}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hfamily : ComputableInPolyTime
      (fun p : List Bool × List Bool => family p.1 p.2)
      (encProd encBits encBits) encBits)
    {n : ℕ} (adversary : NonceMACForger)
    (hseedLaw : ProbComp.eval (seed n) = (PMF.uniformOfFintype (K n)).map (keyCode n)) :
    let duf := UHF.differenceGame (fun d => pure d) (fun sec _ msg => msg.length == msgLen sec)
      (fun sec d (k : K d) msg => BitString.ofList d (hash sec (keyCode d k) msg))
      encBitString (fun p => nonceToDUF msgLen adversary p.1) n
    Pr[(carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily).sufCmaGame
        adversary n] ≤
      Game.succProbability duf + ((2 : ℝ) ^ n)⁻¹ +
        (Game.advantage
          (ProbComp.eval
            (prfRealGame id family (prfNonceToPrfDistinguisher msgLen seed hash adversary) n))
          (ProbComp.eval (prfIdealGame id id
            (prfNonceToPrfDistinguisher msgLen seed hash adversary) n)) : ℝ) := by
  rw [← eval_prfRealGame_prfNonceToPrfDistinguisher hmsgLen hseed hhash hfamily adversary n,
    ← Game.coe_succProbability]
  refine (Game.coe_succProbability_le_add_of_advantage_le le_rfl).trans (add_le_add
    ((eval_prfIdealGame_prfNonceToPrfDistinguisher_le_typed msgLen seed hash adversary n).trans ?_)
    le_rfl)
  obtain ⟨hsim, hrepr⟩ := eval_nonceSimulateForger_eq_typed msgLen adversary n
  have hduf := differenceGame_eq_bind_checkNonceDifference msgLen keyCode hash
    (nonceToDUF msgLen adversary) n _
    (fun out log => noncePredictWord (msgLen n) n
      ⟨out.toNonceMessage, out.tag.tail⟩
      (log.map fun e => ⟨e.toNonceMessage, e.tag.tail⟩))
    (fun tr => (tr.map ofBitTriple).reverse)
    (toBitTriple (msgLen n) n) (by rw [nonceToDUF, ProbComp.eval_map, hsim]) hrepr fun out tr => by
      have hlog :
          ((tr.map ofBitTriple).reverse.map fun e =>
            (⟨e.toNonceMessage, e.tag.tail⟩ : NonceTaggedMessage)) =
          (tr.map fun ((m, x), t) =>
            (⟨⟨List.ofFn m, List.ofFn x⟩, List.ofFn t⟩ : NonceTaggedMessage)).reverse := by
        simp [List.map_reverse, List.map_map, Function.comp_def, ofBitTriple]
      rw [hlog, noncePredictWord_eq_typed]
      dsimp only [toBitTriple]
      cases nonceDifferenceGuess tr _ <;> rfl
  simpa only [hseedLaw, hduf, Game.coe_succProbability, BitString.card, Nat.cast_pow,
    Nat.cast_ofNat] using
    seed_uniform_probOracleComp_checkNonceSUF_le_add_prediction (ProbComp.eval (seed n))
      (fun k (msg : BitString (msgLen n)) => BitString.ofList n (hash n k (List.ofFn msg)))
      (adaptNonceForger msgLen adversary n) (fun (out, _) => toBitTriple (msgLen n) n out)

/-- Nonce-based Carter–Wegman SUF-CMA security ([BonehShoup2023], v0.6, §7.5.1, Theorem 7.10)
against uniform strict oracle-PPT forgers in the fixed-width word model with XOR differences.
The model rejects if the signing transcript repeats a nonce. The hash keys are uniform and the
DUF reduction receives the security parameter as public setup. -/
theorem _root_.Cslib.Crypto.PseudorandomFunction.sufCma_carterWegmanNonceMAC_of_computationalDUF
    {K : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (keyCode : ∀ n, K n ↪ List Bool) {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool} {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    (hseedLaw : ∀ n, ProbComp.eval (seed n) = (PMF.uniformOfFintype (K n)).map (keyCode n))
    (hduf : UHF.IsComputationalDUF encUnary encBits (fun d => pure d)
      (fun sec _ msg => msg.length == msgLen sec)
      (fun sec d (k : K d) msg => BitString.ofList d (hash sec (keyCode d k) msg))
      encBitString) :
    (carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hprf.polyTime).SUFCMA :=
  NonceMACScheme.SUFCMA.of_negligible fun adversary hadversary => by
    have := hprf.secure _ (isOraclePPT_prfNonceToPrfDistinguisher hmsgLen hseed hhash hadversary)
    have := hduf.negligible_succProbability (fun p => nonceToDUF msgLen adversary p.1)
      ((isPPTOn_nonceToDUF hmsgLen hadversary).preprocess
        (ComputableInPolyTime.fst encUnary encUnary))
    negligible using fun n =>
      sufCmaGame_carterWegmanNonceMAC_toReal_le_computationalDUF keyCode hmsgLen hseed hhash
        hprf.polyTime adversary (hseedLaw n)

/-- Statistical-DUF step toward [BonehShoup2023], Theorem 7.10 (Section 7.5.1, p. 274), not the
cited result: if `family` is a `PseudorandomFunction` and `(seed n, hash n)` is an
`(ε n)`-almost-Δ-universal hash family on `BitString (msgLen n)` into `BitString n` with
`Negligible ε`, then `carterWegmanNonceMAC` satisfies `NonceMACScheme.SUFCMA`.

The hash is assumed to be an `ε n`-DUF with negligible `ε`, that is, a statistical DUF
([BonehShoup2023], Definition 7.5, p. 269), whose bound holds against every adversary, efficient or
not. Theorem 7.10 is stated with the notation of Theorem 7.9 (p. 270) and assumes only a
computational DUF: negligible advantage in Attack Game 7.3 (p. 268) for every efficient adversary.
The theorem for a computational DUF in the fixed-width word model is
`PseudorandomFunction.sufCma_carterWegmanNonceMAC_of_computationalDUF`. -/
theorem _root_.Cslib.Crypto.PseudorandomFunction.sufCma_carterWegmanNonceMAC_of_statisticalDUF
    {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool}
    {family : List Bool → List Bool → List Bool}
    (hprf : PseudorandomFunction family)
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hseed : IsPPTOn encUnary encBits seed)
    (hhash : ComputableInPolyTime
      (fun ((n, k, m) : ℕ × List Bool × List Bool) => hash n k m)
      (encKeyedInput encBits) encBits)
    {ε : ℕ → ℝ≥0}
    (hh : ∀ n, IsDeltaUniversalHash (ProbComp.eval (seed n))
      (fun k (m : BitString (msgLen n)) => BitString.ofList n (hash n k (List.ofFn m))) (ε n))
    (hε : Negligible ε) :
    (carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hprf.polyTime).SUFCMA :=
  NonceMACScheme.SUFCMA.of_negligible fun adversary hadversary => by
    have := hprf.secure _ (isOraclePPT_prfNonceToPrfDistinguisher hmsgLen hseed hhash hadversary)
    negligible using fun n =>
      sufCmaGame_carterWegmanNonceMAC_toReal_le hmsgLen hseed hhash hprf.polyTime (hh n) adversary

end Nonce

end Cslib.Crypto.Protocols.CarterWegman
