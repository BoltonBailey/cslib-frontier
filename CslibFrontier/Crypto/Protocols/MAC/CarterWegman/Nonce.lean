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
import CslibFrontier.Languages.Probabilistic.Norm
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
* `Cslib.Crypto.Protocols.CarterWegman.carterWegmanNonceMAC`,
  `Cslib.Crypto.Protocols.CarterWegman.prfNonceToPrfDistinguisher`: word-level `NonceMACScheme`
  packaging and `OracleDistinguisher` PRF reduction.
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
    reconstructPadFn hash k [] table = table := by
  rfl

@[simp]
theorem reconstructPadFn_cons [DecidableEq N] (hash : K → M → Y) (k : K)
    (m : M) (x : N) (t : Y) (tr : List ((M × N) × Y)) (table : N → Y) :
    reconstructPadFn hash k (((m, x), t) :: tr) table =
      reconstructPadFn hash k tr (Function.update table x (-hash k m + t)) := by
  rfl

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
  | cons e tr ih =>
    rcases e with ⟨⟨m', x'⟩, t'⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [reconstructPadFn_cons, ih hx.2, Function.update_of_ne hx.1]

private theorem reconstructPadFn_congr_of_forall_ne [DecidableEq N] (hash : K → M → Y) (k : K)
    {tr : List ((M × N) × Y)} {x : N} {table₁ table₂ : N → Y}
    (h : ∀ z ≠ x, table₁ z = table₂ z) :
    ∀ z ≠ x, reconstructPadFn hash k tr table₁ z = reconstructPadFn hash k tr table₂ z := by
  induction tr generalizing table₁ table₂ with
  | nil => exact h
  | cons e tr ih =>
    rcases e with ⟨⟨m', x'⟩, t'⟩
    refine ih fun z hz => ?_
    by_cases he : z = x' <;> simp [he, h z hz]

private theorem reconstructPadFn_append_update_self [DecidableEq N] (hash : K → M → Y) (k : K)
    (tr : List ((M × N) × Y)) (m : M) (x : N) (t r : Y) (table : N → Y) :
    reconstructPadFn hash k (tr ++ [((m, x), t)]) (Function.update table x r) =
      reconstructPadFn hash k (tr ++ [((m, x), t)]) table := by
  rw [reconstructPadFn_append_singleton, reconstructPadFn_append_singleton]
  funext z
  by_cases hz : z = x
  · subst hz; simp
  · simp only [Function.update_of_ne hz]
    exact reconstructPadFn_congr_of_forall_ne hash k
      (fun w hw => Function.update_of_ne hw r table) z hz

private theorem reconstructPadFn_append_sign_of_not_mem [DecidableEq N] (hash : K → M → Y) (k : K)
    {tr : List ((M × N) × Y)} (m : M) {x : N} (hx : x ∉ tr.map (fun ((_, x'), _) => x'))
    (table : N → Y) :
    reconstructPadFn hash k (tr ++ [((m, x), sign hash k (table x) m)]) table =
      reconstructPadFn hash k tr table := by
  rw [reconstructPadFn_append_singleton, sign, neg_add_cancel_left,
    ← reconstructPadFn_apply_of_not_mem hash k hx table, Function.update_eq_self]

/-- For any entry `((m, x), t) ∈ tr` in a transcript with distinct nonces
`(tr.map (fun ((_, x), _) => x)).Nodup`, `reconstructPadFn` evaluates at `x` to
`-hash k m + t`. -/
theorem reconstructPadFn_apply_of_mem_of_nodup [DecidableEq N] (hash : K → M → Y) (k : K)
    {tr : List ((M × N) × Y)} {m : M} {x : N} {t : Y} (he : ((m, x), t) ∈ tr)
    (hnodup : (tr.map (fun ((_, x), _) => x)).Nodup) (table : N → Y) :
    reconstructPadFn hash k tr table x = -hash k m + t := by
  induction tr generalizing table with
  | nil => contradiction
  | cons hd tl ih =>
    rcases hd with ⟨⟨m', x'⟩, t'⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rw [reconstructPadFn_cons]
    rcases List.mem_cons.mp he with hhd | htl
    · cases hhd
      rw [reconstructPadFn_apply_of_not_mem hash k hnodup.1, Function.update_self]
    · exact ih htl hnodup.2 _

private theorem uniform_reconstructPadFn_step {β : Type} [Fintype N] [DecidableEq N]
    [Fintype Y] [Nonempty Y] (hash : K → M → Y) (k : K)
    {tr : List ((M × N) × Y)} (m : M) {x : N} (hx : x ∉ tr.map (fun ((_, x'), _) => x'))
    (F : Y → List ((M × N) × Y) → (N → Y) → PMF β) :
    ((PMF.uniformOfFintype (N → Y)).bind fun table =>
      let t := sign hash k (reconstructPadFn hash k tr table x) m
      F t (tr ++ [((m, x), t)]) (reconstructPadFn hash k tr table)) =
    ((PMF.uniformOfFintype Y).bind fun t =>
      (PMF.uniformOfFintype (N → Y)).bind fun table =>
        F t (tr ++ [((m, x), t)]) (reconstructPadFn hash k (tr ++ [((m, x), t)]) table)) := by
  conv_lhs =>
    enter [2, table]
    dsimp only
    rw [reconstructPadFn_apply_of_not_mem hash k hx table,
      ← reconstructPadFn_append_sign_of_not_mem hash k m hx table]
  rw [PMF.bind_uniformOfFintype_update x]
  simp only [Function.update_self, reconstructPadFn_append_update_self]
  conv_rhs =>
    rw [← map_sign_eq_uniform hash k m, PMF.bind_map]
  rfl

omit [AddGroup Y] in
private theorem not_nodup_map_append_of_mem {tr : List ((M × N) × Y)} (m : M) {x : N} (t : Y)
    (hx : x ∈ tr.map (fun e => e.1.2)) :
    ¬ ((tr ++ [((m, x), t)]).map (fun e => e.1.2)).Nodup := by
  rw [List.map_append, List.map_singleton, List.nodup_append]
  rintro ⟨-, -, hdisj⟩
  exact hdisj x hx x (List.mem_singleton.mpr rfl) rfl

omit [AddGroup Y] in
private theorem runWith_bind_of_not_nodup {Query : Type} {spec : Query → Type} {α β : Type}
    {oracle : (q : Query) → StateT (List ((M × N) × Y)) PMF (spec q)}
    (happ : ∀ q tr res, res ∈ (oracle q tr).support → ∃ s, res.2 = tr ++ s)
    (prog : ProbOracleComp spec α) {tr : List ((M × N) × Y)}
    (hnot : ¬ (tr.map (fun e => e.1.2)).Nodup)
    (g : α → List ((M × N) × Y) → PMF β) (c : PMF β)
    (hg : ∀ a tr', ¬ (tr'.map (fun e => e.1.2)).Nodup → g a tr' = c) :
    (ProbOracleComp.runWith oracle prog tr).bind (fun res => g res.1 res.2) = c := by
  have hcongr : ∀ res ∈ (ProbOracleComp.runWith oracle prog tr).support,
      g res.1 res.2 = c := fun res hres =>
    hg res.1 res.2 (ProbOracleComp.runWith_invariant oracle
      (fun s => ¬ (s.map (fun e => e.1.2)).Nodup)
      (fun q s hs a s' ha => by
        obtain ⟨u, he⟩ := happ q s (a, s') ha
        dsimp only at he
        rw [he, List.map_append]
        exact fun h => hs (h.sublist (List.sublist_append_left _ _)))
      prog tr hnot res.1 res.2 hres)
  rw [PMF.bind_congr_on_support _ _ _ hcongr, PMF.bind_const]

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
  have happ_fn (padFn : N → Y) (q : M × N) (tr₁ : List ((M × N) × Y)) res
      (hres : res ∈ (nonceFnHandler hash k padFn q tr₁).support) :
      ∃ s, res.2 = tr₁ ++ s := by
    supp_cases hres [nonceFnHandler]
    exact ⟨[(q, _)], rfl⟩
  have happ_sim (q : M × N) (tr₁ : List ((M × N) × Y)) res
      (hres : res ∈ (nonceSimHandler q tr₁).support) :
      ∃ s, res.2 = tr₁ ++ s := by
    supp_cases hres [nonceSimHandler] with ⟨t, rfl⟩
    exact ⟨[(q, t)], rfl⟩
  have hlhs (p : ProbOracleComp (fun _ : M × N => Y) α) {tr₁ : List ((M × N) × Y)}
      (hnot : ¬ (tr₁.map (fun e => e.1.2)).Nodup) (padFn : N → Y) :=
    runWith_bind_of_not_nodup (happ_fn padFn) p hnot (fun a tr' => post a tr' padFn) c
      fun a tr' => hpost a tr' padFn
  have hrhs (p : ProbOracleComp (fun _ : M × N => Y) α) {tr₁ : List ((M × N) × Y)}
      (hnot : ¬ (tr₁.map (fun e => e.1.2)).Nodup) :=
    runWith_bind_of_not_nodup happ_sim p hnot
      (fun a tr' => (PMF.uniformOfFintype (N → Y)).bind fun table =>
        post a tr' (reconstructPadFn hash k tr' table))
      c fun a tr' hnot' => by simp only [hpost a tr' _ hnot', PMF.bind_const]
  induction prog using ProbOracleComp.induction generalizing tr with
  | pure a => simp
  | sample_bind m cont ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.bind_bind]
    pmf_swap with i
    exact ih i tr
  | query_bind q cont ih =>
    by_cases hnodup : (tr.map (fun e => e.1.2)).Nodup
    · simp only [pmf_norm, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
        nonceFnHandler, nonceSimHandler]
      by_cases hx : q.2 ∈ tr.map (fun e => e.1.2)
      · have hnot (t : Y) := not_nodup_map_append_of_mem q.1 t hx
        simp only [fun t => hlhs (cont t) (hnot t), fun t => hrhs (cont t) (hnot t), PMF.bind_const]
      · rw [uniform_reconstructPadFn_step hash k q.1 hx
          (fun t tr' fn => (ProbOracleComp.runWith (nonceFnHandler hash k fn) (cont t) tr').bind
            fun res => post res.1 res.2 fn)]
        congr 1 with t : 1
        exact ih t (tr ++ [(q, t)])
    · simp only [hlhs (ProbOracleComp.query q >>= cont) hnodup,
        hrhs (ProbOracleComp.query q >>= cont) hnodup, PMF.bind_const]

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
  rcases out with ⟨⟨m', x'⟩, t'⟩
  simp only [checkNonceEUF, checkNonceSUF, Bool.and_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not, List.mem_map]
  rintro ⟨⟨hnodup, hnotm⟩, hv⟩
  refine ⟨⟨hnodup, fun hout => hnotm ⟨((m', x'), t'), hout, rfl⟩⟩, hv⟩

/-- After reconstructing the pad from a transcript with distinct nonces, an accepted forgery
at a previously used nonce predicts the digest difference between two distinct messages. -/
theorem difference_of_checkNonceSUF_reusedNonce (hash : K → M → Y) (k : K)
    (tr : List ((M × N) × Y)) (table : N → Y) {m m' : M} {x : N} {t t' : Y}
    (he : ((m, x), t) ∈ tr)
    (hcheck : checkNonceSUF hash k (reconstructPadFn hash k tr table) tr ((m', x), t') = true) :
    m' ≠ m ∧ hash k m' - hash k m = t' - t := by
  simp only [checkNonceSUF, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, decide_eq_true_iff, verify_eq_true_iff] at hcheck
  obtain ⟨⟨hnodup, hfresh⟩, htag⟩ := hcheck
  rw [reconstructPadFn_apply_of_mem_of_nodup hash k he hnodup] at htag
  refine ⟨?_, (add_recovered_offset_eq_iff (hash k m) (hash k m') t t').mp htag⟩
  rintro rfl
  obtain rfl : t = t' := by simpa only [add_neg_cancel_left] using htag
  exact hfresh he

private theorem checkNonceSUF_imp_checkNonceDifference {hash : K → M → Y} {k : K}
    {tr : List ((M × N) × Y)} {out : (M × N) × Y} {table : N → Y}
    (hx : out.1.2 ∈ tr.map (fun e => e.1.2))
    (hcheck : checkNonceSUF hash k (reconstructPadFn hash k tr table) tr out = true) :
    checkNonceDifference hash k tr out = true := by
  obtain ⟨⟨m', x'⟩, t'⟩ := out
  cases hfind : tr.find? (fun ((_, priorNonce), _) => priorNonce == x') with
  | none =>
    obtain ⟨entry, hmem, hnonce⟩ := List.mem_map.mp hx
    exact False.elim ((List.find?_eq_none.mp hfind entry hmem) (beq_iff_eq.mpr hnonce))
  | some entry =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hselected := List.find?_some hfind
    have hnonce : entry.1.2 = x' := beq_iff_eq.mp hselected
    obtain ⟨⟨m, x⟩, t⟩ := entry
    change x = x' at hnonce
    subst x'
    obtain ⟨hne, hdiff⟩ := difference_of_checkNonceSUF_reusedNonce hash k tr table hmem hcheck
    simp [checkNonceDifference, nonceDifferenceGuess, hfind, UHF.DifferenceGuess.check,
      Ne.symm hne, hdiff]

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
      return checkNonceSUF hash k rf res.2 res.1 := by
  rfl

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
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr Fintype.card_pos), ENNReal.ofReal_natCast,
    PMF.bind_apply]
  refine tsum_mul_le_of_forall_le seed fun k => ?_
  refine (bind_apply_mono_on_support (PMF.uniformOfFintype (N → Y))
    (g := fun table => PMF.pure (verify hash k (table x) m t)) true
    fun table _ => ?_).trans_eq ?_
  · simp only [checkNonceSUF, reconstructPadFn_apply_of_not_mem hash k hx]
    cases decide (tr.map (fun e => e.1.2)).Nodup && !tr.contains ((m, x), t) <;> simp
  · rw [PMF.bind_uniformOfFintype_update x]
    simp only [Function.update_self, PMF.bind_const]
    ennreal_to_real
    exact uniform_bind_verify_apply_true hash k m t

private theorem seed_uniform_checkNonceSUF_reusedNonce_le_prediction (seed : PMF K)
    (hash : K → M → Y) (tr : List ((M × N) × Y)) (out : (M × N) × Y)
    (hx : out.1.2 ∈ tr.map (fun e => e.1.2)) :
    (seed.bind fun k =>
      (PMF.uniformOfFintype (N → Y)).bind fun table =>
        PMF.pure (checkNonceSUF hash k (reconstructPadFn hash k tr table) tr out)) true ≤
      (seed.bind fun k => PMF.pure (checkNonceDifference hash k tr out)) true := by
  refine bind_apply_mono_on_support seed true fun k _ => ?_
  have h := map_true_mono (PMF.uniformOfFintype (N → Y))
    (E := fun table => checkNonceSUF hash k (reconstructPadFn hash k tr table) tr out)
    (F := fun _ => checkNonceDifference hash k tr out) fun _ _ =>
      checkNonceSUF_imp_checkNonceDifference hx
  simpa only [PMF.map, Function.comp_def, PMF.bind_const] using h

/-- Given a fixed transcript and candidate, ideal verification either guesses a fresh pad or
predicts a digest difference. The prediction is tested under the seed distribution without access
to the independent pad table. -/
theorem seed_uniform_checkNonceSUF_le_add_prediction (seed : PMF K) (hash : K → M → Y)
    (tr : List ((M × N) × Y)) (out : (M × N) × Y) :
    Pr[seed.bind fun k =>
      (PMF.uniformOfFintype (N → Y)).bind fun table =>
        PMF.pure (checkNonceSUF hash k (reconstructPadFn hash k tr table) tr out)] ≤
      Pr[seed.bind fun k => PMF.pure (checkNonceDifference hash k tr out)] +
        (Fintype.card Y : ℝ)⁻¹ := by
  by_cases hx : out.1.2 ∈ tr.map (fun e => e.1.2)
  · exact (ENNReal.toReal_mono (PMF.apply_ne_top _ _)
      (seed_uniform_checkNonceSUF_reusedNonce_le_prediction seed hash tr out hx)).trans
      (le_add_of_nonneg_right (inv_nonneg.mpr (Nat.cast_nonneg _)))
  · exact (seed_uniform_checkNonceSUF_freshNonce_le seed hash tr hx).trans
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
    | some guess =>
      refine ENNReal.toReal_le_of_le_ofReal (NNReal.coe_nonneg _) ?_
      rw [ENNReal.ofReal_coe_nnreal]
      simp only [checkNonceDifference, hguess, Option.any_some, UHF.DifferenceGuess.check]
      by_cases hne : guess.first ≠ guess.second
      · have heq :
            {k : K | guess.first ≠ guess.second ∧
              hash k guess.second - hash k guess.first = guess.difference} =
            {k : K | hash k guess.second - hash k guess.first = guess.difference} :=
          Set.ext fun _ => and_iff_right hne
        rw [PMF.bind_pure_decide_apply_true, heq]
        exact hh guess.second guess.first hne.symm guess.difference
      · simp [hne]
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
  have hsim (k : K) :
      ((PMF.uniformOfFintype (N → Y)).bind fun rf =>
        (ProbOracleComp.runWith (nonceFnHandler hash k rf) prog []).bind fun res =>
          PMF.pure (checkNonceSUF hash k rf res.2 (out res.1))) =
      ((ProbOracleComp.runWith nonceSimHandler prog []).bind fun res =>
        (PMF.uniformOfFintype (N → Y)).bind fun table =>
          PMF.pure (checkNonceSUF hash k (reconstructPadFn hash k res.2 table)
            res.2 (out res.1))) := by
    simpa only [reconstructPadFn_nil] using
      probOracleComp_uniform_bind_run_interpret_nonceFnHandler hash k prog []
        (fun a tr padFn => PMF.pure (checkNonceSUF hash k padFn tr (out a))) (PMF.pure false)
        (fun a tr padFn hnot => by simp [checkNonceSUF, hnot])
  simp only [hsim]
  pmf_hoist (ProbOracleComp.runWith nonceSimHandler prog [])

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
  have hpoint (res : α × List ((M × N) × Y)) :
      (seed.bind fun k => (PMF.uniformOfFintype (N → Y)).bind fun table =>
        PMF.pure (checkNonceSUF hash k (reconstructPadFn hash k res.2 table) res.2
          (out res.1))) true ≤
      (seed.bind fun k => PMF.pure (checkNonceDifference hash k res.2 (out res.1))) true +
        (Fintype.card Y : ENNReal)⁻¹ := by
    ennreal_to_real
    exact seed_uniform_checkNonceSUF_le_add_prediction seed hash res.2 (out res.1)
  ennreal_to_real using
    bind_apply_le_add_const_on_support (ProbOracleComp.runWith nonceSimHandler prog []) true
      fun res _ => hpoint res

/-- The ideal nonce-based Carter–Wegman SUF-CMA experiment ([BonehShoup2023], Section 7.5.1,
Attack Game 7.4 and Theorem 7.10, p. 274) under a truly random function
`rf ← PMF.uniformOfFintype (N → Y)`. -/
noncomputable def nonceStrongGame (seed : PMF K) (hash : K → M → Y)
    (forger : NonceForger M N Y) : PMF Bool :=
  maskedNonceStrongGame seed (PMF.uniformOfFintype (N → Y)) hash forger

/-- Equation lemma unfolding `nonceStrongGame` into `maskedNonceStrongGame`. -/
theorem nonceStrongGame_eq (seed : PMF K) (hash : K → M → Y) (forger : NonceForger M N Y) :
    nonceStrongGame seed hash forger =
      maskedNonceStrongGame seed (PMF.uniformOfFintype (N → Y)) hash forger := by
  rfl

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
  refine bind_apply_le_on_support forger.coins fun s _ => ?_
  have hsim (k : K) :
      ((PMF.uniformOfFintype (N → Y)).bind fun rf =>
        ((OracleComp.interpret (nonceFnHandler hash k rf) (forger.forge s)).run []).bind
          fun res => PMF.pure (checkNonceSUF hash k rf res.2 res.1)) =
      (((OracleComp.interpret nonceSimHandler (forger.forge s)).run []).bind fun res =>
        (PMF.uniformOfFintype (N → Y)).bind fun table =>
          PMF.pure (checkNonceSUF hash k (reconstructPadFn hash k res.2 table) res.2 res.1)) := by
    simpa only [reconstructPadFn_nil] using
      uniform_bind_run_interpret_nonceFnHandler hash k (forger.forge s) []
        (fun out tr' padFn => PMF.pure (checkNonceSUF hash k padFn tr' out))
        (PMF.pure false)
        (fun out tr' padFn hnot => by simp [checkNonceSUF, hnot])
  simp only [hsim]
  pmf_hoist ((OracleComp.interpret nonceSimHandler (forger.forge s)).run [])
  refine bind_apply_le_on_support _ fun ⟨out, tr⟩ _ => ?_
  ennreal_to_real
  exact seed_uniform_checkNonceSUF_le hh tr out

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

/-- **Computational nonce-based Carter–Wegman MAC (`NonceMACScheme`)**
([BonehShoup2023], Section 7.5.1, Attack Game 7.4 and Theorem 7.10, p. 274):
given a polynomial-time message-length schedule `msgLen : ℕ → ℕ`, a strict-PPT hash-key sampler
`seed : ℕ → ProbComp (List Bool)`, a polynomial-time hash evaluator
`hash : ℕ → List Bool → List Bool → List Bool`, and a polynomial-time PRF family
`family : List Bool → List Bool → List Bool`:
* `keyGen n` samples `k ← seed n` and `prfKey ← BitString.sampleList n`, returning the framed pair
  `encProd encBits encBits (k, prfKey)`.
* `sign sk msg nonce` recovers `k := undelimit sk`, `prfKey := dropDelimited sk`, and
  `n := prfKey.length`; if `msg.length == msgLen n` and `nonce.length == n`, it returns the `n`-bit
  Carter–Wegman tag `BitString.listXor n [hash n k msg, (prfOracle family n prfKey nonce).take n]`,
  and otherwise `[]`.
* `verify sk msg nonce tag` checks `msg.length == msgLen n`, `nonce.length == n`, and
  `BitString.listXor n [hash n k msg, (prfOracle family n prfKey nonce).take n] == tag`. -/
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
    let k := undelimit sk
    let prfKey := dropDelimited sk
    let n := prfKey.length
    pure (if (msg.length == msgLen n) && (nonce.length == n) then
      BitString.listXor n [hash n k msg, (prfOracle family n prfKey nonce).take n]
    else
      [])
  verify sk msg nonce tag :=
    let k := undelimit sk
    let prfKey := dropDelimited sk
    let n := prfKey.length
    (msg.length == msgLen n) && (nonce.length == n) &&
      (BitString.listXor n [hash n k msg, (prfOracle family n prfKey nonce).take n] == tag)
  keyGen_ppt := isPPTOn_carterWegmanKeyGen hseed
  sign_ppt := by realize_ppt
  verify_polyTime := by realize_ppt
  verify_sign := by
    intro n sk hsk msg hmsg nonce hnonce tag htag
    simp only [carterWegmanKeyGen, ProbComp.eval_bind, ProbComp.eval_pure,
      BitString.eval_sampleList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hsk
    rcases hsk with ⟨k, -, prfKey, hprfKey, rfl⟩
    have hprfLen : prfKey.length = n := BitString.length_of_mem_support_uniformList hprfKey
    simp only [encProd_apply, encBits_apply, dropDelimited_delimit_append,
      hprfLen, hmsg, hnonce, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at htag ⊢
    subst htag
    simp

private def cwNonceLogHandler (msgLen : ℕ → ℕ) (hash : ℕ → List Bool → List Bool → List Bool)
    (n : ℕ) (k : List Bool) (request : Unit × List Bool) :
    StateT (List NonceTaggedMessage) (FunctionOracleComp Unit) (List Bool) :=
  fun queriedTriples =>
    let msg := undelimit request.2
    let nonce := dropDelimited request.2
    if (msg.length == msgLen n) && (nonce.length == n) then
      (fun pad =>
        let tag := BitString.listXor n [hash n k msg, pad]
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
        (BitString.listXor n [hash n k cand.msg, pad] == cand.tag))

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
    IsOraclePPT encBool (prfNonceToPrfDistinguisher msgLen seed hash adversary) := by
  have hhandler : IsOraclePPTOn
      (encHandlerCall encLogCaller (encFinite Unit) (encList encNonceTaggedMessage))
      (encProd encBits (encList encNonceTaggedMessage))
      (fun ⟨((n, _), k), request, log⟩ => cwNonceLogHandler msgLen hash n k request log) := by
    realize_ppt [cwNonceLogHandler]
  refine isOraclePPT_prfLogDistinguisher hseed hadversary hhandler
    (fun caller query => 2 * caller.1.1 + 4 * query.length + 14) (by fun_prop) ?_
    (by dsimp only; fun_prop)
    (by dsimp only; simp only [List.contains_eq_mem]; fun_prop)
  intro np k request queriedTriples result hresult
  dsimp only [cwNonceLogHandler] at hresult
  have hsplit := length_undelimit_add_dropDelimited_le request.2
  split at hresult
  · supp_cases hresult with ⟨pad, -, rfl⟩
    exact ⟨by dsimp only; rw [BitString.length_listXor]; omega,
      by enc_len [BitString.length_listXor, encNonceTaggedMessage_apply, encNonceMessage_apply]⟩
  · supp_cases hresult
    exact ⟨by simp, by enc_len⟩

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
          adversary n) := by
  let M := carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hfamily
  unfold prfNonceToPrfDistinguisher NonceMACScheme.sufCmaGame
  refine eval_prfRealGame_prfLogDistinguisher family seed (cwNonceLogHandler msgLen hash)
    adversary _ _ (M.signingPairOracle n)
    (fun sk out =>
      let cand := out.1
      (cand.msg.length == M.msgLen n) && (cand.nonce.length == M.nonceLen n) &&
        decide (out.2.map (·.nonce)).Nodup && !out.2.contains cand &&
        M.verify sk cand.msg cand.nonce cand.tag) n ?_ ?_
  · intro k prfKey hprfLen request state
    simp only [cwNonceLogHandler, NonceMACScheme.signingPairOracle, M, carterWegmanNonceMAC,
      encProd_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, hprfLen]
    split <;>
      simp [OracleComp.interpret_map, ProbOracleComp.interpret_query, pmf_norm, Functor.map_map]
  · intro k prfKey hprfLen ⟨cand, tr⟩
    simp only [M, carterWegmanNonceMAC, encProd_apply, encBits_apply, undelimit_delimit_append,
      dropDelimited_delimit_append, hprfLen]
    cases cand.msg.length == msgLen n <;> cases cand.nonce.length == n <;> simp

open scoped List

private def toBitTriple (m n : ℕ) (e : NonceTaggedMessage) :
    (BitString m × BitString n) × BitString n :=
  ((BitString.ofList m e.msg, BitString.ofList n e.nonce), BitString.ofList n e.tag)

private def ofBitTriple {m n : ℕ} :
    (BitString m × BitString n) × BitString n → NonceTaggedMessage
  | ((msg, nonce), tag) => ⟨⟨List.ofFn msg, List.ofFn nonce⟩, List.ofFn tag⟩

private theorem ofBitTriple_toBitTriple {m n : ℕ} {e : NonceTaggedMessage}
    (hmsg : e.msg.length = m) (hnonce : e.nonce.length = n) (htag : e.tag.length = n) :
    ofBitTriple (toBitTriple m n e) = e := by
  rcases e with ⟨⟨msg, nonce⟩, tag⟩
  dsimp only [ofBitTriple, toBitTriple]
  rw [BitString.ofFn_ofList hmsg, BitString.ofFn_ofList hnonce, BitString.ofFn_ofList htag]

private def adaptNonceStep (msgLen : ℕ → ℕ) (n : ℕ) (request : Unit × List Bool) :
    StateT (List NonceTaggedMessage)
      (ProbOracleComp (fun _ : BitString (msgLen n) × BitString n => BitString n)) (List Bool) :=
  fun queriedTriples =>
    let msg := undelimit request.2
    let nonce := dropDelimited request.2
    if (msg.length == msgLen n) && (nonce.length == n) then
      (fun t =>
        let tag := List.ofFn t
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
  let x := BitString.ofList n out.nonce
  have hp : (fun entry : NonceTaggedMessage => entry.nonce == List.ofFn x) ∘ ofBitTriple =
      fun (entry : (BitString width × BitString n) × BitString n) => entry.1.2 == x := by
    funext entry
    obtain ⟨⟨m, x'⟩, t⟩ := entry
    simp only [Function.comp_def, ofBitTriple, Bool.beq_eq_decide_eq, List.ofFn_inj]
  change noncePredictWord width n out (tr.map ofBitTriple).reverse = _
  simp only [noncePredictWord, BitString.listRow_zero, List.reverse_reverse, List.find?_map]
  rw [hp]
  simp only [nonceDifferenceGuess]
  cases tr.find? (fun entry => entry.1.2 == x) with
  | none => rfl
  | some entry =>
    simp only [Option.map_some, Option.elim_some, ofBitTriple, BitString.listXor_pair,
      BitString.ofList_ofFn, BitString.sub_eq_add]

private noncomputable def cwNonceSimWordStep (msgLen : ℕ → ℕ) (n : ℕ)
    (request : Unit × List Bool) (log : List NonceTaggedMessage) :
    ProbComp (List Bool × List NonceTaggedMessage) :=
  let msg := undelimit request.2
  let nonce := dropDelimited request.2
  if (msg.length == msgLen n) && (nonce.length == n) then
    (fun tag => (tag, ⟨⟨msg, nonce⟩, tag⟩ :: log)) <$> BitString.sampleList n
  else
    pure ([], log)

private noncomputable def nonceSimulateForger (msgLen : ℕ → ℕ) (adversary : NonceMACForger)
    (n : ℕ) : ProbComp (NonceTaggedMessage × List NonceTaggedMessage) :=
  ((adversary n []).runState (cwNonceSimWordStep msgLen n)).run []

private theorem isPPTOn_nonceSimulateForger {msgLen : ℕ → ℕ} {adversary : NonceMACForger}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    IsPPTOn encUnary (encProd encNonceTaggedMessage (encList encNonceTaggedMessage))
      (nonceSimulateForger msgLen adversary) := by
  unfold nonceSimulateForger
  apply hadversary.on.run_interpret_preprocess_of_cons_le (operationEncoding := encFinite Unit)
    (prepare := fun n => (n, [])) (initial := fun _ => [])
    (entryBound := fun n request => 4 * request.length + n + 4) (by fun_prop)
    (by realize_ppt [cwNonceSimWordStep, encHandlerCall]) (by fun_prop) (by growth_poly)
  intro n request log result hresult
  have hsplit := length_undelimit_add_dropDelimited_le request.2
  simp only [cwNonceSimWordStep] at hresult
  split_ifs at hresult
  · simp only [ProbComp.eval_map, BitString.eval_sampleList] at hresult
    obtain ⟨tag, htag, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hresult
    have ht := BitString.length_of_mem_support_uniformList htag
    exact Or.inr ⟨_, rfl, by enc_len [ht, encNonceTaggedMessage_apply, encNonceMessage_apply]⟩
  · exact Or.inl (congrArg Prod.snd (by simpa using hresult))

private noncomputable def adaptNonceForger (msgLen : ℕ → ℕ) (adversary : NonceMACForger) (n : ℕ) :=
  (ProbOracleComp.simulateState (adaptNonceStep msgLen n) (adversary n [])).run []

private theorem eval_nonceSimulateForger_eq_typed (msgLen : ℕ → ℕ)
    (adversary : NonceMACForger) (n : ℕ) :
    let run := ProbOracleComp.runWith nonceSimHandler (adaptNonceForger msgLen adversary n) []
    run.map Prod.fst = ProbComp.eval (nonceSimulateForger msgLen adversary n) ∧
      ∀ out log tr, ((out, log), tr) ∈ run.support → log = (tr.map ofBitTriple).reverse := by
  dsimp only [nonceSimulateForger]
  rw [ProbOracleComp.eval_runState]
  refine ProbOracleComp.runWith_run_interpret_map_fst_of_rep (adaptNonceStep msgLen n)
    nonceSimHandler (fun q log => ProbComp.eval (cwNonceSimWordStep msgLen n q log))
    (fun tr => (tr.map ofBitTriple).reverse) (fun q tr => ?_) (adversary n []) []
  dsimp only [adaptNonceStep, cwNonceSimWordStep]
  set msg := undelimit q.2
  set nonce := dropDelimited q.2
  by_cases hvalid : ((msg.length == msgLen n) && (nonce.length == n)) = true
  · have ⟨hm, hx⟩ := Bool.and_eq_true_iff.mp hvalid
    simp only [hvalid, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      nonceSimHandler, PMF.map, pmf_norm, ProbComp.eval_map, BitString.eval_sampleList,
      BitString.uniformList]
    refine ⟨rfl, fun reply log tr' hres => ?_⟩
    supp_cases hres with ⟨t, ⟨rfl, rfl⟩, rfl⟩
    simp [ofBitTriple, BitString.ofFn_ofList (beq_iff_eq.mp hm),
      BitString.ofFn_ofList (beq_iff_eq.mp hx)]
  · simp +contextual [Bool.eq_false_iff.mpr hvalid]

/-- Simulate chosen-nonce signing with independent uniform tags, then predict the digest
difference at the candidate nonce from the first signing response there. -/
noncomputable def nonceToDUF (msgLen : ℕ → ℕ) (adversary : NonceMACForger) (n : ℕ) :
    ProbComp (UHF.DifferenceGuess (List Bool) (List Bool)) :=
  (fun (out, log) => noncePredictWord (msgLen n) n out log) <$>
    nonceSimulateForger msgLen adversary n

/-- The nonce-based Carter–Wegman difference predictor runs in uniform strict PPT. -/
theorem isPPTOn_nonceToDUF {msgLen : ℕ → ℕ} {adversary : NonceMACForger}
    (hmsgLen : ComputableInPolyTime msgLen encUnary encUnary)
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    IsPPTOn encUnary (UHF.encDifferenceGuess encBits encBits) (nonceToDUF msgLen adversary) :=
  (isPPTOn_nonceSimulateForger hmsgLen hadversary).map_with (polyTime_noncePredictWord hmsgLen)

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
  simp only [UHF.differenceGame, ProbComp.eval_pure, Game.withSetup_pure,
    ProbComp.eval_bind, ProbComp.eval_uniform, heval, PMF.map_comp,
    PMF.bind_map, Function.comp_def, encBitString_apply]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨⟨out, log⟩, tr⟩ hmem => ?_
  dsimp only
  rw [hrepr out log tr hmem]
  have hw := hword out tr
  cases hguess : nonceDifferenceGuess tr (cand out) with
  | none => simp_all [checkNonceDifference]
  | some guess => simp_all [checkNonceDifference, UHF.DifferenceGuess.check, List.ofFn_inj]

private theorem cwNonceAccept_imp_checkNonceSUF (msgLen : ℕ → ℕ)
    (hash : ℕ → List Bool → List Bool → List Bool)
    (n : ℕ) (k : List Bool) (table : BitString n → BitString n)
    (cand : NonceTaggedMessage)
    (init : List NonceTaggedMessage)
    (tr : List ((BitString (msgLen n) × BitString n) × BitString n))
    (hsub : tr.map ofBitTriple <+ init.reverse)
    (hcheck : ((cand.msg.length == msgLen n) && (cand.nonce.length == n) &&
      decide (init.map (·.nonce)).Nodup && !init.contains cand &&
      (BitString.listXor n
        [hash n k cand.msg, (randomFunctionOracle n table cand.nonce).take n] == cand.tag)) =
        true) :
    checkNonceSUF
      (fun k (m : BitString (msgLen n)) => BitString.ofList n (hash n k (List.ofFn m)))
      k table tr (toBitTriple (msgLen n) n cand) = true := by
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    beq_iff_eq, decide_eq_true_eq, decide_eq_false_iff_not] at hcheck
  rcases hcheck with ⟨⟨⟨⟨hmsg, hnonce⟩, hnodup⟩, hnotmem⟩, htag_eq⟩
  have hround : ofBitTriple (toBitTriple (msgLen n) n cand) = cand :=
    ofBitTriple_toBitTriple hmsg hnonce (by rw [← htag_eq, BitString.length_listXor])
  have htr_nodup : (tr.map (fun e => e.1.2)).Nodup :=
    .of_map List.ofFn ((List.nodup_reverse.mpr hnodup).sublist
      (by simpa only [List.map_map, Function.comp_def, ofBitTriple, List.map_reverse] using
        hsub.map (·.nonce)))
  have htr_notmem : toBitTriple (msgLen n) n cand ∉ tr := fun hmem =>
    hnotmem (List.mem_reverse.mp (hsub.subset (hround ▸ List.mem_map_of_mem hmem)))
  simp only [checkNonceSUF, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_true_eq, decide_eq_false_iff_not]
  refine ⟨⟨htr_nodup, htr_notmem⟩, ?_⟩
  simpa only [verify, toBitTriple, BitString.ofFn_ofList hmsg, decide_eq_true_eq,
    randomFunctionOracle, hnonce, ↓reduceIte, BitString.listXor_pair,
    BitString.ofList_take, BitString.ofList_ofFn] using congrArg (BitString.ofList n) htag_eq

private theorem step_cwNonceLogHandler_randomFunctionOracle
    (msgLen : ℕ → ℕ) (hash : ℕ → List Bool → List Bool → List Bool)
    (n : ℕ) (k : List Bool) (table : BitString n → BitString n)
    (request : Unit × List Bool)
    (init : List NonceTaggedMessage)
    (tr : List ((BitString (msgLen n) × BitString n) × BitString n))
    (hsub : tr.map ofBitTriple <+ init.reverse) :
    let hashBit := fun k (m : BitString (msgLen n)) => BitString.ofList n (hash n k (List.ofFn m))
    let rhs := ProbOracleComp.runWith (nonceFnHandler hashBit k table)
      (adaptNonceStep msgLen n request init) tr
    rhs.map Prod.fst =
      ProbComp.eval
        (OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifFin (fun req =>
            pure (randomFunctionOracle n table req.2)))
          (cwNonceLogHandler msgLen hash n k request init)) ∧
      ∀ reply wstate' tstate', ((reply, wstate'), tstate') ∈ rhs.support →
        tstate'.map ofBitTriple <+ wstate'.reverse := by
  dsimp only [cwNonceLogHandler, adaptNonceStep]
  set msg := undelimit request.2
  set nonce := dropDelimited request.2
  by_cases hcond : (msg.length == msgLen n && nonce.length == n) = true
  · simp only [hcond, ↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      nonceFnHandler, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff]
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    rcases hcond with ⟨hmsg, hnonce⟩
    have htag : List.ofFn (sign
        (fun k (m : BitString (msgLen n)) => BitString.ofList n (hash n k (List.ofFn m)))
        k (table (BitString.ofList n nonce)) (BitString.ofList (msgLen n) msg)) =
        BitString.listXor n [hash n k msg, (randomFunctionOracle n table nonce).take n] := by
      simp [sign, BitString.ofFn_ofList hmsg, randomFunctionOracle, hnonce,
        BitString.listXor_pair, BitString.ofList_take]
    refine ⟨by simp [pmf_norm, Functor.map_map, OracleComp.interpret_map,
        ProbOracleComp.interpret_query, htag], ?_⟩
    rintro _ _ _ ⟨⟩
    rw [id_eq, List.map_append, List.map_singleton, List.reverse_cons]
    exact hsub.append
      (by simp [ofBitTriple, BitString.ofFn_ofList hmsg, BitString.ofFn_ofList hnonce])
  · simp only [Bool.eq_false_iff.2 hcond, Bool.false_eq_true, ↓reduceIte,
      ProbOracleComp.runWith_pure, OracleComp.interpret_pure, ProbComp.eval_pure, PMF.pure_map,
      PMF.support_pure, Set.mem_singleton_iff, true_and]
    rintro _ _ _ ⟨⟩
    exact hsub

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
  eval_prfIdealGame_prfLogDistinguisher_le seed (cwNonceLogHandler msgLen hash)
    adversary _ _ n (nonceFnHandler _) (adaptNonceStep msgLen n) []
    (fun tr init => tr.map ofBitTriple <+ init.reverse)
    (fun k table res => checkNonceSUF _ k table res.2 (toBitTriple (msgLen n) n res.1.1))
    (List.Sublist.refl [])
    (step_cwNonceLogHandler_randomFunctionOracle msgLen hash n)
    (cwNonceAccept_imp_checkNonceSUF msgLen hash n)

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
      max (ε : ℝ) ((2 : ℝ) ^ n)⁻¹ := by
  let hashBit : List Bool → BitString (msgLen n) → BitString n :=
    fun k m => BitString.ofList n (hash n k (List.ofFn m))
  refine (eval_prfIdealGame_prfNonceToPrfDistinguisher_le_typed
    msgLen seed hash adversary n).trans ?_
  rw [seed_uniform_probOracleComp_checkNonceSUF_eq_simulated (ProbComp.eval (seed n)) hashBit
    (adaptNonceForger msgLen adversary n) (fun out => toBitTriple (msgLen n) n out.1)]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  refine bind_apply_le_on_support _ fun ⟨out, tr⟩ _ => ?_
  ennreal_to_real
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using
    seed_uniform_checkNonceSUF_le hh tr (toBitTriple (msgLen n) n out.1)

private theorem eval_prfIdealGame_prfNonceToPrfDistinguisher_le_duf
    {K : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    (keyCode : ∀ n, K n ↪ List Bool) {msgLen : ℕ → ℕ} {seed : ℕ → ProbComp (List Bool)}
    {hash : ℕ → List Bool → List Bool → List Bool} {n : ℕ} (adversary : NonceMACForger)
    (hseed : ProbComp.eval (seed n) = (PMF.uniformOfFintype (K n)).map (keyCode n)) :
    let duf := UHF.differenceGame (fun d => pure d) (fun sec _ msg => msg.length == msgLen sec)
      (fun sec d (k : K d) msg => BitString.ofList d (hash sec (keyCode d k) msg))
      encBitString (fun p => nonceToDUF msgLen adversary p.1) n
    Pr[prfIdealGame id id (prfNonceToPrfDistinguisher msgLen seed hash adversary) n] ≤
      Pr[duf] + ((2 : ℝ) ^ n)⁻¹ := by
  dsimp only
  refine (eval_prfIdealGame_prfNonceToPrfDistinguisher_le_typed
    msgLen seed hash adversary n).trans ?_
  have h := seed_uniform_probOracleComp_checkNonceSUF_le_add_prediction (ProbComp.eval (seed n))
    (fun k (msg : BitString (msgLen n)) => BitString.ofList n (hash n k (List.ofFn msg)))
    (adaptNonceForger msgLen adversary n) (fun (out, _) => toBitTriple (msgLen n) n out)
  obtain ⟨hsim, hrepr⟩ := eval_nonceSimulateForger_eq_typed msgLen adversary n
  have hduf := differenceGame_eq_bind_checkNonceDifference msgLen keyCode hash
    (nonceToDUF msgLen adversary) n _ (noncePredictWord (msgLen n) n)
    (fun tr => (tr.map ofBitTriple).reverse) (toBitTriple (msgLen n) n)
    (by rw [nonceToDUF, ProbComp.eval_map, hsim]) hrepr
    (fun out tr => by
      rw [show @ofBitTriple (msgLen n) n = fun ((m, x), t) =>
          (⟨⟨List.ofFn m, List.ofFn x⟩, List.ofFn t⟩ : NonceTaggedMessage) from rfl,
        noncePredictWord_eq_typed]
      dsimp only [toBitTriple]
      cases nonceDifferenceGuess tr _ <;> rfl)
  rw [hseed] at h ⊢
  rw [hduf]
  simpa only [BitString.card, Nat.cast_pow, Nat.cast_ofNat] using h

private theorem real_acceptance_le_of_ideal_le {real ideal : Game} {c : ℝ}
    (hideal : Pr[ideal] ≤ c) :
    Pr[real] ≤ c + Game.advantage real ideal := by
  rw [← Game.coe_succProbability]
  exact (Game.coe_succProbability_le_add_of_advantage_le le_rfl).trans (add_le_add hideal le_rfl)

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
  rw [← eval_prfRealGame_prfNonceToPrfDistinguisher hmsgLen hseed hhash hfamily adversary n]
  exact real_acceptance_le_of_ideal_le
    ((eval_prfIdealGame_prfNonceToPrfDistinguisher_le hh adversary).trans
      (max_le_add_of_nonneg (NNReal.coe_nonneg _) (inv_nonneg.mpr (pow_nonneg zero_le_two _))))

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
  dsimp only
  rw [← eval_prfRealGame_prfNonceToPrfDistinguisher hmsgLen hseed hhash hfamily adversary n]
  exact real_acceptance_le_of_ideal_le
    (eval_prfIdealGame_prfNonceToPrfDistinguisher_le_duf keyCode adversary hseedLaw)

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
    (carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hprf.polyTime).SUFCMA := by
  refine NonceMACScheme.SUFCMA.of_negligible fun adversary hadversary => ?_
  have hdist := hprf.secure (prfNonceToPrfDistinguisher msgLen seed hash adversary)
    (isOraclePPT_prfNonceToPrfDistinguisher hmsgLen hseed hhash hadversary)
  have hpredict := hduf.negligible_succProbability (fun p => nonceToDUF msgLen adversary p.1)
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
    (carterWegmanNonceMAC msgLen seed hash family hmsgLen hseed hhash hprf.polyTime).SUFCMA := by
  refine NonceMACScheme.SUFCMA.of_negligible fun adversary hadversary => ?_
  have hdist := hprf.secure (prfNonceToPrfDistinguisher msgLen seed hash adversary)
    (isOraclePPT_prfNonceToPrfDistinguisher hmsgLen hseed hhash hadversary)
  negligible using fun n =>
    sufCmaGame_carterWegmanNonceMAC_toReal_le hmsgLen hseed hhash hprf.polyTime (hh n) adversary

end Nonce

end Cslib.Crypto.Protocols.CarterWegman
