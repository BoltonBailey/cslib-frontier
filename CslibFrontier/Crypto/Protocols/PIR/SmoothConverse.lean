/-
Copyright (c) 2026 Samuel Schlesinger, Mayank Rathee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Mayank Rathee
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LocallyDecodable.OneQuery
public import CslibFrontier.Crypto.Protocols.PIR.Statistical
public import CslibFrontier.Languages.Probabilistic.Rational
public import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.SupportTsum
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.SuppCases

/-!
# Smooth codes from private information retrieval schemes

In the converse direction to `PIR.SmoothCode` ([Yekhanin, Lemma 6.2][Yekhanin2012]),
[Goldreich, Karloff, Schulman and Trevisan, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006]
(after [Katz and Trevisan][KatzTrevisan2000], restated for perfectly private two-server schemes as
[Kerenidis and de Wolf, Appendix B, Lemma 3][KerenidisDeWolf2004]) converts any one-round PIR
scheme into a smooth code by tabulating all server answers and duplicating heavily queried entries.

Given a one-round scheme `P : PIR.Scheme ι S R Q A` over finite server and query alphabets `S`, `Q`
(`l = |S| · |Q|`) and a reference index `i₀ : ι`:

* **Replicated answer code (`PIR.smoothCode P i₀`).** Each server-query pair `(s, q) : S × Q` has
  rational query probability `p₀(s, q) = ProbComp.evalRat (P.serverQuery s i₀) q` under `i₀` and is
  replicated `smoothCopies P i₀ (s, q) = max 1 ⌈p₀(s, q) · l⌉₊` times in `SmoothPos P i₀`, with
  every copy storing `P.answer s x q`. Because `max 1 ⌈r⌉₊ ≤ 1 + r` for all `r ≥ 0` and
  `∑_{(s, q)} p₀(s, q) = |S|`, the codeword length satisfies
  `|SmoothPos P i₀| ≤ (|S| + 1) · |S| · |Q|` (`card_smoothPos_le`), recovering `m ≤ 6 · |Q|` when
  `|S| = 2` (`card_smoothPos_le_six_mul`).
* **Non-adaptive smooth decoder with statistical-privacy rejection (`PIR.smoothDecoder P i₀`).**
  To decode `x i`, the decoder draws `(r, q) ← P.query i` and a fallback coin `guess` upfront; for
  each server `s`, if `pᵢ(s, q s) ≤ p₀(s, q s)` it picks a uniform copy of `(s, q s)`, whereas if
  `p₀(s, q s) < pᵢ(s, q s)` it keeps `(s, q s)` with exact rational probability `p₀ / pᵢ` via
  `ProbComp.bernoulliRat` and otherwise rejects the slot. If every server slot survives, the
  decoder reads all `|S|` selected positions non-adaptively via `Code.readAll` and runs
  `P.reconstruct i r`; if any slot was rejected, it enters failure mode without querying the
  codeword and outputs `guess`. Thus:
  - each execution makes at most `|S|` non-adaptive queries with oblivious expected reads
    (`isQueryBounded_smoothDecoder`, `isNonadaptive_smoothDecoder`,
    `hasObliviousReads_smoothDecoder`);
  - each codeword position is read at most `min(p₀, pᵢ) / smoothCopies ≤ 1 / l ≤ (|S| + 1) / m`
    times in expectation (`expectedReads_smoothDecoder_le`);
  - when each server's query distributions are `δ`-close in total variation (`CloseTo`) to those
    at `i₀` (`Scheme.IsStatPrivateAt`, implied by `δ`-statistical privacy `Scheme.IsStatPrivate`)
    and `P` recovers each bit with advantage `ε` (`Scheme.Recovers`), failure mode occurs with
    probability at most `|S| · δ` and still guesses `x i` with probability `1 / 2`, so
    `smoothDecoder P i₀` is a `(|S|, |S| + 1, ε - |S| · δ / 2)`-smooth decoder
    (`isSmoothDecoder_smoothDecoder`), specializing at `|S| = 2` to `(2, 3, ε - δ)`
    (`isSmoothDecoder_smoothDecoder_two`, GKST Lemma 7.1) and under perfect privacy (`δ = 0`) to
    `(|S|, |S| + 1, ε)` (`isSmoothDecoder_smoothDecoder_of_isPrivate`) with exact output-law
    preservation (`decodeLaw_smoothDecoder_of_isPrivate`).
* **Structural clauses of GKST Lemma 7.1:**
  - *Item 1 (Linearity):* when server answers are additive in `x`, `smoothCode P i₀` is an
    `AddMonoidHom` (`smoothCode_zero`, `smoothCode_add`, `smoothCodeAddHom`).
  - *Item 2 (Predetermined answer coordinates):* `smoothCoins P i₀ i` exposes the sampled private
    state `st.state : R` alongside the selected positions `st.slots`; when `P.reconstruct i r`
    depends on each `a s : κ → γ` only on a predetermined subset `sel i r s : Finset κ`, masking
    retrieved codeword entries outside `sel i st.state s` leaves `smoothDecoder P i₀ i` unchanged
    (`smoothDecoder_eq_of_predetermined`).
* **Single-server noisy / statistically-private answer bound:** combining
  `isSmoothDecoder_smoothDecoder` at `[Unique S]` (`q = 1, c = 2`) with
  `Code.IsSmoothDecoder.four_mul_card_mul_sq_le` (`OneQuery.lean`) yields
  `|ι| · (ε - δ / 2)² ≤ |A| - 1` (`card_mul_sq_le_card_answer_sub_one_of_statPrivate`, and
  `|ι| · ε² ≤ |A| - 1` under `P.IsPrivate`), complementing `PIR.SingleServer`'s
  perfect-correctness bound `2 ^ |ι| ≤ |A|`.

## Model boundaries

In GKST Definition 2.1, smoothness bounds the probability of querying each position `j` by `c / m`
for a non-adaptive decoder. Here `smoothDecoder P i₀` draws all query positions before making any
oracle call, makes zero queries in failure mode, and otherwise queries one position per distinct
server `s : S`, so no execution queries the same position `j` twice; expected reads and query
probability therefore coincide, and bounding `Code.expectedReads` establishes
`Code.IsSmoothDecoder`. Neither machine running time nor fair-coin simulation of rational `unifFin`
draws is certified here.

## Main definitions

* `Cslib.Crypto.Protocols.PIR.smoothCopies`, `Cslib.Crypto.Protocols.PIR.SmoothPos`,
  `Cslib.Crypto.Protocols.PIR.smoothCode`: replicated PIR answer table and smooth code.
* `Cslib.Crypto.Protocols.PIR.SmoothCoins`, `Cslib.Crypto.Protocols.PIR.smoothKeepRatio`,
  `Cslib.Crypto.Protocols.PIR.smoothCoins`, `Cslib.Crypto.Protocols.PIR.smoothDecoder`:
  GKST non-adaptive smooth decoder and upfront coin draw with statistical-privacy failure mode.
* `Cslib.Crypto.Protocols.PIR.smoothCodeAddHom`: linearity refinement (GKST Lemma 7.1, item 1).

## Main results

* `Cslib.Crypto.Protocols.PIR.card_smoothPos_le`,
  `Cslib.Crypto.Protocols.PIR.card_smoothPos_le_six_mul`: codeword length `≤ (|S| + 1) |S| |Q|`
  (`≤ 6 |Q|` for two servers).
* `Cslib.Crypto.Protocols.PIR.isSmoothDecoder_smoothDecoder`,
  `Cslib.Crypto.Protocols.PIR.isSmoothDecoder_smoothDecoder_two`,
  `Cslib.Crypto.Protocols.PIR.isSmoothDecoder_smoothDecoder_of_isPrivate`: GKST Lemma 7.1 and
  Kerenidis–de Wolf Appendix B Lemma 3.
* `Cslib.Crypto.Protocols.PIR.decodeLaw_smoothDecoder_of_isPrivate`: exact output law preservation
  under perfect privacy.
* `Cslib.Crypto.Protocols.PIR.smoothCodeAddHom`,
  `Cslib.Crypto.Protocols.PIR.smoothDecoder_eq_of_predetermined`: GKST Lemma 7.1 items 1–2.
* `Cslib.Crypto.Protocols.PIR.card_mul_sq_le_card_answer_sub_one_of_statPrivate`,
  `Cslib.Crypto.Protocols.PIR.card_mul_sq_le_card_answer_sub_one_of_isPrivate`: noisy /
  statistically-private single-server answer-alphabet lower bounds.

## References

* [O. Goldreich, H. Karloff, L. J. Schulman, L. Trevisan, *Lower bounds for linear locally
  decodable codes and private information retrieval*][GoldreichKarloffSchulmanTrevisan2006],
  Section 1.2 (Definition 1.7), Section 2.1 (Definition 2.1), and Section 7.1 (Lemma 7.1);
  checked against ECCC TR01-080 (pp. 4, 6, 19–20)
* [I. Kerenidis, R. de Wolf, *Exponential lower bound for 2-query locally decodable codes via a
  quantum argument*][KerenidisDeWolf2004], Appendix B, Lemma 3 (p. 16 of arXiv:quant-ph/0208062v2)
* [J. Katz, L. Trevisan, *On the efficiency of local decoding procedures for error-correcting
  codes*][KatzTrevisan2000]
-/

public section

open scoped NNReal ENNReal BigOperators

namespace Cslib.Crypto.Protocols.PIR

open Code OracleComp ProbOracleComp Probability

section SmoothCode

variable {ι S R Q A : Type}

/-- Replication count `max 1 ⌈p₀(s, q) · (|S| · |Q|)⌉₊` of server-query pair `sq = (s, q)` in the
GKST smooth-code construction with reference index `i₀`
[GKST, Section 7.1, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006]. Clamping below at `1`
matches the proof's low-probability case (`p_j ≤ 1 / l` gets one copy even when `p_j = 0`) without
increasing the `(k + 1) k |Q|` length bound. -/
@[expose] def smoothCopies (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) (sq : S × Q) : ℕ :=
  max 1 ⌈ProbComp.evalRat (P.serverQuery sq.1 i₀) sq.2 * (Fintype.card S * Fintype.card Q : ℚ)⌉₊

theorem smoothCopies_eq (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) (sq : S × Q) :
    smoothCopies P i₀ sq =
      max 1
        ⌈ProbComp.evalRat (P.serverQuery sq.1 i₀) sq.2 * (Fintype.card S * Fintype.card Q : ℚ)⌉₊ :=
  rfl

theorem smoothCopies_pos (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) (sq : S × Q) : 0 < smoothCopies P i₀ sq :=
  lt_max_of_lt_left Nat.zero_lt_one

/-- Codeword positions of the GKST smooth code: pairs `⟨(s, q), idx⟩` with `idx` ranging over the
`smoothCopies P i₀ (s, q)` copies of `(s, q)`. -/
abbrev SmoothPos (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q] (i₀ : ι) : Type :=
  Σ sq : S × Q, Fin (smoothCopies P i₀ sq)

/-- The GKST smooth code `C : (ι → Bool) → SmoothPos P i₀ → A`: every copy of `(s, q)` stores
`P.answer s x q`
[GKST, Section 7.1, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006]. -/
def smoothCode (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) (x : ι → Bool) : SmoothPos P i₀ → A
  | ⟨(s, q), _⟩ => P.answer s x q

@[simp] theorem smoothCode_apply (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) (x : ι → Bool) (sq : S × Q) (idx : Fin (smoothCopies P i₀ sq)) :
    smoothCode P i₀ x ⟨sq, idx⟩ = P.answer sq.1 x sq.2 := by
  rfl

/-- **Codeword length bound** ([GKST, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006]): the
replicated table has at most `(|S| + 1) · |S| · |Q|` positions. -/
theorem card_smoothPos_le (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) :
    Fintype.card (SmoothPos P i₀) ≤ (Fintype.card S + 1) * Fintype.card S * Fintype.card Q := by
  set l : ℕ := Fintype.card S * Fintype.card Q
  suffices (Fintype.card (SmoothPos P i₀) : ℝ) ≤
      ((Fintype.card S + 1) * Fintype.card S * Fintype.card Q : ℕ) by exact_mod_cast this
  simp only [Fintype.card_sigma, Fintype.card_fin, Nat.cast_sum]
  refine (Finset.sum_le_sum (g := fun sq : S × Q =>
      1 + (ProbComp.eval (P.serverQuery sq.1 i₀) sq.2).toReal * l) fun sq _ => ?_).trans_eq ?_
  · have hr0 : 0 ≤ ProbComp.evalRat (P.serverQuery sq.1 i₀) sq.2 * (l : ℚ) :=
      mul_nonneg (ProbComp.evalRat_nonneg _ _) (Nat.cast_nonneg l)
    rw [smoothCopies_eq, Nat.cast_max, Nat.cast_one, ← ProbComp.coe_evalRat_eq_toReal_eval]
    exact max_le (by exact_mod_cast le_add_of_nonneg_right hr0)
      (by exact_mod_cast (Nat.ceil_lt_add_one hr0).le.trans_eq (add_comm _ 1))
  · simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, ← Finset.sum_mul, Fintype.sum_prod_type, PMF.sum_toReal, Fintype.card_prod]
    push_cast [l]
    ring

/-- Two-server specialization of `card_smoothPos_le`: `m ≤ 6 · |Q|`
([GKST, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006];
[Kerenidis and de Wolf, Appendix B, Lemma 3][KerenidisDeWolf2004]). -/
theorem card_smoothPos_le_six_mul (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (hS : Fintype.card S = 2) (i₀ : ι) :
    Fintype.card (SmoothPos P i₀) ≤ 6 * Fintype.card Q := by
  simpa [hS] using card_smoothPos_le P i₀

/-! ### Linearity preservation (GKST Lemma 7.1, item 1) -/

theorem smoothCode_zero (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q] [Zero A]
    (hzero : ∀ s q, P.answer s 0 q = 0) (i₀ : ι) :
    smoothCode P i₀ 0 = 0 :=
  funext fun ⟨(s, q), _⟩ => hzero s q

theorem smoothCode_add (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q] [Add A]
    (hadd : ∀ s x y q, P.answer s (x + y) q = P.answer s x q + P.answer s y q)
    (i₀ : ι) (x y : ι → Bool) :
    smoothCode P i₀ (x + y) = smoothCode P i₀ x + smoothCode P i₀ y :=
  funext fun ⟨(s, q), _⟩ => hadd s x y q

/-- **Linearity preservation** ([GKST, Lemma 7.1, item 1][GoldreichKarloffSchulmanTrevisan2006]):
when each server's answer map `x ↦ P.answer s x q` is an additive homomorphism (for instance, XOR
linear combinations of database bits over `GF(2)`), `smoothCode P i₀` is an `AddMonoidHom`. -/
def smoothCodeAddHom (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    [AddZeroClass A] (hzero : ∀ s q, P.answer s 0 q = 0)
    (hadd : ∀ s x y q, P.answer s (x + y) q = P.answer s x q + P.answer s y q) (i₀ : ι) :
    (ι → Bool) →+ (SmoothPos P i₀ → A) where
  toFun := smoothCode P i₀
  map_zero' := smoothCode_zero P hzero i₀
  map_add' := smoothCode_add P hadd i₀

end SmoothCode

/-! ### The GKST smooth decoder -/

section SmoothDecoder

variable {ι S R Q A : Type}

/-- Upfront random coins sampled by `smoothDecoder` before making any oracle query. -/
structure SmoothCoins (R : Type) (k : ℕ) (Pos : Type) where
  /-- Client private state from `P.query i`. -/
  state : R
  /-- Uniform fallback bit returned when any server slot enters failure mode. -/
  guess : Bool
  /-- Per-server optional codeword position (`none` signals failure mode on that slot). -/
  slots : Fin k → Option Pos

/-- Acceptance probability ratio `p₀(s, q) / pᵢ(s, q)` (clamped to `1` when `pᵢ ≤ p₀`) used by
the GKST statistical-privacy rejection step
[GKST, Section 7.1, Lemma 7.1, p. 20][GoldreichKarloffSchulmanTrevisan2006]. -/
@[expose] def smoothKeepRatio (P : Scheme ι S R Q A) [DecidableEq Q] (i₀ i : ι)
    (s : S) (q : Q) : ℚ :=
  let p₀ := ProbComp.evalRat (P.serverQuery s i₀) q
  let pᵢ := ProbComp.evalRat (P.serverQuery s i) q
  if pᵢ ≤ p₀ then 1 else p₀ / pᵢ

theorem smoothKeepRatio_eq (P : Scheme ι S R Q A) [DecidableEq Q] (i₀ i : ι)
    (s : S) (q : Q) :
    smoothKeepRatio P i₀ i s q =
      if ProbComp.evalRat (P.serverQuery s i) q ≤ ProbComp.evalRat (P.serverQuery s i₀) q then 1
      else ProbComp.evalRat (P.serverQuery s i₀) q / ProbComp.evalRat (P.serverQuery s i) q :=
  rfl

/-- Per-server coin draw for `smoothDecoder`: keep `(s, q)` with probability
`smoothKeepRatio P i₀ i s q`, and when kept pick a uniform replica of `(s, q)`. -/
private noncomputable def smoothSlotCoins (P : Scheme ι S R Q A) [Fintype S] [Fintype Q]
    [DecidableEq Q] (i₀ i : ι) (s : S) (q : Q) : ProbComp (Option (SmoothPos P i₀)) := do
  let keep ← ProbComp.bernoulliRat (smoothKeepRatio P i₀ i s q)
  if keep then
    let _ : Nonempty (Fin (smoothCopies P i₀ (s, q))) := ⟨⟨0, smoothCopies_pos P i₀ (s, q)⟩⟩
    let idx ← ProbComp.uniform (Fin (smoothCopies P i₀ (s, q)))
    pure (some ⟨(s, q), idx⟩)
  else
    pure none

/-- Upfront private-coin draw of the GKST smooth decoder before making any oracle queries. -/
noncomputable def smoothCoins (P : Scheme ι S R Q A) [Fintype S] [Fintype Q]
    [DecidableEq Q] (i₀ i : ι) :
    ProbComp (SmoothCoins R (Fintype.card S) (SmoothPos P i₀)) := do
  let eS := Fintype.equivFin S
  let rq ← P.query i
  let guess ← ProbComp.uniform Bool
  let slots ← OracleComp.pi fun k : Fin (Fintype.card S) =>
    smoothSlotCoins P i₀ i (eS.symm k) (rq.2 (eS.symm k))
  pure ⟨rq.1, guess, slots⟩

/-- **GKST smooth decoder** ([GKST, Section 7.1, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006]):
sample `st ← smoothCoins P i₀ i`; if every server slot survived (`∀ idx, (st.slots idx).isSome`),
read all `|S|` selected codeword positions non-adaptively via `Code.readAll` and run
`P.reconstruct i st.state`; otherwise output the uniform fallback bit `st.guess` without querying
the codeword. -/
noncomputable def smoothDecoder (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) : LocalDecoder ι (SmoothPos P i₀) A := fun i => do
  let st ← sample (smoothCoins P i₀ i)
  if h : ∀ idx, (st.slots idx).isSome then
    let ans ← readAll fun idx => (st.slots idx).get (h idx)
    pure (P.reconstruct i st.state fun s => ans (Fintype.equivFin S s))
  else
    pure st.guess

theorem isQueryBounded_smoothDecoder (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ : ι) (i : ι) : (smoothDecoder P i₀ i).IsQueryBounded (Fintype.card S) := by
  refine ProbOracleComp.isCostBounded_sample_bind fun st => ?_
  split_ifs with h
  · exact (isQueryBounded_readAll (Γ := A) fun idx => (st.slots idx).get (h idx)).bind_pure
  · exact (IsCostBounded.pure _ 0).mono (Nat.zero_le _)

private noncomputable def smoothPlan (P : Scheme ι S R Q A) [Fintype S] [Fintype Q] [DecidableEq Q]
    (i₀ i : ι) (st : SmoothCoins R (Fintype.card S) (SmoothPos P i₀)) :
    NonadaptivePlan (SmoothPos P i₀) A (Fintype.card S) :=
  if h : ∀ k, (st.slots k).isSome then
    NonadaptivePlan.ofTuple (fun idx => (st.slots idx).get (h idx))
      (fun ans => P.reconstruct i st.state fun s => ans (Fintype.equivFin S s))
  else
    ⟨fun _ => none, fun _ => st.guess⟩

theorem isNonadaptive_smoothDecoder (P : Scheme ι S R Q A) [Fintype S]
    [Fintype Q] [DecidableEq Q] (i₀ : ι) (i : ι) :
    IsNonadaptive (Fintype.card S) (smoothDecoder P i₀ i) := by
  refine ⟨isQueryBounded_smoothDecoder P i₀ i, smoothPlan P i₀ i <$> smoothCoins P i₀ i,
    fun y => ?_⟩
  simp only [smoothDecoder, decodeTraceLaw_nonadaptivePlan, decodeTraceLaw_bind,
    decodeTraceLaw_sample, pmf_norm, PMF.map, List.nil_append, Prod.mk.eta]
  refine congrArg (ProbComp.eval (smoothCoins P i₀ i)).bind (funext fun st => ?_)
  split_ifs with h
  · rw [smoothPlan, dite_eq_left h,
      show (NonadaptivePlan.ofTuple (fun idx => (st.slots idx).get (h idx)) _).queries =
        some ∘ fun idx => (st.slots idx).get (h idx) from
          funext (NonadaptivePlan.queries_ofTuple _ _)]
    simp [NonadaptivePlan.eval_ofTuple, ← List.map_ofFn, List.filterMap_map, Function.comp_apply]
  · simp [smoothPlan, dite_eq_right h, NonadaptivePlan.eval]

theorem hasObliviousReads_smoothDecoder (P : Scheme ι S R Q A) [Fintype S] [DecidableEq S]
    [Fintype Q] [DecidableEq Q] (i₀ : ι) (i : ι) :
    HasObliviousReads (smoothDecoder P i₀ i) :=
  (isNonadaptive_smoothDecoder P i₀ i).hasObliviousReads

private theorem toReal_eval_smoothSlotCoins_some (P : Scheme ι S R Q A) [Fintype S] [DecidableEq S]
    [Fintype Q] [DecidableEq Q] (i₀ i : ι) (s : S) (q : Q) (j : SmoothPos P i₀) :
    (ProbComp.eval (smoothSlotCoins P i₀ i s q) (some j)).toReal =
      if j.1 = (s, q) then
        (ProbComp.eval (ProbComp.bernoulliRat (smoothKeepRatio P i₀ i s q)) true).toReal /
          smoothCopies P i₀ (s, q)
      else 0 := by
  rcases j with ⟨sq', idx'⟩
  by_cases hsq : sq' = (s, q)
  · subst hsq
    simp [smoothSlotCoins, pmf_norm, PMF.bind_apply, ProbComp.eval_uniform,
      PMF.uniformOfFintype_apply, ENNReal.toReal_mul, div_eq_mul_inv]
  · simp [smoothSlotCoins, hsq, pmf_norm, PMF.bind_apply, ProbComp.eval_uniform]

private theorem eval_smoothSlotCoins_none (P : Scheme ι S R Q A) [Fintype S]
    [Fintype Q] [DecidableEq Q] (i₀ i : ι) (s : S) (q : Q) :
    ProbComp.eval (smoothSlotCoins P i₀ i s q) none =
      ProbComp.eval (ProbComp.bernoulliRat (smoothKeepRatio P i₀ i s q)) false := by
  simp [smoothSlotCoins, pmf_norm, ProbComp.eval_uniform]

private theorem mul_keepProb_eq_min (P : Scheme ι S R Q A) [DecidableEq Q]
    (i₀ i : ι) (s : S) (q : Q) :
    (ProbComp.eval (P.serverQuery s i) q).toReal *
        (ProbComp.eval (ProbComp.bernoulliRat (smoothKeepRatio P i₀ i s q)) true).toReal =
      min (ProbComp.eval (P.serverQuery s i₀) q).toReal
        (ProbComp.eval (P.serverQuery s i) q).toReal := by
  rw [← ProbComp.coe_evalRat_eq_toReal_eval (P.serverQuery s i),
    ← ProbComp.coe_evalRat_eq_toReal_eval (P.serverQuery s i₀), smoothKeepRatio]
  exact ProbComp.mul_toReal_eval_bernoulliRat_true_eq_min (ProbComp.evalRat_nonneg _ _)

/-- Joint law of the PIR query draw `(r, q) ← P.query i` and the sampled per-server slots `slots`,
marginalizing out the independent fallback coin `guess`. -/
private noncomputable def smoothJoint (P : Scheme ι S R Q A) [Fintype S] [Fintype Q]
    [DecidableEq Q] (i₀ i : ι) :
    PMF ((R × (S → Q)) × (Fin (Fintype.card S) → Option (SmoothPos P i₀))) :=
  let eS := Fintype.equivFin S
  (ProbComp.eval (P.query i)).bind fun rq =>
    (ProbComp.eval (OracleComp.pi fun k : Fin (Fintype.card S) =>
      smoothSlotCoins P i₀ i (eS.symm k) (rq.2 (eS.symm k)))).map (rq, ·)

private theorem smoothJoint_map_fst (P : Scheme ι S R Q A) [Fintype S] [Fintype Q]
    [DecidableEq Q] (i₀ i : ι) :
    (smoothJoint P i₀ i).map Prod.fst = ProbComp.eval (P.query i) :=
  Probability.PMF.map_fst_bind_pair _ _

private theorem smoothJoint_map_slot (P : Scheme ι S R Q A) [Fintype S] [Fintype Q]
    [DecidableEq Q] (i₀ i : ι) (k : Fin (Fintype.card S)) :
    (smoothJoint P i₀ i).map (fun p => p.2 k) =
      (ProbComp.eval (P.serverQuery ((Fintype.equivFin S).symm k) i)).bind
        (fun q => ProbComp.eval (smoothSlotCoins P i₀ i ((Fintype.equivFin S).symm k) q)) := by
  simp only [smoothJoint, P.eval_serverQuery, pmf_norm, ProbComp.eval_pi,
    Probability.PMF.pi_map_eval]

private theorem mem_support_smoothJoint_slot (P : Scheme ι S R Q A) [Fintype S]
    [Fintype Q] [DecidableEq Q] (i₀ i : ι)
    {p : (R × (S → Q)) × (Fin (Fintype.card S) → Option (SmoothPos P i₀))}
    (hp : p ∈ (smoothJoint P i₀ i).support) (k : Fin (Fintype.card S)) :
    p.2 k ∈ (ProbComp.eval (smoothSlotCoins P i₀ i ((Fintype.equivFin S).symm k)
      (p.1.2 ((Fintype.equivFin S).symm k)))).support := by
  supp_cases hp [smoothJoint] with ⟨_, _, _, hslots, rfl⟩
  exact (ProbComp.mem_support_pi_iff _ _).mp hslots k

private theorem smoothCode_get_eq_answer (P : Scheme ι S R Q A) [Fintype S]
    [Fintype Q] [DecidableEq Q] (i₀ : ι) (x : ι → Bool) (i : ι)
    {p : (R × (S → Q)) × (Fin (Fintype.card S) → Option (SmoothPos P i₀))}
    (hp : p ∈ (smoothJoint P i₀ i).support) (hall : ∀ k, (p.2 k).isSome) (s : S) :
    smoothCode P i₀ x ((p.2 (Fintype.equivFin S s)).get (hall (Fintype.equivFin S s))) =
      P.answer s x (p.1.2 s) := by
  have hk := mem_support_smoothJoint_slot P i₀ i hp (Fintype.equivFin S s)
  rw [← Option.some_get (hall (Fintype.equivFin S s)), Equiv.symm_apply_apply] at hk
  supp_cases hk [smoothSlotCoins] with ⟨_ | _, _, hk⟩
  · supp_cases hk [Bool.false_eq_true]
  · supp_cases hk with ⟨_, h⟩
    exact congrArg (smoothCode P i₀ x) (Option.some.inj h)

private theorem eval_smoothCoins_eq (P : Scheme ι S R Q A) [Fintype S] [Fintype Q]
    [DecidableEq Q] (i₀ i : ι) :
    ProbComp.eval (smoothCoins P i₀ i) =
      (smoothJoint P i₀ i).bind fun p =>
        (PMF.uniformOfFintype Bool).map fun g => ⟨p.1.1, g, p.2⟩ := by
  simp only [smoothCoins, smoothJoint, ProbComp.eval_uniform, pmf_norm]
  pmf_swap

private theorem decodeLaw_smoothDecoder_eq_bind_smoothJoint (P : Scheme ι S R Q A)
    [Fintype S] [Fintype Q] [DecidableEq Q] (i₀ : ι) (x : ι → Bool) (i : ι) :
    decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x) =
      (smoothJoint P i₀ i).bind fun p =>
        if h : ∀ k, (p.2 k).isSome then
          PMF.pure (P.reconstruct i p.1.1
            fun s => smoothCode P i₀ x
              ((p.2 (Fintype.equivFin S s)).get (h (Fintype.equivFin S s))))
        else
          PMF.uniformOfFintype Bool := by
  simp only [smoothDecoder, decodeLaw_bind, decodeLaw_sample, eval_smoothCoins_eq, pmf_norm]
  refine congrArg (smoothJoint P i₀ i).bind (funext fun p => ?_)
  by_cases h : ∀ k, (p.2 k).isSome
  · refine (congrArg _ (funext fun _ => ?_)).trans (PMF.bind_const _ _)
    simp only [dite_eq_left h, decodeLaw_bind, decodeLaw_readAll, decodeLaw_pure, PMF.pure_bind,
      Function.comp_apply]
  · simp [dite_eq_right h]

/-- **Smoothness of the GKST decoder**: against every received word `y` (obliviously), each
position `j : SmoothPos P i₀` is read at most `(|S| + 1) / |SmoothPos P i₀|` times in
expectation. -/
theorem expectedReads_smoothDecoder_le (P : Scheme ι S R Q A) [Fintype S] [DecidableEq S]
    [Fintype Q] [DecidableEq Q] (i₀ : ι) (y : SmoothPos P i₀ → A) (i : ι)
    (j : SmoothPos P i₀) :
    (expectedReads (smoothDecoder P i₀ i) y j).toReal ≤
      (Fintype.card S + 1 : ℝ) / Fintype.card (SmoothPos P i₀) := by
  have hexp : expectedReads (smoothDecoder P i₀ i) y j ≤
      ∑ k : Fin (Fintype.card S), ((smoothJoint P i₀ i).map (·.2 k)) (some j) := by
    simp only [smoothDecoder, expectedReads_bind, expectedReads_sample, zero_add,
      decodeLaw_sample, eval_smoothCoins_eq, Probability.PMF.tsum_bind_mul,
      Probability.PMF.tsum_map_mul]
    refine (Probability.PMF.tsum_mul_mono_support (smoothJoint P i₀ i)
        (g := fun p => ∑ k, if p.2 k = some j then 1 else 0) fun p _ => ?_).trans_eq ?_
    · split_ifs with h
      · simp only [expectedReads_bind, expectedReads_readAll, expectedReads_pure, mul_zero,
          tsum_zero, add_zero]
        simp_rw [← Option.some_inj (b := j), Option.some_get, ENNReal.tsum_mul_right,
          PMF.tsum_coe, one_mul]
        exact le_rfl
      · simp
    · simp only [Finset.mul_sum, mul_ite, mul_one, mul_zero]
      rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
      simp only [PMF.map_apply, eq_comm (a := some j)]
  rcases j with ⟨⟨s₀, q₀⟩, idx₀⟩
  set l : ℕ := Fintype.card S * Fintype.card Q
  ennreal_to_real at hexp
  simp only [smoothJoint_map_slot, PMF.bind_apply_toReal, toReal_eval_smoothSlotCoins_some,
    Prod.mk.injEq, Equiv.eq_symm_apply, and_comm (b := q₀ = _), ite_and, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Equiv.symm_apply_apply, ← mul_div_assoc,
    mul_keepProb_eq_min] at hexp
  refine hexp.trans ((div_le_div_iff₀ (Nat.cast_pos.mpr (smoothCopies_pos P i₀ (s₀, q₀)))
    (Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨⟨(s₀, q₀), idx₀⟩⟩))).mpr ?_)
  calc _ ≤ (ProbComp.eval (P.serverQuery s₀ i₀) q₀).toReal * ((Fintype.card S + 1 : ℝ) * l) :=
        mul_le_mul (min_le_left _ _)
          (by exact_mod_cast (card_smoothPos_le P i₀).trans_eq (mul_assoc _ _ _))
          (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    _ = (Fintype.card S + 1 : ℝ) * ((ProbComp.eval (P.serverQuery s₀ i₀) q₀).toReal * l) :=
        mul_left_comm ..
    _ ≤ _ := mul_le_mul_of_nonneg_left (by
        rw [← ProbComp.coe_evalRat_eq_toReal_eval, smoothCopies_eq]
        exact_mod_cast (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))) (by positivity)

/-- **Recovery bound of the GKST decoder**: when each server's query distributions are `δ`-close
in total variation (`CloseTo`) to those at the reference index `i₀` (in particular under pairwise
`δ`-closeness) and `P` recovers `x i` with probability at least `1 / 2 + ε`, `smoothDecoder P i₀`
recovers `x i` from `smoothCode P i₀ x` with probability at least `1 / 2 + ε - |S| · δ / 2`. -/
theorem toReal_decodeLaw_smoothDecoder_ge (P : Scheme ι S R Q A) [Fintype S]
    [Fintype Q] [DecidableEq Q] (i₀ : ι) {δ : ℝ≥0} {ε : ℝ}
    (hpriv : P.IsStatPrivateAt i₀ δ) (hrec : P.Recovers ε)
    (x : ι → Bool) (i : ι) :
    1 / 2 + (ε - Fintype.card S * (δ : ℝ) / 2) ≤
      (decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x) (x i)).toReal := by
  classical
  have hpir : ProbComp.eval (P.run x i) (x i) ≤
      decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x) (x i) +
        (2 : ℝ≥0∞)⁻¹ * ∑ k : Fin (Fintype.card S), ((smoothJoint P i₀ i).map (·.2 k)) none := by
    rw [P.eval_run, ← smoothJoint_map_fst P i₀ i, PMF.map_comp, PMF.map, PMF.bind_apply,
      decodeLaw_smoothDecoder_eq_bind_smoothJoint, PMF.bind_apply]
    have hnone (k : Fin (Fintype.card S)) : ((smoothJoint P i₀ i).map (·.2 k)) none =
        ∑' p, smoothJoint P i₀ i p * if p.2 k = none then 1 else 0 := by
      simp [PMF.map_apply, eq_comm (a := none), mul_ite]
    simp only [hnone, Finset.mul_sum, ← ENNReal.tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, ← tsum_add]
    simp_rw [mul_left_comm (2 : ℝ≥0∞)⁻¹, ← Finset.mul_sum, ← mul_add]
    refine Probability.PMF.tsum_mul_mono_support (smoothJoint P i₀ i) fun p hp => ?_
    by_cases hall : ∀ k, (p.2 k).isSome
    · simp only [dite_eq_left hall, smoothCode_get_eq_answer P i₀ x i hp hall]
      exact le_self_add
    · obtain ⟨k, hk⟩ := not_forall.mp hall
      have h1 : (2 : ℝ≥0∞)⁻¹ ≤ (2 : ℝ≥0∞)⁻¹ * ∑ k', if p.2 k' = none then 1 else 0 := by
        rw [Finset.mul_sum]
        simpa [Option.not_isSome_iff_eq_none.mp hk] using
          Finset.single_le_sum (f := fun k' => (2 : ℝ≥0∞)⁻¹ * if p.2 k' = none then 1 else 0)
            (fun _ _ => zero_le) (Finset.mem_univ k)
      simp only [dite_eq_right hall, PMF.uniformOfFintype_apply, Fintype.card_bool, Nat.cast_ofNat]
      exact (PMF.coe_le_one _ _).trans <|
        ENNReal.inv_two_add_inv_two.symm.trans_le (add_le_add_right h1 _)
  have hfail (k : Fin (Fintype.card S)) : (((smoothJoint P i₀ i).map (·.2 k)) none).toReal ≤ δ := by
    rw [smoothJoint_map_slot, PMF.bind_apply_toReal]
    set s := (Fintype.equivFin S).symm k
    have hclose := closeTo_iff_tsum_tsub_le.mp (hpriv s i)
    rw [tsum_fintype] at hclose
    ennreal_to_real at hclose
    refine (Finset.sum_congr rfl fun q _ => ?_).trans_le hclose
    rw [eval_smoothSlotCoins_none, PMF.toReal_false_eq_one_sub, mul_sub, mul_one,
      mul_keepProb_eq_min]
    rcases le_total (ProbComp.eval (P.serverQuery s i₀) q) (ProbComp.eval (P.serverQuery s i) q)
      with hle | hle <;>
      simp [ENNReal.toReal_sub_of_le, tsub_eq_zero_of_le, hle,
        ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle, PMF.apply_ne_top]
  ennreal_to_real at hpir
  linarith [hrec x i, show ∑ k : Fin (Fintype.card S),
      (((smoothJoint P i₀ i).map (·.2 k)) none).toReal ≤ Fintype.card S * (δ : ℝ) by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun k _ => hfail k]

/-- **GKST Lemma 7.1 (general `k = |S|` servers)**: a one-round PIR scheme `P` whose server query
distributions are `δ`-close (`CloseTo`) to those at the reference index `i₀` (in particular when
pairwise `δ`-close) and which recovers each bit with probability at least `1 / 2 + ε` yields a
`(|S|, |S| + 1, ε - |S| · δ / 2)`-smooth decoder for `smoothCode P i₀` (with codeword length
`≤ (|S| + 1) · |S| · |Q|`)
[GKST, Section 7.1, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006]. -/
theorem isSmoothDecoder_smoothDecoder (P : Scheme ι S R Q A) [Fintype S] [DecidableEq S]
    [Fintype Q] [DecidableEq Q] (i₀ : ι) {δ : ℝ≥0} {ε : ℝ}
    (hpriv : P.IsStatPrivateAt i₀ δ) (hrec : P.Recovers ε) :
    IsSmoothDecoder (smoothCode P i₀) (Fintype.card S) (Fintype.card S + 1)
      (ε - Fintype.card S * (δ : ℝ) / 2) (smoothDecoder P i₀) where
  isQueryBounded := isQueryBounded_smoothDecoder P i₀
  isNonadaptive := isNonadaptive_smoothDecoder P i₀
  correct := toReal_decodeLaw_smoothDecoder_ge P i₀ hpriv hrec
  smooth x i j := expectedReads_smoothDecoder_le P i₀ (smoothCode P i₀ x) i j

/-- **GKST Lemma 7.1 (two servers)**: a `(1 - δ)`-statistically-private two-server PIR scheme with
recovery probability at least `1 / 2 + ε` yields a `(2, 3, ε - δ)`-smooth code of length at most
`6 · |Q|` [GKST, Section 7.1, Lemma 7.1][GoldreichKarloffSchulmanTrevisan2006]. -/
theorem isSmoothDecoder_smoothDecoder_two (P : Scheme ι S R Q A) [Fintype S] [DecidableEq S]
    [Fintype Q] [DecidableEq Q] (hS : Fintype.card S = 2) (i₀ : ι) {δ : ℝ≥0} {ε : ℝ}
    (hpriv : P.IsStatPrivateAt i₀ δ) (hrec : P.Recovers ε) :
    IsSmoothDecoder (smoothCode P i₀) 2 3 (ε - (δ : ℝ)) (smoothDecoder P i₀) := by
  simpa [hS, mul_div_cancel_left₀ (δ : ℝ) two_ne_zero, two_add_one_eq_three] using
    isSmoothDecoder_smoothDecoder P i₀ hpriv hrec

/-! ### Perfect-privacy specializations (`δ = 0`) -/

/-- Under perfect privacy (`P.IsPrivate`), `smoothDecoder P i₀` never enters failure mode, so its
output law on `smoothCode P i₀ x` equals `ProbComp.eval (P.run x i)` exactly. -/
theorem decodeLaw_smoothDecoder_of_isPrivate (P : Scheme ι S R Q A) [Fintype S]
    [Fintype Q] [DecidableEq Q] (hpriv : P.IsPrivate) (i₀ : ι) (x : ι → Bool) (i : ι) :
    decodeLaw (smoothDecoder P i₀ i) (smoothCode P i₀ x) = ProbComp.eval (P.run x i) := by
  ext b
  rw [decodeLaw_smoothDecoder_eq_bind_smoothJoint, P.eval_run, ← smoothJoint_map_fst,
    PMF.map_comp, PMF.map, PMF.bind_apply, PMF.bind_apply]
  refine Probability.PMF.tsum_mul_congr_support (smoothJoint P i₀ i) fun p hp => ?_
  have hall (k : Fin (Fintype.card S)) : (p.2 k).isSome := by
    cases hk : p.2 k with
    | some _ => rfl
    | none =>
      simpa [hk, PMF.mem_support_iff, eval_smoothSlotCoins_none, smoothKeepRatio_eq,
        ProbComp.evalRat_eq_of_eval_eq (hpriv.eval_serverQuery_eq _ i i₀),
        ProbComp.eval_bernoulliRat_of_one_le le_rfl, PMF.pure_apply] using
        mem_support_smoothJoint_slot P i₀ i hp k
  simp only [dite_eq_left hall, Function.comp_apply, smoothCode_get_eq_answer P i₀ x i hp hall]

/-- **Perfect-privacy PIR-to-smooth-code converse** (`δ = 0` specialization of GKST Lemma 7.1;
at `|S| = 2`, [Kerenidis and de Wolf, Appendix B, Lemma 3][KerenidisDeWolf2004]): a perfectly
private `k`-server PIR scheme with recovery probability at least `1 / 2 + ε` yields a
`(|S|, |S| + 1, ε)`-smooth decoder for `smoothCode P i₀` (with codeword length
`≤ (|S| + 1) · |S| · |Q|`). -/
theorem isSmoothDecoder_smoothDecoder_of_isPrivate (P : Scheme ι S R Q A)
    [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] (hpriv : P.IsPrivate) (i₀ : ι)
    {ε : ℝ} (hrec : P.Recovers ε) :
    IsSmoothDecoder (smoothCode P i₀) (Fintype.card S) (Fintype.card S + 1) ε
      (smoothDecoder P i₀) := by
  simpa using
    isSmoothDecoder_smoothDecoder P i₀ (hpriv.isStatPrivate_zero.isStatPrivateAt i₀) hrec

/-- Perfectly correct and perfectly private `k`-server PIR yields a `(|S|, |S| + 1, 1 / 2)`-smooth
code of length at most `(|S| + 1) · |S| · |Q|`
(converse to `PIR.SmoothCode.hasScheme_ofDecoder`). -/
theorem isSmoothDecoder_smoothDecoder_of_isCorrect (P : Scheme ι S R Q A)
    [Fintype S] [DecidableEq S] [Fintype Q] [DecidableEq Q] (hcorrect : P.IsCorrect)
    (hpriv : P.IsPrivate) (i₀ : ι) :
    IsSmoothDecoder (smoothCode P i₀) (Fintype.card S) (Fintype.card S + 1) (1 / 2)
      (smoothDecoder P i₀) :=
  isSmoothDecoder_smoothDecoder_of_isPrivate P hpriv i₀ hcorrect.recovers

/-! ### Predetermined answer coordinates (GKST Lemma 7.1, item 2) -/

/-- **Predetermined answer-coordinate preservation**
([GKST, Lemma 7.1, item 2][GoldreichKarloffSchulmanTrevisan2006]): when `P.reconstruct i r` inspects
at most a predetermined coordinate subset `sel i r s : Finset κ` of each server's answer
`a s : κ → γ` (for example, `k` predetermined bit positions out of an `a`-bit answer), masking
every coordinate outside `sel i st.state s` in the retrieved codeword symbols with any `pad : γ`
leaves `smoothDecoder P i₀ i` unchanged. Together with `smoothCoins P i₀ i`, this exhibits both the
queried codeword positions `st.slots` and the predetermined coordinate subsets `sel i st.state s`
for each coin draw `st`. -/
theorem smoothDecoder_eq_of_predetermined {κ γ : Type} [DecidableEq κ]
    (P : Scheme ι S R Q (κ → γ)) [Fintype S] [Fintype Q] [DecidableEq Q] (i₀ : ι)
    (sel : ι → R → S → Finset κ) (pad : γ)
    (hpred : ∀ i r (a a' : S → κ → γ),
      (∀ s, ∀ b ∈ sel i r s, a s b = a' s b) → P.reconstruct i r a = P.reconstruct i r a')
    (i : ι) :
    smoothDecoder P i₀ i = (do
      let st ← sample (smoothCoins P i₀ i)
      if h : ∀ idx, (st.slots idx).isSome then
        let ans ← readAll fun idx => (st.slots idx).get (h idx)
        let masked : S → κ → γ := fun s b =>
          if b ∈ sel i st.state s then ans (Fintype.equivFin S s) b else pad
        pure (P.reconstruct i st.state masked)
      else
        pure st.guess) := by
  simp only [smoothDecoder]
  congr 1 with st
  split_ifs with h
  · exact congrArg (_ >>= ·) (funext fun ans =>
      congrArg pure (hpred i st.state _ _ fun s b hb => by simp [hb]))
  · rfl

/-! ### Single-server noisy and statistically-private answer-size lower bounds -/

/-- **Noisy / statistically-private single-server PIR answer-size lower bound** (combining GKST
Lemma 7.1 at `|S| = 1` with `Code.IsSmoothDecoder.four_mul_card_mul_sq_le` from `OneQuery.lean`):
any one-server PIR scheme over a finite query set whose query distributions are pairwise `δ`-close
and which recovers each database bit with probability at least `1 / 2 + ε` (`δ / 2 ≤ ε`)
has answer alphabet size satisfying `|ι| · (ε - δ / 2)² ≤ |A| - 1`. -/
theorem card_mul_sq_le_card_answer_sub_one_of_statPrivate (P : Scheme ι S R Q A)
    [Fintype ι] [Unique S] [Finite Q] [Fintype A] [Nonempty A] {δ : ℝ≥0} {ε : ℝ}
    (hε : (δ : ℝ) / 2 ≤ ε)
    (hpriv : P.IsStatPrivate δ) (hrec : P.Recovers ε) :
    (Fintype.card ι : ℝ) * (ε - (δ : ℝ) / 2) ^ 2 ≤ Fintype.card A - 1 := by
  classical
  let _ : Fintype S := Unique.fintype
  cases nonempty_fintype Q
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · simpa using Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card A)
  · have hsm := isSmoothDecoder_smoothDecoder P i₀ (hpriv.isStatPrivateAt i₀) hrec
    simp only [Fintype.card_unique, Nat.cast_one, one_add_one_eq_two, one_mul] at hsm
    linarith [hsm.four_mul_card_mul_sq_le (sub_nonneg.mpr hε)]

/-- **Noisy perfectly-private single-server PIR answer-size lower bound** (`δ = 0` case of
`card_mul_sq_le_card_answer_sub_one_of_statPrivate`): any perfectly private one-server PIR scheme
over a finite query set recovering each bit with probability at least `1 / 2 + ε` (`0 ≤ ε`)
satisfies `|ι| · ε² ≤ |A| - 1`. -/
theorem card_mul_sq_le_card_answer_sub_one_of_isPrivate (P : Scheme ι S R Q A)
    [Fintype ι] [Unique S] [Finite Q] [Fintype A] [Nonempty A] (hpriv : P.IsPrivate) {ε : ℝ}
    (hε : 0 ≤ ε) (hrec : P.Recovers ε) :
    (Fintype.card ι : ℝ) * ε ^ 2 ≤ Fintype.card A - 1 := by
  simpa using card_mul_sq_le_card_answer_sub_one_of_statPrivate P
    (by simpa using hε) hpriv.isStatPrivate_zero hrec

end SmoothDecoder

end Cslib.Crypto.Protocols.PIR
