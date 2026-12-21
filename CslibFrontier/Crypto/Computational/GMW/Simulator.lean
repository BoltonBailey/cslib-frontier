/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GMW.PolyTime
public import CslibFrontier.Crypto.Computational.Hybrid.Sequence
public import CslibFrontier.Crypto.Computational.ZeroKnowledge.View
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Logics.Propositional.CNF.PolyTime
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# Pointwise reduction and zero-knowledge simulation for the 3-copy GMW protocol

`gmwViewReduction` is one uniform PRG-challenge test whose ordinary input contains the unary
security parameter, instance, witness, auxiliary word and challenge. For every valid tuple,
`gmwView_advantage_le` bounds the real/simulated view advantage by
`(7 / 8) ^ (n + 1)` plus `dyadicSize (n + 1) * dyadicSize (totalLen (f a))` times this test's
PRG advantage at seed parameter `n + 7`. No security or efficient-generation assumption is used
in that finite bound. The final view test receives the instance and auxiliary word in both games.
The simulator `gmwSimulator` remains witness-free.

`isPPTOn_gmwViewReduction` charges the complete encoded input, both hybrid selections, all
surrounding samples and the malicious verifier's adaptive computation and retained private state.
The existing uniform-family theorem `gmwView_indistinguishable_gmwSimulator` follows from this
finite bound and certificate under uniform PRG security, for deterministic polynomial-time
instance/witness/auxiliary families.

`gmwView_negligible_of_advice_prg` instead permits arbitrary families with three separate
polynomial encoding-length bounds, under `AdvicePRG`: a PRG premise, novel to this library, against
uniform full-input tests supplied those families as advice. It follows from a nonuniform PRG
(`Cslib.Crypto.NonuniformPRG.advicePRG`), and is not known to follow from uniform one-wayness.
Unbounded auxiliary input with a clock independent of its length, witness-level Levin reductions,
and sequential soundness amplification remain separate.

The proof uses four distribution transformations:

1. Guess a uniform 3-bit challenge in each of `n + 1` independent attempts. Each attempt is the
   honest view tagged by an independent `guessCoin` (`eval_game0`), so the shared retry bound
   `Game.advantage_bind_firstSuccess_replicate_le` charges `(7 / 8) ^ (n + 1)`.
2. Factor the commitment seeds into active seeds and pseudorandom unopened pads without
   changing the attempt distribution (`eval_game0Pads_eq_eval_game0`).
3. Apply `sequenceTest_advantage` once to attempts and once to unopened pads. The resulting
   product of dyadic-range losses is exact (`gmwViewReduction_advantage`), including zero pads.
4. Uniform unopened pads eliminate the witness from each attempt
   (`eval_game1_eq_eval_gmwSimAttempt`), giving the existing witness-free simulator.

## Main definitions

* `Cslib.Crypto.GMW.game0`: one guessed-challenge attempt of the honest prover.
* `Cslib.Crypto.GMW.guessCoin`: the law of a uniform 3-bit guess hitting the challenge.
* `Cslib.Crypto.GMW.gmwRealWithPads`: a guessed-challenge attempt with supplied unopened pads.
* `Cslib.Crypto.GMW.gmwRealPRGPads`, `Cslib.Crypto.GMW.gmwRealUniformPads`: its two pad sources.
* `Cslib.Crypto.GMW.gmwViewReduction`: the single-challenge pointwise reduction.
* `Cslib.Crypto.GMW.AdvicePRG`: advice-supplied PRG premise at seed size `n + 7` for arbitrary
  polynomially bounded instance, witness, and auxiliary-input families; novel to this library, and
  implied by a nonuniform PRG.

## Main results

* `Cslib.Crypto.GMW.gmwView_advantage_le`: unconditional finite view-advantage reduction.
* `Cslib.Crypto.GMW.isPPTOn_gmwViewReduction`: strict full-input polynomial-time certificate.
* `Cslib.Crypto.GMW.gmwView_negligible_of_advice_prg`: the stronger advice-PRG consequence.
* `Cslib.Crypto.GMW.gmwView_indistinguishable_gmwSimulator`: the existing uniform-family result.

## References

* [O. Goldreich, S. Micali, A. Wigderson, *Proofs that Yield Nothing But Their Validity, or All
  Languages in NP Have Zero-Knowledge Proof Systems*][GoldreichMicaliWigderson1991]
* [M. Naor, *Bit Commitment Using Pseudorandomness*][Naor1991]
* [O. Goldreich, *Foundations of Cryptography: Volume 1, Basic Tools*][Goldreich2001], Chapter 4.
-/

@[expose] public section

namespace Cslib.Crypto.GMW

open Probability Complexity Logic.PL Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Step 1: Replacing the verifier's challenge in `runTwoRound` by a random guess -/

private theorem runTwoRound_invariant {α : Type} (r1 r2 : List Bool → List Bool)
    (P : TwoRoundState → Prop) (hstep : ∀ q s, P s → P (twoRoundStep r1 r2 q s).2)
    (prog : FunctionOracleComp Unit α) {s : TwoRoundState} (hs : P s)
    {p : α × TwoRoundState} (hp : p ∈ (ProbComp.eval (runTwoRound r1 r2 prog s)).support) :
    P p.2 :=
  ProbOracleComp.runWith_invariant (fun q st => PMF.pure (twoRoundStep r1 r2 q.2 st)) P
    (fun (q : Unit × List Bool) st hst _ _ h =>
      (Prod.mk.inj ((PMF.mem_support_pure_iff ..).mp h)).2 ▸ hstep q.2 st hst)
    prog s hs p.1 p.2 (eval_runTwoRound r1 r2 prog s ▸ hp)

private theorem eval_bind_runTwoRound_reply1 {α β : Type} (μ : ProbComp β)
    (f₁ f₂ : β → List Bool → List Bool) (r2 : List Bool → List Bool)
    (hf : ∀ r, ProbComp.eval ((fun b => f₁ b r) <$> μ) =
      ProbComp.eval ((fun b => f₂ b r) <$> μ))
    (prog : FunctionOracleComp Unit α) :
    ProbComp.eval (μ >>= fun b => runTwoRound (f₁ b) r2 prog .init) =
      ProbComp.eval (μ >>= fun b => runTwoRound (f₂ b) r2 prog .init) := by
  induction prog using ProbOracleComp.induction with
  | pure _ => rfl
  | sample_bind n k ih =>
    simp only [runTwoRound_bind, runTwoRound_sample, bind_map_left, ProbComp.eval_bind]
    rw [PMF.bind_comm, PMF.bind_comm (ProbComp.eval μ)]
    exact congrArg (PMF.bind _) (funext fun u => by simpa only [ProbComp.eval_bind] using ih u)
  | query_bind q k _ =>
    have hcongr (r1) (p : FunctionOracleComp Unit α) :
        ProbComp.eval (runTwoRound r1 r2 p ⟨1, [false, false, false]⟩) =
          ProbComp.eval (runTwoRound (fun _ => []) r2 p ⟨1, [false, false, false]⟩) := by
      simpa only [eval_runTwoRound, PMF.map, Function.comp_def, id_eq, Prod.mk.eta, PMF.bind_pure]
        using ProbOracleComp.runWith_map_state_of_invariant
          (fun q s => PMF.pure (twoRoundStep r1 r2 q.2 s))
          (fun q s => PMF.pure (twoRoundStep (fun _ => []) r2 q.2 s)) id (1 ≤ ·.round)
          (fun _ s hs _ _ h => by grind [PMF.mem_support_pure_iff, twoRoundStep])
          (fun _ s hs => by simp [twoRoundStep, show (s.round == 0) = false by grind]) p _ le_rfl
    simp only [runTwoRound_bind, runTwoRound_query, twoRoundStep, beq_self_eq_true, ↓reduceIte,
      pure_bind, ProbComp.eval_bind, hcongr]
    simpa only [pmf_norm] using congrArg (·.bind fun ans =>
      ProbComp.eval (runTwoRound (fun _ => []) r2 (k ans) ⟨1, [false, false, false]⟩)) (hf q.2)

private theorem eval_runTwoRound_guess {β : Type} (r1 r2 : List Bool → List Bool)
    (ch_guess : List Bool) (prog : FunctionOracleComp Unit β) (s : TwoRoundState) :
    ProbComp.eval (acceptGuess ch_guess <$> runTwoRound r1 r2 prog s) =
    ProbComp.eval (acceptGuess ch_guess <$> runTwoRound r1 (fun _ => r2 ch_guess) prog s) := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure _ => rfl
  | sample_bind n k ih =>
    simpa only [runTwoRound_bind, runTwoRound_sample, bind_map_left, map_bind,
      ProbComp.eval_bind] using congrArg (PMF.bind _) (funext fun u => ih u s)
  | query_bind q k ih =>
    simp only [runTwoRound_bind, runTwoRound_query, pure_bind, twoRoundStep]
    split_ifs with h0 h1
    · exact ih (r1 q.2) ⟨1, s.challenge⟩
    · by_cases hch : BitString.listRow 3 0 q.2 = ch_guess
      · exact hch ▸ ih (r2 ch_guess) ⟨2, ch_guess⟩
      · have hnone (r2') (p : FunctionOracleComp Unit β) :
            ProbComp.eval (acceptGuess ch_guess <$> runTwoRound r1 r2' p
              ⟨2, BitString.listRow 3 0 q.2⟩) = PMF.pure none :=
          ProbComp.eval_map .. ▸ Probability.PMF.map_eq_pure_iff.mpr fun x hx => by
            simp [acceptGuess, runTwoRound_invariant r1 r2' (· = ⟨2, BitString.listRow 3 0 q.2⟩)
              (fun _ _ h => by simp [h, twoRoundStep]) p rfl hx, hch]
        rw [hnone, hnone]
    · exact ih [] s

/-- Whether a uniform 3-bit guess hits the challenge `[false, false, false]`. By symmetry it has
the law of a guess hitting any fixed 3-bit challenge (`uniformList_map_beq_eq_guessCoin`). -/
noncomputable def guessCoin : PMF Bool :=
  (BitString.uniformList 3).map fun ch_guess => [false, false, false] == ch_guess

private theorem uniformList_map_beq_eq_guessCoin {ch₀ : List Bool} (hch₀ : ch₀.length = 3) :
    (BitString.uniformList 3).map (fun ch_guess => ch₀ == ch_guess) = guessCoin := by
  rcases ch₀ with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩⟩
  all_goals cases hch₀
  ext b
  simp only [guessCoin, BitString.uniformList_map_apply]
  congr 2
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b <;> decide

/-- A uniform 3-bit guess misses a fixed challenge with probability `7 / 8`. -/
theorem guessCoin_apply_false : guessCoin false = 7 / 8 := by
  rw [guessCoin, BitString.uniformList_map_apply,
    show (Finset.univ.filter fun v : BitString 3 =>
      ([false, false, false] == List.ofFn v) = false).card = 7 by decide]
  norm_num

theorem guessCoin_false_toNNReal : (guessCoin false).toNNReal = 7 / 8 := by
  rw [guessCoin_apply_false, ENNReal.toNNReal_div, ENNReal.toNNReal_ofNat, ENNReal.toNNReal_ofNat]

/-- Single-attempt hybrid 0: guess a 3-bit challenge `ch_guess`, sample honest prover coins, run
`prog` against `honestReply1` and `fun _ => honestReply2 ... ch_guess`, and return the verifier's
output when its challenge equals `ch_guess`. -/
noncomputable def game0 {β : Type} (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ)
    (w : List Bool) (prog : FunctionOracleComp Unit β) : ProbComp (Option β) := do
  let ch_guess ← BitString.sampleList 3
  let coins ← sampleHonestCoins s φ w
  acceptGuess ch_guess <$> runTwoRound
    (honestReply1 generator m φ coins)
    (fun _ => honestReply2 s φ coins ch_guess)
    prog .init

/-- An attempt of hybrid 0 returns the honest view tagged by an independent `guessCoin`: answering
the guessed challenge instead of the verifier's leaves the accepted views unchanged. -/
theorem eval_game0 {β : Type} (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ)
    (w : List Bool) (prog : FunctionOracleComp Unit β) :
    ProbComp.eval (game0 generator s m φ w prog) =
      (ProbComp.eval (do
        let coins ← sampleHonestCoins s φ w
        Prod.fst <$> runTwoRound (honestReply1 generator m φ coins) (honestReply2 s φ coins)
          prog .init)).bind (tagWith guessCoin) := by
  simp only [game0, ProbComp.eval_bind, BitString.eval_sampleList]
  simp_rw [← eval_runTwoRound_guess]
  simp only [pmf_norm, PMF.map]
  pmf_swap with coins
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun p hp => ?_
  rw [tagWith,
    ← uniformList_map_beq_eq_guessCoin (runTwoRound_invariant _ _ (·.challenge.length = 3)
      (fun _ _ hs => by grind [twoRoundStep, BitString.length_listRow]) prog rfl hp),
    PMF.map_comp]
  rfl

/-! ### Step 2: Introducing unopened pads via `naorSelectPads` -/

/-- Run one attempt with pre-sampled unopened pads `pads` and active flags
`allOpenFlags φ ch_guess bits`. -/
noncomputable def gmwRealWithPads {β : Type} (generator : List Bool → List Bool) (s m : ℕ)
    (φ : CNF ℕ) (w : List Bool) (prog : FunctionOracleComp Unit β) (pads : List (List Bool)) :
    ProbComp (Option β) := do
  let ch_guess ← BitString.sampleList 3
  let m₀ ← BitString.sampleList φ.vars.length
  let m₁ ← BitString.sampleList φ.vars.length
  let m₂ ← BitString.sampleList φ.vars.length
  let bits := realBits φ w m₀ m₁ m₂
  let openFlags := allOpenFlags φ ch_guess bits
  let seeds ← OracleComp.replicate (totalLen φ) (BitString.sampleList s)
  acceptGuess ch_guess <$> runTwoRound
    (fun r => proverReply1 generator m r openFlags bits seeds pads)
    (fun _ => proverReply2 s φ ch_guess bits seeds)
    prog .init

/-- Single-attempt hybrid with pseudorandom unopened pads. -/
noncomputable def gmwRealPRGPads {β : Type} (generator : List Bool → List Bool) (s m : ℕ)
    (φ : CNF ℕ) (w : List Bool) (prog : FunctionOracleComp Unit β) : ProbComp (Option β) := do
  let pads ← OracleComp.replicate (totalLen φ) (generator <$> BitString.sampleList s)
  gmwRealWithPads generator s m φ w prog pads

/-- Single-attempt hybrid with uniform unopened pads. -/
noncomputable def gmwRealUniformPads {β : Type} (generator : List Bool → List Bool) (s m : ℕ)
    (φ : CNF ℕ) (w : List Bool) (prog : FunctionOracleComp Unit β) : ProbComp (Option β) := do
  let pads ← OracleComp.replicate (totalLen φ) (BitString.sampleList m)
  gmwRealWithPads generator s m φ w prog pads

private theorem eval_bind_gameWithPads {β : Type} (d_pads : ProbComp (List (List Bool)))
    (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ) (w : List Bool)
    (prog : FunctionOracleComp Unit β) :
    ProbComp.eval (d_pads >>= gmwRealWithPads generator s m φ w prog) =
      ProbComp.eval (do
        let ch_guess ← BitString.sampleList 3
        let m₀ ← BitString.sampleList φ.vars.length
        let m₁ ← BitString.sampleList φ.vars.length
        let m₂ ← BitString.sampleList φ.vars.length
        let bits := realBits φ w m₀ m₁ m₂
        let openFlags := allOpenFlags φ ch_guess bits
        let seeds ← OracleComp.replicate (totalLen φ) (BitString.sampleList s)
        let pads ← d_pads
        acceptGuess ch_guess <$> runTwoRound
          (fun r => proverReply1 generator m r openFlags bits seeds pads)
          (fun _ => proverReply2 s φ ch_guess bits seeds)
          prog .init) := by
  simp only [gmwRealWithPads, ProbComp.eval_bind, BitString.eval_sampleList]
  pmf_swap

theorem eval_game0Pads_eq_eval_game0 {β : Type} (generator : List Bool → List Bool) (s m : ℕ)
    (φ : CNF ℕ) (w : List Bool) (prog : FunctionOracleComp Unit β) :
    ProbComp.eval (gmwRealPRGPads generator s m φ w prog) =
      ProbComp.eval (game0 generator s m φ w prog) := by
  rw [gmwRealPRGPads, eval_bind_gameWithPads]
  simp only [game0, sampleHonestCoins, bind_assoc, pure_bind, ProbComp.eval_bind]
  refine congrArg (PMF.bind _) (funext fun ch_guess => congrArg (PMF.bind _) (funext fun m₀ =>
    congrArg (PMF.bind _) (funext fun m₁ => congrArg (PMF.bind _) (funext fun m₂ => ?_))))
  set bits := realBits φ w m₀ m₁ m₂
  set flags := allOpenFlags φ ch_guess bits
  have hhon1 (sd) : honestReply1 generator m φ ⟨bits, sd⟩ =
      fun r => proverReply1 generator m r (List.replicate (totalLen φ) true) bits sd [] := rfl
  have hrep1 (r fl b sd ps) : proverReply1 generator m r fl b sd ps =
      proverReply1 id m r (List.replicate b.length false) b []
        (naorSelectPads generator fl b sd ps) :=
    by rw [proverReply1, proverReply1, naorCommitSplit_eq_naorSelectPads]
  simpa only [pmf_norm, hhon1, honestReply2, proverReply2, hrep1,
    length_realBits, bits, flags] using
    congrArg (·.bind fun q : List (List Bool) × List (List Bool) =>
      ProbComp.eval (acceptGuess ch_guess <$> runTwoRound
        (fun r => proverReply1 id m r (List.replicate (totalLen φ) false) bits [] q.1)
        (fun _ => naorMaskBits flags bits ++ q.2.flatten) prog .init))
      (eval_replicate_naorSelectPads s generator flags bits)

/-! ### Masking unopened committed bits and eliminating the witness -/

private theorem eval_bind_gmwSimWithPads {β : Type} (d_pads : ProbComp (List (List Bool)))
    (generator : List Bool → List Bool) (s m : ℕ) (φ : CNF ℕ)
    (prog : FunctionOracleComp Unit β) :
    ProbComp.eval (d_pads >>= gmwSimWithPads generator s m φ prog) =
      ProbComp.eval (do
        let ch_guess ← BitString.sampleList 3
        let r₀ ← BitString.sampleList φ.vars.length
        let r₁ ← BitString.sampleList φ.vars.length
        let r₂ ← BitString.sampleList φ.vars.length
        let bits := simBits φ ch_guess r₀ r₁ r₂
        let openFlags := allOpenFlags φ ch_guess bits
        let seeds ← OracleComp.replicate (totalLen φ) (BitString.sampleList s)
        let pads ← d_pads
        acceptGuess ch_guess <$> runTwoRound
          (fun r => proverReply1 generator m r openFlags bits seeds pads)
          (fun _ => proverReply2 s φ ch_guess bits seeds) prog .init) := by
  simp only [gmwSimWithPads, gmwSampleSimCoins, bind_assoc, pure_bind,
    ProbComp.eval_bind, BitString.eval_sampleList]
  pmf_swap

theorem eval_game1_eq_eval_gmwSimAttempt {β : Type} (generator : List Bool → List Bool)
    {s m : ℕ} {φ : CNF ℕ} {w : List Bool} (hw : ThreeSAT.verifier (φ, w) = true)
    (prog : FunctionOracleComp Unit β) :
    ProbComp.eval (gmwRealUniformPads generator s m φ w prog) =
      ProbComp.eval (gmwSimAttempt generator s m φ prog) := by
  rw [gmwRealUniformPads, eval_bind_gameWithPads, gmwSimAttempt, eval_bind_gmwSimWithPads]
  simp only [ProbComp.eval_bind, BitString.eval_sampleList]
  refine congrArg (PMF.bind _) (funext fun ch_guess => ?_)
  let f (b : Bool) (m : List Bool) := if b then BitString.listXor φ.vars.length [w, m] else m
  have hxor (b : Bool) {α} (k : List Bool → PMF α) :
      (BitString.uniformList φ.vars.length).bind (fun m => k (f b m)) =
        (BitString.uniformList φ.vars.length).bind k :=
    b.casesOn rfl (by
      simpa only [f, ↓reduceIte, PMF.bind_map, Function.comp_def, BitString.listXor_pair_comm] using
        congrArg (·.bind k) (BitString.uniformList_map_listXor φ.vars.length w))
  refine Eq.trans ?_ (hxor (ch_guess.getD 0 false) _)
  refine congrArg (PMF.bind _) (funext fun m₀ => Eq.trans ?_ (hxor (ch_guess.getD 1 false) _))
  refine congrArg (PMF.bind _) (funext fun m₁ => Eq.trans ?_ (hxor (ch_guess.getD 2 false) _))
  refine congrArg (PMF.bind _) (funext fun m₂ => congrArg (PMF.bind _) (funext fun seeds => ?_))
  set bits := realBits φ w m₀ m₁ m₂
  set fl := allOpenFlags φ ch_guess bits
  set sb := simBits φ ch_guess (f (ch_guess.getD 0 false) m₀) (f (ch_guess.getD 1 false) m₁)
    (f (ch_guess.getD 2 false) m₂)
  have hmask : naorMaskBits fl bits = sb := naorMaskBits_realBits ch_guess hw
  have hfl : fl = allOpenFlags φ ch_guess sb := allOpenFlags_realBits φ ch_guess w m₀ m₁ m₂
  have hrep2 : proverReply2 s φ ch_guess bits seeds = proverReply2 s φ ch_guess sb seeds := by
    simp only [proverReply2, naorSelectSeeds_eq_map]
    rw [hmask, naorMaskBits_simBits, ← hfl, length_realBits, length_simBits]
  conv_rhs => rw [← hfl, ← hrep2]
  simpa only [ProbComp.eval_map, ← PMF.map_bind, ← ProbComp.eval_bind] using
    congrArg (PMF.map (acceptGuess ch_guess))
      (eval_bind_runTwoRound_reply1 _ _ _ _ (fun r => by
        simpa only [pmf_norm, proverReply1, length_realBits, length_simBits, bits, sb, hmask] using
          congrArg (PMF.map fun xs : List (List Bool) => xs.flatten.take (totalLen φ * m))
            (eval_replicate_map_naorCommitSplit m generator
              (BitString.listRow m 0 r) fl bits seeds))
        prog)

/-! ### A pointwise finite reduction -/

/-- A single PRG-challenge test for the complete GMW view. The ordinary input is the security
parameter `n`, instance `a`, witness `w`, auxiliary word `z`, and PRG challenge. Two independently
sampled dyadic indices select an attempt and an unopened pad. The remaining attempts and pads
are generated by this program, including the verifier's adaptive queries and private randomness.

The simulator remains witness-free; only the reduction is given `w`. No security or validity
assumption is needed to define this program. Its PRG challenge has seed parameter `n + 7`. -/
noncomputable def gmwViewReduction {α : Type} (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (f : α → CNF ℕ)
    (Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool))
    (adversary : ℕ → α → List Bool → List Bool → ProbComp Bool)
    (n : ℕ) (a : α) (w z challenge : List Bool) : ProbComp Bool :=
  let s := n + 7
  let m := length s
  let φ := f a
  let prog := Vstar n a z
  sequenceTest (BitString.sampleList m) (generator <$> BitString.sampleList s) (totalLen φ)
    (fun pads => do
      let attempt ← gmwRealWithPads generator s m φ w prog pads
      sequenceTest (gmwRealUniformPads generator s m φ w prog)
        (gmwRealPRGPads generator s m φ w prog) (n + 1)
        (fun attempts => adversary n a z (firstSuccess [] attempts)) attempt)
    challenge

/-- Pointwise finite GMW view reduction for every valid instance, witness and auxiliary word.
The two dyadic factors are exact hybrid losses; the remaining term bounds failure of all
`n + 1` challenge guesses. The PRG challenge uses the protocol's shifted seed size `n + 7`.

This is an unconditional reduction identity and statistical bound, not a PRG-security premise.
In particular no efficient generation of `a`, `w` or `z` is assumed. The test receives the same
public instance and auxiliary word in both views, and the simulator receives no witness. -/
theorem gmwView_advantage_le {α : Type} (generator : List Bool → List Bool)
    (length : ℕ → ℕ) (f : α → CNF ℕ)
    (Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool))
    (adversary : ZKDistinguisher α)
    (n : ℕ) (a : α) (w z : List Bool) (hw : ThreeSAT.verifier (f a, w) = true) :
    Game.advantage
        (distinguishingGame
          (zkRealView (gmwProver generator (n + 7) (length (n + 7)) (f a) w) (Vstar n a z))
          (adversary n a z))
        (distinguishingGame
          (ProbComp.eval (gmwSimulator generator length f Vstar n a z)) (adversary n a z)) ≤
      (7 / 8 : ℝ≥0) ^ (n + 1) +
        (dyadicSize (n + 1) : ℝ≥0) * (dyadicSize (totalLen (f a)) : ℝ≥0) *
          Game.advantage
            (ProbComp.eval ((generator <$> BitString.sampleList (n + 7)) >>=
              gmwViewReduction generator length f Vstar adversary n a w z))
            (ProbComp.eval (BitString.sampleList (length (n + 7)) >>=
              gmwViewReduction generator length f Vstar adversary n a w z)) := by
  let orig := gmwRealPRGPads generator (n + 7) (length (n + 7)) (f a) w (Vstar n a z)
  let repl := gmwRealUniformPads generator (n + 7) (length (n + 7)) (f a) w (Vstar n a z)
  let outer := sequenceTest repl orig (n + 1) fun attempts =>
    adversary n a z (firstSuccess [] attempts)
  have hguess := Game.advantage_bind_firstSuccess_replicate_le []
    (eval_game0 generator (n + 7) (length (n + 7)) (f a) w (Vstar n a z))
    (fun out => ProbComp.eval (adversary n a z out)) (n + 1)
  rw [Game.advantage_comm, guessCoin_false_toNNReal, ← run_gmwProver_fst] at hguess
  have hgap := sequenceTest_advantage repl orig (n + 1)
    (fun attempts => adversary n a z (firstSuccess [] attempts))
  have hpads := sequenceTest_advantage (BitString.sampleList (length (n + 7)))
    (generator <$> BitString.sampleList (n + 7)) (totalLen (f a))
    (fun pads => gmwRealWithPads generator (n + 7) (length (n + 7)) (f a) w (Vstar n a z) pads >>=
      outer)
  simp only [Experiment.advantage] at hgap hpads
  rw [show orig >>= outer = _ from bind_assoc .., show repl >>= outer = _ from bind_assoc ..,
    hpads, ← mul_assoc] at hgap
  refine (Game.advantage_triangle _ _ _).trans (add_le_add hguess ?_)
  simpa only [orig, repl, outer, gmwSimulator, gmwViewReduction,
    distinguishingGame_eq_bind, pmf_norm,
    ProbComp.eval_replicate_congr (eval_game0Pads_eq_eval_game0 ..),
    ProbComp.eval_replicate_congr (eval_game1_eq_eval_gmwSimAttempt generator hw _)] using hgap.le

theorem isPPTOn_gmwRealWithPads {α β Param : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {input : Param ↪ List Bool}
    {generator : List Bool → List Bool}
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit β}
    {n s m : Param → ℕ} {a : Param → α} {z w : Param → List Bool}
    {φ : Param → CNF ℕ} {pads : Param → List (List Bool)}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encB (fun (n, a, z) => Vstar n a z))
    (hn : ComputableInPolyTime n input encUnary)
    (hs : ComputableInPolyTime s input encUnary)
    (hm : ComputableInPolyTime m input encUnary)
    (ha : ComputableInPolyTime a input enc)
    (hz : ComputableInPolyTime z input encBits)
    (hw : ComputableInPolyTime w input encBits)
    (hφ : ComputableInPolyTime φ input encCNF)
    (hpads : ComputableInPolyTime pads input (encList encBits)) :
    IsPPTOn input (encSilentOption encB) (fun p =>
      gmwRealWithPads generator (s p) (m p) (φ p) (w p) (Vstar (n p) (a p) (z p)) (pads p)) := by
  realize_ppt [gmwRealWithPads]

/-- Internal input record for the GMW view reduction: unary security parameter, instance, witness,
and auxiliary advice value. -/
private structure ViewRedInput (α γ : Type) where
  /-- Unary security parameter `n`. -/
  secParam : ℕ
  /-- NP instance `a`. -/
  inst : α
  /-- Witness word `w`. -/
  witness : List Bool
  /-- Auxiliary advice value. -/
  aux : γ

private enc_structure encViewRedInput (α : Type) (γ : Type) (enc : α ↪ List Bool)
    (encAux : γ ↪ List Bool) : ViewRedInput α γ where
  secParam : encUnary,
  inst : enc,
  witness : encBits,
  aux : encAux

section

attribute [local fun_prop] isPPTOn_gmwRealWithPads

private theorem isPPTOn_gmwViewReduction_struct {α γ : Type} {enc : α ↪ List Bool}
    {encAux : γ ↪ List Bool}
    {generator : List Bool → List Bool} {length : ℕ → ℕ} {f : α → CNF ℕ}
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    {adversary : ℕ → α → List Bool → List Bool → ProbComp Bool}
    {z z' : γ → List Bool}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = length s.length)
    (hf : ComputableInPolyTime f enc encCNF)
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z))
    (hadv : IsPPTOn (encProd (encInstanceAuxInput enc) encBits) encBool
      (fun ((n, a, z'), view) => adversary n a z' view))
    (hz : ComputableInPolyTime z encAux encBits)
    (hz' : ComputableInPolyTime z' encAux encBits) :
    IsPPTOn (encProd (encViewRedInput α γ enc encAux) encBits) encBool
      (fun p : ViewRedInput α γ × List Bool =>
        gmwViewReduction generator length f Vstar
          (fun n a _ view => adversary n a (z' p.1.aux) view)
          p.1.secParam p.1.inst p.1.witness (z p.1.aux) p.2) := by
  have _ := PRG.polyTime_length hg hlen
  refine isPPTOn_sequenceTest (sample := encBits) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (IsPPTOn.bind_with (left := encSilentOption encBits) (by realize_ppt) ?_) (by realize_ppt)
  exact isPPTOn_sequenceTest (sample := encSilentOption encBits)
    (by realize_ppt [gmwRealUniformPads]) (by realize_ppt [gmwRealPRGPads])
    (by realize_ppt) (by realize_ppt) (by realize_ppt)

end

private theorem isPPTOn_gmwViewReduction_aux {α γ : Type} {enc : α ↪ List Bool}
    {encAux : γ ↪ List Bool}
    {generator : List Bool → List Bool} {length : ℕ → ℕ} {f : α → CNF ℕ}
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    {adversary : ℕ → α → List Bool → List Bool → ProbComp Bool}
    {z z' : γ → List Bool}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = length s.length)
    (hf : ComputableInPolyTime f enc encCNF)
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z))
    (hadv : IsPPTOn (encProd (encInstanceAuxInput enc) encBits) encBool
      (fun ((n, a, z'), view) => adversary n a z' view))
    (hz : ComputableInPolyTime z encAux encBits)
    (hz' : ComputableInPolyTime z' encAux encBits) :
    IsPPTOn
      (encProd (encProd encUnary (encProd enc (encProd encBits encAux))) encBits) encBool
      (fun ((n, a, w, aux), challenge) =>
        gmwViewReduction generator length f Vstar
          (fun n a _ view => adversary n a (z' aux) view) n a w (z aux) challenge) := by
  have h := (isPPTOn_gmwViewReduction_struct hg hlen hf hV hadv hz hz').preprocess
    (prepare := fun ((n, a, w, aux), challenge) => (ViewRedInput.mk n a w aux, challenge))
    (ComputableInPolyTime.of_eq
      (encIn := encProd (encProd encUnary (encProd enc (encProd encBits encAux))) encBits)
      (encOut := encProd (encViewRedInput α γ enc encAux) encBits) fun ((_, _, _, _), _) => rfl)
  exact (congrArg (IsPPTOn _ _) (funext fun ((_, _, _, _), _) => rfl)).mp h

/-- The reduction has a strict uniform clock polynomial in its entire ordinary input. In
particular the encoded witness and auxiliary word are charged, without requiring either to be
generated efficiently from `n`. The certificate includes both hybrid indices, all surrounding
samples, and the verifier interaction; the verifier may retain its private coins in its output. -/
theorem isPPTOn_gmwViewReduction {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length : ℕ → ℕ} {f : α → CNF ℕ}
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    {adversary : ZKDistinguisher α}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = length s.length)
    (hf : ComputableInPolyTime f enc encCNF)
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z))
    (hadv : adversary.IsPPT enc) :
    IsPPTOn
      (encProd (encInstanceWitnessAuxInput enc) encBits) encBool
      (fun ((n, a, w, z), challenge) =>
        gmwViewReduction generator length f Vstar adversary n a w z challenge) := by
  exact (congrArg (IsPPTOn _ _) (funext fun ((_, _, _, _), _) => rfl)).mp
    (isPPTOn_gmwViewReduction_aux hg hlen hf hV hadv
      (.id' (encIn := encBits)) (.id' (encIn := encBits)))

/-- **The advice-PRG premise of the GMW auxiliary-input steps.** This assumption is novel to this
library: no cited source states it. For an instance encoding `enc`, `generator` has output length
`length`, is computable in polynomial time, and its output at seed length `n + 7` is
indistinguishable from uniform strings of length `length (n + 7)` against every full-input uniform
strict PPT test that also reads arbitrary polynomially bounded instance, witness and
auxiliary-input families `(a, w, z)`.

*Relation to standard assumptions.* It follows from a nonuniform pseudorandom generator
(`NonuniformPRG.advicePRG`), so a nonuniform one-way function yields a generator satisfying it
(`NonuniformOneWay.exists_nonuniformPRG_three_mul`). That is how the library's
Goldreich–Micali–Wigderson theorem, `NonuniformOneWay.exists_zkProof_of_mem_NP`, discharges it.
It is not known to follow from a uniform `PseudorandomGenerator` or a uniform `OneWay` function:
the families are arbitrary, so the tests it covers are nonuniform.

*Why it is plausible.* It is the special case of nonuniform PRG security in which the advice is
the tuple `(a n, w n, z n)` and the seed length is shifted by `7`; any generator secure against
tests with polynomially bounded advice satisfies it. -/
def AdvicePRG {α : Type} (enc : α ↪ List Bool) (generator : List Bool → List Bool)
    (length : ℕ → ℕ) : Prop :=
  ComputableInPolyTime generator encBits encBits ∧
  (∀ s, (generator s).length = length s.length) ∧
  ∀ test : (ℕ × (α × (List Bool × List Bool))) × List Bool → ProbComp Bool,
    IsPPTOn
      (encProd (encInstanceWitnessAuxInput enc) encBits)
      encBool test →
    ∀ (a : ℕ → α) (w z : ℕ → List Bool),
      PolynomiallyBounded (fun n => (enc (a n)).length) →
      PolynomiallyBounded (fun n => (w n).length) →
      PolynomiallyBounded (fun n => (z n).length) →
      Negligible (fun n => Game.advantage
        (ProbComp.eval ((generator <$> BitString.sampleList (n + 7)) >>=
          fun challenge => test ((n, a n, w n, z n), challenge)))
        (ProbComp.eval (BitString.sampleList (length (n + 7)) >>=
          fun challenge => test ((n, a n, w n, z n), challenge))))

/-- `AdvicePRG` covers any uniform strict PPT challenge test taking an auxiliary advice value
`aux n : γ` under an arbitrary encoding `encAux : γ ↪ List Bool`, via
`IsPPTOn.exists_bool_factor`. -/
theorem AdvicePRG.negligible_encoded {α γ : Type} {enc : α ↪ List Bool} {encAux : γ ↪ List Bool}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hAdv : AdvicePRG enc generator length)
    {test : (ℕ × (α × (List Bool × γ))) × List Bool → ProbComp Bool}
    (htest : IsPPTOn (encProd (encProd encUnary (encProd enc (encProd encBits encAux))) encBits)
      encBool test)
    {a : ℕ → α} {w : ℕ → List Bool} {aux : ℕ → γ}
    (ha : PolynomiallyBounded (fun n => (enc (a n)).length))
    (hw : PolynomiallyBounded (fun n => (w n).length))
    (haux : PolynomiallyBounded (fun n => (encAux (aux n)).length)) :
    Negligible (fun n => Game.advantage
      (ProbComp.eval ((generator <$> BitString.sampleList (n + 7)) >>=
        fun challenge => test ((n, a n, w n, aux n), challenge)))
      (ProbComp.eval (BitString.sampleList (length (n + 7)) >>=
        fun challenge => test ((n, a n, w n, aux n), challenge)))) := by
  obtain ⟨W, hW, hWtest⟩ := htest.exists_bool_factor
    (words := encProd (encProd encUnary (encProd enc (encProd encBits encBits))) encBits)
    (toWords := fun x => ((x.1.1, x.1.2.1, x.1.2.2.1, encAux x.1.2.2.2), x.2)) fun _ => rfl
  simpa only [hWtest] using hAdv.2.2 W hW a w (fun n => encAux (aux n)) ha hw haux

/-- Under `AdvicePRG enc generator length`, the real GMW interaction view and `gmwSimulator`
have negligible distinguishing advantage against every full-input uniform strict PPT distinguisher
across all polynomially bounded valid instance, witness, verifier-auxiliary, and
distinguisher-auxiliary families. -/
theorem AdvicePRG.gmwView_negligible {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length : ℕ → ℕ} {f : α → CNF ℕ}
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    {adversary : ZKDistinguisher α}
    (hAdv : AdvicePRG enc generator length)
    (hf : ComputableInPolyTime f enc encCNF)
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z))
    (hadv : adversary.IsPPT enc)
    {a : ℕ → α} {w z z' : ℕ → List Bool}
    (ha : PolynomiallyBounded (fun n => (enc (a n)).length))
    (hw : PolynomiallyBounded (fun n => (w n).length))
    (hz : PolynomiallyBounded (fun n => (z n).length))
    (hz' : PolynomiallyBounded (fun n => (z' n).length))
    (hw_sat : ∀ n, ThreeSAT.verifier (f (a n), w n) = true) :
    Negligible (fun n => Game.advantage
      (distinguishingGame
        (zkRealView (gmwProver generator (n + 7) (length (n + 7)) (f (a n)) (w n))
          (Vstar n (a n) (z n)))
        (adversary n (a n) (z' n)))
      (distinguishingGame (ProbComp.eval (gmwSimulator generator length f Vstar n (a n) (z n)))
        (adversary n (a n) (z' n)))) := by
  have hneg := hAdv.negligible_encoded (aux := fun n => (z n, z' n))
    (isPPTOn_gmwViewReduction_aux hAdv.1 hAdv.2.1 hf hV hadv (.fst encBits encBits)
      (.snd encBits encBits)) ha hw (by
      simpa only [length_encProd, encBits_apply] using
        (((PolynomiallyBounded.const 2).mul hz).add (.const 1)).add hz')
  have _ := (((computableInPolyTime_totalLen hf).polyBounded).comp
    ⟨_, ha, fun _ => le_rfl⟩).polynomiallyBounded
  negligible using fun n =>
    gmwView_advantage_le generator length f Vstar
      (fun m a _ view => adversary m a (z' n) view) n (a n) (w n) (z n) (hw_sat n)

/-- Auxiliary-input consequence under an explicitly stronger PRG premise. The three families
may be arbitrary, subject to their separate polynomial encoding-length bounds. `hPRG` supplies
those families as ordinary advice to every full-input PPT challenge test, at seed size `n + 7`.
It is not a consequence established here of uniform PRG security or uniform one-wayness.

Both the verifier and final test have clocks polynomial in their complete encoded inputs.
This does not cover unbounded auxiliary words with clocks bounded only in the security parameter
and common-input length. Witness-level Levin reductions and sequential amplification are separate
from this single-execution masked-3SAT view theorem. -/
theorem gmwView_negligible_of_advice_prg {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length : ℕ → ℕ} {f : α → CNF ℕ}
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    {adversary : ZKDistinguisher α}
    (hg : ComputableInPolyTime generator encBits encBits)
    (hlen : ∀ s, (generator s).length = length s.length)
    (hf : ComputableInPolyTime f enc encCNF)
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z))
    (hadv : adversary.IsPPT enc)
    (hPRG : ∀ test : (ℕ × (α × (List Bool × List Bool))) × List Bool → ProbComp Bool,
      IsPPTOn
        (encProd (encInstanceWitnessAuxInput enc) encBits)
        encBool test →
      ∀ (a : ℕ → α) (w z : ℕ → List Bool),
        PolynomiallyBounded (fun n => (enc (a n)).length) →
        PolynomiallyBounded (fun n => (w n).length) →
        PolynomiallyBounded (fun n => (z n).length) →
        Negligible (fun n => Game.advantage
          (ProbComp.eval ((generator <$> BitString.sampleList (n + 7)) >>=
            fun challenge => test ((n, a n, w n, z n), challenge)))
          (ProbComp.eval (BitString.sampleList (length (n + 7)) >>=
            fun challenge => test ((n, a n, w n, z n), challenge)))))
    {a : ℕ → α} {w z : ℕ → List Bool}
    (ha : PolynomiallyBounded (fun n => (enc (a n)).length))
    (hw : PolynomiallyBounded (fun n => (w n).length))
    (hz : PolynomiallyBounded (fun n => (z n).length))
    (hw_sat : ∀ n, ThreeSAT.verifier (f (a n), w n) = true) :
    Negligible (fun n => Game.advantage
      (distinguishingGame
        (zkRealView (gmwProver generator (n + 7) (length (n + 7)) (f (a n)) (w n))
          (Vstar n (a n) (z n)))
        (adversary n (a n) (z n)))
      (distinguishingGame (ProbComp.eval (gmwSimulator generator length f Vstar n (a n) (z n)))
        (adversary n (a n) (z n)))) :=
  AdvicePRG.gmwView_negligible ⟨hg, hlen, hPRG⟩ hf hV hadv ha hw hz hz hw_sat

/-- **Zero-knowledge simulation of the 3-copy GMW protocol.** For any uniform strict oracle PPT
malicious verifier `Vstar` and any deterministic polynomial-time families of instances `a`, valid
`ThreeSAT` witnesses `w`, and auxiliary inputs `z`, the real interaction view of `Vstar` with
`gmwProver` is computationally indistinguishable from `gmwSimulator`. -/
theorem gmwView_indistinguishable_gmwSimulator {α : Type} {enc : α ↪ List Bool}
    {generator : List Bool → List Bool} {length : ℕ → ℕ}
    (hG : PseudorandomGenerator generator length)
    {f : α → CNF ℕ} (hf : ComputableInPolyTime f enc encCNF)
    {Vstar : ℕ → α → List Bool → FunctionOracleComp Unit (List Bool)}
    (hV : IsOraclePPTOn (encInstanceAuxInput enc) encBits (fun (n, a, z) => Vstar n a z))
    {a : ℕ → α} {w z : ℕ → List Bool}
    (ha : ComputableInPolyTime a encUnary enc)
    (hw_comp : ComputableInPolyTime w encUnary encBits)
    (hz : ComputableInPolyTime z encUnary encBits)
    (hw_sat : ∀ n, ThreeSAT.verifier (f (a n), w n) = true) :
    ComputationallyIndistinguishable
      (fun n => zkRealView (gmwProver generator (n + 7) (length (n + 7)) (f (a n)) (w n))
        (Vstar n (a n) (z n)))
      (fun n => ProbComp.eval (gmwSimulator generator length f Vstar n (a n) (z n))) := by
  intro adversary hadversary
  have _ := isPPTOn_gmwViewReduction (adversary := fun n _ _ view => adversary n view)
    hG.polyTime hG.length_eq hf hV (by realize_ppt [ZKDistinguisher.IsPPT])
  have hneg := (hG.indistinguishable.shift 7)
    (fun n challenge => gmwViewReduction generator length f Vstar
      (fun n _ _ view => adversary n view) n (a n) (w n) (z n) challenge) (by realize_ppt)
  simp only [pmf_norm, distinguishingGame_eq_bind, generatorEnsemble] at hneg
  have _ := (computableInPolyTime_totalLen (hf.comp ha)).polynomiallyBounded
  negligible using fun n => by
    simpa only [pmf_norm, BitString.eval_sampleList] using
      gmwView_advantage_le generator length f Vstar (fun n _ _ view => adversary n view)
        n (a n) (w n) (z n) (hw_sat n)

end Cslib.Crypto.GMW
