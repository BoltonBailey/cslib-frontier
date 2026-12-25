/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized
public import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.PLToGapL
import CslibFrontier.Computability.Complexity.Classes.LogSpace.GapL.QueryMachineProb
import CslibFrontier.Computability.Complexity.Classes.LogSpace.Randomized.CoinReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.InputLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Probability.MajorityVote
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Space
import Mathlib.Tactic.Linarith

/-!
# Two-sided error amplification for `BPL`

This module adapts the majority-vote error-reduction argument of Arora and Barak
(Lemma 7.9 and Theorem 7.10, pp. 132–133, proved there for `BPP`, alongside the constant-error
`BPL` remark in §7.7, p. 139) [AroraBarak09] to native read-once logspace fair-coin machines
with quantified polynomial error bounds `1 / 2 - 1 / q(n)` and `2 ^ (-p(n))`: a single machine
repeats the given machine on fresh coins and takes the majority vote.
The number of repetitions may be polynomial in the input length `n`: the machine loops over
the trials, and between two coins it stores only the compact configuration ID of the current trial
(`Turing.MultiTapeNTM.ConfigurationGraph`), the coins left in the trial, the trials left and the
number of accepting trials, each a number of `O(log n)` bits.

`Cslib.Complexity.BPLWithError enc ε` collects the problems decided by a logspace fair-coin
machine, halting on every branch, whose two-sided error on the instance `a` is at most `ε a`. The
class is the same for every error between an inverse exponential `2 ^ (-p(n))` and
`1 / 2 - 1 / q(n)`, for polynomials `p` and `q` (`Cslib.Complexity.BPLWithError_eq_BPL`): with
`N = (n + 2) ^ g ≥ q(n)`, a majority of `2 N² (n + 2) ^ e` trials errs with probability at most
`(1 - 4 / N²) ^ (N² (n + 2) ^ e) ≤ 2 ^ (-(n + 2) ^ e)`, by the majority-vote bound
`Cslib.card_filter_card_filter_le_of_err_lt_half`.

## Main definitions

* `Cslib.Complexity.BPLWithError`: randomized logspace with a given two-sided error.

## Main results

* `Cslib.Complexity.BPL_eq_BPLWithError`: `BPL` is the class with error `1 / 3`.
* `Cslib.Complexity.BPLWithError.amplify`: error `1 / 2 - 1 / q(n)` is reduced to `2 ^ (-p(n))`.
* `Cslib.Complexity.BPLWithError_eq_BPL`: every error between these two defines `BPL`.
* `Cslib.Complexity.mem_BPL_iff_error_le_two_pow`, `Cslib.Complexity.mem_BPL_iff_error_le`: `BPL`
  with error `2 ^ (-p(n))` and `2 ^ (-r)`, stated on coin-string counts.
* `Cslib.Complexity.BPLWithError_const_eq_BPL`: any constant error `0 < ε < 1 / 2` defines `BPL`.

## References

* [S. Arora, B. Barak, *Computational Complexity: A Modern Approach*, Section 7.4.1 (Lemma 7.9
  and Theorem 7.10, pp. 132–133) and Section 7.7 (p. 139)][AroraBarak09]
-/

public section

namespace Cslib.Complexity

open _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapePTM
  _root_.Turing.MultiTapeTM.ComputableInSpaceWithOutput
  _root_.Turing.MultiTapeNTM.ConfigurationGraph
  _root_.Turing.MultiTapePTM.ConfigurationGraph _root_.Turing.NondeterministicQueryMachine

/-! ### The majority-vote query machine -/

/-- Registers of the majority-vote query machine. -/
private structure VoteState where
  /-- The input length. -/
  len : ℕ
  /-- The coins left in the current trial. -/
  rem : ℕ
  /-- The trials left, including the current one. -/
  reps : ℕ
  /-- The accepting trials so far. -/
  hits : ℕ
  /-- The compact configuration ID of the current trial. -/
  id : ℕ

private enc_structure encVoteState : VoteState where
  len : encNat, rem : encNat, reps : encNat, hits : encNat, id : encNat

section VoteMachine

variable {k : ℕ} {State : Type} [Fintype State] (M : MultiTapePTM k Bool State) (c d m : ℕ)

/-- The state at the start of a trial. -/
private noncomputable def trialStart (n reps hits : ℕ) : VoteState :=
  ⟨n, polyClock d n, reps, hits, startID M.toNTM (radix (radixExponent State c) n)⟩

/-- The majority-vote query machine: replay `M` for `polyClock d n` coins, record whether it
accepted, and start the next trial; accept when more than `(n + 2) ^ m` trials accepted. -/
private noncomputable def voteNQM : NondeterministicQueryMachine VoteState where
  init := ⟨0, 0, 0, 0, 0⟩
  query s := queryIndex (k := k) (radix (radixExponent State c) s.len) s.id
  next := fun (s, sym, bit) =>
    if s.rem = 0 then
      trialStart M c d s.len (s.reps - 1) (s.hits +
        if bad (k := k) (State := State) (radix (radixExponent State c) s.len) s.len s.id
          then 1 else 0)
    else ⟨s.len, s.rem - 1, s.reps, s.hits,
      coinSuccID M (radix (radixExponent State c) s.len) s.len s.id sym bit⟩
  halted s := decide (s.reps = 0)
  accept s := decide (radix m s.len < s.hits)

/-- The coin strings of length `T` accepted by `M` on `w`. -/
private noncomputable def acceptSet (w : List Bool) (T : ℕ) : Finset (Fin T → Bool) :=
  open scoped Classical in
  {coins | (M.stepCoins (List.ofFn coins) (M.toNTM.initCfg w)).Halted ∧
    (M.stepCoins (List.ofFn coins) (M.toNTM.initCfg w)).output = [true]}

variable {M c d m} {w : List Bool}

private theorem voteNQM_step_live {n rem reps hits id : ℕ} (hreps : reps ≠ 0) (hrem : rem ≠ 0)
    (bit : Bool) : (voteNQM M c d m).step w ⟨n, rem, reps, hits, id⟩ bit =
      ⟨n, rem - 1, reps, hits, coinSuccID M (radix (radixExponent State c) n) n id
        w[queryIndex (k := k) (radix (radixExponent State c) n) id]? bit⟩ := by
  simp [NondeterministicQueryMachine.step, NondeterministicQueryMachine.read, voteNQM, hreps, hrem]

private theorem voteNQM_step_vote {n reps hits id : ℕ} (bit : Bool) :
    (voteNQM M c d m).step w ⟨n, 0, reps + 1, hits, id⟩ bit =
      trialStart M c d n reps (hits +
        if bad (k := k) (State := State) (radix (radixExponent State c) n) n id
          then 1 else 0) := by
  simp [NondeterministicQueryMachine.step, voteNQM]

/-- Within a trial, the stored ID follows the views of `M`. -/
private theorem voteNQM_replay_view
    (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) {reps : ℕ} (hreps : reps ≠ 0)
    (hits : ℕ) (bits : List Bool) (v : FiniteCfg k Bool State)
    (hv : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w) v) (rem : ℕ)
    (hlen : bits.length ≤ rem) :
    (voteNQM M c d m).replay w bits ⟨w.length, rem, reps, hits,
        vertexID (radix (radixExponent State c) w.length) v⟩ =
      ⟨w.length, rem - bits.length, reps, hits, vertexID (radix (radixExponent State c) w.length)
        (bits.foldl M.viewCoinStep v)⟩ := by
  induction bits generalizing v rem with
  | nil => simp
  | cons bit bits ih =>
    simp only [List.length_cons] at hlen
    have hv' := hv.tail (MultiTapePTM.viewStep_toNTM_iff.mpr ⟨bit, rfl⟩ :
      M.toNTM.ViewStep v (M.viewCoinStep v bit))
    have hsucc := coinSuccID_vertexID M bit (fits_of_runsInSpace c hs hv)
      (fits_of_runsInSpace c hs hv')
    rw [input_of_reachable hv] at hsucc
    rw [NondeterministicQueryMachine.replay_cons, voteNQM_step_live hreps (by omega), hsucc,
      List.foldl_cons, ih _ hv' _ (by omega), List.length_cons, Nat.sub_sub, Nat.add_comm 1]

/-- The coins of one trial lead to the start of the next one, counting an accepted string. -/
private theorem voteNQM_replay_trial
    (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) (reps hits : ℕ)
    (coins : Fin (polyClock d w.length) → Bool) (bit : Bool) :
    (voteNQM M c d m).step w ((voteNQM M c d m).replay w (List.ofFn coins)
        (trialStart M c d w.length (reps + 1) hits)) bit =
      trialStart M c d w.length reps
        (hits + if coins ∈ acceptSet M w (polyClock d w.length) then 1 else 0) := by
  have hreach : Relation.ReflTransGen M.toNTM.ViewStep (M.toNTM.initView w)
      ((List.ofFn coins).foldl M.viewCoinStep (M.toNTM.initView w)) :=
    MultiTapePTM.reflTransGen_viewStep_toNTM_iff.mpr ⟨List.ofFn coins, rfl⟩
  have hbad := bad_vertexID (k := k) (fits_of_runsInSpace c hs hreach)
  rw [input_of_reachable hreach, ← MultiTapePTM.stepCoins_accepts_iff_foldl_viewCoinStep] at hbad
  rw [trialStart, ← vertexID_init M.toNTM _ w,
    voteNQM_replay_view hs (Nat.succ_ne_zero reps) hits _ _ .refl _ (by simp),
    List.length_ofFn, Nat.sub_self, voteNQM_step_vote]
  simp only [hbad, acceptSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every branch halts at the end of the last trial. -/
private theorem voteNQM_haltsFrom
    (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) (reps hits : ℕ) :
    (voteNQM M c d m).HaltsFrom w (trialStart M c d w.length reps hits)
      (reps * (polyClock d w.length + 1)) := by
  induction reps generalizing hits with
  | zero => exact haltsFrom_of_halted _ _ (by simp [voteNQM, trialStart]) _
  | succ reps ih =>
    intro choices hlen
    set T := polyClock d w.length
    have hlen' : choices.length = T + 1 + reps * (T + 1) := by rw [hlen]; ring
    let coins : Fin T → Bool := fun i => choices[i.val]'(by omega)
    have hsplit : choices =
        List.ofFn coins ++ choices[T]'(by omega) :: choices.drop (T + 1) := by
      conv_lhs => rw [← List.take_append_drop T choices, List.drop_eq_getElem_cons (by omega)]
      congr 1
      exact List.ext_getElem (by simp; omega) fun i _ _ => by simp [coins]
    rw [hsplit, NondeterministicQueryMachine.replay_append,
      NondeterministicQueryMachine.replay_cons, voteNQM_replay_trial hs]
    exact ih _ _ (by simp [hlen'])

/-- **The acceptance probability of the vote**: with `reps` trials left and `hits` accepting trials
so far, the machine accepts on the coin strings of the trials that complete a majority. -/
private theorem nqmProb_voteNQM
    (hs : M.toNTM.RunsInSpace w (c * (Nat.log2 w.length + 1))) (reps hits : ℕ) :
    nqmProb (voteNQM M c d m) w (trialStart M c d w.length reps hits)
        (reps * (polyClock d w.length + 1)) =
      (Finset.univ.filter fun ω : Fin reps → Fin (polyClock d w.length) → Bool =>
        radix m w.length < hits + (Finset.univ.filter fun i =>
          ω i ∈ acceptSet M w (polyClock d w.length)).card).card /
        (2 ^ polyClock d w.length) ^ reps := by
  induction reps generalizing hits with
  | zero =>
    rw [nqmProb_of_halted _ _ (by simp [voteNQM, trialStart])]
    by_cases h : radix m w.length < hits <;> simp [voteNQM, trialStart, h]
  | succ reps ih =>
    set T := polyClock d w.length
    have hstep (coins : Fin T → Bool) :
        nqmProb (voteNQM M c d m) w ((voteNQM M c d m).replay w (List.ofFn coins)
          (trialStart M c d w.length (reps + 1) hits)) (reps * (T + 1) + 1) =
        nqmProb (voteNQM M c d m) w (trialStart M c d w.length reps
          (hits + if coins ∈ acceptSet M w T then 1 else 0)) (reps * (T + 1)) := by
      have hlive : (voteNQM M c d m).halted ((voteNQM M c d m).replay w (List.ofFn coins)
          (trialStart M c d w.length (reps + 1) hits)) = false := by
        rw [trialStart, ← vertexID_init M.toNTM _ w,
          voteNQM_replay_view hs (Nat.succ_ne_zero reps) hits _ _ .refl _ (by simp [T])]
        simp [voteNQM]
      rw [nqmProb_succ_of_not_halted _ _ hlive, voteNQM_replay_trial hs,
        voteNQM_replay_trial hs, add_self_div_two]
    rw [show (reps + 1) * (T + 1) = T + (reps * (T + 1) + 1) by ring, nqmProb_add]
    simp only [hstep, ih]
    rw [← Finset.sum_div, div_div, ← pow_succ, ← Nat.cast_sum]
    congr 2
    simp only [Finset.card_filter]
    rw [← (Fin.consEquiv fun _ => Fin T → Bool).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Nat.add_assoc]

/-- The registers stay bounded along every branch of a vote of `R` trials. -/
private theorem voteNQM_replay_bounds {n R : ℕ} (choices : List Bool) :
    ∀ s : VoteState, (s.len = n ∧ s.rem ≤ polyClock d n ∧ s.reps + s.hits ≤ R ∧
      s.id < vertexBound (k := k) (radix (radixExponent State c) n)) →
    let s' := (voteNQM M c d m).replay w choices s
    s'.len = n ∧ s'.rem ≤ polyClock d n ∧ s'.reps + s'.hits ≤ R ∧
      s'.id < vertexBound (k := k) (radix (radixExponent State c) n) := by
  induction choices with
  | nil => exact fun _ hs => hs
  | cons bit choices ih =>
    rintro ⟨len, rem, reps, hits, id⟩ hs
    rw [NondeterministicQueryMachine.replay_cons]
    refine ih _ ?_
    obtain ⟨rfl, hrem, hreps, hid⟩ := hs
    dsimp only at hrem hreps hid
    rcases reps with _ | reps
    · simpa [NondeterministicQueryMachine.step, voteNQM] using
        (⟨hrem, by omega, hid⟩ : rem ≤ polyClock d len ∧ hits ≤ R ∧ _)
    rcases Nat.eq_zero_or_pos rem with rfl | hpos
    · rw [voteNQM_step_vote]
      refine ⟨rfl, le_rfl, ?_, startID_lt (card_succ_lt_radix c len)⟩
      dsimp only [trialStart]
      split_ifs <;> omega
    · rw [voteNQM_step_live (Nat.succ_ne_zero reps) hpos.ne']
      exact ⟨rfl, (Nat.sub_le _ _).trans hrem, hreps, coinSuccID_lt M (radix_pos _ _) _ _ _ _⟩

variable (M c d m)

/-- Reachable states of the vote have logarithmic encoded length. -/
private theorem voteNQM_size {α : Type} (enc : α ↪ List Bool) :
    ∃ K, ∀ a choices, (encVoteState ((voteNQM M c d m).replay (enc a) choices
      (trialStart M c d (enc a).length (2 * radix m (enc a).length) 0))).length ≤
        K * (Nat.log2 (enc a).length + 1) := by
  set E := radixExponent State c * Fintype.card (Register k)
  refine ⟨2 * (4 + 2 * (2 * d + 2) + 4 * (m + 2) + (E + 1) + 4), fun a choices => ?_⟩
  set n := (enc a).length
  obtain ⟨hlen, hrem, hreps, hid⟩ := voteNQM_replay_bounds (M := M) (c := c) (d := d) (m := m)
    (w := enc a) (n := n) (R := 2 * radix m n) choices (trialStart M c d n (2 * radix m n) 0)
    ⟨rfl, le_rfl, le_rfl, startID_lt (card_succ_lt_radix c n)⟩
  set s := (voteNQM M c d m).replay (enc a) choices (trialStart M c d n (2 * radix m n) 0)
  have hR : 2 * radix m n ≤ (n + 2) ^ (m + 1) := by
    rw [pow_succ', radix]; exact Nat.mul_le_mul_right _ (by omega)
  have h₁ := length_encNat_le_of_le_pow_add_two (r := s.len) (N := n) (d := 1) (by simp [hlen])
  have h₂ := length_encNat_le_of_le_pow_add_two (hrem.trans (polyClock_le_pow_add_two d n))
  have h₃ := length_encNat_le_of_le_pow_add_two
    ((Nat.le_add_right s.reps s.hits).trans (hreps.trans hR))
  have h₄ := length_encNat_le_of_le_pow_add_two
    ((Nat.le_add_left s.hits s.reps).trans (hreps.trans hR))
  have h₅ : (encNat s.id).length ≤ (E + 1) * (Nat.log2 n + 2) :=
    length_encNat_le_of_le_pow_add_two
      (vertexBound_eq_pow (k := k) (radixExponent State c) n ▸ hid.le)
  simp only [encVoteState_apply, encVoteStateFields, length_encProd]
  calc _ ≤ (4 + 2 * (2 * d + 2) + 4 * (m + 2) + (E + 1) + 4) * (Nat.log2 n + 2) := by linarith
    _ ≤ _ * (2 * (Nat.log2 n + 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

omit [Fintype State] in
/-- **The majority-vote machine**: a logspace fair-coin machine that repeats a clocked logspace
machine `2 (n + 2) ^ m` times on fresh coins and accepts when more than half of the trials do. -/
private theorem exists_vote [Finite State] {α : Type} {enc : α ↪ List Bool}
    (hM : M.RunsInLogSpace enc c d) :
    ∃ (k' : ℕ) (State' : Type) (_ : Finite State') (P : MultiTapePTM k' Bool State') (c' : ℕ),
      ∀ a, P.toNTM.RunsInSpace (enc a) (c' * (Nat.log2 (enc a).length + 1)) ∧
        ∃ t, P.toNTM.RunsInTime (enc a) t ∧
          (P.acceptCoins (enc a) t : ℚ) / 2 ^ t =
            (Finset.univ.filter fun ω : Fin (2 * radix m (enc a).length) →
                Fin (polyClock d (enc a).length) → Bool =>
              radix m (enc a).length < (Finset.univ.filter fun i =>
                ω i ∈ acceptSet M (enc a) (polyClock d (enc a).length)).card).card /
              (2 ^ polyClock d (enc a).length) ^ (2 * radix m (enc a).length) := by
  have := Fintype.ofFinite State
  have hidS := budget_id (enc := encVoteState) (.refl _)
  have hlenS := encVoteState_len_budget hidS
  have hquery : ComputableInSpaceWithOutput (voteNQM M c d m).query encVoteState encNat
      fun s => (encVoteState s).length :=
    queryIndex_budget (k := k) (radix_budget (radixExponent State c) hlenS)
      (encVoteState_id_budget hidS)
  have hnext : ComputableInSpaceWithOutput (voteNQM M c d m).next
      (encProd encVoteState encReadChoice) encVoteState
      fun p => (encProd encVoteState encReadChoice p).length := by
    have hs := fst encVoteState encReadChoice
    have hrc := snd encVoteState encReadChoice
    have hlen := encVoteState_len_budget hs
    have hB := radix_budget (radixExponent State c) hlen
    have hid := encVoteState_id_budget hs
    have := startID_budget M.toNTM hB
    have := bad_budget (k := k) (State := State) hB hlen hid
    have := coinSuccID_budget M hB hlen hid (fst' hrc) (snd' hrc)
    exact (by space [voteNQM, trialStart, polyClock] : ComputableInSpaceWithOutput
      (fun p : VoteState × Option Bool × Bool => (voteNQM M c d m).next (p.1, p.2.1, p.2.2))
      (encProd encVoteState encReadChoice) encVoteState
      fun p => (encProd encVoteState encReadChoice p).length).of_enc_eq fun ⟨_, _, _⟩ => rfl
  have haccept : ComputableInSpaceWithOutput (voteNQM M c d m).accept encVoteState encBool
      fun s => (encVoteState s).length := by
    have := radix_budget m hlenS
    space [voteNQM]
  have hstart : ComputableInSpaceWithOutput
      (fun a => trialStart M c d (enc a).length (2 * radix m (enc a).length) 0) enc encVoteState
      fun a => Nat.log2 (enc a).length + 1 := by
    have hlen := inputLength_inSpace enc
    have := radix_budget m hlen
    have := startID_budget M.toNTM (radix_budget (radixExponent State c) hlen)
    space [trialStart, polyClock]
  obtain ⟨k', State', hfin, P, c', hP⟩ := exists_acceptCoins_div_eq_nqmProb hquery hnext
    (by space [voteNQM]) haccept hstart (voteNQM_size M c d m enc)
    fun a => voteNQM_haltsFrom (hM.runsInSpace a) _ _
  refine ⟨k', State', hfin, P, c', fun a => ⟨(hP a).1, ?_⟩⟩
  obtain ⟨t, ht, hprob⟩ := (hP a).2
  exact ⟨t, ht, by
    simpa only [Nat.zero_add] using hprob.trans (nqmProb_voteNQM (hM.runsInSpace a) _ _)⟩

end VoteMachine

/-! ### The error of the majority vote -/

section Majority

variable {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {G : Finset Ω} {N : ℕ}

/-- The majority bound for advantage `1 / N` and `2 N² x` trials: the correct side gets at most
half of the votes with probability at most `2 ^ (-x)`. -/
private theorem card_minority_le (hN : 2 ≤ N)
    (hG : (1 / 2 + 1 / (N : ℝ)) * Fintype.card Ω ≤ G.card) (x : ℕ) :
    ((Finset.univ.filter fun ω : Fin (2 * (N ^ 2 * x)) → Ω =>
      (Finset.univ.filter fun i => ω i ∈ G).card ≤ N ^ 2 * x).card : ℝ) ≤
      (1 / 2) ^ x * (Fintype.card Ω : ℝ) ^ (2 * (N ^ 2 * x)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hinv : 1 / (N : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hN'
  have hpos : 0 < 1 / (N : ℝ) := by positivity
  refine (card_filter_card_filter_le_of_err_lt_half G (ε := 1 / 2 - 1 / N) (by linarith)
    (by linarith) (by linarith) _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hbase : 4 * (1 / 2 - 1 / (N : ℝ)) * (1 - (1 / 2 - 1 / N)) = 1 - 4 / N ^ 2 := by ring
  rw [hbase, pow_mul]
  refine pow_le_pow_left₀ (pow_nonneg ?_ _) ?_ x
  · rw [sub_nonneg, div_le_one (by positivity)]
    nlinarith
  · calc (1 - 4 / (N : ℝ) ^ 2) ^ N ^ 2 ≤ Real.exp (-(4 / N ^ 2)) ^ N ^ 2 := by
          refine pow_le_pow_left₀ ?_ (Real.one_sub_le_exp_neg _) _
          rw [sub_nonneg, div_le_one (by positivity)]
          nlinarith
      _ = (Real.exp 4)⁻¹ := by
          rw [← Real.exp_natCast_mul, ← Real.exp_neg]
          congr 1
          push_cast
          field_simp
      _ ≤ 1 / 2 := by
          rw [one_div]
          exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (4 : ℝ)])

/-- A set of density at least `1 / 2 + 1 / N` wins the vote except with probability `2 ^ (-x)`. -/
private theorem le_card_majority (hN : 2 ≤ N)
    (hG : (1 / 2 + 1 / (N : ℝ)) * Fintype.card Ω ≤ G.card) (x : ℕ) :
    (1 - (1 / 2) ^ x) * (Fintype.card Ω : ℝ) ^ (2 * (N ^ 2 * x)) ≤
      (Finset.univ.filter fun ω : Fin (2 * (N ^ 2 * x)) → Ω =>
        N ^ 2 * x < (Finset.univ.filter fun i => ω i ∈ G).card).card := by
  have h := card_minority_le hN hG x
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    fun ω : Fin (2 * (N ^ 2 * x)) → Ω =>
      N ^ 2 * x < (Finset.univ.filter fun i => ω i ∈ G).card
  simp only [not_lt, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsum
  have hsum' := congrArg (Nat.cast (R := ℝ)) hsum
  cast_linarith

/-- A set of density at most `1 / 2 - 1 / N` wins the vote with probability at most
`2 ^ (-x)`. -/
private theorem card_majority_le (hN : 2 ≤ N)
    (hG : (G.card : ℝ) ≤ (1 / 2 - 1 / (N : ℝ)) * Fintype.card Ω) (x : ℕ) :
    ((Finset.univ.filter fun ω : Fin (2 * (N ^ 2 * x)) → Ω =>
        N ^ 2 * x < (Finset.univ.filter fun i => ω i ∈ G).card).card : ℝ) ≤
      (1 / 2) ^ x * (Fintype.card Ω : ℝ) ^ (2 * (N ^ 2 * x)) := by
  have hcompl : (1 / 2 + 1 / (N : ℝ)) * Fintype.card Ω ≤ (Gᶜ).card := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ G)]
    linarith
  refine le_trans ?_ (card_minority_le hN hcompl x)
  refine Nat.cast_le.mpr (Finset.card_le_card fun ω hω => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl] at hω ⊢
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => ω i ∈ G
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  omega

end Majority

/-! ### Randomized logspace with a given error -/

variable {α : Type} {enc : α ↪ List Bool} {A : Set α}

/-- **Randomized logarithmic space with two-sided error `ε`**: some fair-coin machine with finitely
many states, on every encoded instance `enc a` of length `n`, visits at most `c * (Nat.log2 n + 1)`
work-tape cells on every branch, halts on every branch within some number of steps `t`, accepts
members on at least a `1 - ε a` fraction of the coin strings of length `t`, and accepts non-members
on at most an `ε a` fraction. -/
@[expose] def BPLWithError (enc : α ↪ List Bool) (ε : α → ℝ) : Set (Set α) :=
  {A | ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
    ∀ a, M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1)) ∧
      ∃ t, M.toNTM.RunsInTime (enc a) t ∧
        (a ∈ A → (1 - ε a) * 2 ^ t ≤ M.acceptCoins (enc a) t) ∧
        (a ∉ A → (M.acceptCoins (enc a) t : ℝ) ≤ ε a * 2 ^ t)}

/-- A larger allowed error gives a larger class. -/
theorem BPLWithError_mono {ε ε' : α → ℝ} (h : ∀ a, ε a ≤ ε' a) :
    BPLWithError enc ε ⊆ BPLWithError enc ε' := by
  rintro A ⟨k, State, hfin, M, c, hM⟩
  refine ⟨k, State, hfin, M, c, fun a => ⟨(hM a).1, ?_⟩⟩
  obtain ⟨t, ht, hmem, hnot⟩ := (hM a).2
  exact ⟨t, ht, fun ha => (mul_le_mul_of_nonneg_right (by linarith [h a]) (by positivity)).trans
    (hmem ha), fun ha => (hnot ha).trans (mul_le_mul_of_nonneg_right (h a) (by positivity))⟩

/-- `BPL` is randomized logspace with two-sided error `1 / 3`. -/
theorem BPL_eq_BPLWithError : BPL enc = BPLWithError enc fun _ => 1 / 3 := by
  have hmem (x t : ℕ) : 2 * 2 ^ t ≤ 3 * x ↔ (1 - 1 / 3 : ℝ) * 2 ^ t ≤ x := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  have hnot (x t : ℕ) : 3 * x ≤ 2 ^ t ↔ (x : ℝ) ≤ 1 / 3 * 2 ^ t := by
    rw [← Nat.cast_le (α := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  simp only [BPL, BPLWithError, hmem, hnot]

/-- A polynomially bounded function is at most `(n + 2) ^ e`, for some `e ≥ 1`. -/
private theorem exists_le_radix {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    ∃ e, 1 ≤ e ∧ ∀ n, f n ≤ (n + 2) ^ e := by
  obtain ⟨c, d, hle⟩ := polynomiallyBounded_iff_le.mp hf
  refine ⟨c + 1 + d, by omega, fun n => (hle n).trans ?_⟩
  rw [pow_add]
  refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (by omega) d)
  calc c ≤ 2 ^ (c + 1) := (Nat.le_succ c).trans Nat.lt_two_pow_self.le
    _ ≤ (n + 2) ^ (c + 1) := Nat.pow_le_pow_left (by omega) _

/-- A machine for error `ε` has error `ε` at one polynomial clock on all instances. -/
private theorem exists_polyClock_of_mem_BPLWithError {ε : α → ℝ} (h : A ∈ BPLWithError enc ε) :
    ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c d : ℕ),
      M.RunsInLogSpace enc c d ∧ ∀ a,
        (a ∈ A → (1 - ε a) * 2 ^ polyClock d (enc a).length ≤
          M.acceptCoins (enc a) (polyClock d (enc a).length)) ∧
        (a ∉ A → (M.acceptCoins (enc a) (polyClock d (enc a).length) : ℝ) ≤
          ε a * 2 ^ polyClock d (enc a).length) := by
  obtain ⟨k, State, hfin, M, c, hM⟩ := h
  obtain ⟨d, hd⟩ := M.exists_runsInLogSpace (fun a => (hM a).1) fun a =>
    (hM a).2.imp fun _ ht => ht.1
  refine ⟨k, State, hfin, M, c, d, hd, fun a => ?_⟩
  obtain ⟨t, ht, hmem, hnot⟩ := (hM a).2
  have heq := congrArg (Nat.cast (R := ℝ)) (M.acceptCoins_mul_two_pow ht (hd.runsInTime a))
  push_cast at heq
  have hpos : (0 : ℝ) < 2 ^ t := by positivity
  have hpos' : (0 : ℝ) < 2 ^ polyClock d (enc a).length := by positivity
  refine ⟨fun ha => le_of_mul_le_mul_right ?_ hpos, fun ha => le_of_mul_le_mul_right ?_ hpos⟩
  · rw [heq, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hmem ha) hpos'.le
  · rw [heq, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hnot ha) hpos'.le

/-- **Two-sided error amplification in logspace** (native read-once adaptation of the `BPP`
majority-amplification argument in Arora and Barak, §7.4.1, Lemma 7.9 and Theorem 7.10,
pp. 132–133, with constant-error `BPL` discussed in §7.7, p. 139 [AroraBarak09]): error
`1 / 2 - 1 / q(n)` is reduced to `2 ^ (-p(n))`, for polynomially bounded `p` and `q > 0`, by
the majority vote of polynomially many trials counted in logarithmic space. -/
theorem BPLWithError.amplify {p q : ℕ → ℕ} (hp : PolynomiallyBounded p)
    (hq : PolynomiallyBounded q) (hq₀ : ∀ n, 0 < q n)
    (h : A ∈ BPLWithError enc fun a => 1 / 2 - 1 / (q (enc a).length : ℝ)) :
    A ∈ BPLWithError enc fun a => (1 / 2) ^ p (enc a).length := by
  obtain ⟨g, hg₁, hg⟩ := exists_le_radix hq
  obtain ⟨e, -, he⟩ := exists_le_radix hp
  obtain ⟨k, State, hfin, M, c, d, hM, herr⟩ := exists_polyClock_of_mem_BPLWithError h
  obtain ⟨k', State', hfin', P, c', hP⟩ := exists_vote M c d (g * 2 + e) hM
  refine BPLWithError_mono (ε := fun a => (1 / 2) ^ ((enc a).length + 2) ^ e)
    (fun a => pow_le_pow_of_le_one (by norm_num) (by norm_num) (he _))
    ⟨k', State', hfin', P, c', fun a => ⟨(hP a).1, ?_⟩⟩
  obtain ⟨t, ht, hprob⟩ := (hP a).2
  set n := (enc a).length
  set T := polyClock d n
  set N := (n + 2) ^ g
  have hN : 2 ≤ N := (by omega : 2 ≤ n + 2).trans (Nat.le_self_pow (by omega) _)
  have hrad : radix (g * 2 + e) n = N ^ 2 * (n + 2) ^ e := by rw [radix, pow_add, pow_mul]
  have hgap : 1 / (N : ℝ) ≤ 1 / q n :=
    one_div_le_one_div_of_le (by exact_mod_cast hq₀ n) (by exact_mod_cast hg n)
  have hcard : (Fintype.card (Fin T → Bool) : ℝ) = 2 ^ T := by simp
  have hacc : ((acceptSet M (enc a) T).card : ℝ) = M.acceptCoins (enc a) T := rfl
  rw [hrad] at hprob
  have hprob' := congrArg (Rat.cast (K := ℝ)) hprob
  push_cast at hprob'
  rw [div_eq_iff (by positivity)] at hprob'
  have hscale (x : ℝ) : x * 2 ^ t = x * (2 ^ T) ^ (2 * (N ^ 2 * (n + 2) ^ e)) /
      (2 ^ T) ^ (2 * (N ^ 2 * (n + 2) ^ e)) * 2 ^ t := by
    rw [mul_div_cancel_right₀ _ (by positivity)]
  refine ⟨t, ht, fun ha => ?_, fun ha => ?_⟩ <;> dsimp only <;> rw [hprob']
  · rw [hscale]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
      (by positivity)
    have hmaj := le_card_majority (G := acceptSet M (enc a) T) hN (by
      rw [hcard, hacc]
      exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans ((herr a).1 ha))
      ((n + 2) ^ e)
    rwa [hcard] at hmaj
  · rw [hscale ((1 / 2) ^ _)]
    refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ (by positivity))
      (by positivity)
    have hmaj := card_majority_le (G := acceptSet M (enc a) T) hN (by
      rw [hcard, hacc]
      exact ((herr a).2 ha).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
      ((n + 2) ^ e)
    rwa [hcard] at hmaj

/-- **`BPL` does not depend on the error**: every two-sided error between an inverse exponential
`2 ^ (-p(n))` and `1 / 2 - 1 / q(n)`, for polynomially bounded `p` and `q > 0`, defines the class
`BPL`. -/
theorem BPLWithError_eq_BPL {ε : α → ℝ} {p q : ℕ → ℕ} (hp : PolynomiallyBounded p)
    (hq : PolynomiallyBounded q) (hq₀ : ∀ n, 0 < q n)
    (hlow : ∀ a, (1 / 2) ^ p (enc a).length ≤ ε a)
    (hhigh : ∀ a, ε a ≤ 1 / 2 - 1 / (q (enc a).length : ℝ)) :
    BPLWithError enc ε = BPL enc := by
  rw [BPL_eq_BPLWithError]
  refine Set.Subset.antisymm (fun A h => ?_) (fun A h => ?_)
  · refine BPLWithError_mono (fun a => ?_)
      (BPLWithError.amplify (.const 2) hq hq₀ (BPLWithError_mono hhigh h))
    norm_num
  · refine BPLWithError_mono hlow (BPLWithError.amplify hp (.const 6) (fun _ => Nat.succ_pos 5)
      (BPLWithError_mono (fun a => ?_) h))
    norm_num

/-- **Any constant error below one half defines `BPL`.** -/
theorem BPLWithError_const_eq_BPL {ε : ℝ} (hε₀ : 0 < ε) (hε : ε < 1 / 2) :
    (BPLWithError enc fun _ => ε) = BPL enc := by
  obtain ⟨p, hp⟩ := exists_pow_lt_of_lt_one hε₀ (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨q, hq⟩ := exists_nat_one_div_lt (sub_pos.mpr hε)
  refine BPLWithError_eq_BPL (.const p) (.const (q + 1)) (fun _ => Nat.succ_pos q)
    (fun _ => hp.le) fun _ => ?_
  cast_linarith

/-- **Inverse-exponential two-sided error for `BPL`** (quantified native read-once adaptation
beyond the `BPP` majority theorem in Arora and Barak, §7.4.1, Lemma 7.9 / Theorem 7.10,
pp. 132–133, and the constant-error `BPL` remark in §7.7, p. 139 [AroraBarak09]): for every
polynomially bounded `p ≥ 2`, a language is in `BPL` exactly when some logspace fair-coin
machine that halts on every branch rejects members on at most a `2 ^ (-p(n))` fraction of the
coin strings and accepts non-members on at most a `2 ^ (-p(n))` fraction. -/
theorem mem_BPL_iff_error_le_two_pow {p : ℕ → ℕ} (hp : PolynomiallyBounded p)
    (hp₂ : ∀ n, 2 ≤ p n) :
    A ∈ BPL enc ↔
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
        ∀ a, M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1)) ∧
          ∃ t, M.toNTM.RunsInTime (enc a) t ∧
            (a ∈ A → 2 ^ p (enc a).length * (2 ^ t - M.acceptCoins (enc a) t) ≤ 2 ^ t) ∧
            (a ∉ A → 2 ^ p (enc a).length * M.acceptCoins (enc a) t ≤ 2 ^ t) := by
  have hhigh (a : α) : (1 / 2 : ℝ) ^ p (enc a).length ≤ 1 / 2 - 1 / ((4 : ℕ) : ℝ) :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hp₂ _)).trans (by norm_num)
  rw [← BPLWithError_eq_BPL hp (.const 4) (fun _ => Nat.succ_pos 3) (fun _ => le_rfl) hhigh]
  have hscale (r x t : ℕ) : 2 ^ r * x ≤ 2 ^ t ↔ (x : ℝ) ≤ (1 / 2) ^ r * 2 ^ t := by
    rw [← Nat.cast_le (α := ℝ), one_div, inv_pow, inv_mul_eq_div, le_div_iff₀' (by positivity)]
    push_cast
    rfl
  refine exists₅_congr fun k State _ M c => forall_congr' fun a => and_congr_right fun _ =>
    exists_congr fun t => and_congr_right fun _ => and_congr
      (forall_congr' fun _ => ?_) (forall_congr' fun _ => (hscale _ _ _).symm)
  rw [hscale, Nat.cast_sub (M.acceptCoins_le (enc a) t)]
  push_cast
  constructor <;> intro h <;> linarith

/-- **Two-sided error amplification for `BPL`** with a constant exponent: for every `r ≥ 2`, a
language is in `BPL` exactly when some logspace fair-coin machine that halts on every branch
accepts members on at least a `1 - 2 ^ (-r)` fraction of the coin strings and non-members on at
most a `2 ^ (-r)` fraction. -/
theorem mem_BPL_iff_error_le {r : ℕ} (hr : 2 ≤ r) :
    A ∈ BPL enc ↔
      ∃ (k : ℕ) (State : Type) (_ : Finite State) (M : MultiTapePTM k Bool State) (c : ℕ),
        ∀ a, M.toNTM.RunsInSpace (enc a) (c * (Nat.log2 (enc a).length + 1)) ∧
          ∃ t, M.toNTM.RunsInTime (enc a) t ∧
            (a ∈ A → (2 ^ r - 1) * 2 ^ t ≤ 2 ^ r * M.acceptCoins (enc a) t) ∧
            (a ∉ A → 2 ^ r * M.acceptCoins (enc a) t ≤ 2 ^ t) := by
  rw [mem_BPL_iff_error_le_two_pow (.const r) fun _ => hr]
  refine exists₅_congr fun k State _ M c => forall_congr' fun a => and_congr_right fun _ =>
    exists_congr fun t => and_congr_right fun _ => and_congr_left fun _ =>
      forall_congr' fun _ => ?_
  have := Nat.mul_le_mul_left (2 ^ r) (M.acceptCoins_le (enc a) t)
  rw [Nat.mul_sub, Nat.sub_mul, Nat.one_mul]
  omega

end Cslib.Complexity
