/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Time.SigmaTwo
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Machines.Turing.MultiTape.BlockTrace
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.LinearClock
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Degree.BitString.Cut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Deterministic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.ReplayInput
import CslibFrontier.Computability.Machines.Turing.MultiTape.Run
import CslibFrontier.Tactic.EncLen

/-!
# Guessing a chain of configurations in `Σ₂TIME`

A deterministic process `s ↦ next p s bw` from a fixed start `s₀`, whose `m`-th iterate satisfies a
test `goal`, can be verified in `Σ₂TIME`: the existential block guesses the parameter `bw` and the
iterates `s₁, …, s_m`, written as framed words, and the universal block picks an index `i` and a
position `j`. The verifier replays a machine computing `next` on the guessed word `w_i`, for as
many steps as the certificate is long, and compares the bit at position `j` of its output with the
bit at position `j` of the framed word `w_{i+1}` followed by `true`; at the last word it replays a
machine computing `goal` instead (`Cslib.Complexity.mem_SigmaTwoTIME_of_chain`).

The step need not be computable within the time of the verifier. A claim
(`Cslib.Complexity.ChainClaim`) says which bit stands at a position of the next framed word, and it
is enough that the wrong claims can be recognized in nondeterministic time: the universal block then
also picks a certificate for that recognition, and the verifier rejects when the certificate shows
the claim read off the guessed words to be wrong
(`Cslib.Complexity.mem_SigmaTwoTIME_of_chain_of_mem_NTIME`). This is the form needed when the step
is itself simulated nondeterministically, as in alternation-trading proofs.

The verifier never decodes a guessed word, and never compares two words of unbounded length: a
deterministic run only appends to its output, so the replay output is always a prefix of the
encoded value (`Turing.MultiTapeTM.ComputesInTimeAndSpace.output_runFrom_prefix`), and agreeing
with a framed word at every position forces equality, by induction along the chain. Both the
replay and the single-position comparison are linear, so the verifier is linear in its input. The
clock of the replays of the step and of the goal test is a fixed number of copies of
`u ++ enc x.input`, and that of the refuting verifier is a fixed number of copies of `u ++ pb`,
where `pb` is the code of the parameter. So an honest replay finishes in time `O(n + t n)` once
the blocks are long enough, and a dishonest block cannot make a replay more than a constant factor
longer than the input.

This is the configuration-guessing step of the time–space speedup of [Kannan][Kannan1984] and of
[Fortnow, Lipton, van Melkebeek and Viglas, Lemma 3.1][FortnowLiptonVanMelkebeekViglas2005], stated
for an arbitrary iterated step so that it serves both the simulation of a machine on its own input
and on a virtually padded input.

## Main definitions

* `Cslib.Complexity.ChainClaim`, `Cslib.Complexity.encChainClaim`: a claim about a bit of the next
  framed state, and its code.
* `Cslib.Complexity.ChainClaim.IsWrong`: the claim is false for the step.

## Main results

* `Cslib.Complexity.exists_chain_verifier`: per-instance linear-time verifier for a chain of
  iterates.
* `Cslib.Complexity.mem_SigmaTwoTIME_of_chain`: a chain of iterates with a linear threshold is in
  `Σ₂TIME`.
* `Cslib.Complexity.mem_SigmaTwoTIME_of_chain_of_mem_NTIME`: the same when the wrong claims about
  the step form a problem in `NTIME`.

## Reusable chain helpers

* `Cslib.Complexity.eq_of_delimit_prefix`,
  `Cslib.Complexity.add_two_mul_length_le_of_drop_frames`,
  `Cslib.Complexity.drop_map_range_eq_cons`: framed-word extensionality, length bounds, and indexed
  chain projections for chain verification.
* `Cslib.Complexity.exists_replay`: linear-time prefix replay of any `ComputableInOWithOutput`
  function.
* `Cslib.Complexity.cvRest`, `Cslib.Complexity.cvPos`, `Cslib.Complexity.cvVerdict`,
  `Cslib.Complexity.replayTest`, `Cslib.Complexity.cvVerdict_nil`,
  `Cslib.Complexity.cvVerdict_single`, `Cslib.Complexity.cvVerdict_cons_cons`,
  `Cslib.Complexity.cvReplayVerdict_inO`: universal block indexing and linear-time replay chain
  verdict combinators shared by chain-based alternation verifiers.
* `Cslib.Complexity.pick`, `Cslib.Complexity.length_pick`, `Cslib.Complexity.leadingTrues_pick`,
  `Cslib.Complexity.cvPos_pick`: padded index-position selection words.

## References

* [R. Kannan, *Towards Separating Nondeterminism from Determinism*][Kannan1984]
* [L. Fortnow, R. Lipton, D. van Melkebeek, A. Viglas, *Time-Space Lower Bounds for
  Satisfiability*][FortnowLiptonVanMelkebeekViglas2005]
-/

public section

open _root_.Turing _root_.Turing.MultiTapeTM

namespace Cslib.Complexity

/-! ### Words agreeing at every position -/

/-- Two words agreeing at every position up to the length of the second one are equal. -/
private theorem eq_of_forall_take_drop {P Q : List Bool}
    (h : ∀ j ≤ Q.length, (P.drop j).take 1 = (Q.drop j).take 1) : P = Q := by
  induction Q generalizing P with
  | nil => simpa [List.take_eq_nil_iff] using h 0 le_rfl
  | cons b Q ih =>
    cases P with
    | nil => simpa using h 0 (Nat.zero_le _)
    | cons a P =>
      obtain rfl : a = b := by simpa using h 0 (Nat.zero_le _)
      exact congrArg (a :: ·) (ih fun j hj => by simpa using h (j + 1) (Nat.succ_le_succ hj))

/-- A framed word followed by `true` that is a prefix of another framed word followed by `true`
is that word. -/
theorem eq_of_delimit_prefix {w X : List Bool}
    (h : delimit w ++ [true] <+: delimit X ++ [true]) : w = X :=
  let ⟨_, hr⟩ := h
  (delimit_append_inj (List.append_assoc _ _ _ ▸ hr)).1

/-! ### Counting leading `true`s -/

/-- The number of leading `true`s of a word. -/
@[expose] def leadingTrues : List Bool → ℕ
  | true :: v => leadingTrues v + 1
  | _ => 0

@[simp] theorem leadingTrues_nil : leadingTrues [] = 0 := rfl

@[simp] theorem leadingTrues_cons_false (v : List Bool) : leadingTrues (false :: v) = 0 := rfl

@[simp] theorem leadingTrues_cons_true (v : List Bool) :
    leadingTrues (true :: v) = leadingTrues v + 1 := rfl

/-- The transducer copying the leading `true`s and erasing the rest. -/
private def leadingTruesT : Transducer Bool Bool where
  q₀ := true
  step q b := if q && b then (true, [true]) else (false, [])
  final _ := []
  length_step_le q b := by cases q <;> cases b <;> simp
  length_final_le _ := by simp

private theorem leadingTruesT_run_false (v : List Bool) : leadingTruesT.run false v = [] := by
  induction v with
  | nil => rfl
  | cons b v ih => cases b <;> simpa [Transducer.run_cons, leadingTruesT] using ih

private theorem leadingTruesT_run (v : List Bool) :
    leadingTruesT.run true v = List.replicate (leadingTrues v) true := by
  induction v with
  | nil => rfl
  | cons b v ih =>
    cases b
    · simpa [Transducer.run_cons, leadingTruesT, leadingTrues] using leadingTruesT_run_false v
    · simpa [Transducer.run_cons, leadingTruesT, leadingTrues, List.replicate_succ] using ih

/-- **The leading `true`s of a word**, counted in linear time. -/
theorem leadingTrues_inO :
    ComputableInOWithOutput leadingTrues encBits encUnary (fun v => (encBits v).length)
      (fun v => (encBits v).length) :=
  (ComputableInDegree.of_transducer leadingTruesT fun v => (leadingTruesT_run v).symm).inO_one

/-- A run of `L` `true`s has `L` leading `true`s. -/
theorem leadingTrues_replicate_true (L : ℕ) : leadingTrues (List.replicate L true) = L := by
  induction L with
  | zero => rfl
  | succ L ih => simpa [List.replicate_succ, leadingTrues] using ih

/-- A run of `i` `true`s followed by `false` has `i` leading `true`s. -/
theorem leadingTrues_replicate_append (i : ℕ) (v : List Bool) :
    leadingTrues (List.replicate i true ++ false :: v) = i := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [List.replicate_succ, leadingTrues] using ih

/-! ### Claims about a step -/

/-- A claim about one step of a chain: that the framed word of the state following `state`, with
`true` appended, reads `bit` at position `pos`. -/
structure ChainClaim (π σ : Type) where
  /-- The parameter of the chain. -/
  param : π
  /-- The state the step starts from. -/
  state : σ
  /-- The position in the framed word of the next state with `true` appended. -/
  pos : ℕ
  /-- What the claim reads there: one bit, or no bit past the end of the word. -/
  bit : List Bool

section Claim

variable {π σ : Type}

/-- The code of a claim: the framed tuple of the parameter, the state, the position in unary and the
claimed bit. -/
enc_structure encChainClaim (eP : π ↪ List Bool) (eS : σ ↪ List Bool) : ChainClaim π σ where
  param : eP, state : eS, pos : encUnary, bit : encBits

/-- The length of the code of a claim. -/
theorem length_encChainClaim (eP : π ↪ List Bool) (eS : σ ↪ List Bool) (x : ChainClaim π σ) :
    (encChainClaim eP eS x).length =
      2 * (eP x.param).length + 2 * (eS x.state).length + 2 * x.pos + x.bit.length + 3 := by
  rw [encChainClaim_apply]
  enc_len

/-- A claim is wrong for the step `next` when `bit` is not what stands at position `pos` of the
framed word of `next (param, state)` with `true` appended. -/
def ChainClaim.IsWrong (eS : σ ↪ List Bool) (next : π × σ → σ) (x : ChainClaim π σ) : Prop :=
  ((delimit (eS (next (x.param, x.state))) ++ [true]).drop x.pos).take 1 ≠ x.bit

theorem ChainClaim.isWrong_iff {eS : σ ↪ List Bool} {next : π × σ → σ} {x : ChainClaim π σ} :
    x.IsWrong eS next ↔
      ((delimit (eS (next (x.param, x.state))) ++ [true]).drop x.pos).take 1 ≠ x.bit :=
  Iff.rfl

end Claim

/-! ### The verifiers -/

/-- The guessed words from index `i` of the universal block `v` on: the start `w₀`, then the words
framed in the existential block `u` after the parameter. -/
@[expose] def cvRest (w₀ u v : List Bool) : List (List Bool) :=
  (w₀ :: frames (undelimit (dropDelimited u))).drop (leadingTrues v)

/-- The position chosen by the universal block `v`: the `true`s after its first run. -/
@[expose] def cvPos (v : List Bool) : ℕ := leadingTrues (v.drop (leadingTrues v + 1))

/-- What follows the two runs of `true`s of the universal block `v`: a certificate for the step. -/
private def cvCert (v : List Bool) : List Bool :=
  (v.drop (leadingTrues v + 1)).drop (cvPos v + 1)

/-- **The frame of the chain verifiers.** From the chosen index on, with no word left it accepts, at
the last word `w` it accepts when the replay `rG clk (delimit pb ++ w)` of the goal test begins with
`true`, and otherwise it returns the verdict `b` of the test of the step. -/
@[expose] def cvVerdict (rG : List Bool × List Bool → List Bool) (clk pb w₀ u v : List Bool)
    (b : Bool) : Bool :=
  (cvRest w₀ u v).isEmpty ||
    ((cvRest w₀ u v).tail.isEmpty &&
      decide (((rG (clk, delimit pb ++ (cvRest w₀ u v).headD [])).take 2) = [true])) ||
    (!(cvRest w₀ u v).tail.isEmpty && b)

/-- **The test of the step by replay.** At a word `w` followed by `w'`, the replay
`rF clk (delimit pb ++ delimit w ++ bw)` of the step agrees at position `j` with
`delimit w' ++ [true]`. Here `bw` is the parameter framed at the start of `u`. -/
@[expose] def replayTest (rF : List Bool × List Bool → List Bool) (clk pb w₀ u v : List Bool) :
    Bool :=
  decide ((((rF (clk, delimit pb ++ (delimit ((cvRest w₀ u v).headD []) ++ undelimit u))).drop
      (cvPos v)).take 1) =
    (((delimit ((cvRest w₀ u v).tail.headD []) ++ [true]).drop (cvPos v)).take 1))

/-- The claim read off the blocks at a word `w` followed by `w'`: the parameter, `w`, the position
`j` in unary and the bit at position `j` of `delimit w' ++ [true]`. -/
private def cvClaim (pb w₀ u v : List Bool) : List Bool :=
  delimit pb ++ (delimit ((cvRest w₀ u v).headD []) ++ (delimit (List.replicate (cvPos v) true) ++
    ((delimit ((cvRest w₀ u v).tail.headD []) ++ [true]).drop (cvPos v)).take 1))

/-- **The test of the step by refutation.** It passes positions past `2 |pb| + 2` and certificates
shorter than a quarter of `u`, and otherwise passes unless the replay `rB`, on `K` copies of
`u ++ pb` as clock, accepts the certificate for the claim. -/
private def refuteTest (rB : List Bool × List Bool → List Bool) (K : ℕ) (pb w₀ u v : List Bool) :
    Bool :=
  decide (((delimit pb ++ [true, true]).drop (cvPos v)).take 1 = []) ||
    !decide ((u.drop (List.replicate 4 (cvCert v)).flatten.length).take 1 = []) ||
    !decide ((rB ((List.replicate K (u ++ pb)).flatten,
      delimit (cvClaim pb w₀ u v) ++ cvCert v)).take 2 = [true])

/-- The test by refutation fails exactly at a position at most `2 |pb| + 2`, on a certificate at
least a quarter as long as `u`, which the replay accepts for the claim read off the blocks. -/
private theorem refuteTest_eq_false_iff {rB : List Bool × List Bool → List Bool} {K : ℕ}
    {pb w₀ u v : List Bool} :
    refuteTest rB K pb w₀ u v = false ↔
      cvPos v ≤ 2 * pb.length + 2 ∧ u.length ≤ 4 * (cvCert v).length ∧
        (rB ((List.replicate K (u ++ pb)).flatten,
          delimit (cvClaim pb w₀ u v) ++ cvCert v)).take 2 = [true] := by
  have h4 : (List.replicate 4 (cvCert v)).flatten.length = 4 * (cvCert v).length := by
    simp only [List.replicate, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_append]
    omega
  simp only [refuteTest, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
    decide_eq_true_eq, List.take_eq_nil_iff, List.drop_eq_nil_iff, h4, one_ne_zero, false_or,
    List.length_append, length_delimit, List.length_cons, List.length_nil, not_le, and_assoc]
  exact and_congr_left' (by omega)

/-- **The replay of a computed function.** A function of a clock and an input, computable in linear
time and space, writes on every clock a prefix of the encoded value of `f`, and all of it once the
clock is long enough. -/
theorem exists_replay {β γ : Type} {eβ : β ↪ List Bool} {eγ : γ ↪ List Bool} {f : β → γ}
    {T S : β → ℕ} (hf : ComputableInOWithOutput f eβ eγ T S) :
    ∃ (c : ℕ) (r : List Bool × List Bool → List Bool),
      ComputableInOWithOutput r (encProd encBits encBits) encBits
        (fun p => (encProd encBits encBits p).length)
        (fun p => (encProd encBits encBits p).length) ∧
      (∀ u x, r (u, eβ x) <+: eγ (f x)) ∧
      ∀ (u : List Bool) x, c * (T x + 1) ≤ u.length → r (u, eβ x) = eγ (f x) := by
  obtain ⟨c, ⟨k, State, hfin, M, hM⟩, -⟩ := hf
  refine ⟨c, fun p => (MultiTapePTM.ofDeterministic M).runClosedCoins p.1 p.2,
    (MultiTapePTM.computableInDegree_runClosedCoins (MultiTapePTM.ofDeterministic M)).inO_one,
    fun u x => ?_, fun u x hu => ?_⟩
  · simpa only [MultiTapePTM.runClosedCoins_ofDeterministic] using (hM x).output_runFrom_prefix _
  · simpa only [MultiTapePTM.runClosedCoins_ofDeterministic] using ((hM x).runFrom_of_le hu).2

/-- When `cvRest` is empty, `cvVerdict` accepts unconditionally. -/
theorem cvVerdict_nil {rG : List Bool × List Bool → List Bool} {clk pb w₀ u v : List Bool}
    {b : Bool} (h : cvRest w₀ u v = []) : cvVerdict rG clk pb w₀ u v b = true := by
  simp [cvVerdict, h]

/-- At the last guessed word, `cvVerdict` reduces to the goal replay check. -/
theorem cvVerdict_single {rG : List Bool × List Bool → List Bool}
    {clk pb w₀ u v w : List Bool} {b : Bool} (h : cvRest w₀ u v = [w]) :
    cvVerdict rG clk pb w₀ u v b = decide (((rG (clk, delimit pb ++ w)).take 2) = [true]) := by
  simp [cvVerdict, h]

/-- Before the last guessed word, `cvVerdict` returns the step test verdict `b`. -/
theorem cvVerdict_cons_cons {rG : List Bool × List Bool → List Bool}
    {clk pb w₀ u v w w' : List Bool} {r : List (List Bool)} {b : Bool}
    (h : cvRest w₀ u v = w :: w' :: r) : cvVerdict rG clk pb w₀ u v b = b := by
  simp [cvVerdict, h]

/-! ### The universal choices -/

/-- The universal block choosing the index `i`, the position `j` and the certificate `c`. -/
private def pickCert (i j : ℕ) (c : List Bool) : List Bool :=
  List.replicate i true ++ false :: (List.replicate j true ++ false :: c)

/-- The universal block choosing the index `i` and the position `j`, padded to length `L`. -/
def pick (i j L : ℕ) : List Bool := pickCert i j (List.replicate (L - (i + j + 2)) false)

private theorem length_pickCert (i j : ℕ) (c : List Bool) :
    (pickCert i j c).length = i + j + 2 + c.length := by
  simp [pickCert]
  omega

/-- When `i + j + 2 ≤ L`, the padded universal block `pick i j L` has length `L`. -/
theorem length_pick {i j L : ℕ} (h : i + j + 2 ≤ L) : (pick i j L).length = L := by
  rw [pick, length_pickCert, List.length_replicate]
  omega

private theorem leadingTrues_pickCert (i j : ℕ) (c : List Bool) :
    leadingTrues (pickCert i j c) = i :=
  leadingTrues_replicate_append _ _

/-- The first unary run of `pick i j L` has length `i`. -/
theorem leadingTrues_pick (i j L : ℕ) : leadingTrues (pick i j L) = i :=
  leadingTrues_pickCert _ _ _

private theorem drop_replicate_append (i : ℕ) (r : List Bool) :
    (List.replicate i true ++ false :: r).drop (i + 1) = r := by
  induction i with
  | zero => rfl
  | succ i ih => simpa [List.replicate_succ] using ih

private theorem cvPos_pickCert (i j : ℕ) (c : List Bool) : cvPos (pickCert i j c) = j := by
  rw [cvPos, leadingTrues_pickCert, pickCert, drop_replicate_append, leadingTrues_replicate_append]

/-- The second unary run (`cvPos`) of `pick i j L` has length `j`. -/
theorem cvPos_pick (i j L : ℕ) : cvPos (pick i j L) = j :=
  cvPos_pickCert _ _ _

private theorem cvCert_pickCert (i j : ℕ) (c : List Bool) : cvCert (pickCert i j c) = c := by
  rw [cvCert, cvPos_pickCert, leadingTrues_pickCert, pickCert, drop_replicate_append,
    drop_replicate_append]

/-! ### Lengths of guessed words -/

/-- The words framed in `E` before index `i` take at least one bit each, and the word at index `i`
twice its length. -/
theorem add_two_mul_length_le_of_drop_frames {E : List Bool} {i : ℕ} {w : List Bool}
    {r : List (List Bool)} (h : (frames E).drop i = w :: r) : i + 2 * w.length ≤ E.length := by
  induction i generalizing E with
  | zero =>
    have hE : E ≠ [] := by rintro rfl; simp at h
    rw [List.drop_zero, frames_of_ne_nil hE, List.cons.injEq] at h
    have := h.1 ▸ length_undelimit_add_dropDelimited_le E
    omega
  | succ i ih =>
    have hE : E ≠ [] := by rintro rfl; simp at h
    rw [frames_of_ne_nil hE, List.drop_succ_cons] at h
    have := ih h
    have := length_dropDelimited_lt hE
    omega

/-- At most as many words are framed in `E` as `E` has bits. -/
theorem length_frames_le (E : List Bool) : (frames E).length ≤ E.length := by
  fun_induction frames E with
  | case1 => simp -- []
  | case2 E hE ih => -- undelimit E :: frames (dropDelimited E)
    have := length_dropDelimited_lt hE
    rw [List.length_cons]
    omega

/-! ### The cost of the verifiers -/

/-- Input of a `Σ₂TIME` chain verifier: problem instance, existential block, and universal
block. -/
private structure VerifierInput (α : Type) where
  /-- Problem instance (or instance-and-parameter pair). -/
  input : α
  /-- Existential certificate word `u`. -/
  exist : List Bool
  /-- Universal certificate word `v`. -/
  univ : List Bool

section

variable {α : Type}

/-- Framing encoding of `VerifierInput α`: `enc input`, `exist`, and `univ` in field order,
matching `encProd enc (encProd encBits encBits)`. -/
private enc_structure eV (enc : α ↪ List Bool) : VerifierInput α where
  input : enc, exist : encBits, univ : encBits

end

section Cost

variable {α : Type} {enc : α ↪ List Bool}

/-- Linear time and space in the encoded input of the verifier. -/
private abbrev Lin (enc : α ↪ List Bool) {β : Type} (f : VerifierInput α → β)
    (e : β ↪ List Bool) : Prop :=
  ComputableInOWithOutput f (eV enc) e (fun x => (eV enc x).length) (fun x => (eV enc x).length)

private theorem lin_comp {β γ : Type} {eβ : β ↪ List Bool} {eγ : γ ↪ List Bool} {f : β → γ}
    {g : VerifierInput α → β}
    (hf : ComputableInOWithOutput f eβ eγ (fun b => (eβ b).length) (fun b => (eβ b).length))
    (hg : Lin enc g eβ) : Lin enc (fun x => f (g x)) eγ :=
  hf.comp_linear hg

private theorem lin_pair {β₁ β₂ γ : Type} {e₁ : β₁ ↪ List Bool} {e₂ : β₂ ↪ List Bool}
    {eγ : γ ↪ List Bool} {f : β₁ × β₂ → γ} {g₁ : VerifierInput α → β₁}
    {g₂ : VerifierInput α → β₂}
    (hf : ComputableInOWithOutput f (encProd e₁ e₂) eγ (fun b => (encProd e₁ e₂ b).length)
      (fun b => (encProd e₁ e₂ b).length))
    (h₁ : Lin enc g₁ e₁) (h₂ : Lin enc g₂ e₂) : Lin enc (fun x => f (g₁ x, g₂ x)) eγ :=
  hf.comp_linear ((h₁.prod h₂).mono 2 (fun _ => by omega) fun _ => by omega)

/-- Equality of two computed words of length at most two, in linear time. -/
private theorem lin_eq_short {g₁ g₂ : VerifierInput α → List Bool}
    (h₁ : Lin enc g₁ encBits) (h₂ : Lin enc g₂ encBits) (hl₁ : ∀ x, (g₁ x).length ≤ 2)
    (hl₂ : ∀ x, (g₂ x).length ≤ 2) : Lin enc (fun x => decide (g₁ x = g₂ x)) encBool := by
  refine (ComputableInOWithOutput.eq' h₁ h₂).mono 16 (fun x => ?_) fun x => ?_
  · simp only [encBits_apply]; nlinarith [hl₁ x, hl₂ x]
  · have := hl₁ x
    have := hl₂ x
    enc_len

/-- A constant number of copies of a computed word, in linear time. -/
private theorem lin_copies (K : ℕ) {g : VerifierInput α → List Bool}
    (hg : Lin enc g encBits) : Lin enc (fun x => (List.replicate K (g x)).flatten) encBits := by
  induction K with
  | zero => exact ComputableInOWithOutput.const []
  | succ K ih => exact (hg.bitsAppend' ih).mono 2 (fun _ => by omega) fun _ => by omega

/-- The bit at a computed position of a computed word, in linear time. -/
private theorem lin_bitAt {g : VerifierInput α → List Bool}
    {n : VerifierInput α → ℕ} (hg : Lin enc g encBits) (hn : Lin enc n encUnary) :
    Lin enc (fun x => ((g x).drop (n x)).take 1) encBits :=
  lin_pair ComputableInDegree.bitsTake.inO_one
    (lin_pair ComputableInDegree.bitsDrop.inO_one hg hn) (ComputableInOWithOutput.const 1)

private theorem lin_u : Lin enc (fun x => x.exist) encBits :=
  eV_exist_inO enc

private theorem lin_v : Lin enc (fun x => x.univ) encBits :=
  eV_univ_inO enc

private theorem lin_afterIndex :
    Lin enc (fun x => x.univ.drop (leadingTrues x.univ + 1)) encBits :=
  lin_pair (g₁ := fun x => x.univ) (g₂ := fun x => leadingTrues x.univ + 1)
    ComputableInDegree.bitsDrop.inO_one lin_v
    (lin_comp (g := fun x => leadingTrues x.univ) ComputableInOWithOutput.unarySucc'
      (lin_comp leadingTrues_inO lin_v))

private theorem lin_cvPos : Lin enc (fun x => cvPos x.univ) encUnary :=
  lin_comp (g := fun x => x.univ.drop (leadingTrues x.univ + 1)) leadingTrues_inO lin_afterIndex

private theorem lin_cvCert : Lin enc (fun x => cvCert x.univ) encBits :=
  lin_pair (g₁ := fun x => x.univ.drop (leadingTrues x.univ + 1)) (g₂ := fun x => cvPos x.univ + 1)
    ComputableInDegree.bitsDrop.inO_one lin_afterIndex
    (lin_comp (g := fun x => cvPos x.univ) ComputableInOWithOutput.unarySucc' lin_cvPos)

private theorem lin_cvRest (w₀ : List Bool) :
    Lin enc (fun x => cvRest w₀ x.exist x.univ) (encList encBits) := by
  have hws : Lin enc (fun x => w₀ :: frames (undelimit (dropDelimited x.exist)))
      (encList encBits) :=
    lin_pair (ComputableInOWithOutput.cons' (enc := encBits)) (ComputableInOWithOutput.const w₀)
      (lin_comp computableInDegree_frames.inO_one lin_u.dropDelimited'.undelimit')
  exact lin_pair (ComputableInDegree.dropUnary encBits).inO_one hws
    (lin_comp leadingTrues_inO lin_v)

private theorem lin_word (w₀ : List Bool) :
    Lin enc (fun x => (cvRest w₀ x.exist x.univ).headD []) encBits :=
  lin_comp (ComputableInOWithOutput.headD' (enc := encBits) []) (lin_cvRest w₀)

private theorem lin_tail (w₀ : List Bool) :
    Lin enc (fun x => (cvRest w₀ x.exist x.univ).tail) (encList encBits) :=
  lin_comp (ComputableInOWithOutput.tail' (enc := encBits)) (lin_cvRest w₀)

private theorem lin_framedNext (w₀ : List Bool) :
    Lin enc (fun x => delimit ((cvRest w₀ x.exist x.univ).tail.headD []) ++ [true]) encBits :=
  ((lin_comp (ComputableInOWithOutput.headD' (enc := encBits) [])
    (lin_tail w₀)).delimit'.bitsAppend'
    (ComputableInOWithOutput.const [true])).mono 2 (fun _ => by omega) fun _ => by omega

variable {Pb : α → List Bool}
  {rF rG rB : List Bool × List Bool → List Bool}

/-- A clock consisting of `K` copies of `u ++ enc x.input`, computable in linear time. -/
private theorem lin_clock (K : ℕ) :
    Lin enc (fun x => (List.replicate K (x.exist ++ enc x.input)).flatten) encBits :=
  lin_copies K ((lin_u.bitsAppend'
    ((eV_input_inO enc).of_enc_eq (encOut := encBits) fun _ => rfl)).mono 2
    (fun _ => by omega) fun _ => by omega)

/-- The frame of the verifiers is linear, given a linear replay `rG`, clock, parameter and step
test. -/
private theorem cvVerdict_inO (w₀ : List Bool) {clk : VerifierInput α → List Bool}
    {b : VerifierInput α → Bool}
    (hrG : ComputableInOWithOutput rG (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length) (fun p => (encProd encBits encBits p).length))
    (hclk : Lin enc clk encBits)
    (hPb :
      ComputableInOWithOutput Pb enc encBits (fun a => (enc a).length) (fun a => (enc a).length))
    (hb : Lin enc b encBool) :
    Lin enc (fun x => cvVerdict rG (clk x) (Pb x.input) w₀ x.exist x.univ (b x)) encBool := by
  have hpb : Lin enc (fun x => Pb x.input) encBits := lin_comp hPb (eV_input_inO enc)
  have he0 : Lin enc (fun x => (cvRest w₀ x.exist x.univ).isEmpty) encBool :=
    lin_comp (ComputableInDegree.listIsEmpty encBits).inO_one (lin_cvRest w₀)
  have he1 : Lin enc (fun x => (cvRest w₀ x.exist x.univ).tail.isEmpty) encBool :=
    lin_comp (ComputableInDegree.listIsEmpty encBits).inO_one (lin_tail w₀)
  -- the replay of the goal test
  have hinG : Lin enc (fun x => delimit (Pb x.input) ++ (cvRest w₀ x.exist x.univ).headD [])
      encBits :=
    (hpb.delimit'.bitsAppend' (lin_word w₀)).mono 2 (fun _ => by omega) fun _ => by omega
  have hg2 : Lin enc (fun x => (rG (clk x, delimit (Pb x.input) ++
      (cvRest w₀ x.exist x.univ).headD [])).take 2) encBits :=
    lin_pair ComputableInDegree.bitsTake.inO_one (lin_pair hrG hclk hinG)
      (ComputableInOWithOutput.const 2)
  have hgc :=
    lin_eq_short hg2 (ComputableInOWithOutput.const [true]) (fun _ => by simp) (fun _ => by simp)
  exact ((he0.or' (he1.and' hgc)).or' (he1.not'.and' hb)).mono 5 (fun _ => by omega)
    fun _ => by omega

/-- The test by replay is linear, given a linear replay, clock and parameter. -/
private theorem replayTest_inO (w₀ : List Bool) {clk : VerifierInput α → List Bool}
    (hrF : ComputableInOWithOutput rF (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length) (fun p => (encProd encBits encBits p).length))
    (hclk : Lin enc clk encBits)
    (hPb :
      ComputableInOWithOutput Pb enc encBits (fun a => (enc a).length) (fun a => (enc a).length)) :
    Lin enc (fun x => replayTest rF (clk x) (Pb x.input) w₀ x.exist x.univ) encBool := by
  have hpb : Lin enc (fun x => Pb x.input) encBits := lin_comp hPb (eV_input_inO enc)
  have hinF : Lin enc (fun x => delimit (Pb x.input) ++
      (delimit ((cvRest w₀ x.exist x.univ).headD []) ++ undelimit x.exist)) encBits :=
    (hpb.delimit'.bitsAppend' ((lin_word w₀).delimit'.bitsAppend' lin_u.undelimit')).mono 3
      (fun _ => by omega) fun _ => by omega
  have hlhs := lin_bitAt (lin_pair hrF hclk hinF) lin_cvPos
  have hrhs := lin_bitAt (lin_framedNext (enc := enc) w₀) lin_cvPos
  exact lin_eq_short hlhs hrhs (fun _ => by simp) (fun _ => by simp)

/-- The test by refutation is linear, given a linear replay and parameter. -/
private theorem refuteTest_inO (w₀ : List Bool) (K : ℕ)
    (hrB : ComputableInOWithOutput rB (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length) (fun p => (encProd encBits encBits p).length))
    (hPb :
      ComputableInOWithOutput Pb enc encBits (fun a => (enc a).length) (fun a => (enc a).length)) :
    Lin enc (fun x => refuteTest rB K (Pb x.input) w₀ x.exist x.univ) encBool := by
  have hpb : Lin enc (fun x => Pb x.input) encBits := lin_comp hPb (eV_input_inO enc)
  -- the position is past the framed words of the parameter's length
  have hlong : Lin enc (fun x => delimit (Pb x.input) ++ [true, true]) encBits :=
    (hpb.delimit'.bitsAppend' (ComputableInOWithOutput.const [true, true])).mono 2
      (fun _ => by omega) fun _ => by omega
  have hfar := lin_eq_short (lin_bitAt hlong lin_cvPos) (ComputableInOWithOutput.const [])
    (fun _ => (List.length_take_le _ _).trans (by omega)) (fun _ => by simp)
  -- the certificate is short
  have hfour : Lin enc (fun x => (List.replicate 4 (cvCert x.univ)).flatten) encBits :=
    lin_copies 4 lin_cvCert
  have hlong4 :=
    lin_eq_short (lin_bitAt lin_u hfour.bitsLengthUnary') (ComputableInOWithOutput.const [])
    (fun _ => (List.length_take_le _ _).trans (by omega)) (fun _ => by simp)
  -- the replay on the claim
  have hj : Lin enc (fun x => List.replicate (cvPos x.univ) true) encBits :=
    lin_cvPos.of_enc_eq fun _ => rfl
  have hclaim : Lin enc (fun x => cvClaim (Pb x.input) w₀ x.exist x.univ) encBits :=
    (hpb.delimit'.bitsAppend' ((lin_word w₀).delimit'.bitsAppend' (hj.delimit'.bitsAppend'
      (lin_bitAt (lin_framedNext w₀) lin_cvPos)))).mono 4 (fun _ => by omega) fun _ => by omega
  have hinput : Lin enc (fun x => delimit (cvClaim (Pb x.input) w₀ x.exist x.univ) ++ cvCert x.univ)
      encBits :=
    (hclaim.delimit'.bitsAppend' lin_cvCert).mono 2 (fun _ => by omega) fun _ => by omega
  have hclock : Lin enc (fun x => (List.replicate K (x.exist ++ Pb x.input)).flatten) encBits :=
    lin_copies K ((lin_u.bitsAppend' hpb).mono 2 (fun _ => by omega) fun _ => by omega)
  have hrun : Lin enc (fun x => (rB ((List.replicate K (x.exist ++ Pb x.input)).flatten,
      delimit (cvClaim (Pb x.input) w₀ x.exist x.univ) ++ cvCert x.univ)).take 2) encBits :=
    lin_pair ComputableInDegree.bitsTake.inO_one (lin_pair hrB hclock hinput)
      (ComputableInOWithOutput.const 2)
  have hacc :=
    lin_eq_short hrun (ComputableInOWithOutput.const [true]) (fun _ => by simp) (fun _ => by simp)
  exact ((hfar.or' hlong4.not').or' hacc.not').mono 5 (fun _ => by omega) fun _ => by omega

end Cost

/-- **Replay chain verdict in linear time** on framed `(delimit z ++ u, v)` pairs with a
linear-time parameter map `Pb` and clock `clk` depending on `v`. -/
theorem cvReplayVerdict_inO {rF rG : List Bool × List Bool → List Bool}
    {Pb clk : List Bool → List Bool} (w₀ : List Bool)
    (hPb : ComputableInOWithOutput Pb encBits encBits (fun z => z.length) (fun z => z.length))
    (hclk : ComputableInOWithOutput clk encBits encBits (fun v => v.length) (fun v => v.length))
    (hrF : ComputableInOWithOutput rF (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length) (fun p => (encProd encBits encBits p).length))
    (hrG : ComputableInOWithOutput rG (encProd encBits encBits) encBits
      (fun p => (encProd encBits encBits p).length) (fun p => (encProd encBits encBits p).length)) :
    ComputableInOWithOutput
      (fun p : List Bool × List Bool =>
        cvVerdict rG (clk p.2) (Pb (undelimit p.1)) w₀ (dropDelimited p.1) p.2
          (replayTest rF (clk p.2) (Pb (undelimit p.1)) w₀ (dropDelimited p.1) p.2))
      (encProd encBits encBits) encBool
      (fun p => (encProd encBits encBits p).length)
      (fun p => (encProd encBits encBits p).length) := by
  have hclkV : Lin encBits (fun x => clk x.univ) encBits := lin_comp hclk lin_v
  have hframe := cvVerdict_inO (enc := encBits) w₀ hrG hclkV hPb (replayTest_inO w₀ hrF hclkV hPb)
  have hz := ComputableInOWithOutput.fst encBits encBits
  have htoV := (eV_mk_inO encBits hz.undelimit' hz.dropDelimited'
    (ComputableInOWithOutput.snd encBits encBits)).mono
    (T' := fun p => (encProd encBits encBits p).length)
    (S' := fun p => (encProd encBits encBits p).length) 3
    (fun _ => by omega) (fun _ => by omega)
  exact hframe.comp_linear htoV

/-! ### Chains in `Σ₂TIME` -/

/-- The words of an honest chain from index `i` on. -/
theorem drop_map_range_eq_cons {β : Type} {f : ℕ → β} {m i : ℕ} {w : β} {r : List β}
    (h : ((List.range (m + 1)).map f).drop i = w :: r) :
    i < m + 1 ∧ w = f i ∧ r = ((List.range (m + 1)).map f).drop (i + 1) := by
  have hi : i < m + 1 := Nat.lt_of_not_ge fun hi =>
    nomatch h.symm.trans (List.drop_eq_nil_of_le (by simpa using hi))
  rw [List.drop_eq_getElem_cons (by simpa using hi), List.cons.injEq] at h
  exact ⟨hi, by simpa using h.1.symm, h.2.symm⟩

/-- A clock made of `c * (D + 1)` copies of `u ++ encInp` is long enough for any cost
`X ≤ D * (n + T) + D` once `T ≤ u.length` and `n + 1 ≤ encInp.length`. -/
private theorem mul_succ_le_clock {c D n T X : ℕ} {u encInp : List Bool}
    (hX : X ≤ D * (n + T) + D) (hT : T ≤ u.length) (hn : n + 1 ≤ encInp.length) :
    c * (X + 1) ≤ ((List.replicate (c * (D + 1)) (u ++ encInp)).flatten).length := by
  rw [List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul,
    List.length_append, Nat.mul_assoc]
  exact Nat.mul_le_mul_left c (by nlinarith)

/-- A threshold with a larger constant is a larger threshold. -/
private theorem threshold_mono {c d T : ℕ} (h : c ≤ d) : c * T + c ≤ d * T + d :=
  Nat.add_le_add (Nat.mul_le_mul_right _ h) h

variable {α : Type} {enc : α ↪ List Bool}

/-- Completeness of a chain verifier: along an honest chain, padding to any length `L` above the
threshold satisfies the frame verdict on every universal block `v` of length `L`. -/
private theorem chainTest_complete {π σ : Type} {eP : π ↪ List Bool} {eS : σ ↪ List Bool}
    {P : α → π} {s₀ : σ} {step : α → List Bool → σ → σ} {goal : π × σ → Bool}
    {Tg : π × σ → ℕ} {rG : List Bool × List Bool → List Bool} {cG D : ℕ}
    {test : VerifierInput (α × List Bool) → Bool}
    (heqG : ∀ clk x, cG * (Tg x + 1) ≤ clk.length → rG (clk, encProd eP eS x) = encBool (goal x))
    {a : α} {tVal L : ℕ} (hL : (2 * D + 10) * tVal + (2 * D + 10) ≤ L)
    {bw : List Bool} {m : ℕ} (hgoalm : goal (P a, (step a bw)^[m] s₀) = true)
    (hTg : Tg (P a, (step a bw)^[m] s₀) ≤ D * ((enc a).length + tVal) + D)
    (hpre : (encProd encBits (encList eS) (bw, (List.range m).map
      fun i => (step a bw)^[i + 1] s₀)).length ≤ D * tVal + D)
    (htst : ∀ u v : List Bool, D * tVal + D ≤ u.length → v.length = u.length →
      undelimit u = bw → leadingTrues v < m →
      (∃ r, cvRest (eS s₀) u v = eS ((step a bw)^[leadingTrues v] s₀) ::
        eS ((step a bw)^[leadingTrues v + 1] s₀) :: r) →
      test ⟨(a, eP (P a)), u, v⟩ = true) :
    ∃ u : List Bool, u.length = L ∧ ∀ v : List Bool, v.length = L →
      cvVerdict rG
        ((List.replicate (cG * (D + 1)) (u ++ encProd enc encBits (a, eP (P a)))).flatten)
        (eP (P a)) (eS s₀) u v (test ⟨(a, eP (P a)), u, v⟩) = true := by
  have hLD : D * tVal + D ≤ L := by nlinarith
  have hL2 : 2 * (D * tVal + D + 1) ≤ L := by nlinarith
  set f := step a bw
  set l := (List.range m).map fun i => f^[i + 1] s₀ with hl
  simp only [length_encProd, encBits_apply] at hpre
  set u := delimit bw ++ (delimit (encList eS l) ++
    List.replicate (L - (2 * bw.length + 2 * (encList eS l).length + 2)) false) with hu_def
  have hlen : u.length = L := by enc_len [hu_def]
  have hu₁ : undelimit u = bw := undelimit_delimit_append _ _
  have hws : eS s₀ :: frames (undelimit (dropDelimited u)) =
      (List.range (m + 1)).map fun i => eS (f^[i] s₀) := by
    rw [hu_def, dropDelimited_delimit_append, undelimit_delimit_append, frames_encList, hl,
      List.map_map, List.range_succ_eq_map, List.map_cons, List.map_map]
    rfl
  refine ⟨u, hlen, fun v hv => ?_⟩
  rcases hR : cvRest (eS s₀) u v with _ | ⟨w, rest⟩
  · exact cvVerdict_nil hR
  obtain ⟨hi, hw, hr⟩ := drop_map_range_eq_cons (by rwa [cvRest, hws] at hR)
  rcases rest with _ | ⟨w', r⟩
  · have him : leadingTrues v = m := by
      by_contra hne
      exact nomatch hr.trans (List.drop_eq_getElem_cons (by simp; omega))
    have hg := heqG
      ((List.replicate (cG * (D + 1)) (u ++ encProd enc encBits (a, eP (P a)))).flatten)
      (P a, f^[m] s₀) (mul_succ_le_clock hTg (hlen ▸ (by nlinarith : tVal ≤ L)) (by enc_len))
    rw [cvVerdict_single hR, hw, him]
    exact show decide ((rG (_, encProd eP eS (P a, f^[m] s₀))).take 2 = [true]) = true by
      rw [hg, hgoalm]
      rfl
  · obtain ⟨hi', hw', -⟩ := drop_map_range_eq_cons hr.symm
    rw [cvVerdict_cons_cons hR]
    exact htst u v (hlen ▸ hLD) (hv.trans hlen.symm) hu₁ (by omega) ⟨r, by rw [hR, hw, hw']⟩

/-- Soundness of a chain verifier: if an existential block `u` of length `L` passes the verdict on
every universal block `v` of length `L`, then its framed entries are the honest iterates and the
final iterate satisfies `goal`. -/
private theorem chainTest_sound {π σ : Type} {eP : π ↪ List Bool} {eS : σ ↪ List Bool}
    {A : Set α} {P : α → π} {s₀ : σ} {step : α → List Bool → σ → σ} {goal : π × σ → Bool}
    {rG : List Bool × List Bool → List Bool} {c₀ : ℕ} {clk : List Bool}
    {test : VerifierInput (α × List Bool) → Bool}
    (hpreG : ∀ clk x, rG (clk, encProd eP eS x) <+: encBool (goal x))
    (hsound : ∀ a bw m, goal (P a, (step a bw)^[m] s₀) = true → a ∈ A)
    {a : α} {tVal L : ℕ} (h10 : 10 ≤ L) (hL₀ : c₀ * tVal + c₀ ≤ L)
    (hstep : ∀ u : List Bool, c₀ * tVal + c₀ ≤ u.length →
      ∀ (k : ℕ) (w' : List Bool) (r : List (List Bool)),
      (eS s₀ :: frames (undelimit (dropDelimited u))).drop k =
        eS ((step a (undelimit u))^[k] s₀) :: w' :: r →
      2 * k + 4 * w'.length ≤ u.length →
      (∀ v : List Bool, v.length = u.length → leadingTrues v = k →
        test ⟨(a, eP (P a)), u, v⟩ = true) →
      w' = eS ((step a (undelimit u))^[k + 1] s₀))
    {u : List Bool} (hu : u.length = L)
    (hV : ∀ v : List Bool, v.length = L →
      cvVerdict rG clk (eP (P a)) (eS s₀) u v (test ⟨(a, eP (P a)), u, v⟩) = true) :
    a ∈ A := by
  set bw := undelimit u
  set E := undelimit (dropDelimited u)
  set f := step a bw
  have hEL : 2 * E.length ≤ L := by
    have := length_undelimit_add_dropDelimited_le (dropDelimited u)
    have := length_dropDelimited_le u
    dsimp only [E]
    omega
  have hchain : ∀ k ≤ (frames E).length,
      (eS s₀ :: frames E).drop k = eS (f^[k] s₀) :: (frames E).drop k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨w', r, hwr⟩ : ∃ w' r, (frames E).drop k = w' :: r :=
        ⟨_, _, List.drop_eq_getElem_cons (by omega)⟩
      have ihk := hwr ▸ ih (by omega)
      have hbound := add_two_mul_length_le_of_drop_frames hwr
      have hw' : w' = eS (f^[k + 1] s₀) :=
        hstep u (hu.symm ▸ hL₀) k w' r ihk (by omega) fun v hv hk => by
          have h := hV v (hv.trans hu)
          rwa [cvVerdict_cons_cons (by rwa [cvRest, hk] : cvRest (eS s₀) u v = _)] at h
      rw [← List.tail_drop, ihk, List.tail_cons, hw', ← List.tail_drop, hwr, List.tail_cons]
  set m := (frames E).length
  have hR : cvRest (eS s₀) u (pick m 0 L) = [eS (f^[m] s₀)] := by
    rw [cvRest, pick, leadingTrues_pickCert, hchain m le_rfl, List.drop_length]
  have hlast := hV (pick m 0 L) (length_pick (by have := length_frames_le E; omega))
  simp only [cvVerdict_single hR, decide_eq_true_iff] at hlast
  have hpre : rG (clk, delimit (eP (P a)) ++ eS (f^[m] s₀)) <+: [goal (P a, f^[m] s₀)] :=
    hpreG clk (P a, f^[m] s₀)
  rw [List.take_of_length_le (hpre.length_le.trans (by simp))] at hlast
  obtain ⟨r, hr⟩ := hlast ▸ hpre
  exact hsound a bw m (List.cons.inj hr).1.symm

/-- **The common part of the chain theorems**, with a per-instance threshold `t : α → ℕ`, returning
a linear-time verifier `V` on `encCertTriple enc` directly. -/
private theorem exists_chainTest_verifier {π σ : Type} {eP : π ↪ List Bool}
    {eS : σ ↪ List Bool} {A : Set α} {t : α → ℕ} {P : α → π} {s₀ : σ}
    {step : α → List Bool → σ → σ} {goal : π × σ → Bool} {Tg Sg : π × σ → ℕ} {TP SP : α → ℕ}
    {test : VerifierInput (α × List Bool) → Bool}
    (hP : ComputableInOWithOutput P enc eP TP SP)
    (hPcost : ∃ K, ∀ a, TP a ≤ K * ((enc a).length + t a) + K ∧
      (eP (P a)).length ≤ K * ((enc a).length + t a) + K)
    (hgoal : ComputableInOWithOutput goal (encProd eP eS) encBool Tg Sg)
    (htest : Lin (encProd enc encBits) test encBool)
    (hsound : ∀ a bw m, goal (P a, (step a bw)^[m] s₀) = true → a ∈ A)
    (hstep : ∃ c, ∀ a (u : List Bool), c * t a + c ≤ u.length →
      ∀ (k : ℕ) (w' : List Bool) (r : List (List Bool)),
      (eS s₀ :: frames (undelimit (dropDelimited u))).drop k =
        eS ((step a (undelimit u))^[k] s₀) :: w' :: r →
      2 * k + 4 * w'.length ≤ u.length →
      (∀ v : List Bool, v.length = u.length → leadingTrues v = k →
        test ⟨(a, eP (P a)), u, v⟩ = true) →
      w' = eS ((step a (undelimit u))^[k + 1] s₀))
    (hcomplete : ∃ D, ∀ a ∈ A, ∃ bw m, goal (P a, (step a bw)^[m] s₀) = true ∧
      Tg (P a, (step a bw)^[m] s₀) ≤ D * ((enc a).length + t a) + D ∧
      (encProd encBits (encList eS) (bw, (List.range m).map
        fun i => (step a bw)^[i + 1] s₀)).length ≤ D * t a + D ∧
      ∀ u v : List Bool, D * t a + D ≤ u.length → v.length = u.length →
        undelimit u = bw → leadingTrues v < m →
        (∃ r, cvRest (eS s₀) u v = eS ((step a bw)^[leadingTrues v] s₀) ::
          eS ((step a bw)^[leadingTrues v + 1] s₀) :: r) →
        test ⟨(a, eP (P a)), u, v⟩ = true) :
    ∃ (V : α × (List Bool × List Bool) → Bool) (c : ℕ),
      ComputableInOWithOutput V (encCertTriple enc) encBool
        (fun x => (encCertTriple enc x).length)
        (fun x => (encCertTriple enc x).length) ∧
      ∀ a L, c * t a + c ≤ L →
        (a ∈ A ↔ ∃ u : List Bool, u.length = L ∧
          ∀ v : List Bool, v.length = L → V (a, (u, v)) = true) := by
  obtain ⟨K, hK⟩ := hPcost
  obtain ⟨c₀, hstep⟩ := hstep
  obtain ⟨D, hcomplete⟩ := hcomplete
  obtain ⟨cG, rG, hrG, hpreG, heqG⟩ := exists_replay hgoal
  have hframe := cvVerdict_inO (enc := encProd enc encBits) (eS s₀) hrG
    (lin_clock (cG * (D + 1))) (Pb := Prod.snd) (ComputableInOWithOutput.snd enc encBits) htest
  have hpb :=
    (hP.comp' (ComputableInOWithOutput.fst enc (encProd encBits encBits))).of_enc_eq fun _ => rfl
  have hinput := eV_mk_inO (encProd enc encBits) ((ComputableInOWithOutput.fst enc _).prod hpb)
    ((ComputableInOWithOutput.fst encBits encBits).comp_linear (ComputableInOWithOutput.snd enc _))
    ((ComputableInOWithOutput.snd encBits encBits).comp_linear (ComputableInOWithOutput.snd enc _))
  obtain ⟨g, hg, hgV⟩ := (hframe.comp' hinput).exists_linear_eq_of_time_le (3 * K + 8)
  refine ⟨g, 2 * D + 10 + c₀, hg, fun a L hL => ?_⟩
  have hT (u v : List Bool) (hu : u.length = L) (hv : v.length = L) :
      g (a, (u, v)) = cvVerdict rG
        ((List.replicate (cG * (D + 1)) (u ++ encProd enc encBits (a, eP (P a)))).flatten)
        (eP (P a)) (eS s₀) u v (test ⟨(a, eP (P a)), u, v⟩) := by
    refine hgV (a, (u, v)) ?_
    obtain ⟨hTP, hPlen⟩ := hK a
    have ht : t a ≤ L := by nlinarith
    have hKX := Nat.mul_le_mul_left K (by enc_len :
      (enc a).length + t a ≤ (encProd enc (encProd encBits encBits) (a, (u, v))).length)
    rw [Nat.add_mul, Nat.mul_assoc]
    enc_len [eV_apply, Function.comp_apply, Function.Embedding.toFun_eq_coe] at hKX ⊢
  refine ⟨fun ha => ?_, fun ⟨u, hu, hV⟩ => ?_⟩
  · obtain ⟨bw, m, hgoalm, hTg, hpre, htst⟩ := hcomplete a ha
    obtain ⟨u, hu, hV⟩ := chainTest_complete heqG ((threshold_mono (by omega)).trans hL)
      hgoalm hTg hpre htst
    exact ⟨u, hu, fun v hv => (hT u v hu hv).trans (hV v hv)⟩
  · exact chainTest_sound hpreG hsound (by omega) ((threshold_mono (by omega)).trans hL)
      (hstep a) hu fun v hv => (hT u v hu hv).symm.trans (hV v hv)

/-- Specialization of `exists_chainTest_verifier` to a length-indexed `Σ₂TIME` bound. -/
private theorem mem_SigmaTwoTIME_of_chainTest {π σ : Type} {eP : π ↪ List Bool}
    {eS : σ ↪ List Bool} {A : Set α} {t : ℕ → ℕ} {P : α → π} {s₀ : σ}
    {step : α → List Bool → σ → σ} {goal : π × σ → Bool} {Tg Sg : π × σ → ℕ} {TP SP : α → ℕ}
    {test : VerifierInput (α × List Bool) → Bool}
    (hP : ComputableInOWithOutput P enc eP TP SP)
    (hPcost : ∃ K, ∀ a, TP a ≤ K * ((enc a).length + t (enc a).length) + K ∧
      (eP (P a)).length ≤ K * ((enc a).length + t (enc a).length) + K)
    (hgoal : ComputableInOWithOutput goal (encProd eP eS) encBool Tg Sg)
    (htest : Lin (encProd enc encBits) test encBool)
    (hsound : ∀ a bw m, goal (P a, (step a bw)^[m] s₀) = true → a ∈ A)
    (hstep : ∃ c, ∀ a (u : List Bool), c * t (enc a).length + c ≤ u.length →
      ∀ (k : ℕ) (w' : List Bool) (r : List (List Bool)),
      (eS s₀ :: frames (undelimit (dropDelimited u))).drop k =
        eS ((step a (undelimit u))^[k] s₀) :: w' :: r →
      2 * k + 4 * w'.length ≤ u.length →
      (∀ v : List Bool, v.length = u.length → leadingTrues v = k →
        test ⟨(a, eP (P a)), u, v⟩ = true) →
      w' = eS ((step a (undelimit u))^[k + 1] s₀))
    (hcomplete : ∃ D, ∀ a ∈ A, ∃ bw m, goal (P a, (step a bw)^[m] s₀) = true ∧
      Tg (P a, (step a bw)^[m] s₀) ≤ D * ((enc a).length + t (enc a).length) + D ∧
      (encProd encBits (encList eS) (bw, (List.range m).map
        fun i => (step a bw)^[i + 1] s₀)).length ≤ D * t (enc a).length + D ∧
      ∀ u v : List Bool, D * t (enc a).length + D ≤ u.length → v.length = u.length →
        undelimit u = bw → leadingTrues v < m →
        (∃ r, cvRest (eS s₀) u v = eS ((step a bw)^[leadingTrues v] s₀) ::
          eS ((step a bw)^[leadingTrues v + 1] s₀) :: r) →
        test ⟨(a, eP (P a)), u, v⟩ = true) :
    A ∈ SigmaTwoTIME enc t :=
  mem_SigmaTwoTIME_iff.mpr <|
    exists_chainTest_verifier (t := fun a => t (enc a).length) hP hPcost hgoal htest hsound hstep
      hcomplete

/-- **Per-instance linear-time `Σ₂` verifier for a chain of iterates.** Generalizes
`Cslib.Complexity.mem_SigmaTwoTIME_of_chain` from length-indexed bounds `t (enc a).length` to an
arbitrary per-instance threshold `t : α → ℕ`, so clients whose time clock depends on a coordinate
of `a` (such as advice-bounded machines) can apply the same chain verification directly. -/
theorem exists_chain_verifier {π σ : Type} {eP : π ↪ List Bool} {eS : σ ↪ List Bool}
    {A : Set α} {t : α → ℕ} {P : α → π} {s₀ : σ} {next : π × (σ × List Bool) → σ}
    {goal : π × σ → Bool} {Tn Sn : π × (σ × List Bool) → ℕ} {Tg Sg : π × σ → ℕ}
    (hP : ComputableInOWithOutput P enc eP (fun a => (enc a).length) (fun a => (enc a).length))
    (hnext : ComputableInOWithOutput (fun x => (next x, true)) (encProd eP (encProd eS encBits))
      (encProd eS encBool) Tn Sn)
    (hgoal : ComputableInOWithOutput goal (encProd eP eS) encBool Tg Sg)
    (hsound : ∀ a bw m, goal (P a, (fun s => next (P a, (s, bw)))^[m] s₀) = true → a ∈ A)
    (hcomplete : ∃ D, ∀ a ∈ A, ∃ bw m,
      goal (P a, (fun s => next (P a, (s, bw)))^[m] s₀) = true ∧
      (∀ i < m, Tn (P a, ((fun s => next (P a, (s, bw)))^[i] s₀, bw)) ≤
        D * ((enc a).length + t a) + D) ∧
      Tg (P a, (fun s => next (P a, (s, bw)))^[m] s₀) ≤ D * ((enc a).length + t a) + D ∧
      (encProd encBits (encList eS) (bw, (List.range m).map
        fun i => (fun s => next (P a, (s, bw)))^[i + 1] s₀)).length ≤ D * t a + D) :
    ∃ (V : α × (List Bool × List Bool) → Bool) (c : ℕ),
      ComputableInOWithOutput V (encCertTriple enc) encBool
        (fun x => (encCertTriple enc x).length)
        (fun x => (encCertTriple enc x).length) ∧
      ∀ a L, c * t a + c ≤ L →
        (a ∈ A ↔ ∃ u : List Bool, u.length = L ∧
          ∀ v : List Bool, v.length = L → V (a, (u, v)) = true) := by
  obtain ⟨D, hcomplete⟩ := hcomplete
  obtain ⟨cF, rF, hrF, hpreF, heqF⟩ := exists_replay hnext
  obtain ⟨cP, hcP⟩ := hP.length_le
  let clkF (x : VerifierInput (α × List Bool)) : List Bool :=
    (List.replicate (cF * (D + 1)) (x.exist ++ encProd enc encBits x.input)).flatten
  refine exists_chainTest_verifier (t := t) (step := fun a bw s => next (P a, (s, bw)))
    (test := fun x => replayTest rF (clkF x) x.input.2 (eS s₀) x.exist x.univ) hP
    ⟨cP + 1, fun a => ?_⟩ hgoal
    (replayTest_inO (enc := encProd enc encBits) (eS s₀) hrF (lin_clock (cF * (D + 1)))
      (Pb := Prod.snd) (ComputableInOWithOutput.snd enc encBits))
    hsound ⟨10, fun a u hu k w' r hk hshort hall => ?_⟩ ⟨D + 1, fun a ha => ?_⟩
  · have hX : (enc a).length ≤ (enc a).length + t a := Nat.le_add_right _ _
    have h1 := Nat.mul_le_mul_left (cP + 1) hX
    have h2 : (enc a).length ≤ (cP + 1) * (enc a).length :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have h3 : (eP (P a)).length ≤ cP * ((enc a).length + 1) := hcP a
    have h4 : cP * ((enc a).length + 1) ≤ (cP + 1) * (enc a).length + (cP + 1) := by
      rw [Nat.mul_add_one]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.le_succ _)
    exact ⟨by omega, by omega⟩
  · set f := fun s => next (P a, (s, undelimit u)) with hf
    set clk := (List.replicate (cF * (D + 1)) (u ++ encProd enc encBits (a, eP (P a)))).flatten
    have hpos : ∀ j ≤ (delimit w' ++ [true]).length,
        ((rF (clk, delimit (eP (P a)) ++ (delimit (eS (f^[k] s₀)) ++ undelimit u))).drop j).take 1 =
          ((delimit w' ++ [true]).drop j).take 1 := by
      intro j hj
      have hfit : k + j + 2 ≤ u.length := by enc_len at hj ⊢
      have hR : cvRest (eS s₀) u (pick k j u.length) = eS (f^[k] s₀) :: w' :: r := by
        rwa [cvRest, pick, leadingTrues_pickCert]
      have h := hall (pick k j u.length) (length_pick hfit) (leadingTrues_pickCert _ _ _)
      simp only [replayTest, clkF, hR, List.headD_cons, List.tail_cons, decide_eq_true_iff] at h
      simpa only [pick, cvPos_pickCert] using h
    have hpre := hpreF clk (P a, (f^[k] s₀, undelimit u))
    simp only [encProd_apply, encBits_apply, encBool_apply, eq_of_forall_take_drop hpos] at hpre
    exact (eq_of_delimit_prefix hpre).trans
      (congrArg eS (Function.iterate_succ_apply' f k s₀).symm)
  · obtain ⟨bw, m, hgoalm, hTn, hTg, hpre⟩ := hcomplete a ha
    refine ⟨bw, m, hgoalm, hTg.trans (threshold_mono (Nat.le_succ D)),
      hpre.trans (threshold_mono (Nat.le_succ D)), fun u v hu _ hbw hi ⟨r, hR⟩ => ?_⟩
    dsimp only at hR ⊢
    set f := fun s => next (P a, (s, bw)) with hf
    have hx := heqF (clkF ⟨(a, eP (P a)), u, v⟩) (P a, (f^[leadingTrues v] s₀, bw))
      (mul_succ_le_clock (hTn _ hi) (by nlinarith) (by enc_len))
    simp only [encProd_apply, encBits_apply, encBool_apply] at hx
    have hnext : f^[leadingTrues v + 1] s₀ = next (P a, (f^[leadingTrues v] s₀, bw)) :=
      Function.iterate_succ_apply' f _ s₀
    simp only [replayTest, hR, List.headD_cons, List.tail_cons, hbw, hx, hnext, decide_true]

/-- **Chains of iterates are in `Σ₂TIME`.** Let `next` be computable within time `Tn` and `goal`
within time `Tg`, on encoded triples `(p, s, bw)` and pairs `(p, s)`, and let `P` be linear. If
`a ∈ A` exactly when, for some parameter `bw` and some `m`, the `m`-th iterate `s_m` of
`s ↦ next (P a, s, bw)` from `s₀` satisfies `goal (P a, s_m)`, and for `a ∈ A` such a chain exists
whose steps and goal test cost `O(n + t n)` while its encoded iterates `s₁, …, s_m` (with `bw`)
have length `O(t n)`, then `A` is in `Σ₂TIME(t)`. Soundness needs no cost bound: dishonest
certificates are rejected however long the honest computation would be. -/
theorem mem_SigmaTwoTIME_of_chain {π σ : Type} {eP : π ↪ List Bool} {eS : σ ↪ List Bool}
    {A : Set α} {t : ℕ → ℕ} {P : α → π} {s₀ : σ} {next : π × (σ × List Bool) → σ}
    {goal : π × σ → Bool} {Tn Sn : π × (σ × List Bool) → ℕ} {Tg Sg : π × σ → ℕ}
    (hP : ComputableInOWithOutput P enc eP (fun a => (enc a).length) (fun a => (enc a).length))
    (hnext : ComputableInOWithOutput (fun x => (next x, true)) (encProd eP (encProd eS encBits))
      (encProd eS encBool) Tn Sn)
    (hgoal : ComputableInOWithOutput goal (encProd eP eS) encBool Tg Sg)
    (hsound : ∀ a bw m, goal (P a, (fun s => next (P a, (s, bw)))^[m] s₀) = true → a ∈ A)
    (hcomplete : ∃ D, ∀ a ∈ A, ∃ bw m,
      goal (P a, (fun s => next (P a, (s, bw)))^[m] s₀) = true ∧
      (∀ i < m, Tn (P a, ((fun s => next (P a, (s, bw)))^[i] s₀, bw)) ≤
        D * ((enc a).length + t (enc a).length) + D) ∧
      Tg (P a, (fun s => next (P a, (s, bw)))^[m] s₀) ≤
        D * ((enc a).length + t (enc a).length) + D ∧
      (encProd encBits (encList eS) (bw, (List.range m).map
        fun i => (fun s => next (P a, (s, bw)))^[i + 1] s₀)).length ≤
        D * t (enc a).length + D) :
    A ∈ SigmaTwoTIME enc t :=
  mem_SigmaTwoTIME_iff.mpr <|
    exists_chain_verifier (t := fun a => t (enc a).length) hP hnext hgoal hsound hcomplete

/-- **Chains of iterates whose step is refutable in nondeterministic time are in `Σ₂TIME`.** Let
`goal` be computable within time `Tg` on encoded pairs `(p, s)`, let `P` be computable within time
`TP a = O(n + t n)`, and let the wrong claims about a step of `next` (`ChainClaim.IsWrong`) form a
problem in `NTIME τ`. Suppose every iterate of `s ↦ next (P a, s)` from `s₀` has an encoding no
longer than that of `P a`, and that `a ∈ A` exactly when some iterate `s_m` satisfies
`goal (P a, s_m)`, where for `a ∈ A` such an `m` exists whose goal test costs `O(n + t n)` and
whose encoded iterates `s₁, …, s_m` have length `O(t n)`. Suppose moreover that the encoding `pb`
of `P a` is `O(t n)` long, and that `τ` of the length of the code of a claim is `O(t n)` for every
claim about an iterate whose position is at most `2 |pb| + 2` and whose `bit` has length at most
one. Then `A` is in `Σ₂TIME(t)`. The step itself need not be computable at all within the time of
the verifier. -/
theorem mem_SigmaTwoTIME_of_chain_of_mem_NTIME {π σ : Type} {eP : π ↪ List Bool}
    {eS : σ ↪ List Bool} {A : Set α} {t τ : ℕ → ℕ} {P : α → π} {s₀ : σ} {next : π × σ → σ}
    {goal : π × σ → Bool} {Tg Sg : π × σ → ℕ} {TP SP : α → ℕ}
    (hP : ComputableInOWithOutput P enc eP TP SP)
    (hwrong : {x : ChainClaim π σ | x.IsWrong eS next} ∈ NTIME (encChainClaim eP eS) τ)
    (hgoal : ComputableInOWithOutput goal (encProd eP eS) encBool Tg Sg)
    (hshort : ∀ a i, (eS ((fun s => next (P a, s))^[i] s₀)).length ≤ (eP (P a)).length)
    (hsound : ∀ a m, goal (P a, (fun s => next (P a, s))^[m] s₀) = true → a ∈ A)
    (hcomplete : ∃ D, (∀ a, TP a ≤ D * ((enc a).length + t (enc a).length) + D) ∧
      (∀ a, (eP (P a)).length ≤ D * t (enc a).length + D) ∧
      (∀ a i j c, j ≤ 2 * (eP (P a)).length + 2 → c.length ≤ 1 →
        τ (encChainClaim eP eS ⟨P a, (fun s => next (P a, s))^[i] s₀, j, c⟩).length ≤
          D * t (enc a).length + D) ∧
      ∀ a ∈ A, ∃ m, goal (P a, (fun s => next (P a, s))^[m] s₀) = true ∧
        Tg (P a, (fun s => next (P a, s))^[m] s₀) ≤ D * ((enc a).length + t (enc a).length) + D ∧
        (encList eS ((List.range m).map fun i => (fun s => next (P a, s))^[i + 1] s₀)).length ≤
          D * t (enc a).length + D) :
    A ∈ SigmaTwoTIME enc t := by
  obtain ⟨D, hTP, hpar, hτ, hcomplete⟩ := hcomplete
  obtain ⟨V, cv, hV, hmem⟩ := exists_verifier_of_mem_NTIME hwrong
  obtain ⟨cB, rB, hrB, hpreB, heqB⟩ := exists_replay hV
  set eX := encChainClaim eP eS with heX
  -- the threshold: long enough for the parameter and for a certificate in a quarter of a block
  set C := 8 * D + 24 + 4 * (cv * (D + 1)) with hC
  have hthreshold {T L : ℕ} (h : C * T + C ≤ L) :
      8 * (D * T + D) + 24 ≤ L ∧ 4 * (cv * (D * T + D) + cv) ≤ L := by
    rw [hC] at h
    constructor <;> nlinarith only [h, Nat.zero_le (D * T), Nat.zero_le (cv * T),
      Nat.zero_le (cv * D * T), Nat.zero_le (cv * D), Nat.zero_le cv, Nat.zero_le T]
  -- the word of the claim read off the blocks is the code of a claim
  have hread {p : π} {s : σ} {w' u v : List Bool} {r : List (List Bool)}
      (hR : cvRest (eS s₀) u v = eS s :: w' :: r) : cvClaim (eP p) (eS s₀) u v =
        eX ⟨p, s, cvPos v, ((delimit w' ++ [true]).drop (cvPos v)).take 1⟩ := by
    simp [cvClaim, hR, heX, encChainClaim_apply, encProd_apply, encUnary_apply]
  refine mem_SigmaTwoTIME_of_chainTest (step := fun a _ s => next (P a, s))
    (test := fun x => refuteTest rB (16 * cB) x.input.2 (eS s₀) x.exist x.univ) hP
    ⟨D, fun a => ⟨hTP a, (hpar a).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _)⟩⟩ hgoal
    (refuteTest_inO (enc := encProd enc encBits) (eS s₀) (16 * cB) hrB (Pb := Prod.snd)
      (ComputableInOWithOutput.snd enc encBits))
    (fun a _ m => hsound a m) ⟨C, fun a u hu k w' r hk hk' hall => ?_⟩ ⟨C + D + 2, fun a ha => ?_⟩
  · -- a wrong bit of `w'` has a certificate that the test rejects
    obtain ⟨h8, h4⟩ := hthreshold hu
    set f := fun s => next (P a, s) with hf
    have hpblen : (eP (P a)).length ≤ D * t (enc a).length + D := hpar a
    have hsucc : f^[k + 1] s₀ = next (P a, f^[k] s₀) := Function.iterate_succ_apply' f k s₀
    have hnextlen : (eS (next (P a, f^[k] s₀))).length ≤ (eP (P a)).length :=
      hsucc ▸ hshort a (k + 1)
    have hbits : ∀ j ≤ (delimit (eS (next (P a, f^[k] s₀))) ++ [true]).length,
        ((delimit w' ++ [true]).drop j).take 1 =
          ((delimit (eS (next (P a, f^[k] s₀))) ++ [true]).drop j).take 1 := by
      intro j hj
      simp only [List.length_append, length_delimit, List.length_singleton] at hj
      by_contra hne
      set c := ((delimit w' ++ [true]).drop j).take 1 with hc
      have hcl : c.length ≤ 1 := List.length_take_le _ _
      set x : ChainClaim π σ := ⟨P a, f^[k] s₀, j, c⟩ with hx
      have hcert : cv * τ (eX x).length + cv ≤ u.length - (k + j + 2) := by
        have := Nat.mul_le_mul_left cv (hτ a k j c (by omega) hcl)
        change cv * τ (eX x).length ≤ cv * (D * t (enc a).length + D) at this
        omega
      obtain ⟨y, hy, hVy⟩ :=
        (hmem x _ hcert).mp (ChainClaim.isWrong_iff.mpr fun h => hne h.symm)
      have htest := hall (pickCert k j y) (by rw [length_pickCert]; omega)
        (leadingTrues_pickCert _ _ _)
      have hR : cvRest (eS s₀) u (pickCert k j y) = eS (f^[k] s₀) :: w' :: r := by
        rwa [cvRest, leadingTrues_pickCert]
      have hxlen : (eX x).length ≤ 8 * (eP (P a)).length + 13 := by
        have h1 : (eS (f^[k] s₀)).length ≤ (eP (P a)).length := hshort a k
        rw [heX, length_encChainClaim]
        dsimp only [x]
        omega
      have hrun : rB ((List.replicate (16 * cB) (u ++ eP (P a))).flatten, delimit (eX x) ++ y) =
          [true] := by
        have h := heqB ((List.replicate (16 * cB) (u ++ eP (P a))).flatten) (x, y) (by
          have hclock : ((List.replicate (16 * cB) (u ++ eP (P a))).flatten).length =
              16 * cB * (u.length + (eP (P a)).length) := by
            simp [List.length_flatten]
          rw [hclock, Nat.mul_comm 16, Nat.mul_assoc]
          refine Nat.mul_le_mul_left _ ?_
          enc_len)
        simpa only [encProd_apply, encBits_apply, hVy, encBool_apply] using h
      refine Bool.false_ne_true ((refuteTest_eq_false_iff.mpr ?_).symm.trans htest)
      dsimp only
      rw [hread hR, cvPos_pickCert, cvCert_pickCert, ← hc, ← hx, hrun]
      exact ⟨by omega, by omega, rfl⟩
    rw [hsucc]
    exact eq_of_delimit_prefix ⟨[], (List.append_nil _).trans (eq_of_forall_take_drop hbits)⟩
  · -- along an honest chain no claim is refutable
    obtain ⟨m, hgoalm, hTg, hlist⟩ := hcomplete a ha
    refine ⟨[], m, hgoalm, hTg.trans (threshold_mono (by omega)), ?_,
      fun u v hu _ _ _ ⟨r, hR⟩ => ?_⟩
    · have : D * t (enc a).length + D + 2 ≤ (C + D + 2) * t (enc a).length + (C + D + 2) := by
        nlinarith
      enc_len
    obtain ⟨h8, h4⟩ := hthreshold ((threshold_mono (by omega)).trans hu)
    dsimp only at hR ⊢
    set f := fun s => next (P a, s) with hf
    -- a failing test has a long certificate that the replay accepts, so the claim is wrong
    refine Bool.of_not_eq_false fun hfail => ?_
    obtain ⟨hj, hlong, hrun⟩ := refuteTest_eq_false_iff.mp hfail
    rw [hread hR] at hrun
    set i := leadingTrues v with hi
    set j := cvPos v with hjv
    set x : ChainClaim π σ :=
      ⟨P a, f^[i] s₀, j, ((delimit (eS (f^[i + 1] s₀)) ++ [true]).drop j).take 1⟩ with hx
    have hcert : cv * τ (eX x).length + cv ≤ (cvCert v).length := by
      have := Nat.mul_le_mul_left cv (hτ a i j x.bit hj (List.length_take_le _ _))
      change cv * τ (eX x).length ≤ cv * (D * t (enc a).length + D) at this
      omega
    have hVx : V (x, cvCert v) = true := by
      have hp := hpreB ((List.replicate (16 * cB) (u ++ eP (P a))).flatten) (x, cvCert v)
      simp only [encProd_apply, encBits_apply, encBool_apply] at hp
      have := (hrun ▸ List.take_prefix 2 _).trans hp
      simpa [List.cons_prefix_cons] using this
    exact ChainClaim.isWrong_iff.mp ((hmem x _ hcert).mpr ⟨_, rfl, hVx⟩)
      (congrArg (fun s => ((delimit (eS s) ++ [true]).drop j).take 1)
        (Function.iterate_succ_apply' f i s₀)).symm

end Cslib.Complexity
