/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Complexity.Classes.Oracle.Deterministic
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat

/-!
# Loops of oracle questions

A loop whose rounds each ask one question with an answer computable in polynomial time relative
to an oracle language `A`, and then update a state in polynomial time, is itself
polynomial time relative to `A`, provided it runs a polynomial number of rounds and its states stay
polynomially long (`Cslib.Complexity.ComputableInPolyTimeWithOracle.iterate`). The question of
a round may depend on the state, so later questions may depend on earlier answers. Internally,
each step truncates its raw-word state to a polynomial cap so the strict oracle certificate covers
every oracle, while against `A` the invariant keeps states within the cap so truncation is a no-op.

The word of the first `n a` bits `g (a, i)` is such a loop
(`Cslib.Complexity.ComputableInPolyTimeWithOracle.map_range`), and so is binary search.

## Main results

* `Cslib.Complexity.ComputableInPolyTimeWithOracle.iterate`.
* `Cslib.Complexity.ComputableInPolyTimeWithOracle.map_range`.
-/

public section

namespace Cslib.Complexity

open Probability Turing.MultiTapeTM

variable {α : Type} {A : Set (List Bool)} {input : α ↪ List Bool}

private theorem exists_bits_reencode {α β γ : Type} {enc : α ↪ List Bool} {enc' : γ ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} (hf : ComputableInPolyTime f enc encB) :
    ∃ g : γ → List Bool, ComputableInPolyTime g enc' encBits ∧
      ∀ a c, enc' c = enc a → g c = encB (f a) :=
  let ⟨ext, hext, hagree⟩ := hf.exists_bits_extension
  ⟨fun c => ext (enc' c), hext.comp (.of_eq (f := enc') fun _ => rfl),
    fun a _ h => (congrArg ext h).trans (hagree a)⟩

/-- **Loops of oracle questions.** Suppose the answer `g q` to a question `q`, of any type `γ`, is
computable in polynomial time relative to `A`, the question `req (a, s)` and the update
`upd ((a, s), b)` of the state `s` by the answer `b` are computable in polynomial time, and the
number of rounds `n a` is computable in unary. If an invariant, preserved by the update with every
answer, bounds the states polynomially, then running `n a` rounds from `init a` is polynomial time
relative to `A`. -/
theorem ComputableInPolyTimeWithOracle.iterate {β γ σ : Type} {encβ : β ↪ List Bool}
    {encγ : γ ↪ List Bool} {encσ : σ ↪ List Bool} {g : β → γ} {req : α × σ → β}
    {upd : (α × σ) × γ → σ} {init : α → σ} {n : α → ℕ}
    (hg : ComputableInPolyTimeWithOracle A g encβ encγ)
    (hreq : ComputableInPolyTime req (encProd input encσ) encβ)
    (hupd : ComputableInPolyTime upd (encProd (encProd input encσ) encγ) encσ)
    (hinit : ComputableInPolyTime init input encσ)
    (hn : ComputableInPolyTime n input encUnary)
    (inv : α → ℕ → σ → Prop) (hbase : ∀ a, inv a 0 (init a))
    (hpreserve : ∀ a i s b, i < n a → inv a i s → inv a (i + 1) (upd ((a, s), b)))
    {size : α → ℕ} (hsize : PolyBounded (fun a => (input a).length) size)
    (hbound : ∀ a i s, i ≤ n a → inv a i s → (encσ s).length ≤ size a) :
    ComputableInPolyTimeWithOracle A
      (fun a => (fun s => upd ((a, s), g (req (a, s))))^[n a] (init a)) input encσ := by
  obtain ⟨prog, hprogCert, hprog⟩ := hg
  obtain ⟨prog', hprog'Cert, hprog'⟩ := hprogCert.exists_reencoded encBits
  obtain ⟨req', hreq'PT, hreq'⟩ := exists_bits_reencode (enc' := encProd input encBits) hreq
  obtain ⟨upd', hupd'PT, hupd'⟩ :=
    exists_bits_reencode (enc' := encProd (encProd input encBits) encBits) hupd
  obtain ⟨c, d, hc⟩ := hsize.exists_le
  let cap (a : α) : ℕ := c * ((input a).length + 1) ^ d
  have hcap : ComputableInPolyTime cap input encUnary :=
    ((ComputableInPolyTime.unary_eval (Polynomial.C c * (Polynomial.X + 1) ^ d)).comp
      (.encoding_length input)).of_enc_eq fun a => by simp [cap]
  let updCap (q : (α × List Bool) × List Bool) : List Bool := (upd' q).take (cap q.1.1)
  have hupdCap : ComputableInPolyTime updCap (encProd (encProd input encBits) encBits) encBits :=
    hupd'PT.bitsTakeWithInput (hcap.comp
      ((ComputableInPolyTime.fst input encBits).comp (ComputableInPolyTime.fst _ _)))
  let step (a : α) (st : List Bool) : WordQueryComp Unit (List Bool) :=
    (fun b => updCap ((a, st), b)) <$> prog' (req' (a, st))
  have hstep : IsOraclePPTOn (encProd input encBits) encBits
      (fun pair => OracleComp.interpret ProbOracleComp.query (step pair.1 pair.2)) := by
    simpa only [step, OracleComp.interpret_map] using
      (hprog'Cert.isOraclePPTOn.preprocess hreq'PT).map_with
        (f := fun (pair : α × List Bool) b => updCap (pair, b)) hupdCap
  have hit := IsOraclePPTOn.iterateWith_spec (input := input) (stateEncoding := encBits)
    (count := n) (initial := fun a => encσ (init a))
    (step := fun a st => OracleComp.interpret ProbOracleComp.query (step a st))
    hn hinit.encoding_comp hstep (fun a _ st => st.length ≤ cap a)
    (fun a => (hbound a 0 (init a) (Nat.zero_le _) (hbase a)).trans (hc a))
    (fun a _ st _ _ next hnext => by
      simp only [step, OracleComp.interpret_map] at hnext
      obtain ⟨_, -, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
      exact List.length_take_le _ _)
    (PolyBounded.of_forall_le c d fun _ => le_rfl) (fun _ _ _ _ hst => hst)
  refine ⟨fun a => OracleComp.iterate (n a) (step a) (encσ (init a)),
    IsOraclePPTOn.isOraclePolyTimeOn (by simpa only [OracleComp.interpret_iterate] using hit.1),
    fun a => ?_⟩
  rw [OracleComp.interpret_id_iterate]
  have hiter : ∀ k ≤ n a,
      (fun st => OracleComp.interpret (m := Id) (languageOracle A) (step a st))^[k]
        (encσ (init a)) =
      encσ ((fun s => upd ((a, s), g (req (a, s))))^[k] (init a)) ∧
      inv a k ((fun s => upd ((a, s), g (req (a, s))))^[k] (init a)) := by
    intro k hk
    induction k with
    | zero => exact ⟨rfl, hbase a⟩
    | succ k ih =>
      obtain ⟨hst, hinv⟩ := ih (Nat.le_of_succ_le hk)
      set s := (fun s => upd ((a, s), g (req (a, s))))^[k] (init a)
      have hinv' := hpreserve a k s (g (req (a, s))) hk hinv
      have hle : (encσ (upd ((a, s), g (req (a, s))))).length ≤ cap a :=
        (hbound a (k + 1) _ hk hinv').trans (hc a)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hst]
      refine ⟨?_, hinv'⟩
      simp only [step, OracleComp.interpret_map]
      change (upd' ((a, encσ s), OracleComp.interpret (m := Id) (languageOracle A)
        (prog' (req' (a, encσ s))))).take (cap a) = _
      rw [hreq' (a, s) (a, encσ s) rfl, hprog' (req (a, s)) (encβ (req (a, s))) rfl, hprog,
        hupd' ((a, s), g (req (a, s))) ((a, encσ s), encγ (g (req (a, s)))) rfl]
      exact List.take_of_length_le hle
  exact (hiter (n a) le_rfl).1

/-- The word built by `k` rounds, each appending the next bit, is the list of the first `k`
bits. -/
private theorem iterate_append_bit (g : ℕ → Bool) (k : ℕ) :
    (fun s : List Bool => s ++ [g s.length])^[k] [] = (List.range k).map g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, List.range_succ, List.map_append, List.length_map,
      List.length_range, List.map_singleton]

/-- **Polynomially many oracle bits.** If `g (a, i)` is computable in polynomial time relative to
`A`, with the index `i` in unary, and the count `n a` is computable in polynomial time in unary,
then the word `[g (a, 0), …, g (a, n a - 1)]` is computable in polynomial time relative to `A`. -/
theorem ComputableInPolyTimeWithOracle.map_range {g : α × ℕ → Bool} {n : α → ℕ}
    (hg : ComputableInPolyTimeWithOracle A g (encProd input encUnary) encBool)
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTimeWithOracle A (fun a => (List.range (n a)).map fun i => g (a, i))
      input encBits := by
  have := iterate (encσ := encBits) (inv := fun _ i s => s.length = i) hg
    (req := fun pair : α × List Bool => (pair.1, pair.2.length)) (by fun_prop)
    (upd := fun p : (α × List Bool) × Bool => p.1.2 ++ [p.2]) (by fun_prop)
    (ComputableInPolyTime.const []) hn (fun _ => rfl) (fun a i s b _ hs => by simp [hs])
    hn.polyBounded_length (fun a i s hi hs => by simpa [encUnary_apply, hs] using hi)
  have heq : (fun a => (List.range (n a)).map fun i => g (a, i)) =
      fun a => (fun s : List Bool => s ++ [g (a, s.length)])^[n a] [] :=
    funext fun a => (iterate_append_bit (fun i => g (a, i)) (n a)).symm
  rw [heq]
  exact this

end Cslib.Complexity
