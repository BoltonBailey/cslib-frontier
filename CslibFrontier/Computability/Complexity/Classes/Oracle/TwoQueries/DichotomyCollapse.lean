/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Dichotomy
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Hypothesis
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.Projection
import CslibFrontier.Computability.Complexity.Classes.NP.TruthTable
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.CanonicalReplay
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Replay.ListOracle
import CslibFrontier.Tactic.PolyTime

/-!
# A search algorithm and a proof system that cannot both fail collapse `P^NP` to one query

[Fortnow2026, Theorem 15, (b) ⇒ (a)]: if `D` is a SAT search algorithm and `P` a scaled proof
system such that at every scale either `D` does not miss or `P` is complete
(`Cslib.Complexity.TwoQueries.Dichotomy`), then `P^NP = P^{NP[1]}`, and in particular
`P^{NP[1]} = P^{NP[2]}`.

Let `N` be a polynomial-time machine with adaptive queries to `SAT`, running `T` instructions on
an input, so that every query has fewer than `T` bits. Answering the queries by `D` at scale `T`
gives a computation, the default `β`, that is computed in polynomial time. The `NP` question is
whether there is a transcript of `N` with output other than `β` in which every positive answer
comes with a satisfying assignment and every negative answer with a proof at scale `T`. Certified
answers are correct, so such a transcript is the true computation. If `β` is wrong, `D` made a
mistake at scale `T`, so `D` misses there, `P` is complete there, and the true transcript is
certified. Thus the true output is `β` xor the answer to one `NP` question, which is one request
to `SAT`.

## Main results

* `Cslib.Complexity.TwoQueries.Dichotomy.PWithOracle_subset_PWithOracleQueries_one`:
  `P^NP ⊆ P^{NP[1]}` ([Fortnow2026, Theorem 15, (b) ⇒ (a)]).
* `Cslib.Complexity.TwoQueries.Dichotomy.twoQueryHypothesis`: the two queries hypothesis.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
  _root_.Turing _root_.Turing.MultiTapePTM

local notation "𝒮" => (encCNF '' SAT : Set Str)

open Classical in
/-- **One request decides `p ⊕ s ∘ q`**: if the problem is `p (a)` xor whether `q (a)` is a
satisfiable formula, for polynomial-time `p` and `q`, it is decided with one request to `SAT`.
This is the converse of the normal form `Cslib.Complexity.TwoQueries.exists_xor_form`. -/
private theorem mem_PWithOracleQueries_one_of_xor {α : Type} {enc : α ↪ List Bool} {L : Set α}
    {p : α → Bool} {q : α → Str} (hp : ComputableInPolyTime p enc encBool)
    (hq : ComputableInPolyTime q enc encBits)
    (h : ∀ a, a ∈ L ↔ xor (p a) (decide (q a ∈ 𝒮)) = true) :
    L ∈ PWithOracleQueries 𝒮 (fun _ => 1) enc := by
  have hone := computableInPolyTimeWithOracleQueries_query hq 𝒮
  have hpair := hone.prod (hp.computableInPolyTimeWithOracleQueries 𝒮 (fun _ => 0))
  refine ⟨_, (hpair.map (g := fun x : Bool × Bool => xor x.2 x.1) (by polytime)).mono
    (fun n => by simp), fun a => ?_⟩
  rw [h a, Bool.xor_comm]

section Certified

variable {α : Type} {k : ℕ} {Control Operation : Type}
  [DecidableEq Operation] [Finite Control] [Finite Operation]
  (machine : _root_.Turing.MultiTapePTM k Bool Control Operation)

/-- **The transcripts of `machine` on `enc a` that are certified at the scale `s a`.** At every
instruction either the reply is `true` and the instruction is a query whose request is a
satisfiable formula, or the reply is `false` and the instruction is no query or the request has a
proof of unsatisfiability at scale `s a`. -/
private def Certified (enc : α ↪ List Bool) (d : Dichotomy) (s : α → ℕ) : Set (α × List Bool) :=
  {x | ∀ i < x.2.length,
    (x.2.getD i false = true ∧
      (machine.pendingQuery (machine.replayPrefix (enc x.1) x.2 i)).isSome = true ∧
      machine.pendingRequest (machine.replayPrefix (enc x.1) x.2 i) ∈ 𝒮) ∨
    (x.2.getD i false = false ∧
      ((machine.pendingQuery (machine.replayPrefix (enc x.1) x.2 i)).isSome = false ∨
        ∃ w, d.verify (s x.1, machine.pendingRequest (machine.replayPrefix (enc x.1) x.2 i), w) =
          true))}

/-- **Certified transcripts are in `NP`**: each instruction is checked in `NP`, positive replies
by a satisfying assignment and negative ones by a proof, and there are polynomially many. -/
private theorem certified_mem_NP (d : Dichotomy) (enc : α ↪ List Bool) {s : α → ℕ}
    (hs : ComputableInPolyTime s enc encUnary) :
    Certified machine enc d s ∈ NP (encProd enc encBits) := by
  have _ := machine.replayPrefix_isQuery_pt
  have _ := machine.replayPrefix_pendingRequest_pt
  have _ := hs
  let q : (α × List Bool) × ℕ → Bool := fun y =>
    (machine.pendingQuery (machine.replayPrefix (enc y.1.1) y.1.2 y.2)).isSome
  have hT : {y : (α × List Bool) × ℕ | y.1.2.getD y.2 false = true} ∈
      P (encProd (encProd enc encBits) encUnary) :=
    ⟨fun y => y.1.2.getD y.2 false, by polytime, fun _ => Iff.rfl⟩
  have hF : {y : (α × List Bool) × ℕ | y.1.2.getD y.2 false = false} ∈
      P (encProd (encProd enc encBits) encUnary) :=
    ⟨fun y => !y.1.2.getD y.2 false, by polytime, fun _ => by simp⟩
  have hQ : {y : (α × List Bool) × ℕ | q y = true} ∈ P (encProd (encProd enc encBits) encUnary) :=
    ⟨q, by polytime, fun _ => Iff.rfl⟩
  have hN : {y : (α × List Bool) × ℕ | q y = false} ∈ P (encProd (encProd enc encBits) encUnary) :=
    ⟨fun y => !q y, by polytime, fun _ => by simp⟩
  have hR1 : {y : (α × List Bool) × ℕ |
      machine.pendingRequest (machine.replayPrefix (enc y.1.1) y.1.2 y.2) ∈ 𝒮} ∈
      NP (encProd (encProd enc encBits) encUnary) :=
    PolyTimeReducible.mem_NP ⟨fun y =>
      machine.pendingRequest (machine.replayPrefix (enc y.1.1) y.1.2 y.2), by polytime,
      fun _ => Iff.rfl⟩ image_SAT_mem_NP
  have hR2 : {y : (α × List Bool) × ℕ | ∃ w, d.verify (s y.1.1, machine.pendingRequest
      (machine.replayPrefix (enc y.1.1) y.1.2 y.2), w) = true} ∈
      NP (encProd (encProd enc encBits) encUnary) :=
    PolyTimeReducible.mem_NP (B := {t : ℕ × Str | ∃ w, d.verify (t.1, t.2, w) = true})
      ⟨fun y => (s y.1.1, machine.pendingRequest (machine.replayPrefix (enc y.1.1) y.1.2 y.2)),
        by polytime, fun _ => Iff.rfl⟩ d.proofs_mem_NP
  have hZ := union_mem_NP (inter_mem_NP (P_subset_NP hT) (inter_mem_NP (P_subset_NP hQ) hR1))
    (inter_mem_NP (P_subset_NP hF) (union_mem_NP (P_subset_NP hN) hR2))
  exact PolyTimeCTTReducible.mem_NP
    ⟨fun x : α × List Bool => x.2.length, id, ⟨by polytime, by polytime⟩, fun _ => Iff.rfl⟩ hZ

omit [Finite Control] [Finite Operation] in
open Classical in
/-- **A certified transcript is the true one**: replies that are certified by assignments and
proofs are replies of the oracle for satisfiability. -/
private theorem eq_oracleReplies_of_certified (d : Dichotomy) {enc : α ↪ List Bool}
    {s : α → ℕ} {a : α} {ans : List Bool} (hlen : ans.length = s a)
    (hcert : (a, ans) ∈ Certified machine enc d s) :
    ans = machine.oracleReplies (fun q => decide (q ∈ 𝒮)) (s a) (enc a) := by
  have hc := hcert
  simp only [Certified, Set.mem_ofPred_eq] at hc
  have h := (machine.eq_oracleReplies_iff (fun q => decide (q ∈ 𝒮)) (enc a) ans).mpr
    fun i hi => by
      dsimp only
      rcases hc i hi with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · rw [h1, ite_eq_left h2]
        exact (decide_eq_true h3).symm
      · rw [h1]
        rcases h2 with h2 | ⟨w, hw⟩
        · rw [ite_eq_right (by rw [h2]; exact Bool.false_ne_true)]
        · have h3 := d.verify_sound _ _ _ hw
          by_cases hq : (machine.pendingQuery (machine.replayPrefix (enc a) ans i)).isSome = true
          · rw [ite_eq_left hq]
            exact (decide_eq_false h3).symm
          · rw [ite_eq_right hq]
  rw [hlen] at h
  exact h

omit [Finite Control] [Finite Operation] in
open Classical in
/-- **The true transcript is certified where the proofs are complete**: positive replies come
with the satisfying assignments of the formulas, and negative ones with proofs. -/
private theorem oracleReplies_mem_certified (d : Dichotomy) (enc : α ↪ List Bool) (s : α → ℕ)
    (a : α) (hcomplete : ∀ z, z ∉ (encCNF '' SAT : Set Str) → z.length ≤ s a →
      ∃ w, d.verify (s a, z, w) = true) :
    (a, machine.oracleReplies (fun q => decide (q ∈ 𝒮)) (s a) (enc a)) ∈
      Certified machine enc d s := by
  intro i hi
  have hlen := machine.length_oracleReplies (fun q => decide (q ∈ 𝒮)) (s a) (enc a)
  have hi' : i < s a := by
    have : i < (machine.oracleReplies (fun q => decide (q ∈ 𝒮)) (s a) (enc a)).length := hi
    omega
  have hget := machine.getD_oracleReplies (fun q => decide (q ∈ 𝒮)) (s a) (enc a) i hi'
  have hreq := machine.length_pendingRequest_replayPrefix_le (enc a)
    (machine.oracleReplies (fun q => decide (q ∈ 𝒮)) (s a) (enc a)) i
  dsimp only
  generalize machine.oracleReplies (fun q => decide (q ∈ 𝒮)) (s a) (enc a) = ans at hget hreq hlen ⊢
  by_cases hq : (machine.pendingQuery (machine.replayPrefix (enc a) ans i)).isSome = true
  · by_cases hg : machine.pendingRequest (machine.replayPrefix (enc a) ans i) ∈ 𝒮
    · left
      refine ⟨?_, hq, hg⟩
      rw [hget, ite_eq_left hq]
      exact decide_eq_true hg
    · right
      refine ⟨?_, Or.inr (hcomplete _ hg (by omega))⟩
      rw [hget, ite_eq_left hq]
      exact decide_eq_false hg
  · right
    refine ⟨?_, Or.inl (by simpa using hq)⟩
    rw [hget, ite_eq_right hq]

end Certified

namespace Dichotomy

open Classical in
/-- **`P^NP ⊆ P^{NP[1]}` from a search algorithm and a proof system that cannot both fail**
([Fortnow2026, Theorem 15, (b) ⇒ (a)]). This is `PNPCollapse` of
`Cslib.Complexity.TwoQueries.exists_refinement`, which is thereby a consequence of the
dichotomy. -/
theorem PWithOracle_subset_PWithOracleQueries_one (d : Dichotomy) :
    PWithOracle 𝒮 encBits ⊆ PWithOracleQueries 𝒮 (fun _ => 1) encBits := by
  rintro L ⟨f, hf, hL⟩
  obtain ⟨k, m, machine, p, hout⟩ := hf.exists_replayOutput
  -- the clock, the true oracle, the default oracle and the transcripts
  let T : Str → ℕ := fun a => p.eval (encBits a).length
  have hT : ComputableInPolyTime T encBits encUnary :=
    (unary_eval p).comp (encoding_length encBits)
  let g : Str → Bool := fun q => decide (q ∈ 𝒮)
  let gD : Str → Str → Bool := fun a q => d.search (T a, q)
  let ans0 : Str → List Bool := fun a => machine.oracleReplies g (T a) (encBits a)
  let ansD : Str → List Bool := fun a => machine.oracleReplies (gD a) (T a) (encBits a)
  let out : Str → List Bool → Bool := fun a w => (machine.replayOutput (encBits a) w).getD 0 false
  let b0 : Str → Bool := fun a => out a (ansD a)
  have hout0 : ∀ a, out a (ans0 a) = f a := fun a => by
    have h : machine.replayOutput (encBits a) (machine.oracleReplies g (T a) (encBits a)) =
        encBool (f a) := hout a
    simp only [out, ans0, h]
    cases f a <;> rfl
  have hgD : ComputableInPolyTime (fun p : Str × List Bool => gD p.1 p.2)
      (encProd encBits encBits) encBool := by
    have := d.isPolyTime_search
    have := hT
    polytime
  have hansD : ComputableInPolyTime ansD encBits encBits :=
    machine.computableInPolyTime_oracleReplies hgD (.of_eq fun _ => rfl) hT
  have hb0 : ComputableInPolyTime b0 encBits encBool := by
    have := machine.computableInPolyTime_replayOutput
    have := hansD
    polytime
  -- the `NP` problem: a certified transcript with the other output
  let B : Set (Str × List Bool) :=
    {x | x.2.length = T x.1 ∧ x ∈ Certified machine encBits d T ∧ out x.1 x.2 ≠ b0 x.1}
  have hBP : {x : Str × List Bool | x.2.length = T x.1 ∧ out x.1 x.2 ≠ b0 x.1} ∈
      P (encProd encBits encBits) := by
    have := machine.computableInPolyTime_replayOutput
    have := hb0
    have := hT
    refine ⟨fun x => decide (x.2.length = T x.1) && xor (out x.1 x.2) (b0 x.1), by polytime,
      fun x => ?_⟩
    simp only [Set.mem_ofPred_eq, Bool.and_eq_true, decide_eq_true_eq]
    generalize out x.1 x.2 = u
    generalize b0 x.1 = v
    cases u <;> cases v <;> simp
  have hB : B ∈ NP (encProd encBits encBits) := by
    have h := inter_mem_NP (P_subset_NP hBP) (certified_mem_NP machine d encBits hT)
    convert h using 1
    ext x
    simp only [B, Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  let X : Set Str := {a | ∃ ans, (encBits ans).length ≤ p.eval (encBits a).length ∧ (a, ans) ∈ B}
  have hX : X ∈ NP encBits := mem_NP_setOf_exists_mem Decoder.bits hB p
  -- a wrong default means the algorithm misses at the scale, where the proofs are complete
  have key : ∀ a, a ∈ X ↔ f a ≠ b0 a := by
    intro a
    constructor
    · rintro ⟨ans, -, hlen, hcert, hne⟩
      rw [eq_oracleReplies_of_certified machine d hlen hcert, hout0 a] at hne
      exact hne
    · intro hne
      have hmiss : d.Misses (T a) := by
        by_contra hnm
        apply hne
        have hcongr : ansD a = ans0 a :=
          machine.oracleReplies_congr (encBits a) fun w hw => by
            simp only [gD, g]
            exact Bool.eq_iff_iff.mpr
              ((D_iff_of_not_misses hnm hw.le).trans decide_eq_true_iff.symm)
        have : b0 a = out a (ans0 a) := by simp only [b0, hcongr]
        rw [this, hout0 a]
      have hcomplete := complete_of_misses hmiss
      have hlen0 : (ans0 a).length = T a := machine.length_oracleReplies g (T a) (encBits a)
      refine ⟨ans0 a, by simpa [T, encBits_apply] using hlen0.le, hlen0,
        oracleReplies_mem_certified machine d encBits T a hcomplete, ?_⟩
      change out a (ans0 a) ≠ b0 a
      rw [hout0 a]
      exact hne
  obtain ⟨q, hq, hqX⟩ := npComplete_image_SAT.2 encBits X hX
  refine mem_PWithOracleQueries_one_of_xor hb0 hq fun a => ?_
  rw [hL a]
  have h2 := (hqX a).symm.trans (key a)
  generalize f a = u at h2 ⊢
  generalize b0 a = v at h2 ⊢
  cases u <;> cases v <;> simp_all

/-- **The two queries hypothesis from a search algorithm and a proof system that cannot both
fail** ([Fortnow2026, Theorem 15, (b) ⇒ (a)]): `P^{NP[2]} ⊆ P^{NP[1]}`. -/
theorem twoQueryHypothesis (d : Dichotomy) : TwoQueryHypothesis :=
  fun _ hL => d.PWithOracle_subset_PWithOracleQueries_one
    (PWithOracleQueries_subset_PWithOracle hL)

end Dichotomy

end Cslib.Complexity.TwoQueries
