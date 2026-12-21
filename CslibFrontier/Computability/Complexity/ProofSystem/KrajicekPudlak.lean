/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.ProofSystem
public import CslibFrontier.Computability.Complexity.ProofSystem.Optimal
import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
import CslibFrontier.Computability.Complexity.ProofSystem.Automatability
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.TwoPow
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.OfBits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Tactic.RealizePPT

/-!
# Krajíček–Pudlák (1989): optimal and p-optimal proof systems from exponential collapses

This module proves the sufficiency theorems of Krajíček and Pudlák [KrajicekPudlak1989] for
propositional proof systems of `UNSAT` (matching
`CslibFrontier/Computability/Complexity/ProofSystem/Optimal.lean`; whereas [KrajicekPudlak1989]
states the results for propositional tautologies `TAUT`, the formalization works with unsatisfiable
CNF formulas `UNSAT` encoded via `encCNF`):

* If `NE` is closed under complement (`NE = coNE`), then `UNSAT` has an **optimal** Cook–Reckhow
  proof system (`Cslib.Complexity.ProofSystem.exists_isOptimal_UNSAT_of_NE_eq_coNE`).
* If `E = NE`, then `UNSAT` has a **p-optimal** Cook–Reckhow proof system
  (`Cslib.Complexity.ProofSystem.exists_isPOptimal_UNSAT_of_E_eq_NE`).

## Construction overview

Internally, we define a binary-budget soundness language `GoodDesc := BadDescᶜ` over pairs
`⟨d : Universal.Desc, b : ℕ⟩` encoded with binary `b : encNat` (`encDescBudget`). A word `z`
decoding to `(d, b)` belongs to `BadDesc` when some certificate `w` of length `3 * b + 1` encodes
a proof `π = unframe w` (`|π| ≤ b`) and satisfying assignment `α = dropFrame w` such that
`Universal.runWord d π b = some o` for a canonical `encCNF` string `o` with
`SAT.verifier (cnfDecoder.decode o, α) = true`.

Because `b < 2 ^ |z|`, the certificate length `3 * b + 1` is computable in unary in time
`2 ^ O(|z|)`, and capping `b` by `|w|` inside `badCheck` makes the verifier polynomial-time on
`(z, w)` via `Universal.computableInPolyTime_runWord`, placing `BadDesc ∈ NE encBits` via
`setOf_exists_mem_NTIME`.

* Under `NE = coNE`, `GoodDesc ∈ NE encBits` admits a linear-time verifier `V` with certificates
  of length `L = c * 2 ^ (k * |z|) + c`. For any fixed proof system `Q`, its description `d_Q` has
  constant length and `|encNat b| ≤ log₂ b + 1`, so `L` is polynomial in `b` (hence in `|π|`).
  The universal proof system takes unary-budget tuples `(d, π, b, w)`, verifies
  `L ≤ |w|` in binary and `V (z, w) = true`, and runs `Universal.runWord d π b`.
* Under `E = NE`, `GoodDesc ∈ E encBits` has a deterministic decider `d_Good` running in time
  `C_g * (2 ^ (k * |z|) + 1)`. The universal p-optimal proof system takes unary-clock tuples
  `(d, π, b, clock)` and checks `Universal.runBool d_Good z clock = some true`. For
  any fixed `Q`, the required unary `clock` is bounded by a fixed polynomial in `|π|`, yielding a
  polynomial-time translation `t_Q`.

## Main results

* `Cslib.Complexity.ProofSystem.exists_isOptimal_UNSAT_of_NE_eq_coNE`:
  `NE = coNE → ∃ P : ProofSystem encCNF UNSAT, P.IsOptimal` [KrajicekPudlak1989].
* `Cslib.Complexity.ProofSystem.exists_isPOptimal_UNSAT_of_E_eq_NE`:
  `E = NE → ∃ P : ProofSystem encCNF UNSAT, P.IsPOptimal` [KrajicekPudlak1989].

## References

* [J. Krajíček, P. Pudlák, *Propositional proof systems, the consistency of first order theories
  and the complexity of computations*][KrajicekPudlak1989].
* [J. Krajíček, *The Cook-Reckhow definition*][Krajicek2019].
-/

public section

namespace Cslib.Complexity.ProofSystem

open Cslib.Logic.PL _root_.Turing _root_.Turing.MultiTapeTM _root_.Turing.MultiTapeTM.Universal


/-! ### Part 1: Structured encodings and decoders -/

/-- A machine description paired with a step and proof-length budget (encoded in binary). -/
private structure DescBudget where
  /-- Universal description of a deterministic multi-tape machine. -/
  desc : Desc
  /-- Upper bound on both proof length and simulation steps (binary encoded). -/
  budget : ℕ

/-- Framed `eDesc` followed by binary `encNat`, encoding `DescBudget`. -/
private enc_structure encDescBudget : DescBudget where
  desc : eDesc,
  budget : encNat

attribute [local fun_prop] encDescBudget_desc_polyTime encDescBudget_budget_polyTime
  encDescBudget_mk_polyTime

/-- Total polynomial-time decoder for `encDescBudget`. -/
private def descBudgetDecoder : Decoder encDescBudget :=
  (Decoder.pair descDecoder Decoder.nat).map
    (fun p => ⟨p.1, p.2⟩) (fun x => (x.desc, x.budget))
    (fun ⟨_, _⟩ => rfl) (fun ⟨_, _⟩ => rfl)

/-- Proof format for the universal optimal proof system: a machine description, an inner proof,
a unary step/length budget, and a soundness certificate for `GoodDesc`. -/
private structure OptProof where
  /-- Universal description of a candidate proof system. -/
  desc : Desc
  /-- Proof string fed to `desc`. -/
  proof : List Bool
  /-- Step and length budget (unary encoded). -/
  budget : ℕ
  /-- Certificate witnessing `encDescBudget ⟨desc, budget⟩ ∈ GoodDesc`. -/
  witness : List Bool

/-- Framed encoding of `OptProof`, with `budget` in unary. -/
private enc_structure encOptProof : OptProof where
  desc : eDesc,
  proof : encBits,
  budget : encUnary,
  witness : encBits

attribute [local fun_prop] encOptProof_desc_polyTime encOptProof_proof_polyTime
  encOptProof_budget_polyTime encOptProof_witness_polyTime encOptProof_mk_polyTime

/-- Total polynomial-time decoder for `encOptProof`. -/
private def optProofDecoder : Decoder encOptProof :=
  (Decoder.pair descDecoder
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.unary Decoder.bits))).map
    (fun ⟨d, p, b, w⟩ => ⟨d, p, b, w⟩)
    (fun x => (x.desc, x.proof, x.budget, x.witness))
    (fun ⟨_, _, _, _⟩ => rfl) (fun ⟨_, _, _, _⟩ => rfl)

/-- Proof format for the universal p-optimal proof system: a machine description, an inner proof,
a unary step/length budget, and a unary clock for the deterministic `GoodDesc` decider. -/
private structure POptProof where
  /-- Universal description of a candidate proof system. -/
  desc : Desc
  /-- Proof string fed to `desc`. -/
  proof : List Bool
  /-- Step and length budget (unary encoded). -/
  budget : ℕ
  /-- Step budget for the deterministic `GoodDesc` decider (unary encoded). -/
  clock : ℕ

/-- Framed encoding of `POptProof`, with both `budget` and `clock` in unary. -/
private enc_structure encPOptProof : POptProof where
  desc : eDesc,
  proof : encBits,
  budget : encUnary,
  clock : encUnary

attribute [local fun_prop] encPOptProof_desc_polyTime encPOptProof_proof_polyTime
  encPOptProof_budget_polyTime encPOptProof_clock_polyTime encPOptProof_mk_polyTime

/-- Total polynomial-time decoder for `encPOptProof`. -/
private def pOptProofDecoder : Decoder encPOptProof :=
  (Decoder.pair descDecoder
    (Decoder.pair Decoder.bits (Decoder.pair Decoder.unary Decoder.unary))).map
    (fun ⟨d, p, b, c⟩ => ⟨d, p, b, c⟩)
    (fun x => (x.desc, x.proof, x.budget, x.clock))
    (fun ⟨_, _, _, _⟩ => rfl) (fun ⟨_, _, _, _⟩ => rfl)

/-! ### Part 2: Length bounds and the bounded-budget soundness language `GoodDesc` -/

private theorem decoded_budget_lt_two_pow (z : List Bool) :
    (descBudgetDecoder.decode z).budget < 2 ^ z.length :=
  (ofBits_lt_two_pow (dropDelimited z)).trans_le
    (Nat.pow_le_pow_right (by omega) (length_dropDelimited_le z))

/-- Polynomial-time check on `(z, w)` testing whether `w` witnesses that `(d, b)` decoded from `z`
outputs a satisfiable canonical CNF formula within `min |w| b` steps. -/
private def badCheck (p : List Bool × List Bool) : Bool :=
  let db := descBudgetDecoder.decode p.1
  let bu := min p.2.length db.budget
  let π := undelimit p.2
  let α := dropDelimited p.2
  let res := runWord db.desc π bu
  decide (π.length ≤ bu) && res.isSome &&
    decide (encCNF (cnfDecoder.decode (res.getD [])) = res.getD []) &&
    SAT.verifier (cnfDecoder.decode (res.getD []), α)

/-- Bounded-budget unsoundness language: words `z` decoding to `(d, b)` admitting a certificate
`w` of length `3 * b + 1` accepted by `badCheck`. -/
private def BadDesc : Set (List Bool) :=
  {z | ∃ w : List Bool, w.length = 3 * (descBudgetDecoder.decode z).budget + 1 ∧
    badCheck (z, w) = true}

/-- Bounded-budget soundness language `BadDescᶜ`. -/
private def GoodDesc : Set (List Bool) := BadDescᶜ

@[local fun_prop]
private theorem computableInPolyTime_encCNF_apply {α : Type} {enc : α ↪ List Bool}
    {f : α → CNF ℕ} (hf : ComputableInPolyTime f enc encCNF) :
    ComputableInPolyTime (fun a => encCNF (f a)) enc encBits :=
  ComputableInPolyTime.encoding_comp hf

private theorem computableInPolyTime_badCheck :
    ComputableInPolyTime badCheck (encProd encBits encBits) encBool := by
  unfold badCheck
  realize_ppt

private theorem exists_computableInO_certLen :
    ∃ (K : ℕ) (S : List Bool → ℕ),
      ComputableInOWithOutput (fun z : List Bool => 3 * (descBudgetDecoder.decode z).budget + 1)
        encBits encUnary (fun z => 2 ^ (K * z.length)) S := by
  obtain ⟨C, D, hO⟩ := (show ComputableInPolyTime
      (fun p : List Bool × ℕ => min p.2 (3 * (descBudgetDecoder.decode p.1).budget + 1))
      (encProd encBits encUnary) encUnary by realize_ppt).exists_computableInO_pad
    (ν := fun z : List Bool => z.length + 3) (by fun_prop)
  have hEq : (fun z : List Bool =>
      min (2 ^ (z.length + 3)) (3 * (descBudgetDecoder.decode z).budget + 1)) =
      fun z : List Bool => 3 * (descBudgetDecoder.decode z).budget + 1 := funext fun z =>
    Nat.min_eq_right <| by
      have := decoded_budget_lt_two_pow z
      rw [pow_add]
      omega
  rw [hEq] at hO
  refine ⟨2 * D, _, hO.mono_time (C * 2 ^ (3 * D) + 1) fun z => ?_⟩
  simp only [encBits_apply]
  refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self D)).trans
    ((le_of_eq <| by
      rw [Nat.mul_add, pow_add, ← pow_mul,
        show 2 * D * z.length = D * z.length + z.length * D by ring, pow_add, Nat.mul_comm D 3]
      ring).trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)))

/-- The bounded-budget unsoundness language lies in `NE`. -/
private theorem BadDesc_mem_NE : BadDesc ∈ NE encBits := by
  obtain ⟨K₁, S₁, hℓ⟩ := exists_computableInO_certLen
  obtain ⟨T_v, S_v, hT_v, -, hV⟩ := computableInPolyTime_badCheck.exists_computableInO
  obtain ⟨c_v, d_v, hle_v⟩ := hT_v.exists_le
  set K := max (max K₁ d_v) 1
  refine mem_NE_iff.mpr ⟨K, setOf_exists_mem_NTIME
    (ℓ := fun z => 3 * (descBudgetDecoder.decode z).budget + 1)
    (t := fun n => 2 ^ (K * n)) (C := 2 + c_v * 8 ^ d_v) hℓ hV fun z w hw => ?_⟩
  simp only [encBits_apply]
  have h1 : z.length ≤ 2 ^ (K * z.length) :=
    Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left _ (by omega)))
  have h2 : 2 ^ (K₁ * z.length) ≤ 2 ^ (K * z.length) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega))
  have hpair : (encProd encBits encBits (z, w)).length + 1 ≤ 8 * 2 ^ z.length := by
    have := decoded_budget_lt_two_pow z
    have := Nat.lt_two_pow_self (n := z.length)
    simp only [length_encProd, encBits_apply, hw]
    omega
  have h3 : T_v (z, w) ≤ c_v * 8 ^ d_v * 2 ^ (K * z.length) :=
    (hle_v (z, w)).trans <| (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpair d_v)).trans <| by
      rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm z.length d_v, ← Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (n := 2) (by decide)
        (Nat.mul_le_mul_right _ (le_trans (le_max_right _ _) (le_max_left _ _))))
  simp only [add_mul]
  omega

/-- Soundness of `GoodDesc`: any canonical CNF emitted within budget `b` on a proof of length at
most `b` by a description with `z ∈ GoodDesc` is unsatisfiable. -/
private theorem unsat_of_mem_GoodDesc {z : List Bool} (hz : z ∈ GoodDesc) {π o : List Bool}
    (hπ : π.length ≤ (descBudgetDecoder.decode z).budget)
    (hrun : runWord (descBudgetDecoder.decode z).desc π (descBudgetDecoder.decode z).budget =
      some o)
    (hcan : encCNF (cnfDecoder.decode o) = o) :
    cnfDecoder.decode o ∈ UNSAT := by
  intro ⟨τ, hτ⟩
  apply hz
  set b := (descBudgetDecoder.decode z).budget
  set φ := cnfDecoder.decode o
  have hvars : φ.vars.length ≤ b :=
    (SAT.length_vars_le φ).trans (hcan ▸ length_le_of_runWord_eq_some hrun)
  let pad := 3 * b + 1 - (2 * π.length + 1 + φ.vars.length)
  let w := delimit π ++ (φ.vars.map τ ++ List.replicate pad false)
  have hwlen : w.length = 3 * b + 1 := by
    simp only [w, List.length_append, length_delimit, List.length_map, List.length_replicate, pad]
    omega
  refine ⟨w, hwlen, ?_⟩
  have hsat : SAT.verifier (φ, φ.vars.map τ ++ List.replicate pad false) = true :=
    (CNF.eval_congr fun _ hv => SAT.assignment_vars_map_append φ τ _ hv).trans hτ
  dsimp only [badCheck]
  rw [Nat.min_eq_right (by omega : b ≤ w.length)]
  simp only [w, undelimit_delimit_append, dropDelimited_delimit_append, hπ, decide_true, hrun,
    Option.isSome_some, Option.getD_some, hcan, φ, hsat, Bool.and_self]

/-- Any Cook–Reckhow proof system for `UNSAT` has a universal description that is sound at every
clock, complete past a polynomial clock, and belongs to `GoodDesc` at every budget. -/
private theorem exists_desc_of_proofSystem (Q : ProofSystem encCNF UNSAT) :
    ∃ (d : Desc) (c e : ℕ),
      (∀ π t, c * (π.length + 1) ^ e ≤ t → runWord d π t = some (encCNF (Q π))) ∧
      (∀ b : ℕ, encDescBudget ⟨d, b⟩ ∈ GoodDesc) := by
  obtain ⟨T, _, hT, -, hO⟩ := Q.computable.exists_computableInO
  obtain ⟨cO, ⟨k, State, hfin, tm, htm⟩, -⟩ := hO
  obtain ⟨cT, eT, hleT⟩ := hT.exists_le
  let _ : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  refine ⟨desc eS eBit tm, cO * (cT + 1), eT, fun π t ht => ?_, fun b ⟨w, _, hchk⟩ => ?_⟩
  · have hT_bound : cO * (T π + 1) ≤ t := by
      have hle : T π ≤ cT * (π.length + 1) ^ eT := hleT π
      have hpos : 1 ≤ (π.length + 1) ^ eT := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    obtain ⟨hhalt, hout⟩ := (htm π).runFrom_of_le hT_bound
    simp only [encBits_apply] at hhalt hout
    rw [runWord_desc, ite_eq_left hhalt, hout]
  · simp only [badCheck, descBudgetDecoder.decode_enc, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨o, hrun⟩ := Option.isSome_iff_exists.1 hchk.1.1.2
    rw [hrun, Option.getD_some] at hchk
    rw [runWord_desc] at hrun
    split_ifs at hrun with hhalt
    have hout := (htm (undelimit w)).1.output_eq_of_halted hhalt
    simp only [encBits_apply] at hout
    rw [← Option.some.inj hrun, hout, cnfDecoder.decode_enc] at hchk
    exact Q.mem (undelimit w) ⟨SAT.assignment (Q (undelimit w)) (dropDelimited w), hchk.2⟩

/-! ### Part 3: Shared guarded evaluation and polynomial clock/witness bounds -/

private def evalIfSound (d : Desc) (π : List Bool) (b : ℕ) (ok : Bool) : CNF ℕ :=
  let res := runWord d π b
  if decide (π.length ≤ b) && ok && res.isSome &&
      decide (encCNF (cnfDecoder.decode (res.getD [])) = res.getD []) then
    cnfDecoder.decode (res.getD [])
  else [[]]

private theorem computableInPolyTime_evalIfSound {α : Type} {enc : α ↪ List Bool}
    {d : α → Desc} {π : α → List Bool} {b : α → ℕ} {ok : α → Bool}
    (hd : ComputableInPolyTime d enc eDesc) (hπ : ComputableInPolyTime π enc encBits)
    (hb : ComputableInPolyTime b enc encUnary) (hok : ComputableInPolyTime ok enc encBool) :
    ComputableInPolyTime (fun a => evalIfSound (d a) (π a) (b a) (ok a)) enc encCNF := by
  unfold evalIfSound
  realize_ppt

private theorem evalIfSound_mem_UNSAT {d : Desc} {π : List Bool} {b : ℕ} {ok : Bool}
    (hok : ok = true → encDescBudget ⟨d, b⟩ ∈ GoodDesc) : evalIfSound d π b ok ∈ UNSAT := by
  dsimp only [evalIfSound]
  split_ifs with hcond
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    obtain ⟨⟨⟨hπ, hok'⟩, hsome⟩, hcan⟩ := hcond
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 hsome
    rw [ho, Option.getD_some] at hcan ⊢
    exact unsat_of_mem_GoodDesc (hok hok') (by simpa only [descBudgetDecoder.decode_enc] using hπ)
      (by simpa only [descBudgetDecoder.decode_enc] using ho) hcan
  · exact empty_clause_mem_UNSAT

private theorem evalIfSound_eq {d : Desc} {π : List Bool} {b : ℕ} {ok : Bool} {φ : CNF ℕ}
    (hπ : π.length ≤ b) (hok : ok = true) (hrun : runWord d π b = some (encCNF φ)) :
    evalIfSound d π b ok = φ := by
  simp [evalIfSound, hπ, hok, hrun, cnfDecoder.decode_enc]

private theorem exp_length_encDescBudget_le_eval (c₁ c₂ k : ℕ) (d : Desc) (bp : Polynomial ℕ)
    (n : ℕ) :
    c₁ * 2 ^ (k * (encDescBudget ⟨d, bp.eval n⟩).length) + c₂ ≤
      (Polynomial.C (c₁ * 2 ^ (k * (2 * (eDesc d).length + 1))) * (2 * bp + 1) ^ k +
        Polynomial.C c₂).eval n := by
  set b := bp.eval n
  have h2b : 2 ^ (encNat b).length ≤ 2 * b + 1 := by
    by_cases hb : b = 0
    · simp [hb, encNat_apply]
    · exact (Nat.pow_le_pow_right (by omega) (length_encNat_le_log2 le_rfl)).trans <| by
        rw [pow_succ']
        have := Nat.log2_self_le hb
        omega
  have hpow : 2 ^ (k * (encDescBudget ⟨d, b⟩).length) ≤
      2 ^ (k * (2 * (eDesc d).length + 1)) * (2 * b + 1) ^ k := by
    rw [encDescBudget_apply, length_encProd]
    dsimp only
    rw [Nat.mul_add, pow_add, show 2 ^ (k * (encNat b).length) = (2 ^ (encNat b).length) ^ k by
      rw [Nat.mul_comm, pow_mul]]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2b k)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_ofNat, Polynomial.eval_one, mul_assoc]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left c₁ hpow) c₂

private theorem range_eq_UNSAT_of_sound_of_sim {f : List Bool → CNF ℕ}
    (hsound : ∀ y, f y ∈ UNSAT)
    (hsim : ∀ π : List Bool, ∃ y : List Bool, f y = unsatExhaustive π) :
    Set.range f = UNSAT :=
  Set.Subset.antisymm (fun _ ⟨y, hy⟩ => hy ▸ hsound y) fun _ hφ =>
    let ⟨π, hπ⟩ := unsatExhaustive.exists_eq hφ
    let ⟨y, hy⟩ := hsim π
    ⟨y, hy.trans hπ⟩

/-! ### Part 4: Optimal proof system for `UNSAT` from `NE = coNE` -/

/-- **Krajíček–Pudlák (1989) optimal proof system sufficiency** [KrajicekPudlak1989]: if `NE` is
closed under complement (`NE = coNE`), then there exists an optimal Cook–Reckhow proof system for
`UNSAT` (formalized for unsatisfiable CNF formulas `UNSAT` matching
`CslibFrontier/Computability/Complexity/ProofSystem/Optimal.lean`, rather than `TAUT` as in
[KrajicekPudlak1989]). -/
theorem exists_isOptimal_UNSAT_of_NE_eq_coNE
    (h : ∀ A : Set (List Bool), A ∈ NE encBits → Aᶜ ∈ NE encBits) :
    ∃ P : ProofSystem encCNF UNSAT, P.IsOptimal := by
  obtain ⟨k, hk⟩ := mem_NE_iff.mp (h BadDesc BadDesc_mem_NE)
  obtain ⟨V, c, hVO, hVspec⟩ := exists_verifier_of_mem_NTIME hk
  have hV : ComputableInPolyTime V (encProd encBits encBits) encBool :=
    hVO.computableInPolyTime (PolyBounded.of_forall_le 1 1 fun _ => by simp)
      (PolyBounded.of_forall_le 1 1 fun _ => by simp)
  let eval : List Bool → CNF ℕ := fun y =>
    let p := optProofDecoder.decode y
    let z := encDescBudget ⟨p.desc, p.budget⟩
    evalIfSound p.desc p.proof p.budget
      (!decide (p.witness.length < c * 2 ^ (k * z.length) + c) && V (z, p.witness))
  have hcomp : ComputableInPolyTime eval encBits encCNF := by
    dsimp only [eval]
    apply computableInPolyTime_evalIfSound <;> realize_ppt
  have hsound : ∀ y, eval y ∈ UNSAT := fun y => evalIfSound_mem_UNSAT fun hok => by
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hok
    exact (hVspec _ _ hok.1).mpr ⟨_, rfl, hok.2⟩
  have hsim : ∀ Q : ProofSystem encCNF UNSAT, ∃ p : Polynomial ℕ, ∀ π : List Bool,
      ∃ y : List Bool, eval y = Q π ∧ y.length ≤ p.eval π.length := by
    intro Q
    obtain ⟨d, cQ, eQ, hrunQ, hGoodQ⟩ := exists_desc_of_proofSystem Q
    let D0 := (eDesc d).length
    let bp : Polynomial ℕ := Polynomial.X + Polynomial.C cQ * (Polynomial.X + 1) ^ eQ
    let wp : Polynomial ℕ :=
      Polynomial.C (c * 2 ^ (k * (2 * D0 + 1))) * (2 * bp + 1) ^ k + Polynomial.C c
    refine ⟨Polynomial.C (2 * D0 + 1) + (2 * Polynomial.X + 1) + (2 * bp + 1) + wp, fun π => ?_⟩
    set b := bp.eval π.length
    obtain ⟨w, hwlen, hVw⟩ := (hVspec (encDescBudget ⟨d, b⟩) _ le_rfl).mp (hGoodQ b)
    refine ⟨encOptProof ⟨d, π, b, w⟩, ?_, ?_⟩
    · simp only [eval, optProofDecoder.decode_enc]
      exact evalIfSound_eq (by simp [b, bp])
        (by simp only [hwlen, encBits_apply, lt_self_iff_false, decide_false, Bool.not_false,
          hVw, Bool.and_self])
        (hrunQ π b (by simp [b, bp]))
    · have hL_le : c * 2 ^ (k * (encDescBudget ⟨d, b⟩).length) + c ≤ wp.eval π.length :=
        exp_length_encDescBudget_le_eval c c k d bp π.length
      have hylen : (encOptProof ⟨d, π, b, w⟩).length =
          2 * D0 + 1 + (2 * π.length + 1 + (2 * b + 1 + w.length)) := by
        simp [encOptProof_apply, D0]
      simp only [encBits_apply] at hwlen
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      omega
  exact ⟨⟨eval, hcomp, range_eq_UNSAT_of_sound_of_sim hsound fun π =>
    ((hsim unsatExhaustive).choose_spec π).imp fun _ h => h.1⟩, hsim⟩

/-! ### Part 5: p-Optimal proof system for `UNSAT` from `E = NE` -/

private theorem exists_desc_decider_of_mem_E {A : Set (List Bool)} (hA : A ∈ E encBits) :
    ∃ (d : Desc) (c₁ c₂ k : ℕ),
      (∀ z t, runBool d z t = some true → z ∈ A) ∧
      (∀ z ∈ A, ∀ t, c₁ * 2 ^ (k * z.length) + c₂ ≤ t → runBool d z t = some true) := by
  obtain ⟨k, c₁, c₂, hdec⟩ := mem_E_iff.mp hA
  obtain ⟨f, ⟨m, State, hfin, tm, htm⟩, hf⟩ := decidableInTimeAndSpace_iff.mp hdec
  let _ : Fintype State := Fintype.ofFinite State
  let eS : State ↪ ℕ := (Fintype.equivFin State).toEmbedding.trans Fin.valEmbedding
  refine ⟨desc eS eBit tm, c₁, c₂, k, fun z t ht => ?_, fun z hz t ht => ?_⟩
  · rw [runBool_eq_some_iff, universal_desc, Prod.mk.injEq, Option.isNone_iff_eq_none] at ht
    have hout := (htm z).1.output_eq_of_halted ht.2
    simp only [encBits_apply] at hout
    rw [hout] at ht
    exact (hf z).mpr (eBit.injective (List.singleton_injective ht.1))
  · obtain ⟨hhalt, hout⟩ := (htm z).runFrom_of_le ht
    simp only [encBits_apply] at hhalt hout
    rw [runBool_eq_some_iff, universal_desc, hout, hhalt, (hf z).mp hz]
    rfl

/-- **Krajíček–Pudlák (1989) p-optimal proof system sufficiency** [KrajicekPudlak1989]: if
`E = NE`, then there exists a p-optimal Cook–Reckhow proof system for `UNSAT` (formalized for
unsatisfiable CNF formulas `UNSAT` matching
`CslibFrontier/Computability/Complexity/ProofSystem/Optimal.lean`, rather than `TAUT` as in
[KrajicekPudlak1989]). -/
theorem exists_isPOptimal_UNSAT_of_E_eq_NE (h : E encBits = NE encBits) :
    ∃ P : ProofSystem encCNF UNSAT, P.IsPOptimal := by
  obtain ⟨dGood, c₁, c₂, k, hGood_sound, hGood_complete⟩ :=
    exists_desc_decider_of_mem_E (compl_mem_E (h.symm ▸ BadDesc_mem_NE))
  let eval : List Bool → CNF ℕ := fun y =>
    let p := pOptProofDecoder.decode y
    evalIfSound p.desc p.proof p.budget
      (decide (runBool dGood (encDescBudget ⟨p.desc, p.budget⟩) p.clock = some true))
  have hcomp : ComputableInPolyTime eval encBits encCNF := by
    dsimp only [eval]
    apply computableInPolyTime_evalIfSound <;> realize_ppt
  have hsound : ∀ y, eval y ∈ UNSAT := fun y => evalIfSound_mem_UNSAT fun hok =>
    hGood_sound _ _ (of_decide_eq_true hok)
  have hpsim : ∀ Q : ProofSystem encCNF UNSAT, ∃ t : List Bool → List Bool,
      ComputableInPolyTime t encBits encBits ∧ ∀ π : List Bool, eval (t π) = Q π := by
    intro Q
    obtain ⟨d, cQ, eQ, hrunQ, hGoodQ⟩ := exists_desc_of_proofSystem Q
    let bp : Polynomial ℕ := Polynomial.X + Polynomial.C cQ * (Polynomial.X + 1) ^ eQ
    let cp : Polynomial ℕ :=
      Polynomial.C (c₁ * 2 ^ (k * (2 * (eDesc d).length + 1))) * (2 * bp + 1) ^ k + Polynomial.C c₂
    refine ⟨fun π => encPOptProof ⟨d, π, bp.eval π.length, cp.eval π.length⟩,
      ComputableInPolyTime.encoding_comp <| encPOptProof_mk_polyTime (.const d) .id'
        ((ComputableInPolyTime.unary_eval bp).comp .length_bits)
        ((ComputableInPolyTime.unary_eval cp).comp .length_bits), fun π => ?_⟩
    simp only [eval, pOptProofDecoder.decode_enc]
    exact evalIfSound_eq (by simp [bp])
      (decide_eq_true (hGood_complete _ (hGoodQ _) _ (exp_length_encDescBudget_le_eval ..)))
      (hrunQ π _ (by simp [bp]))
  exact ⟨⟨eval, hcomp, range_eq_UNSAT_of_sound_of_sim hsound fun π =>
    ⟨_, (hpsim unsatExhaustive).choose_spec.2 π⟩⟩, hpsim⟩

end Cslib.Complexity.ProofSystem
