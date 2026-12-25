/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BonehBoyenIBE
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.CloseTo
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Crypto.Computational.BonehBoyenIBE.Efficiency
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Selective-identity security of Boneh–Boyen `BB₁` from Decision BDH

This module formalizes an **unregistered selective-identity reduction step** for the word-level
Boneh–Boyen scheme `bb1WordIBE` (`Cslib.Crypto.Encryption.IBESelectiveOn`, [BonehShoup2023],
Definition 15.11) under the Decision Bilinear Diffie–Hellman assumption
(`Cslib.Crypto.PairingGroupFamily.DecisionBDH`), for a PPT group generator and a polynomial-time
`G_T` membership test (after [BonehBoyen2004]; full adaptive/symmetric-pairing verification and
primary-source theorem-level registration remain tracked in #5739).

## Proof structure

For a selective adversary and each challenge bit, the reduction `bb1SelectiveToDBDH` (defined in
`Cslib.Crypto.BonehBoyenIBE`) receives
`(α • g₀, α • g₁, β • g₀, γ • g₁, z)`, publishes `(u₁, h₁, T) = (α • g₁, δ • g₁ - id* • u₁,
e(β • g₀, α • g₁))`, answers key queries for `id ≠ id*` with keys of randomness `r - β (id - id*)⁻¹`
and encrypts the challenge as `(γ • g₁, δ • γ • g₁, z + m)`.

1. Both games are expressed as averages of a single logging-oracle experiment (`bb1Exp`) after
   setup, against different key oracles, public keys, and challenge laws.
2. In the real Decision BDH world, the simulation matches the real game up to the sampling slack of
   `PrimeOrderGroupFamily.sampleExp` (`5 / 2 ^ n` for master and challenge exponents plus
   `2 / 2 ^ n` per key query). Queries for the target identity are masked to the empty word on
   both sides without changing the experiment outcome, because any logged target query is rejected.
3. In the random world, `z + m` is uniform for both admissible messages, so the two reductions have
   the same law (`dbdhRandomGame_bb1SelectiveToDBDH_false_eq_true`).
4. `advantage_bb1WordIBE_le_of_queryBounds` and `exists_bb1QueryBounds_of_isPPT`: the pointwise
   query-cap inequality for explicit stage caps `(Q₁, Q₂)` and uniform polynomial query-cap
   extraction for strict-PPT selective adversaries, feeding `exists_advantage_bb1WordIBE_le`
   (`adv ≤ dbdh₀ + dbdh₁ + 2 p(n) / 2 ^ n`).
5. `ibeSelectiveOn_bb1WordIBE`: the asymptotic theorem, combining the concrete bound with the
   reduction efficiency theorem `isPPT_bb1SelectiveToDBDH` from
   `CslibFrontier.Crypto.Computational.BonehBoyenIBE.Efficiency`.

## Main results

* `ibeSelectiveOn_bb1WordIBE`: unregistered selective-identity security step showing
  `Encryption.IBESelectiveOn` of `bb1WordIBE` under `PairingGroupFamily.DecisionBDH` and an
  explicit PPT membership predicate `isElemT` ([BonehShoup2023], Definition 15.11, p. 647, and
  Attack Game 15.8, pp. 649–650; after [BonehBoyen2004], tracking #5739).
* `advantage_bb1WordIBE_le_of_queryBounds`: pointwise selective-to-Decision-BDH inequality for
  explicit stage query caps `(Q₁, Q₂)`.
* `exists_bb1QueryBounds_of_isPPT`: uniform polynomial stage-1 and stage-2 oracle query caps for a
  strict-PPT selective `BB₁` adversary.
* `exists_advantage_bb1WordIBE_le`: existential polynomial-slack Decision BDH reduction bound.

## Deviations from [BonehBoyen2004]

* The scheme is written over an asymmetric pairing `G₀ × G₁ → G_T` with keys in `G₀ × G₀` and
  ciphertexts in `G₁ × G₁ × G_T`, so that every simulated value is computable from the Decision
  BDH tuple of `PairingGroupFamily.DBDHInput`; the source uses a symmetric pairing.
* Exponents are drawn by `sampleExp`, within `1 / 2 ^ n` of uniform each, so the reduction loses
  an additive negligible term; the source assumes exact uniform sampling.
* Identities are canonical binary words of elements of `ZMod q` (`isCanonicalIdWord`), and
  messages are words admitted by the membership test `isElemT`, as required by the word-level game
  `Encryption.privateIBEGameOn`, which compares identities as words.

## References

* [D. Boneh, X. Boyen, *Efficient Selective-ID Secure Identity-Based Encryption Without Random
  Oracles*, EUROCRYPT 2004][BonehBoyen2004].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 15.4, 15.6.1–15.6.2, and 15.6.3.2.
-/

public section

namespace Cslib.Crypto.BonehBoyenIBE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### Logging oracles and runs -/

section Generic

variable {β : Type}

/-- A key oracle on words, at the `PMF` level, with the log of queried words as its state. -/
private abbrev KeyOracle : Type :=
  Unit × List Bool → List (List Bool) → PMF (List Bool × List (List Bool))

/-- The oracle logs every queried word. -/
private def KeyOracle.IsLogging (O : KeyOracle) : Prop :=
  ∀ q s a s', (a, s') ∈ (O q s).support → s' = q.2 :: s

/-- **Masking a logged query.** Two logging oracles that agree on every word other than `x` give
the same law to any continuation that agrees off logs containing `x` and rejects on them. -/
private theorem runWith_bind_eq_of_agree {O O' : KeyOracle} (hO : O.IsLogging) (hO' : O'.IsLogging)
    (x : List Bool) (hagree : ∀ q s, q.2 ≠ x → O q s = O' q s)
    {K K' : β × List (List Bool) → PMF Bool} (hKK' : ∀ b l, x ∉ l → K (b, l) = K' (b, l))
    (hK : ∀ b l, x ∈ l → K (b, l) true = 0)
    (hK' : ∀ b l, x ∈ l → K' (b, l) true = 0)
    (prog : FunctionOracleComp Unit β) (s : List (List Bool)) :
    (ProbOracleComp.runWith O prog s).bind K = (ProbOracleComp.runWith O' prog s).bind K' := by
  have hid : ProbOracleComp.IdenticalUntilBad O O' (fun l => x ∈ l) :=
    OracleComp.IdenticalUntilBad.probOracleComp
      { agree := fun q s _ a s' hs' => by
          by_cases hq : q.2 = x
          · rw [(PMF.apply_eq_zero_iff _ _).2 fun h =>
                hs' (hq ▸ hO q s a s' h ▸ List.mem_cons_self),
              (PMF.apply_eq_zero_iff _ _).2 fun h =>
                hs' (hq ▸ hO' q s a s' h ▸ List.mem_cons_self)]
          · rw [hagree q s hq]
        absorb_first := fun q s hs r hr => hO q s r.1 r.2 hr ▸ List.mem_cons_of_mem _ hs
        absorb_second := fun q s hs r hr => hO' q s r.1 r.2 hr ▸ List.mem_cons_of_mem _ hs }
  refine PMF.ext_bool ?_
  simp only [PMF.bind_apply]
  refine tsum_congr fun ⟨b, l⟩ => ?_
  by_cases hl : x ∈ l
  · simp only [hK b l hl, hK' b l hl, mul_zero]
  · rw [hid.run_apply prog s b l hl, hKK' b l hl]

end Generic

/-! ### The selective experiment after setup -/

section Experiment

/-- First challenge message of a message-stage run output. -/
private abbrev bb1OutMsg₀ {L S : Type} (out : Encryption.ChoiceOut L × S) : L :=
  out.1.msg₀

/-- Second challenge message of a message-stage run output. -/
private abbrev bb1OutMsg₁ {L S : Type} (out : Encryption.ChoiceOut L × S) : L :=
  out.1.msg₁

/-- State passed from the message stage to the guessing stage. -/
private abbrev bb1OutState {L S : Type} (out : Encryption.ChoiceOut L × S) : List Bool :=
  out.1.state

variable (A : Encryption.SelectiveIBEAdversaryOf (List Bool))

/-- The selective-identity experiment after the target identity word `t`, the target state `st`
and the master public key word `mpk` are fixed: run the message stage against the key oracle `O`
from the empty log; if `vcheck` admits the two messages, draw the challenge from `ctDist` on the
message of pair `bit`, run the guessing stage with the same log and return the guess when `t` was
not queried. -/
private noncomputable def bb1Exp (O : KeyOracle) (n : ℕ) (st mpk t : List Bool)
    (vcheck : List Bool → List Bool → Bool) (ctDist : List Bool → PMF (List Bool))
    (bit : Bool) : PMF Bool :=
  (ProbOracleComp.runWith O (A.choose n st mpk) []).bind fun out₁ =>
    if vcheck (bb1OutMsg₀ out₁) (bb1OutMsg₁ out₁) then
      (ctDist (if bit then (bb1OutMsg₁ out₁) else (bb1OutMsg₀ out₁))).bind fun ct =>
        (ProbOracleComp.runWith O (A.guess n (bb1OutState out₁) ct) out₁.2).map fun out₂ =>
          out₂.1 && !(out₂.2.contains t)
    else PMF.pure false

/-- An experiment that admits no messages rejects. -/
private theorem bb1Exp_of_vcheck_false (O : KeyOracle) (n : ℕ) (st mpk t : List Bool)
    {vcheck : List Bool → List Bool → Bool} (hv : ∀ m₀ m₁, vcheck m₀ m₁ = false)
    (ctDist : List Bool → PMF (List Bool)) (bit : Bool) :
    bb1Exp A O n st mpk t vcheck ctDist bit = PMF.pure false := by
  simp only [bb1Exp, hv, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]

/-- **Masking the target query**: logging key oracles that agree off the target word give the same
experiment, since a run that queries the target is rejected. -/
private theorem bb1Exp_eq_of_agree {O O' : KeyOracle} (hO : O.IsLogging) (hO' : O'.IsLogging)
    (n : ℕ) (st mpk t : List Bool) (hagree : ∀ q s, q.2 ≠ t → O q s = O' q s)
    (vcheck : List Bool → List Bool → Bool) (ctDist : List Bool → PMF (List Bool))
    (bit : Bool) :
    bb1Exp A O n st mpk t vcheck ctDist bit = bb1Exp A O' n st mpk t vcheck ctDist bit := by
  have hrej {O₀ : KeyOracle} (hO₀ : O₀.IsLogging) (out : Encryption.ChoiceOut (List Bool))
      (l : List (List Bool)) (hl : t ∈ l) :
      (if vcheck out.msg₀ out.msg₁ then
        (ctDist (if bit then out.msg₁ else out.msg₀)).bind fun ct =>
          (ProbOracleComp.runWith O₀ (A.guess n out.state ct) l).map fun out₂ =>
            out₂.1 && !(out₂.2.contains t)
      else PMF.pure false) true = 0 := by
    rw [PMF.apply_eq_zero_iff]
    split
    · simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, not_exists, not_and]
      rintro ct - ⟨b, s'⟩ hr heq
      have hmem := ProbOracleComp.runWith_invariant O₀ (fun s => t ∈ s)
        (fun q s hs a s' h => hO₀ q s a s' h ▸ List.mem_cons_of_mem _ hs) _ l hl b s' hr
      simp [hmem] at heq
    · simp
  refine runWith_bind_eq_of_agree hO hO' t hagree (fun out l _ => ?_) (hrej hO) (hrej hO') _ _
  refine congrArg (if vcheck out.msg₀ out.msg₁ then · else PMF.pure false)
    (congrArg _ (funext fun ct => ?_))
  simp only [← PMF.bind_pure_comp]
  exact runWith_bind_eq_of_agree hO hO' t hagree (fun _ _ _ => rfl)
    (fun _ _ hl => by simp [hl]) (fun _ _ hl => by simp [hl]) _ _

/-- Replacing the challenge distribution by one within `ε` on every message changes the experiment
by at most `ε`. -/
private theorem closeTo_bb1Exp_ct (O : KeyOracle) (n : ℕ) (st mpk t : List Bool)
    (vcheck : List Bool → List Bool → Bool) {ct₁ ct₂ : List Bool → PMF (List Bool)}
    {ε : ℝ≥0∞} (h : ∀ m, CloseTo (ct₁ m) (ct₂ m) ε) (bit : Bool) :
    CloseTo (bb1Exp A O n st mpk t vcheck ct₁ bit) (bb1Exp A O n st mpk t vcheck ct₂ bit) ε := by
  refine CloseTo.bind_right _ fun out₁ _ => ?_
  by_cases hv : vcheck (bb1OutMsg₀ out₁) (bb1OutMsg₁ out₁) = true
  · simpa only [hv, ↓reduceIte] using (h _).bind_left _
  · simpa only [ite_eq_right hv] using (CloseTo.refl _).mono zero_le

/-- **Changing the key oracle.** Oracles within `ε` on every query change the experiment by at
most `(Q₁ + Q₂) * ε`, for query bounds `Q₁` of the message stage and `Q₂` of every supported run of
the guessing stage. -/
private theorem closeTo_bb1Exp_oracle {O₁ O₂ : KeyOracle} {ε : ℝ≥0∞}
    (h : ∀ q s, CloseTo (O₁ q s) (O₂ q s) ε) (n : ℕ) (st mpk t : List Bool)
    (vcheck : List Bool → List Bool → Bool) (ctDist : List Bool → PMF (List Bool)) (bit : Bool)
    {Q₁ Q₂ : ℕ} (hQ₁ : ProbOracleComp.IsQueryBounded (A.choose n st mpk) Q₁)
    (hQ₂ : ∀ out₁ ∈ (ProbOracleComp.runWith O₁ (A.choose n st mpk) []).support,
      vcheck (bb1OutMsg₀ out₁) (bb1OutMsg₁ out₁) = true →
        ∀ ct ∈ (ctDist (if bit then (bb1OutMsg₁ out₁) else (bb1OutMsg₀ out₁))).support,
          ProbOracleComp.IsQueryBounded (A.guess n (bb1OutState out₁) ct) Q₂) :
    CloseTo (bb1Exp A O₁ n st mpk t vcheck ctDist bit) (bb1Exp A O₂ n st mpk t vcheck ctDist bit)
      ((Q₁ + Q₂ : ℕ) * ε) := by
  refine (((ProbOracleComp.closeTo_runWith_of_isQueryBounded h hQ₁ []).symm.bind (δ := Q₂ * ε)
    fun out₁ hout => ?_).symm).mono (by rw [Nat.cast_add, add_mul])
  by_cases hv : vcheck (bb1OutMsg₀ out₁) (bb1OutMsg₁ out₁) = true
  · simpa only [hv, ↓reduceIte] using CloseTo.bind_right _ fun ct hct =>
      ((ProbOracleComp.closeTo_runWith_of_isQueryBounded h (hQ₂ out₁ hout hv ct hct) _).map _).symm
  · simpa only [ite_eq_right hv] using (CloseTo.refl _).mono zero_le

/-- A challenge drawn as `F γ m` from an independent `γ ← μ` can be drawn before the experiment. -/
private theorem bb1Exp_map_ct {Γ : Type} (O : KeyOracle) (n : ℕ) (st mpk t : List Bool)
    (vcheck : List Bool → List Bool → Bool) (μ : PMF Γ) (F : Γ → List Bool → List Bool)
    (bit : Bool) :
    bb1Exp A O n st mpk t vcheck (fun m => μ.map fun γ => F γ m) bit =
      μ.bind fun γ => bb1Exp A O n st mpk t vcheck (fun m => PMF.pure (F γ m)) bit := by
  simp only [bb1Exp]
  pmf_swap with out₁
  by_cases hv : vcheck (bb1OutMsg₀ out₁) (bb1OutMsg₁ out₁) = true
  · simp only [hv, ↓reduceIte, Function.comp_def, PMF.bind_map, PMF.pure_bind]
  · simp only [ite_eq_right hv, PMF.bind_const]

/-- An experiment whose challenge law is the same on every admitted pair does not depend on the
challenge bit. -/
private theorem bb1Exp_bit_eq (O : KeyOracle) (n : ℕ) (st mpk t : List Bool)
    (vcheck : List Bool → List Bool → Bool) (ctDist : List Bool → PMF (List Bool))
    (h : ∀ m₀ m₁, vcheck m₀ m₁ = true → ctDist m₀ = ctDist m₁) :
    bb1Exp A O n st mpk t vcheck ctDist false = bb1Exp A O n st mpk t vcheck ctDist true := by
  simp only [bb1Exp]
  refine congrArg _ (funext fun out₁ => ?_)
  by_cases hv : vcheck (bb1OutMsg₀ out₁) (bb1OutMsg₁ out₁) = true
  · simp only [hv, ↓reduceIte, Bool.false_eq_true, h _ _ hv]
  · simp only [ite_eq_right hv]

end Experiment

/-! ### The real game as an average of experiments -/

section Real

variable (P : PairingGroupFamily)

/-- The word `(d, sk₀, sk₁)` of a typed secret key. -/
private def bb1SKEnc (d : P.G₀.Desc) (sk : BB1SK P d) : List Bool :=
  encBB1SK P (d, P.G₀.encode d sk.sk₀, P.G₀.encode d sk.sk₁)

/-- The real key oracle of `bb1WordIBE` at the master secret key `msk`, at the `PMF` level. -/
private noncomputable def bb1RealOracle (n : ℕ) (d : P.G₀.Desc) (msk : BB1MSK P d) : KeyOracle :=
  fun q s =>
    if isCanonicalIdWord (P.G₀.order d) q.2 then
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun r : ℕ =>
        (bb1SKEnc P d (bb1SecretKey P msk (ofBits q.2) (r : ZMod (P.G₀.order d))), q.2 :: s)
    else PMF.pure ([], q.2 :: s)

/-- The real key oracle logs every query. -/
private theorem bb1RealOracle_isLogging (n : ℕ) (d : P.G₀.Desc) (msk : BB1MSK P d) :
    (bb1RealOracle P n d msk).IsLogging := by
  intro q s a s' hr
  simp only [bb1RealOracle] at hr
  split_ifs at hr
  · obtain ⟨_, -, h⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact (Prod.mk.inj h).2.symm
  · exact (Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 hr)).2

/-- The key oracle of `bb1WordIBE` at an honest master secret key word is `bb1RealOracle`. -/
private theorem eval_ibeKeyOracle_bb1WordIBE (P : BiDecodablePairingGroupFamily)
    (gen : ℕ → ProbComp P.G₀.Desc) (n : ℕ) (d : P.G₀.Desc) (a b δ : ℕ)
    (q : Unit × List Bool) (s : List (List Bool)) :
    ProbComp.eval (Encryption.ibeKeyOracle (bb1WordIBE P gen) n
        (encBB1MSK P.toPairingGroupFamily (d, a, b, δ)) q s) =
      bb1RealOracle P.toPairingGroupFamily n d ⟨(a : ZMod (P.G₀.order d)),
        (b : ZMod (P.G₀.order d)), (δ : ZMod (P.G₀.order d))⟩ q s := by
  change ProbComp.eval ((Encryption.ibeKeyOracle (bb1WordIBE P gen) n
    (encBB1MSK P.toPairingGroupFamily (d, a, b, δ)) q).run s) = _
  rw [Encryption.run_ibeKeyOracle]
  simp only [bb1WordIBE, Function.partialInv_left (encBB1MSK P.toPairingGroupFamily).injective,
    bb1RealOracle]
  split_ifs
  · simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.bind_map]
    rfl
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]

end Real

/-! ### Typed normal forms -/

section Typed

variable (P : PairingGroupFamily)

private theorem natCast_bb1DiffNat {q : ℕ} [NeZero q] (w t : List Bool) :
    (bb1DiffNat q w t : ZMod q) = (ofBits w : ZMod q) - ofBits t := by
  rw [bb1DiffNat, ZMod.natCast_mod, Nat.cast_add, ZMod.natCast_mod, ZMod.natCast_sub_mod_eq_neg]
  ring

/-- The master public key word of a typed master secret key. -/
private def bb1MPKWordZ (d : P.G₀.Desc) (msk : BB1MSK P d) : List Bool :=
  encBB1MPK P (d, P.G₁.encode d (bb1MPKOf P msk).u₁, P.G₁.encode d (bb1MPKOf P msk).h₁,
    P.GT.encode d (bb1MPKOf P msk).targetT)

/-- The challenge word of the message word `m` to the identity word `t` with typed randomness
`γ`, under the typed master secret key `msk`. -/
private def bb1CTWordZ (d : P.G₀.Desc) (msk : BB1MSK P d) (t : List Bool)
    (γ : ZMod (P.G₀.order d)) (m : List Bool) : List Bool :=
  encBB1CT (P.G₁.encode d (γ • P.G₁.generator d),
    P.G₁.encode d (γ • ((ofBits t : ZMod (P.G₀.order d)) • (bb1MPKOf P msk).u₁ +
      (bb1MPKOf P msk).h₁)),
    P.GT.add (d, P.GT.encode d (γ • (bb1MPKOf P msk).targetT), m))

/-- The `G_T` messages admitted under an honest public key word, for one identity word. -/
private theorem bb1Valid_mpkWordZ (isElemT : P.G₀.Desc × List Bool → Bool) (n : ℕ) (d : P.G₀.Desc)
    (msk : BB1MSK P d) (t m₀ m₁ : List Bool) :
    bb1Valid P isElemT n (bb1MPKWordZ P d msk) (t, m₀) (t, m₁) =
      (isCanonicalIdWord (P.G₀.order d) t && (isElemT (d, m₀) && isElemT (d, m₁))) := by
  simp only [bb1Valid, bb1MPKWordZ, Function.partialInv_left (encBB1MPK P).injective,
    beq_self_eq_true, Bool.true_and, Bool.and_assoc]

/-- The simulated public key word is the honest public key word of `(α, β, δ - id* * α)`. -/
private theorem bb1SimMPKWord_eq (d : P.G₀.Desc) (α β : ZMod (P.G₀.order d))
    (s : ℕ) (t : List Bool) :
    bb1SimMPKWord P d (P.G₁.encode d (α • P.G₁.generator d))
        (P.G₀.encode d (β • P.G₀.generator d)) s t =
      bb1MPKWordZ P d ⟨α, β, (s : ZMod (P.G₀.order d)) - (ofBits t : ZMod (P.G₀.order d)) * α⟩ := by
  simp only [bb1SimMPKWord, bb1MPKWordZ, bb1MPKOf, P.G₁.smul_encode, P.G₁.add_encode,
    P.pairEncoded_encode, P.pair_smul_generator_smul_generator, ZMod.natCast_sub_mod_eq_neg]
  exact congrArg₂ (fun x y => encBB1MPK P (d, _, P.G₁.encode d x, P.GT.encode d (y • _)))
    (by module) (mul_comm β α)

/-- The simulated challenge word on `(γ • g₁, (α * β * γ) • g_T)` is the honest challenge word
with randomness `γ` under `(α, β, δ - id* * α)`. -/
private theorem bb1SimCTWord_eq (d : P.G₀.Desc) (α β γ : ZMod (P.G₀.order d)) (s : ℕ)
    (t m : List Bool) :
    bb1SimCTWord P d (P.G₁.encode d (γ • P.G₁.generator d))
        (P.GT.encode d ((α * β * γ) • P.GT.generator d)) m s =
      bb1CTWordZ P d ⟨α, β, (s : ZMod (P.G₀.order d)) - (ofBits t : ZMod (P.G₀.order d)) * α⟩
        t γ m := by
  simp only [bb1SimCTWord, bb1CTWordZ, bb1MPKOf, P.G₁.smul_encode]
  exact congrArg₂ (fun x y => encBB1CT (_, P.G₁.encode d x, P.GT.add (d, P.GT.encode d y, m)))
    (by module) (by module)

/-- The simulated key oracle in typed form, under the master secret key `msk` of the simulated
public key: a canonical identity word `w ≠ t` gets the real key for `w` with randomness
`r - β * (id - id*)⁻¹`, for `r` drawn by `sampleExp`. -/
private noncomputable def bb1SimOracleZ (n : ℕ) (d : P.G₀.Desc) (msk : BB1MSK P d) (t : List Bool) :
    KeyOracle := fun q s =>
  if isCanonicalIdWord (P.G₀.order d) q.2 && !(q.2 == t) then
    (ProbComp.eval (P.G₀.sampleExp n d)).map fun r : ℕ =>
      (bb1SKEnc P d (bb1SecretKey P msk (ofBits q.2) ((r : ZMod (P.G₀.order d)) -
        msk.β * ((ofBits q.2 : ZMod (P.G₀.order d)) - ofBits t)⁻¹)), q.2 :: s)
  else PMF.pure ([], q.2 :: s)

/-- On `u₀ = α • g₀`, `v₀ = β • g₀` and the blinding exponent `b`, the simulated key for a
canonical `w ≠ id*` with randomness `r` is the real key for `w` under `(α, β, b - id* * α)` with
randomness `r - β * (id - id*)⁻¹`. -/
private theorem bb1SimKeyWord_eq (n : ℕ) (d : P.G₀.Desc) (α β : ZMod (P.G₀.order d)) (b : ℕ)
    {w t : List Bool} (hw : isCanonicalIdWord (P.G₀.order d) w = true)
    (ht : isCanonicalIdWord (P.G₀.order d) t = true) (hne : w ≠ t) (r : ℕ) :
    bb1SimKeyWord P ⟨n, d, P.G₀.encode d (α • P.G₀.generator d),
        P.G₀.encode d (β • P.G₀.generator d), b, t⟩ w r =
      bb1SKEnc P d (bb1SecretKey P ⟨α, β, (b : ZMod (P.G₀.order d)) -
        (ofBits t : ZMod (P.G₀.order d)) * α⟩ (ofBits w) ((r : ZMod (P.G₀.order d)) -
          β * ((ofBits w : ZMod (P.G₀.order d)) - ofBits t)⁻¹)) := by
  have hc : (ofBits w : ZMod (P.G₀.order d)) ≠ ofBits t :=
    fun h => hne (isCanonicalIdWord_injective hw ht h)
  simp only [bb1SimKeyWord, bb1SKEnc, bb1SecretKey, P.G₀.smul_encode, P.G₀.add_encode,
    ZMod.natCast_sub_mod_eq_neg, natCast_bb1DiffNat, Nat.cast_mul, bb1InvNat,
    PrimeOrderGroupFamily.extractNat_cast hc]
  refine congrArg₂ (fun x y => encBB1SK P (d, P.G₀.encode d x, P.G₀.encode d y)) ?_ (by module)
  simp only [smul_smul, ← add_smul]
  exact congrArg (· • P.G₀.generator d) <| by
    linear_combination (α * β) * inv_mul_cancel₀ (sub_ne_zero.2 hc)

end Typed

section RealGame

variable (P : BiDecodablePairingGroupFamily) (gen : ℕ → ProbComp P.G₀.Desc)

/-- **The real selective game** of `bb1WordIBE` as an average over the group parameters, the
target and the master secret exponents of `bb1Exp` against the real key oracle. -/
private theorem eval_bb1RealGame (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P.toPairingGroupFamily isElemT)
        (bb1WordIBE P gen) A.toAdaptive.toPrivate bit n) =
      (ProbComp.eval (gen n)).bind fun d => (ProbComp.eval (A.target n)).bind fun t =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun a =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun b =>
            (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ =>
              bb1Exp A (bb1RealOracle P.toPairingGroupFamily n d ⟨(a : ZMod (P.G₀.order d)),
                  (b : ZMod (P.G₀.order d)), (δ : ZMod (P.G₀.order d))⟩)
                n t.2 (bb1MPKWord P.toPairingGroupFamily d a b δ) t.1
                (fun m₀ m₁ => bb1Valid P.toPairingGroupFamily isElemT n
                  (bb1MPKWord P.toPairingGroupFamily d a b δ) (t.1, m₀) (t.1, m₁))
                (fun m => (ProbComp.eval (P.G₀.sampleExp n d)).map fun s : ℕ =>
                  bb1CTWordZ P.toPairingGroupFamily d ⟨(a : ZMod (P.G₀.order d)),
                    (b : ZMod (P.G₀.order d)), (δ : ZMod (P.G₀.order d))⟩ t.1
                    (s : ZMod (P.G₀.order d)) m)
                bit := by
  rw [Encryption.eval_privateIBEGameOn_toAdaptive]
  simp only [ProbComp.eval_bind]
  conv_lhs =>
    enter [2, t, 1]
    simp only [bb1WordIBE, ProbComp.eval_bind, ProbComp.eval_pure]
  simp only [PMF.bind_bind, PMF.pure_bind]
  pmf_swap with d a b δ t
  simp only [bb1Exp, ProbOracleComp.eval_run_interpret_eq_runWith, eval_ibeKeyOracle_bb1WordIBE]
  peel_binds out₁
  rw [apply_ite ProbComp.eval]
  split
  · rename_i hv
    simp only [bb1Valid, bb1MPKWord,
      Function.partialInv_left (encBB1MPK P.toPairingGroupFamily).injective,
      beq_self_eq_true, Bool.true_and, Bool.and_eq_true] at hv
    simp only [ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure,
      ProbOracleComp.eval_run_interpret_eq_runWith, eval_ibeKeyOracle_bb1WordIBE, bb1OutMsg₀,
      bb1OutMsg₁, bb1OutState, bb1WordIBE, bb1MPKWord, bb1EncryptWord, bb1CTWordZ,
      Function.partialInv_left (encBB1MPK P.toPairingGroupFamily).injective, hv.1.1,
      BiDecodablePairingGroupFamily.isElem₁, BiDecodablePairingGroupFamily.G₁Dec,
      DecodablePrimeOrderGroupFamily.isElem, P.decode₁_encode, Option.isSome_some, Bool.and_self,
      ↓reduceIte, Option.getD_some, P.G₁.smul_encode, P.G₁.add_encode, P.GT.smul_encode,
      ← PMF.bind_pure_comp]
    rfl
  · exact ProbComp.eval_pure _

end RealGame

/-! ### The Decision BDH side as an average of experiments -/

section DBDH

variable (P : PairingGroupFamily)

/-- The simulated key oracle on `u₀ = α • g₀`, `v₀ = β • g₀`, in typed form. -/
private theorem eval_bb1SimHandler (n : ℕ) (d : P.G₀.Desc) (α β : ZMod (P.G₀.order d)) (b : ℕ)
    {t : List Bool} (ht : isCanonicalIdWord (P.G₀.order d) t = true) (q : Unit × List Bool)
    (s : List (List Bool)) :
    ProbComp.eval (bb1SimHandler P ⟨n, d, P.G₀.encode d (α • P.G₀.generator d),
        P.G₀.encode d (β • P.G₀.generator d), b, t⟩ q s) =
      bb1SimOracleZ P n d ⟨α, β, (b : ZMod (P.G₀.order d)) -
        (ofBits t : ZMod (P.G₀.order d)) * α⟩ t q s := by
  simp only [bb1SimHandler, bb1SimOracleZ]
  split_ifs with h
  · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at h
    simp only [ProbComp.eval_map, bb1SimKeyWord_eq P n d α β b h.1 ht h.2]
  · rw [ProbComp.eval_pure]

/-- **The reduction as an average of experiments**: on `(α • g₀, α • g₁, β • g₀, w₁, z)`, the
distinguisher `bb1SelectiveToDBDH` runs `bb1Exp` against the typed simulated key oracle, on the
honest public key word of `(α, β, δ - id* * α)` for `δ` drawn by `sampleExp`. -/
private theorem eval_bb1SelectiveToDBDH (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (α β : ZMod (P.G₀.order d)) (w₁ : P.G₁.Carrier d) (z : P.GT.Carrier d) :
    ProbComp.eval (bb1SelectiveToDBDH P isElemT A bit n d (α • P.G₀.generator d)
        (α • P.G₁.generator d) (β • P.G₀.generator d) w₁ z) =
      (ProbComp.eval (A.target n)).bind fun t =>
        if isCanonicalIdWord (P.G₀.order d) t.1 then
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun s =>
            bb1Exp A (bb1SimOracleZ P n d ⟨α, β, (s : ZMod (P.G₀.order d)) -
                (ofBits t.1 : ZMod (P.G₀.order d)) * α⟩ t.1) n t.2
              (bb1MPKWordZ P d ⟨α, β, (s : ZMod (P.G₀.order d)) -
                (ofBits t.1 : ZMod (P.G₀.order d)) * α⟩) t.1
              (fun m₀ m₁ => isElemT (d, m₀) && isElemT (d, m₁))
              (fun m => PMF.pure (bb1SimCTWord P d (P.G₁.encode d w₁) (P.GT.encode d z) m s))
              bit
        else PMF.pure false := by
  simp only [bb1SelectiveToDBDH, ProbComp.eval_bind]
  peel_binds t
  by_cases ht : isCanonicalIdWord (P.G₀.order d) t.1 = true
  · simp only [ht, ↓reduceIte, ProbComp.eval_bind]
    peel_binds s
    simp only [bb1Exp, ProbOracleComp.eval_run_interpret_eq_runWith, bb1SimMPKWord_eq,
      eval_bb1SimHandler P n d α β s ht]
    peel_binds out₁
    rw [apply_ite ProbComp.eval]
    simp only [bb1OutMsg₀, bb1OutMsg₁, bb1OutState, ProbComp.eval_bind, ProbComp.eval_pure,
      ProbOracleComp.eval_run_interpret_eq_runWith, eval_bb1SimHandler P n d α β s ht,
      PMF.pure_bind, ← PMF.bind_pure_comp]
    rfl
  · simp only [ite_eq_right ht, ProbComp.eval_pure]

private theorem bb1SimCTWord_uniform_mask (d : P.G₀.Desc) (γ : ZMod (P.G₀.order d)) (s : ℕ)
    (x : P.GT.Carrier d) :
    ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun z =>
      bb1SimCTWord P d (P.G₁.encode d (γ • P.G₁.generator d))
        (P.GT.encode d (z • P.GT.generator d)) (P.GT.encode d x) s) =
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun z =>
        bb1SimCTWord P d (P.G₁.encode d (γ • P.G₁.generator d))
          (P.GT.encode d (z • P.GT.generator d)) (P.GT.encode d 0) s := by
  simp only [bb1SimCTWord, P.GT.add_encode, add_zero, ← PMF.bind_pure_comp, Function.comp_def]
  exact P.GT.toFamily.uniform_smul_generator_add d x fun y =>
    PMF.pure (encBB1CT (P.G₁.encode d (γ • P.G₁.generator d),
      P.G₁.smul (d, s, P.G₁.encode d (γ • P.G₁.generator d)), P.GT.encode d y))

/-- **The random Decision BDH world hides the challenge bit**: when `isElemT` admits only encoded
`G_T` elements, the uniform `z` masks both admissible messages, so the random-world experiments of
the two distinguishers coincide. -/
private theorem dbdhRandomGame_bb1SelectiveToDBDH_false_eq_true
    (isElemT : P.G₀.Desc × List Bool → Bool)
    (hT : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (setup : ℕ → PMF P.G₀.Desc) (n : ℕ) :
    P.dbdhRandomGame setup (bb1SelectiveToDBDH P isElemT A false) n =
      P.dbdhRandomGame setup (bb1SelectiveToDBDH P isElemT A true) n := by
  simp only [PairingGroupFamily.dbdhRandomGame, Game.withSetup, eval_dbdhRandomExperiment,
    eval_bb1SelectiveToDBDH]
  peel_binds d α β γ
  pmf_hoist (ProbComp.eval (A.target n))
  peel_binds t
  split_ifs
  · pmf_hoist (ProbComp.eval (P.G₀.sampleExp n d))
    peel_binds s
    simp only [← bb1Exp_map_ct]
    refine bb1Exp_bit_eq A _ _ _ _ _ _ _ fun m₀ m₁ hv => ?_
    obtain ⟨x₀, rfl⟩ := hT d m₀ (Bool.and_eq_true_iff.1 hv).1
    obtain ⟨x₁, rfl⟩ := hT d m₁ (Bool.and_eq_true_iff.1 hv).2
    rw [bb1SimCTWord_uniform_mask P d γ s x₀, bb1SimCTWord_uniform_mask P d γ s x₁]
  · rfl

end DBDH


/-! ### The real Decision BDH world simulates the real game -/

section Chain

variable (P : PairingGroupFamily)

/-- The real key oracle with the target word answered by the empty word. -/
private noncomputable def bb1MaskedOracle (n : ℕ) (d : P.G₀.Desc)
    (msk : BB1MSK P d) (t : List Bool) :
    KeyOracle := fun q s =>
  if q.2 = t then PMF.pure ([], q.2 :: s) else bb1RealOracle P n d msk q s

/-- The masked real key oracle logs every query. -/
private theorem bb1MaskedOracle_isLogging (n : ℕ) (d : P.G₀.Desc)
    (msk : BB1MSK P d) (t : List Bool) :
    (bb1MaskedOracle P n d msk t).IsLogging := by
  intro q s a s' hr
  simp only [bb1MaskedOracle] at hr
  split_ifs at hr
  · simp_all
  · exact bb1RealOracle_isLogging P n d msk q s a s' hr

private theorem closeTo_sampleExp_map {α : Type} (n : ℕ) (d : P.G₀.Desc)
    (f : ZMod (P.G₀.order d) → α) :
    CloseTo ((ProbComp.eval (P.G₀.sampleExp n d)).map fun r : ℕ => f r)
      ((PMF.uniformOfFintype (ZMod (P.G₀.order d))).map f) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  simpa only [PMF.map_comp, Function.comp_def] using
    ((P.G₀.closeTo_uniform_sampleExp n d).map f).symm

/-- **One simulated key query** is within `2 / 2 ^ n` of one masked real key query. -/
private theorem closeTo_bb1MaskedOracle_simOracleZ (n : ℕ) (d : P.G₀.Desc) (msk : BB1MSK P d)
    (t : List Bool) (q : Unit × List Bool)
    (s : List (List Bool)) :
    CloseTo (bb1MaskedOracle P n d msk t q s) (bb1SimOracleZ P n d msk t q s)
      ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  simp only [bb1MaskedOracle, bb1SimOracleZ, bb1RealOracle]
  by_cases hq : q.2 = t
  · simpa [hq] using (CloseTo.refl _).mono zero_le
  · by_cases hc : isCanonicalIdWord (P.G₀.order d) q.2 = true
    · simp only [hq, hc, beq_eq_false_iff_ne.2 hq, Bool.not_false, Bool.and_self, ↓reduceIte]
      set c := msk.β * ((ofBits q.2 : ZMod (P.G₀.order d)) - ofBits t)⁻¹
      set f : ZMod (P.G₀.order d) → List Bool × List (List Bool) := fun x =>
        (bb1SKEnc P d (bb1SecretKey P msk (ofBits q.2) x), q.2 :: s)
      have h3 : (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map (fun x => f (x - c)) =
          (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map f := by
        relabel_uniform (Equiv.subRight c) with x'
      exact ((closeTo_sampleExp_map P n d f).trans
        (h3 ▸ (closeTo_sampleExp_map P n d fun x => f (x - c)).symm)).mono
        (le_of_eq (by rw [← ENNReal.coe_add, ← add_div, one_add_one_eq_two]))
    · simpa [hq, hc] using (CloseTo.refl _).mono zero_le

section Hybrids

variable (isElemT : P.G₀.Desc × List Bool → Bool)
  (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
  (t : List Bool × List Bool)

/-- Hybrid 0: the real game for the target `t`, after the master exponents are fixed. -/
private noncomputable def hyb0 (α β δ : ZMod (P.G₀.order d)) : PMF Bool :=
  bb1Exp A (bb1RealOracle P n d ⟨α, β, δ⟩) n t.2 (bb1MPKWordZ P d ⟨α, β, δ⟩) t.1
    (fun m₀ m₁ => isElemT (d, m₀) && isElemT (d, m₁))
    (fun m => (ProbComp.eval (P.G₀.sampleExp n d)).map fun s : ℕ =>
      bb1CTWordZ P d ⟨α, β, δ⟩ t.1 (s : ZMod (P.G₀.order d)) m) bit

/-- Hybrid 1: uniform challenge randomness. -/
private noncomputable def hyb1 (α β δ : ZMod (P.G₀.order d)) : PMF Bool :=
  bb1Exp A (bb1RealOracle P n d ⟨α, β, δ⟩) n t.2 (bb1MPKWordZ P d ⟨α, β, δ⟩) t.1
    (fun m₀ m₁ => isElemT (d, m₀) && isElemT (d, m₁))
    (fun m => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun γ =>
      bb1CTWordZ P d ⟨α, β, δ⟩ t.1 γ m) bit

/-- Hybrid 2: the target query masked, under the re-blinded key `(α, β, δ' - id* * α)`. -/
private noncomputable def hyb2 (α β δ' : ZMod (P.G₀.order d)) : PMF Bool :=
  bb1Exp A (bb1MaskedOracle P n d ⟨α, β, δ' - (ofBits t.1 : ZMod (P.G₀.order d)) * α⟩ t.1) n
    t.2 (bb1MPKWordZ P d ⟨α, β, δ' - (ofBits t.1 : ZMod (P.G₀.order d)) * α⟩) t.1
    (fun m₀ m₁ => isElemT (d, m₀) && isElemT (d, m₁))
    (fun m => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun γ =>
      bb1CTWordZ P d ⟨α, β, δ' - (ofBits t.1 : ZMod (P.G₀.order d)) * α⟩ t.1 γ m) bit

/-- Hybrid 3: the simulated key oracle. -/
private noncomputable def hyb3 (α β δ' : ZMod (P.G₀.order d)) : PMF Bool :=
  bb1Exp A (bb1SimOracleZ P n d ⟨α, β, δ' - (ofBits t.1 : ZMod (P.G₀.order d)) * α⟩ t.1) n
    t.2 (bb1MPKWordZ P d ⟨α, β, δ' - (ofBits t.1 : ZMod (P.G₀.order d)) * α⟩) t.1
    (fun m₀ m₁ => isElemT (d, m₀) && isElemT (d, m₁))
    (fun m => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).map fun γ =>
      bb1CTWordZ P d ⟨α, β, δ' - (ofBits t.1 : ZMod (P.G₀.order d)) * α⟩ t.1 γ m) bit

/-- Hybrid 4: the challenge randomness `γ` fixed. -/
private noncomputable def hyb4 (α β γ δ' : ZMod (P.G₀.order d)) : PMF Bool :=
  bb1Exp A (bb1SimOracleZ P n d ⟨α, β, δ' - (ofBits t.1 : ZMod (P.G₀.order d)) * α⟩ t.1) n
    t.2 (bb1MPKWordZ P d ⟨α, β, δ' - (ofBits t.1 : ZMod (P.G₀.order d)) * α⟩) t.1
    (fun m₀ m₁ => isElemT (d, m₀) && isElemT (d, m₁))
    (fun m => PMF.pure (bb1CTWordZ P d ⟨α, β, δ' - (ofBits t.1 : ZMod (P.G₀.order d)) * α⟩
      t.1 γ m)) bit

end Hybrids

/-- Three independent uniform draws over `ZMod (P.G₀.order d)`. -/
private noncomputable abbrev avg3 (d : P.G₀.Desc)
    (f : ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → ZMod (P.G₀.order d) → PMF Bool) : PMF Bool :=
  (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun α =>
    (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun β =>
      (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ => f α β δ

/-- The hybrid chain for one canonical target identity word `t`. -/
private theorem advantage_bb1_hyb0_hyb2 (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (t : List Bool × List Bool) :
    Game.advantage
      ((ProbComp.eval (P.G₀.sampleExp n d)).bind fun a =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun b =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ =>
            hyb0 P isElemT A bit n d t (a : ZMod (P.G₀.order d)) (b : ZMod (P.G₀.order d))
              (δ : ZMod (P.G₀.order d)))
      (avg3 P d (hyb2 P isElemT A bit n d t)) ≤ 4 / 2 ^ n := by
  rw [show avg3 P d (hyb2 P isElemT A bit n d t) = avg3 P d (hyb1 P isElemT A bit n d t) by
    dsimp only [avg3]
    peel_binds α β
    relabel_uniform (Equiv.subRight ((ofBits t.1 : ZMod (P.G₀.order d)) * α)) with δ'
    exact bb1Exp_eq_of_agree A (bb1MaskedOracle_isLogging P n d _ t.1)
      (bb1RealOracle_isLogging P n d _) n _ _ t.1
      (fun q s hq => by simp only [bb1MaskedOracle, ite_eq_right hq, Equiv.subRight_apply]) _ _ bit]
  game_trans [avg3 P d (hyb0 P isElemT A bit n d t)]
  · exact P.G₀.advantage_bind_sampleExp_triple_le n d _
  · dsimp only [avg3]
    peel_binds α β δ
    exact Game.closeTo_iff_advantage_le.1 <| closeTo_bb1Exp_ct A _ n _ _ _ _
      (fun m => closeTo_sampleExp_map P n d fun γ => bb1CTWordZ P d ⟨α, β, δ⟩ t.1 γ m) bit
  · exact le_of_eq (by ring)

private theorem advantage_bb1_hyb2_final (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    (t : List Bool × List Bool) {Q₁ Q₂ : ℕ}
    (hQ₁ : ∀ msk : BB1MSK P d,
      ProbOracleComp.IsQueryBounded (A.choose n t.2 (bb1MPKWordZ P d msk)) Q₁)
    (hQ₂ : ∀ (msk : BB1MSK P d) (O : KeyOracle),
      ∀ out₁ ∈ (ProbOracleComp.runWith O (A.choose n t.2 (bb1MPKWordZ P d msk)) []).support,
        (isElemT (d, (bb1OutMsg₀ out₁)) && isElemT (d, (bb1OutMsg₁ out₁))) = true → ∀ γ,
          ProbOracleComp.IsQueryBounded (A.guess n (bb1OutState out₁)
            (bb1CTWordZ P d msk t.1 γ (if bit then (bb1OutMsg₁ out₁) else (bb1OutMsg₀ out₁)))) Q₂) :
    Game.advantage
      (avg3 P d (hyb2 P isElemT A bit n d t))
      (avg3 P d fun α β γ =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun s =>
          hyb4 P isElemT A bit n d t α β γ (s : ZMod (P.G₀.order d))) ≤
      ((Q₁ + Q₂ : ℕ) : ℝ≥0) * (2 / 2 ^ n) + 1 / 2 ^ n := by
  refine (Game.advantage_triangle _ (avg3 P d (hyb3 P isElemT A bit n d t)) _).trans
    (add_le_add ?_ ?_)
  · dsimp only [avg3]
    peel_binds α β δ'
    refine Game.closeTo_iff_advantage_le.1 ?_
    simpa only [hyb2, hyb3, ENNReal.coe_mul, ENNReal.coe_natCast] using
      closeTo_bb1Exp_oracle A (closeTo_bb1MaskedOracle_simOracleZ P n d _ t.1) n _ _ t.1 _ _
        bit (hQ₁ _) fun out₁ hout hv ct hct => by
          obtain ⟨γ, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hct
          exact hQ₂ _ _ out₁ hout hv γ
  · rw [show avg3 P d (hyb3 P isElemT A bit n d t) =
        avg3 P d fun α β γ => (PMF.uniformOfFintype (ZMod (P.G₀.order d))).bind fun δ' =>
          hyb4 P isElemT A bit n d t α β γ δ' by
      simp only [avg3, hyb3, hyb4, bb1Exp_map_ct]
      pmf_swap]
    dsimp only [avg3]
    peel_binds α β γ
    rw [Game.advantage_comm]
    exact P.G₀.advantage_bind_sampleExp_le n d _

private theorem advantage_bb1RealGame_dbdhReal (isElemT : P.G₀.Desc × List Bool → Bool)
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (bit : Bool) (n : ℕ) (d : P.G₀.Desc)
    {Q₁ Q₂ : ℕ}
    (hQ₁ : ∀ t ∈ (ProbComp.eval (A.target n)).support, ∀ msk : BB1MSK P d,
      ProbOracleComp.IsQueryBounded (A.choose n t.2 (bb1MPKWordZ P d msk)) Q₁)
    (hQ₂ : ∀ t ∈ (ProbComp.eval (A.target n)).support, ∀ (msk : BB1MSK P d) (O : KeyOracle),
      ∀ out₁ ∈ (ProbOracleComp.runWith O (A.choose n t.2 (bb1MPKWordZ P d msk)) []).support,
        (isElemT (d, (bb1OutMsg₀ out₁)) && isElemT (d, (bb1OutMsg₁ out₁))) = true → ∀ γ,
          ProbOracleComp.IsQueryBounded (A.guess n (bb1OutState out₁)
            (bb1CTWordZ P d msk t.1 γ (if bit then (bb1OutMsg₁ out₁) else (bb1OutMsg₀ out₁)))) Q₂) :
    Game.advantage
      ((ProbComp.eval (A.target n)).bind fun t =>
        (ProbComp.eval (P.G₀.sampleExp n d)).bind fun a =>
          (ProbComp.eval (P.G₀.sampleExp n d)).bind fun b =>
            (ProbComp.eval (P.G₀.sampleExp n d)).bind fun δ =>
              bb1Exp A (bb1RealOracle P n d ⟨(a : ZMod (P.G₀.order d)),
                  (b : ZMod (P.G₀.order d)), (δ : ZMod (P.G₀.order d))⟩)
                n t.2 (bb1MPKWord P d a b δ) t.1
                (fun m₀ m₁ => bb1Valid P isElemT n (bb1MPKWord P d a b δ) (t.1, m₀) (t.1, m₁))
                (fun m => (ProbComp.eval (P.G₀.sampleExp n d)).map fun s : ℕ =>
                  bb1CTWordZ P d ⟨(a : ZMod (P.G₀.order d)), (b : ZMod (P.G₀.order d)),
                    (δ : ZMod (P.G₀.order d))⟩ t.1 (s : ZMod (P.G₀.order d)) m)
                bit)
      (ProbComp.eval (dbdhRealExperiment (P.G₀.order d) (P.G₀.generator d) (P.G₁.generator d)
        (P.GT.generator d) (bb1SelectiveToDBDH P isElemT A bit n d))) ≤
      ((5 + 2 * (Q₁ + Q₂) : ℕ) : ℝ≥0) / 2 ^ n := by
  simp only [eval_dbdhRealExperiment, eval_bb1SelectiveToDBDH]
  pmf_hoist (ProbComp.eval (A.target n))
  refine Game.closeTo_iff_advantage_le.1 (CloseTo.bind_right _ fun t ht =>
    Game.closeTo_iff_advantage_le.2 ?_)
  simp only [show ∀ a b δ, bb1MPKWord P d a b δ = bb1MPKWordZ P d ⟨a, b, δ⟩ from fun _ _ _ => rfl,
    bb1Valid_mpkWordZ]
  by_cases hc : isCanonicalIdWord (P.G₀.order d) t.1 = true
  · simp only [hc, Bool.true_and, ↓reduceIte, bb1SimCTWord_eq P d _ _ _ _ t.1]
    refine (Game.advantage_triangle _ (avg3 P d (hyb2 P isElemT A bit n d t)) _).trans
      ((add_le_add (advantage_bb1_hyb0_hyb2 P isElemT A bit n d t)
        (advantage_bb1_hyb2_final P isElemT A bit n d t (hQ₁ t ht) (hQ₂ t ht))).trans_eq ?_)
    simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · simp [hc, bb1Exp_of_vcheck_false A _ n _ _ _ (fun _ _ => rfl)]

end Chain

/-! ### Query-cap bounds and the asymptotic theorem -/

section Asymptotic

variable (P : PairingGroupFamily)

/-- Concrete per-bit Decision BDH reduction bound for explicit query caps `(Q₁, Q₂)`:
for any selective adversary `A` whose `choose` and valid `guess` runs on supported parameters
and encoded group inputs stay within `Q₁` and `Q₂` queries respectively, the distinguishing
advantage between experiment `bit` of `bb1WordIBE` and `P.dbdhRealGame` of
`bb1SelectiveToDBDH P isElemT A bit` is at most `(5 + 2 * (Q₁ + Q₂) : ℝ≥0) / 2 ^ n`. -/
private theorem advantage_bb1RealGame_dbdhRealGame_le_of_queryBounds
    (P : BiDecodablePairingGroupFamily) {gen : ℕ → ProbComp P.G₀.Desc}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (n : ℕ) (bit : Bool) (Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∀ t ∈ (ProbComp.eval (A.target n)).support,
        ∀ (u₁ h₁ : P.G₁.Carrier d) (T : P.GT.Carrier d),
          (A.choose n t.2
            (encBB1MPK P.toPairingGroupFamily (d, P.G₁.encode d u₁, P.G₁.encode d h₁,
              P.GT.encode d T))).IsQueryBounded
            Q₁)
    (hQ₂ : ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∀ t ∈ (ProbComp.eval (A.target n)).support,
        ∀ (u₁ h₁ : P.G₁.Carrier d) (T : P.GT.Carrier d)
          (O : Unit × List Bool → List (List Bool) → PMF (List Bool × List (List Bool)))
          out₁,
          out₁ ∈ (ProbOracleComp.runWith O (A.choose n t.2
            (encBB1MPK P.toPairingGroupFamily (d, P.G₁.encode d u₁, P.G₁.encode d h₁,
              P.GT.encode d T))) []).support →
          isElemT (d, out₁.1.msg₀) = true → isElemT (d, out₁.1.msg₁) = true →
          ∀ (c₀ c₁ : P.G₁.Carrier d) (c₂ : P.GT.Carrier d),
            (A.guess n out₁.1.state
              (encBB1CT (P.G₁.encode d c₀, P.G₁.encode d c₁, P.GT.encode d c₂))).IsQueryBounded
              Q₂) :
    Game.advantage
      (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P.toPairingGroupFamily isElemT)
        (bb1WordIBE P gen) A.toAdaptive.toPrivate bit n))
      (P.toPairingGroupFamily.dbdhRealGame (fun n => ProbComp.eval (gen n))
        (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A bit) n) ≤
      ((5 + 2 * (Q₁ + Q₂) : ℕ) : ℝ≥0) / 2 ^ n := by
  rw [eval_bb1RealGame]
  refine Game.closeTo_iff_advantage_le.1 (CloseTo.bind_right _ fun d hd =>
    Game.closeTo_iff_advantage_le.2
      (advantage_bb1RealGame_dbdhReal P.toPairingGroupFamily isElemT A bit n d
        (fun t ht msk => hQ₁ d hd t ht (bb1MPKOf P.toPairingGroupFamily msk).u₁
          (bb1MPKOf P.toPairingGroupFamily msk).h₁ (bb1MPKOf P.toPairingGroupFamily msk).targetT)
        fun t ht msk O out₁ hout hv γ => by
          obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.1 hv
          obtain ⟨x, hx⟩ :
              ∃ x, P.GT.encode d x = if bit then bb1OutMsg₁ out₁ else bb1OutMsg₀ out₁ := by
            cases bit <;> exact hTsound d _ (by assumption)
          rw [← hx]
          simpa only [bb1CTWordZ, P.GT.add_encode] using
            hQ₂ d hd t ht (bb1MPKOf P.toPairingGroupFamily msk).u₁
              (bb1MPKOf P.toPairingGroupFamily msk).h₁
              (bb1MPKOf P.toPairingGroupFamily msk).targetT O out₁ hout h0 h1 _ _ _))

/-- **Pointwise selective-to-Decision-BDH inequality for explicit query caps `(Q₁, Q₂)`**:
for any selective adversary `A` whose `choose` and valid `guess` runs stay within `Q₁` and `Q₂`
queries respectively, bounds the selective advantage of `A` against `bb1WordIBE` by the sum of the
Decision BDH advantages of `bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A false` and
`bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A true` plus the sampling slack
`2 * (5 + 2 * (Q₁ + Q₂)) / 2 ^ n`. -/
theorem advantage_bb1WordIBE_le_of_queryBounds (P : BiDecodablePairingGroupFamily)
    {gen : ℕ → ProbComp P.G₀.Desc}
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    (A : Encryption.SelectiveIBEAdversaryOf (List Bool)) (n Q₁ Q₂ : ℕ)
    (hQ₁ : ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∀ t ∈ (ProbComp.eval (A.target n)).support,
        ∀ (u₁ h₁ : P.G₁.Carrier d) (T : P.GT.Carrier d),
          (A.choose n t.2
            (encBB1MPK P.toPairingGroupFamily (d, P.G₁.encode d u₁, P.G₁.encode d h₁,
              P.GT.encode d T))).IsQueryBounded
            Q₁)
    (hQ₂ : ∀ d ∈ (ProbComp.eval (gen n)).support,
      ∀ t ∈ (ProbComp.eval (A.target n)).support,
        ∀ (u₁ h₁ : P.G₁.Carrier d) (T : P.GT.Carrier d)
          (O : Unit × List Bool → List (List Bool) → PMF (List Bool × List (List Bool)))
          out₁,
          out₁ ∈ (ProbOracleComp.runWith O (A.choose n t.2
            (encBB1MPK P.toPairingGroupFamily (d, P.G₁.encode d u₁, P.G₁.encode d h₁,
              P.GT.encode d T))) []).support →
          isElemT (d, out₁.1.msg₀) = true → isElemT (d, out₁.1.msg₁) = true →
          ∀ (c₀ c₁ : P.G₁.Carrier d) (c₂ : P.GT.Carrier d),
            (A.guess n out₁.1.state
              (encBB1CT (P.G₁.encode d c₀, P.G₁.encode d c₁, P.GT.encode d c₂))).IsQueryBounded
              Q₂) :
    Game.advantage
      (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P.toPairingGroupFamily isElemT)
        (bb1WordIBE P gen) A.toAdaptive.toPrivate false n))
      (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P.toPairingGroupFamily isElemT)
        (bb1WordIBE P gen) A.toAdaptive.toPrivate true n)) ≤
      Game.advantage
          (P.toPairingGroupFamily.dbdhRealGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A false) n)
          (P.toPairingGroupFamily.dbdhRandomGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A false) n) +
        Game.advantage
          (P.toPairingGroupFamily.dbdhRealGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A true) n)
          (P.toPairingGroupFamily.dbdhRandomGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A true) n) +
        (((5 + 2 * (Q₁ + Q₂) : ℕ) : ℝ≥0) / 2 ^ n + ((5 + 2 * (Q₁ + Q₂) : ℕ) : ℝ≥0) / 2 ^ n) := by
  set R := fun bit => P.toPairingGroupFamily.dbdhRealGame (fun n => ProbComp.eval (gen n))
    (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A bit) n
  set W := fun bit => P.toPairingGroupFamily.dbdhRandomGame (fun n => ProbComp.eval (gen n))
    (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A bit) n
  game_trans [R false, W false, W true, R true] using
    [advantage_bb1RealGame_dbdhRealGame_le_of_queryBounds P hTsound A n false Q₁ Q₂ hQ₁ hQ₂,
      le_rfl,
      dbdhRandomGame_bb1SelectiveToDBDH_false_eq_true P.toPairingGroupFamily isElemT hTsound A _ n,
      le_rfl,
      advantage_bb1RealGame_dbdhRealGame_le_of_queryBounds P hTsound A n true Q₁ Q₂ hQ₁ hQ₂]

/-- Uniform polynomial stage-1 and stage-2 oracle query caps for a uniform strict-PPT selective
`BB₁` adversary on supported group parameters and encoded challenge elements, derived from
`Encryption.SelectiveIBEAdversaryOf.IsPPT.exists_poly_query_bounds`. -/
theorem exists_bb1QueryBounds_of_isPPT {gen : ℕ → ProbComp P.G₀.Desc}
    (hgen : IsPPTOn encUnary P.G₀.encDesc gen)
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    ∃ Q₁ Q₂ : ℕ → ℕ, PolynomiallyBounded Q₁ ∧ PolynomiallyBounded Q₂ ∧ ∀ n,
      (∀ d ∈ (ProbComp.eval (gen n)).support,
        ∀ t ∈ (ProbComp.eval (A.target n)).support,
          ∀ (u₁ h₁ : P.G₁.Carrier d) (T : P.GT.Carrier d),
            (A.choose n t.2
              (encBB1MPK P (d, P.G₁.encode d u₁, P.G₁.encode d h₁, P.GT.encode d T))).IsQueryBounded
              (Q₁ n)) ∧
      (∀ d ∈ (ProbComp.eval (gen n)).support,
        ∀ t ∈ (ProbComp.eval (A.target n)).support,
          ∀ (u₁ h₁ : P.G₁.Carrier d) (T : P.GT.Carrier d)
            (O : Unit × List Bool → List (List Bool) → PMF (List Bool × List (List Bool))) out₁,
            out₁ ∈ (ProbOracleComp.runWith O (A.choose n t.2
              (encBB1MPK P (d, P.G₁.encode d u₁, P.G₁.encode d h₁, P.GT.encode d T))) []).support →
            ∀ (c₀ c₁ : P.G₁.Carrier d) (c₂ : P.GT.Carrier d),
              (A.guess n out₁.1.state
                (encBB1CT (P.G₁.encode d c₀, P.G₁.encode d c₁, P.GT.encode d c₂))).IsQueryBounded
                (Q₂ n)) := by
  obtain ⟨cG, kG, hG⟩ := hgen.length_le
  obtain ⟨cE, kE, hE⟩ := P.G₁.toFamily.exists_length_encode_le
  obtain ⟨cF, kF, hF⟩ := P.GT.toFamily.exists_length_encode_le
  have h1 {n d} (hd : d ∈ (ProbComp.eval (gen n)).support) (x : P.G₁.Carrier d) :
      (P.G₁.encode d x).length ≤ cE * (cG * (n + 1) ^ kG + 1) ^ kE :=
    (hE d x).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (by simpa using hG n d hd) 1) _))
  have hT {n d} (hd : d ∈ (ProbComp.eval (gen n)).support) (x : P.GT.Carrier d) :
      (P.GT.encode d x).length ≤ cF * (cG * (n + 1) ^ kG + 1) ^ kF :=
    (hF d x).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (by simpa using hG n d hd) 1) _))
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hB⟩ := hA.exists_poly_query_bounds
    (pkLen := fun n => 2 * (cG * (n + 1) ^ kG) + 4 * (cE * (cG * (n + 1) ^ kG + 1) ^ kE) +
      cF * (cG * (n + 1) ^ kG + 1) ^ kF + 3)
    (ctLen := fun n => 4 * (cE * (cG * (n + 1) ^ kG + 1) ^ kE) +
      cF * (cG * (n + 1) ^ kG + 1) ^ kF + 2) (by fun_prop) (by fun_prop)
  have hpk {n d} (hd : d ∈ (ProbComp.eval (gen n)).support) (u₁ h₁ : P.G₁.Carrier d)
      (T : P.GT.Carrier d) :
      (encBB1MPK P (d, P.G₁.encode d u₁, P.G₁.encode d h₁, P.GT.encode d T)).length ≤
        2 * (cG * (n + 1) ^ kG) + 4 * (cE * (cG * (n + 1) ^ kG + 1) ^ kE) +
          cF * (cG * (n + 1) ^ kG + 1) ^ kF + 3 := by
    have : (P.G₀.encDesc d).length ≤ cG * (n + 1) ^ kG := by simpa using hG n d hd
    have := h1 hd u₁
    have := h1 hd h₁
    have := hT hd T
    enc_len [encBB1MPK]
  refine ⟨Q₁, Q₂, hQ₁, hQ₂, fun n => ⟨fun d hd t ht u₁ h₁ T =>
      (hB n n le_rfl t ht _ (hpk hd u₁ h₁ T)).1,
    fun d hd t ht u₁ h₁ T O out₁ hout c₀ c₁ c₂ =>
      (hB n n le_rfl t ht _ (hpk hd u₁ h₁ T)).2 [] O out₁.1 out₁.2 hout _ (by
        have := h1 hd c₀
        have := h1 hd c₁
        have := hT hd c₂
        enc_len [encBB1CT])⟩⟩

/-- **Concrete security step for `BB₁`** (after [BonehBoyen2004]): for a PPT selective
adversary `A` and a PPT group generator, the selective advantage of `A` against `bb1WordIBE` is at
most the sum of the Decision BDH advantages of the two reductions `bb1SelectiveToDBDH A false` and
`bb1SelectiveToDBDH A true`, plus `2 * p n / 2 ^ n` for a polynomially bounded `p` (the sampling
slack of `sampleExp`, summed over the key queries). -/
theorem exists_advantage_bb1WordIBE_le (P : BiDecodablePairingGroupFamily)
    {gen : ℕ → ProbComp P.G₀.Desc}
    (hgen : IsPPTOn encUnary P.G₀.encDesc gen) {isElemT : P.G₀.Desc × List Bool → Bool}
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d))
    {A : Encryption.SelectiveIBEAdversaryOf (List Bool)} (hA : A.IsPPT encBits) :
    ∃ p : ℕ → ℕ, PolynomiallyBounded p ∧ ∀ n,
      Game.advantage
        (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P.toPairingGroupFamily isElemT)
          (bb1WordIBE P gen) A.toAdaptive.toPrivate false n))
        (ProbComp.eval (Encryption.privateIBEGameOn (bb1Valid P.toPairingGroupFamily isElemT)
          (bb1WordIBE P gen) A.toAdaptive.toPrivate true n)) ≤
      Game.advantage
          (P.toPairingGroupFamily.dbdhRealGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A false) n)
          (P.toPairingGroupFamily.dbdhRandomGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A false) n) +
        Game.advantage
          (P.toPairingGroupFamily.dbdhRealGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A true) n)
          (P.toPairingGroupFamily.dbdhRandomGame (fun n => ProbComp.eval (gen n))
            (bb1SelectiveToDBDH P.toPairingGroupFamily isElemT A true) n) +
        ((p n : ℝ≥0) / 2 ^ n + (p n : ℝ≥0) / 2 ^ n) := by
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hB⟩ := exists_bb1QueryBounds_of_isPPT P.toPairingGroupFamily hgen hA
  exact ⟨fun n => 5 + 2 * (Q₁ n + Q₂ n), by fun_prop, fun n =>
    advantage_bb1WordIBE_le_of_queryBounds P hTsound A n (Q₁ n) (Q₂ n) (hB n).1
      fun d hd t ht u₁ h₁ T O out₁ hout _ _ => (hB n).2 d hd t ht u₁ h₁ T O out₁ hout⟩

/-- **Selective-identity security step for Boneh-Boyen `BB₁` from Decision BDH**
([BonehShoup2023], Definition 15.11 and Attack Game 15.8; after [BonehBoyen2004], tracking
#5739): for a PPT group generator `gen` under which Decision BDH holds, and a polynomial-time
`G_T` membership test `isElemT` that admits only encoded `G_T` elements, the word-level scheme
`bb1WordIBE` is selectively secure with challenge-admissibility predicate `bb1Valid`. -/
theorem ibeSelectiveOn_bb1WordIBE (P : BiDecodablePairingGroupFamily)
    {gen : ℕ → ProbComp P.G₀.Desc}
    (hgen : IsPPTOn encUnary P.G₀.encDesc gen)
    (hDBDH : P.toPairingGroupFamily.DecisionBDH fun n => ProbComp.eval (gen n))
    {isElemT : P.G₀.Desc × List Bool → Bool}
    (hT : ComputableInPolyTime isElemT (encProd P.G₀.encDesc encBits) encBool)
    (hTsound : ∀ d w, isElemT (d, w) = true → w ∈ Set.range (P.GT.encode d)) :
    Encryption.IBESelectiveOn (bb1Valid P.toPairingGroupFamily isElemT) encBits
      (bb1WordIBE P gen) := by
  intro A hA
  obtain ⟨p, hp, hle⟩ := exists_advantage_bb1WordIBE_le P hgen hTsound hA
  have h₀ := hDBDH _ (isPPT_bb1SelectiveToDBDH P.toPairingGroupFamily hT hA false)
  have h₁ := hDBDH _ (isPPT_bb1SelectiveToDBDH P.toPairingGroupFamily hT hA true)
  negligible using hle

end Asymptotic

end Cslib.Crypto.BonehBoyenIBE
