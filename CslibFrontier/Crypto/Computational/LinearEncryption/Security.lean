/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyCPA
public import CslibFrontier.Crypto.Computational.LinearEncryption.DLIN
public import CslibFrontier.Crypto.Computational.LinearEncryption.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Chosen-Plaintext Security of Boneh–Boyen–Shacham Linear Encryption

This module proves word-level IND-CPA, bitwise word-IND-CPA (`Encryption.WordINDCPA`), and
chosen-plaintext oracle security (`Encryption.WordINDCPAOracle`) for Boneh–Boyen–Shacham Linear
Encryption ([BonehBoyenShacham2004], Section 3.2.1, p. 4 of the authors' copy; `linearKeyGenProb`,
`linearEncryptGroupProb`, `linearBitEncryptProb`, `linearWordEncryptProb`) under Decision Linear
(`DLIN`) (and thus under `DDH` via `DDH.dlin`).

## Main definitions

* `Cslib.Crypto.LinearEncryption.cpaToDLINDistinguisher`: 1-call uniform strict-PPT DLIN
  distinguisher simulating an IND-CPA adversary against Linear Encryption.

## Main results

* `Cslib.Crypto.LinearEncryption.isPPT_cpaToDLINDistinguisher`: uniform strict-PPT certificate for
  `cpaToDLINDistinguisher`.
* `Cslib.Crypto.LinearEncryption.advantage_cpa_dlin_le`: explicit quantitative CPA-to-DLIN
  reduction bound.
* `Cslib.Crypto.LinearEncryption.DLIN.indcpaOn_linearEncryptGroupProb`,
  `Cslib.Crypto.LinearEncryption.DLIN.indcpa_linearBitEncryptProb`,
  `Cslib.Crypto.LinearEncryption.DLIN.wordINDCPA_linearWordEncryptProb`,
  `Cslib.Crypto.LinearEncryption.DLIN.wordINDCPAOracle_linearWordEncryptProb`: security under
  `DLIN`.
-/

public section

namespace Cslib.Crypto.LinearEncryption

open Probability Turing.MultiTapeTM PrimeOrderGroupFamily Encryption
open scoped ENNReal NNReal

section KeyTripleDistribution

private noncomputable def keyExpTriplePMF (q : ℕ) [NeZero q] :
    PMF (ZMod q × ZMod q × ZMod q) :=
  (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q)).map fun ⟨x, y, z⟩ =>
    (y * z, x * z, x * y * z)

private theorem closeTo_keyExpTriple_uniform (q : ℕ) [Fact q.Prime] :
    CloseTo (PMF.uniformOfFintype (ZMod q × ZMod q × ZMod q)) (keyExpTriplePMF q)
      ((3 / (q : ℝ≥0) : ℝ≥0)) := by
  let bad : Set (ZMod q × ZMod q × ZMod q) := {p | p.1 = 0 ∨ p.2.1 = 0 ∨ p.2.2 = 0}
  refine (CloseTo.of_le_off_event bad fun ⟨u, v, h⟩ hp => ?_).mono ?_
  · obtain ⟨hu, hv, hh⟩ : u ≠ 0 ∧ v ≠ 0 ∧ h ≠ 0 := by simpa [bad] using hp
    rw [keyExpTriplePMF, PMF.map_apply, tsum_eq_single (h * u⁻¹, h * v⁻¹, u * v * h⁻¹)]
    · rw [ite_eq_left (Prod.ext (by field_simp) (Prod.ext (by field_simp) (by field_simp)))]
      simp only [PMF.uniformOfFintype_apply, le_rfl]
    · rintro ⟨x, y, z⟩ hne
      refine ite_eq_right fun heq => hne ?_
      rcases Prod.mk.inj heq with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      have ⟨⟨hx, hy⟩, hz⟩ : (x ≠ 0 ∧ y ≠ 0) ∧ z ≠ 0 := by simpa [mul_eq_zero] using hh
      exact Prod.ext (by field_simp) (Prod.ext (by field_simp) (by field_simp))
  · have hπ (f : ZMod q × ZMod q × ZMod q → ZMod q)
        (hf : (PMF.uniformOfFintype _).map f = PMF.uniformOfFintype (ZMod q)) :
        (PMF.uniformOfFintype _).toOuterMeasure {p | f p = 0} = (q : ℝ≥0∞)⁻¹ := by
      rw [show {p | f p = 0} = f ⁻¹' {0} from rfl, ← PMF.toOuterMeasure_map_apply, hf,
        PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply, ZMod.card]
    have h1 := hπ Prod.fst PMF.uniformOfFintype_prod_map_fst
    have h2 := hπ (Prod.fst ∘ Prod.snd) (by
      rw [← PMF.map_comp, PMF.uniformOfFintype_prod_map_snd, PMF.uniformOfFintype_prod_map_fst])
    have h3 := hπ (Prod.snd ∘ Prod.snd) (by
      rw [← PMF.map_comp, PMF.uniformOfFintype_prod_map_snd, PMF.uniformOfFintype_prod_map_snd])
    refine ((MeasureTheory.measure_union_le _ _).trans (add_le_add h1.le
      ((MeasureTheory.measure_union_le _ _).trans (add_le_add h2.le h3.le)))).trans_eq ?_
    rw [ENNReal.coe_div (Nat.cast_ne_zero.mpr (Fact.out : q.Prime).ne_zero),
      ENNReal.coe_ofNat, ENNReal.coe_natCast, div_eq_mul_inv]
    ring

end KeyTripleDistribution

section CPAToDLIN

variable (F : PrimeOrderGroupFamily)

/-- Uniform strict-PPT DLIN distinguisher built from an IND-CPA adversary against
Boneh–Boyen–Shacham Linear Encryption: embeds the DLIN challenge `(u, v, h)` into the public key
`encodeLinearPublicKey F d u v h` and the challenge tuple `(t₁, t₂, t₃)` into the challenge
ciphertext `(encode t₁, encode t₂, encodeMsg d m + encode t₃)`. -/
@[expose] noncomputable def cpaToDLINDistinguisher {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) : DLINDistinguisher F :=
  fun n d u v h t₁ t₂ t₃ => do
    let pk := encodeLinearPublicKey F d u v h
    let choice ← adversary.choose n pk
    if valid n pk choice.msg₀ choice.msg₁ then
      let m := if bit then choice.msg₁ else choice.msg₀
      let t₃' := F.add (d, encodeMsg d m, F.encode d t₃)
      let ct := encProd encBits (encProd encBits encBits)
        (F.encode d t₁, F.encode d t₂, t₃')
      adversary.guess n choice.state ct
    else
      return false

/-- `cpaToDLINDistinguisher` is uniform strict PPT whenever `valid`, `encodeMsg`, and `adversary`
are computable / uniform strict PPT. -/
theorem isPPT_cpaToDLINDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    {adversary : Encryption.AdversaryOf Msg}
    (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) (bit : Bool) :
    (cpaToDLINDistinguisher F valid encodeMsg adversary bit).IsPPT := by
  realize_ppt [DLINDistinguisher.IsPPT, cpaToDLINDistinguisher, encodeLinearPublicKey]

private noncomputable def cpaGuess {Msg : Type} (encodeMsg : F.Desc → Msg → List Bool)
    (d : F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ) (state : List Bool)
    (m : Msg) (t₁ t₂ t₃ : F.Carrier d) : Game :=
  ProbComp.eval (adversary.guess n state (encProd encBits (encProd encBits encBits)
    (F.encode d t₁, F.encode d t₂, F.add (d, encodeMsg d m, F.encode d t₃))))

private noncomputable def cpaKeyBody {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ)
    (p : ZMod (F.order (d n)) × ZMod (F.order (d n)) × ZMod (F.order (d n))) : Game :=
  let g := F.generator (d n)
  let pk := encodeLinearPublicKey F (d n) (p.1 • g) (p.2.1 • g) (p.2.2 • g)
  (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
    if valid n pk choice.msg₀ choice.msg₁ then
      (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun α =>
        (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind fun β =>
          cpaGuess F encodeMsg (d n) adversary n choice.state
            (if bit then choice.msg₁ else choice.msg₀)
            (α • (p.1 • g)) (β • (p.2.1 • g)) ((α + β) • (p.2.2 • g))
    else
      PMF.pure false

private noncomputable def idealCPAGame {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) : Game :=
  (keyExpTriplePMF (F.order (d n))).bind (cpaKeyBody F valid encodeMsg d adversary bit n)

private theorem advantage_gameOn_idealCPAGame_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (Encryption.gameOn valid (linearKeyGenProb F d)
        (linearEncryptGroupProb F encodeMsg d) adversary bit n))
      (idealCPAGame F valid encodeMsg d adversary bit n) ≤ 5 / 2 ^ n := by
  let tail (x y z : ZMod (F.order (d n))) : Game :=
    cpaKeyBody F valid encodeMsg d adversary bit n (y * z, x * z, x * y * z)
  let mid : Game :=
    (ProbComp.eval (F.sampleExp n (d n))).bind fun x =>
      (ProbComp.eval (F.sampleExp n (d n))).bind fun y =>
        (ProbComp.eval (F.sampleExp n (d n))).bind fun z => tail x y z
  refine (Game.advantage_triangle _ mid _).trans
    ((add_le_add (b := 2 / 2 ^ n) (d := 3 / 2 ^ n) ?_ ?_).trans_eq (by ring))
  · dsimp only [Encryption.gameOn, linearKeyGenProb, linearEncryptGroupProb, mid, tail, cpaKeyBody,
      cpaGuess]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, apply_ite ProbComp.eval, PMF.bind_bind,
      PMF.pure_bind]
    peel_binds x y z choice
    split_ifs <;>
      simp only [encodeLinearPublicKey, undelimit_encProd, dropDelimited_encProd, encBits_apply,
        F.smul_encode, Nat.cast_add, Game.advantage_self, zero_le] <;>
      exact F.advantage_bind_sampleExp_pair_le n (d n) fun α β =>
        cpaGuess F encodeMsg (d n) adversary n choice.state _ (α • _) (β • _) ((α + β) • _)
  · rw [idealCPAGame, keyExpTriplePMF, PMF.bind_map, ← PMF.uniformOfFintype_prod,
      ← PMF.uniformOfFintype_prod]
    simp only [pmf_norm]
    exact F.advantage_bind_sampleExp_triple_le n (d n) tail

private theorem advantage_idealCPAGame_dlinReal_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    Game.advantage (idealCPAGame F valid encodeMsg d adversary bit n)
      (dlinRealGame F (fun m => PMF.pure (d m))
        (cpaToDLINDistinguisher F valid encodeMsg adversary bit) n) ≤
      3 / (F.order (d n) : ℝ≥0) := by
  have hR : dlinRealGame F (fun m => PMF.pure (d m))
      (cpaToDLINDistinguisher F valid encodeMsg adversary bit) n =
      (PMF.uniformOfFintype (ZMod (F.order (d n)) × ZMod (F.order (d n)) ×
        ZMod (F.order (d n)))).bind (cpaKeyBody F valid encodeMsg d adversary bit n) := by
    rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod]
    simp only [dlinRealGame, Game.withSetup, dlinRealExperiment, cpaToDLINDistinguisher,
      cpaKeyBody, cpaGuess, ProbComp.eval_uniform, pmf_norm, apply_ite ProbComp.eval]
    peel_binds xu xv xh
    pmf_swap with choice
    cases valid n (encodeLinearPublicKey F (d n) (xu • F.generator (d n))
        (xv • F.generator (d n)) (xh • F.generator (d n))) choice.msg₀ choice.msg₁ <;>
      simp [mul_smul, PMF.bind_const]
  rw [idealCPAGame, hR]
  exact Game.advantage_bind_le_of_closeTo (closeTo_keyExpTriple_uniform (F.order (d n))).symm _

private noncomputable def dlinRandomBranch {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (xh : ZMod (F.order (d n))) (bit : Bool) : Game :=
  let q := F.order (d n); let g := F.generator (d n)
  (PMF.uniformOfFintype (ZMod q)).bind fun xu =>
    (PMF.uniformOfFintype (ZMod q)).bind fun xv =>
      (PMF.uniformOfFintype (ZMod q)).bind fun a =>
        (PMF.uniformOfFintype (ZMod q)).bind fun b =>
          let pk := encodeLinearPublicKey F (d n) (xu • g) (xv • g) (xh • g)
          (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
            if valid n pk choice.msg₀ choice.msg₁ then
              let m := if bit then choice.msg₁ else choice.msg₀
              (PMF.uniformOfFintype (ZMod q)).bind fun c =>
                let ct := encProd encBits (encProd encBits encBits)
                  (F.encode (d n) ((a * xu) • g), F.encode (d n) ((b * xv) • g),
                    F.add (d n, encodeMsg (d n) m, F.encode (d n) ((c * xh) • g)))
                ProbComp.eval (adversary.guess n choice.state ct)
            else PMF.pure false

private theorem dlinRandomGame_eq_bind_branch {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ) (bit : Bool) :
    dlinRandomGame F (fun m => PMF.pure (d m))
      (cpaToDLINDistinguisher F valid encodeMsg adversary bit) n =
    (PMF.uniformOfFintype (ZMod (F.order (d n)))).bind
      fun xh => dlinRandomBranch F valid encodeMsg d adversary n xh bit := by
  dsimp only [dlinRandomGame, Game.withSetup, dlinRandomExperiment, cpaToDLINDistinguisher,
    dlinRandomBranch]
  simp only [PMF.pure_bind, ProbComp.eval_bind, ProbComp.eval_uniform]
  pmf_hoist (occ := 3) (PMF.uniformOfFintype (ZMod (F.order (d n))))
  peel_binds xh xu xv a b choice
  split_ifs <;> simp [PMF.bind_const]

private theorem dlinRandomBranch_nz_eq {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : ∀ (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁))
    (xh : ZMod (F.order (d n))) (hxh : xh ≠ 0) :
    dlinRandomBranch F valid encodeMsg d adversary n xh false =
      dlinRandomBranch F valid encodeMsg d adversary n xh true := by
  dsimp only [dlinRandomBranch]
  peel_binds xu xv a b choice
  by_cases hv : valid n (encodeLinearPublicKey F (d n) (xu • F.generator (d n))
      (xv • F.generator (d n)) (xh • F.generator (d n))) choice.msg₀ choice.msg₁ = true
  · obtain ⟨⟨m₀, hm₀⟩, ⟨m₁, hm₁⟩⟩ := hsound _ _ _ _ _ hv
    obtain ⟨α, hα⟩ := F.smul_generator_surjective (d n) (m₀ - m₁)
    dsimp only at hα
    simp only [hv, ↓reduceIte, Bool.false_eq_true, hm₀, hm₁, F.add_encode]
    relabel_uniform (Equiv.addRight (α * xh⁻¹)) with c
    rw [show m₁ + ((Equiv.addRight (α * xh⁻¹) c) * xh) • F.generator (d n) =
        m₀ + (c * xh) • F.generator (d n) by
      rw [Equiv.coe_addRight, add_mul, mul_assoc, inv_mul_cancel₀ hxh, mul_one, add_smul, hα]
      abel]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- **Quantitative `DLIN → INDCPAOn` bound**: the chosen-plaintext distinguishing advantage of
`adversary` against `(linearKeyGenProb F d, linearEncryptGroupProb F encodeMsg d)` at parameter
`n` is at most the sum of the two `DLIN` advantages of `cpaToDLINDistinguisher` (`bit = false` and
`bit = true`) plus `10 / 2 ^ n + 7 / F.order (d n)`. -/
theorem advantage_cpa_dlin_le {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (d : ℕ → F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : ∀ (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁)) :
    Encryption.advantage
      (Encryption.gameOn valid (linearKeyGenProb F d) (linearEncryptGroupProb F encodeMsg d)
        adversary) n ≤
      Game.advantage
        (dlinRealGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary false) n)
        (dlinRandomGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary false) n) +
      Game.advantage
        (dlinRealGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary true) n)
        (dlinRandomGame F (fun m => PMF.pure (d m))
          (cpaToDLINDistinguisher F valid encodeMsg adversary true) n) +
      10 / 2 ^ n + 7 / (F.order (d n) : ℝ≥0) := by
  let D (b : Bool) := dlinRealGame F (fun m => PMF.pure (d m))
    (cpaToDLINDistinguisher F valid encodeMsg adversary b) n
  let R (b : Bool) := dlinRandomGame F (fun m => PMF.pure (d m))
    (cpaToDLINDistinguisher F valid encodeMsg adversary b) n
  have h34 : Game.advantage (R false) (R true) ≤ 1 / (F.order (d n) : ℝ≥0) := by
    dsimp only [R]
    rw [dlinRandomGame_eq_bind_branch, dlinRandomGame_eq_bind_branch]
    exact Game.advantage_uniform_bind_of_eq_of_ne 0 _ _
      (dlinRandomBranch_nz_eq F valid encodeMsg d adversary n hsound)
  game_trans
    [idealCPAGame F valid encodeMsg d adversary false n, D false, R false, R true, D true,
     idealCPAGame F valid encodeMsg d adversary true n]
    using [advantage_gameOn_idealCPAGame_le F valid encodeMsg d adversary false n,
      advantage_idealCPAGame_dlinReal_le F valid encodeMsg d adversary false n,
      le_rfl, h34, le_rfl,
      advantage_idealCPAGame_dlinReal_le F valid encodeMsg d adversary true n,
      advantage_gameOn_idealCPAGame_le F valid encodeMsg d adversary true n]

/-- **Semantic security of Boneh–Boyen–Shacham Linear Encryption under `DLIN`**
([BonehBoyenShacham2004], Section 3.2.1, p. 4 of the authors' copy): uniform strict-PPT reduction
from `DLIN` to `Encryption.INDCPAOn` for group-element Linear Encryption
`(linearKeyGenProb F d, linearEncryptGroupProb F encodeMsg d)` over deterministic group schedule
`d : ℕ → F.Desc`. -/
theorem DLIN.indcpaOn_linearEncryptGroupProb {F : PrimeOrderGroupFamily}
    {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n)))
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    (hsound : ∀ n (u v h : F.Carrier (d n)) m₀ m₁,
      valid n (encodeLinearPublicKey F (d n) u v h) m₀ m₁ = true →
        (∃ x₀ : F.Carrier (d n), encodeMsg (d n) m₀ = F.encode (d n) x₀) ∧
          (∃ x₁ : F.Carrier (d n), encodeMsg (d n) m₁ = F.encode (d n) x₁))
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits) :
    INDCPAOn valid encMsg (linearKeyGenProb F d) (linearEncryptGroupProb F encodeMsg d) := by
  intro adversary hA
  have _ := hDLIN _ (isPPT_cpaToDLINDistinguisher F hvalid hencMsg hA false)
  have _ := hDLIN _ (isPPT_cpaToDLINDistinguisher F hvalid hencMsg hA true)
  have _ : Negligible fun n => (7 : ℝ≥0) / (F.order (d n) : ℝ≥0) := by
    simpa [div_eq_mul_inv] using (DLIN.negligible_inv_order_pure hDLIN).const_mul 7
  negligible using fun n => advantage_cpa_dlin_le F valid encodeMsg d adversary n (hsound n)

/-- Uniform strict-PPT reduction from `DLIN` to single-bit `Encryption.INDCPA` for Linear
Encryption `(linearKeyGenProb F d, linearBitEncryptProb F d)`. -/
theorem DLIN.indcpa_linearBitEncryptProb {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n))) :
    INDCPA (linearKeyGenProb F d) (linearBitEncryptProb F d) :=
  hDLIN.indcpaOn_linearEncryptGroupProb (ComputableInPolyTime.const true)
    (fun _ _ _ _ m₀ m₁ _ =>
      ⟨⟨F.bitElement _ m₀, F.encodeBit_eq_encode_bitElement _ m₀⟩,
       ⟨F.bitElement _ m₁, F.encodeBit_eq_encode_bitElement _ m₁⟩⟩)
    F.computableInPolyTime_encodeBit

/-- Uniform strict-PPT reduction from `DLIN` to multi-bit `Encryption.WordINDCPA` for bitwise
Linear Encryption `(linearKeyGenProb F d, linearWordEncryptProb F d)` whenever `d` is computable in
polynomial time. -/
theorem DLIN.wordINDCPA_linearWordEncryptProb {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPA (linearKeyGenProb F d) (linearWordEncryptProb F d) :=
  (hDLIN.indcpa_linearBitEncryptProb).wordINDCPA_bitwiseEncrypt
    (isPPTOn_linearKeyGenProb F hd) (isPPTOn_linearBitEncryptProb F hd)

/-- Uniform strict-PPT reduction from `DLIN` to chosen-plaintext oracle security
`Encryption.WordINDCPAOracle` for bitwise Linear Encryption
`(linearKeyGenProb F d, linearWordEncryptProb F d)` whenever `d` is computable in polynomial
time. -/
theorem DLIN.wordINDCPAOracle_linearWordEncryptProb {F : PrimeOrderGroupFamily} {d : ℕ → F.Desc}
    (hDLIN : DLIN F (fun n => PMF.pure (d n)))
    (hd : ComputableInPolyTime d encUnary F.encDesc) :
    WordINDCPAOracle (linearKeyGenProb F d) (linearWordEncryptProb F d) :=
  (hDLIN.wordINDCPA_linearWordEncryptProb hd).wordINDCPAOracle
    (isPPTOn_linearWordEncryptProb F hd)

end CPAToDLIN

end Cslib.Crypto.LinearEncryption
