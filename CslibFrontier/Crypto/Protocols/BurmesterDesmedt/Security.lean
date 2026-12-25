/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Protocols.BurmesterDesmedt.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Range
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.DiffieHellman.Order
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Foundations.Data.ZMod.Neighbors
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel
import CslibFrontier.Tactic.UpdateSimp

/-!
# Burmester–Desmedt Two-Round Group Key Agreement: Single-Session Passive Security under DDH

Proves **single-session** (single-execution, passive eavesdropping, no `Execute`/`Reveal`/`Corrupt`
oracles) key-indistinguishability security of the Burmester–Desmedt (EUROCRYPT 1994) two-round
`m`-party group key agreement protocol in the standard model under `PrimeOrderGroupFamily.DDH`,
with zero random-oracle or non-DDH assumptions.

The proof constructs a `2 * m n`-hybrid reduction (`bdWordEmbedDDH`) from a single DDH challenge
for any polynomial-time unary party count `m : ℕ → ℕ` satisfying `3 ≤ m n` and
`m n < F.order d` on the setup support:

* On forward hops `0 ≤ j < m n`, edge `j` in the ring exponent cycle `(r_i * r_{i+1}) • g` is
  replaced by an independent uniform group element `s_j • g`.
* At the midpoint `j = m n`, shifting every `s_i` by a constant offset cancels in all adjacent
  differences `(s_i - s_{i-1}) • g` while shifting the group key `(∑ i, s_i) • g` by
  `(m n : ZMod q) • δ • g`, which is uniform and independent of the transcript since
  `0 < m n < F.order d` and `F.order d` is prime.
* On reverse hops `m n ≤ j < 2 * m n`, edges are un-randomized back down to `(r_i * r_{i+1}) • g`
  with an independent uniform group key and negated adversary bit so every hop telescopes with `+1`
  sign.

## Source mapping

* Burmester and Desmedt (EUROCRYPT 1994, LNCS 950, pp. 275–286) introduce the two-round protocol;
  Katz and Yung (CRYPTO 2003, LNCS 2729, pp. 110–125 / *J. Cryptology* 20(1):85–113, 2007) give
  the standard-model DDH passive-security analysis (with multi-session `Execute` queries).
* **Single-session vs. multi-session:** `BDWordPassiveSecure` and `BDPassiveSecure` formalize the
  core single-session passive eavesdropping experiment (a single transcript and challenge key, no
  `Execute`, `Reveal`, or `Corrupt` oracles); lifting to multi-session `Execute` queries via a
  session hybrid is not formalized here.
* **Domain hypotheses:** `3 ≤ m n` ensures distinct cyclic neighbors `k + 1 ≠ k - 1`;
  `m n < F.order d` ensures `(m n : ZMod (F.order d)) ≠ 0` so the midpoint constant-shift argument
  uniformizes the group key.
* **Approximate nonzero exponent sampling:** `bdWordRealRun` and `bdWordIdealRun` sample party
  exponents with `F.sampleNonzeroExp n d` (statistically `2⁻ⁿ`-close to uniform units
  `(ZMod (F.order d))ˣ` and `(F.order d)⁻¹ + 2⁻ⁿ`-close to uniform on `ZMod (F.order d)`),
  incurring the explicit `(2 * m n + 1) / 2 ^ n`, `(8 * m n + 2) / 2 ^ n`, and expected
  inverse-order `2 * m n * E[(F.order d)⁻¹]` statistical loss terms.
* **Key derivation:** `bdWordDeriveKey_honest_eq_bdWordGroupKey` and
  `of_mem_support_bdWordRealRun` in `Scheme.lean` bridge honest per-party derivation (`deriveKey`)
  to the cyclic group key (`groupKey` / `K_BD`) across the full honest support.

## Main definitions

* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdTypedRealDist`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdTypedIdealDist`: exact typed single-session
  transcript-and-key distributions over `ZMod m → ZMod (F.order d)`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordPassiveRealGame`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdWordPassiveIdealGame`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.BDWordPassiveSecure`: word-level single-session
  passive key indistinguishability.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.bdTypedPassiveRealGame`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.bdTypedPassiveIdealGame`,
  `Cslib.Crypto.Protocols.BurmesterDesmedt.BDPassiveSecure`: typed single-session passive key
  indistinguishability over `F.Carrier d`.

## Main results

* `Cslib.Crypto.Protocols.BurmesterDesmedt.isPPT_bdWordEmbedDDH`: the single-DDH hybrid reduction
  `bdWordEmbedDDH` is probabilistic polynomial time whenever `m` is computable in polynomial time
  in unary and `A` is PPT.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.advantage_bdWordPassive_le_ddh`: explicit concrete
  advantage bound reducing word-level single-session passive security to `2 * m n` times the DDH
  advantage plus negligible `sampleExp` and `sampleModNat` statistical errors.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.PrimeOrderGroupFamily.DDH.bdWordPassiveSecure`:
  `F.DDH setup` implies `BDWordPassiveSecure F setup m`.
* `Cslib.Crypto.Protocols.BurmesterDesmedt.PrimeOrderGroupFamily.DDH.bdTypedPassiveSecure`: for any
  `PrimeOrderGroupFamily`, `F.DDH setup` implies `BDPassiveSecure F setup m`.
-/

public section

namespace Cslib.Crypto.Protocols.BurmesterDesmedt

open Cslib.Crypto
open Cslib.Probability
open Turing.MultiTapeTM
open Cslib.ForMathlib.ZMod (add_one_ne_self sub_one_ne_self add_one_ne_sub_one)
open scoped ENNReal NNReal

section AlgebraicAndPMFHelpers

private def finToZModFunEquiv (m : ℕ) [NeZero m] (α : Type*) :
    (Fin m → α) ≃ (ZMod m → α) where
  toFun f i := f ⟨i.val, ZMod.val_lt i⟩
  invFun g i := g (i : ZMod m)
  left_inv f := funext fun i => by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  right_inv g := funext fun i => congrArg g (ZMod.natCast_zmod_val i)

private noncomputable def bdEmbedSampleExps (F : PrimeOrderGroupFamily) (m n : ℕ)
    (d : F.Desc) : ProbComp (List ℕ) :=
  OracleComp.replicate m (F.sampleExp n d)

private theorem advantage_bind_replicate_of_closeTo (F : PrimeOrderGroupFamily)
    (m : ℕ) [NeZero m] (d : F.Desc) {p : ProbComp ℕ} {ε : ℝ≥0}
    (hp : CloseTo ((ProbComp.eval p).map (Nat.cast : ℕ → ZMod (F.order d)))
      (PMF.uniformOfFintype (ZMod (F.order d))) (ε : ℝ≥0∞))
    (f : List ℕ → Game) (g : (ZMod m → ZMod (F.order d)) → Game)
    (hfg : ∀ a : Fin m → ℕ, f (List.ofFn a) =
      g fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))) :
    Game.advantage ((ProbComp.eval (OracleComp.replicate m p)).bind f)
      ((PMF.uniformOfFintype (ZMod m → ZMod (F.order d))).bind g) ≤
      (m : ℝ≥0) * ε := by
  have hunif : (PMF.uniformOfFintype (ZMod m → ZMod (F.order d))).bind g =
      (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind
        (g ∘ finToZModFunEquiv m (ZMod (F.order d))) := by
    rw [PMF.iid_uniformOfFintype]
    relabel_uniform (finToZModFunEquiv m (ZMod (F.order d))).symm with x
    simp
  rw [ProbComp.eval_replicate_iid, PMF.bind_map, hunif]
  have h := Game.coe_advantage_bind_le_of_closeTo (CloseTo.piFin (k := m) fun _ => hp)
    (g ∘ finToZModFunEquiv m (ZMod (F.order d)))
  rw [PMF.piFin_const, PMF.piFin_const, PMF.iid_map, PMF.bind_map, ← ENNReal.coe_natCast,
    ← ENNReal.coe_mul] at h
  exact ENNReal.coe_le_coe.1 (by simpa only [Function.comp_def, hfg, finToZModFunEquiv,
    Equiv.coe_fn_mk] using h)

private theorem advantage_bind_replicate_sampleExp_ofFn_le (F : PrimeOrderGroupFamily)
    (m n : ℕ) [NeZero m] (d : F.Desc)
    (f : List ℕ → Game) (g : (ZMod m → ZMod (F.order d)) → Game)
    (hfg : ∀ a : Fin m → ℕ, f (List.ofFn a) =
      g fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))) :
    Game.advantage ((bdEmbedSampleExps F m n d).eval.bind f)
      ((PMF.uniformOfFintype (ZMod m → ZMod (F.order d))).bind g) ≤
      (m : ℝ≥0) / 2 ^ n := by
  have h := advantage_bind_replicate_of_closeTo F m d
    (F.closeTo_uniform_sampleExp n d).symm f g hfg
  simpa only [bdEmbedSampleExps, mul_one_div] using h

private theorem advantage_bind_bdWordSampleExps_ofFn_le (F : PrimeOrderGroupFamily)
    (m n : ℕ) [NeZero m] (d : F.Desc)
    (f : List ℕ → Game) (g : (ZMod m → ZMod (F.order d)) → Game)
    (hfg : ∀ a : Fin m → ℕ, f (List.ofFn a) =
      g fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))) :
    Game.advantage ((bdWordSampleExps F m n d).eval.bind f)
      ((PMF.uniformOfFintype (ZMod m → ZMod (F.order d))).bind g) ≤
      (m : ℝ≥0) / 2 ^ n + (m : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ := by
  have hone : CloseTo
      ((ProbComp.eval (F.sampleNonzeroExp n d)).map (Nat.cast : ℕ → ZMod (F.order d)))
      (PMF.uniformOfFintype (ZMod (F.order d)))
      (((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
    Game.closeTo_iff_forall_advantage_bind_le.2 fun test => by
      rw [PMF.bind_map]
      exact F.advantage_bind_sampleNonzeroExp_le n d test
  exact (advantage_bind_replicate_of_closeTo F m d hone f g hfg).trans_eq (by ring)

end AlgebraicAndPMFHelpers

/-! ### Exact typed and word-level passive security definitions -/

section PassiveGames

/-- Exact typed Burmester–Desmedt real transcript-and-key distribution over `ZMod m → ZMod q`. -/
@[expose] noncomputable def bdTypedRealDist (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (d : F.Desc) : PMF (List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) := do
  let r ← PMF.uniformOfFintype (ZMod m → ZMod (F.order d))
  let zs := List.ofFn fun i : Fin m => round1Pub (F.generator d) r (i : ZMod m)
  let xs := List.ofFn fun i : Fin m =>
    round2OfPub r (round1Pub (F.generator d) r) (i : ZMod m)
  return (zs, xs, groupKey (F.generator d) r)

/-- Exact typed Burmester–Desmedt ideal transcript-and-key distribution with uniform key. -/
@[expose] noncomputable def bdTypedIdealDist (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (d : F.Desc) : PMF (List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) := do
  let r ← PMF.uniformOfFintype (ZMod m → ZMod (F.order d))
  let kExp ← PMF.uniformOfFintype (ZMod (F.order d))
  let zs := List.ofFn fun i : Fin m => round1Pub (F.generator d) r (i : ZMod m)
  let xs := List.ofFn fun i : Fin m =>
    round2OfPub r (round1Pub (F.generator d) r) (i : ZMod m)
  return (zs, xs, kExp • F.generator d)

/-- Word-level passive Burmester–Desmedt real game. -/
@[expose] noncomputable def bdWordPassiveRealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (bdWordRealRun F (m n) n d).eval.bind fun t =>
      let (zs, xs, kW) := t
      (A n d zs xs kW).eval

/-- Word-level passive Burmester–Desmedt ideal game. -/
@[expose] noncomputable def bdWordPassiveIdealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (bdWordIdealRun F (m n) n d).eval.bind fun t =>
      let (zs, xs, kW) := t
      (A n d zs xs kW).eval

/-- Single-session passive key indistinguishability for word-level distinguishers against
Burmester–Desmedt (no `Execute`, `Reveal`, or `Corrupt` oracles). -/
@[expose] def BDWordPassiveSecure (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (m : ℕ → ℕ) : Prop :=
  ∀ A : BDWordDistinguisher F, A.IsPPT →
    Negligible fun n =>
      (bdWordPassiveRealGame F setup m A n).advantage
        (bdWordPassiveIdealGame F setup m A n)

/-- Typed passive Burmester–Desmedt real game over `F.Carrier d`. -/
@[expose] noncomputable def bdTypedPassiveRealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) [∀ n, NeZero (m n)]
    (A : BDPassiveDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (bdTypedRealDist F (m n) d).bind fun t =>
      let (zs, xs, k) := t
      (A n d zs xs k).eval

/-- Typed passive Burmester–Desmedt ideal game over `F.Carrier d`. -/
@[expose] noncomputable def bdTypedPassiveIdealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) [∀ n, NeZero (m n)]
    (A : BDPassiveDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (bdTypedIdealDist F (m n) d).bind fun t =>
      let (zs, xs, k) := t
      (A n d zs xs k).eval

/-- Single-session passive key indistinguishability for typed distinguishers over `F.Carrier d`
(no `Execute`, `Reveal`, or `Corrupt` oracles). -/
@[expose] def BDPassiveSecure (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (m : ℕ → ℕ) [∀ n, NeZero (m n)] : Prop :=
  ∀ A : BDPassiveDistinguisher F, A.IsPPT →
    Negligible fun n =>
      (bdTypedPassiveRealGame F setup m A n).advantage
        (bdTypedPassiveIdealGame F setup m A n)

private noncomputable def encodeTranscript (F : PrimeOrderGroupFamily) (d : F.Desc)
    (t : List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) :
    List (List Bool) × List (List Bool) × List Bool :=
  let (zs, xs, k) := t
  (zs.map (F.encode d), xs.map (F.encode d), F.encode d k)

private noncomputable def encodeHonestTranscript (F : PrimeOrderGroupFamily) (m : ℕ)
    (d : F.Desc) (r : ZMod m → ZMod (F.order d)) (kElem : F.Carrier d) :
    List (List Bool) × List (List Bool) × List Bool :=
  (List.ofFn fun i : Fin m => F.encode d (round1Pub (F.generator d) r (i : ZMod m)),
   List.ofFn fun i : Fin m =>
     F.encode d (round2OfPub r (round1Pub (F.generator d) r) (i : ZMod m)),
   F.encode d kElem)

private theorem advantage_bdWordRealRun_typed_le (F : PrimeOrderGroupFamily)
    (m n : ℕ) [NeZero m] (d : F.Desc)
    (test : List (List Bool) × List (List Bool) × List Bool → Game) :
    Game.advantage
      ((bdWordRealRun F m n d).eval.bind test)
      ((bdTypedRealDist F m d).bind fun t => test (encodeTranscript F d t)) ≤
      (m : ℝ≥0) / 2 ^ n + (m : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ := by
  simp only [bdWordRealRun, bdTypedRealDist, pmf_norm, encodeTranscript, List.map_ofFn]
  refine advantage_bind_bdWordSampleExps_ofFn_le F m n d _ _ fun a => ?_
  rw [bdWordRound2OfExps_ofFn, bdWordRound1_ofFn, bdWordGroupKey_ofFn]

private theorem advantage_bdWordIdealRun_typed_le (F : PrimeOrderGroupFamily)
    (m n : ℕ) [NeZero m] (d : F.Desc)
    (test : List (List Bool) × List (List Bool) × List Bool → Game) :
    Game.advantage
      ((bdWordIdealRun F m n d).eval.bind test)
      ((bdTypedIdealDist F m d).bind fun t => test (encodeTranscript F d t)) ≤
      ((m : ℝ≥0) + 1) / 2 ^ n + (m : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ := by
  simp only [bdWordIdealRun, bdTypedIdealDist, pmf_norm, encodeTranscript, List.map_ofFn]
  rw [show ((m : ℝ≥0) + 1) / 2 ^ n + (m : ℝ≥0) * (F.order d : ℝ≥0)⁻¹ =
      ((m : ℝ≥0) / 2 ^ n + (m : ℝ≥0) * (F.order d : ℝ≥0)⁻¹) + 1 / 2 ^ n by ring]
  let mid : Game := (PMF.uniformOfFintype (ZMod m → ZMod (F.order d))).bind fun r =>
    (F.sampleExp n d).eval.bind fun kExp =>
      test (encodeHonestTranscript F m d r ((kExp : ZMod (F.order d)) • F.generator d))
  game_trans [mid] using [
    advantage_bind_bdWordSampleExps_ofFn_le F m n d _ _ fun a =>
      congrArg (PMF.bind _) (funext fun kExp => by
        rw [bdWordRound2OfExps_ofFn, bdWordRound1_ofFn, bdWordRound1Share, F.smul_encode]
        rfl),
    Game.advantage_bind_le_of_support _ _ _ fun r _ =>
      F.advantage_bind_sampleExp_le n d fun kExp =>
        test (encodeHonestTranscript F m d r (kExp • F.generator d))]

end PassiveGames

/-! ### `m`-edge hybrid sequence and single-DDH involution embeddings -/

section HybridInvolution

private def bdHybridScalar {m q : ℕ} (k : ℕ) (r s : ZMod m → ZMod q) (i : ZMod m) : ZMod q :=
  if i.val < k then s i else r i * r (i + 1)

private noncomputable def bdHybridTyped (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (d : F.Desc) (k : ℕ) (useUniformKey : Bool) :
    PMF (List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) := do
  let r ← PMF.uniformOfFintype (ZMod m → ZMod (F.order d))
  let s ← PMF.uniformOfFintype (ZMod m → ZMod (F.order d))
  let kExp ← PMF.uniformOfFintype (ZMod (F.order d))
  let p := bdHybridScalar k r s
  let zs := List.ofFn fun i : Fin m => r (i : ZMod m) • F.generator d
  let xs := List.ofFn fun i : Fin m =>
    (p (i : ZMod m) - p ((i : ZMod m) - 1)) • F.generator d
  let kElem :=
    if useUniformKey then kExp • F.generator d else (∑ i : ZMod m, p i) • F.generator d
  return (zs, xs, kElem)

private theorem bdHybridTyped_zero_false (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (d : F.Desc) : bdHybridTyped F m d 0 false = bdTypedRealDist F m d := by
  simp only [bdHybridTyped, bdTypedRealDist, bdHybridScalar, pmf_norm, Nat.not_lt_zero,
    ↓reduceIte, Bool.false_eq_true, PMF.bind_const, round1Pub, round2OfPub, groupKey,
    Finset.sum_smul, sub_smul, smul_sub, smul_smul, sub_add_cancel]
  refine congrArg (PMF.bind _) (funext fun r => congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ rfl)))
  exact congrArg List.ofFn (funext fun i => by rw [mul_comm (r ((i : ZMod m) - 1))])

private theorem bdHybridTyped_zero_true (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (d : F.Desc) : bdHybridTyped F m d 0 true = bdTypedIdealDist F m d := by
  simp only [bdHybridTyped, bdTypedIdealDist, bdHybridScalar, pmf_norm, Nat.not_lt_zero,
    ↓reduceIte, PMF.bind_const, round1Pub, round2OfPub, sub_smul, smul_sub, smul_smul,
    sub_add_cancel]
  refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun _ =>
    congrArg PMF.pure (Prod.ext rfl (Prod.ext ?_ rfl))))
  exact congrArg List.ofFn (funext fun i => by rw [mul_comm (r ((i : ZMod m) - 1))])

private def bdShiftInv (m q : ℕ) [Fact q.Prime] [NeZero m]
    (p : (ZMod m → ZMod q) × ZMod q) : (ZMod m → ZMod q) × ZMod q :=
  (fun i => p.1 i + (m : ZMod q)⁻¹ * (p.2 - ∑ j : ZMod m, p.1 j), ∑ j : ZMod m, p.1 j)

private theorem bdShiftInv_sum {m q : ℕ} [Fact q.Prime] [NeZero m] (hmq : m < q)
    (p : (ZMod m → ZMod q) × ZMod q) :
    ∑ i : ZMod m, (bdShiftInv m q p).1 i = p.2 := by
  have hm0 : (m : ZMod q) ≠ 0 := fun h =>
    (Nat.le_of_dvd (NeZero.pos m) ((ZMod.natCast_eq_zero_iff m q).mp h)).not_gt hmq
  simp only [bdShiftInv, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hm0, one_mul, add_sub_cancel]

private theorem bdShiftInv_involutive {m q : ℕ} [Fact q.Prime] [NeZero m] (hmq : m < q) :
    Function.Involutive (bdShiftInv m q) := fun p => by
  refine Prod.ext (funext fun i => ?_) (bdShiftInv_sum hmq p)
  dsimp only [bdShiftInv]
  rw [show ∑ j : ZMod m, (p.1 j + (m : ZMod q)⁻¹ * (p.2 - ∑ k : ZMod m, p.1 k)) = p.2 from
    bdShiftInv_sum hmq p]
  ring

private theorem bdHybridTyped_m_false_eq_true (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (d : F.Desc) (hmq : m < F.order d) :
    bdHybridTyped F m d m false = bdHybridTyped F m d m true := by
  simp only [bdHybridTyped, bdHybridScalar, ZMod.val_lt, ↓reduceIte, pmf_norm, Bool.false_eq_true]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  relabel_uniform (bdShiftInv_involutive hmq).toPerm with p
  simp [bdShiftInv]

private def bdEmbedZ (F : PrimeOrderGroupFamily) (m : ℕ) (d : F.Desc) (k : ℕ)
    (u v : F.Carrier d) (r : ZMod m → ZMod (F.order d)) (i : ZMod m) : F.Carrier d :=
  let k0 : ZMod m := (k : ZMod m)
  if i = k0 then u else if i = k0 + 1 then v else r i • F.generator d

private def bdEmbedTerm (F : PrimeOrderGroupFamily) (m : ℕ) (d : F.Desc) (k : ℕ)
    (u v w : F.Carrier d) (r s : ZMod m → ZMod (F.order d)) (i : ZMod m) : F.Carrier d :=
  let k0 : ZMod m := (k : ZMod m)
  if i.val < k then s i • F.generator d
  else if i = k0 then w
  else if i = k0 + 1 then r (k0 + 2) • v
  else if i = k0 - 1 then r (k0 - 1) • u
  else (r i * r (i + 1)) • F.generator d

private noncomputable def bdEmbedTyped (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (d : F.Desc) (k : ℕ) (useUniformKey : Bool) (t : F.Carrier d × F.Carrier d × F.Carrier d) :
    PMF (List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) := do
  let (u, v, w) := t
  let r ← PMF.uniformOfFintype (ZMod m → ZMod (F.order d))
  let s ← PMF.uniformOfFintype (ZMod m → ZMod (F.order d))
  let kExp ← PMF.uniformOfFintype (ZMod (F.order d))
  let zs := List.ofFn fun i : Fin m => bdEmbedZ F m d k u v r (i : ZMod m)
  let xs := List.ofFn fun i : Fin m =>
    bdEmbedTerm F m d k u v w r s (i : ZMod m) -
      bdEmbedTerm F m d k u v w r s ((i : ZMod m) - 1)
  let kElem :=
    if useUniformKey then kExp • F.generator d
    else ∑ i : ZMod m, bdEmbedTerm F m d k u v w r s i
  return (zs, xs, kElem)

private def bdRealUpdateEquiv {m q : ℕ} (hm : 2 ≤ m) (k0 : ZMod m) :
    (ZMod q × ZMod q) × (ZMod m → ZMod q) ≃ (ZMod m → ZMod q) × (ZMod q × ZMod q) where
  toFun p := (Function.update (Function.update p.2 k0 p.1.1) (k0 + 1) p.1.2,
    (p.2 k0, p.2 (k0 + 1)))
  invFun p := ((p.1 k0, p.1 (k0 + 1)),
    Function.update (Function.update p.1 k0 p.2.1) (k0 + 1) p.2.2)
  left_inv := by
    rintro ⟨⟨α, β⟩, r⟩
    have hne : k0 + 1 ≠ k0 := add_one_ne_self hm k0
    refine Prod.ext (Prod.ext (by simp [hne.symm]) (by simp)) (funext fun i => ?_)
    by_cases h1 : i = k0 + 1
    · simp [h1]
    · by_cases h0 : i = k0
      · simp [h0, hne.symm]
      · simp [h1, h0]
  right_inv := by
    rintro ⟨r, ⟨α, β⟩⟩
    have hne : k0 + 1 ≠ k0 := add_one_ne_self hm k0
    refine Prod.ext (funext fun i => ?_) (Prod.ext (by simp [hne.symm]) (by simp))
    by_cases h1 : i = k0 + 1
    · simp [h1]
    · by_cases h0 : i = k0
      · simp [h0, hne.symm]
      · simp [h1, h0]

private def bdRandomUpdateEquiv {m q : ℕ} (k0 : ZMod m) :
    ZMod q × (ZMod m → ZMod q) ≃ (ZMod m → ZMod q) × ZMod q where
  toFun p := (Function.update p.2 k0 p.1, p.2 k0)
  invFun p := (p.1 k0, Function.update p.1 k0 p.2)
  left_inv := by
    rintro ⟨γ, s⟩
    refine Prod.ext (by simp) (funext fun i => ?_)
    by_cases h : i = k0 <;> simp [h]
  right_inv := by
    rintro ⟨s, γ⟩
    refine Prod.ext (funext fun i => ?_) (by simp)
    by_cases h : i = k0 <;> simp [h]

private theorem bdEmbedZ_eq (F : PrimeOrderGroupFamily) {m : ℕ} (hm : 2 ≤ m)
    (d : F.Desc) (k : ℕ) (r : ZMod m → ZMod (F.order d)) (α β : ZMod (F.order d)) (i : ZMod m) :
    bdEmbedZ F m d k (α • F.generator d) (β • F.generator d) r i =
      Function.update (Function.update r (k : ZMod m) α) ((k : ZMod m) + 1) β i •
        F.generator d := by
  have hne := add_one_ne_self hm (k : ZMod m)
  dsimp only [bdEmbedZ]
  split_ifs <;> simp_all [Function.update_of_ne, hne.symm]

private theorem bdEmbedTerm_real_eq (F : PrimeOrderGroupFamily) {m : ℕ} (hm : 3 ≤ m)
    (d : F.Desc) (k : ℕ) (r s : ZMod m → ZMod (F.order d)) (α β : ZMod (F.order d)) (i : ZMod m) :
    bdEmbedTerm F m d k (α • F.generator d) (β • F.generator d) ((α * β) • F.generator d) r s i =
      bdHybridScalar k (Function.update (Function.update r (k : ZMod m) α) ((k : ZMod m) + 1) β)
        s i • F.generator d := by
  dsimp only [bdEmbedTerm, bdHybridScalar]
  set k0 : ZMod m := (k : ZMod m)
  have hm2 : 2 ≤ m := by omega
  have hne0 : k0 + 1 ≠ k0 := add_one_ne_self hm2 k0
  have hne1 : k0 - 1 ≠ k0 := sub_one_ne_self hm2 k0
  have hne2 : k0 + 1 ≠ k0 - 1 := add_one_ne_sub_one hm k0
  have h2ne0 : k0 + 2 ≠ k0 := fun h => hne2 (by rw [show k0 + 1 = (k0 + 2) - 1 by ring, h])
  have h2ne1 : k0 + 2 ≠ k0 + 1 := by
    simpa [add_assoc, one_add_one_eq_two] using add_one_ne_self hm2 (k0 + 1)
  split_ifs with hlt h0 h1 h2
  · rfl
  · subst h0
    update_simp
  · subst h1
    rw [smul_smul, mul_comm, add_assoc, one_add_one_eq_two, Function.update_of_ne h2ne1,
      Function.update_of_ne h2ne0]
    update_simp
  · subst h2
    rw [smul_smul, sub_add_cancel]
    update_simp
  · have hi10 : i + 1 ≠ k0 := fun h => h2 (by linear_combination h)
    have hi11 : i + 1 ≠ k0 + 1 := fun h => h0 (by simpa using h)
    update_simp

private theorem bdEmbedTerm_random_eq (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {k : ℕ} (hkm : k < m) (d : F.Desc) (r s : ZMod m → ZMod (F.order d))
    (α β γ : ZMod (F.order d)) (i : ZMod m) :
    bdEmbedTerm F m d k (α • F.generator d) (β • F.generator d) (γ • F.generator d) r s i =
      bdHybridScalar (k + 1)
        (Function.update (Function.update r (k : ZMod m) α) ((k : ZMod m) + 1) β)
        (Function.update s (k : ZMod m) γ) i • F.generator d := by
  by_cases h0 : i = (k : ZMod m)
  · simp [h0, bdEmbedTerm, bdHybridScalar, ZMod.val_natCast_of_lt hkm]
  · have hlt : i.val < k + 1 ↔ i.val < k := by
      have hne : i.val ≠ k := fun h => h0 (by rw [← ZMod.natCast_zmod_val i, h])
      omega
    simpa only [bdEmbedTerm, bdHybridScalar, h0, ↓reduceIte, hlt, Function.update_of_ne h0] using
      bdEmbedTerm_real_eq F hm d k r s α β i

private def bdHybridTuple (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m] (d : F.Desc) (k : ℕ)
    (useUniformKey : Bool) (r s : ZMod m → ZMod (F.order d)) (kExp : ZMod (F.order d)) :
    List (F.Carrier d) × List (F.Carrier d) × F.Carrier d :=
  let p := bdHybridScalar k r s
  (List.ofFn fun i : Fin m => r (i : ZMod m) • F.generator d,
   List.ofFn fun i : Fin m => (p (i : ZMod m) - p ((i : ZMod m) - 1)) • F.generator d,
   if useUniformKey then kExp • F.generator d else (∑ i : ZMod m, p i) • F.generator d)

private theorem ddhRealTupleLaw_bind_bdEmbedTyped (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (hm : 3 ≤ m) (d : F.Desc) (k : ℕ) (useUniformKey : Bool) :
    (F.ddhRealTupleLaw d).bind (bdEmbedTyped F m d k useUniformKey) =
      bdHybridTyped F m d k useUniformKey := by
  have hm2 : 2 ≤ m := by omega
  let cont (r : ZMod m → ZMod (F.order d)) :=
    (PMF.uniformOfFintype (ZMod m → ZMod (F.order d))).bind fun s =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun kExp =>
        PMF.pure (bdHybridTuple F m d k useUniformKey r s kExp)
  refine (?_ : _ = (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun ab =>
      (PMF.uniformOfFintype (ZMod m → ZMod (F.order d))).bind fun r =>
        cont (bdRealUpdateEquiv (q := F.order d) hm2 (k : ZMod m) (ab, r)).1).trans
    (Probability.PMF.uniformOfFintype_bind_bind_fst_equiv (bdRealUpdateEquiv hm2 (k : ZMod m)) cont)
  rw [← PMF.uniformOfFintype_prod]
  simp only [PrimeOrderGroupFamily.ddhRealTupleLaw, bdEmbedTyped, pmf_norm, cont, bdHybridTuple,
    bdRealUpdateEquiv, Equiv.coe_fn_mk, bdEmbedZ_eq F hm2, bdEmbedTerm_real_eq F hm, ← sub_smul,
    ← Finset.sum_smul]

private theorem ddhRandomTupleLaw_bind_bdEmbedTyped (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (hm : 3 ≤ m) {k : ℕ} (hkm : k < m) (d : F.Desc) (useUniformKey : Bool) :
    (F.ddhRandomTupleLaw d).bind (bdEmbedTyped F m d k useUniformKey) =
      bdHybridTyped F m d (k + 1) useUniformKey := by
  have hm2 : 2 ≤ m := by omega
  let cont (r s : ZMod m → ZMod (F.order d)) :=
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun kExp =>
      PMF.pure (bdHybridTuple F m d (k + 1) useUniformKey r s kExp)
  refine (?_ : _ = (PMF.uniformOfFintype (ZMod (F.order d) × ZMod (F.order d))).bind fun ab =>
      (PMF.uniformOfFintype (ZMod m → ZMod (F.order d))).bind fun r =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
          (PMF.uniformOfFintype (ZMod m → ZMod (F.order d))).bind fun s =>
            cont (bdRealUpdateEquiv (q := F.order d) hm2 (k : ZMod m) (ab, r)).1
              (bdRandomUpdateEquiv (q := F.order d) (k : ZMod m) (γ, s)).1).trans ?_
  · rw [← PMF.uniformOfFintype_prod]
    simp only [PrimeOrderGroupFamily.ddhRandomTupleLaw, bdEmbedTyped, pmf_norm, cont, bdHybridTuple,
      bdRealUpdateEquiv, bdRandomUpdateEquiv, Equiv.coe_fn_mk, bdEmbedZ_eq F hm2,
      bdEmbedTerm_random_eq F hm hkm, ← sub_smul, ← Finset.sum_smul]
    pmf_swap
  · simp_rw [Probability.PMF.uniformOfFintype_bind_bind_fst_equiv
      (bdRandomUpdateEquiv (q := F.order d) (k : ZMod m))]
    exact Probability.PMF.uniformOfFintype_bind_bind_fst_equiv
      (bdRealUpdateEquiv (q := F.order d) hm2 (k : ZMod m))
      (fun r => (PMF.uniformOfFintype (ZMod m → ZMod (F.order d))).bind (cont r))

end HybridInvolution

/-! ### Executable word-level DDH reduction and security theorems -/

section WordReduction

private noncomputable def bdGatedAddBound (F : PrimeOrderGroupFamily) (d : F.Desc)
    (acc w : List Bool) : List Bool :=
  let b := F.elemLenBound d
  let s := F.add (d, acc, w)
  if acc.length ≤ b && w.length ≤ b && s.length ≤ b then s else F.encode d 0

private noncomputable def bdGatedSum (F : PrimeOrderGroupFamily) (d : F.Desc)
    (terms : List (List Bool)) : List Bool :=
  terms.foldl (bdGatedAddBound F d) (F.encode d 0)

private noncomputable def bdEmbedTermsRaw (F : PrimeOrderGroupFamily) (mVal : ℕ) (d : F.Desc)
    (uW vW wW : List Bool) (rs ss : List ℕ) (idx : ℕ) : List (List Bool) :=
  ((List.range mVal).zip (rs.zip (ss.zip (bdRotateLeft1 rs)))).map fun t =>
    if t.1 < idx then F.smul (d, t.2.2.1, F.encode d (F.generator d))
    else if t.1 == idx then wW
    else if t.1 == (idx + 1) % mVal then F.smul (d, rs.getD ((idx + 2) % mVal) 0, vW)
    else if t.1 == (idx + mVal - 1) % mVal then F.smul (d, rs.getD ((idx + mVal - 1) % mVal) 0, uW)
    else F.smul (d, (t.2.1 * t.2.2.2) % F.order d, F.encode d (F.generator d))

private noncomputable def bdWordEmbedTranscript (F : PrimeOrderGroupFamily) (mVal : ℕ) (d : F.Desc)
    (uW vW wW : List Bool) (rs ss : List ℕ) (kExp idx : ℕ) (rev : Bool) :
    List (List Bool) × List (List Bool) × List Bool :=
  let zs := ((List.range mVal).zip rs).map fun p =>
    if p.1 == idx then uW
    else if p.1 == (idx + 1) % mVal then vW
    else F.smul (d, p.2, F.encode d (F.generator d))
  let terms := bdEmbedTermsRaw F mVal d uW vW wW rs ss idx
  let xs := (terms.zip (bdRotateRight1 terms)).map fun p => F.wordSub d p.1 p.2
  let kW := if rev then F.smul (d, kExp, F.encode d (F.generator d)) else bdGatedSum F d terms
  (zs, xs, kW)

/-- Explicit PPT single-DDH adversary for `2 * m n`-hybrid single-session Burmester–Desmedt
passive security. -/
noncomputable def bdWordEmbedDDH (F : PrimeOrderGroupFamily) (m : ℕ → ℕ)
    (A : BDWordDistinguisher F) :
    ℕ → F.Desc × List Bool × List Bool × List Bool → ProbComp Bool :=
  fun n challenge => do
    let (d, uW, vW, wW) := challenge
    let j ← ProbComp.sampleModNat n (2 * m n)
    let rs ← bdEmbedSampleExps F (m n) n d
    let ss ← bdEmbedSampleExps F (m n) n d
    let kExp ← F.sampleExp n d
    let rev := m n ≤ j
    let idx := if j < m n then j else 2 * m n - 1 - j
    let (zs, xs, kW) := bdWordEmbedTranscript F (m n) d uW vW wW rs ss kExp idx rev
    let b ← A n d zs xs kW
    return if rev then !b else b

private theorem bdWordEmbedTranscript_terms (F : PrimeOrderGroupFamily) {mVal : ℕ} [NeZero mVal]
    (hm3 : 3 ≤ mVal) (d : F.Desc) (u v w : F.Carrier d) (a b : Fin mVal → ℕ)
    (idx : ℕ) (hidx : idx < mVal) :
    let r : ZMod mVal → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    let s : ZMod mVal → ZMod (F.order d) := fun i => (b ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    bdEmbedTermsRaw F mVal d (F.encode d u) (F.encode d v) (F.encode d w)
      (List.ofFn a) (List.ofFn b) idx =
      List.ofFn fun i : Fin mVal =>
        F.encode d (bdEmbedTerm F mVal d idx u v w r s (i : ZMod mVal)) := by
  intro r s
  have hPrev : (idx + mVal - 1) % mVal < mVal := Nat.mod_lt _ (by omega)
  have hNext2 : (idx + 2) % mVal < mVal := Nat.mod_lt _ (by omega)
  apply List.ext_getElem (by simp [bdEmbedTermsRaw])
  intro i hi _
  have him : i < mVal := by simpa [bdEmbedTermsRaw] using hi
  have hmod (x : ℕ) : i = x % mVal ↔ ((i : ZMod mVal) = (x : ZMod mVal)) :=
    ⟨fun h => by rw [h, ZMod.natCast_mod], fun h => by
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt him] using congrArg ZMod.val h⟩
  have hrNext : (bdRotateLeft1 (List.ofFn a))[i]'(by simp [him]) =
      a ⟨(i + 1) % mVal, Nat.mod_lt _ (by omega)⟩ := by
    simp [bdRotateLeft1_getElem (xs := List.ofFn a) i (by simp [him])]
  simp only [bdEmbedTermsRaw, List.getElem_map, List.getElem_zip, List.getElem_range,
    List.getElem_ofFn, hrNext, List.getD_eq_getElem?_getD, List.getElem?_ofFn, hPrev, hNext2,
    ↓reduceDIte, Option.getD_some, F.smul_encode, ZMod.natCast_mod, Nat.cast_mul, bdEmbedTerm,
    beq_iff_eq]
  have hlt : i < idx ↔ ((i : ZMod mVal)).val < idx := by
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt him]
  have heq0 : i = idx ↔ ((i : ZMod mVal) = (idx : ZMod mVal)) := by
    simpa [Nat.mod_eq_of_lt hidx] using hmod idx
  have heq1 : i = (idx + 1) % mVal ↔ ((i : ZMod mVal) = (idx : ZMod mVal) + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using hmod (idx + 1)
  have heqm : i = (idx + mVal - 1) % mVal ↔ ((i : ZMod mVal) = (idx : ZMod mVal) - 1) := by
    rw [← ZMod.natCast_add_sub_one_mod_eq_sub mVal idx]
    simpa [Nat.mod_mod] using hmod ((idx + mVal - 1) % mVal)
  have hsucc : ((i : ZMod mVal) + 1).val = (i + 1) % mVal := by
    rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast]
  have hpred : ((idx : ZMod mVal) - 1).val = (idx + mVal - 1) % mVal := by
    rw [← ZMod.natCast_add_sub_one_mod_eq_sub mVal idx, ZMod.val_natCast, Nat.mod_mod]
  have hidx2 : ((idx : ZMod mVal) + 2).val = (idx + 2) % mVal := by
    rw [← Nat.cast_ofNat, ← Nat.cast_add, ZMod.val_natCast]
  simp only [hlt, heq0, heq1, heqm]
  split_ifs <;> simp_all [r, s, ZMod.val_natCast, Nat.mod_eq_of_lt him]

private theorem bdWordEmbedTranscript_encode (F : PrimeOrderGroupFamily) {mVal : ℕ}
    [NeZero mVal] (hm3 : 3 ≤ mVal) (d : F.Desc)
    (u v w : F.Carrier d) (a b : Fin mVal → ℕ) (kExp idx : ℕ) (hidx : idx < mVal) (rev : Bool) :
    let r : ZMod mVal → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    let s : ZMod mVal → ZMod (F.order d) := fun i => (b ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    bdWordEmbedTranscript F mVal d (F.encode d u) (F.encode d v) (F.encode d w)
      (List.ofFn a) (List.ofFn b) kExp idx rev =
      (List.ofFn (fun i : Fin mVal => F.encode d (bdEmbedZ F mVal d idx u v r (i : ZMod mVal))),
       List.ofFn (fun i : Fin mVal => F.encode d
         (bdEmbedTerm F mVal d idx u v w r s (i : ZMod mVal) -
           bdEmbedTerm F mVal d idx u v w r s ((i : ZMod mVal) - 1))),
       F.encode d (if rev then (kExp : ZMod (F.order d)) • F.generator d
         else ∑ i : ZMod mVal, bdEmbedTerm F mVal d idx u v w r s i)) := by
  intro r s
  have hterms := bdWordEmbedTranscript_terms F hm3 d u v w a b idx hidx
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply List.ext_getElem (by simp [bdWordEmbedTranscript])
    intro i hi _
    have him : i < mVal := by simpa [bdWordEmbedTranscript] using hi
    have hmod (x : ℕ) : i = x % mVal ↔ ((i : ZMod mVal) = (x : ZMod mVal)) :=
      ⟨fun h => by rw [h, ZMod.natCast_mod], fun h => by
        simpa [ZMod.val_natCast, Nat.mod_eq_of_lt him] using congrArg ZMod.val h⟩
    have h0 : i = idx ↔ ((i : ZMod mVal) = (idx : ZMod mVal)) := by
      simpa [Nat.mod_eq_of_lt hidx] using hmod idx
    have h1 : i = (idx + 1) % mVal ↔ ((i : ZMod mVal) = (idx : ZMod mVal) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using hmod (idx + 1)
    simp only [bdWordEmbedTranscript, List.getElem_map, List.getElem_zip, List.getElem_range,
      List.getElem_ofFn, F.smul_encode, bdEmbedZ, beq_iff_eq, h0, h1]
    split_ifs <;> simp_all [r, ZMod.val_natCast, Nat.mod_eq_of_lt him]
  · simp only [bdWordEmbedTranscript, hterms]
    apply List.ext_getElem (by simp)
    intro i hi _
    have him : i < mVal := by simpa using hi
    simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn]
    rw [bdRotateRight1_getElem i (by simp [him])]
    simp only [List.getElem_ofFn, List.length_ofFn, F.wordSub_encode,
      ZMod.natCast_add_sub_one_mod_eq_sub mVal i]
    rfl
  · dsimp only [bdWordEmbedTranscript]
    split_ifs with hrev
    · simp [F.smul_encode]
    · rw [bdGatedSum, hterms]
      have hgate (l : List (F.Carrier d)) (init : F.Carrier d) :
          (l.map (F.encode d)).foldl (bdGatedAddBound F d) (F.encode d init) =
            F.encode d (init + l.sum) := by
        induction l generalizing init with
        | nil => simp
        | cons x l ih =>
          simp only [List.map_cons, List.foldl_cons, List.sum_cons, bdGatedAddBound, F.add_encode,
            F.length_encode_le_elemLenBound, decide_true, Bool.and_self, ↓reduceIte, ih, add_assoc]
      rw [show (List.ofFn fun i : Fin mVal =>
            F.encode d (bdEmbedTerm F mVal d idx u v w r s (i : ZMod mVal))) =
          (List.ofFn fun i : Fin mVal =>
            bdEmbedTerm F mVal d idx u v w r s (i : ZMod mVal)).map (F.encode d) from
          List.map_ofFn.symm, hgate, zero_add, List.sum_ofFn]
      refine congrArg (F.encode d) ?_
      cases mVal with
      | zero => omega
      | succ k =>
        exact Finset.sum_congr rfl fun (x : ZMod (k + 1)) _ =>
          congrArg (bdEmbedTerm F (k + 1) d idx u v w r s) (ZMod.natCast_zmod_val x)

@[fun_prop]
private theorem computableInPolyTime_bdGatedSum (F : PrimeOrderGroupFamily)
    {γ : Type} {enc : γ ↪ List Bool} {d : γ → F.Desc} {terms : γ → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hterms : ComputableInPolyTime terms enc (encList encBits)) :
    ComputableInPolyTime (fun x => bdGatedSum F (d x) (terms x)) enc encBits := by
  have hstep : ComputableInPolyTime
      (fun p : (F.Desc × List Bool) × List Bool => bdGatedAddBound F p.1.1 p.1.2 p.2)
      (encProd (encProd F.encDesc encBits) encBits) encBits := by
    have hb : ComputableInPolyTime
        (fun p : (F.Desc × List Bool) × List Bool => F.elemLenBound p.1.1)
        (encProd (encProd F.encDesc encBits) encBits) encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (F.computableInPolyTime_elemLenBound (by realize_ppt))
    unfold bdGatedAddBound
    realize_ppt
  refine ComputableInPolyTime.foldlWith_inv hd hterms
    (PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd) hstep
    (fun x acc => acc.length ≤ F.elemLenBound (d x))
    (fun x => F.length_encode_le_elemLenBound (d x) 0) ?_
    (size := fun x => F.elemLenBound (d x))
    (by simpa only [encUnary_apply, List.length_replicate] using
      (F.computableInPolyTime_elemLenBound hd).polyBounded_length)
    (fun _ _ h => h)
  intro x acc w _ _
  dsimp only [bdGatedAddBound]
  split_ifs with hc
  · exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hc).2
  · exact F.length_encode_le_elemLenBound (d x) 0

private structure BDEmbedCtx (F : PrimeOrderGroupFamily) where
  mVal : ℕ
  desc : F.Desc
  gW : List Bool
  uW : List Bool
  vW : List Bool
  wW : List Bool
  rs : List ℕ
  ss : List ℕ
  kExp : ℕ
  idx : ℕ
  idxNext : ℕ
  idxPrev : ℕ
  order : ℕ
  rPrev : ℕ
  rNext2 : ℕ
  rev : Bool

private enc_structure encBDEmbedCtx (F : PrimeOrderGroupFamily) : BDEmbedCtx F where
  mVal : encUnary,
  desc : F.encDesc,
  gW : encBits,
  uW : encBits,
  vW : encBits,
  wW : encBits,
  rs : (encList encNat),
  ss : (encList encNat),
  kExp : encNat,
  idx : encNat,
  idxNext : encNat,
  idxPrev : encNat,
  order : encNat,
  rPrev : encNat,
  rNext2 : encNat,
  rev : encBool

private noncomputable def bdCtxZStep (F : PrimeOrderGroupFamily)
    (p : BDEmbedCtx F × ℕ × ℕ) : List Bool :=
  if p.2.1 == p.1.idx then p.1.uW
  else if p.2.1 == p.1.idxNext then p.1.vW
  else F.smul (p.1.desc, p.2.2, p.1.gW)

private noncomputable def bdCtxTermStep (F : PrimeOrderGroupFamily)
    (p : BDEmbedCtx F × ℕ × ℕ × ℕ × ℕ) : List Bool :=
  if p.2.1 < p.1.idx then F.smul (p.1.desc, p.2.2.2.1, p.1.gW)
  else if p.2.1 == p.1.idx then p.1.wW
  else if p.2.1 == p.1.idxNext then F.smul (p.1.desc, p.1.rNext2, p.1.vW)
  else if p.2.1 == p.1.idxPrev then F.smul (p.1.desc, p.1.rPrev, p.1.uW)
  else F.smul (p.1.desc, (p.2.2.1 * p.2.2.2.2) % p.1.order, p.1.gW)

private noncomputable def bdCtxTerms (F : PrimeOrderGroupFamily) (q : BDEmbedCtx F) :
    List (List Bool) :=
  ((List.range q.mVal).zip (q.rs.zip (q.ss.zip (bdRotateLeft1 q.rs)))).map fun t =>
    bdCtxTermStep F (q, t)

private noncomputable def bdCtxTranscript (F : PrimeOrderGroupFamily) (q : BDEmbedCtx F) :
    List (List Bool) × List (List Bool) × List Bool :=
  let zs := ((List.range q.mVal).zip q.rs).map fun p => bdCtxZStep F (q, p)
  let terms := bdCtxTerms F q
  let xs := (terms.zip (bdRotateRight1 terms)).map fun p => F.wordSub q.desc p.1 p.2
  let kW := if q.rev then F.smul (q.desc, q.kExp, q.gW) else bdGatedSum F q.desc terms
  (zs, xs, kW)

private abbrev BDEmbedRaw4 (F : PrimeOrderGroupFamily) :=
  ((((ℕ × F.Desc × List Bool × List Bool × List Bool) × ℕ) × List ℕ) × List ℕ) × ℕ

private def bdEmbedIdx (m : ℕ → ℕ) (n j : ℕ) : ℕ :=
  if j < m n then j else 2 * m n - 1 - j

private noncomputable def bdEmbedCtxOf (F : PrimeOrderGroupFamily) (m : ℕ → ℕ)
    (x : BDEmbedRaw4 F) : BDEmbedCtx F :=
  ⟨m x.1.1.1.1.1, x.1.1.1.1.2.1, F.encode x.1.1.1.1.2.1 (F.generator x.1.1.1.1.2.1),
    x.1.1.1.1.2.2.1, x.1.1.1.1.2.2.2.1, x.1.1.1.1.2.2.2.2, x.1.1.2, x.1.2, x.2,
    bdEmbedIdx m x.1.1.1.1.1 x.1.1.1.2,
    (bdEmbedIdx m x.1.1.1.1.1 x.1.1.1.2 + 1) % m x.1.1.1.1.1,
    (bdEmbedIdx m x.1.1.1.1.1 x.1.1.1.2 + m x.1.1.1.1.1 - 1) % m x.1.1.1.1.1,
    F.order x.1.1.1.1.2.1,
    x.1.1.2.getD ((bdEmbedIdx m x.1.1.1.1.1 x.1.1.1.2 + m x.1.1.1.1.1 - 1) % m x.1.1.1.1.1) 0,
    x.1.1.2.getD ((bdEmbedIdx m x.1.1.1.1.1 x.1.1.1.2 + 2) % m x.1.1.1.1.1) 0,
    decide (m x.1.1.1.1.1 ≤ x.1.1.1.2)⟩

/-- `bdWordEmbedDDH` runs in probabilistic polynomial time on encoded DDH challenges whenever
the party count `m` is computable in polynomial time in unary and `A` is PPT. -/
theorem isPPT_bdWordEmbedDDH (F : PrimeOrderGroupFamily)
    {m : ℕ → ℕ} (hm : ComputableInPolyTime m encUnary encUnary)
    {A : BDWordDistinguisher F} (hA : A.IsPPT) :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits))))
      encBool (fun x => bdWordEmbedDDH F m A x.1 x.2) := by
  let E0 := encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits)))
  have hm0 : ComputableInPolyTime (fun x : ℕ × F.Desc × List Bool × List Bool × List Bool => m x.1)
      E0 encUnary := hm.comp (by realize_ppt)
  have htr0 : ComputableInPolyTime (bdCtxTranscript F) (encBDEmbedCtx F) encBDWordTuple := by
    clear hm hm0 hA
    let E := encBDEmbedCtx F
    have hrange : ComputableInPolyTime (fun q : BDEmbedCtx F => List.range q.mVal)
        E (encList encNat) := ComputableInPolyTime.range_binary.comp (by realize_ppt)
    have hzs := ComputableInPolyTime.mapWith (f := bdCtxZStep F) (by
        unfold bdCtxZStep
        realize_ppt)
      ComputableInPolyTime.id' (by realize_ppt : ComputableInPolyTime (fun q : BDEmbedCtx F =>
        (List.range q.mVal).zip q.rs) E (encList (encProd encNat encNat)))
    have hterms : ComputableInPolyTime (bdCtxTerms F) E (encList encBits) :=
      (ComputableInPolyTime.mapWith (f := bdCtxTermStep F) (by
          unfold bdCtxTermStep
          realize_ppt)
        ComputableInPolyTime.id' (by realize_ppt : ComputableInPolyTime (fun q : BDEmbedCtx F =>
          (List.range q.mVal).zip (q.rs.zip (q.ss.zip (bdRotateLeft1 q.rs))))
          E (encList (encProd encNat (encProd encNat (encProd encNat encNat)))))).of_enc_eq
        fun _ => rfl
    unfold bdCtxTranscript
    realize_ppt
  unfold bdWordEmbedDDH
  refine IsPPTOn.bind_with (isPPTOn_sampleModNat (by realize_ppt) (by realize_ppt)) ?_
  refine IsPPTOn.bind_with
    (IsPPTOn.replicate (F.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt))
      (hm.comp (by realize_ppt))) ?_
  refine IsPPTOn.bind_with
    (IsPPTOn.replicate (F.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt))
      (hm.comp (by realize_ppt))) ?_
  refine IsPPTOn.bind_with (F.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt)) ?_
  let E4 := encProd (encProd (encProd (encProd E0 encNat) (encList encNat)) (encList encNat)) encNat
  have hctx : ComputableInPolyTime (bdEmbedCtxOf F m) E4 (encBDEmbedCtx F) := by
    clear hm0 hA htr0
    have hm4 : ComputableInPolyTime (fun x : BDEmbedRaw4 F => m x.1.1.1.1.1) E4 encUnary :=
      hm.comp (by realize_ppt)
    have hidx : ComputableInPolyTime (fun x : BDEmbedRaw4 F =>
        bdEmbedIdx m x.1.1.1.1.1 x.1.1.1.2) E4 encNat := by
      unfold bdEmbedIdx
      realize_ppt
    have hrs : ComputableInPolyTime (fun x : BDEmbedRaw4 F => x.1.1.2) E4 (encList encNat) := by
      realize_ppt
    have hrP := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hrs
      (by realize_ppt : ComputableInPolyTime (fun x : BDEmbedRaw4 F =>
        (bdEmbedIdx m x.1.1.1.1.1 x.1.1.1.2 + m x.1.1.1.1.1 - 1) % m x.1.1.1.1.1) E4 encNat)
    have hrN2 := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hrs
      (by realize_ppt : ComputableInPolyTime (fun x : BDEmbedRaw4 F =>
        (bdEmbedIdx m x.1.1.1.1.1 x.1.1.1.2 + 2) % m x.1.1.1.1.1) E4 encNat)
    unfold bdEmbedCtxOf
    realize_ppt
  have htr := htr0.comp hctx
  refine IsPPTOn.bind_with (hA.comp (by realize_ppt) (by realize_ppt)
    ((by realize_ppt : ComputableInPolyTime Prod.fst encBDWordTuple (encList encBits)).comp htr)
    ((by realize_ppt : ComputableInPolyTime (fun t => t.2.1) encBDWordTuple
      (encList encBits)).comp htr)
    ((by realize_ppt : ComputableInPolyTime (fun t => t.2.2) encBDWordTuple encBits).comp htr)) ?_
  have hm5 : ComputableInPolyTime (fun x : BDEmbedRaw4 F × Bool => m x.1.1.1.1.1.1)
      (encProd E4 encBool) encUnary := hm.comp (by realize_ppt)
  realize_ppt

private noncomputable def bdEmbedWordBody (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (tupleLaw : ∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d))
    (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n j : ℕ) : Game :=
  (setup n).bind fun d =>
    let rev := m n ≤ j
    let idx := if j < m n then j else 2 * m n - 1 - j
    (tupleLaw d).bind fun t =>
      (bdEmbedSampleExps F (m n) n d).eval.bind fun rs =>
        (bdEmbedSampleExps F (m n) n d).eval.bind fun ss =>
          (F.sampleExp n d).eval.bind fun kExp =>
            let tr := bdWordEmbedTranscript F (m n) d (F.encode d t.1)
              (F.encode d t.2.1) (F.encode d t.2.2) rs ss kExp idx rev
            (A n d tr.1 tr.2.1 tr.2.2).eval.map (if rev then Bool.not else id)

private noncomputable def bdEmbedWordWithTupleLaw (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (tupleLaw : ∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d))
    (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (tupleLaw d).bind fun t =>
      (ProbComp.sampleModNat n (2 * m n)).eval.bind fun j =>
        (bdEmbedSampleExps F (m n) n d).eval.bind fun rs =>
          (bdEmbedSampleExps F (m n) n d).eval.bind fun ss =>
            (F.sampleExp n d).eval.bind fun kExp =>
              let rev := m n ≤ j
              let idx := if j < m n then j else 2 * m n - 1 - j
              let tr := bdWordEmbedTranscript F (m n) d (F.encode d t.1) (F.encode d t.2.1)
                (F.encode d t.2.2) rs ss kExp idx rev
              (A n d tr.1 tr.2.1 tr.2.2).eval.map (if rev then Bool.not else id)

private noncomputable def bdEmbedExactBody (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (tupleLaw : ∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d))
    (m : ℕ) [NeZero m] (A : BDWordDistinguisher F) (n j : ℕ) : Game :=
  (setup n).bind fun d =>
    let rev := m ≤ j
    let idx := if j < m then j else 2 * m - 1 - j
    (tupleLaw d).bind fun t =>
      (bdEmbedTyped F m d idx rev t).bind fun tr =>
        let w := encodeTranscript F d tr
        (A n d w.1 w.2.1 w.2.2).eval.map (if rev then Bool.not else id)

private noncomputable def bdEmbedExactWithTupleLaw (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (tupleLaw : ∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d))
    (m : ℕ) [NeZero m] (A : BDWordDistinguisher F) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (2 * m))).bind fun j =>
    bdEmbedExactBody F setup tupleLaw m A n j.val

private theorem bdWordEmbedDDH_tupleLaw_eq (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (tupleLaw : ∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d))
    (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n : ℕ) :
    let W := bdWordEmbedDDH F m A
    (setup n).bind (fun d => (tupleLaw d).bind fun t =>
        (W n (d, F.encode d t.1, F.encode d t.2.1, F.encode d t.2.2)).eval) =
      bdEmbedWordWithTupleLaw F setup tupleLaw m A n := by
  unfold bdWordEmbedDDH bdEmbedWordWithTupleLaw
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def,
    show ∀ (p : Prop) [Decidable p] (x : Bool),
      (if p then Bool.not else id) x = (if p then !x else x)
      from fun p _ x => by split_ifs <;> rfl]

private noncomputable def bdEmbedEvalF (F : PrimeOrderGroupFamily) (mVal : ℕ) [NeZero mVal]
    (d : F.Desc) (u v w : F.Carrier d) (idx : ℕ) (rev : Bool) (A : BDWordDistinguisher F)
    (n : ℕ) (r s : ZMod mVal → ZMod (F.order d)) (kElem : F.Carrier d) : Game :=
  let zs := List.ofFn fun i : Fin mVal => F.encode d (bdEmbedZ F mVal d idx u v r (i : ZMod mVal))
  let xs := List.ofFn fun i : Fin mVal => F.encode d
    (bdEmbedTerm F mVal d idx u v w r s (i : ZMod mVal) -
      bdEmbedTerm F mVal d idx u v w r s ((i : ZMod mVal) - 1))
  let kW := F.encode d
    (if rev then kElem else ∑ i : ZMod mVal, bdEmbedTerm F mVal d idx u v w r s i)
  (A n d zs xs kW).eval.map (if rev then Bool.not else id)

private theorem advantage_bdEmbedInner_close_le (F : PrimeOrderGroupFamily) (mVal n : ℕ)
    [NeZero mVal] (hm3 : 3 ≤ mVal) (d : F.Desc)
    (u v w : F.Carrier d) (idx : ℕ) (hidx : idx < mVal) (rev : Bool)
    (A : BDWordDistinguisher F) :
    let wordRun : Game :=
      (bdEmbedSampleExps F mVal n d).eval.bind fun rs =>
        (bdEmbedSampleExps F mVal n d).eval.bind fun ss =>
          (F.sampleExp n d).eval.bind fun kExp =>
            let tr := bdWordEmbedTranscript F mVal d (F.encode d u) (F.encode d v)
              (F.encode d w) rs ss kExp idx rev
            (A n d tr.1 tr.2.1 tr.2.2).eval.map (if rev then Bool.not else id)
    let typedRun : Game :=
      (bdEmbedTyped F mVal d idx rev (u, v, w)).bind fun tr =>
        let tw := encodeTranscript F d tr
        (A n d tw.1 tw.2.1 tw.2.2).eval.map (if rev then Bool.not else id)
    wordRun.advantage typedRun ≤ (2 * (mVal : ℝ≥0) + 1) / 2 ^ n := by
  intro wordRun typedRun
  let q := F.order d
  let eval := bdEmbedEvalF F mVal d u v w idx rev A n
  rw [show (2 * (mVal : ℝ≥0) + 1) / 2 ^ n = (mVal : ℝ≥0) / 2 ^ n + (mVal : ℝ≥0) / 2 ^ n + 1 / 2 ^ n
      by ring,
    show typedRun = (PMF.uniformOfFintype (ZMod mVal → ZMod q)).bind fun r =>
      (PMF.uniformOfFintype (ZMod mVal → ZMod q)).bind fun s =>
        (PMF.uniformOfFintype (ZMod q)).bind fun γ => eval r s (γ • F.generator d) by
      simp only [typedRun, bdEmbedTyped, pmf_norm, encodeTranscript, List.map_ofFn, eval,
        bdEmbedEvalF]
      rfl]
  let mid1 : Game := (PMF.uniformOfFintype (ZMod mVal → ZMod q)).bind fun r =>
    (bdEmbedSampleExps F mVal n d).eval.bind fun ss =>
      (F.sampleExp n d).eval.bind fun kExp =>
        eval r (fun i => (ss.getD i.val 0 : ZMod q)) ((kExp : ZMod q) • F.generator d)
  let mid2 : Game := (PMF.uniformOfFintype (ZMod mVal → ZMod q)).bind fun r =>
    (PMF.uniformOfFintype (ZMod mVal → ZMod q)).bind fun s =>
      (F.sampleExp n d).eval.bind fun kExp => eval r s ((kExp : ZMod q) • F.generator d)
  game_trans [mid1, mid2] using [
    advantage_bind_replicate_sampleExp_ofFn_le F mVal n d _ _ fun a => by
      simp only [bdEmbedSampleExps, ProbComp.eval_replicate_iid, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun kExp => ?_))
      simp [bdWordEmbedTranscript_encode F hm3 d u v w a b kExp idx hidx rev, eval, bdEmbedEvalF,
        List.getD_eq_getElem?_getD, ZMod.val_lt],
    Game.advantage_bind_le_of_support _ _ _ fun r _ =>
      advantage_bind_replicate_sampleExp_ofFn_le F mVal n d _ _ fun b => by
        simp [List.getD_eq_getElem?_getD, ZMod.val_lt],
    Game.advantage_bind_le_of_support _ _ _ fun r _ =>
      Game.advantage_bind_le_of_support _ _ _ fun s _ =>
        F.advantage_bind_sampleExp_le n d fun γ => eval r s (γ • F.generator d)]

private theorem advantage_bdEmbedWordWithTupleLaw_exact_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (tupleLaw : ∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d))
    (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n : ℕ) (hm3 : 3 ≤ m n) :
    let : NeZero (m n) := ⟨by omega⟩
    (bdEmbedWordWithTupleLaw F setup tupleLaw m A n).advantage
        (bdEmbedExactWithTupleLaw F setup tupleLaw (m n) A n) ≤
      (4 * (m n : ℝ≥0) + 1) / 2 ^ n := by
  let : NeZero (m n) := ⟨by omega⟩
  let : NeZero (2 * m n) := ⟨by omega⟩
  dsimp only
  rw [show (4 * (m n : ℝ≥0) + 1) / 2 ^ n = (2 * (m n : ℝ≥0)) / 2 ^ n + (2 * (m n : ℝ≥0) + 1) / 2 ^ n
      by ring,
    show bdEmbedWordWithTupleLaw F setup tupleLaw m A n =
      (ProbComp.sampleModNat n (2 * m n)).eval.bind (bdEmbedWordBody F setup tupleLaw m A n) by
      unfold bdEmbedWordWithTupleLaw bdEmbedWordBody
      pmf_swap]
  game_trans [(PMF.uniformOfFintype (Fin (2 * m n))).bind fun j =>
      bdEmbedWordBody F setup tupleLaw m A n j.val] using [
    by simpa [Nat.cast_mul, Nat.cast_ofNat] using
      Game.advantage_bind_sampleModNat_fin_le n (2 * m n) (bdEmbedWordBody F setup tupleLaw m A n),
    by
      dsimp only [bdEmbedWordBody, bdEmbedExactWithTupleLaw, bdEmbedExactBody]
      peel_binds j d t
      have hidx : (if j.val < m n then j.val else 2 * m n - 1 - j.val) < m n := by
        have := j.isLt; split_ifs <;> omega
      simpa only [decide_eq_true_eq] using
        advantage_bdEmbedInner_close_le F (m n) n hm3 d t.1 t.2.1 t.2.2 _ hidx
          (decide (m n ≤ j.val)) A]

private noncomputable def bdPerDHybrid (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (d : F.Desc) (A : BDWordDistinguisher F) (n j : ℕ) : Game :=
  if j < m then
    (bdHybridTyped F m d j false).bind fun tr =>
      let w := encodeTranscript F d tr
      (A n d w.1 w.2.1 w.2.2).eval
  else
    (bdHybridTyped F m d (2 * m - j) true).bind fun tr =>
      let w := encodeTranscript F d tr
      (A n d w.1 w.2.1 w.2.2).eval

private noncomputable def bdAvgHybrid (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (m : ℕ) [NeZero m] (A : BDWordDistinguisher F) (n j : ℕ) : Game :=
  (setup n).bind fun d => bdPerDHybrid F m d A n j

private theorem bdHybridStep_succProbability_sub (F : PrimeOrderGroupFamily)
    (m : ℕ) [NeZero m] (hm3 : 3 ≤ m) (d : F.Desc) (hd : m < F.order d)
    (A : BDWordDistinguisher F) (n j : ℕ) (hj : j < 2 * m) :
    let rev := m ≤ j
    let idx := if j < m then j else 2 * m - 1 - j
    let rGame : Game := (F.ddhRealTupleLaw d).bind fun t =>
      (bdEmbedTyped F m d idx rev t).bind fun tr =>
        let w := encodeTranscript F d tr
        (A n d w.1 w.2.1 w.2.2).eval.map (if rev then Bool.not else id)
    let xGame : Game := (F.ddhRandomTupleLaw d).bind fun t =>
      (bdEmbedTyped F m d idx rev t).bind fun tr =>
        let w := encodeTranscript F d tr
        (A n d w.1 w.2.1 w.2.2).eval.map (if rev then Bool.not else id)
    ((bdPerDHybrid F m d A n j).succProbability : ℝ) -
        ((bdPerDHybrid F m d A n (j + 1)).succProbability : ℝ) =
      (rGame.succProbability : ℝ) - (xGame.succProbability : ℝ) := by
  intro rev idx rGame xGame
  have hidx : idx < m := by dsimp [idx]; split_ifs <;> omega
  simp only [rGame, xGame, ← PMF.bind_bind, ddhRealTupleLaw_bind_bdEmbedTyped F hm3,
    ddhRandomTupleLaw_bind_bdEmbedTyped F hm3 hidx]
  by_cases hjm : j < m
  · simp only [rev, idx, hjm, Nat.not_le_of_gt hjm, ↓reduceIte, decide_false, PMF.map_id,
      bdPerDHybrid]
    by_cases hj1 : j + 1 < m
    · simp [hj1]
    · simp only [hj1, ↓reduceIte]
      rw [show j + 1 = m by omega, show 2 * m - m = m by omega,
        bdHybridTyped_m_false_eq_true F d hd]
  · simp only [rev, idx, hjm, Nat.le_of_not_lt hjm, show ¬ j + 1 < m by omega, ↓reduceIte,
      decide_true, bdPerDHybrid, show 2 * m - (j + 1) = 2 * m - 1 - j by omega,
      show 2 * m - j = (2 * m - 1 - j) + 1 by omega, ← PMF.map_bind,
      Game.succProbability_not, Game.failProbability_eq,
      NNReal.coe_sub (Game.succProbability_le_one _), NNReal.coe_one]
    ring

private theorem bdAvgHybrid_advantage_eq (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n : ℕ) (hm3 : 3 ≤ m n)
    (hm_lt : ∀ d ∈ (setup n).support, m n < F.order d) :
    let : NeZero (m n) := ⟨by omega⟩
    let : NeZero (2 * m n) := ⟨by omega⟩
    (bdAvgHybrid F setup (m n) A n 0).advantage (bdAvgHybrid F setup (m n) A n (2 * m n)) =
      (2 * m n : ℝ≥0) *
        (bdEmbedExactWithTupleLaw F setup F.ddhRealTupleLaw (m n) A n).advantage
          (bdEmbedExactWithTupleLaw F setup F.ddhRandomTupleLaw (m n) A n) := by
  let : NeZero (m n) := ⟨by omega⟩
  let : NeZero (2 * m n) := ⟨by omega⟩
  have hred := Game.succProbability_hybrid_reduction (bdAvgHybrid F setup (m n) A n)
    (bdEmbedExactBody F setup F.ddhRealTupleLaw (m n) A n)
    (bdEmbedExactBody F setup F.ddhRandomTupleLaw (m n) A n) (2 * m n) (2 * m n) le_rfl 1
    fun j hj => Game.succProbability_bind_gap (setup n) _ _ _ _ 1 fun d hd => by
      rw [one_mul]
      exact bdHybridStep_succProbability_sub F (m n) hm3 d (hm_lt d hd) A n j hj
  have hif (law : ∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d)) :
      (PMF.uniformOfFintype (Fin (2 * m n))).bind
        (fun i => if i.val < 2 * m n then bdEmbedExactBody F setup law (m n) A n i.val
          else PMF.pure false) = bdEmbedExactWithTupleLaw F setup law (m n) A n :=
    congrArg (PMF.bind _) (funext fun i => by simp [i.isLt])
  rw [hif, hif, mul_one] at hred
  exact Game.advantage_eq_mul_of_sub_eq (c := (2 * m n : ℝ≥0)) (by
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hred)

private theorem advantage_bdEmbedExact_ddh_le (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n : ℕ) (hm3 : 3 ≤ m n) :
    let : NeZero (m n) := ⟨by omega⟩
    let W := bdWordEmbedDDH F m A
    (bdEmbedExactWithTupleLaw F setup F.ddhRealTupleLaw (m n) A n).advantage
        (bdEmbedExactWithTupleLaw F setup F.ddhRandomTupleLaw (m n) A n) ≤
      (F.ddhRealGame setup (fun n d u v w => W n (d, F.encode d u, F.encode d v,
          F.encode d w)) n).advantage (F.ddhRandomGame setup (fun n d u v w =>
            W n (d, F.encode d u, F.encode d v, F.encode d w)) n) +
      (8 * (m n : ℝ≥0) + 2) / 2 ^ n := by
  intro _ W
  let realG := F.ddhRealGame setup
    (fun n d u v w => W n (d, F.encode d u, F.encode d v, F.encode d w)) n
  let randG := F.ddhRandomGame setup
    (fun n d u v w => W n (d, F.encode d u, F.encode d v, F.encode d w)) n
  have he1 := advantage_bdEmbedWordWithTupleLaw_exact_le F setup F.ddhRealTupleLaw m A n hm3
  have he2 := advantage_bdEmbedWordWithTupleLaw_exact_le F setup F.ddhRandomTupleLaw m A n hm3
  dsimp only at he1 he2
  rw [show bdEmbedWordWithTupleLaw F setup F.ddhRealTupleLaw m A n = realG by
      simp [← bdWordEmbedDDH_tupleLaw_eq, realG, W, PrimeOrderGroupFamily.ddhRealGame_eq,
        Game.withSetup, ddhRealExperiment, PrimeOrderGroupFamily.ddhRealTupleLaw, pmf_norm]] at he1
  rw [show bdEmbedWordWithTupleLaw F setup F.ddhRandomTupleLaw m A n = randG by
      simp [← bdWordEmbedDDH_tupleLaw_eq, randG, W, PrimeOrderGroupFamily.ddhRandomGame_eq,
        Game.withSetup, ddhRandomExperiment, PrimeOrderGroupFamily.ddhRandomTupleLaw,
        pmf_norm]] at he2
  rw [show realG.advantage randG + (8 * (m n : ℝ≥0) + 2) / 2 ^ n =
    (4 * (m n : ℝ≥0) + 1) / 2 ^ n + realG.advantage randG + (4 * (m n : ℝ≥0) + 1) / 2 ^ n by ring]
  game_trans [realG, randG] using [he1, le_rfl, he2]

/-- Concrete word-level reduction of single-session passive Burmester-Desmedt security to
single-instance DDH. -/
-- game-spelling: exempt[ennreal-in-signature] (matches Order.lean expected-inv-order spelling)
theorem advantage_bdWordPassive_le_ddh (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n : ℕ) (hm3 : 3 ≤ m n)
    (hm_lt : ∀ d ∈ (setup n).support, m n < F.order d) :
    let W := bdWordEmbedDDH F m A
    (bdWordPassiveRealGame F setup m A n).advantage (bdWordPassiveIdealGame F setup m A n) ≤
      (2 * m n : ℝ≥0) *
          (F.ddhRealGame setup
            (fun n d u v w => W n (d, F.encode d u, F.encode d v, F.encode d w)) n).advantage
            (F.ddhRandomGame setup
              (fun n d u v w => W n (d, F.encode d u, F.encode d v, F.encode d w)) n) +
        (2 * m n : ℝ≥0) * ((8 * (m n : ℝ≥0) + 2) / 2 ^ n) +
        (2 * (m n : ℝ≥0) + 1) / 2 ^ n +
        (2 * m n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
  let : NeZero (m n) := ⟨by omega⟩
  intro W
  let ddhAdv := (F.ddhRealGame setup
      (fun n d u v w => W n (d, F.encode d u, F.encode d v, F.encode d w)) n).advantage
    (F.ddhRandomGame setup
      (fun n d u v w => W n (d, F.encode d u, F.encode d v, F.encode d w)) n)
  let invOrd : ℝ≥0 := (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal
  have hmid :
      (bdAvgHybrid F setup (m n) A n 0).advantage (bdAvgHybrid F setup (m n) A n (2 * m n)) ≤
      (2 * m n : ℝ≥0) * (ddhAdv + (8 * (m n : ℝ≥0) + 2) / 2 ^ n) := by
    rw [bdAvgHybrid_advantage_eq F setup m A n hm3 hm_lt]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [] using advantage_bdEmbedExact_ddh_le F setup m A n hm3) (by positivity)
  rw [show (2 * m n : ℝ≥0) * ddhAdv + (2 * m n : ℝ≥0) * ((8 * (m n : ℝ≥0) + 2) / 2 ^ n) +
        (2 * (m n : ℝ≥0) + 1) / 2 ^ n + (2 * m n : ℝ≥0) * invOrd =
      ((m n : ℝ≥0) / 2 ^ n + (m n : ℝ≥0) * invOrd) +
        (2 * m n : ℝ≥0) * (ddhAdv + (8 * (m n : ℝ≥0) + 2) / 2 ^ n) +
        (((m n : ℝ≥0) + 1) / 2 ^ n + (m n : ℝ≥0) * invOrd) by ring]
  game_trans [bdAvgHybrid F setup (m n) A n 0, bdAvgHybrid F setup (m n) A n (2 * m n)] using [
    F.advantage_bind_le_add_mul_expected_inv_order (setup n) _ _ _ _ fun d _ => by
      simp only [bdPerDHybrid, Nat.pos_of_ne_zero (NeZero.ne (m n)), ↓reduceIte,
        bdHybridTyped_zero_false]
      exact advantage_bdWordRealRun_typed_le F (m n) n d fun t => (A n d t.1 t.2.1 t.2.2).eval,
    hmid,
    F.advantage_bind_le_add_mul_expected_inv_order (setup n) _ _ _ _ fun d _ => by
      simp only [bdPerDHybrid, show ¬ (2 * m n < m n) by omega, ↓reduceIte, Nat.sub_self,
        bdHybridTyped_zero_true]
      exact advantage_bdWordIdealRun_typed_le F (m n) n d fun t => (A n d t.1 t.2.1 t.2.2).eval]

/-- Under `F.DDH setup`, Burmester-Desmedt achieves word-level single-session passive key
indistinguishability for any polynomial-time unary party count `m : ℕ → ℕ` with `3 ≤ m n` and
`m n < F.order d` on the setup support (no `Execute`, `Reveal`, or `Corrupt` oracles). -/
theorem PrimeOrderGroupFamily.DDH.bdWordPassiveSecure {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary) (hm3 : ∀ n, 3 ≤ m n)
    (hm_lt : ∀ n, ∀ d ∈ (setup n).support, m n < F.order d) :
    BDWordPassiveSecure F setup m := by
  intro A hA
  have hDDH_w := (F.ddh_iff_encoded setup).mp hDDH (bdWordEmbedDDH F m A)
    (isPPT_bdWordEmbedDDH F hm hA)
  have hord := hDDH.negligible_expected_inv_order
  negligible using fun n => advantage_bdWordPassive_le_ddh F setup m A n (hm3 n) (hm_lt n)

end WordReduction

/-! ### Typed passive security bridge -/

section TypedBridge

/-- Under `F.DDH setup`, Burmester-Desmedt achieves typed single-session passive key
indistinguishability over `F.Carrier d` for any `PrimeOrderGroupFamily` and any polynomial-time
unary party count `m : ℕ → ℕ` with `3 ≤ m n` and `m n < F.order d` on the setup support
(no `Execute`, `Reveal`, or `Corrupt` oracles). -/
theorem PrimeOrderGroupFamily.DDH.bdTypedPassiveSecure {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary) (hm3 : ∀ n, 3 ≤ m n)
    (hm_lt : ∀ n, ∀ d ∈ (setup n).support, m n < F.order d) :
    @BDPassiveSecure F setup m (fun n => ⟨by have := hm3 n; omega⟩) := by
  let : ∀ n, NeZero (m n) := fun n => ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide) (hm3 n))⟩
  intro A hA
  obtain ⟨W', hW', hWA⟩ := IsPPTOn.exists_bool_factor (words := encBDWordInput F)
    (toWords := fun x : BDPassiveInput F =>
      (⟨x.secParam, x.groupParameters, x.round1Shares.map (F.encode x.groupParameters),
        x.round2Shares.map (F.encode x.groupParameters),
        F.encode x.groupParameters x.candidateKey⟩ : BDWordInput F))
    (fun x => by
      simp only [encBDPassiveInput_apply, encBDWordInput_apply,
        encList_eq_encList_bits_map ⟨F.encode x.groupParameters,
          F.encode_injective x.groupParameters⟩]
      rfl) hA
  let W : BDWordDistinguisher F := fun n d zs xs kW => W' ⟨n, d, zs, xs, kW⟩
  have hword := PrimeOrderGroupFamily.DDH.bdWordPassiveSecure hDDH hm hm3 hm_lt W hW'
  have hord := hDDH.negligible_expected_inv_order
  have hmatch (n : ℕ) (d : F.Desc) (t : List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) :
      (W n d (encodeTranscript F d t).1 (encodeTranscript F d t).2.1
        (encodeTranscript F d t).2.2).eval = (A n d t.1 t.2.1 t.2.2).eval :=
    congrArg ProbComp.eval (hWA ⟨n, d, t.1, t.2.1, t.2.2⟩).symm
  negligible using fun n => (by
    game_trans [bdWordPassiveRealGame F setup m W n, bdWordPassiveIdealGame F setup m W n] using [
      (by
        simpa only [bdWordPassiveRealGame, bdTypedPassiveRealGame, hmatch] using
          F.advantage_bind_le_add_mul_expected_inv_order (setup n) _ _ _ _ fun d _ =>
            advantage_bdWordRealRun_typed_le F (m n) n d fun tw =>
              (W n d tw.1 tw.2.1 tw.2.2).eval :
        (bdWordPassiveRealGame F setup m W n).advantage
            (bdTypedPassiveRealGame F setup m A n) ≤ _),
      le_rfl,
      (by
        simpa only [bdWordPassiveIdealGame, bdTypedPassiveIdealGame, hmatch] using
          F.advantage_bind_le_add_mul_expected_inv_order (setup n) _ _ _ _ fun d _ =>
            advantage_bdWordIdealRun_typed_le F (m n) n d fun tw =>
              (W n d tw.1 tw.2.1 tw.2.2).eval :
        (bdWordPassiveIdealGame F setup m W n).advantage
            (bdTypedPassiveIdealGame F setup m A n) ≤ _)] :
    (bdTypedPassiveRealGame F setup m A n).advantage (bdTypedPassiveIdealGame F setup m A n) ≤
      ((m n : ℝ≥0) / 2 ^ n + (m n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal) +
      (bdWordPassiveRealGame F setup m W n).advantage (bdWordPassiveIdealGame F setup m W n) +
      (((m n : ℝ≥0) + 1) / 2 ^ n +
        (m n : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal))

end TypedBridge

end Cslib.Crypto.Protocols.BurmesterDesmedt
