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
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Crypto.Game.Hybrid
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Foundations.Data.ZMod.Neighbors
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
* **Approximate exponent sampling:** `bdWordRealRun` and `bdWordIdealRun` sample exponents with
  `F.sampleExp n d` (statistically `2⁻ⁿ`-close to uniform on `ZMod (F.order d)`), incurring the
  explicit `(2 * m n + 1) / 2 ^ n` and `(8 * m n + 2) / 2 ^ n` statistical loss terms.
* **Key derivation:** `bdWordDeriveKey_honest_eq_bdWordGroupKey` in `Scheme.lean` bridges honest
  per-party derivation (`deriveKey`) to the cyclic group key (`groupKey` / `K_BD`).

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
open scoped NNReal

section AlgebraicAndPMFHelpers

private theorem zmod_cast_succ_val {m : ℕ} (i : ℕ) :
    ((i : ZMod m) + 1).val = (i + 1) % m := by
  rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast]

private theorem zmod_cast_pred_val {m : ℕ} [NeZero m] (i : ℕ) :
    ((i : ZMod m) - 1).val = (i + m - 1) % m := by
  rw [← ZMod.natCast_add_sub_one_mod_eq_sub m i, ZMod.val_natCast, Nat.mod_mod]

private def finToZModFunEquiv (m : ℕ) [NeZero m] (α : Type*) :
    (Fin m → α) ≃ (ZMod m → α) where
  toFun f i := f ⟨i.val, ZMod.val_lt i⟩
  invFun g i := g (i : ZMod m)
  left_inv f := by
    funext i
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  right_inv g := by
    funext i
    dsimp
    congr 1
    exact ZMod.natCast_zmod_val i

private theorem pmf_map_finToZModFunEquiv_iid {α : Type*} [Fintype α] [Nonempty α]
    (m : ℕ) [NeZero m] :
    PMF.map (finToZModFunEquiv m α) (PMF.iid (PMF.uniformOfFintype α) m) =
      PMF.uniformOfFintype (ZMod m → α) := by
  rw [PMF.iid_uniformOfFintype, Probability.PMF.uniformOfFintype_map_equiv]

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
      (m : ℝ≥0) / 2 ^ n := by
  let gReal : (Fin m → ZMod (F.order d)) → Game := fun u =>
    let r := finToZModFunEquiv m (ZMod (F.order d)) u
    test (encodeHonestTranscript F m d r (groupKey (F.generator d) r))
  have hreal :
      (bdWordRealRun F m n d).eval.bind test =
        (PMF.iid (F.sampleExp n d).eval m).bind fun a =>
          gReal fun i => (a i : ZMod (F.order d)) := by
    simp only [bdWordRealRun, bdWordSampleExps, ProbComp.eval_replicate_iid, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun a => ?_)
    rw [bdWordRound2_ofFn, bdWordRound1_ofFn, bdWordGroupKey_ofFn]
    rfl
  have htyped :
      ((bdTypedRealDist F m d).bind fun t => test (encodeTranscript F d t)) =
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind gReal := by
    rw [bdTypedRealDist, ← pmf_map_finToZModFunEquiv_iid m]
    simp [pmf_norm, encodeTranscript, encodeHonestTranscript, gReal, List.map_ofFn]
  rw [hreal, htyped]
  exact F.advantage_bind_iid_sampleExp_le n d m gReal

private theorem advantage_bdWordIdealRun_typed_le (F : PrimeOrderGroupFamily)
    (m n : ℕ) [NeZero m] (d : F.Desc)
    (test : List (List Bool) × List (List Bool) × List Bool → Game) :
    Game.advantage
      ((bdWordIdealRun F m n d).eval.bind test)
      ((bdTypedIdealDist F m d).bind fun t => test (encodeTranscript F d t)) ≤
      ((m : ℝ≥0) + 1) / 2 ^ n := by
  let gKeyFrom : (Fin m → ZMod (F.order d)) → F.Carrier d → Game := fun u kElem =>
    test (encodeHonestTranscript F m d (finToZModFunEquiv m (ZMod (F.order d)) u) kElem)
  have hideal :
      (bdWordIdealRun F m n d).eval.bind test =
        (PMF.iid (F.sampleExp n d).eval m).bind fun a =>
          (F.sampleExp n d).eval.bind fun kExp =>
            gKeyFrom (fun i => (a i : ZMod (F.order d)))
              ((kExp : ZMod (F.order d)) • F.generator d) := by
    simp only [bdWordIdealRun, bdWordSampleExps, ProbComp.eval_replicate_iid, pmf_norm]
    refine congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun kExp => ?_))
    rw [bdWordRound2_ofFn, bdWordRound1_ofFn]
    simp [gKeyFrom, encodeHonestTranscript, bdWordRound1Share, F.smul_encode, finToZModFunEquiv]
  let mid : Game :=
    (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind fun u =>
      (F.sampleExp n d).eval.bind fun kExp =>
        gKeyFrom u ((kExp : ZMod (F.order d)) • F.generator d)
  have h1 : Game.advantage ((bdWordIdealRun F m n d).eval.bind test) mid ≤ (m : ℝ≥0) / 2 ^ n := by
    rw [hideal]
    exact F.advantage_bind_iid_sampleExp_le n d m fun u =>
      (F.sampleExp n d).eval.bind fun kExp => gKeyFrom u ((kExp : ZMod (F.order d)) • F.generator d)
  have htyped :
      ((bdTypedIdealDist F m d).bind fun t => test (encodeTranscript F d t)) =
        (PMF.iid (PMF.uniformOfFintype (ZMod (F.order d))) m).bind fun u =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun γ =>
            gKeyFrom u (γ • F.generator d) := by
    rw [bdTypedIdealDist, ← pmf_map_finToZModFunEquiv_iid m]
    simp [pmf_norm, encodeTranscript, encodeHonestTranscript, List.map_ofFn, gKeyFrom]
  have h2 : Game.advantage mid
      ((bdTypedIdealDist F m d).bind fun t => test (encodeTranscript F d t)) ≤
      (1 : ℝ≥0) / 2 ^ n := by
    rw [htyped]
    peel_binds u
    have hclose := Game.advantage_bind_le_of_closeTo (F.closeTo_uniform_sampleExp n d)
      (fun γ => gKeyFrom u (γ • F.generator d))
    simpa [PMF.bind_map, Game.advantage_comm, Function.comp_def] using hclose
  rw [add_div]
  game_trans [mid] using [h1, h2]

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
  unfold bdHybridTyped bdTypedRealDist
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    bdHybridScalar, Nat.not_lt_zero, ↓reduceIte, Bool.false_eq_true, PMF.bind_const,
    round1Pub, round2OfPub, groupKey]
  refine congrArg (PMF.bind _) (funext fun r => congrArg PMF.pure ?_)
  refine Prod.ext rfl (Prod.ext (congrArg List.ofFn (funext fun i => ?_)) ?_)
  · simp only [sub_smul, smul_sub]
    rw [smul_smul, smul_smul, sub_add_cancel, mul_comm (r ((i : ZMod m) - 1)) (r (i : ZMod m))]
  · rw [Finset.sum_smul]

private theorem bdHybridTyped_zero_true (F : PrimeOrderGroupFamily) (m : ℕ) [NeZero m]
    (d : F.Desc) : bdHybridTyped F m d 0 true = bdTypedIdealDist F m d := by
  unfold bdHybridTyped bdTypedIdealDist
  simp only [Probability.PMF.monad_bind_eq_bind, Probability.PMF.monad_pure_eq_pure,
    bdHybridScalar, Nat.not_lt_zero, ↓reduceIte, round1Pub, round2OfPub, PMF.bind_const]
  refine congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun kExp =>
    congrArg PMF.pure ?_))
  refine Prod.ext rfl (Prod.ext (congrArg List.ofFn (funext fun i => ?_)) rfl)
  simp only [sub_smul, smul_sub]
  rw [smul_smul, smul_smul, sub_add_cancel, mul_comm (r ((i : ZMod m) - 1)) (r (i : ZMod m))]

private def bdShiftInv (m q : ℕ) [Fact q.Prime] [NeZero m]
    (p : (ZMod m → ZMod q) × ZMod q) : (ZMod m → ZMod q) × ZMod q :=
  (fun i => p.1 i + (m : ZMod q)⁻¹ * (p.2 - ∑ j : ZMod m, p.1 j), ∑ j : ZMod m, p.1 j)

private theorem bdShiftInv_sum {m q : ℕ} [Fact q.Prime] [NeZero m] (hmq : m < q)
    (p : (ZMod m → ZMod q) × ZMod q) :
    ∑ i : ZMod m, (bdShiftInv m q p).1 i = p.2 := by
  have hm0 : (m : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ m := (ZMod.natCast_eq_zero_iff m q).mp h
    exact absurd (Nat.le_of_dvd (NeZero.pos m) hd) (not_le_of_gt hmq)
  simp only [bdShiftInv, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hm0, one_mul, add_sub_cancel]

private theorem bdShiftInv_involutive {m q : ℕ} [Fact q.Prime] [NeZero m] (hmq : m < q) :
    Function.Involutive (bdShiftInv m q) := by
  intro p
  refine Prod.ext (funext fun i => ?_) (bdShiftInv_sum hmq p)
  change (bdShiftInv m q p).1 i +
    (m : ZMod q)⁻¹ * ((bdShiftInv m q p).2 - ∑ j : ZMod m, (bdShiftInv m q p).1 j) = p.1 i
  rw [bdShiftInv_sum hmq p]
  simp only [bdShiftInv]
  ring

private theorem bdHybridTyped_m_false_eq_true (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (d : F.Desc) (hmq : m < F.order d) :
    bdHybridTyped F m d m false = bdHybridTyped F m d m true := by
  let q := F.order d
  have hsc : ∀ (r s : ZMod m → ZMod q), bdHybridScalar m r s = s := by
    intro r s; ext i; simp [bdHybridScalar, ZMod.val_lt i]
  unfold bdHybridTyped
  simp only [pmf_norm, hsc, Bool.false_eq_true, ↓reduceIte]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  relabel_uniform (bdShiftInv_involutive hmq).toPerm with p
  refine congrArg PMF.pure (Prod.ext rfl (Prod.ext (congrArg List.ofFn (funext fun i => ?_)) rfl))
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
    have hne : k0 + 1 ≠ k0 := ZMod.add_one_ne_self hm k0
    refine Prod.ext (Prod.ext (by simp [hne.symm]) (by simp)) (funext fun i => ?_)
    by_cases h1 : i = k0 + 1
    · subst h1; simp
    · by_cases h0 : i = k0
      · subst h0; simp [hne.symm]
      · simp [h1, h0]
  right_inv := by
    rintro ⟨r, ⟨α, β⟩⟩
    have hne : k0 + 1 ≠ k0 := ZMod.add_one_ne_self hm k0
    refine Prod.ext (funext fun i => ?_) (Prod.ext (by simp [hne.symm]) (by simp))
    by_cases h1 : i = k0 + 1
    · subst h1; simp
    · by_cases h0 : i = k0
      · subst h0; simp [hne.symm]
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
    let k0 : ZMod m := (k : ZMod m)
    let r' := Function.update (Function.update r k0 α) (k0 + 1) β
    bdEmbedZ F m d k (α • F.generator d) (β • F.generator d) r i = r' i • F.generator d := by
  intro k0 r'
  have hne : k0 + 1 ≠ k0 := ZMod.add_one_ne_self hm k0
  dsimp only [bdEmbedZ, r']
  change (if i = k0 then α • F.generator d else if i = k0 + 1 then β • F.generator d
    else r i • F.generator d) = _
  by_cases h0 : i = k0
  · simp [h0, Function.update_of_ne hne.symm]
  · by_cases h1 : i = k0 + 1
    · simp [h1, hne]
    · simp [h0, h1]

private theorem bdEmbedTerm_real_eq (F : PrimeOrderGroupFamily) {m : ℕ} (hm : 3 ≤ m)
    (d : F.Desc) (k : ℕ) (r s : ZMod m → ZMod (F.order d)) (α β : ZMod (F.order d)) (i : ZMod m) :
    let k0 : ZMod m := (k : ZMod m)
    let r' := Function.update (Function.update r k0 α) (k0 + 1) β
    bdEmbedTerm F m d k (α • F.generator d) (β • F.generator d) ((α * β) • F.generator d) r s i =
      bdHybridScalar k r' s i • F.generator d := by
  intro k0 r'
  have hm2 : 2 ≤ m := by omega
  have hne0 : k0 + 1 ≠ k0 := ZMod.add_one_ne_self hm2 k0
  have hne1 : k0 - 1 ≠ k0 := ZMod.sub_one_ne_self hm2 k0
  have hne2 : k0 + 1 ≠ k0 - 1 := ZMod.add_one_ne_sub_one hm k0
  have h2ne0 : k0 + 2 ≠ k0 := fun h => hne2 (by
    rw [show k0 + 1 = (k0 + 2) - 1 by ring, h])
  have h2ne1 : k0 + 2 ≠ k0 + 1 := by
    simpa [add_assoc, one_add_one_eq_two] using ZMod.add_one_ne_self hm2 (k0 + 1)
  dsimp only [bdEmbedTerm, bdHybridScalar, r']
  change (if i.val < k then s i • F.generator d
    else if i = k0 then (α * β) • F.generator d
    else if i = k0 + 1 then r (k0 + 2) • (β • F.generator d)
    else if i = k0 - 1 then r (k0 - 1) • (α • F.generator d)
    else (r i * r (i + 1)) • F.generator d) = _
  split_ifs with hlt h0 h1 h2
  · rfl
  · subst h0
    update_simp
  · subst h1
    rw [smul_smul, mul_comm, add_assoc, one_add_one_eq_two]
    rw [Function.update_of_ne h2ne1, Function.update_of_ne h2ne0]
    update_simp
  · subst h2
    have hsum : (k0 - 1) + 1 = k0 := by ring
    rw [smul_smul, hsum]
    update_simp
  · have hi10 : i + 1 ≠ k0 := fun h => h2 (by rw [← h]; ring)
    have hi11 : i + 1 ≠ k0 + 1 := fun h => h0 (by simpa using h)
    update_simp

private theorem bdEmbedTerm_random_eq (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m] (hm : 3 ≤ m)
    {k : ℕ} (hkm : k < m) (d : F.Desc) (r s : ZMod m → ZMod (F.order d))
    (α β γ : ZMod (F.order d)) (i : ZMod m) :
    let k0 : ZMod m := (k : ZMod m)
    let r' := Function.update (Function.update r k0 α) (k0 + 1) β
    let s' := Function.update s k0 γ
    bdEmbedTerm F m d k (α • F.generator d) (β • F.generator d) (γ • F.generator d) r s i =
      bdHybridScalar (k + 1) r' s' i • F.generator d := by
  intro k0 r' s'
  have hkval : k0.val = k := ZMod.val_natCast_of_lt hkm
  by_cases h0 : i = k0
  · rw [h0]
    dsimp only [bdEmbedTerm, bdHybridScalar, s']
    simp only [k0, hkval, lt_self_iff_false, ↓reduceIte, Nat.lt_succ_self, Function.update_self]
  · have hlt_iff : i.val < k + 1 ↔ i.val < k := by
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | heq
        · exact h
        · exfalso; apply h0; apply ZMod.val_injective; simp [hkval, heq]
      · exact Nat.lt_succ_of_lt
    have heq := bdEmbedTerm_real_eq F hm d k r s α β i
    dsimp only [bdEmbedTerm, bdHybridScalar, r', s'] at heq ⊢
    change (if i.val < k then _ else if i = k0 then _ else _) =
      (if i.val < k + 1 then Function.update s k0 γ i else _) • F.generator d
    have h0' : i ≠ (k : ZMod m) := h0
    simp only [h0', h0, ↓reduceIte] at heq ⊢
    simp only [hlt_iff, Function.update_of_ne h0] at heq ⊢
    exact heq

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
  let q := F.order d
  have hm2 : 2 ≤ m := by omega
  let k0 : ZMod m := (k : ZMod m)
  let cont : (ZMod m → ZMod q) → PMF (List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) :=
    fun r => (PMF.uniformOfFintype (ZMod m → ZMod q)).bind fun s =>
      (PMF.uniformOfFintype (ZMod q)).bind fun kExp =>
        PMF.pure (bdHybridTuple F m d k useUniformKey r s kExp)
  have h1 : (F.ddhRealTupleLaw d).bind (bdEmbedTyped F m d k useUniformKey) =
      (PMF.uniformOfFintype (ZMod q × ZMod q)).bind fun ab =>
        (PMF.uniformOfFintype (ZMod m → ZMod q)).bind fun r =>
          cont (bdRealUpdateEquiv (q := q) hm2 k0 (ab, r)).1 := by
    rw [← PMF.uniformOfFintype_prod]
    simp only [PrimeOrderGroupFamily.ddhRealTupleLaw, bdEmbedTyped, pmf_norm, cont, bdHybridTuple,
      bdRealUpdateEquiv, Equiv.coe_fn_mk, k0]
    refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun β =>
      congrArg (PMF.bind _) (funext fun r => congrArg (PMF.bind _) (funext fun s =>
        congrArg (PMF.bind _) (funext fun kExp => congrArg PMF.pure ?_)))))
    refine Prod.ext (congrArg List.ofFn (funext fun i => bdEmbedZ_eq F hm2 d k r α β (i : ZMod m)))
      (Prod.ext (congrArg List.ofFn (funext fun i => by
        simp only [bdEmbedTerm_real_eq F hm d k r s α β, sub_smul])) ?_)
    split_ifs <;> simp only [bdEmbedTerm_real_eq F hm d k r s α β, Finset.sum_smul]
  rw [h1, Probability.PMF.uniformOfFintype_bind_bind_fst_equiv (bdRealUpdateEquiv hm2 k0) cont]
  simp only [bdHybridTyped, cont, bdHybridTuple, pmf_norm, q]

private theorem ddhRandomTupleLaw_bind_bdEmbedTyped (F : PrimeOrderGroupFamily) {m : ℕ} [NeZero m]
    (hm : 3 ≤ m) {k : ℕ} (hkm : k < m) (d : F.Desc) (useUniformKey : Bool) :
    (F.ddhRandomTupleLaw d).bind (bdEmbedTyped F m d k useUniformKey) =
      bdHybridTyped F m d (k + 1) useUniformKey := by
  let q := F.order d
  have hm2 : 2 ≤ m := by omega
  let k0 : ZMod m := (k : ZMod m)
  let cont : (ZMod m → ZMod q) → (ZMod m → ZMod q) →
      PMF (List (F.Carrier d) × List (F.Carrier d) × F.Carrier d) :=
    fun r s => (PMF.uniformOfFintype (ZMod q)).bind fun kExp =>
      PMF.pure (bdHybridTuple F m d (k + 1) useUniformKey r s kExp)
  have hswap :
      ((PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
            (PMF.uniformOfFintype (ZMod m → ZMod q)).bind fun r =>
              (PMF.uniformOfFintype (ZMod m → ZMod q)).bind fun s =>
                cont (bdRealUpdateEquiv (q := q) hm2 k0 ((α, β), r)).1
                  (bdRandomUpdateEquiv (q := q) k0 (γ, s)).1) =
      (PMF.uniformOfFintype (ZMod q × ZMod q)).bind fun ab =>
        (PMF.uniformOfFintype (ZMod m → ZMod q)).bind fun r =>
          (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
            (PMF.uniformOfFintype (ZMod m → ZMod q)).bind fun s =>
              cont (bdRealUpdateEquiv (q := q) hm2 k0 (ab, r)).1
                (bdRandomUpdateEquiv (q := q) k0 (γ, s)).1 := by
    rw [← PMF.uniformOfFintype_prod]
    simp only [pmf_norm]
    pmf_swap
  have h1 : (F.ddhRandomTupleLaw d).bind (bdEmbedTyped F m d k useUniformKey) =
      (PMF.uniformOfFintype (ZMod q)).bind fun α =>
        (PMF.uniformOfFintype (ZMod q)).bind fun β =>
          (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
            (PMF.uniformOfFintype (ZMod m → ZMod q)).bind fun r =>
              (PMF.uniformOfFintype (ZMod m → ZMod q)).bind fun s =>
                cont (bdRealUpdateEquiv (q := q) hm2 k0 ((α, β), r)).1
                  (bdRandomUpdateEquiv (q := q) k0 (γ, s)).1 := by
    simp only [PrimeOrderGroupFamily.ddhRandomTupleLaw, bdEmbedTyped, pmf_norm, cont, bdHybridTuple,
      bdRealUpdateEquiv, bdRandomUpdateEquiv, Equiv.coe_fn_mk, k0]
    refine congrArg (PMF.bind _) (funext fun α => congrArg (PMF.bind _) (funext fun β =>
      congrArg (PMF.bind _) (funext fun γ => congrArg (PMF.bind _) (funext fun r =>
        congrArg (PMF.bind _) (funext fun s => congrArg (PMF.bind _) (funext fun kExp =>
          congrArg PMF.pure ?_))))))
    refine Prod.ext (congrArg List.ofFn (funext fun i => bdEmbedZ_eq F hm2 d k r α β (i : ZMod m)))
      (Prod.ext (congrArg List.ofFn (funext fun i => by
        simp only [bdEmbedTerm_random_eq F hm hkm d r s α β γ, sub_smul])) ?_)
    split_ifs <;> simp only [bdEmbedTerm_random_eq F hm hkm d r s α β γ, Finset.sum_smul]
  rw [h1, hswap]
  simp_rw [Probability.PMF.uniformOfFintype_bind_bind_fst_equiv (bdRandomUpdateEquiv k0)]
  rw [Probability.PMF.uniformOfFintype_bind_bind_fst_equiv (bdRealUpdateEquiv hm2 k0)
    (fun r => (PMF.uniformOfFintype (ZMod m → ZMod q)).bind (cont r))]
  simp only [bdHybridTyped, cont, bdHybridTuple, pmf_norm, q]

end HybridInvolution

/-! ### Executable word-level DDH reduction and security theorems -/

section WordReduction

private noncomputable def bdGatedAddBound (F : PrimeOrderGroupFamily) (d : F.Desc)
    (acc w : List Bool) : List Bool :=
  let b := F.elemLenBound d
  let s := F.add (d, acc, w)
  if acc.length ≤ b && w.length ≤ b && s.length ≤ b then s else F.encode d 0

private theorem computableInPolyTime_bdGatedAddBound (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => bdGatedAddBound F p.1 p.2.1 p.2.2)
      (encProd F.encDesc (encProd encBits encBits)) encBits := by
  let E := encProd F.encDesc (encProd encBits encBits)
  have hd : ComputableInPolyTime (fun p : F.Desc × List Bool × List Bool => p.1) E F.encDesc := by
    realize_ppt
  have hb : ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => F.elemLenBound p.1) E encNat :=
    ComputableInPolyTime.unary_to_binary.comp (F.computableInPolyTime_elemLenBound hd)
  unfold bdGatedAddBound
  realize_ppt

private noncomputable def bdWordEmbedTranscript (F : PrimeOrderGroupFamily) (mVal : ℕ) (d : F.Desc)
    (uW vW wW : List Bool) (rs ss : List ℕ) (kExp idx : ℕ) (rev : Bool) :
    List (List Bool) × List (List Bool) × List Bool :=
  let gW := F.encode d (F.generator d)
  let q := F.order d
  let idxNext := (idx + 1) % mVal
  let idxNext2 := (idx + 2) % mVal
  let idxPrev := (idx + mVal - 1) % mVal
  let rPrev := rs.getD idxPrev 0
  let rNext2 := rs.getD idxNext2 0
  let idxs := List.range mVal
  let rsNext := bdRotateLeft1 rs
  let tuples := idxs.zip (rs.zip (ss.zip rsNext))
  let zs := (idxs.zip rs).map fun p =>
    if p.1 == idx then uW
    else if p.1 == idxNext then vW
    else F.smul (d, p.2, gW)
  let terms := tuples.map fun t =>
    let (i, (rVal, (sVal, rNext))) := t
    if i < idx then F.smul (d, sVal, gW)
    else if i == idx then wW
    else if i == idxNext then F.smul (d, rNext2, vW)
    else if i == idxPrev then F.smul (d, rPrev, uW)
    else F.smul (d, (rVal * rNext) % q, gW)
  let xs := (terms.zip (bdRotateRight1 terms)).map
    fun p => F.wordSub d p.1 p.2
  let kW :=
    if rev then F.smul (d, kExp, gW)
    else terms.foldl (bdGatedAddBound F d) (F.encode d 0)
  (zs, xs, kW)

/-- Explicit PPT single-DDH adversary for `2 * m n`-hybrid single-session Burmester–Desmedt
passive security. -/
noncomputable def bdWordEmbedDDH (F : PrimeOrderGroupFamily) (m : ℕ → ℕ)
    (A : BDWordDistinguisher F) :
    ℕ → F.Desc × List Bool × List Bool × List Bool → ProbComp Bool :=
  fun n challenge => do
    let (d, uW, vW, wW) := challenge
    let j ← ProbComp.sampleModNat n (2 * m n)
    let rs ← bdWordSampleExps F (m n) n d
    let ss ← bdWordSampleExps F (m n) n d
    let kExp ← F.sampleExp n d
    let rev := m n ≤ j
    let idx := if j < m n then j else 2 * m n - 1 - j
    let (zs, xs, kW) := bdWordEmbedTranscript F (m n) d uW vW wW rs ss kExp idx rev
    let b ← A n d zs xs kW
    return if rev then !b else b

private theorem bdWordEmbedZ_mod_eq {mVal : ℕ} {i k : ℕ}
    (hi : i < mVal) (hk : k < mVal) :
    i = k ↔ (((⟨i, hi⟩ : Fin mVal) : ZMod mVal) = (k : ZMod mVal)) := by
  constructor
  · intro h; simp [h]
  · intro h
    have hv := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hk] using hv

private theorem bdWordEmbedTranscript_zs (F : PrimeOrderGroupFamily) {mVal : ℕ}
    [NeZero mVal] (d : F.Desc) (u v w : F.Carrier d) (a b : Fin mVal → ℕ)
    (kExp idx : ℕ) (hidx : idx < mVal) (rev : Bool) :
    let r : ZMod mVal → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    (bdWordEmbedTranscript F mVal d (F.encode d u) (F.encode d v) (F.encode d w)
      (List.ofFn a) (List.ofFn b) kExp idx rev).1 =
      List.ofFn fun i : Fin mVal => F.encode d (bdEmbedZ F mVal d idx u v r (i : ZMod mVal)) := by
  intro r
  apply List.ext_getElem (by simp [bdWordEmbedTranscript])
  intro i hi hi'
  have him : i < mVal := by simpa [bdWordEmbedTranscript] using hi
  simp only [bdWordEmbedTranscript, List.getElem_map, List.getElem_zip, List.getElem_range,
    List.getElem_ofFn, F.smul_encode, bdEmbedZ]
  have h0 : (i == idx) = decide (((⟨i, him⟩ : Fin mVal) : ZMod mVal) = (idx : ZMod mVal)) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
    exact bdWordEmbedZ_mod_eq him hidx
  have h1 : (i == (idx + 1) % mVal) =
      decide (((⟨i, him⟩ : Fin mVal) : ZMod mVal) = (idx : ZMod mVal) + 1) := by
    have hsucc : (((idx + 1) % mVal : ℕ) : ZMod mVal) = (idx : ZMod mVal) + 1 := by
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, ← hsucc]
    exact bdWordEmbedZ_mod_eq him (Nat.mod_lt _ (NeZero.pos mVal))
  split_ifs with c0 c1 <;> simp_all [r, ZMod.val_natCast, Nat.mod_eq_of_lt him]

private def bdEmbedTermsRaw (F : PrimeOrderGroupFamily) (mVal : ℕ) (d : F.Desc)
    (uW vW wW : List Bool) (rs ss : List ℕ) (idx : ℕ) : List (List Bool) :=
  let gW := F.encode d (F.generator d)
  let q := F.order d
  let idxNext := (idx + 1) % mVal
  let idxNext2 := (idx + 2) % mVal
  let idxPrev := (idx + mVal - 1) % mVal
  let rPrev := rs.getD idxPrev 0
  let rNext2 := rs.getD idxNext2 0
  let tuples := (List.range mVal).zip (rs.zip (ss.zip (bdRotateLeft1 rs)))
  tuples.map fun t =>
    let (i, (rVal, (sVal, rNext))) := t
    if i < idx then F.smul (d, sVal, gW)
    else if i == idx then wW
    else if i == idxNext then F.smul (d, rNext2, vW)
    else if i == idxPrev then F.smul (d, rPrev, uW)
    else F.smul (d, (rVal * rNext) % q, gW)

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
  have hPrevIdx : (idx + mVal - 1) % mVal < mVal := Nat.mod_lt _ (by omega)
  have hNext2Idx : (idx + 2) % mVal < mVal := Nat.mod_lt _ (by omega)
  apply List.ext_getElem (by simp [bdEmbedTermsRaw])
  intro i hi hi'
  have him : i < mVal := by simpa [bdEmbedTermsRaw] using hi
  have hrNext : (bdRotateLeft1 (List.ofFn a))[i]'(by simp [him]) =
      a ⟨(i + 1) % mVal, Nat.mod_lt _ (by omega)⟩ := by
    rw [bdRotateLeft1_getElem (xs := List.ofFn a) i (by simp [him])]; simp
  have hgetP : (List.ofFn a).getD ((idx + mVal - 1) % mVal) 0 =
      a ⟨(idx + mVal - 1) % mVal, hPrevIdx⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hPrevIdx])]
    simp
  have hgetN2 : (List.ofFn a).getD ((idx + 2) % mVal) 0 = a ⟨(idx + 2) % mVal, hNext2Idx⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hNext2Idx])]
    simp
  simp only [bdEmbedTermsRaw, List.getElem_map, List.getElem_zip, List.getElem_range,
    List.getElem_ofFn, hrNext, hgetP, hgetN2, F.smul_encode, ZMod.natCast_mod, Nat.cast_mul,
    bdEmbedTerm]
  have hlt : i < idx ↔ ((⟨i, him⟩ : Fin mVal) : ZMod mVal).val < idx := by
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt him]
  have heq0 : i = idx ↔ (((⟨i, him⟩ : Fin mVal) : ZMod mVal) = (idx : ZMod mVal)) :=
    bdWordEmbedZ_mod_eq him hidx
  have heq1 : i = (idx + 1) % mVal ↔
      (((⟨i, him⟩ : Fin mVal) : ZMod mVal) = (idx : ZMod mVal) + 1) := by
    have hsucc : (((idx + 1) % mVal : ℕ) : ZMod mVal) = (idx : ZMod mVal) + 1 := by
      rw [ZMod.natCast_mod, Nat.cast_add, Nat.cast_one]
    rw [← hsucc]
    exact bdWordEmbedZ_mod_eq him (Nat.mod_lt _ (by omega))
  have heqm : i = (idx + mVal - 1) % mVal ↔
      (((⟨i, him⟩ : Fin mVal) : ZMod mVal) = (idx : ZMod mVal) - 1) := by
    rw [← ZMod.natCast_add_sub_one_mod_eq_sub mVal idx]
    exact bdWordEmbedZ_mod_eq him hPrevIdx
  have hidx2 : ((idx : ZMod mVal) + 2).val = (idx + 2) % mVal := by
    rw [← Nat.cast_ofNat, ← Nat.cast_add, ZMod.val_natCast]
  simp only [beq_iff_eq, hlt, heq0, heq1, heqm]
  split_ifs <;> simp_all [r, s, ZMod.val_natCast, Nat.mod_eq_of_lt him,
    zmod_cast_succ_val i, zmod_cast_pred_val idx]

private theorem bdWordEmbedTranscript_xs (F : PrimeOrderGroupFamily) {mVal : ℕ} [NeZero mVal]
    (hm3 : 3 ≤ mVal) (d : F.Desc) (u v w : F.Carrier d) (a b : Fin mVal → ℕ)
    (kExp idx : ℕ) (hidx : idx < mVal) (rev : Bool) :
    let r : ZMod mVal → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    let s : ZMod mVal → ZMod (F.order d) := fun i => (b ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    (bdWordEmbedTranscript F mVal d (F.encode d u) (F.encode d v) (F.encode d w)
      (List.ofFn a) (List.ofFn b) kExp idx rev).2.1 =
      List.ofFn fun i : Fin mVal => F.encode d
        (bdEmbedTerm F mVal d idx u v w r s (i : ZMod mVal) -
          bdEmbedTerm F mVal d idx u v w r s ((i : ZMod mVal) - 1)) := by
  intro r s
  have hterms := bdWordEmbedTranscript_terms F hm3 d u v w a b idx hidx
  let terms := bdEmbedTermsRaw F mVal d (F.encode d u) (F.encode d v) (F.encode d w)
    (List.ofFn a) (List.ofFn b) idx
  change (terms.zip (bdRotateRight1 terms)).map
      (fun p => F.wordSub d p.1 p.2) = _
  dsimp only [terms]; rw [hterms]
  apply List.ext_getElem (by simp)
  intro i hi hi'
  have him : i < mVal := by simpa using hi
  have hrot := bdRotateRight1_getElem
    (xs := List.ofFn fun j : Fin mVal =>
      F.encode d (bdEmbedTerm F mVal d idx u v w r s (j : ZMod mVal))) i (by simp [him])
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn] at hrot ⊢
  rw [hrot]
  simp only [List.length_ofFn, F.wordSub_encode, ZMod.natCast_add_sub_one_mod_eq_sub mVal i]
  dsimp only [r, s]

private theorem bdWordEmbedTranscript_kW (F : PrimeOrderGroupFamily) {mVal : ℕ} [NeZero mVal]
    (hm3 : 3 ≤ mVal) (d : F.Desc)
    (u v w : F.Carrier d) (a b : Fin mVal → ℕ) (kExp idx : ℕ) (hidx : idx < mVal) (rev : Bool) :
    let r : ZMod mVal → ZMod (F.order d) := fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    let s : ZMod mVal → ZMod (F.order d) := fun i => (b ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d))
    (bdWordEmbedTranscript F mVal d (F.encode d u) (F.encode d v) (F.encode d w)
      (List.ofFn a) (List.ofFn b) kExp idx rev).2.2 =
      F.encode d (if rev then (kExp : ZMod (F.order d)) • F.generator d
        else ∑ i : ZMod mVal, bdEmbedTerm F mVal d idx u v w r s i) := by
  intro r s
  have hterms := bdWordEmbedTranscript_terms F hm3 d u v w a b idx hidx
  dsimp only [bdWordEmbedTranscript]
  split_ifs with hrev
  · simp [F.smul_encode]
  · change (bdEmbedTermsRaw F mVal d (F.encode d u) (F.encode d v) (F.encode d w)
      (List.ofFn a) (List.ofFn b) idx).foldl (bdGatedAddBound F d) (F.encode d 0) = _
    rw [hterms]
    have hgate : ∀ (l : List (F.Carrier d)) (init : F.Carrier d),
        (l.map (F.encode d)).foldl (bdGatedAddBound F d) (F.encode d init) =
          F.encode d (init + l.sum) := by
      intro l
      induction l with
      | nil => intro init; simp
      | cons x l ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons, List.sum_cons]
        have hstep : bdGatedAddBound F d (F.encode d init) (F.encode d x) =
            F.encode d (init + x) := by
          simp [bdGatedAddBound, F.add_encode, F.length_encode_le_elemLenBound]
        rw [hstep, ih, add_assoc]
    have hmap : (List.ofFn fun i : Fin mVal =>
        F.encode d (bdEmbedTerm F mVal d idx u v w r s (i : ZMod mVal))) =
        ((List.finRange mVal).map fun i : Fin mVal =>
          bdEmbedTerm F mVal d idx u v w r s (i : ZMod mVal)).map (F.encode d) := by
      rw [List.ofFn_eq_map, List.map_map]; rfl
    rw [hmap, hgate, zero_add]
    congr 1; rw [← Fin.sum_univ_def]
    cases mVal with
    | zero => omega
    | succ k =>
      refine Finset.sum_congr rfl fun (x : ZMod (k + 1)) _ => ?_
      change bdEmbedTerm F (k + 1) d idx u v w r s ((x.val : ℕ) : ZMod (k + 1)) =
        bdEmbedTerm F (k + 1) d idx u v w r s x
      rw [ZMod.natCast_zmod_val x]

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
         else ∑ i : ZMod mVal, bdEmbedTerm F mVal d idx u v w r s i)) :=
  Prod.ext (bdWordEmbedTranscript_zs F d u v w a b kExp idx hidx rev)
    (Prod.ext (bdWordEmbedTranscript_xs F hm3 d u v w a b kExp idx hidx rev)
      (bdWordEmbedTranscript_kW F hm3 d u v w a b kExp idx hidx rev))

private structure BDEmbedCtx (F : PrimeOrderGroupFamily) where
  secParam : ℕ
  desc : F.Desc
  uW : List Bool
  vW : List Bool
  wW : List Bool
  rs : List ℕ
  ss : List ℕ
  kExp : ℕ
  j : ℕ

private enc_structure encBDEmbedCtx (F : PrimeOrderGroupFamily) : BDEmbedCtx F where
  secParam : encUnary,
  desc : F.encDesc,
  uW : encBits,
  vW : encBits,
  wW : encBits,
  rs : (encList encNat),
  ss : (encList encNat),
  kExp : encNat,
  j : encNat

private structure BDTermParams (F : PrimeOrderGroupFamily) where
  desc : F.Desc
  gW : List Bool
  uW : List Bool
  vW : List Bool
  wW : List Bool
  idx : ℕ
  idxNext : ℕ
  idxPrev : ℕ
  order : ℕ
  rPrev : ℕ
  rNext2 : ℕ

private enc_structure encBDTermParams (F : PrimeOrderGroupFamily) : BDTermParams F where
  desc : F.encDesc,
  gW : encBits,
  uW : encBits,
  vW : encBits,
  wW : encBits,
  idx : encNat,
  idxNext : encNat,
  idxPrev : encNat,
  order : encNat,
  rPrev : encNat,
  rNext2 : encNat

private structure BDZParams (F : PrimeOrderGroupFamily) where
  desc : F.Desc
  gW : List Bool
  uW : List Bool
  vW : List Bool
  idx : ℕ
  idxNext : ℕ

private enc_structure encBDZParams (F : PrimeOrderGroupFamily) : BDZParams F where
  desc : F.encDesc,
  gW : encBits,
  uW : encBits,
  vW : encBits,
  idx : encNat,
  idxNext : encNat

private def bdEmbedTermStep (F : PrimeOrderGroupFamily)
    (q : BDTermParams F × (ℕ × ℕ × ℕ × ℕ)) : List Bool :=
  let (p, i, rVal, sVal, rNext) := q
  if i < p.idx then F.smul (p.desc, sVal, p.gW)
  else if i == p.idx then p.wW
  else if i == p.idxNext then F.smul (p.desc, p.rNext2, p.vW)
  else if i == p.idxPrev then F.smul (p.desc, p.rPrev, p.uW)
  else F.smul (p.desc, (rVal * rNext) % p.order, p.gW)

private theorem computableInPolyTime_bdEmbedTermStep (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (bdEmbedTermStep F)
      (encProd (encBDTermParams F) (encProd encNat (encProd encNat (encProd encNat encNat))))
      encBits := by
  unfold bdEmbedTermStep
  realize_ppt

private theorem computableInPolyTime_bdEmbedTermsRaw (F : PrimeOrderGroupFamily)
    {γ : Type} {enc : γ ↪ List Bool} {mUn : γ → ℕ} {d : γ → F.Desc}
    {uW vW wW : γ → List Bool} {rs ss : γ → List ℕ} {idx : γ → ℕ}
    (hm : ComputableInPolyTime mUn enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hu : ComputableInPolyTime uW enc encBits) (hv : ComputableInPolyTime vW enc encBits)
    (hw : ComputableInPolyTime wW enc encBits) (hrs : ComputableInPolyTime rs enc (encList encNat))
    (hss : ComputableInPolyTime ss enc (encList encNat))
    (hidx : ComputableInPolyTime idx enc encNat) :
    ComputableInPolyTime
      (fun x => bdEmbedTermsRaw F (mUn x) (d x) (uW x) (vW x) (wW x) (rs x) (ss x) (idx x))
      enc (encList encBits) := by
  have hrange : ComputableInPolyTime (fun x => List.range (mUn x)) enc (encList encNat) :=
    ComputableInPolyTime.range_binary.comp hm
  have htuples : ComputableInPolyTime
      (fun x => (List.range (mUn x)).zip (rs x |>.zip (ss x |>.zip (bdRotateLeft1 (rs x)))))
      enc (encList (encProd encNat (encProd encNat (encProd encNat encNat)))) := by
    realize_ppt
  have hrP := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hrs
    (by realize_ppt : ComputableInPolyTime (fun x => (idx x + mUn x - 1) % mUn x) enc encNat)
  have hrN2 := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hrs
    (by realize_ppt : ComputableInPolyTime (fun x => (idx x + 2) % mUn x) enc encNat)
  have hpar : ComputableInPolyTime (fun x => (⟨d x, F.encode (d x) (F.generator (d x)), uW x, vW x,
      wW x, idx x, (idx x + 1) % mUn x, (idx x + mUn x - 1) % mUn x, F.order (d x),
      (rs x).getD ((idx x + mUn x - 1) % mUn x) 0,
      (rs x).getD ((idx x + 2) % mUn x) 0⟩ : BDTermParams F))
      enc (encBDTermParams F) := by
    realize_ppt
  exact (ComputableInPolyTime.mapWith (computableInPolyTime_bdEmbedTermStep F)
    hpar htuples).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_bdWordEmbedKey (F : PrimeOrderGroupFamily)
    {γ : Type} {enc : γ ↪ List Bool} {d : γ → F.Desc} {terms : γ → List (List Bool)}
    {kExp : γ → ℕ} {rev : γ → Bool}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hterms : ComputableInPolyTime terms enc (encList encBits))
    (hkExp : ComputableInPolyTime kExp enc encNat)
    (hrev : ComputableInPolyTime rev enc encBool) :
    ComputableInPolyTime (fun x =>
      if rev x then F.smul (d x, kExp x, F.encode (d x) (F.generator (d x)))
      else (terms x).foldl (bdGatedAddBound F (d x)) (F.encode (d x) 0)) enc encBits := by
  have hstep : ComputableInPolyTime
      (fun p : (F.Desc × List Bool) × List Bool => bdGatedAddBound F p.1.1 p.1.2 p.2)
      (encProd (encProd F.encDesc encBits) encBits) encBits :=
    (computableInPolyTime_bdGatedAddBound F).comp
      (by realize_ppt : ComputableInPolyTime
        (fun p : (F.Desc × List Bool) × List Bool => (p.1.1, (p.1.2, p.2)))
        (encProd (encProd F.encDesc encBits) encBits)
        (encProd F.encDesc (encProd encBits encBits)))
  have hzero : ComputableInPolyTime (fun x => F.encode (d x) 0) enc encBits :=
    PrimeOrderGroupFamily.computableInPolyTime_encode_zero hd
  have hfold : ComputableInPolyTime
      (fun x => (terms x).foldl (bdGatedAddBound F (d x)) (F.encode (d x) 0))
      enc encBits := by
    refine ComputableInPolyTime.foldlWith_inv hd hterms hzero hstep
      (fun x acc => acc.length ≤ F.elemLenBound (d x))
      (fun x => F.length_encode_le_elemLenBound (d x) 0) ?_
      (size := fun x => F.elemLenBound (d x)) ?_
      (fun _ _ h => h)
    · intro x acc w _ hacc
      dsimp only [bdGatedAddBound]
      split_ifs with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
      · exact F.length_encode_le_elemLenBound (d x) 0
    · simpa only [encUnary_apply, List.length_replicate] using
        (F.computableInPolyTime_elemLenBound hd).polyBounded_length
  realize_ppt

private theorem computableInPolyTime_bdEmbedZs (F : PrimeOrderGroupFamily)
    {γ : Type} {enc : γ ↪ List Bool} {mUn : γ → ℕ} {d : γ → F.Desc}
    {uW vW : γ → List Bool} {rs : γ → List ℕ} {idx : γ → ℕ}
    (hm : ComputableInPolyTime mUn enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hu : ComputableInPolyTime uW enc encBits) (hv : ComputableInPolyTime vW enc encBits)
    (hrs : ComputableInPolyTime rs enc (encList encNat))
    (hidx : ComputableInPolyTime idx enc encNat) :
    ComputableInPolyTime (fun x =>
      ((List.range (mUn x)).zip (rs x)).map fun p =>
        if p.1 == idx x then uW x
        else if p.1 == (idx x + 1) % mUn x then vW x
        else F.smul (d x, p.2, F.encode (d x) (F.generator (d x))))
      enc (encList encBits) := by
  have hrange : ComputableInPolyTime (fun x => List.range (mUn x)) enc (encList encNat) :=
    ComputableInPolyTime.range_binary.comp hm
  have htuples : ComputableInPolyTime (fun x => (List.range (mUn x)).zip (rs x))
      enc (encList (encProd encNat encNat)) := by
    realize_ppt
  let EZ := encProd (encBDZParams F) (encProd encNat encNat)
  have hstep : ComputableInPolyTime (fun p : BDZParams F × ℕ × ℕ =>
      if p.2.1 == p.1.idx then p.1.uW
      else if p.2.1 == p.1.idxNext then p.1.vW
      else F.smul (p.1.desc, p.2.2, p.1.gW)) EZ encBits := by
    realize_ppt
  have hpar : ComputableInPolyTime (fun x => (⟨d x, F.encode (d x) (F.generator (d x)),
      uW x, vW x, idx x, (idx x + 1) % mUn x⟩ : BDZParams F)) enc (encBDZParams F) := by
    realize_ppt
  exact (ComputableInPolyTime.mapWith hstep hpar htuples).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_bdWordEmbedTranscript (F : PrimeOrderGroupFamily)
    {m : ℕ → ℕ} (hm : ComputableInPolyTime m encUnary encUnary) :
    ComputableInPolyTime (fun q : BDEmbedCtx F =>
      let rev := m q.secParam ≤ q.j
      let idx := if q.j < m q.secParam then q.j else 2 * m q.secParam - 1 - q.j
      bdWordEmbedTranscript F (m q.secParam) q.desc q.uW q.vW q.wW q.rs q.ss q.kExp idx rev)
      (encBDEmbedCtx F) encBDWordTuple := by
  let E := encBDEmbedCtx F
  have hn : ComputableInPolyTime (fun q : BDEmbedCtx F => q.secParam) E encUnary := by realize_ppt
  have hmUn : ComputableInPolyTime (fun q : BDEmbedCtx F => m q.secParam) E encUnary := hm.comp hn
  have hd : ComputableInPolyTime (fun q : BDEmbedCtx F => q.desc) E F.encDesc := by realize_ppt
  have hu : ComputableInPolyTime (fun q : BDEmbedCtx F => q.uW) E encBits := by realize_ppt
  have hv : ComputableInPolyTime (fun q : BDEmbedCtx F => q.vW) E encBits := by realize_ppt
  have hw : ComputableInPolyTime (fun q : BDEmbedCtx F => q.wW) E encBits := by realize_ppt
  have hrs : ComputableInPolyTime (fun q : BDEmbedCtx F => q.rs) E (encList encNat) := by
    realize_ppt
  have hss : ComputableInPolyTime (fun q : BDEmbedCtx F => q.ss) E (encList encNat) := by
    realize_ppt
  have hkExp : ComputableInPolyTime (fun q : BDEmbedCtx F => q.kExp) E encNat := by realize_ppt
  have hrev : ComputableInPolyTime (fun q : BDEmbedCtx F => decide (m q.secParam ≤ q.j))
      E encBool := by
    realize_ppt
  have hidx : ComputableInPolyTime (fun q : BDEmbedCtx F =>
      if q.j < m q.secParam then q.j else 2 * m q.secParam - 1 - q.j) E encNat := by
    realize_ppt
  have hzs := computableInPolyTime_bdEmbedZs F hmUn hd hu hv hrs hidx
  have hterms := computableInPolyTime_bdEmbedTermsRaw F hmUn hd hu hv hw hrs hss hidx
  have hxs : ComputableInPolyTime (fun q : BDEmbedCtx F =>
      (bdWordEmbedTranscript F (m q.secParam) q.desc q.uW q.vW q.wW q.rs q.ss q.kExp
        (if q.j < m q.secParam then q.j else 2 * m q.secParam - 1 - q.j)
        (decide (m q.secParam ≤ q.j))).2.1) E (encList encBits) := by
    have hraw : ComputableInPolyTime (fun q : BDEmbedCtx F =>
        let ts := bdEmbedTermsRaw F (m q.secParam) q.desc q.uW q.vW q.wW q.rs q.ss
          (if q.j < m q.secParam then q.j else 2 * m q.secParam - 1 - q.j)
        (ts.zip (bdRotateRight1 ts)).map fun p => F.wordSub q.desc p.1 p.2)
        E (encList encBits) := by
      realize_ppt
    exact hraw.of_enc_eq fun _ => by
      simp only [decide_eq_true_eq, bdWordEmbedTranscript, bdEmbedTermsRaw]
  have hkW : ComputableInPolyTime (fun q : BDEmbedCtx F =>
      (bdWordEmbedTranscript F (m q.secParam) q.desc q.uW q.vW q.wW q.rs q.ss q.kExp
        (if q.j < m q.secParam then q.j else 2 * m q.secParam - 1 - q.j)
        (decide (m q.secParam ≤ q.j))).2.2) E encBits :=
    (computableInPolyTime_bdWordEmbedKey F hd hterms hkExp hrev).of_enc_eq fun _ => by
      simp only [decide_eq_true_eq, bdWordEmbedTranscript, bdEmbedTermsRaw]
  exact (hzs.prod (hxs.prod hkW)).of_enc_eq fun _ => by
    simp only [bdWordEmbedTranscript, decide_eq_true_eq]

/-- `bdWordEmbedDDH` runs in probabilistic polynomial time on encoded DDH challenges whenever
the party count `m` is computable in polynomial time in unary and `A` is PPT. -/
theorem isPPT_bdWordEmbedDDH (F : PrimeOrderGroupFamily)
    {m : ℕ → ℕ} (hm : ComputableInPolyTime m encUnary encUnary)
    {A : BDWordDistinguisher F} (hA : A.IsPPT) :
    IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits))))
      encBool (fun x => bdWordEmbedDDH F m A x.1 x.2) := by
  let E0 := encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits)))
  have hm0 : ComputableInPolyTime
      (fun x : ℕ × F.Desc × List Bool × List Bool × List Bool => m x.1) E0 encUnary :=
    hm.comp (by realize_ppt)
  have hj : IsPPTOn E0 encNat fun x => ProbComp.sampleModNat x.1 (2 * m x.1) :=
    isPPTOn_sampleModNat (by realize_ppt) (by realize_ppt)
  have htr0 := computableInPolyTime_bdWordEmbedTranscript F hm
  have hsample : ∀ {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {d : α → F.Desc},
      ComputableInPolyTime n enc encUnary → ComputableInPolyTime d enc F.encDesc →
      IsPPTOn enc (encList encNat) fun a => bdWordSampleExps F (m (n a)) (n a) (d a) :=
    fun hn hd => isPPTOn_bdWordSampleExps F (hm.comp hn) hn hd
  unfold bdWordEmbedDDH
  refine IsPPTOn.bind_with hj ?_
  refine IsPPTOn.bind_with (hsample (by realize_ppt) (by realize_ppt)) ?_
  refine IsPPTOn.bind_with (hsample (by realize_ppt) (by realize_ppt)) ?_
  refine IsPPTOn.bind_with (F.isPPTOn_sampleExp (by realize_ppt) (by realize_ppt)) ?_
  let E4 := encProd (encProd (encProd (encProd E0 encNat) (encList encNat)) (encList encNat)) encNat
  have hctx : ComputableInPolyTime
      (fun x : ((((ℕ × F.Desc × List Bool × List Bool × List Bool) × ℕ) ×
        List ℕ) × List ℕ) × ℕ => (⟨x.1.1.1.1.1, x.1.1.1.1.2.1, x.1.1.1.1.2.2.1,
          x.1.1.1.1.2.2.2.1, x.1.1.1.1.2.2.2.2, x.1.1.2, x.1.2, x.2, x.1.1.1.2⟩ : BDEmbedCtx F))
      E4 (encBDEmbedCtx F) := by
    realize_ppt
  have htr := htr0.comp hctx
  have hn4 : ComputableInPolyTime
      (fun x : ((((ℕ × F.Desc × List Bool × List Bool × List Bool) × ℕ) ×
        List ℕ) × List ℕ) × ℕ => x.1.1.1.1.1) E4 encUnary := by realize_ppt
  have hd4 : ComputableInPolyTime
      (fun x : ((((ℕ × F.Desc × List Bool × List Bool × List Bool) × ℕ) ×
        List ℕ) × List ℕ) × ℕ => x.1.1.1.1.2.1) E4 F.encDesc := by realize_ppt
  have hA' := hA.comp hn4 hd4
    ((by realize_ppt : ComputableInPolyTime (fun t => t.1) encBDWordTuple (encList encBits)).comp
      htr)
    ((by realize_ppt : ComputableInPolyTime (fun t => t.2.1) encBDWordTuple
      (encList encBits)).comp htr)
    ((by realize_ppt : ComputableInPolyTime (fun t => t.2.2) encBDWordTuple encBits).comp htr)
  refine IsPPTOn.bind_with hA' ?_
  have hm5 : ComputableInPolyTime
      (fun x : (((((ℕ × F.Desc × List Bool × List Bool × List Bool) × ℕ) ×
        List ℕ) × List ℕ) × ℕ) × Bool => m x.1.1.1.1.1.1) (encProd E4 encBool) encUnary :=
    hm.comp (by realize_ppt)
  realize_ppt

private theorem succProbability_map_not (g : Game) :
    (Game.succProbability (PMF.map Bool.not g) : ℝ) = 1 - (g.succProbability : ℝ) := by
  rw [Game.succProbability_not, Game.failProbability_eq,
    NNReal.coe_sub g.succProbability_le_one, NNReal.coe_one]

private noncomputable def bdEmbedWordWithTupleLaw (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (tupleLaw : ∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d))
    (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n : ℕ) : Game :=
  (setup n).bind fun d =>
    (tupleLaw d).bind fun t =>
      (ProbComp.sampleModNat n (2 * m n)).eval.bind fun j =>
        (bdWordSampleExps F (m n) n d).eval.bind fun rs =>
          (bdWordSampleExps F (m n) n d).eval.bind fun ss =>
            (F.sampleExp n d).eval.bind fun kExp =>
              let rev := m n ≤ j
              let idx := if j < m n then j else 2 * m n - 1 - j
              let tr := bdWordEmbedTranscript F (m n) d (F.encode d t.1) (F.encode d t.2.1)
                (F.encode d t.2.2) rs ss kExp idx rev
              (A n d tr.1 tr.2.1 tr.2.2).eval.map (if rev then Bool.not else id)

private noncomputable def bdEmbedExactWithTupleLaw (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (tupleLaw : ∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d))
    (m : ℕ) [NeZero m] (A : BDWordDistinguisher F) (n : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin (2 * m))).bind fun j =>
    (setup n).bind fun d =>
      let rev := m ≤ j.val
      let idx := if j.val < m then j.val else 2 * m - 1 - j.val
      (tupleLaw d).bind fun t =>
        (bdEmbedTyped F m d idx rev t).bind fun tr =>
          let w := encodeTranscript F d tr
          (A n d w.1 w.2.1 w.2.2).eval.map (if rev then Bool.not else id)

private theorem bdWordEmbedDDH_tupleLaw_eq (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc)
    (tupleLaw : ∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d))
    (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n : ℕ) :
    let W := bdWordEmbedDDH F m A
    (setup n).bind (fun d => (tupleLaw d).bind fun t =>
        (W n (d, F.encode d t.1, F.encode d t.2.1, F.encode d t.2.2)).eval) =
      bdEmbedWordWithTupleLaw F setup tupleLaw m A n := by
  unfold bdWordEmbedDDH bdEmbedWordWithTupleLaw
  simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.map, Function.comp_def]
  have hif : ∀ (p : Prop) [Decidable p] (x : Bool),
      (if p then Bool.not else id) x = (if p then !x else x) := fun p _ x => by split_ifs <;> rfl
  simp only [hif]

private theorem bdWordEmbedDDH_ddhRealGame_eq (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n : ℕ) :
    let W := bdWordEmbedDDH F m A
    F.ddhRealGame setup
        (fun n d u v w => W n (d, F.encode d u, F.encode d v, F.encode d w)) n =
      bdEmbedWordWithTupleLaw F setup F.ddhRealTupleLaw m A n := by
  rw [← bdWordEmbedDDH_tupleLaw_eq F setup F.ddhRealTupleLaw m A n]
  simp [PrimeOrderGroupFamily.ddhRealGame_eq, Game.withSetup, ddhRealExperiment,
    PrimeOrderGroupFamily.ddhRealTupleLaw, pmf_norm]

private theorem bdWordEmbedDDH_ddhRandomGame_eq (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n : ℕ) :
    let W := bdWordEmbedDDH F m A
    F.ddhRandomGame setup
        (fun n d u v w => W n (d, F.encode d u, F.encode d v, F.encode d w)) n =
      bdEmbedWordWithTupleLaw F setup F.ddhRandomTupleLaw m A n := by
  rw [← bdWordEmbedDDH_tupleLaw_eq F setup F.ddhRandomTupleLaw m A n]
  simp [PrimeOrderGroupFamily.ddhRandomGame_eq, Game.withSetup, ddhRandomExperiment,
    PrimeOrderGroupFamily.ddhRandomTupleLaw, pmf_norm]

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

private theorem bdEmbedInner_wordRun_eq (F : PrimeOrderGroupFamily) (mVal n : ℕ)
    [NeZero mVal] (hm3 : 3 ≤ mVal) (d : F.Desc)
    (u v w : F.Carrier d) (idx : ℕ) (hidx : idx < mVal) (rev : Bool)
    (A : BDWordDistinguisher F) :
    ((bdWordSampleExps F mVal n d).eval.bind fun rs =>
      (bdWordSampleExps F mVal n d).eval.bind fun ss =>
        (F.sampleExp n d).eval.bind fun kExp =>
          let tr := bdWordEmbedTranscript F mVal d (F.encode d u) (F.encode d v)
            (F.encode d w) rs ss kExp idx rev
          (A n d tr.1 tr.2.1 tr.2.2).eval.map (if rev then Bool.not else id)) =
      (PMF.iid (F.sampleExp n d).eval mVal).bind fun a =>
        (PMF.iid (F.sampleExp n d).eval mVal).bind fun b =>
          (F.sampleExp n d).eval.bind fun kExp =>
            bdEmbedEvalF F mVal d u v w idx rev A n
              (fun i => (a ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d)))
              (fun i => (b ⟨i.val, ZMod.val_lt i⟩ : ZMod (F.order d)))
              ((kExp : ZMod (F.order d)) • F.generator d) := by
  simp only [bdWordSampleExps, ProbComp.eval_replicate_iid, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun a =>
    congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun kExp => ?_)))
  simp [bdWordEmbedTranscript_encode F hm3 d u v w a b kExp idx hidx rev,
    bdEmbedEvalF]

private theorem advantage_bdEmbedInner_close_le (F : PrimeOrderGroupFamily) (mVal n : ℕ)
    [NeZero mVal] (hm3 : 3 ≤ mVal) (d : F.Desc)
    (u v w : F.Carrier d) (idx : ℕ) (hidx : idx < mVal) (rev : Bool)
    (A : BDWordDistinguisher F) :
    let wordRun : Game :=
      (bdWordSampleExps F mVal n d).eval.bind fun rs =>
        (bdWordSampleExps F mVal n d).eval.bind fun ss =>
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
  let evalF' : (Fin mVal → ZMod q) → (Fin mVal → ZMod q) → F.Carrier d → Game :=
    fun ua ub k => bdEmbedEvalF F mVal d u v w idx rev A n
      (finToZModFunEquiv mVal (ZMod q) ua) (finToZModFunEquiv mVal (ZMod q) ub) k
  have hw_eq := bdEmbedInner_wordRun_eq F mVal n hm3 d u v w idx hidx rev A
  have ht_eq : typedRun =
      (PMF.iid (PMF.uniformOfFintype (ZMod q)) mVal).bind fun ua =>
        (PMF.iid (PMF.uniformOfFintype (ZMod q)) mVal).bind fun ub =>
          (PMF.uniformOfFintype (ZMod q)).bind fun γ =>
            evalF' ua ub (γ • F.generator d) := by
    simp only [typedRun, bdEmbedTyped, Probability.PMF.monad_bind_eq_bind,
      Probability.PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind]
    simp_rw [← pmf_map_finToZModFunEquiv_iid mVal]
    simp only [PMF.bind_map, Function.comp_def, encodeTranscript, List.map_ofFn]
    rfl
  let mid1 : Game :=
    (PMF.iid (PMF.uniformOfFintype (ZMod q)) mVal).bind fun ua =>
      (PMF.iid (F.sampleExp n d).eval mVal).bind fun b =>
        (F.sampleExp n d).eval.bind fun kExp =>
          evalF' ua (fun i => (b i : ZMod q)) ((kExp : ZMod q) • F.generator d)
  let mid2 : Game :=
    (PMF.iid (PMF.uniformOfFintype (ZMod q)) mVal).bind fun ua =>
      (PMF.iid (PMF.uniformOfFintype (ZMod q)) mVal).bind fun ub =>
        (F.sampleExp n d).eval.bind fun kExp =>
          evalF' ua ub ((kExp : ZMod q) • F.generator d)
  have h1 : wordRun.advantage mid1 ≤ (mVal : ℝ≥0) / 2 ^ n := by
    dsimp only [wordRun]
    rw [hw_eq]
    exact F.advantage_bind_iid_sampleExp_le n d mVal fun ua =>
      (PMF.iid (F.sampleExp n d).eval mVal).bind fun b =>
        (F.sampleExp n d).eval.bind fun kExp =>
          evalF' ua (fun i => (b i : ZMod q)) ((kExp : ZMod q) • F.generator d)
  have h2 : mid1.advantage mid2 ≤ (mVal : ℝ≥0) / 2 ^ n :=
    Game.advantage_bind_le_of_support _ _ _ fun ua _ =>
      F.advantage_bind_iid_sampleExp_le n d mVal fun ub =>
        (F.sampleExp n d).eval.bind fun kExp =>
          evalF' ua ub ((kExp : ZMod q) • F.generator d)
  have h3 : mid2.advantage typedRun ≤ (1 : ℝ≥0) / 2 ^ n := by
    rw [ht_eq]
    peel_binds ua ub
    have hc := Game.advantage_bind_le_of_closeTo (F.closeTo_uniform_sampleExp n d)
      (fun γ => evalF' ua ub (γ • F.generator d))
    rw [PMF.bind_map, Game.advantage_comm] at hc
    exact hc
  have hsum : (mVal : ℝ≥0) / 2 ^ n + (mVal : ℝ≥0) / 2 ^ n + (1 : ℝ≥0) / 2 ^ n =
      (2 * (mVal : ℝ≥0) + 1) / 2 ^ n := by ring
  rw [← hsum]
  game_trans [mid1, mid2] using [h1, h2, h3]

private noncomputable def bdEmbedMidGame (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (tupleLaw : ∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d))
    (m : ℕ → ℕ) (A : BDWordDistinguisher F) (n : ℕ) [NeZero (2 * m n)] : Game :=
  (PMF.uniformOfFintype (Fin (2 * m n))).bind fun j =>
    (setup n).bind fun d =>
      let rev := m n ≤ j.val
      let idx := if j.val < m n then j.val else 2 * m n - 1 - j.val
      (tupleLaw d).bind fun t =>
        (bdWordSampleExps F (m n) n d).eval.bind fun rs =>
          (bdWordSampleExps F (m n) n d).eval.bind fun ss =>
            (F.sampleExp n d).eval.bind fun kExp =>
              let tr := bdWordEmbedTranscript F (m n) d (F.encode d t.1)
                (F.encode d t.2.1) (F.encode d t.2.2) rs ss kExp idx rev
              (A n d tr.1 tr.2.1 tr.2.2).eval.map (if rev then Bool.not else id)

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
  let mid := bdEmbedMidGame F setup tupleLaw m A n
  have h1 : (bdEmbedWordWithTupleLaw F setup tupleLaw m A n).advantage mid ≤
      (2 * (m n : ℝ≥0)) / 2 ^ n := by
    let body : ℕ → Game := fun j =>
      (setup n).bind fun d =>
        let rev := m n ≤ j
        let idx := if j < m n then j else 2 * m n - 1 - j
        (tupleLaw d).bind fun t =>
          (bdWordSampleExps F (m n) n d).eval.bind fun rs =>
            (bdWordSampleExps F (m n) n d).eval.bind fun ss =>
              (F.sampleExp n d).eval.bind fun kExp =>
                let tr := bdWordEmbedTranscript F (m n) d (F.encode d t.1)
                  (F.encode d t.2.1) (F.encode d t.2.2) rs ss kExp idx rev
                (A n d tr.1 tr.2.1 tr.2.2).eval.map (if rev then Bool.not else id)
    have hswap : bdEmbedWordWithTupleLaw F setup tupleLaw m A n =
        (ProbComp.sampleModNat n (2 * m n)).eval.bind body := by
      unfold bdEmbedWordWithTupleLaw
      pmf_swap
    rw [hswap]
    simpa [mid, bdEmbedMidGame, body, Nat.cast_mul, Nat.cast_ofNat] using
      Game.advantage_bind_sampleModNat_fin_le n (2 * m n) body
  have h2 : mid.advantage (bdEmbedExactWithTupleLaw F setup tupleLaw (m n) A n) ≤
      (2 * (m n : ℝ≥0) + 1) / 2 ^ n := by
    dsimp only [mid, bdEmbedMidGame, bdEmbedExactWithTupleLaw]
    peel_binds j d t
    have hidx : (if j.val < m n then j.val else 2 * m n - 1 - j.val) < m n := by
      have := j.isLt; split_ifs <;> omega
    have hres := advantage_bdEmbedInner_close_le F (m n) n hm3 d
      t.1 t.2.1 t.2.2 (if j.val < m n then j.val else 2 * m n - 1 - j.val) hidx
      (decide (m n ≤ j.val)) A
    simpa only [decide_eq_true_eq] using hres
  have hsum : (2 * (m n : ℝ≥0)) / 2 ^ n + (2 * (m n : ℝ≥0) + 1) / 2 ^ n =
      (4 * (m n : ℝ≥0) + 1) / 2 ^ n := by ring
  dsimp only
  rw [← hsum]
  game_trans [mid] using [h1, h2]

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
  have hr : rGame =
      ((F.ddhRealTupleLaw d).bind (bdEmbedTyped F m d idx rev)).bind fun tr =>
        let w := encodeTranscript F d tr
        (A n d w.1 w.2.1 w.2.2).eval.map (if rev then Bool.not else id) := by
    simp [rGame, PMF.bind_bind]
  have hx : xGame =
      ((F.ddhRandomTupleLaw d).bind (bdEmbedTyped F m d idx rev)).bind fun tr =>
        let w := encodeTranscript F d tr
        (A n d w.1 w.2.1 w.2.2).eval.map (if rev then Bool.not else id) := by
    simp [xGame, PMF.bind_bind]
  rw [hr, hx, ddhRealTupleLaw_bind_bdEmbedTyped F hm3 d idx rev,
    ddhRandomTupleLaw_bind_bdEmbedTyped F hm3 hidx d rev]
  by_cases hjm : j < m
  · have hrev : ¬ rev := by omega
    have hidx' : idx = j := by simp [idx, hjm]
    simp only [hrev, hidx', ↓reduceIte, decide_false, PMF.map_id, bdPerDHybrid, hjm]
    by_cases hj1 : j + 1 < m
    · simp [hj1]
    · have heq : j + 1 = m := by omega
      have h2m : 2 * m - (j + 1) = m := by omega
      simp only [hj1, ↓reduceIte, h2m]
      rw [heq, bdHybridTyped_m_false_eq_true F d hd]
  · have hrev : rev := Nat.le_of_not_lt hjm
    have hidx' : idx = 2 * m - 1 - j := by simp [idx, hjm]
    have hn1 : ¬ j + 1 < m := by omega
    have h2m1 : 2 * m - (j + 1) = 2 * m - 1 - j := by omega
    have h2m0 : 2 * m - j = (2 * m - 1 - j) + 1 := by omega
    simp only [hrev, hidx', ↓reduceIte, decide_true, bdPerDHybrid, hjm, hn1]
    rw [h2m1, h2m0, ← PMF.map_bind, ← PMF.map_bind, succProbability_map_not,
      succProbability_map_not]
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
  let g : (∀ d : F.Desc, PMF (F.Carrier d × F.Carrier d × F.Carrier d)) → ℕ → Game :=
    fun law j => (setup n).bind fun d =>
      let rev := m n ≤ j
      let idx := if j < m n then j else 2 * m n - 1 - j
      (law d).bind fun t =>
        (bdEmbedTyped F (m n) d idx rev t).bind fun tr =>
          let w := encodeTranscript F d tr
          (A n d w.1 w.2.1 w.2.2).eval.map (if rev then Bool.not else id)
  have hred := Game.succProbability_hybrid_reduction (bdAvgHybrid F setup (m n) A n)
    (g F.ddhRealTupleLaw) (g F.ddhRandomTupleLaw) (2 * m n) (2 * m n) le_rfl 1 fun j hj =>
      Game.succProbability_bind_gap (setup n) _ _ _ _ 1 fun d hd => by
        rw [one_mul]
        exact bdHybridStep_succProbability_sub F (m n) hm3 d (hm_lt d hd) A n j hj
  have h1eq : (PMF.uniformOfFintype (Fin (2 * m n))).bind
      (fun i => if i.val < 2 * m n then g F.ddhRealTupleLaw i.val else PMF.pure false) =
      bdEmbedExactWithTupleLaw F setup F.ddhRealTupleLaw (m n) A n := by
    congr 1; ext i; simp [i.isLt, g]
  have h2eq : (PMF.uniformOfFintype (Fin (2 * m n))).bind
      (fun i => if i.val < 2 * m n then g F.ddhRandomTupleLaw i.val else PMF.pure false) =
      bdEmbedExactWithTupleLaw F setup F.ddhRandomTupleLaw (m n) A n := by
    congr 1; ext i; simp [i.isLt, g]
  rw [h1eq, h2eq, mul_one] at hred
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
  have he1 := advantage_bdEmbedWordWithTupleLaw_exact_le F setup F.ddhRealTupleLaw m A n hm3
  have he2 := advantage_bdEmbedWordWithTupleLaw_exact_le F setup F.ddhRandomTupleLaw m A n hm3
  dsimp only at he1 he2
  rw [← bdWordEmbedDDH_ddhRealGame_eq] at he1
  rw [← bdWordEmbedDDH_ddhRandomGame_eq] at he2
  have htri :
      (bdEmbedExactWithTupleLaw F setup F.ddhRealTupleLaw (m n) A n).advantage
        (bdEmbedExactWithTupleLaw F setup F.ddhRandomTupleLaw (m n) A n) ≤
      (4 * (m n : ℝ≥0) + 1) / 2 ^ n +
        (F.ddhRealGame setup (fun n d u v w => W n (d, F.encode d u, F.encode d v,
          F.encode d w)) n).advantage (F.ddhRandomGame setup (fun n d u v w =>
            W n (d, F.encode d u, F.encode d v, F.encode d w)) n) +
        (4 * (m n : ℝ≥0) + 1) / 2 ^ n := by
    game_trans [F.ddhRealGame setup (fun n d u v w => W n (d, F.encode d u, F.encode d v,
        F.encode d w)) n,
      F.ddhRandomGame setup (fun n d u v w => W n (d, F.encode d u, F.encode d v,
        F.encode d w)) n] using [he1, le_rfl, he2]
  exact htri.trans_eq (by ring)

/-- Concrete word-level reduction of single-session passive Burmester–Desmedt security to
single-instance DDH. -/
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
        (2 * (m n : ℝ≥0) + 1) / 2 ^ n := by
  let : NeZero (m n) := ⟨by omega⟩
  intro W
  have hreal_bound :
      (bdWordPassiveRealGame F setup m A n).advantage (bdAvgHybrid F setup (m n) A n 0) ≤
        (m n : ℝ≥0) / 2 ^ n := by
    refine Game.advantage_bind_le_of_support _ _ _ fun d _ => ?_
    simp only [bdPerDHybrid, Nat.pos_of_ne_zero (NeZero.ne (m n)), ↓reduceIte,
      bdHybridTyped_zero_false]
    exact advantage_bdWordRealRun_typed_le F (m n) n d fun t => (A n d t.1 t.2.1 t.2.2).eval
  have hideal_bound :
      (bdWordPassiveIdealGame F setup m A n).advantage
          (bdAvgHybrid F setup (m n) A n (2 * m n)) ≤
        ((m n : ℝ≥0) + 1) / 2 ^ n := by
    refine Game.advantage_bind_le_of_support _ _ _ fun d _ => ?_
    have hnot : ¬ (2 * m n < m n) := by omega
    simp only [bdPerDHybrid, hnot, ↓reduceIte, Nat.sub_self, bdHybridTyped_zero_true]
    exact advantage_bdWordIdealRun_typed_le F (m n) n d fun t => (A n d t.1 t.2.1 t.2.2).eval
  have hddh_tri := advantage_bdEmbedExact_ddh_le F setup m A n hm3
  dsimp only at hddh_tri
  have hmid :
      (bdAvgHybrid F setup (m n) A n 0).advantage (bdAvgHybrid F setup (m n) A n (2 * m n)) ≤
        (2 * m n : ℝ≥0) * ((F.ddhRealGame setup (fun n d u v w => W n (d, F.encode d u,
            F.encode d v, F.encode d w)) n).advantage (F.ddhRandomGame setup (fun n d u v w =>
              W n (d, F.encode d u, F.encode d v, F.encode d w)) n) +
          (8 * (m n : ℝ≥0) + 2) / 2 ^ n) := by
    rw [bdAvgHybrid_advantage_eq F setup m A n hm3 hm_lt]
    exact mul_le_mul_of_nonneg_left hddh_tri (by positivity)
  have htri :
      (bdWordPassiveRealGame F setup m A n).advantage (bdWordPassiveIdealGame F setup m A n) ≤
        (m n : ℝ≥0) / 2 ^ n +
        (2 * m n : ℝ≥0) * ((F.ddhRealGame setup (fun n d u v w => W n (d, F.encode d u,
            F.encode d v, F.encode d w)) n).advantage (F.ddhRandomGame setup (fun n d u v w =>
              W n (d, F.encode d u, F.encode d v, F.encode d w)) n) +
          (8 * (m n : ℝ≥0) + 2) / 2 ^ n) +
        ((m n : ℝ≥0) + 1) / 2 ^ n := by
    game_trans [bdAvgHybrid F setup (m n) A n 0, bdAvgHybrid F setup (m n) A n (2 * m n)]
      using [hreal_bound, hmid, hideal_bound]
  exact htri.trans_eq (by ring)

/-- Under `F.DDH setup`, Burmester–Desmedt achieves word-level single-session passive key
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
  negligible using fun n => advantage_bdWordPassive_le_ddh F setup m A n (hm3 n) (hm_lt n)

end WordReduction

/-! ### Typed passive security bridge -/

section TypedBridge

/-- Under `F.DDH setup`, Burmester–Desmedt achieves typed single-session passive key
indistinguishability over `F.Carrier d` for any `PrimeOrderGroupFamily` and any polynomial-time
unary party count `m : ℕ → ℕ` with `3 ≤ m n` and `m n < F.order d` on the setup support
(no `Execute`, `Reveal`, or `Corrupt` oracles). -/
theorem PrimeOrderGroupFamily.DDH.bdTypedPassiveSecure {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDDH : F.DDH setup) {m : ℕ → ℕ}
    (hm : ComputableInPolyTime m encUnary encUnary) (hm3 : ∀ n, 3 ≤ m n)
    (hm_lt : ∀ n, ∀ d ∈ (setup n).support, m n < F.order d) :
    @BDPassiveSecure F setup m (fun n => ⟨by have := hm3 n; omega⟩) := by
  let : ∀ n, NeZero (m n) := fun n => ⟨by have := hm3 n; omega⟩
  intro A hA
  let toWords : BDPassiveInput F → BDWordInput F := fun x =>
    ⟨x.secParam, x.groupParameters,
      x.round1Shares.map (F.encode x.groupParameters),
      x.round2Shares.map (F.encode x.groupParameters),
      F.encode x.groupParameters x.candidateKey⟩
  have hinput : ∀ x : BDPassiveInput F, encBDPassiveInput F x = encBDWordInput F (toWords x) := by
    intro x
    simp only [encBDPassiveInput_apply, encBDWordInput_apply, toWords]
    rw [encList_eq_encList_bits_map ⟨F.encode x.groupParameters,
        F.encode_injective x.groupParameters⟩ x.round1Shares,
      encList_eq_encList_bits_map ⟨F.encode x.groupParameters,
        F.encode_injective x.groupParameters⟩ x.round2Shares]
    rfl
  obtain ⟨W', hW', hWA⟩ := IsPPTOn.exists_bool_factor hinput hA
  let W : BDWordDistinguisher F := fun n d zs xs kW => W' ⟨n, d, zs, xs, kW⟩
  have hword := PrimeOrderGroupFamily.DDH.bdWordPassiveSecure hDDH hm hm3 hm_lt W hW'
  have hbound : ∀ n,
      (bdTypedPassiveRealGame F setup m A n).advantage (bdTypedPassiveIdealGame F setup m A n) ≤
        (m n : ℝ≥0) / 2 ^ n +
        (bdWordPassiveRealGame F setup m W n).advantage (bdWordPassiveIdealGame F setup m W n) +
        ((m n : ℝ≥0) + 1) / 2 ^ n := by
    intro n
    have hmatch : ∀ d (t : List (F.Carrier d) × List (F.Carrier d) × F.Carrier d),
        (W n d (encodeTranscript F d t).1 (encodeTranscript F d t).2.1
          (encodeTranscript F d t).2.2).eval = (A n d t.1 t.2.1 t.2.2).eval := by
      intro d ⟨zs, xs, k⟩
      exact congrArg ProbComp.eval (hWA ⟨n, d, zs, xs, k⟩).symm
    have hreal : (bdWordPassiveRealGame F setup m W n).advantage
        (bdTypedPassiveRealGame F setup m A n) ≤ (m n : ℝ≥0) / 2 ^ n := by
      refine Game.advantage_bind_le_of_support _ _ _ fun d _ => ?_
      simpa only [bdTypedPassiveRealGame, hmatch] using
        advantage_bdWordRealRun_typed_le F (m n) n d fun tw => (W n d tw.1 tw.2.1 tw.2.2).eval
    have hideal : (bdWordPassiveIdealGame F setup m W n).advantage
        (bdTypedPassiveIdealGame F setup m A n) ≤ ((m n : ℝ≥0) + 1) / 2 ^ n := by
      refine Game.advantage_bind_le_of_support _ _ _ fun d _ => ?_
      simpa only [bdTypedPassiveIdealGame, hmatch] using
        advantage_bdWordIdealRun_typed_le F (m n) n d fun tw => (W n d tw.1 tw.2.1 tw.2.2).eval
    game_trans [bdWordPassiveRealGame F setup m W n, bdWordPassiveIdealGame F setup m W n]
      using [hreal, le_rfl, hideal]
  negligible using hbound

end TypedBridge

end Cslib.Crypto.Protocols.BurmesterDesmedt
