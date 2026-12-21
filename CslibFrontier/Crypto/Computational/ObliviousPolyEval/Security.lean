/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ObliviousPolyEval.Scheme
public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
import CslibFrontier.Probability.Product.Split
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.UniformRelabel

/-!
# Computational and Statistical Security of Word-Level Naor–Pinkas OPE

This module proves security for the word-level Naor–Pinkas oblivious polynomial evaluation (OPE)
constructions defined in `CslibFrontier.Crypto.Computational.ObliviousPolyEval.Scheme`, using only
the standard `PrimeOrderGroupFamily.DDH` assumption (zero new hardness assumptions):

1. **Unconditional statistical sender privacy in the scalar 1-out-of-2 batch-OT hybrid model**
   (`closeTo_opeOTHybridReceiverView_sim`, `negligible_advantage_opeOTHybridSenderPrivacy`):
   given any sender polynomial `P` of degree `≤ dP`, any receiver hiding curve `(α, sTail)` of
   degree `≤ k` with `dP * k ≤ dR`, and any chaff/bits of length `pts.length`, the OT-selected
   receiver view `opeOTHybridReceiverView` is within statistical distance `2 * dR / 2 ^ n` of the
   keyless strict-PPT simulator `opeSimEvalView` (depending only on `dR`, `pts`, and `P(α)`),
   bridging directly to `Cslib.Crypto.Protocols.ObliviousPolyEval.evalViewDist_eq_simViewDist`.
2. **Unconditional statistical local `≤ k`-row receiver privacy and full-table boundary**
   (`closeTo_opeChaffTable_restrict_uniform`, `negligible_advantage_opeLocalReceiverPrivacy`,
   `opeChaffTable_full_ne_of_ne`): restricting the receiver's chaff table `opeReceiverPrepare` to
   any subset `I` of at most `k` distinct nonzero coordinates (with `k < pts.length`) gives
   statistical distance at most `(k + I.card) / 2 ^ n` from uniform on `I → ZMod q × ZMod q`
   (independent of `α`), bridging directly to
   `Cslib.Crypto.Protocols.SecretSharing.Shamir.uniformOfFintype_map_restrict_share`. Conversely,
   on `k + 1` or more distinct coordinates, distinct evaluation points
   `α₀ ≠ α₁` induce strictly distinct full chaff-table distributions
   (`opeChaffTable_full_ne_of_ne`).
3. **Plain-model exponent-domain OPE security under `PrimeOrderGroupFamily.DDH`**
   (`closeTo_opeExpReceiverKeys_uniform`, `isPPT_opeExpToDDHDistinguisher`,
   `advantage_opeExpSenderPrivacy_le`, `DDH.opeExpSenderPrivacy`): instantiating the `m` parallel
   1-out-of-2 OTs with ElGamal/DDH-OT over a shared base `u = a • g`:
   * The receiver's `m` Round-2 public keys are within statistical distance `m / 2 ^ n` of `m`
     independent uniform group elements regardless of choice bits (unconditional OT-layer
     choice-bit privacy).
   * Against every uniform strict-PPT semi-honest receiver adversary choosing `(P, α, sTail, pts,
     chaff, bits, recvCoins)` within the degree bounds, the real plain-model ciphertext view is
     computationally indistinguishable from the keyless strict-PPT simulator
     `opeExpSimCiphertexts` (which receives only `F.encode d (P(α) • g)`), reducing directly to
     `PrimeOrderGroupFamily.DDH` via `MultiDDH`'s fixed-`u` rerandomization.

## Mathematical scope and NPR limitation

In Naor–Pinkas OPE (STOC 1999; *SIAM Journal on Computing*, 2006), full `n`-row receiver privacy
for `n ≥ dP * k + 1 > k` (when `dP ≥ 1`) cannot hold information-theoretically (as formalized by
`opeChaffTable_full_ne_of_ne`): hiding `α` across all `n` chaff rows simultaneously relies on the
Noisy Polynomial Interpolation / Reconstruction (NPI/NPR) assumption, which is intentionally not
introduced here as a novel stand-in assumption. Instead, this module proves:
* unconditional statistical `≤ k`-row receiver privacy (`closeTo_opeChaffTable_restrict_uniform`),
* unconditional statistical OT-layer choice-bit privacy (`closeTo_opeExpReceiverKeys_uniform`),
* unconditional OT-hybrid statistical sender privacy (`closeTo_opeOTHybridReceiverView_sim`), and
* plain-model computational sender privacy under `PrimeOrderGroupFamily.DDH`
  (`DDH.opeExpSenderPrivacy`).

These theorems are original standalone computational security formalizations in this library's
`PrimeOrderGroupFamily` framework following Naor–Pinkas (STOC 1999; SICOMP 2006); no proceedings
page or theorem locators are claimed.

## Main definitions

* `Cslib.Crypto.ObliviousPolyEval.opeOTHybridReceiverView`: OT-hybrid receiver evaluation view.
* `Cslib.Crypto.ObliviousPolyEval.OPEExpSenderChoice`,
  `Cslib.Crypto.ObliviousPolyEval.encOPEExpSenderChoice`,
  `Cslib.Crypto.ObliviousPolyEval.OPEExpValid`,
  `Cslib.Crypto.ObliviousPolyEval.OPEExpSenderAdversary`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSenderRealGame`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpSenderIdealGame`,
  `Cslib.Crypto.ObliviousPolyEval.OPEExpSenderPrivacy`: plain-model exponent-domain semi-honest
  sender-privacy game and notion.
* `Cslib.Crypto.ObliviousPolyEval.opeExpToSingleSecretMultiDDH`,
  `Cslib.Crypto.ObliviousPolyEval.opeExpToDDHDistinguisher`: executable PPT reductions to
  `PrimeOrderGroupFamily.DDH`.

## Main results

* `Cslib.Crypto.ObliviousPolyEval.closeTo_opeOTHybridReceiverView_sim`,
  `Cslib.Crypto.ObliviousPolyEval.negligible_advantage_opeOTHybridSenderPrivacy`: unconditional
  statistical OT-hybrid sender privacy.
* `Cslib.Crypto.ObliviousPolyEval.closeTo_opeChaffTable_restrict_uniform`,
  `Cslib.Crypto.ObliviousPolyEval.negligible_advantage_opeLocalReceiverPrivacy`,
  `Cslib.Crypto.ObliviousPolyEval.opeChaffTable_full_ne_of_ne`: unconditional statistical
  `≤ k`-row receiver privacy and full-table non-hiding boundary.
* `Cslib.Crypto.ObliviousPolyEval.closeTo_opeExpReceiverKeys_uniform`: unconditional OT-layer
  choice-bit privacy.
* `Cslib.Crypto.ObliviousPolyEval.isPPT_opeExpToDDHDistinguisher`,
  `Cslib.Crypto.ObliviousPolyEval.advantage_opeExpSenderPrivacy_le`,
  `Cslib.Crypto.ObliviousPolyEval.DDH.opeExpSenderPrivacy`: plain-model computational sender
  privacy under `PrimeOrderGroupFamily.DDH`.
-/

public section

namespace Cslib.Crypto.ObliviousPolyEval

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.SecretSharing
  Cslib.Crypto.Protocols.ObliviousPolyEval Turing.MultiTapeTM Polynomial
open scoped NNReal ENNReal

/-! ### Reusable `sampleExp` i.i.d. statistical-closeness helpers -/

private theorem closeTo_iid_sampleExp (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) (m : ℕ) :
    CloseTo
      ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map fun v (i : Fin m) =>
        (v i : ZMod (F.order d)))
      (PMF.uniformOfFintype (Fin m → ZMod (F.order d)))
      (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  simpa only [PMF.iid_map, PMF.iid_uniformOfFintype, ← ENNReal.coe_natCast, ← ENNReal.coe_mul,
    mul_one_div] using (F.closeTo_uniform_sampleExp n d).symm.iid m

private theorem closeTo_replicate_sampleExp_list {α : Type*} (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ) (f : List ℕ → α) (g : (Fin m → ZMod (F.order d)) → α)
    (hfg : ∀ v : Fin m → ℕ, f (List.ofFn v) = g (fun i => (v i : ZMod (F.order d)))) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map f)
      ((PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map g)
      (((m : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  rw [ProbComp.eval_replicate_iid, PMF.map_comp,
    show f ∘ List.ofFn = g ∘ fun v i => (v i : ZMod (F.order d)) from funext hfg,
    ← PMF.map_comp]
  exact (closeTo_iid_sampleExp F n d m).map g

/-! ### Section 1: Unconditional statistical sender privacy in the scalar OT-hybrid model -/

/-- The OT-hybrid receiver evaluation view: the sender runs `opeSenderRespond` on the receiver's
chaff pairs and ideal 1-out-of-2 batch OT (`opeSelectOT`) delivers only the receiver's chosen
entries. -/
@[expose] noncomputable def opeOTHybridReceiverView (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (dR : ℕ) (pCoeffs : List ℕ) (α : ℕ) (sTail pts chaff : List ℕ)
    (bits : List Bool) : ProbComp (List ℕ) := do
  let pairs := opeBuildChaffPairs (F.order d) α sTail pts chaff bits
  let evalPairs ← opeSenderRespond F n d dR pCoeffs pts pairs
  return opeSelectOT bits evalPairs

private theorem opePolyOfList_cons_ofFn (q : ℕ) [Fact q.Prime] (a : ℕ) {m : ℕ} (v : Fin m → ℕ) :
    opePolyOfList q (a :: List.ofFn v) =
      Shamir.Polynomial.sharingPolynomial (a : ZMod q)
        (Shamir.Polynomial.tailPolynomial m fun i => (v i : ZMod q)) := by
  have h (l : List ℕ) (hl : l.length = m) (hv : ∀ i : Fin m, l[i.val]'(hl.symm ▸ i.isLt) = v i) :
      Shamir.Polynomial.tailPolynomial l.length (fun i => (l[i] : ZMod q)) =
        Shamir.Polynomial.tailPolynomial m fun i => (v i : ZMod q) := by
    subst hl
    congr 1
    exact funext fun i => congrArg Nat.cast (hv i)
  rw [opePolyOfList_cons_eq_sharingPolynomial, h (List.ofFn v) List.length_ofFn (fun i => by simp)]

/-- **Unconditional statistical OT-hybrid sender privacy:** for any polynomial `pCoeffs` of degree
`≤ dP`, any receiver hiding curve `(α, sTail)` of degree `≤ k` with `dP * k ≤ dR`, and any
chaff/bits of length at least `pts.length`, `opeOTHybridReceiverView` is within statistical distance
`2 * dR / 2 ^ n` of the keyless strict-PPT simulator `opeSimEvalView`. -/
theorem closeTo_opeOTHybridReceiverView_sim (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR α : ℕ} {pCoeffs sTail pts chaff : List ℕ} {bits : List Bool}
    (hP : pCoeffs.length ≤ dP + 1) (hS : sTail.length ≤ k) (hdeg : dP * k ≤ dR)
    (hchaff : pts.length ≤ chaff.length) (hbits : pts.length ≤ bits.length) :
    CloseTo
      (ProbComp.eval (opeOTHybridReceiverView F n d dR pCoeffs α sTail pts chaff bits))
      (ProbComp.eval (opeSimEvalView F n d dR pts (opePolyEvalNat (F.order d) pCoeffs α)))
      ((((2 * dR : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let q := F.order d
  let P := opePolyOfList q pCoeffs
  let S := opePolyOfList q (α :: sTail)
  have hcomp : (P.comp S).degree < (dR + 1 : ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le
      (Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul
        ((natDegree_opePolyOfList_le q pCoeffs).trans (by omega))
        ((natDegree_opePolyOfList_le q (α :: sTail)).trans (by simp; omega))).trans hdeg))))
  have hS0 : S.eval 0 = (α : ZMod q) := by simp [S, opePolyOfList]
  game_trans [(simViewDist dR (fun i : Fin pts.length => (pts[i] : ZMod q))
    (P.eval (α : ZMod q))).map fun f => List.ofFn fun i => (f i).val]
  · rw [← hS0, ← evalViewDist_eq_simViewDist _ hcomp, evalViewDist_eq_map_evalPoint, PMF.map_comp]
    simp only [opeOTHybridReceiverView, opeSenderRespond, pmf_norm]
    refine closeTo_replicate_sampleExp_list F n d dR _ _ fun v => ?_
    rw [opeSelectOT_senderEvalPairs_chaffPairs _ _ _ _ _ _ _ _ hchaff hbits]
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [← ZMod.val_natCast_of_lt (a := opeEvalPointNat _ _ _ _ _)
        (Nat.mod_lt _ (F.prime_order d).pos),
      opeEvalPointNat_cast_eq, opePolyEvalNat_cast_eq, opePolyOfList_cons_ofFn]
    simp only [Shamir.Polynomial.sharingPolynomial, Nat.cast_zero, map_zero, zero_add, P, S, q]
    rfl
  · apply CloseTo.symm
    rw [simViewDist, simCurveDist, PMF.map_comp, PMF.map_comp]
    simp only [opeSimEvalView, pmf_norm]
    refine closeTo_replicate_sampleExp_list F n d dR _ _ fun v => ?_
    refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    rw [← ZMod.val_natCast_of_lt (opePolyEvalNat_lt (F.prime_order d).pos _ _),
      opePolyEvalNat_cast_eq, opePolyOfList_cons_ofFn]
    simp only [opePolyEvalNat_cast_eq, P, q]
    rfl
  · simp only [← ENNReal.coe_add, ← add_div, two_mul, Nat.cast_add, le_rfl]

/-- **Asymptotic unconditional OT-hybrid sender privacy:** for any setup law, any polynomially
bounded degree schedule `dR`, any family of valid inputs, and any (possibly unbounded)
distinguisher `D`, distinguishing `opeOTHybridReceiverView` from `opeSimEvalView` has negligible
advantage. -/
theorem negligible_advantage_opeOTHybridSenderPrivacy (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR : ℕ → ℕ)
    (hdR : ∃ c e, ∀ n, dR n ≤ c * (n + 1) ^ e)
    (hdeg : ∀ n, dP n * k n ≤ dR n)
    (pCoeffs sTail pts chaff : ℕ → F.Desc → List ℕ) (α : ℕ → F.Desc → ℕ)
    (bits : ℕ → F.Desc → List Bool)
    (hP : ∀ n d, (pCoeffs n d).length ≤ dP n + 1)
    (hS : ∀ n d, (sTail n d).length ≤ k n)
    (hchaff : ∀ n d, (pts n d).length ≤ (chaff n d).length)
    (hbits : ∀ n d, (pts n d).length ≤ (bits n d).length)
    (D : ℕ → (d : F.Desc) → List ℕ → Game) :
    Negligible fun n => Game.advantage
      ((setup n).bind fun d =>
        (ProbComp.eval (opeOTHybridReceiverView F n d (dR n) (pCoeffs n d) (α n d) (sTail n d)
          (pts n d) (chaff n d) (bits n d))).bind (D n d))
      ((setup n).bind fun d =>
        (ProbComp.eval (opeSimEvalView F n d (dR n) (pts n d)
          (opePolyEvalNat (F.order d) (pCoeffs n d) (α n d)))).bind (D n d)) := by
  obtain ⟨c, e, hc⟩ := hdR
  negligible using fun n => by
    have hle : (((2 * dR n : ℕ) : ℝ≥0) / 2 ^ n) ≤ (2 * c : ℝ≥0) * ((n + 1 : ℝ≥0) ^ e) / 2 ^ n := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
      gcongr
      exact_mod_cast hc n
    exact (Game.advantage_bind_le_nnreal (setup n) _ _ fun d =>
      ENNReal.coe_le_coe.mp (Game.coe_advantage_bind_le_of_closeTo
        (closeTo_opeOTHybridReceiverView_sim F n d (hP n d) (hS n d) (hdeg n)
          (hchaff n d) (hbits n d)) (D n d))).trans hle

/-! ### Section 2: Unconditional statistical local `≤ k`-row receiver privacy and boundary -/

/-- Projecting `OracleComp.replicate m (F.sampleExp n d)` modulo `F.order d` onto any index subset
`I : Finset (Fin m)` is within statistical distance `I.card / 2 ^ n` of exact uniform on
`I → ZMod (F.order d)`. -/
theorem closeTo_project_replicate_sampleExp (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) {m : ℕ} (I : Finset (Fin m)) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun l (i : I) =>
        (l.getD i.val.val 0 : ZMod (F.order d)))
      (PMF.uniformOfFintype (I → ZMod (F.order d)))
      (((I.card : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  classical
  let e : Fin I.card ≃ I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  have hunif : PMF.uniformOfFintype (I → ZMod (F.order d)) =
      (PMF.uniformOfFintype (Fin I.card → ZMod (F.order d))).map (· ∘ e.symm) := by
    relabel_uniform (Equiv.arrowCongr e (Equiv.refl (ZMod (F.order d))))
  rw [hunif]
  convert (closeTo_iid_sampleExp F n d I.card).map (· ∘ e.symm) using 1
  let μ := (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))
  rw [ProbComp.eval_replicate_iid, PMF.map_comp,
    show ((fun (l : List ℕ) (i : I) => (l.getD i.val.val 0 : ZMod (F.order d))) ∘ List.ofFn) =
      (fun (f : Fin m → ZMod (F.order d)) (i : I) => f i.val) ∘
        (fun (v : Fin m → ℕ) (j : Fin m) => (v j : ZMod (F.order d))) from
      funext fun _ => funext fun _ => by simp,
    ← PMF.map_comp, ← PMF.iid_map, PMF.iid_eq_pi, ← PMF.iid_map, PMF.iid_eq_pi,
    ← PMF.pi_map_comp_subtypeEquiv (· ∈ I) (fun _ : Fin m => μ) e, PMF.map_comp]
  congr 1
  funext f i
  simp

/-- Decomposition of the restricted `I`-coordinate view of `opeReceiverPrepare` into independent
secret-polynomial sampling, chaff sampling, and swap-bit sampling. -/
theorem opeChaffTable_restrict_eq_bind (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {k α : ℕ} {pts : List ℕ} (I : Finset (Fin pts.length)) :
    let q := F.order d
    let combine (v u : I → ZMod q) (bits : List Bool) : I → ZMod q × ZMod q :=
      fun i => if bits.getD i.val.val false then (u i, v i) else (v i, u i)
    ((ProbComp.eval (opeReceiverPrepare F n d k α pts)).map fun res (i : I) =>
      let p := res.2.getD i.val.val (0, 0); ((p.1 : ZMod q), (p.2 : ZMod q))) =
    ((ProbComp.eval (OracleComp.replicate k (F.sampleExp n d))).map fun sTail (i : I) =>
      (opePolyOfList q (α :: sTail)).eval (pts[i.val] : ZMod q)).bind fun v =>
      ((ProbComp.eval (OracleComp.replicate pts.length (F.sampleExp n d))).map fun chaff (i : I) =>
        (chaff.getD i.val.val 0 : ZMod q)).bind fun u =>
        (ProbComp.eval (BitString.sampleList pts.length)).map (combine v u) := by
  dsimp only
  simp only [opeReceiverPrepare, pmf_norm, ProbComp.eval_replicate_iid, BitString.eval_sampleList,
    BitString.uniformList]
  peel_binds sTail chaff bits
  refine congrArg PMF.pure (funext fun i => ?_)
  have hi : i.val.val < (opeBuildChaffPairs (F.order d) α (List.ofFn sTail) pts
      (List.ofFn chaff) (List.ofFn bits)).length := by simp [opeBuildChaffPairs]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte,
    Option.getD_some, opeBuildChaffPairs, List.getElem_map, List.getElem_zip, List.getElem_ofFn]
  cases bits i.val <;> simp [opePolyEvalNat_cast_eq, ZMod.natCast_mod]

/-- **Unconditional statistical local `≤ k`-row receiver privacy:** restricting the receiver's
chaff table `opeReceiverPrepare` to any subset `I` of at most `k` distinct nonzero evaluation
coordinates (with `k < pts.length`) yields statistical distance at most `(k + I.card) / 2 ^ n` from
exact uniform on `I → ZMod (F.order d) × ZMod (F.order d)`, completely independent of `α`. -/
theorem closeTo_opeChaffTable_restrict_uniform (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {k α : ℕ} {pts : List ℕ} (hklt : k < pts.length)
    (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hnonzero : ∀ x ∈ pts, (x : ZMod (F.order d)) ≠ 0)
    (I : Finset (Fin pts.length)) (hI : I.card ≤ k) :
    CloseTo
      ((ProbComp.eval (opeReceiverPrepare F n d k α pts)).map fun res (i : I) =>
        let p := res.2.getD i.val.val (0, 0)
        ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d))))
      (PMF.uniformOfFintype (I → ZMod (F.order d) × ZMod (F.order d)))
      ((((k + I.card : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let q := F.order d
  let params : Shamir.Params (ZMod q) (Fin pts.length) :=
    { threshold := k
      threshold_lt_card := by simpa using hklt
      point := fun i => (pts[i] : ZMod q)
      point_nonzero := fun i => hnonzero pts[i] (List.getElem_mem i.isLt)
      point_injective := fun i j hij => Fin.ext (Fin.mk.inj
        (List.nodup_iff_injective_getElem.mp hpts (a₁ := ⟨i.val, by simp⟩) (a₂ := ⟨j.val, by simp⟩)
          (by simpa using hij))) }
  let combine (v u : I → ZMod q) (bits : List Bool) : I → ZMod q × ZMod q :=
    fun i => if bits.getD i.val.val false then (u i, v i) else (v i, u i)
  have hideal : ((PMF.uniformOfFintype (I → ZMod q)).bind fun v =>
      (PMF.uniformOfFintype (I → ZMod q)).bind fun u =>
        (ProbComp.eval (BitString.sampleList pts.length)).map (combine v u)) =
      PMF.uniformOfFintype (I → ZMod q × ZMod q) := by
    rw [← PMF.bind_const (ProbComp.eval (BitString.sampleList pts.length))
      (PMF.uniformOfFintype (I → ZMod q × ZMod q))]
    pmf_swap with bits
    let e : (I → ZMod q) × (I → ZMod q) ≃ (I → ZMod q × ZMod q) :=
      (Equiv.arrowProdEquivProdArrow I (fun _ => ZMod q) (fun _ => ZMod q)).symm.trans
        (Equiv.piCongrRight fun i =>
          if bits.getD i.val.val false then Equiv.prodComm _ _ else Equiv.refl _)
    relabel_uniform e
    refine congrArg PMF.pure (funext fun i => ?_)
    simp only [combine, e, Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply]
    split_ifs <;> rfl
  rw [opeChaffTable_restrict_eq_bind F n d I, ← hideal]
  game_trans [(PMF.uniformOfFintype (I → ZMod q)).bind fun v =>
    ((ProbComp.eval (OracleComp.replicate pts.length (F.sampleExp n d))).map fun chaff (i : I) =>
      (chaff.getD i.val.val 0 : ZMod q)).bind fun u =>
      (ProbComp.eval (BitString.sampleList pts.length)).map (combine v u)]
  · have h1 := closeTo_replicate_sampleExp_list F n d k
      (fun sTail (i : I) => (opePolyOfList q (α :: sTail)).eval (pts[i.val] : ZMod q))
      (fun c (i : I) => Shamir.share params c (α : ZMod q) i.val) fun v => funext fun i => by
        simp only [opePolyOfList_cons_ofFn, Shamir.share]
        rfl
    rw [Shamir.uniformOfFintype_map_restrict_share params I hI (α : ZMod q)] at h1
    exact h1.bind_left _
  · peel_binds v
    exact (closeTo_project_replicate_sampleExp F n d I).bind_left _
  · simp only [← ENNReal.coe_add, ← add_div, Nat.cast_add, le_rfl]

/-- **Asymptotic unconditional local `≤ k`-row receiver privacy:** for any polynomially bounded
curve-degree schedule `k`, any two secret inputs `α₀, α₁`, and any unbounded distinguisher seeing
at most `k n` distinct nonzero rows of the chaff table, the distinguishing advantage is
negligible. -/
theorem negligible_advantage_opeLocalReceiverPrivacy (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ) (hk : ∃ c e, ∀ n, k n ≤ c * (n + 1) ^ e)
    (pts : ℕ → F.Desc → List ℕ) (α₀ α₁ : ℕ → F.Desc → ℕ)
    (hklt : ∀ n d, k n < (pts n d).length)
    (hpts : ∀ n d, ((pts n d).map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hnonzero : ∀ n d, ∀ x ∈ pts n d, (x : ZMod (F.order d)) ≠ 0)
    (I : ∀ n d, Finset (Fin (pts n d).length)) (hI : ∀ n d, (I n d).card ≤ k n)
    (D : ∀ n d, (I n d → ZMod (F.order d) × ZMod (F.order d)) → Game) :
    Negligible fun n => Game.advantage
      ((setup n).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare F n d (k n) (α₀ n d) (pts n d))).map
          fun res (i : I n d) =>
            let p := res.2.getD i.val.val (0, 0)
            ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d)))).bind (D n d))
      ((setup n).bind fun d =>
        ((ProbComp.eval (opeReceiverPrepare F n d (k n) (α₁ n d) (pts n d))).map
          fun res (i : I n d) =>
            let p := res.2.getD i.val.val (0, 0)
            ((p.1 : ZMod (F.order d)), (p.2 : ZMod (F.order d)))).bind (D n d)) := by
  obtain ⟨c, e, hkc⟩ := hk
  negligible using fun n => by
    refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
    have htri := Game.coe_advantage_bind_le_of_closeTo
      ((closeTo_opeChaffTable_restrict_uniform F n d (hklt n d) (hpts n d) (hnonzero n d)
        (I n d) (hI n d) (α := α₀ n d)).trans
       (closeTo_opeChaffTable_restrict_uniform F n d (hklt n d) (hpts n d) (hnonzero n d)
        (I n d) (hI n d) (α := α₁ n d)).symm) (D n d)
    rw [← ENNReal.coe_add] at htri
    have hle : (((k n + (I n d).card : ℕ) : ℝ≥0) / 2 ^ n +
        ((k n + (I n d).card : ℕ) : ℝ≥0) / 2 ^ n) ≤
        (4 * c : ℝ≥0) * ((n + 1 : ℝ≥0) ^ e) / 2 ^ n := by
      rw [← add_div, mul_assoc]
      gcongr
      have hIn := hI n d
      have hkn := hkc n
      exact_mod_cast
        (by omega : (k n + (I n d).card) + (k n + (I n d).card) ≤ 4 * (c * (n + 1) ^ e))
    exact (ENNReal.coe_le_coe.mp htri).trans hle

/-- **Sharp full-table non-hiding boundary:** on `k + 1` or more distinct evaluation coordinates
modulo prime `F.order d`, any two secrets `α₀, α₁` with `(α₀ : ZMod (F.order d)) ≠ α₁` induce
strictly distinct full chaff-table distributions (explaining why full `n`-row receiver privacy for
`n ≥ dP * k + 1 > k` requires Noisy Polynomial Interpolation / NPR rather than
information-theoretic hiding). -/
theorem opeChaffTable_full_ne_of_ne (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {k α₀ α₁ : ℕ} {pts : List ℕ}
    (hpts : (pts.map (Nat.cast : ℕ → ZMod (F.order d))).Nodup)
    (hcard : k + 1 ≤ pts.length)
    (hne : (α₀ : ZMod (F.order d)) ≠ (α₁ : ZMod (F.order d))) :
    (ProbComp.eval (opeReceiverPrepare F n d k α₀ pts)).map Prod.snd ≠
      (ProbComp.eval (opeReceiverPrepare F n d k α₁ pts)).map Prod.snd := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  let q := F.order d
  have hconst_mem : List.replicate pts.length (α₁ % q, α₁ % q) ∈
      ((ProbComp.eval (opeReceiverPrepare F n d k α₁ pts)).map Prod.snd).support := by
    have hpoly : opePolyOfList q (α₁ :: List.replicate k 0) = Polynomial.C (α₁ : ZMod q) := by
      ext m
      cases m <;> simp [opePolyOfList_coeff]
    simp only [opeReceiverPrepare, pmf_norm, ProbComp.eval_replicate_iid, BitString.eval_sampleList,
      BitString.uniformList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
      PMF.mem_support_iid_iff]
    refine ⟨fun _ => 0, fun _ => F.mem_support_sampleExp_of_lt n d (F.prime_order d).pos,
      fun _ => α₁ % q, fun _ => F.mem_support_sampleExp_of_lt n d
        (Nat.mod_lt α₁ (F.prime_order d).pos),
      fun _ => false, PMF.mem_support_uniformOfFintype _,
      List.ext_getElem (by simp [opeBuildChaffPairs]) fun i hi₁ _ => ?_⟩
    have hi : i < pts.length := by simpa using hi₁
    have hev : opePolyEvalNat (F.order d) (α₁ :: List.replicate k 0) pts[i] = α₁ % q := by
      rw [← ZMod.val_natCast_of_lt (opePolyEvalNat_lt (F.prime_order d).pos _ _),
        ← ZMod.val_natCast_of_lt (Nat.mod_lt α₁ (F.prime_order d).pos),
        opePolyEvalNat_cast_eq, hpoly, Polynomial.eval_C, ZMod.natCast_mod]
    simp [opeBuildChaffPairs, List.ofFn_const, hev, q]
  intro heq
  rw [← heq] at hconst_mem
  simp only [opeReceiverPrepare, pmf_norm, ProbComp.eval_replicate_iid, BitString.eval_sampleList,
    BitString.uniformList, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hconst_mem
  obtain ⟨sTail, _, chaff, _, bits', _, htbl⟩ := hconst_mem
  have hS₀eq : opePolyOfList q (α₀ :: List.ofFn sTail) = Polynomial.C (α₁ : ZMod q) := by
    refine Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq
      (pts.map (Nat.cast : ℕ → ZMod q)).toFinset ?_ fun x hx => ?_
    · rw [List.toFinset_card_of_nodup hpts, List.length_map]
      exact (Polynomial.degree_sub_le _ _).trans_lt (max_lt
        (Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
          ((natDegree_opePolyOfList_le q _).trans_lt (by simp; omega))))
        (Polynomial.degree_C_le.trans_lt (WithBot.coe_lt_coe.mpr (by omega : 0 < pts.length))))
    · obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpt
      have hrow := congrArg (·[i]?) htbl.symm
      simp only [opeBuildChaffPairs, List.getElem?_eq_getElem, List.length_map, List.length_zip,
        List.length_ofFn, min_self, hi, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
        List.length_replicate, List.getElem_replicate, Option.some.injEq] at hrow
      have hreal : opePolyEvalNat q (α₀ :: List.ofFn sTail) pts[i] = α₁ % q := by
        cases hbi : bits' ⟨i, hi⟩ <;> simp_all [q]
      rw [Polynomial.eval_C, ← opePolyEvalNat_cast_eq, hreal, ZMod.natCast_mod]
  exact hne (by simpa [opePolyOfList] using congrArg (fun p => p.eval 0) hS₀eq)

/-! ### Section 3: Plain-model exponent-domain OPE security under `PrimeOrderGroupFamily.DDH` -/

/-- **Unconditional statistical OT-layer choice-bit privacy:** for any sender Round-1 base `u` and
any choice bits `bits` of length `m`, the receiver's `m` Round-2 branch-0 public keys
`opeExpReceiverKeys` (with `recvCoins ← replicate m (F.sampleExp n d)`) are within statistical
distance `m / 2 ^ n` of `m` independent uniform encoded group elements — completely independent of
`bits`. -/
theorem closeTo_opeExpReceiverKeys_uniform (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (u : F.Carrier d) (bits : List Bool) :
    CloseTo
      ((ProbComp.eval (OracleComp.replicate bits.length (F.sampleExp n d))).map
        (opeExpReceiverKeys F d (F.encode d u) bits))
      ((PMF.uniformOfFintype (Fin bits.length → ZMod (F.order d))).map fun r =>
        List.ofFn fun i => F.encode d (r i • F.generator d))
      (((bits.length : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨a, ha⟩ := F.smul_generator_surjective d u
  let e : (Fin bits.length → ZMod (F.order d)) ≃ (Fin bits.length → ZMod (F.order d)) :=
    Equiv.piCongrRight fun i =>
      if bits[i] then Equiv.subLeft a else Equiv.refl (ZMod (F.order d))
  have hunif : (PMF.uniformOfFintype (Fin bits.length → ZMod (F.order d))).map
      (fun r => List.ofFn fun i => F.encode d (r i • F.generator d)) =
      (PMF.uniformOfFintype (Fin bits.length → ZMod (F.order d))).map
        (fun r => List.ofFn fun i => F.encode d ((e r i) • F.generator d)) := by
    relabel_uniform ← e
  rw [hunif]
  refine closeTo_replicate_sampleExp_list F n d bits.length _ _ fun v => ?_
  refine List.ext_getElem (by simp [opeExpReceiverKeys]) fun i hi₁ _ => ?_
  have hi : i < bits.length := by simpa [opeExpReceiverKeys] using hi₁
  simp only [opeExpReceiverKeys, List.getElem_map, List.getElem_zip, List.getElem_ofFn,
    F.smul_encode, e, Equiv.piCongrRight_apply, Pi.map_apply]
  cases bits[i] <;> simp [← ha, F.wordSub_encode, sub_smul]

/-- Semi-honest environment choice record for plain-model exponent-domain OPE sender privacy. -/
structure OPEExpSenderChoice where
  /-- Sender polynomial coefficients `[p₀, …, p_{dP}]`. -/
  pCoeffs : List ℕ
  /-- Receiver secret evaluation point `α`. -/
  secret : ℕ
  /-- Receiver hiding curve tail coefficients `sTail`. -/
  sTail : List ℕ
  /-- Public evaluation x-coordinates `pts`. -/
  pts : List ℕ
  /-- Receiver chaff values `chaff`. -/
  chaff : List ℕ
  /-- Receiver choice bits `bits`. -/
  bits : List Bool
  /-- Receiver OT secret exponents `recvCoins`. -/
  recvCoins : List ℕ
  /-- Auxiliary distinguisher state passed from `choose` to `guess`. -/
  state : List Bool

/-- Canonical encoding for `OPEExpSenderChoice`. -/
enc_structure encOPEExpSenderChoice : OPEExpSenderChoice where
  pCoeffs : (encList encNat),
  secret : encNat,
  sTail : (encList encNat),
  pts : (encList encNat),
  chaff : (encList encNat),
  bits : (encList encBool),
  recvCoins : (encList encNat),
  state : encBits

/-- Decidable validity predicate on `OPEExpSenderChoice`: degree bounds `pCoeffs.length ≤ dP + 1`,
`sTail.length ≤ k`, and row-count agreement `pts.length = chaff.length = bits.length =
recvCoins.length = m`. -/
@[expose] def OPEExpValid (dP k m : ℕ) (ch : OPEExpSenderChoice) : Bool :=
  decide (ch.pCoeffs.length ≤ dP + 1) &&
  decide (ch.sTail.length ≤ k) &&
  decide (ch.pts.length = m) &&
  decide (ch.chaff.length = m) &&
  decide (ch.bits.length = m) &&
  decide (ch.recvCoins.length = m)

/-- Input record for the second stage (`guess`) of an `OPEExpSenderAdversary`. -/
structure OPEExpSenderGuessIn (F : PrimeOrderGroupFamily) where
  /-- Security parameter (encoded in unary). -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Distinguisher state saved from `choose`. -/
  state : List Bool
  /-- Sender's Round-1 base `u = a • g`. -/
  senderKey : List Bool
  /-- Sender's Round-3 branch ciphertext pairs. -/
  ctPairs : List OPEExpOTPair

/-- Canonical encoding for `OPEExpSenderGuessIn`. -/
enc_structure encOPEExpSenderGuessIn (F : PrimeOrderGroupFamily) : OPEExpSenderGuessIn F where
  secParam : encUnary,
  desc : F.encDesc,
  state : encBits,
  senderKey : encBits,
  ctPairs : (encList encOPEExpOTPair)

/-- Two-stage semi-honest receiver adversary for plain-model exponent-domain OPE sender privacy. -/
structure OPEExpSenderAdversary (F : PrimeOrderGroupFamily) where
  /-- Stage 1: given `(1^n, d)`, choose all protocol inputs, receiver coins, and state. -/
  choose : ℕ → F.Desc → ProbComp OPEExpSenderChoice
  /-- Stage 2: given `(1^n, d, state, uWord, ctPairs)`, output a distinguishing bit. -/
  guess : ℕ → F.Desc → List Bool → List Bool → List OPEExpOTPair → ProbComp Bool

/-- Uniform strict-PPT predicate for `OPEExpSenderAdversary`. -/
def OPEExpSenderAdversary.IsPPT {F : PrimeOrderGroupFamily} (A : OPEExpSenderAdversary F) : Prop :=
  IsPPTOn (encProd encUnary F.encDesc) encOPEExpSenderChoice (fun p => A.choose p.1 p.2) ∧
  IsPPTOn (encOPEExpSenderGuessIn F) encBool
    (fun x => A.guess x.secParam x.desc x.state x.senderKey x.ctPairs)

/-- Characterization of `OPEExpSenderAdversary.IsPPT` in terms of `IsPPTOn`. -/
@[simp] theorem OPEExpSenderAdversary.isPPT_iff {F : PrimeOrderGroupFamily}
    (A : OPEExpSenderAdversary F) :
    A.IsPPT ↔
      IsPPTOn (encProd encUnary F.encDesc) encOPEExpSenderChoice (fun p => A.choose p.1 p.2) ∧
      IsPPTOn (encOPEExpSenderGuessIn F) encBool
        (fun x => A.guess x.secParam x.desc x.state x.senderKey x.ctPairs) :=
  Iff.rfl

/-- Real game of plain-model exponent-domain OPE sender privacy. -/
@[expose] noncomputable def opeExpSenderRealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR m : ℕ → ℕ) (A : OPEExpSenderAdversary F) (n : ℕ) : Game := do
  let d ← setup n
  let ch ← ProbComp.eval (A.choose n d)
  if OPEExpValid (dP n) (k n) (m n) ch then
    let a ← ProbComp.eval (F.sampleExp n d)
    let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
    let pairs := opeBuildChaffPairs (F.order d) ch.secret ch.sTail ch.pts ch.chaff ch.bits
    let pk0s := opeExpReceiverKeys F d uWord ch.bits ch.recvCoins
    let ctPairs ← ProbComp.eval (opeExpSenderReply F n d (dR n) ch.pCoeffs ch.pts pairs uWord pk0s)
    ProbComp.eval (A.guess n d ch.state uWord ctPairs)
  else PMF.pure false

/-- Ideal game of plain-model exponent-domain OPE sender privacy: replaces `opeExpSenderReply`
with the keyless simulator `opeExpSimCiphertexts` taking only `F.encode d (P(α) • g)`. -/
@[expose] noncomputable def opeExpSenderIdealGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR m : ℕ → ℕ) (A : OPEExpSenderAdversary F) (n : ℕ) : Game := do
  let d ← setup n
  let ch ← ProbComp.eval (A.choose n d)
  if OPEExpValid (dP n) (k n) (m n) ch then
    let a ← ProbComp.eval (F.sampleExp n d)
    let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
    let targetElem :=
      F.encode d ((opePolyEvalNat (F.order d) ch.pCoeffs ch.secret : ZMod (F.order d)) •
        F.generator d)
    let ctPairs ← ProbComp.eval
      (opeExpSimCiphertexts F n d (dR n) ch.pts targetElem ch.bits ch.recvCoins)
    ProbComp.eval (A.guess n d ch.state uWord ctPairs)
  else PMF.pure false

/-- Plain-model computational semi-honest sender privacy of exponent-domain Naor–Pinkas OPE:
every uniform strict-PPT `OPEExpSenderAdversary` has negligible advantage between
`opeExpSenderRealGame` and `opeExpSenderIdealGame`. -/
@[expose] def OPEExpSenderPrivacy (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (dP k dR m : ℕ → ℕ) : Prop :=
  Game.Indistinguishable (opeExpSenderRealGame F setup dP k dR m)
    (opeExpSenderIdealGame F setup dP k dR m) OPEExpSenderAdversary.IsPPT

/-- Embed `m` word-encoded DDH pairs into plain-model OT ciphertext pairs by encrypting the chosen
branch honestly under `rᵢ • g` and shifting the unchosen branch ciphertext using `(vᵢ, wᵢ)`. -/
def opeExpEmbedDDHPairs (F : PrimeOrderGroupFamily) (d : F.Desc)
    (ch : OPEExpSenderChoice) (rTail tChosen : List ℕ)
    (ddhWords : List (List Bool × List Bool)) : List OPEExpOTPair :=
  let gW := F.encode d (F.generator d)
  let pairs := opeBuildChaffPairs (F.order d) ch.secret ch.sTail ch.pts ch.chaff ch.bits
  let evalPairs := opeSenderEvalPairs (F.order d) ch.pCoeffs rTail ch.pts pairs
  ((evalPairs.zip (ch.bits.zip ch.recvCoins)).zip (tChosen.zip ddhWords)).map
    fun (((q0, q1), (b, r)), (tC, (vW, wW))) =>
      let ctC := opeExpEncryptBranch F d (F.smul (d, r, gW)) (if b then q1 else q0) tC
      let ctU : OPEExpOTCiphertext :=
        ⟨vW, F.add (d, F.smul (d, if b then q0 else q1, gW), F.wordSub d wW (F.smul (d, r, vW)))⟩
      if b then ⟨ctU, ctC⟩ else ⟨ctC, ctU⟩

/-- Reduction from plain-model exponent-domain OPE sender privacy to single-secret Multi-DDH (I):
given `(u, [(v₀, w₀), …, (v_{m-1}, w_{m-1})])`, encrypts each chosen branch honestly and embeds
`(vᵢ, wᵢ - rᵢ • vᵢ)` as the ElGamal pad on each unchosen branch. -/
@[expose] noncomputable def opeExpToSingleSecretMultiDDH (F : PrimeOrderGroupFamily)
    (dP k dR m : ℕ → ℕ) (A : OPEExpSenderAdversary F) : F.SingleSecretMultiDDHDistinguisher :=
  fun n d u ddhPairs => do
    let ch ← A.choose n d
    if OPEExpValid (dP n) (k n) (m n) ch then
      let rTail ← OracleComp.replicate (dR n) (F.sampleExp n d)
      let tChosen ← OracleComp.replicate (m n) (F.sampleExp n d)
      let ddhWords := ddhPairs.map fun p => (F.encode d p.1, F.encode d p.2)
      let ctPairs := opeExpEmbedDDHPairs F d ch rTail tChosen ddhWords
      A.guess n d ch.state (F.encode d u) ctPairs
    else pure false

/-- Direct executable PPT reduction from plain-model exponent-domain OPE sender privacy to
`PrimeOrderGroupFamily.DDH`, obtained by composing `opeExpToSingleSecretMultiDDH` with
`PrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher`. -/
@[expose] noncomputable def opeExpToDDHDistinguisher (F : PrimeOrderGroupFamily)
    (dP k dR m : ℕ → ℕ) (A : OPEExpSenderAdversary F) : F.DDHDistinguisher :=
  F.singleSecretMultiDDHToDDHDistinguisher m (opeExpToSingleSecretMultiDDH F dP k dR m A)

attribute [local fun_prop]
  Cslib.Crypto.PrimeOrderGroupFamily.encSingleSecretMultiDDHInput_secParam_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encSingleSecretMultiDDHInput_groupParameters_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encSingleSecretMultiDDHInput_leftPublic_polyTime
  Cslib.Crypto.PrimeOrderGroupFamily.encSingleSecretMultiDDHInput_pairs_polyTime

/-- `OPEExpValid` is computable in polynomial time whenever the degree and row-count schedules
are computable in unary polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeExpValid {dP k m : ℕ → ℕ}
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary) {α : Type} {enc : α ↪ List Bool}
    {n : α → ℕ} {ch : α → OPEExpSenderChoice}
    (hn : ComputableInPolyTime n enc encUnary)
    (hch : ComputableInPolyTime ch enc encOPEExpSenderChoice) :
    ComputableInPolyTime (fun a => OPEExpValid (dP (n a)) (k (n a)) (m (n a)) (ch a)) enc
      encBool := by
  have hbits : ComputableInPolyTime (fun a => (ch a).bits) enc encBits :=
    ComputableInPolyTime.listToBits.comp (by realize_ppt)
  realize_ppt [OPEExpValid]

/-- `opeExpEmbedDDHPairs` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_opeExpEmbedDDHPairs {F : PrimeOrderGroupFamily} {α : Type}
    {enc : α ↪ List Bool} {d : α → F.Desc} {ch : α → OPEExpSenderChoice}
    {rTail tChosen : α → List ℕ} {ddhWords : α → List (List Bool × List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hch : ComputableInPolyTime ch enc encOPEExpSenderChoice)
    (hr : ComputableInPolyTime rTail enc (encList encNat))
    (ht : ComputableInPolyTime tChosen enc (encList encNat))
    (hw : ComputableInPolyTime ddhWords enc (encList (encProd encBits encBits))) :
    ComputableInPolyTime
      (fun a => opeExpEmbedDDHPairs F (d a) (ch a) (rTail a) (tChosen a) (ddhWords a))
      enc (encList encOPEExpOTPair) := by
  realize_ppt [opeExpEmbedDDHPairs, opeExpEncryptBranch]

/-- `opeExpToSingleSecretMultiDDH` is uniform strict PPT whenever the parameter schedules are
computable in polynomial time (in unary) and `A.IsPPT`. -/
theorem isPPT_opeExpToSingleSecretMultiDDH (F : PrimeOrderGroupFamily) {dP k dR m : ℕ → ℕ}
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    {A : OPEExpSenderAdversary F} (hA : A.IsPPT) :
    (opeExpToSingleSecretMultiDDH F dP k dR m A).IsPPT := by
  obtain ⟨hchoose, hguess⟩ := hA
  have hguess' : IsPPTOn
      (encProd encUnary (encProd F.encDesc
        (encProd encBits (encProd encBits (encList encOPEExpOTPair)))))
      encBool (fun p => A.guess p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) :=
    hguess.preprocess
      (prepare := fun p : ℕ × F.Desc × List Bool × List Bool × List OPEExpOTPair =>
        ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩)
      (by realize_ppt)
  have hddh : ComputableInPolyTime
      (fun x : F.SingleSecretMultiDDHInput =>
        x.pairs.map fun q => (F.encode x.groupParameters q.1, F.encode x.groupParameters q.2))
      F.encSingleSecretMultiDDHInput (encList (encProd encBits encBits)) :=
    .of_enc_eq (F.encSingleSecretMultiDDHInput_pairs_polyTime (by realize_ppt)) fun x =>
      (F.encList_encCarrierPair x.groupParameters x.pairs).symm
  rw [PrimeOrderGroupFamily.SingleSecretMultiDDHDistinguisher.isPPT_iff]
  realize_ppt [opeExpToSingleSecretMultiDDH]

/-- `opeExpToDDHDistinguisher` is uniform strict PPT whenever `dP, k, dR, m` are computable in
polynomial time (in unary) and `A.IsPPT`. -/
theorem isPPT_opeExpToDDHDistinguisher (F : PrimeOrderGroupFamily) {dP k dR m : ℕ → ℕ}
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    {A : OPEExpSenderAdversary F} (hA : A.IsPPT) :
    (opeExpToDDHDistinguisher F dP k dR m A).IsPPT :=
  F.isPPT_singleSecretMultiDDHToDDHDistinguisher hm
    (isPPT_opeExpToSingleSecretMultiDDH F hdP hk hdR hm hA)

private theorem opeExpValid_iff {dP k m : ℕ} {ch : OPEExpSenderChoice} :
    OPEExpValid dP k m ch = true ↔
      ch.pCoeffs.length ≤ dP + 1 ∧ ch.sTail.length ≤ k ∧
      ch.pts.length = m ∧ ch.chaff.length = m ∧ ch.bits.length = m ∧ ch.recvCoins.length = m := by
  simp [OPEExpValid, and_assoc]

private theorem opeExpReal_eq_split (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m ch = true) :
    ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
      let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
      let pairs := opeBuildChaffPairs (F.order d) ch.secret ch.sTail ch.pts ch.chaff ch.bits
      let pk0s := opeExpReceiverKeys F d uWord ch.bits ch.recvCoins
      (ProbComp.eval (opeExpSenderReply F n d dR ch.pCoeffs ch.pts pairs uWord pk0s)).map
        (uWord, ·)) =
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod (F.order d))).bind fun a =>
      ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map fun v (i : Fin m) =>
          (v i : ZMod (F.order d))).bind fun tU =>
        (ProbComp.eval (OracleComp.replicate dR (F.sampleExp n d))).bind fun rTail =>
          (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tCList =>
            let ddhWords := List.ofFn fun i : Fin m =>
              (F.encode d (tU i • F.generator d), F.encode d ((a * tU i) • F.generator d))
            (F.encode d (a • F.generator d),
              opeExpEmbedDDHPairs F d ch rTail tCList ddhWords) := by
  obtain ⟨_, _, hpts, hchaff, hbits, hcoins⟩ := opeExpValid_iff.mp hv
  let μ := ProbComp.eval (F.sampleExp n d)
  have hrep : (PMF.iid (μ.bind fun t0 => μ.bind fun t1 => PMF.pure (t0, t1)) m) =
      (PMF.iid μ m).bind fun tU => (PMF.iid μ m).map fun tC (i : Fin m) =>
        if ch.bits[i.val]'(by omega) then (tU i, tC i) else (tC i, tU i) := by
    have h := PMF.piFin_bind (fun _ : Fin m => μ) (fun j a =>
      μ.map fun c => if ch.bits[j.val]'(by omega) then (a, c) else (c, a))
    simp only [PMF.piFin_map, PMF.piFin_const] at h
    rw [h, ← PMF.piFin_const]
    exact congrArg PMF.piFin (funext fun i => by cases ch.bits[i.val]'(by omega) <;> pmf_swap)
  simp only [opeExpSenderReply, pmf_norm, ProbComp.eval_replicate_iid, hpts]
  peel_binds a
  simp only [show ProbComp.eval (F.sampleExp n d) = μ from rfl, hrep, pmf_norm]
  pmf_swap with tU rTail tC
  refine congrArg PMF.pure (Prod.ext rfl ?_)
  dsimp only [opeExpSenderReplyWithCoins]
  refine List.ext_getElem (by simp [opeExpEmbedDDHPairs,
    opeExpReceiverKeys, opeSenderEvalPairs, opeBuildChaffPairs, hpts, hchaff, hbits, hcoins])
    fun i hi₁ _ => ?_
  have hi : i < m := by
    simpa [opeExpReceiverKeys, opeSenderEvalPairs,
      opeBuildChaffPairs, hpts, hchaff, hbits, hcoins] using hi₁
  have halg (r : ZMod (F.order d)) :
      (tU ⟨i, hi⟩ : ZMod (F.order d)) •
        ((a : ZMod (F.order d)) • F.generator d - r • F.generator d) =
        ((a : ZMod (F.order d)) * (tU ⟨i, hi⟩ : ZMod (F.order d))) • F.generator d -
          r • ((tU ⟨i, hi⟩ : ZMod (F.order d)) • F.generator d) := by
    rw [smul_sub, smul_smul, smul_smul, smul_smul, mul_comm (tU ⟨i, hi⟩ : ZMod (F.order d)) a,
      mul_comm (tU ⟨i, hi⟩ : ZMod (F.order d)) r]
  simp only [opeExpEmbedDDHPairs, opeExpReceiverKeys,
    List.getElem_map, List.getElem_zip, List.getElem_ofFn, opeExpEncryptBranch,
    F.smul_encode, F.add_encode, F.wordSub_encode]
  cases ch.bits[i]'(by omega) <;>
    simp [F.wordSub_encode, F.smul_encode, F.add_encode, sub_sub_cancel, halg]

private theorem closeTo_opeExpReal_multiDDHReal (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m ch = true) :
    let realLaw : PMF (List Bool × List OPEExpOTPair) :=
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
        let pairs := opeBuildChaffPairs (F.order d) ch.secret ch.sTail ch.pts ch.chaff ch.bits
        let pk0s := opeExpReceiverKeys F d uWord ch.bits ch.recvCoins
        (ProbComp.eval (opeExpSenderReply F n d dR ch.pCoeffs ch.pts pairs uWord pk0s)).map
          (uWord, ·)
    let multiLaw : PMF (List Bool × List OPEExpOTPair) :=
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (F.multiDDHRealTupleLaw d (Fin m) a).bind fun tuple =>
          (ProbComp.eval (OracleComp.replicate dR (F.sampleExp n d))).bind fun rTail =>
            (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tChosen =>
              let ddhWords := (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)
              (F.encode d (a • F.generator d),
                opeExpEmbedDDHPairs F d ch rTail tChosen ddhWords)
    CloseTo realLaw multiLaw ((((1 + m : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  dsimp only
  let cont (a : ZMod (F.order d)) (tU : Fin m → ZMod (F.order d)) :=
    (ProbComp.eval (OracleComp.replicate dR (F.sampleExp n d))).bind fun rTail =>
      (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tCList =>
        (F.encode d (a • F.generator d), opeExpEmbedDDHPairs F d ch rTail tCList
          (List.ofFn fun i : Fin m =>
            (F.encode d (tU i • F.generator d), F.encode d ((a * tU i) • F.generator d))))
  rw [opeExpReal_eq_split F n d hv]
  game_trans [(PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
    ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map fun v (i : Fin m) =>
      (v i : ZMod (F.order d))).bind (cont a)]
  · exact (F.closeTo_uniform_sampleExp n d).symm.bind_left _
  · peel_binds a
    simpa only [PrimeOrderGroupFamily.multiDDHRealTupleLaw, PMF.bind_map, List.map_ofFn,
      Function.comp_def, cont] using (closeTo_iid_sampleExp F n d m).bind_left (cont a)
  · simp only [← ENNReal.coe_add, ← add_div, Nat.cast_add, Nat.cast_one, le_rfl]

private def opeExpBuildFrom (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (bits : List Bool) (recvCoins : List ℕ) (hbits : bits.length = m)
    (hcoins : recvCoins.length = m)
    (a : ZMod (F.order d)) (qChosen : List ℕ) (tC : Fin m → ℕ)
    (tU zU : Fin m → ZMod (F.order d)) : List Bool × List OPEExpOTPair :=
  let q := F.order d
  (F.encode d (a • F.generator d),
    List.ofFn fun i : Fin m =>
      let b := bits[i.val]'(by omega)
      let r := recvCoins[i.val]'(by omega)
      let qC := qChosen.getD i.val 0
      let ctC : OPEExpOTCiphertext :=
        ⟨F.encode d ((tC i : ZMod q) • F.generator d),
         F.encode d ((qC : ZMod q) • F.generator d +
           (tC i : ZMod q) • ((r : ZMod q) • F.generator d))⟩
      let ctU : OPEExpOTCiphertext :=
        ⟨F.encode d (tU i • F.generator d), F.encode d (zU i • F.generator d)⟩
      if b then ⟨ctU, ctC⟩ else ⟨ctC, ctU⟩)

private theorem opeExpMultiRand_eq_otHybrid (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m ch = true) :
    have hbits : ch.bits.length = m := (opeExpValid_iff.mp hv).2.2.2.2.1
    have hcoins : ch.recvCoins.length = m := (opeExpValid_iff.mp hv).2.2.2.2.2
    ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (F.multiDDHRandomTupleLaw d (Fin m)).bind fun tuple =>
        (ProbComp.eval (OracleComp.replicate dR (F.sampleExp n d))).bind fun rTail =>
          (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tChosen =>
            let ddhWords := (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)
            (F.encode d (a • F.generator d),
              opeExpEmbedDDHPairs F d ch rTail tChosen ddhWords)) =
    (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
      (ProbComp.eval (opeOTHybridReceiverView F n d dR ch.pCoeffs ch.secret ch.sTail ch.pts
        ch.chaff ch.bits)).bind fun qChosen =>
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun tC =>
          (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).bind fun tU =>
            (PMF.uniformOfFintype (Fin m → ZMod (F.order d))).map fun zU =>
              opeExpBuildFrom F d ch.bits ch.recvCoins hbits hcoins a qChosen tC tU zU := by
  obtain ⟨_, _, hpts, hchaff, hbits, hcoins⟩ := opeExpValid_iff.mp hv
  let q := F.order d
  dsimp only
  simp only [PrimeOrderGroupFamily.multiDDHRandomTupleLaw, opeOTHybridReceiverView,
    opeSenderRespond, pmf_norm, ProbComp.eval_replicate_iid]
  peel_binds a
  pmf_swap with rTail tC
  let evalPairs := opeSenderEvalPairs q ch.pCoeffs (List.ofFn rTail) ch.pts
    (opeBuildChaffPairs q ch.secret ch.sTail ch.pts ch.chaff ch.bits)
  let shiftAt (i : Fin m) (tv : ZMod q) : ZMod q :=
    let ev := evalPairs[i.val]'(by
      simp [evalPairs, opeSenderEvalPairs, opeBuildChaffPairs, hpts, hchaff, hbits])
    (ch.recvCoins[i.val]'(by omega) : ZMod q) * tv -
      if ch.bits[i.val]'(by omega) then ev.1 else ev.2
  relabel_uniform ← ({
    toFun := fun p i => (p.1 i, p.2 i + shiftAt i (p.1 i))
    invFun := fun f => (fun i => (f i).1, fun i => (f i).2 - shiftAt i (f i).1)
    left_inv := fun ⟨_, _⟩ => Prod.ext rfl (funext fun _ => add_sub_cancel_right _ _)
    right_inv := fun _ => funext fun _ => Prod.ext rfl (sub_add_cancel _ _) } :
    (Fin m → ZMod q) × (Fin m → ZMod q) ≃ (Fin m → ZMod q × ZMod q)) with p
  rcases p with ⟨tU, z⟩
  refine congrArg PMF.pure (Prod.ext rfl ?_)
  refine List.ext_getElem (by simp [opeExpEmbedDDHPairs, opeExpBuildFrom, opeSenderEvalPairs,
    opeBuildChaffPairs, hpts, hchaff, hbits, hcoins]) fun i _ hi₂ => ?_
  have hi : i < m := by simpa [opeExpBuildFrom] using hi₂
  have hsel := opeSelectOT_senderEvalPairs_chaffPairs (F.order d) ch.secret ch.pCoeffs
    (List.ofFn rTail) ch.sTail ch.pts ch.chaff ch.bits (by omega) (by omega)
  have hshift_alg (qU r tv zv : ZMod (F.order d)) :
      qU • F.generator d + ((zv + (r * tv - qU)) • F.generator d - r • (tv • F.generator d)) =
        zv • F.generator d := by
    rw [smul_smul, ← sub_smul, ← add_smul]
    congr 1
    ring
  simp only [opeExpEmbedDDHPairs, opeExpBuildFrom, List.getElem_map, List.getElem_zip,
    List.getElem_ofFn, opeExpEncryptBranch, F.smul_encode, F.add_encode, F.wordSub_encode, hsel,
    List.getD_eq_getElem?_getD, shiftAt, Equiv.coe_fn_mk]
  rw [List.getElem?_eq_getElem (by simp [hpts, hi]), Option.getD_some,
    List.getElem_map]
  cases hb : ch.bits[i]'(by omega) <;>
    simp [hb, evalPairs, opeSenderEvalPairs, opeBuildChaffPairs, q, hshift_alg]

private theorem opeExpIdeal_eq_simEval (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m ch = true) :
    have hbits : ch.bits.length = m := (opeExpValid_iff.mp hv).2.2.2.2.1
    have hcoins : ch.recvCoins.length = m := (opeExpValid_iff.mp hv).2.2.2.2.2
    let q := F.order d
    let targetElem := F.encode d ((opePolyEvalNat q ch.pCoeffs ch.secret : ZMod q) • F.generator d)
    ((ProbComp.eval (F.sampleExp n d)).bind fun a =>
      let uWord := F.encode d ((a : ZMod q) • F.generator d)
      (ProbComp.eval
        (opeExpSimCiphertexts F n d dR ch.pts targetElem ch.bits ch.recvCoins)).map (uWord, ·)) =
    ((ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)).bind fun a =>
      (ProbComp.eval (opeSimEvalView F n d dR ch.pts (opePolyEvalNat q ch.pCoeffs ch.secret))).bind
        fun qChosen =>
        (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun tC =>
          ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map fun v (i : Fin m) =>
            (v i : ZMod q)).bind fun tU =>
            ((PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map fun v (i : Fin m) =>
              (v i : ZMod q)).map fun zU =>
              opeExpBuildFrom F d ch.bits ch.recvCoins hbits hcoins a qChosen tC tU zU := by
  obtain ⟨_, _, hpts, _, hbits, hcoins⟩ := opeExpValid_iff.mp hv
  let q := F.order d
  let μ := ProbComp.eval (F.sampleExp n d)
  have htriple : PMF.iid (μ.bind fun a => μ.bind fun b => μ.bind fun c => PMF.pure (a, b, c)) m =
      (PMF.iid μ m).bind fun fa => (PMF.iid μ m).bind fun fb =>
        (PMF.iid μ m).map fun fc (i : Fin m) => (fa i, fb i, fc i) := by
    have h1 (fa : Fin m → ℕ) := PMF.piFin_bind (fun _ : Fin m => μ)
      (fun j b => μ.map fun c => (fa j, b, c))
    have h2 := PMF.piFin_bind (fun _ : Fin m => μ)
      (fun _ a => μ.bind fun b => μ.map fun c => (a, b, c))
    simp only [PMF.piFin_map, PMF.piFin_const, ← h1] at h2
    simpa only [PMF.piFin_const, PMF.map, Function.comp_def] using h2.symm
  dsimp only
  simp only [opeExpSimCiphertexts, opeSimEvalView, pmf_norm, ProbComp.eval_replicate_iid, hpts]
  peel_binds a uTail
  simp only [show ProbComp.eval (F.sampleExp n d) = μ from rfl, htriple, pmf_norm]
  peel_binds tC tU zU
  refine congrArg PMF.pure (Prod.ext rfl ?_)
  dsimp only [opeExpSimCiphertextsWithCoins]
  refine List.ext_getElem (by simp [opeExpBuildFrom, hpts, hbits, hcoins]) fun i _ hi₂ => ?_
  have hi : i < m := by simpa [opeExpBuildFrom] using hi₂
  have hval : ((opePolyEvalNat (F.order d)
        (opePolyEvalNat (F.order d) ch.pCoeffs ch.secret :: List.ofFn uTail)
        (ch.pts[i]'(by omega)) : ℕ) : ZMod (F.order d)) =
      (opePolyEvalNat (F.order d) ch.pCoeffs ch.secret : ZMod (F.order d)) +
        (opePolyEvalNat (F.order d) (0 :: List.ofFn uTail)
          (ch.pts[i]'(by omega)) : ZMod (F.order d)) := by
    simp [opePolyEvalNat_cast_eq, opePolyOfList]
  simp only [opeExpBuildFrom, List.getElem_map, List.getElem_zip,
    List.getElem_ofFn, F.smul_encode, F.add_encode, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp [hpts, hi]), Option.getD_some,
    List.getElem_map]
  cases ch.bits[i]'(by omega) <;> simp [hval, add_smul]

private theorem closeTo_multiDDHRandom_opeExpIdeal (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    {dP k dR m : ℕ} {ch : OPEExpSenderChoice} (hv : OPEExpValid dP k m ch = true)
    (hdeg : dP * k ≤ dR) :
    let multiRandLaw : PMF (List Bool × List OPEExpOTPair) :=
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
        (F.multiDDHRandomTupleLaw d (Fin m)).bind fun tuple =>
          (ProbComp.eval (OracleComp.replicate dR (F.sampleExp n d))).bind fun rTail =>
            (ProbComp.eval (OracleComp.replicate m (F.sampleExp n d))).map fun tChosen =>
              let ddhWords := (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)
              (F.encode d (a • F.generator d),
                opeExpEmbedDDHPairs F d ch rTail tChosen ddhWords)
    let idealLaw : PMF (List Bool × List OPEExpOTPair) :=
      (ProbComp.eval (F.sampleExp n d)).bind fun a =>
        let uWord := F.encode d ((a : ZMod (F.order d)) • F.generator d)
        let targetElem :=
          F.encode d ((opePolyEvalNat (F.order d) ch.pCoeffs ch.secret : ZMod (F.order d)) •
            F.generator d)
        (ProbComp.eval
          (opeExpSimCiphertexts F n d dR ch.pts targetElem ch.bits ch.recvCoins)).map (uWord, ·)
    CloseTo multiRandLaw idealLaw ((((1 + 2 * m + 2 * dR : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨hP, hS, hpts, hchaff, hbits, hcoins⟩ := opeExpValid_iff.mp hv
  let q := F.order d
  let bld := opeExpBuildFrom F d ch.bits ch.recvCoins hbits hcoins
  let simQ := ProbComp.eval (opeSimEvalView F n d dR ch.pts (opePolyEvalNat q ch.pCoeffs ch.secret))
  let sampA := (ProbComp.eval (F.sampleExp n d)).map (Nat.cast : ℕ → ZMod q)
  let sampM := (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).map fun v (i : Fin m) => (v i : ZMod q)
  let unifM := PMF.uniformOfFintype (Fin m → ZMod q)
  let wrap (μA : PMF (ZMod q)) (μQ : PMF (List ℕ)) (μT μZ : PMF (Fin m → ZMod q)) :=
    μA.bind fun a => μQ.bind fun qChosen =>
      (PMF.iid (ProbComp.eval (F.sampleExp n d)) m).bind fun tC =>
        μT.bind fun tU => μZ.map fun zU => bld a qChosen tC tU zU
  dsimp only
  rw [opeExpMultiRand_eq_otHybrid F n d hv, opeExpIdeal_eq_simEval F n d hv]
  game_trans [wrap (PMF.uniformOfFintype (ZMod q)) simQ unifM unifM,
    wrap sampA simQ unifM unifM, wrap sampA simQ sampM unifM]
  · dsimp only [wrap]
    peel_binds a
    exact (closeTo_opeOTHybridReceiverView_sim F n d (α := ch.secret) hP hS hdeg
      (hchaff.trans hpts.symm).ge (hbits.trans hpts.symm).ge).bind_left _
  · exact (F.closeTo_uniform_sampleExp n d).bind_left _
  · dsimp only [wrap]
    peel_binds a qChosen tC
    exact (closeTo_iid_sampleExp F n d m).symm.bind_left _
  · dsimp only [wrap]
    peel_binds a qChosen tC tU
    exact (closeTo_iid_sampleExp F n d m).symm.map _
  · simp only [← ENNReal.coe_add, ← add_div, ENNReal.coe_le_coe]
    exact le_of_eq (congrArg (· / 2 ^ n) (by push_cast; ring))

private theorem advantage_opeExp_multiDDH_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (dP k dR m : ℕ → ℕ) (A : OPEExpSenderAdversary F) (n : ℕ)
    (tupleLaw : (d : F.Desc) → ZMod (F.order d) → PMF (Fin (m n) → F.Carrier d × F.Carrier d))
    (bodyLaw : (d : F.Desc) → OPEExpSenderChoice → PMF (List Bool × List OPEExpOTPair))
    {ε : ℝ≥0}
    (hclose : ∀ d ch, OPEExpValid (dP n) (k n) (m n) ch = true →
      CloseTo
        ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (tupleLaw d a).bind fun tuple =>
            (ProbComp.eval (OracleComp.replicate (dR n) (F.sampleExp n d))).bind fun rTail =>
              (ProbComp.eval (OracleComp.replicate (m n) (F.sampleExp n d))).map fun tC =>
                let ddhW := (List.ofFn tuple).map fun p => (F.encode d p.1, F.encode d p.2)
                (F.encode d (a • F.generator d), opeExpEmbedDDHPairs F d ch rTail tC ddhW))
        (bodyLaw d ch) (ε : ℝ≥0∞)) :
    Game.advantage
      ((setup n).bind fun d =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun a =>
          (tupleLaw d a).bind fun tuple =>
            ProbComp.eval (opeExpToSingleSecretMultiDDH F dP k dR m A n d (a • F.generator d)
              (List.ofFn tuple)))
      ((setup n).bind fun d =>
        (ProbComp.eval (A.choose n d)).bind fun ch =>
          if OPEExpValid (dP n) (k n) (m n) ch then
            (bodyLaw d ch).bind fun res => ProbComp.eval (A.guess n d ch.state res.1 res.2)
          else PMF.pure false) ≤ ε := by
  peel_binds d
  simp only [opeExpToSingleSecretMultiDDH, ProbComp.eval_bind]
  peel_binds ch
  by_cases hv : OPEExpValid (dP n) (k n) (m n) ch = true
  · simp only [hv, ↓reduceIte, pmf_norm]
    simpa only [pmf_norm] using ENNReal.coe_le_coe.mp (Game.coe_advantage_bind_le_of_closeTo
      (hclose d ch hv) (fun res => ProbComp.eval (A.guess n d ch.state res.1 res.2)))
  · simp [hv, PMF.bind_const]

/-- **Quantitative plain-model exponent-domain OPE sender-privacy reduction to DDH:** for any
setup law, parameter schedules with `dP n * k n ≤ dR n`, and adversary `A`, the distinguishing
advantage between `opeExpSenderRealGame` and `opeExpSenderIdealGame` is bounded by the DDH
advantage of `opeExpToDDHDistinguisher` plus the expected inverse group order and sampling loss
`(2 + 7 * m n + 2 * dR n) / 2 ^ n`. -/
theorem advantage_opeExpSenderPrivacy_le (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (dP k dR m : ℕ → ℕ) (A : OPEExpSenderAdversary F) (n : ℕ) (hdeg : dP n * k n ≤ dR n) :
    Game.advantage (opeExpSenderRealGame F setup dP k dR m A n)
      (opeExpSenderIdealGame F setup dP k dR m A n) ≤
    Game.advantage
      (F.ddhRealGame setup (opeExpToDDHDistinguisher F dP k dR m A) n)
      (F.ddhRandomGame setup (opeExpToDDHDistinguisher F dP k dR m A) n) +
      (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
      (((2 + 7 * m n + 2 * dR n : ℕ) : ℝ≥0) / 2 ^ n) := by
  let D := opeExpToSingleSecretMultiDDH F dP k dR m A
  have h1 : Game.advantage (F.singleSecretMultiDDHRealGame setup m D n)
      (opeExpSenderRealGame F setup dP k dR m A n) ≤ (((1 + m n : ℕ) : ℝ≥0) / 2 ^ n) := by
    simpa only [PrimeOrderGroupFamily.singleSecretMultiDDHRealGame, opeExpSenderRealGame, pmf_norm]
      using advantage_opeExp_multiDDH_le F setup dP k dR m A n
        (fun d a => F.multiDDHRealTupleLaw d (Fin (m n)) a) _
        fun d ch hv => (closeTo_opeExpReal_multiDDHReal F n d hv).symm
  have h2 := F.advantage_singleSecretMultiDDHGame_le setup m D n
  have h3 : Game.advantage (F.singleSecretMultiDDHRandomGame setup m D n)
      (opeExpSenderIdealGame F setup dP k dR m A n) ≤
      (((1 + 2 * m n + 2 * dR n : ℕ) : ℝ≥0) / 2 ^ n) := by
    simpa only [PrimeOrderGroupFamily.singleSecretMultiDDHRandomGame, opeExpSenderIdealGame,
      pmf_norm] using advantage_opeExp_multiDDH_le F setup dP k dR m A n
        (fun d _ => F.multiDDHRandomTupleLaw d (Fin (m n))) _
        fun d ch hv => closeTo_multiDDHRandom_opeExpIdeal F n d hv hdeg
  game_trans [F.singleSecretMultiDDHRealGame setup m D n,
    F.singleSecretMultiDDHRandomGame setup m D n] using [h1, h2, h3]
  dsimp only [opeExpToDDHDistinguisher, D]
  exact le_of_eq (by push_cast; ring)

/-- **Plain-model exponent-domain Naor–Pinkas OPE sender privacy under
`PrimeOrderGroupFamily.DDH`:** for any setup law satisfying `F.DDH setup` and any polynomial-time
unary parameter schedules with `dP n * k n ≤ dR n`, the plain-model parallel DDH-OT OPE protocol
satisfies `OPEExpSenderPrivacy` with keyless strict-PPT simulator `opeExpSimCiphertexts`
(zero new hardness assumptions). -/
theorem DDH.opeExpSenderPrivacy {F : PrimeOrderGroupFamily} {setup : ℕ → PMF F.Desc}
    {dP k dR m : ℕ → ℕ} (hDDH : F.DDH setup)
    (hdP : ComputableInPolyTime dP encUnary encUnary)
    (hk : ComputableInPolyTime k encUnary encUnary)
    (hdR : ComputableInPolyTime dR encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hdeg : ∀ n, dP n * k n ≤ dR n) :
    OPEExpSenderPrivacy F setup dP k dR m := by
  intro A hA
  have hddh := hDDH _ (isPPT_opeExpToDDHDistinguisher F hdP hk hdR hm hA)
  have hord := hDDH.negligible_expected_inv_order
  negligible using fun n => by
    simpa [Nat.cast_add, Nat.cast_mul] using
      advantage_opeExpSenderPrivacy_le F setup dP k dR m A n (hdeg n)

end Cslib.Crypto.ObliviousPolyEval
