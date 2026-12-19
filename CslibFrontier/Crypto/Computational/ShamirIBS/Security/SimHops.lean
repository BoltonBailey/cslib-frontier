/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ShamirIBS.Security.Game
import CslibFrontier.Crypto.Computational.ShamirIBS.Security.Common
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Tactic.GameHop.ROReprogram
import CslibFrontier.Tactic.PMFSwap

/-!
# Shamir IBS Security: Game Hops 1–4 (Uniform Nonces, `H₁` Pre-Touch, `H₂` Programming, Simulation)

Proves `hop1to4_closeTo_desc`, transitioning from the real adaptive EUF-ID-CMA oracle
(`realShamirOracle`, `shamirFinishCheck`) to the simulated overwrite oracle (`simOverwriteOracle`,
`shamirSimFinishCheck`) via four modular hops:

1. **Hop 1 (`hop1_closeTo_uniformSign`):** replaces `sampleNonceWord` by uniform `(ZMod N)ˣ`
   nonces (`B * (5 / 2 ^ n)` loss).
2. **Hop 2 (`hop2_eq_touchSignOracle`):** commutes lazy `H₁` pre-touches on every `hashMsg` call
   via `touchH1_bind_realH1Query` (exact equality).
3. **Hop 3 (`hop3_closeTo_overwrite`):** replaces lazy `H₂` queries during `sign` by direct
   overwrites via `ro_reprogram` (`((2 * B) * B + (2 * B).choose 2) / desc.totient` loss).
4. **Hop 4 (`hop4_eq_simSign`):** reindexes `H₁` by `u ↦ u ^ e` and replaces real signing by
   witness-indistinguishable `simSignCoreWord` (exact equality).
-/

public section

namespace Cslib.Crypto.ShamirIBS.Internal

open Cslib.Crypto.ShamirIBS Probability OracleComp Turing.MultiTapeTM RandomOracle
open scoped ENNReal NNReal

private theorem rsadesc_card_units (desc : RSADesc) :
    Fintype.card (ZMod desc.modulus)ˣ = desc.totient := by
  rw [ZMod.card_units_eq_totient,
    Nat.totient_mul ((Nat.coprime_primes desc.hp desc.hq).mpr desc.hpq),
    Nat.totient_prime desc.hp, Nat.totient_prime desc.hq]

private theorem pow_e_inv (desc : RSADesc) (u : (ZMod desc.modulus)ˣ) :
    (u ^ desc.e) ^ desc.d = u := by
  have htot : u ^ desc.totient = 1 := by
    simpa only [← rsadesc_card_units desc, Fintype.card_eq_nat_card] using pow_card_eq_one (x := u)
  rw [← pow_mul, pow_eq_pow_of_modEq desc.hed htot, pow_one]

private theorem minFac_lt_implies_two_le_e {w : ℕ} (desc : RSADesc) (hw : 2 ^ w < desc.e.minFac) :
    2 ≤ desc.e := by
  have h0 : desc.e ≠ 0 := fun hz => absurd (by simpa [hz] using desc.he) desc.totient_gt_one.ne'
  have : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  exact (show 2 ≤ desc.e.minFac by omega).trans (Nat.minFac_le (Nat.pos_of_ne_zero h0))

/-! ### `H₁` lookup equivalence and pre-touch commutation -/

private def h1LookupEqv {N : ℕ} (a b : List (List Bool × (ZMod N)ˣ)) : Prop :=
  ∀ x, a.lookup x = b.lookup x

private def h1StateEqv {N : ℕ} (st₁ st₂ : ShamirOracleState N) : Prop :=
  h1LookupEqv st₁.h1Table st₂.h1Table ∧ st₁.h2Table = st₂.h2Table ∧
    st₁.extractLog = st₂.extractLog ∧ st₁.signLog = st₂.signLog

/-- Pre-touch identity `k` in the `H₁` lazy random oracle cache, discarding the sampled unit. -/
@[expose] noncomputable def touchH1 (N : ℕ) [NeZero N] (k : List Bool)
    (h1 : List (List Bool × (ZMod N)ˣ)) : PMF (List (List Bool × (ZMod N)ˣ)) :=
  (realH1Query N k h1).map Prod.snd

private theorem h1LookupEqv_cons {N : ℕ} {a b : List (List Bool × (ZMod N)ˣ)}
    (hab : h1LookupEqv a b) (k : List Bool) (v : (ZMod N)ˣ) :
    h1LookupEqv ((k, v) :: a) ((k, v) :: b) := fun x => by
  simp only [List.lookup_cons]
  cases x == k <;> simp [hab x]

private theorem h1LookupEqv_swap {N : ℕ} (c : List (List Bool × (ZMod N)ˣ))
    {k k' : List Bool} (hne : k ≠ k') (w v : (ZMod N)ˣ) :
    h1LookupEqv ((k', v) :: (k, w) :: c) ((k, w) :: (k', v) :: c) := fun x => by
  simp only [List.lookup_cons]
  by_cases hx1 : x == k'
  · have hx2 : (x == k) = false := beq_false_of_ne fun h => hne (beq_iff_eq.mp hx1 ▸ h).symm
    simp [hx1, hx2]
  · simp [hx1]

private theorem memoize_congr_h1 {N : ℕ} [NeZero N] {k : List Bool}
    {a b : List (List Bool × (ZMod N)ˣ)} (hab : h1LookupEqv a b)
    {β : Type} (f : (ZMod N)ˣ → List (List Bool × (ZMod N)ˣ) → PMF β)
    (hf : ∀ u c₁ c₂, h1LookupEqv c₁ c₂ → f u c₁ = f u c₂) :
    (realH1Query N k a).bind (fun p => f p.1 p.2) =
      (realH1Query N k b).bind (fun p => f p.1 p.2) := by
  simp only [realH1Query, memoize, hab k]
  cases b.lookup k with
  | some u =>
    simp only [pmf_norm]
    exact hf u a b hab
  | none =>
    simp only [pmf_norm]
    exact congrArg (PMF.bind _) (funext fun u => hf u _ _ (h1LookupEqv_cons hab k u))

private theorem shamirExec_congr_h1 {desc : RSADesc}
    (oracle : ShamirOracleOp × List Bool → StateT (ShamirOracleState desc.modulus) PMF (List Bool))
    (horacle : ∀ req st₁ st₂, h1StateEqv st₁ st₂ →
      ∀ (g : List Bool → ShamirOracleState desc.modulus → PMF Bool),
        (∀ r s₁ s₂, h1StateEqv s₁ s₂ → g r s₁ = g r s₂) →
        (oracle req st₁).bind (fun p => g p.1 p.2) = (oracle req st₂).bind (fun p => g p.1 p.2))
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (fin : List Bool × List Bool × List Bool → ShamirOracleState desc.modulus → PMF Bool)
    (hfin : ∀ out st₁ st₂, h1StateEqv st₁ st₂ → fin out st₁ = fin out st₂)
    {st₁ st₂ : ShamirOracleState desc.modulus} (hst : h1StateEqv st₁ st₂) :
    ((interpret oracle prog).run st₁).bind (fun p => fin p.1 p.2) =
      ((interpret oracle prog).run st₂).bind (fun p => fin p.1 p.2) := by
  induction prog using OracleComp.induction generalizing st₁ st₂ with
  | pure a => simp [hfin a st₁ st₂ hst]
  | query_bind req cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interp_norm, pmf_norm]
    exact horacle req st₁ st₂ hst _ fun r s₁ s₂ hs => ih r hs

private theorem touchH1_bind_realH1Query {N : ℕ} [NeZero N] {β : Type} (k k' : List Bool)
    (h1 : List (List Bool × (ZMod N)ˣ))
    (f : (ZMod N)ˣ → List (List Bool × (ZMod N)ˣ) → PMF β)
    (hf : ∀ u c₁ c₂, h1LookupEqv c₁ c₂ → f u c₁ = f u c₂)
    (htouch : ∀ u c, (touchH1 N k c).bind (f u) = f u c) :
    (touchH1 N k h1).bind (fun h1' => (realH1Query N k' h1').bind fun p => f p.1 p.2) =
      (realH1Query N k' h1).bind fun p => f p.1 p.2 := by
  by_cases hk : k = k'
  · rw [hk, ← PMF.bind_bind]
    have habs : (touchH1 N k' h1).bind (realH1Query N k') = realH1Query N k' h1 := by
      have h := congrArg (PMF.map fun r => (r.1.2, r.2))
        (memoize_repeat (fun _ => PMF.uniformOfFintype (ZMod N)ˣ) k' h1)
      simpa [touchH1, realH1Query, pmf_norm] using h
    rw [habs]
  · have hcomm : (touchH1 N k h1).bind
        (fun h1' => (realH1Query N k' h1').bind fun p => f p.1 p.2) =
        (realH1Query N k' h1).bind fun p => (touchH1 N k p.2).bind fun h1' => f p.1 h1' := by
      simp only [touchH1, realH1Query, pmf_norm]
      cases hlk : h1.lookup k <;> cases hlk' : h1.lookup k' <;>
        simp only [memoize, hlk, hlk', List.lookup_cons, beq_false_of_ne hk,
          beq_false_of_ne (Ne.symm hk), pmf_norm]
      · calc _ = (PMF.uniformOfFintype (ZMod N)ˣ).bind fun w =>
              (PMF.uniformOfFintype (ZMod N)ˣ).bind fun v => f v ((k, w) :: (k', v) :: h1) :=
            congrArg (PMF.bind _) (funext fun w => congrArg (PMF.bind _) (funext fun v =>
              hf v _ _ (h1LookupEqv_swap h1 hk w v)))
          _ = _ := by pmf_swap
    rw [hcomm]
    exact congrArg (PMF.bind _) (funext fun p => htouch p.1 p.2)

/-! ### Game hops 1–2: uniform nonces and `H₁` pre-touches -/

private noncomputable def uniformSignOracle (w : ℕ) (desc : RSADesc)
    (req : ShamirOracleOp × List Bool) : StateT (ShamirOracleState desc.modulus) PMF (List Bool) :=
  fun st =>
    if req.1 = .sign then do
      let im := (Decoder.bits.pair Decoder.bits).decode req.2
      let (u, h1') ← realH1Query desc.modulus im.1 st.h1Table
      let r ← PMF.uniformOfFintype (ZMod desc.modulus)ˣ
      let pt := hashPoint im.1 (commitWord desc.modulus desc.e (zmodUnitToNat r)) im.2
      let (chBits, h2') ← realH2Query w pt st.h2Table
      return (signCoreWord desc.modulus desc.e (extractKeyWord desc (zmodUnitToNat u))
          (zmodUnitToNat r) (challengeVal chBits),
        { st with h1Table := h1', h2Table := h2', signLog := im :: st.signLog })
    else realShamirOracle 0 w desc req st

private noncomputable def touchSignOracle (w : ℕ) (desc : RSADesc)
    (req : ShamirOracleOp × List Bool) : StateT (ShamirOracleState desc.modulus) PMF (List Bool) :=
  fun st =>
    if req.1 = .hashMsg then do
      let h1' ← touchH1 desc.modulus (idOfHashPoint req.2) st.h1Table
      let (chBits, h2') ← realH2Query w req.2 st.h2Table
      return (chBits, { st with h1Table := h1', h2Table := h2' })
    else uniformSignOracle w desc req st

private theorem shamirFinishCheck_congr_h1 {w : ℕ} {desc : RSADesc}
    (out : List Bool × List Bool × List Bool) {st₁ st₂ : ShamirOracleState desc.modulus}
    (hst : h1StateEqv st₁ st₂) :
    shamirFinishCheck w desc out st₁ = shamirFinishCheck w desc out st₂ := by
  rcases out with ⟨id, msg, sig⟩
  rcases hst with ⟨h1, h2, hx, hs⟩
  simp only [shamirFinishCheck, h2, hx, hs]
  exact memoize_congr_h1 h1 (fun u _ =>
    (realH2Query w (hashPoint id (decodeSig sig).1 msg) st₂.h2Table).bind fun p =>
      PMF.pure (verifyWord desc.publicKey (zmodUnitToNat u) (challengeVal p.1) sig &&
        !(st₂.extractLog.contains id) && !(st₂.signLog.contains (id, msg)))) fun _ _ _ _ => rfl

private theorem uniformSignOracle_congr_h1 {w : ℕ} {desc : RSADesc}
    (req : ShamirOracleOp × List Bool) {st₁ st₂ : ShamirOracleState desc.modulus}
    (hst : h1StateEqv st₁ st₂) (g : List Bool → ShamirOracleState desc.modulus → PMF Bool)
    (hg : ∀ r s₁ s₂, h1StateEqv s₁ s₂ → g r s₁ = g r s₂) :
    (uniformSignOracle w desc req st₁).bind (fun p => g p.1 p.2) =
      (uniformSignOracle w desc req st₂).bind (fun p => g p.1 p.2) := by
  rcases st₁ with ⟨h1a, h2a, exa, sga⟩
  rcases st₂ with ⟨h1b, h2b, exb, sgb⟩
  rcases hst with ⟨h1, rfl, rfl, rfl⟩
  rcases req with ⟨op, word⟩
  cases op <;> simp only [uniformSignOracle, realShamirOracle, reduceCtorEq, ↓reduceIte, pmf_norm]
  · exact memoize_congr_h1 h1 (fun u c => g (encNat (zmodUnitToNat u)) ⟨c, h2a, exa, sga⟩)
      fun _ _ _ hcc => hg _ _ _ ⟨hcc, rfl, rfl, rfl⟩
  · exact congrArg (PMF.bind _) (funext fun p => hg p.1 ⟨h1a, p.2, exa, sga⟩ ⟨h1b, p.2, exa, sga⟩
      ⟨h1, rfl, rfl, rfl⟩)
  · exact memoize_congr_h1 h1
      (fun u c => g (encNat (extractKeyWord desc (zmodUnitToNat u))) ⟨c, h2a, word :: exa, sga⟩)
      fun _ _ _ hcc => hg _ _ _ ⟨hcc, rfl, rfl, rfl⟩
  · set im := (Decoder.bits.pair Decoder.bits).decode word
    exact memoize_congr_h1 h1 (fun u c => (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun r =>
      (realH2Query w (hashPoint im.1 (commitWord desc.modulus desc.e (zmodUnitToNat r)) im.2)
        h2a).bind fun p => g (signCoreWord desc.modulus desc.e
          (extractKeyWord desc (zmodUnitToNat u)) (zmodUnitToNat r) (challengeVal p.1))
          ⟨c, p.2, exa, im :: sga⟩) fun _ _ _ hcc =>
      congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _) (funext fun _ =>
        hg _ _ _ ⟨hcc, rfl, rfl, rfl⟩))

private theorem touchH1_uniformSignOracle_step {w : ℕ} {desc : RSADesc}
    (req : ShamirOracleOp × List Bool) (k : List Bool) (st : ShamirOracleState desc.modulus)
    (g : List Bool → ShamirOracleState desc.modulus → PMF Bool)
    (hg : ∀ r s₁ s₂, h1StateEqv s₁ s₂ → g r s₁ = g r s₂)
    (htouch : ∀ r s, (touchH1 desc.modulus k s.h1Table).bind (fun h1' =>
      g r { s with h1Table := h1' }) = g r s) :
    (touchH1 desc.modulus k st.h1Table).bind (fun h1' =>
        (uniformSignOracle w desc req { st with h1Table := h1' }).bind fun p => g p.1 p.2) =
      (uniformSignOracle w desc req st).bind fun p => g p.1 p.2 := by
  rcases req with ⟨op, word⟩
  cases op <;> simp only [uniformSignOracle, realShamirOracle, reduceCtorEq, ↓reduceIte, pmf_norm]
  · exact touchH1_bind_realH1Query k word st.h1Table
      (fun u c => g (encNat (zmodUnitToNat u)) { st with h1Table := c })
      (fun _ _ _ hcc => hg _ _ _ ⟨hcc, rfl, rfl, rfl⟩)
      (fun _ c => htouch _ { st with h1Table := c })
  · pmf_swap with p
    exact htouch p.1 { st with h2Table := p.2 }
  · exact touchH1_bind_realH1Query k word st.h1Table
      (fun u c => g (encNat (extractKeyWord desc (zmodUnitToNat u)))
        { st with h1Table := c, extractLog := word :: st.extractLog })
      (fun _ _ _ hcc => hg _ _ _ ⟨hcc, rfl, rfl, rfl⟩)
      (fun _ c => htouch _ { st with h1Table := c, extractLog := word :: st.extractLog })
  · set im := (Decoder.bits.pair Decoder.bits).decode word
    refine touchH1_bind_realH1Query k im.1 st.h1Table
      (fun u c => (PMF.uniformOfFintype (ZMod desc.modulus)ˣ).bind fun r =>
        (realH2Query w (hashPoint im.1 (commitWord desc.modulus desc.e (zmodUnitToNat r)) im.2)
          st.h2Table).bind fun p => g (signCoreWord desc.modulus desc.e
            (extractKeyWord desc (zmodUnitToNat u)) (zmodUnitToNat r) (challengeVal p.1))
            ⟨c, p.2, st.extractLog, im :: st.signLog⟩)
      (fun _ _ _ hcc => congrArg (PMF.bind _) (funext fun _ => congrArg (PMF.bind _)
        (funext fun _ => hg _ _ _ ⟨hcc, rfl, rfl, rfl⟩)))
      (fun _ c => by
        pmf_swap with r p
        exact htouch _ ⟨c, p.2, st.extractLog, im :: st.signLog⟩)

private theorem touchH1_uniformOracle_exec {w : ℕ} {desc : RSADesc}
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool)) (k : List Bool)
    (st : ShamirOracleState desc.modulus) :
    (touchH1 desc.modulus k st.h1Table).bind (fun h1' =>
        ((interpret (uniformSignOracle w desc) prog).run { st with h1Table := h1' }).bind
          fun p => shamirFinishCheck w desc p.1 p.2) =
      ((interpret (uniformSignOracle w desc) prog).run st).bind
        fun p => shamirFinishCheck w desc p.1 p.2 := by
  induction prog using OracleComp.induction generalizing st with
  | pure a =>
    rcases a with ⟨id, msg, sig⟩
    simp only [interp_norm, pmf_norm, shamirFinishCheck]
    exact touchH1_bind_realH1Query k id st.h1Table
      (fun u _ => (realH2Query w (hashPoint id (decodeSig sig).1 msg) st.h2Table).bind fun p =>
        PMF.pure (verifyWord desc.publicKey (zmodUnitToNat u) (challengeVal p.1) sig &&
          !(st.extractLog.contains id) && !(st.signLog.contains (id, msg))))
      (fun _ _ _ _ => rfl) (fun _ _ => PMF.bind_const _ _)
  | query_bind req cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interp_norm, pmf_norm]
    exact touchH1_uniformSignOracle_step req k st
      (fun r s => ((interpret (uniformSignOracle w desc) (cont r)).run s).bind
        fun p => shamirFinishCheck w desc p.1 p.2)
      (fun r _ _ => shamirExec_congr_h1 (uniformSignOracle w desc)
        (fun req' _ _ => uniformSignOracle_congr_h1 req') (cont r) (shamirFinishCheck w desc)
        (fun out _ _ => shamirFinishCheck_congr_h1 out))
      (fun r s => ih r s)

private theorem hop2_eq_touchSignOracle {w : ℕ} {desc : RSADesc}
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (st : ShamirOracleState desc.modulus) :
    ((interpret (uniformSignOracle w desc) prog).run st).bind
        (fun p => shamirFinishCheck w desc p.1 p.2) =
      ((interpret (touchSignOracle w desc) prog).run st).bind
        fun p => shamirFinishCheck w desc p.1 p.2 := by
  induction prog using OracleComp.induction generalizing st with
  | pure a => simp
  | query_bind req cont ih =>
    simp only [PFunctor.FreeM.bind_eq_bind, interp_norm, pmf_norm]
    by_cases hop : req.1 = .hashMsg
    · rcases req with ⟨op, word⟩
      subst hop
      simp only [StateT.run, touchSignOracle, uniformSignOracle, realShamirOracle, reduceCtorEq,
        ↓reduceIte, pmf_norm]
      pmf_swap with p
      exact (touchH1_uniformOracle_exec (cont p.1) (idOfHashPoint word)
        { st with h2Table := p.2 }).symm.trans (congrArg (PMF.bind _) (funext fun h1' =>
          ih p.1 { st with h1Table := h1', h2Table := p.2 }))
    · simp only [StateT.run, touchSignOracle, hop, ↓reduceIte]
      exact congrArg (PMF.bind _) (funext fun p => ih p.1 p.2)

private theorem hop1_closeTo_uniformSign {n w : ℕ} (desc : RSADesc)
    (hpn : n ≤ desc.p.size) (hqn : n ≤ desc.q.size)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    {B : ℕ} (hB : IsQueryBounded prog B) (st : ShamirOracleState desc.modulus) :
    CloseTo ((interpret (realShamirOracle n w desc) prog).run st)
      ((interpret (uniformSignOracle w desc) prog).run st)
      ((B : ℝ≥0∞) * (5 / 2 ^ n : ℝ≥0∞)) := by
  have hstep : ∀ req (s : ShamirOracleState desc.modulus),
      CloseTo ((realShamirOracle n w desc req s).bind fun x => (PMF.pure x.2).map (x.1, ·))
        ((PMF.pure s).bind (uniformSignOracle w desc req))
        (((fun _ : ShamirOracleOp × List Bool => 1) req : ℕ) * (5 / 2 ^ n : ℝ≥0∞)) := by
    intro ⟨op, word⟩ s
    simp only [pmf_norm, Prod.mk.eta, Nat.cast_one, one_mul]
    cases op <;> try exact (CloseTo.refl _).mono bot_le
    simp only [realShamirOracle, uniformSignOracle, ↓reduceIte, pmf_norm]
    refine CloseTo.bind_right _ fun u _ => ?_
    have hnc : CloseTo (ProbComp.eval (sampleNonceWord n desc.modulus))
        ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).map zmodUnitToNat) (5 / 2 ^ n : ℝ≥0∞) := by
      simpa only [ENNReal.coe_div (pow_ne_zero n two_ne_zero), ENNReal.coe_ofNat,
        ENNReal.coe_pow] using closeTo_sampleNonceWord_uniform desc n hpn hqn
    simpa only [pmf_norm, add_zero] using hnc.bind (δ := 0) fun _ _ => CloseTo.refl _
  simpa only [pmf_norm, Prod.mk.eta] using closeTo_run_interpret_simulation (fun _ => 1)
    (realShamirOracle n w desc) (uniformSignOracle w desc) PMF.pure (5 / 2 ^ n : ℝ≥0∞) hstep
    prog hB st

/-! ### Game hop 3: `H₂` programming via `ro_reprogram` -/

private inductive ShamirProgReq (N : ℕ) : Type
  | hashId (word : List Bool)
  | extract (word : List Bool)
  | touchId (id : List Bool)
  | ensureId (id : List Bool)
  | signBody (id : List Bool) (u : (ZMod N)ˣ) (msg : List Bool)

@[reducible]
private def ShamirProgReply (N : ℕ) : ShamirProgReq N → Type
  | .touchId _ => PUnit
  | .ensureId _ => (ZMod N)ˣ
  | _ => List Bool

private abbrev ShamirProgLog (N : ℕ) : Type :=
  List (List Bool × (ZMod N)ˣ) × List (List Bool) × List (List Bool × List Bool)

private noncomputable def expandShamirHandler (N : ℕ) (req : ShamirOracleOp × List Bool) :
    ProbOracleComp (ShamirProgReply N ⊕ₒ fun _ : List Bool => List Bool) (RawShamirSpec req) :=
  match req.1 with
  | .hashId => ProbOracleComp.query (Sum.inl (ShamirProgReq.hashId req.2))
  | .hashMsg => do
    let _ ← ProbOracleComp.query (Sum.inl (ShamirProgReq.touchId (idOfHashPoint req.2)))
    ProbOracleComp.query (Sum.inr req.2)
  | .extract => ProbOracleComp.query (Sum.inl (ShamirProgReq.extract req.2))
  | .sign => do
    let im := (Decoder.bits.pair Decoder.bits).decode req.2
    let u ← ProbOracleComp.query (Sum.inl (ShamirProgReq.ensureId im.1))
    ProbOracleComp.query (Sum.inl (ShamirProgReq.signBody im.1 u im.2))

private noncomputable def expandShamirProg {N : ℕ} {α : Type} :
    OracleComp RawShamirSpec α →
      ProbOracleComp (ShamirProgReply N ⊕ₒ fun _ : List Bool => List Bool) α :=
  interpret (expandShamirHandler N)

private def shamirActiveReq {N : ℕ} : ShamirProgReq N → Bool
  | .signBody _ _ _ => true
  | _ => false

private theorem isCostBounded_expandShamirProg {N : ℕ} {α : Type} (cReq cH2 m : ℕ)
    (hm1 : cReq ≤ m) (hm2 : cReq + cH2 ≤ m) (hm3 : 2 * cReq ≤ m)
    (prog : OracleComp RawShamirSpec α) {B : ℕ} (hB : IsQueryBounded prog B) :
    IsCostBounded (Sum.elim (fun _ => 0)
        (Sum.elim (fun _ : ShamirProgReq N => cReq) (fun _ : List Bool => cH2)))
      (expandShamirProg prog) (m * B) := by
  have hm : IsCostBounded (fun _ : ShamirOracleOp × List Bool => m) prog (m * B) := by
    induction hB with
    | pure a n => exact .pure a (m * n)
    | liftBind q cont n _ ih => simpa [Nat.mul_add] using IsCostBounded.liftBind q cont (m * n) ih
  refine hm.interpret fun ⟨op, word⟩ => ?_
  cases op <;> simp only [expandShamirHandler, ProbOracleComp.query]
  · exact (IsCostBounded.query _).mono (by simpa using hm1)
  · exact (IsCostBounded.bind (IsCostBounded.query _) fun _ =>
      IsCostBounded.query _).mono (by simp; omega)
  · exact (IsCostBounded.query _).mono (by simpa using hm1)
  · exact (IsCostBounded.bind (IsCostBounded.query _) fun _ =>
      (IsCostBounded.query _).mono (n := cReq) le_rfl).mono (by simp; omega)

private noncomputable def shamirInactive (desc : RSADesc) :
    (req : ShamirProgReq desc.modulus) → shamirActiveReq req = false → ShamirProgLog desc.modulus →
      PMF (ShamirProgReply desc.modulus req × ShamirProgLog desc.modulus)
  | .hashId word, _, log => do
    let (u, h1') ← realH1Query desc.modulus word log.1
    return (encNat (zmodUnitToNat u), (h1', log.2.1, log.2.2))
  | .extract word, _, log => do
    let (u, h1') ← realH1Query desc.modulus word log.1
    return (encNat (extractKeyWord desc (zmodUnitToNat u)), (h1', word :: log.2.1, log.2.2))
  | .touchId id, _, log => do
    let h1' ← touchH1 desc.modulus id log.1
    return (PUnit.unit, (h1', log.2.1, log.2.2))
  | .ensureId id, _, log => do
    let (u, h1') ← realH1Query desc.modulus id log.1
    return (u, (h1', log.2.1, log.2.2))
  | .signBody _ _ _, h, _ => False.elim (Bool.false_ne_true h.symm)

private def shamirPoint (desc : RSADesc) (req : ShamirProgReq desc.modulus)
    (r : (ZMod desc.modulus)ˣ) : List Bool :=
  match req with
  | .signBody id _ msg => hashPoint id (commitWord desc.modulus desc.e (zmodUnitToNat r)) msg
  | _ => []

private def shamirProgFinish (desc : RSADesc) (req : ShamirProgReq desc.modulus)
    (r : (ZMod desc.modulus)ˣ) (chBits : List Bool) (log : ShamirProgLog desc.modulus) :
    ShamirProgReply desc.modulus req × ShamirProgLog desc.modulus :=
  match req with
  | .signBody id u msg =>
    (signCoreWord desc.modulus desc.e (extractKeyWord desc (zmodUnitToNat u))
      (zmodUnitToNat r) (challengeVal chBits), (log.1, log.2.1, (id, msg) :: log.2.2))
  | .hashId _ => ([], log)
  | .extract _ => ([], log)
  | .touchId _ => (PUnit.unit, log)
  | .ensureId _ => ((1 : (ZMod desc.modulus)ˣ), log)

private theorem shamirPoint_minEnt (desc : RSADesc) (req : ShamirProgReq desc.modulus)
    (hreq : shamirActiveReq req = true) (q : List Bool) :
    ((PMF.uniformOfFintype (ZMod desc.modulus)ˣ).map (shamirPoint desc req)) q ≤
      (desc.totient : ℝ≥0∞)⁻¹ := by
  cases req with
  | signBody id u msg =>
    have hinj : Function.Injective (shamirPoint desc (.signBody id u msg)) := fun r₁ r₂ h => by
      have ht := congrArg (fun x => x.2.1) (@hashPoint_injective (id, _, msg) (id, _, msg) h)
      change commitWord desc.modulus desc.e (zmodUnitToNat r₁) =
        commitWord desc.modulus desc.e (zmodUnitToNat r₂) at ht
      simp only [commitWord, ← zmodUnitToNat_pow_e] at ht
      exact (rsaEval_bijective_units desc).injective (zmodUnitToNat_injective ht)
    rw [PMF.map_apply]
    by_cases hx : ∃ r, shamirPoint desc (.signBody id u msg) r = q
    · rcases hx with ⟨r, rfl⟩
      rw [tsum_eq_single r fun r' hr' => by simp [hinj.eq_iff, hr'.symm]]
      simp only [↓reduceIte, PMF.uniformOfFintype_apply, rsadesc_card_units, le_refl]
    · exact le_of_eq_of_le (tsum_eq_zero_iff.mpr fun r => ite_eq_right fun h => hx ⟨r, h.symm⟩)
        bot_le
  | _ => simp [shamirActiveReq] at hreq

private def toProgState {N : ℕ} (st : ShamirOracleState N) :
    List (List Bool × List Bool) × ShamirProgLog N :=
  (st.h2Table, (st.h1Table, st.extractLog, st.signLog))

private def ofProgState {N : ℕ} (s : List (List Bool × List Bool) × ShamirProgLog N) :
    ShamirOracleState N :=
  ⟨s.2.1, s.1, s.2.2.1, s.2.2.2⟩

private noncomputable abbrev shamirLazyH (w : ℕ) (desc : RSADesc) :=
  lazyProgramHandler (BitString.uniformList w) shamirActiveReq (shamirInactive desc)
    (fun _ => PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (shamirPoint desc) (shamirProgFinish desc)

private noncomputable abbrev shamirOverwriteH (w : ℕ) (desc : RSADesc) :=
  overwriteProgramHandler (BitString.uniformList w) shamirActiveReq (shamirInactive desc)
    (fun _ => PMF.uniformOfFintype (ZMod desc.modulus)ˣ) (shamirPoint desc) (shamirProgFinish desc)

private theorem shamirTouchOracle_eq_lazyProgram {w : ℕ} {desc : RSADesc}
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (st : ShamirOracleState desc.modulus) :
    ((interpret (touchSignOracle w desc) prog).run st).map (fun p => (p.1, toProgState p.2)) =
      ProbOracleComp.runWith (shamirLazyH w desc) (expandShamirProg prog) (toProgState st) := by
  rw [expandShamirProg, ProbOracleComp.runWith_interpret, runWith_eq_run_interpret]
  refine OracleComp.run_interpret_map_state (touchSignOracle w desc) _ toProgState ?_ prog st
  intro ⟨op, word⟩ s
  cases op <;> simp only [expandShamirHandler, interp_norm, pmf_norm]
  · simp [touchSignOracle, uniformSignOracle, realShamirOracle, shamirLazyH, lazyProgramHandler,
      shamirActiveReq, shamirInactive, toProgState, pmf_norm]
  · simp [touchSignOracle, shamirLazyH, lazyProgramHandler, shamirActiveReq, shamirInactive,
      realH2Query, touchH1, toProgState, PMF.map, Function.comp_def]
  · simp [touchSignOracle, uniformSignOracle, realShamirOracle, shamirLazyH, lazyProgramHandler,
      shamirActiveReq, shamirInactive, toProgState, pmf_norm]
  · simp [touchSignOracle, uniformSignOracle, shamirLazyH, lazyProgramHandler, shamirActiveReq,
      shamirInactive, shamirPoint, shamirProgFinish, realH2Query, toProgState, pmf_norm]

private theorem hop3_closeTo_overwrite {w : ℕ} {desc : RSADesc}
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    {B : ℕ} (hB : IsQueryBounded prog B) :
    CloseTo
      (((interpret (touchSignOracle w desc) prog).run ⟨[], [], [], []⟩).bind
        fun p => shamirFinishCheck w desc p.1 p.2)
      ((ProbOracleComp.runWith (shamirOverwriteH w desc) (expandShamirProg prog)
        ([], ([], [], []))).bind fun p => shamirFinishCheck w desc p.1 (ofProgState p.2))
      (((2 * B) * B + (2 * B).choose 2 : ℕ) * (desc.totient : ℝ≥0∞)⁻¹) := by
  have hlhs : (((interpret (touchSignOracle w desc) prog).run ⟨[], [], [], []⟩).bind
      fun p => shamirFinishCheck w desc p.1 p.2) =
      (((interpret (touchSignOracle w desc) prog).run ⟨[], [], [], []⟩).map
        (fun p => (p.1, toProgState p.2))).bind
        fun p => shamirFinishCheck w desc p.1 (ofProgState p.2) := by
    rw [PMF.bind_map]
    rfl
  rw [hlhs, shamirTouchOracle_eq_lazyProgram prog ⟨[], [], [], []⟩]
  have hReq := isCostBounded_expandShamirProg (N := desc.modulus) 1 0 2 (by omega) (by omega)
    (by omega) prog hB
  have hH2 : IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ : ShamirProgReq desc.modulus => 0) (fun _ : List Bool => 1)))
      (expandShamirProg prog) B := by
    simpa only [one_mul] using isCostBounded_expandShamirProg (N := desc.modulus) 0 1 1 (by omega)
      (by omega) (by omega) prog hB
  dsimp only [shamirLazyH, shamirOverwriteH]
  ro_reprogram using [shamirPoint_minEnt desc, hReq, hH2]

/-! ### Game hop 4: reindexing `H₁` via `u ↦ u ^ e` and witness-indistinguishable signing -/

private theorem realH1Query_map_pow_e (desc : RSADesc) (k : List Bool)
    (h1 : List (List Bool × (ZMod desc.modulus)ˣ)) :
    (realH1Query desc.modulus k h1).map
        (fun p => (p.1 ^ desc.e, p.2.map (Prod.map id (· ^ desc.e)))) =
      realH1Query desc.modulus k (h1.map (Prod.map id (· ^ desc.e))) := by
  have hcompute : ∀ _ : List Bool, PMF.uniformOfFintype (ZMod desc.modulus)ˣ =
      (fun u : (ZMod desc.modulus)ˣ => u ^ desc.e) <$> PMF.uniformOfFintype _ := fun _ => by
    rw [PMF.monad_map_eq_map]
    exact (PMF.uniformOfFintype_map_equiv (Equiv.ofBijective _ (rsaEval_bijective_units desc))).symm
  have hprod : (Prod.map id (fun u : (ZMod desc.modulus)ˣ => u ^ desc.e)) =
      fun entry : List Bool × (ZMod desc.modulus)ˣ => (entry.1, entry.2 ^ desc.e) := rfl
  simpa only [realH1Query, hprod, PMF.monad_map_eq_map, Function.Embedding.refl_apply] using
    (memoize_map (Function.Embedding.refl (List Bool)) (fun u : (ZMod desc.modulus)ˣ => u ^ desc.e)
      (fun _ => PMF.uniformOfFintype _) (fun _ => PMF.uniformOfFintype _) hcompute k h1)

private theorem touchH1_map_pow_e (desc : RSADesc) (k : List Bool)
    (h1 : List (List Bool × (ZMod desc.modulus)ˣ)) :
    (touchH1 desc.modulus k h1).map (List.map (Prod.map id (· ^ desc.e))) =
      touchH1 desc.modulus k (h1.map (Prod.map id (· ^ desc.e))) := by
  simp only [touchH1, PMF.map_comp, Function.comp_def]
  rw [← realH1Query_map_pow_e]
  simp only [PMF.map_comp, Function.comp_def]

/-- Simulated 4-channel oracle after Hops 1–4: stores `u` in `H₁`, serves `u ^ e` on `hashId`,
pre-touches `H₁` on `hashMsg`, extracts `u` directly, and programs `H₂` via `simSignCoreWord`. -/
@[expose] noncomputable def simOverwriteOracle (w : ℕ) (desc : RSADesc)
    (req : ShamirOracleOp × List Bool) :
    StateT (ShamirOracleState desc.modulus) PMF (List Bool) :=
  fun st =>
    match req.1 with
    | .hashId => do
      let (u, h1') ← realH1Query desc.modulus req.2 st.h1Table
      return (encNat (zmodUnitToNat (u ^ desc.e)), { st with h1Table := h1' })
    | .hashMsg => do
      let h1' ← touchH1 desc.modulus (idOfHashPoint req.2) st.h1Table
      let (chBits, h2') ← realH2Query w req.2 st.h2Table
      return (chBits, { st with h1Table := h1', h2Table := h2' })
    | .extract => do
      let (u, h1') ← realH1Query desc.modulus req.2 st.h1Table
      return (encNat (zmodUnitToNat u),
        ShamirOracleState.mk h1' st.h2Table (req.2 :: st.extractLog) st.signLog)
    | .sign => do
      let im := (Decoder.bits.pair Decoder.bits).decode req.2
      let (u, h1') ← realH1Query desc.modulus im.1 st.h1Table
      let r ← PMF.uniformOfFintype (ZMod desc.modulus)ˣ
      let chBits ← BitString.uniformList w
      let sig := simSignCoreWord desc.modulus desc.e (zmodUnitToNat (u ^ desc.e))
        (zmodUnitToNat r) (challengeVal chBits)
      let pt := hashPoint im.1 (decodeSig sig).1 im.2
      return (sig,
        ShamirOracleState.mk h1' ((pt, chBits) :: st.h2Table) st.extractLog (im :: st.signLog))

/-- Final verification check paired with `simOverwriteOracle` (evaluating `H₁(id)` at `u ^ e`). -/
@[expose] noncomputable def shamirSimFinishCheck (w : ℕ) (desc : RSADesc) :
    List Bool × List Bool × List Bool → ShamirOracleState desc.modulus → Game
  | (id, msg, sig), st => do
    let (u, _) ← realH1Query desc.modulus id st.h1Table
    let pt := hashPoint id (decodeSig sig).1 msg
    let (chBits, _) ← realH2Query w pt st.h2Table
    return verifyWord desc.publicKey (zmodUnitToNat (u ^ desc.e)) (challengeVal chBits) sig &&
      !(st.extractLog.contains id) && !(st.signLog.contains (id, msg))

private def mapStatePowE (desc : RSADesc) (st : ShamirOracleState desc.modulus) :
    List (List Bool × List Bool) × ShamirProgLog desc.modulus :=
  (st.h2Table, (st.h1Table.map (Prod.map id (· ^ desc.e)), st.extractLog, st.signLog))

private theorem simOverwrite_step {w : ℕ} (desc : RSADesc) (he2 : 2 ≤ desc.e)
    (hw : 2 ^ w < desc.e.minFac) (req : ShamirOracleOp × List Bool)
    (st : ShamirOracleState desc.modulus) :
    ((simOverwriteOracle w desc req st).map (fun p => (p.1, mapStatePowE desc p.2))) =
      ProbOracleComp.runWith (shamirOverwriteH w desc) (expandShamirHandler desc.modulus req)
        (mapStatePowE desc st) := by
  rw [ProbOracleComp.runWith, runWith_eq_run_interpret]
  rcases req with ⟨op, word⟩
  cases op <;> simp only [expandShamirHandler, interp_norm, pmf_norm] <;>
    simp only [simOverwriteOracle, shamirOverwriteH, overwriteProgramHandler, shamirActiveReq,
      shamirInactive, Bool.false_eq_true, ↓reduceDIte, mapStatePowE, StateT.run, pmf_norm]
  · rw [← realH1Query_map_pow_e desc word st.h1Table, PMF.bind_map]
    rfl
  · rw [← touchH1_map_pow_e desc (idOfHashPoint word) st.h1Table, PMF.bind_map]
    simp only [realH2Query, pmf_norm]
    exact congrArg (PMF.bind _) (funext fun _ => by simp [PMF.map, Function.comp_def])
  · rw [← realH1Query_map_pow_e desc word st.h1Table, PMF.bind_map]
    exact congrArg (PMF.bind _) (funext fun p => by simp [extractKeyWord_eq_zpow, pow_e_inv])
  · set im := (Decoder.bits.pair Decoder.bits).decode word
    rw [← realH1Query_map_pow_e desc im.1 st.h1Table, PMF.bind_map]
    simp only [pmf_norm]
    refine congrArg (PMF.bind _) (funext fun p => ?_)
    pmf_hoist (BitString.uniformList w)
    refine Probability.PMF.bind_congr_on_support _ _ _ fun chBits hch => ?_
    obtain ⟨v, hv⟩ : ∃ x : Fin w → Bool, List.ofFn x = chBits := by
      simpa [BitString.uniformList] using hch
    have hcop : (challengeVal chBits).Coprime desc.e := coprime_challengeVal (by simp [← hv]) hw
    have hsk : extractKeyWord desc (zmodUnitToNat (p.1 ^ desc.e)) = zmodUnitToNat p.1 := by
      rw [extractKeyWord_eq_zpow, pow_e_inv]
    have hwrap := congrArg (PMF.map fun sig =>
      (sig, (hashPoint im.1 (decodeSig sig).1 im.2, chBits) :: st.h2Table,
        (p.2.map (Prod.map id (· ^ desc.e)), st.extractLog, im :: st.signLog)))
      (pmf_simSignCoreWord_eq_signCoreWord desc he2 hcop p.1)
    have hsig : ∀ r : (ZMod desc.modulus)ˣ, (decodeSig (signCoreWord desc.modulus desc.e
        (zmodUnitToNat p.1) (zmodUnitToNat r) (challengeVal chBits))).1 =
        commitWord desc.modulus desc.e (zmodUnitToNat r) := fun r => by
      simp [signCoreWord, decodeSig_encodeSig]
    simpa only [shamirPoint, shamirProgFinish, hsk, PMF.map, pmf_norm, hsig] using hwrap

private theorem hop4_eq_simSign {w : ℕ} (desc : RSADesc) (he2 : 2 ≤ desc.e)
    (hw : 2 ^ w < desc.e.minFac)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (st : ShamirOracleState desc.modulus) :
    ((interpret (simOverwriteOracle w desc) prog).run st).bind
        (fun p => shamirSimFinishCheck w desc p.1 p.2) =
      ((ProbOracleComp.runWith (shamirOverwriteH w desc) (expandShamirProg prog)
        (mapStatePowE desc st)).bind fun p => shamirFinishCheck w desc p.1 (ofProgState p.2)) := by
  have hrun : ((interpret (simOverwriteOracle w desc) prog).run st).map
        (fun p => (p.1, mapStatePowE desc p.2)) =
      ProbOracleComp.runWith (shamirOverwriteH w desc) (expandShamirProg prog)
        (mapStatePowE desc st) := by
    rw [expandShamirProg, ProbOracleComp.runWith_interpret, runWith_eq_run_interpret]
    exact OracleComp.run_interpret_map_state (simOverwriteOracle w desc) _ (mapStatePowE desc)
      (fun req s => by
        simpa only [ProbOracleComp.runWith, runWith_eq_run_interpret] using
          simOverwrite_step desc he2 hw (w := w) req s) prog st
  rw [← hrun, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨id, msg, sig⟩, s⟩ => ?_)
  simp only [shamirSimFinishCheck, shamirFinishCheck, mapStatePowE, ofProgState, pmf_norm]
  rw [← realH1Query_map_pow_e desc id s.h1Table, PMF.bind_map]
  rfl

private theorem rsaDesc_totient_inv_le {n : ℕ} (desc : RSADesc) (hpn : n ≤ desc.p.size) :
    (desc.totient : ℝ≥0∞)⁻¹ ≤ (4 : ℝ≥0∞) / 2 ^ n := by
  have hnat : 2 ^ n ≤ 4 * desc.totient := by
    rcases le_or_gt n 2 with hn | hn
    · exact (Nat.pow_le_pow_right (by norm_num) hn).trans
        (Nat.le_mul_of_pos_right 4 (le_of_lt desc.totient_gt_one))
    · have hp : 2 ^ (n - 1) ≤ desc.p := Nat.lt_size.mp (by omega)
      have hpow2 : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
      have hsub : 2 ^ (n - 2) ≤ desc.p - 1 := by
        have : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
        omega
      have hqt : 1 ≤ desc.q - 1 := Nat.sub_pos_of_lt desc.hq.two_le
      calc 2 ^ n = 2 ^ ((n - 2) + 2) := by congr 1; omega
        _ = 4 * 2 ^ (n - 2) := by rw [pow_add]; ring
        _ ≤ 4 * ((desc.p - 1) * (desc.q - 1)) := Nat.mul_le_mul_left 4 <| by
            simpa only [mul_one] using Nat.mul_le_mul hsub hqt
  rw [ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ two_ne_zero))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)),
    mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff_le_mul
      (Or.inl (Nat.cast_ne_zero.mpr (lt_trans zero_lt_one desc.totient_gt_one).ne'))
      (Or.inl (ENNReal.natCast_ne_top _))]
  exact_mod_cast hnat

/-- Combined game hops 1–4 for a fixed RSA key `desc`: bounds the statistical distance between the
real adaptive game execution and the simulated overwrite execution `simOverwriteOracle`. -/
theorem hop1to4_closeTo_desc {n w B : ℕ} (desc : RSADesc)
    (hpn : n ≤ desc.p.size) (hqn : n ≤ desc.q.size) (hw : 2 ^ w < desc.e.minFac)
    (prog : OracleComp RawShamirSpec (List Bool × List Bool × List Bool))
    (hB : IsQueryBounded prog B) :
    CloseTo
      (((interpret (realShamirOracle n w desc) prog).run ⟨[], [], [], []⟩).bind
        fun p => shamirFinishCheck w desc p.1 p.2)
      (((interpret (simOverwriteOracle w desc) prog).run ⟨[], [], [], []⟩).bind
        fun p => shamirSimFinishCheck w desc p.1 p.2)
      ((B : ℝ≥0∞) * (5 / 2 ^ n : ℝ≥0∞) +
        (((2 * B) * B + (2 * B).choose 2 : ℕ) : ℝ≥0∞) * (4 / 2 ^ n : ℝ≥0∞)) := by
  have h1 : CloseTo
      (((interpret (realShamirOracle n w desc) prog).run ⟨[], [], [], []⟩).bind
        fun p => shamirFinishCheck w desc p.1 p.2)
      (((interpret (touchSignOracle w desc) prog).run ⟨[], [], [], []⟩).bind
        fun p => shamirFinishCheck w desc p.1 p.2)
      ((B : ℝ≥0∞) * (5 / 2 ^ n : ℝ≥0∞)) := by
    rw [← hop2_eq_touchSignOracle prog ⟨[], [], [], []⟩]
    simpa only [add_zero] using
      (hop1_closeTo_uniformSign desc hpn hqn prog hB ⟨[], [], [], []⟩).bind
        fun _ _ => CloseTo.refl _
  have h3 := hop3_closeTo_overwrite (w := w) (desc := desc) prog hB
  have h4 := hop4_eq_simSign desc (minFac_lt_implies_two_le_e desc hw) hw prog ⟨[], [], [], []⟩
  dsimp only [mapStatePowE, List.map] at h4
  rw [← h4] at h3
  exact (h1.trans h3).mono (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (rsaDesc_totient_inv_le desc hpn) zero_le))

end Cslib.Crypto.ShamirIBS.Internal
