/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.AuthGMWFromHComAnd.HComMulKernel
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.OfFnGetD
import CslibFrontier.Languages.Probabilistic.Oracle.Lens.Uniform
import CslibFrontier.Tactic.UniformRelabel

/-!
# Corrupt-Party-`1` Kernel, Invariant, and Budget for `hComMulProtocol`

Sets up the statistical simulation kernel, per-session invariant, and error budget for the static
corruption case `0 ∉ C ∧ 1 ∈ C`.

## Main definitions

* `C1SubCoins`, `C1CoinSpace`, `c1LensR`, `c1LensSub`, `c1LensU0`, `c1LensR1`, `c1LensR2`,
  `c1LensU1`, `c1LensU2`, `packSubCoins`: hidden coin space and single-hop lenses for party `0`.
* `c1BitC`, `c1BitV`, `c1ExtractV`, `c1OTDeliv`, `c1ChalConsist`, `c1Chal2Good`: bank-`1`
  accessors, OT delivery view, linear-check consistency, and Sub-check 2 soundness predicate.
* `c1EffR`, `c1EffMR`, `c1EffU0`, `c1EffMU`, `c1Eff`, `c1Kernel`: effective coins and kernel.
* `C1SessInv`, `P0SameAt`, `C1OTInv`, `C1Bank0Supp`, `C1Inv`, `c1BudgetCount`, `c1Budget`:
  invariants and error budget bounded by `c * (κ + 1) * 2⁻¹ ^ (κ + 1)`.

## Main results

* `resample_subCoins`: 5-coordinate `startOT0` resampling lemma.
* `c1LensSub_set_snd_ne`, `c1EffR_set_c1LensSub`, `c1EffU0_set_sub`, `c1Eff_set_sub`,
  `c1Eff_set_u0`, `c1Eff_set_u1`, `c1Eff_set_u2`: sub-session coin-frame and congruence lemmas.
* `c1_select_eq_vs`: agreement of selected real OT message with delivered corrupt-`1` output.
* `C1SessInv.deliv_false_of_beaverU_none`, `C1SessInv.deliv_false_of_sessOk_none`,
  `C1SessInv.frame`, `C1Inv.init`, `C1Inv.toMulOutAgree`, `C1Inv.eff_eq_of_same`, `C1Inv.abort0`:
  invariant construction, monotonicity, and framing lemmas.
* `c1Budget_init_le`, `c1Budget_chal2_drop`, `verifyB2SimPure_passed_imp`: error-budget bounds
  and Sub-check 2 helper.
-/

public section

namespace Cslib.Crypto.Protocols.UC

open Cslib.BitString Cslib.Probability
open scoped ENNReal

/-! ### Honest party-`0` hidden coin space `C1CoinSpace` -/

/-- Per-sub-session virtual coins `(u0, r1, r2, u1, u2)` of honest party `0`. -/
structure C1SubCoins (K : ℕ) : Type where
  /-- Base output mask `u₀`. -/
  u0 : Bool
  /-- Sub-check 1 `r`-mask row. -/
  r1 : Fin K → Bool
  /-- Sub-check 2 `r`-mask row. -/
  r2 : Fin K → Bool
  /-- Sub-check 1 `u`-mask row. -/
  u1 : Fin K → Bool
  /-- Sub-check 2 `u`-mask row. -/
  u2 : Fin K → Bool

namespace C1SubCoins

/-- Coordinatewise equivalence with a 5-tuple of Boolean vectors, yielding `Fintype`. -/
@[expose] def equivProd (K : ℕ) :
    C1SubCoins K ≃ Bool × (Fin K → Bool) × (Fin K → Bool) × (Fin K → Bool) × (Fin K → Bool) where
  toFun s := (s.u0, s.r1, s.r2, s.u1, s.u2)
  invFun
    | (u0, r1, r2, u1, u2) => ⟨u0, r1, r2, u1, u2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (K : ℕ) : Fintype (C1SubCoins K) := Fintype.ofEquiv _ (equivProd K).symm

instance (K : ℕ) : Nonempty (C1SubCoins K) :=
  ⟨⟨false, fun _ => false, fun _ => false, fun _ => false, fun _ => false⟩⟩

@[ext] theorem ext {K : ℕ} {a b : C1SubCoins K}
    (hu0 : a.u0 = b.u0) (hr1 : a.r1 = b.r1) (hr2 : a.r2 = b.r2)
    (hu1 : a.u1 = b.u1) (hu2 : a.u2 = b.u2) : a = b := by
  cases a
  cases b
  subst hu0 hr1 hr2 hu1 hu2
  rfl

/-- Single-hop field lens focusing on `C1SubCoins.u0`. -/
@[expose] def u0Lens (K : ℕ) : StateLens (C1SubCoins K) Bool where
  get s := s.u0
  set s x := { s with u0 := x }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Single-hop field lens focusing on `C1SubCoins.r1`. -/
@[expose] def r1Lens (K : ℕ) : StateLens (C1SubCoins K) (Fin K → Bool) where
  get s := s.r1
  set s x := { s with r1 := x }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Single-hop field lens focusing on `C1SubCoins.r2`. -/
@[expose] def r2Lens (K : ℕ) : StateLens (C1SubCoins K) (Fin K → Bool) where
  get s := s.r2
  set s x := { s with r2 := x }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Single-hop field lens focusing on `C1SubCoins.u1`. -/
@[expose] def u1Lens (K : ℕ) : StateLens (C1SubCoins K) (Fin K → Bool) where
  get s := s.u1
  set s x := { s with u1 := x }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

/-- Single-hop field lens focusing on `C1SubCoins.u2`. -/
@[expose] def u2Lens (K : ℕ) : StateLens (C1SubCoins K) (Fin K → Bool) where
  get s := s.u2
  set s x := { s with u2 := x }
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl

end C1SubCoins

/-- Hidden coin space for honest party `0` when `0 ∉ C ∧ 1 ∈ C`. -/
abbrev C1CoinSpace (c κ : ℕ) : Type :=
  Fin c → Bool × (Fin (mulCheckReps κ) → C1SubCoins (mulCheckReps κ))

/-- Lens selecting session `m`'s hidden base mask bit `R`. -/
@[expose] def c1LensR (c κ : ℕ) (m : Fin c) : StateLens (C1CoinSpace c κ) Bool :=
  (StateLens.funUpdate m).comp (StateLens.fst _ _)

/-- Lens selecting sub-session `(m, j)`'s five-field OT mask record. -/
@[expose] def c1LensSub (c κ : ℕ) (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (C1CoinSpace c κ) (C1SubCoins (mulCheckReps κ)) :=
  ((StateLens.funUpdate m).comp (StateLens.snd _ _)).comp (StateLens.funUpdate j)

/-- Lens selecting sub-session `(m, j)`'s hidden base output mask bit `u₀`. -/
@[expose] def c1LensU0 (c κ : ℕ) (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (C1CoinSpace c κ) Bool :=
  (c1LensSub c κ m j).comp (C1SubCoins.u0Lens (mulCheckReps κ))

/-- Lens selecting sub-session `(m, j)`'s Sub-check 1 `r`-mask row. -/
@[expose] def c1LensR1 (c κ : ℕ) (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (C1CoinSpace c κ) (Fin (mulCheckReps κ) → Bool) :=
  (c1LensSub c κ m j).comp (C1SubCoins.r1Lens (mulCheckReps κ))

/-- Lens selecting sub-session `(m, j)`'s Sub-check 2 `r`-mask row. -/
@[expose] def c1LensR2 (c κ : ℕ) (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (C1CoinSpace c κ) (Fin (mulCheckReps κ) → Bool) :=
  (c1LensSub c κ m j).comp (C1SubCoins.r2Lens (mulCheckReps κ))

/-- Lens selecting sub-session `(m, j)`'s Sub-check 1 `u`-mask row. -/
@[expose] def c1LensU1 (c κ : ℕ) (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (C1CoinSpace c κ) (Fin (mulCheckReps κ) → Bool) :=
  (c1LensSub c κ m j).comp (C1SubCoins.u1Lens (mulCheckReps κ))

/-- Lens selecting sub-session `(m, j)`'s Sub-check 2 `u`-mask row. -/
@[expose] def c1LensU2 (c κ : ℕ) (m : Fin c) (j : Fin (mulCheckReps κ)) :
    StateLens (C1CoinSpace c κ) (Fin (mulCheckReps κ) → Bool) :=
  (c1LensSub c κ m j).comp (C1SubCoins.u2Lens (mulCheckReps κ))

/-- Pack raw `(rMasks, uMasks)` lists of lengths `2K` and `2K + 1` into `C1SubCoins K`. -/
@[expose] def packSubCoins (K : ℕ) (rMasks uMasks : List Bool) : C1SubCoins K where
  u0 := uMasks.getD 0 false
  r1 t := rMasks.getD t.val false
  r2 t := rMasks.getD (K + t.val) false
  u1 t := uMasks.getD (t.val + 1) false
  u2 t := uMasks.getD (K + t.val + 1) false

/-- Resampling a `C1SubCoins K` coordinate from `uniformList (2 * K)` and `uniformList (2 * K + 1)`
preserves the uniform distribution on any finite coin space `Ω`. -/
theorem resample_subCoins {Ω β : Type} [Fintype Ω] [Nonempty Ω] {K : ℕ}
    (L : StateLens Ω (C1SubCoins K)) (k : Ω → PMF β) :
    (PMF.uniformOfFintype Ω).bind (fun ω =>
      (uniformList (2 * K)).bind fun rM =>
        (uniformList (2 * K + 1)).bind fun uM => k (L.set ω (packSubCoins K rM uM))) =
      (PMF.uniformOfFintype Ω).bind k := by
  let eqv : (Fin (2 * K) → Bool) × (Fin (2 * K + 1) → Bool) ≃ C1SubCoins K :=
    { toFun p :=
        { u0 := p.2 ⟨0, by omega⟩
          r1 t := p.1 ⟨t.val, by omega⟩
          r2 t := p.1 ⟨K + t.val, by omega⟩
          u1 t := p.2 ⟨t.val + 1, by omega⟩
          u2 t := p.2 ⟨K + t.val + 1, by omega⟩ }
      invFun s :=
        (fun i => if hi : i.val < K then s.r1 ⟨i.val, hi⟩ else s.r2 ⟨i.val - K, by omega⟩,
         fun i => if h0 : i.val = 0 then s.u0
           else if hi : i.val - 1 < K then s.u1 ⟨i.val - 1, hi⟩
           else s.u2 ⟨i.val - 1 - K, by omega⟩)
      left_inv p := by
        rcases p with ⟨fr, fu⟩
        refine Prod.ext (funext fun ⟨i, hi⟩ => ?_) (funext fun ⟨i, hi⟩ => ?_)
        · dsimp only
          split_ifs with h
          · rfl
          · exact congrArg fr (Fin.ext (by
              dsimp only
              omega))
        · dsimp only
          split_ifs with h0 h1
          · subst h0
            rfl
          · exact congrArg fu (Fin.ext (by
              dsimp only
              omega))
          · exact congrArg fu (Fin.ext (by
              dsimp only
              omega))
      right_inv s := by
        rcases s with ⟨u0, r1, r2, u1, u2⟩
        refine C1SubCoins.ext (by simp) (funext fun ⟨t, ht⟩ => by simp [ht])
          (funext fun ⟨t, ht⟩ => by simp [show ¬ K + t < K by omega])
          (funext fun ⟨t, ht⟩ => by simp [ht])
          (funext fun ⟨t, ht⟩ => by simp [show ¬ K + t < K by omega]) }
  have hpack : ∀ (fr : Fin (2 * K) → Bool) (fu : Fin (2 * K + 1) → Bool),
      packSubCoins K (List.ofFn fr) (List.ofFn fu) = eqv (fr, fu) := fun fr fu => by
    simp only [packSubCoins, eqv, Equiv.coe_fn_mk]
    exact C1SubCoins.ext (List.getD_ofFn_of_lt fu (by omega) false)
      (funext fun t => List.getD_ofFn_of_lt fr (by omega) false)
      (funext fun t => List.getD_ofFn_of_lt fr (by omega) false)
      (funext fun t => List.getD_ofFn_of_lt fu (by omega) false)
      (funext fun t => List.getD_ofFn_of_lt fu (by omega) false)
  simp only [uniformList, PMF.bind_map, Function.comp_def, hpack]
  have hinner : ∀ ω,
      (PMF.uniformOfFintype (Fin (2 * K) → Bool)).bind (fun fr =>
        (PMF.uniformOfFintype (Fin (2 * K + 1) → Bool)).bind fun fu => k (L.set ω (eqv (fr, fu)))) =
      (PMF.uniformOfFintype (C1SubCoins K)).bind (fun s => k (L.set ω s)) := fun ω => by
    relabel_uniform eqv
  simp_rw [hinner]
  exact L.uniform_bind_set k

/-! ### Bank-`1` accessors, OT delivery view, and effective coins -/

/-- Party `1`'s committed choice bit at `slotChoiceC c κ mId j` (defaulting to `false`). -/
@[expose] def c1BitC (c κ : ℕ) (hcom : HComAndState) (mId j : ℕ) : Bool :=
  ((hcom.hcom.bank 1).bits (slotChoiceC c κ mId j)).getD false

/-- Party `1`'s committed OT output bit at `slotRecvV c κ mId j t` (defaulting to `false`). -/
@[expose] def c1BitV (c κ : ℕ) (hcom : HComAndState) (mId j t : ℕ) : Bool :=
  ((hcom.hcom.bank 1).bits (slotRecvV c κ mId j t)).getD false

/-- Extracted corrupt-`1` output share given Beaver mask `d`. -/
@[expose] def c1ExtractV (c κ : ℕ) (hcom : HComAndState) (mId : ℕ) (d : Bool) : Bool :=
  let V1 := xorRange (fun j => c1BitV c κ hcom mId j 0) (mulCheckReps κ)
  let C1 := xorRange (fun j => c1BitC c κ hcom mId j) (mulCheckReps κ)
  V1 ^^ (d && C1)

/-- Delivered corrupt-receiver OT pair `(c', vs)` for session `(m, j)`, if delivered. -/
@[expose] def c1OTDeliv (sS : HComMulSimState) (m j : ℕ) : Option (Bool × List Bool) :=
  match sS.hyb.p0.req m with
  | some sp =>
    let st := sS.ot ⟨sp, m, j⟩
    if st.ot.delivered then
      match st.ot.receiverChoice, st.ot.senderMsgs with
      | some c', some msgs => some (c', msgs.select c')
      | _, _ => none
    else none
  | none => none

/-- Linear-check consistency between a delivered OT pair `(c', vs)` and cached `(es, ys, as)`. -/
@[expose] def c1ChalConsist (K vShift : ℕ) (c' : Bool) (vs es ys as : List Bool) : Prop :=
  ∀ t < K, as.getD t false =
    ((vs.getD (vShift + t + 1) false ^^ (es.getD t false && vs.getD 0 false)) ^^
      (ys.getD t false && c'))

/-- Post-`sendChal2` soundness predicate: either bank `1` cannot pass all `K` checks, or OT was
already delivered with `(c', vs[0]) = (c_com, v_com[0])`. -/
@[expose] def c1Chal2Good (c κ m j : ℕ) (sS : HComMulSimState) (es ys as : List Bool) : Prop :=
  (∃ t < mulCheckReps κ,
    as.getD t false ≠
      ((c1BitV c κ sS.hcom m j (mulCheckReps κ + t + 1) ^^
          (es.getD t false && c1BitV c κ sS.hcom m j 0)) ^^
        (ys.getD t false && c1BitC c κ sS.hcom m j))) ∨
  (∃ c' vs, c1OTDeliv sS m j = some (c', vs) ∧
    c' = c1BitC c κ sS.hcom m j ∧ vs.getD 0 false = c1BitV c κ sS.hcom m j 0)

/-- Effective `R` bit for honest party `0`. -/
@[expose] def c1EffR (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState)
    (ω : C1CoinSpace c κ) (m : ℕ) : Bool :=
  if hm : m < c then
    match sS.hyb.p0.beaverD m, sS.hyb.p0.req m with
    | some d, some sp => d ^^ ((sF.hcomAnd.hcom.bank 0).bits sp.idA).getD false
    | _, _ => (c1LensR c κ ⟨m, hm⟩).get ω
  else false

/-- Effective `rMasks` bit at index `t < 2K`. -/
@[expose] def c1EffMR (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState)
    (ω : C1CoinSpace c κ) (m j t : ℕ) : Bool :=
  let K := mulCheckReps κ
  if hm : m < c then
    if hj : j < K then
      if ht1 : t < K then
        match sS.chal1Data m j with
        | some (es, ys, _) => ys.getD t false ^^ (es.getD t false && c1EffR c κ sS sF ω m)
        | none => (c1LensR1 c κ ⟨m, hm⟩ ⟨j, hj⟩).get ω ⟨t, ht1⟩
      else if ht2 : t - K < K then
        match sS.chal2Data m j with
        | some (es, ys, _) =>
          ys.getD (t - K) false ^^ (es.getD (t - K) false && c1EffR c κ sS sF ω m)
        | none => (c1LensR2 c κ ⟨m, hm⟩ ⟨j, hj⟩).get ω ⟨t - K, ht2⟩
      else false
    else false
  else false

/-- Effective base mask `u₀^{(j)}`. -/
@[expose] def c1EffU0 (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState)
    (ω : C1CoinSpace c κ) (m j : ℕ) : Bool :=
  if hm : m < c then
    if hj : j < mulCheckReps κ then
      match c1OTDeliv sS m j with
      | some (c', vs) => vs.getD 0 false ^^ (c' && c1EffR c κ sS sF ω m)
      | none => (c1LensU0 c κ ⟨m, hm⟩ ⟨j, hj⟩).get ω
    else false
  else false

/-- Effective `uMasks` bit at index `t < 2K + 1`. -/
@[expose] def c1EffMU (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState)
    (ω : C1CoinSpace c κ) (m j : ℕ) : ℕ → Bool
  | 0 => c1EffU0 c κ sS sF ω m j
  | t + 1 =>
    let K := mulCheckReps κ
    if hm : m < c then
      if hj : j < K then
        if ht1 : t < K then
          match sS.chal1Data m j with
          | some (es, _, as) => as.getD t false ^^ (es.getD t false && c1EffU0 c κ sS sF ω m j)
          | none =>
            match c1OTDeliv sS m j with
            | some (c', vs) => vs.getD (t + 1) false ^^ (c' && c1EffMR c κ sS sF ω m j t)
            | none => (c1LensU1 c κ ⟨m, hm⟩ ⟨j, hj⟩).get ω ⟨t, ht1⟩
        else if ht2 : t - K < K then
          match sS.chal2Data m j with
          | some (es, _, as) =>
            as.getD (t - K) false ^^ (es.getD (t - K) false && c1EffU0 c κ sS sF ω m j)
          | none =>
            match c1OTDeliv sS m j with
            | some (c', vs) => vs.getD (t + 1) false ^^ (c' && c1EffMR c κ sS sF ω m j t)
            | none => (c1LensU2 c κ ⟨m, hm⟩ ⟨j, hj⟩).get ω ⟨t - K, ht2⟩
        else false
      else false
    else false

/-- Effective coin bundle for `0 ∉ C ∧ 1 ∈ C`. -/
@[expose] def c1Eff (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState)
    (ω : C1CoinSpace c κ) : MulEff where
  r := c1EffR c κ sS sF ω
  mR := c1EffMR c κ sS sF ω
  mU := c1EffMU c κ sS sF ω

/-- Simulation kernel for `0 ∉ C ∧ 1 ∈ C`. -/
@[expose] noncomputable def c1Kernel (c κ : ℕ) (C : Finset (Fin 2)) :
    HComMulSimState × HComMulState → PMF HComMulRealState :=
  mkKernel c κ C (c1Eff c κ)

private theorem c1EffR_eq_of_fst {c κ : ℕ} (sS : HComMulSimState) (sF : HComMulState)
    {ω' ω : C1CoinSpace c κ} (hR : ∀ m', (ω' m').1 = (ω m').1) (m : ℕ) :
    c1EffR c κ sS sF ω' m = c1EffR c κ sS sF ω m := by
  dsimp only [c1EffR, c1LensR, StateLens.comp, StateLens.funUpdate, StateLens.fst]
  split_ifs with hm
  · simp only [hR ⟨m, hm⟩]
  · rfl

private theorem c1LensSub_set_fst {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : C1CoinSpace c κ) (s : C1SubCoins (mulCheckReps κ)) (m' : Fin c) :
    ((c1LensSub c κ m j).set ω s m').1 = (ω m').1 := by
  dsimp only [c1LensSub, StateLens.comp, StateLens.funUpdate, StateLens.snd]
  by_cases h : m' = m <;> simp [h]

/-- Writing through `c1LensSub` at `(m, j)` leaves every other sub-session `(m', k')` unchanged.
-/
theorem c1LensSub_set_snd_ne {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : C1CoinSpace c κ) (s : C1SubCoins (mulCheckReps κ))
    {m' : Fin c} {k' : Fin (mulCheckReps κ)} (hne : (m', k') ≠ (m, j)) :
    ((c1LensSub c κ m j).set ω s m').2 k' = (ω m').2 k' := by
  dsimp only [c1LensSub, StateLens.comp, StateLens.funUpdate, StateLens.snd]
  by_cases hm' : m' = m
  · subst hm'
    have hk' : k' ≠ j := fun he => hne (by rw [he])
    simp [hk']
  · simp [hm']

private theorem c1LensSub_get_set_self {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (ω : C1CoinSpace c κ) (s : C1SubCoins (mulCheckReps κ)) :
    ((c1LensSub c κ m j).set ω s m).2 j = s :=
  (c1LensSub c κ m j).get_set ω s

/-- Writing through `c1LensSub` preserves `c1EffR` everywhere. -/
theorem c1EffR_set_c1LensSub {c κ : ℕ} (m : Fin c) (j : Fin (mulCheckReps κ))
    (sS : HComMulSimState) (sF : HComMulState)
    (ω : C1CoinSpace c κ) (s : C1SubCoins (mulCheckReps κ)) (m' : ℕ) :
    c1EffR c κ sS sF ((c1LensSub c κ m j).set ω s) m' = c1EffR c κ sS sF ω m' :=
  c1EffR_eq_of_fst sS sF (c1LensSub_set_fst m j ω s) m'

private theorem c1EffU0_eq_of_sub {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} (sF : HComMulState) {ω' ω : C1CoinSpace c κ}
    (hR : ∀ m', (ω' m').1 = (ω m').1)
    (hoth : ∀ m' k', (m', k') ≠ (⟨mId, hm⟩, ⟨j, hj⟩) → (ω' m').2 k' = (ω m').2 k')
    (hu0 : (c1OTDeliv sS mId j).isSome = true ∨
      ((ω' ⟨mId, hm⟩).2 ⟨j, hj⟩).u0 = ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).u0)
    (m k : ℕ) :
    c1EffU0 c κ sS sF ω' m k = c1EffU0 c κ sS sF ω m k := by
  dsimp only [c1EffU0, c1LensU0, c1LensSub, C1SubCoins.u0Lens, StateLens.comp,
    StateLens.funUpdate, StateLens.snd]
  by_cases hm' : m < c <;> by_cases hk' : k < mulCheckReps κ <;>
    simp only [hm', hk', ↓reduceDIte, c1EffR_eq_of_fst sS sF hR]
  by_cases hmk : (⟨m, hm'⟩, ⟨k, hk'⟩) = ((⟨mId, hm⟩ : Fin c), (⟨j, hj⟩ : Fin _))
  · cases hmk
    rcases hu0 with hdel | hEq
    · rcases Option.isSome_iff_exists.mp hdel with ⟨p, hp⟩
      simp only [hp]
    · simp only [hEq]
  · simp only [hoth _ _ hmk]

/-- Overwriting a `C1SubCoins` coordinate other than `u0` preserves `c1EffU0`. -/
theorem c1EffU0_set_sub {c κ mId j : ℕ} {α : Type*} (hm : mId < c) (hj : j < mulCheckReps κ)
    (L : StateLens (C1SubCoins (mulCheckReps κ)) α) (hu0 : ∀ s x, (L.set s x).u0 = s.u0)
    (sS : HComMulSimState) (sF : HComMulState) (ω : C1CoinSpace c κ) (x : α) (m k : ℕ) :
    c1EffU0 c κ sS sF (((c1LensSub c κ ⟨mId, hm⟩ ⟨j, hj⟩).comp L).set ω x) m k =
      c1EffU0 c κ sS sF ω m k :=
  c1EffU0_eq_of_sub hm hj sF
    (c1LensSub_set_fst ⟨mId, hm⟩ ⟨j, hj⟩ ω _)
    (fun _ _ hne => c1LensSub_set_snd_ne ⟨mId, hm⟩ ⟨j, hj⟩ ω _ hne)
    (Or.inr ((congrArg C1SubCoins.u0
      (c1LensSub_get_set_self ⟨mId, hm⟩ ⟨j, hj⟩ ω _)).trans (hu0 _ x))) m k

private theorem c1Eff_eq_of_sub {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} (sF : HComMulState) {ω' ω : C1CoinSpace c κ}
    (hR : ∀ m', (ω' m').1 = (ω m').1)
    (hoth : ∀ m' k', (m', k') ≠ (⟨mId, hm⟩, ⟨j, hj⟩) → (ω' m').2 k' = (ω m').2 k')
    (hu0 : (c1OTDeliv sS mId j).isSome = true ∨
      ((ω' ⟨mId, hm⟩).2 ⟨j, hj⟩).u0 = ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).u0)
    (hr1 : (sS.chal1Data mId j).isSome = true ∨
      ((ω' ⟨mId, hm⟩).2 ⟨j, hj⟩).r1 = ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).r1)
    (hr2 : (sS.chal2Data mId j).isSome = true ∨
      ((ω' ⟨mId, hm⟩).2 ⟨j, hj⟩).r2 = ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).r2)
    (hu1 : (sS.chal1Data mId j).isSome = true ∨ (c1OTDeliv sS mId j).isSome = true ∨
      ((ω' ⟨mId, hm⟩).2 ⟨j, hj⟩).u1 = ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).u1)
    (hu2 : (sS.chal2Data mId j).isSome = true ∨ (c1OTDeliv sS mId j).isSome = true ∨
      ((ω' ⟨mId, hm⟩).2 ⟨j, hj⟩).u2 = ((ω ⟨mId, hm⟩).2 ⟨j, hj⟩).u2) :
    c1Eff c κ sS sF ω' = c1Eff c κ sS sF ω := by
  have hRe := c1EffR_eq_of_fst sS sF hR
  have hU0e := c1EffU0_eq_of_sub hm hj sF hR hoth hu0
  have hMRe : ∀ m k t, c1EffMR c κ sS sF ω' m k t = c1EffMR c κ sS sF ω m k t := fun m k t => by
    dsimp only [c1EffMR, c1LensR1, c1LensR2, c1LensSub, C1SubCoins.r1Lens, C1SubCoins.r2Lens,
      StateLens.comp, StateLens.funUpdate, StateLens.snd]
    by_cases hm' : m < c <;> by_cases hk' : k < mulCheckReps κ <;>
      simp only [hm', hk', ↓reduceDIte, hRe]
    by_cases hmk : (⟨m, hm'⟩, ⟨k, hk'⟩) = ((⟨mId, hm⟩ : Fin c), (⟨j, hj⟩ : Fin _))
    · cases hmk
      by_cases ht1 : t < mulCheckReps κ
      · rcases hr1 with hc | hEq
        · rcases Option.isSome_iff_exists.mp hc with ⟨⟨_, _, _⟩, hd⟩
          simp only [ht1, ↓reduceDIte, hd]
        · simp only [ht1, ↓reduceDIte, hEq]
      · rcases hr2 with hc | hEq
        · rcases Option.isSome_iff_exists.mp hc with ⟨⟨_, _, _⟩, hd⟩
          simp only [ht1, ↓reduceDIte, hd]
        · simp only [ht1, ↓reduceDIte, hEq]
    · simp only [hoth _ _ hmk]
  ext m k t
  · exact hRe m
  · exact hMRe m k t
  · cases t with
    | zero => exact hU0e m k
    | succ t =>
      dsimp only [c1Eff, c1EffMU, c1LensU1, c1LensU2, c1LensSub, C1SubCoins.u1Lens,
        C1SubCoins.u2Lens, StateLens.comp, StateLens.funUpdate, StateLens.snd]
      by_cases hm' : m < c <;> by_cases hk' : k < mulCheckReps κ <;>
        simp only [hm', hk', ↓reduceDIte, hU0e, hMRe]
      by_cases hmk : (⟨m, hm'⟩, ⟨k, hk'⟩) = ((⟨mId, hm⟩ : Fin c), (⟨j, hj⟩ : Fin _))
      · cases hmk
        by_cases ht1 : t < mulCheckReps κ
        · rcases hu1 with hc | hdel | hEq
          · rcases Option.isSome_iff_exists.mp hc with ⟨⟨_, _, _⟩, hd⟩
            simp only [ht1, ↓reduceDIte, hd]
          · rcases Option.isSome_iff_exists.mp hdel with ⟨p, hp⟩
            simp only [ht1, ↓reduceDIte, hp]
          · simp only [ht1, ↓reduceDIte, hEq]
        · rcases hu2 with hc | hdel | hEq
          · rcases Option.isSome_iff_exists.mp hc with ⟨⟨_, _, _⟩, hd⟩
            simp only [ht1, ↓reduceDIte, hd]
          · rcases Option.isSome_iff_exists.mp hdel with ⟨p, hp⟩
            simp only [ht1, ↓reduceDIte, hp]
          · simp only [ht1, ↓reduceDIte, hEq]
      · simp only [hoth _ _ hmk]
  · rfl
  · rfl

/-- Overwriting a `C1SubCoins` coordinate via `c1LensSub.comp L` preserves `c1Eff` when each
coordinate is either left unchanged by `L` or masked by its corresponding
`chal1Data`/`chal2Data`/`c1OTDeliv` entry. -/
theorem c1Eff_set_sub {c κ mId j : ℕ} {α : Type*} (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} (sF : HComMulState)
    (L : StateLens (C1SubCoins (mulCheckReps κ)) α)
    (hu0 : (c1OTDeliv sS mId j).isSome = true ∨ ∀ s x, (L.set s x).u0 = s.u0)
    (hr1 : (sS.chal1Data mId j).isSome = true ∨ ∀ s x, (L.set s x).r1 = s.r1)
    (hr2 : (sS.chal2Data mId j).isSome = true ∨ ∀ s x, (L.set s x).r2 = s.r2)
    (hu1 : (sS.chal1Data mId j).isSome = true ∨ (c1OTDeliv sS mId j).isSome = true ∨
      ∀ s x, (L.set s x).u1 = s.u1)
    (hu2 : (sS.chal2Data mId j).isSome = true ∨ (c1OTDeliv sS mId j).isSome = true ∨
      ∀ s x, (L.set s x).u2 = s.u2)
    (ω : C1CoinSpace c κ) (x : α) :
    c1Eff c κ sS sF (((c1LensSub c κ ⟨mId, hm⟩ ⟨j, hj⟩).comp L).set ω x) =
      c1Eff c κ sS sF ω := by
  have hself : (((c1LensSub c κ ⟨mId, hm⟩ ⟨j, hj⟩).comp L).set ω x ⟨mId, hm⟩).2 ⟨j, hj⟩ =
      L.set ((c1LensSub c κ ⟨mId, hm⟩ ⟨j, hj⟩).get ω) x :=
    c1LensSub_get_set_self ⟨mId, hm⟩ ⟨j, hj⟩ ω _
  exact c1Eff_eq_of_sub hm hj sF
    (c1LensSub_set_fst ⟨mId, hm⟩ ⟨j, hj⟩ ω _)
    (fun _ _ hne => c1LensSub_set_snd_ne ⟨mId, hm⟩ ⟨j, hj⟩ ω _ hne)
    (hu0.imp_right fun h => (congrArg C1SubCoins.u0 hself).trans (h _ x))
    (hr1.imp_right fun h => (congrArg C1SubCoins.r1 hself).trans (h _ x))
    (hr2.imp_right fun h => (congrArg C1SubCoins.r2 hself).trans (h _ x))
    (hu1.imp_right fun h => h.imp_right fun h' => (congrArg C1SubCoins.u1 hself).trans (h' _ x))
    (hu2.imp_right fun h => h.imp_right fun h' => (congrArg C1SubCoins.u2 hself).trans (h' _ x))

/-- Overwriting `c1LensU0` at a delivered session preserves `c1Eff`. -/
theorem c1Eff_set_u0 {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} (sF : HComMulState) (hdel : (c1OTDeliv sS mId j).isSome = true)
    (ω : C1CoinSpace c κ) (x : Bool) :
    c1Eff c κ sS sF ((c1LensU0 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) = c1Eff c κ sS sF ω :=
  c1Eff_set_sub hm hj sF (C1SubCoins.u0Lens _) (Or.inl hdel) (Or.inr fun _ _ => rfl)
    (Or.inr fun _ _ => rfl) (Or.inr (Or.inl hdel)) (Or.inr (Or.inl hdel)) ω x

/-- Overwriting `c1LensU1` at a delivered session preserves `c1Eff`. -/
theorem c1Eff_set_u1 {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} (sF : HComMulState) (hdel : (c1OTDeliv sS mId j).isSome = true)
    (ω : C1CoinSpace c κ) (x : Fin (mulCheckReps κ) → Bool) :
    c1Eff c κ sS sF ((c1LensU1 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) = c1Eff c κ sS sF ω :=
  c1Eff_set_sub hm hj sF (C1SubCoins.u1Lens _) (Or.inr fun _ _ => rfl) (Or.inr fun _ _ => rfl)
    (Or.inr fun _ _ => rfl) (Or.inr (Or.inl hdel)) (Or.inr (Or.inl hdel)) ω x

/-- Overwriting `c1LensU2` at a delivered session preserves `c1Eff`. -/
theorem c1Eff_set_u2 {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    {sS : HComMulSimState} (sF : HComMulState) (hdel : (c1OTDeliv sS mId j).isSome = true)
    (ω : C1CoinSpace c κ) (x : Fin (mulCheckReps κ) → Bool) :
    c1Eff c κ sS sF ((c1LensU2 c κ ⟨mId, hm⟩ ⟨j, hj⟩).set ω x) = c1Eff c κ sS sF ω :=
  c1Eff_set_sub hm hj sF (C1SubCoins.u2Lens _) (Or.inr fun _ _ => rfl) (Or.inr fun _ _ => rfl)
    (Or.inr fun _ _ => rfl) (Or.inr (Or.inl hdel)) (Or.inr (Or.inl hdel)) ω x

/-- When OT `⟨sp, m, j⟩` is delivered with `(c', vs)` consistent with `chal1Data`/`chal2Data`,
selecting branch `c'` of the reconstructed real OT messages equals `vs`. -/
theorem c1_select_eq_vs {c κ m j : ℕ} {sS : HComMulSimState} {sF : HComMulState}
    {c' : Bool} {vs : List Bool} (hm : m < c) (hj : j < mulCheckReps κ)
    (hdel : c1OTDeliv sS m j = some (c', vs)) (hlen : vs.length = mulOTLen κ)
    (hc1 : ∀ es ys as, sS.chal1Data m j = some (es, ys, as) →
      c1ChalConsist (mulCheckReps κ) 0 c' vs es ys as)
    (hc2 : ∀ es ys as, sS.chal2Data m j = some (es, ys, as) →
      c1ChalConsist (mulCheckReps κ) (mulCheckReps κ) c' vs es ys as)
    (ω : C1CoinSpace c κ) :
    let ef := c1Eff c κ sS sF ω
    OTMessages.select ⟨ef.uList κ m j, ef.m1List κ m j⟩ c' = vs := by
  dsimp only
  set ef := c1Eff c κ sS sF ω
  have hselLen : (OTMessages.select ⟨ef.uList κ m j, ef.m1List κ m j⟩ c').length = mulOTLen κ := by
    cases c' <;> simp [OTMessages.select, ef.uList_length, ef.m1List_length]
  rw [← List.ofFn_getD_eq_of_length false hselLen, ← List.ofFn_getD_eq_of_length false hlen]
  congr 1
  funext ⟨k, hk⟩
  have hbit : (OTMessages.select ⟨ef.uList κ m j, ef.m1List κ m j⟩ c').getD k false =
      (ef.mU m j k ^^ (c' && (ef.r m :: ef.rList κ m j).getD k false)) := by
    cases c'
    · simp only [OTMessages.select, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.xor_false,
        ef.uList_getD κ m j hk]
    · simp only [OTMessages.select, ↓reduceIte, Bool.true_and, MulEff.m1List]
      have hku : k < (ef.uList κ m j).length := by
        rw [ef.uList_length]
        exact hk
      have hkr : k < (ef.r m :: ef.rList κ m j).length := by
        simp only [List.length_cons, ef.rList_length]
        exact hk
      rw [← ef.uList_getD κ m j hk]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith,
        List.getElem?_eq_getElem hku, List.getElem?_eq_getElem hkr, Option.getD_some]
  rw [hbit]
  have hU0 : c1EffU0 c κ sS sF ω m j = (vs.getD 0 false ^^ (c' && c1EffR c κ sS sF ω m)) := by
    simp [c1EffU0, hm, hj, hdel]
  cases k with
  | zero =>
    simp only [ef, c1Eff, c1EffMU, hU0, List.getD_cons_zero]
    cases vs.getD 0 false <;> cases (c' && c1EffR c κ sS sF ω m) <;> rfl
  | succ t =>
    have ht : t < 2 * mulCheckReps κ := by
      dsimp [mulOTLen] at hk
      omega
    simp only [List.getD_cons_succ, ef.rList_getD κ m j ht]
    dsimp only [ef, c1Eff, c1EffMU]
    have hchal : ∀ (opt : Option (List Bool × List Bool × List Bool)) (shift : ℕ)
        (ht : t - shift < mulCheckReps κ) (rNone uNone : Bool),
        (∀ es ys as, opt = some (es, ys, as) →
          c1ChalConsist (mulCheckReps κ) shift c' vs es ys as) →
        t = shift + (t - shift) →
        c1EffMR c κ sS sF ω m j t = (match opt with
          | some (es, ys, _) =>
            ys.getD (t - shift) false ^^ (es.getD (t - shift) false && c1EffR c κ sS sF ω m)
          | none => rNone) →
        ((match opt with
          | some (es, _, as) =>
            as.getD (t - shift) false ^^ (es.getD (t - shift) false && c1EffU0 c κ sS sF ω m j)
          | none =>
            match c1OTDeliv sS m j with
            | some (c', vs) => vs.getD (t + 1) false ^^ (c' && c1EffMR c κ sS sF ω m j t)
            | none => uNone) ^^
          (c' && c1EffMR c κ sS sF ω m j t)) = vs.getD (t + 1) false :=
      fun opt shift ht rNone uNone hc hadd hmr => by
        rw [hmr]
        cases opt with
        | none =>
          simp only [hdel]
          cases vs.getD (t + 1) false <;> cases (c' && rNone) <;> rfl
        | some d =>
          rcases d with ⟨es, ys, as⟩
          have hcons := hc es ys as rfl (t - shift) ht
          rw [← hadd] at hcons
          dsimp only
          rw [hcons, hU0]
          cases vs.getD (t + 1) false <;> cases vs.getD 0 false <;>
            cases es.getD (t - shift) false <;> cases ys.getD (t - shift) false <;>
            cases c' <;> cases c1EffR c κ sS sF ω m <;> rfl
    by_cases ht1 : t < mulCheckReps κ
    · simp only [hm, hj, ht1, ↓reduceDIte]
      exact hchal (sS.chal1Data m j) 0 ht1
        ((c1LensR1 c κ ⟨m, hm⟩ ⟨j, hj⟩).get ω ⟨t, ht1⟩)
        ((c1LensU1 c κ ⟨m, hm⟩ ⟨j, hj⟩).get ω ⟨t, ht1⟩)
        (fun es ys as h => by simpa using hc1 es ys as h) (by simp)
        (by simp [c1EffMR, hm, hj, ht1])
    · have ht2 : t - mulCheckReps κ < mulCheckReps κ := by omega
      simp only [hm, hj, ht1, ht2, ↓reduceDIte]
      exact hchal (sS.chal2Data m j) (mulCheckReps κ) ht2
        ((c1LensR2 c κ ⟨m, hm⟩ ⟨j, hj⟩).get ω ⟨t - mulCheckReps κ, ht2⟩)
        ((c1LensU2 c κ ⟨m, hm⟩ ⟨j, hj⟩).get ω ⟨t - mulCheckReps κ, ht2⟩)
        hc2 (Nat.add_sub_cancel' (Nat.le_of_not_lt ht1)).symm
        (by simp [c1EffMR, hm, hj, ht1, ht2])

/-! ### Per-session and global invariants -/

/-- Per-session invariant for `0 ∉ C ∧ 1 ∈ C`. -/
structure C1SessInv (c κ : ℕ) (sS : HComMulSimState) (sF : HComMulState) (m : ℕ) : Prop where
  req0Bounds : ∀ sp, (sF.mulSlots m).req 0 = some sp → m < c ∧ sp.inBounds c = true
  reqSim : ∀ sp, sS.hyb.p0.req m = some sp → (sF.mulSlots m).req 0 = some sp
  rBitImp : (sS.hyb.p0.rBit m).isSome = true →
    m < c ∧ (sS.hyb.p0.req m).isSome = true ∧
    ((sS.hcom.hcom.bank 0).bits (slotR c κ m)).isSome = true
  otDataImp : ∀ j, (sS.hyb.p0.otData m j).isSome = true →
    j < mulCheckReps κ ∧ (sS.hyb.p0.rBit m).isSome = true ∧
    (∀ t < 2 * mulCheckReps κ,
      ((sS.hcom.hcom.bank 0).bits (slotMaskR c κ m j t)).isSome = true) ∧
    (∀ t < mulOTLen κ, ((sS.hcom.hcom.bank 0).bits (slotMaskU c κ m j t)).isSome = true)
  chal1Eq : ∀ j, (sS.chal1Data m j).isSome = sS.hyb.p0.chal1Done m j
  chal1Imp : ∀ j es ys as, sS.chal1Data m j = some (es, ys, as) →
    (sS.hyb.p0.otData m j).isSome = true ∧
    ∀ c' vs, c1OTDeliv sS m j = some (c', vs) → c1ChalConsist (mulCheckReps κ) 0 c' vs es ys as
  chal2Eq : ∀ j, sS.hyb.p0.chal2 m j = (sS.chal2Data m j).map Prod.fst
  chal2Imp : ∀ j es ys as, sS.chal2Data m j = some (es, ys, as) →
    (sS.hyb.p0.otData m j).isSome = true ∧
    ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome = true ∧
    (∀ t < mulOTLen κ, ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ m j t)).isSome = true) ∧
    (∀ c' vs, c1OTDeliv sS m j = some (c', vs) →
      c1ChalConsist (mulCheckReps κ) (mulCheckReps κ) c' vs es ys as) ∧
    c1Chal2Good c κ m j sS es ys as
  sessOkImp : ∀ j, sS.hyb.p0.sessOk m j = some true →
    (sS.chal2Data m j).isSome = true ∧
    ∃ c' vs, c1OTDeliv sS m j = some (c', vs) ∧
      c' = c1BitC c κ sS.hcom m j ∧ vs.getD 0 false = c1BitV c κ sS.hcom m j 0
  beaverDImp : ∀ d, sS.hyb.p0.beaverD m = some d →
    allNat (fun j => sS.hyb.p0.sessOk m j == some true) (mulCheckReps κ) = true ∧
    (sS.hyb.p0.rBit m).isSome = true ∧
    ∀ sp, sS.hyb.p0.req m = some sp → ((sF.hcomAnd.hcom.bank 0).bits sp.idA).isSome = true
  beaverUNone : sS.hyb.p0.beaverU m = none →
    (sF.mulSlots m).req 1 = none ∧ (sF.mulSlots m).shares = none
  beaverUSome : (sS.hyb.p0.beaverU m).isSome = true →
    ∃ sp d u v, sS.hyb.p0.req m = some sp ∧ sS.hyb.p0.beaverD m = some d ∧
      (sF.mulSlots m).req 1 = some sp ∧ (sF.mulSlots m).shares = some (u, v) ∧
      v = c1ExtractV c κ sS.hcom m d ∧ (sF.hcomAnd.hcom.bank 0).bits sp.idU = some u ∧
      (sF.mulSlots m).outCommitted 0 = true
  outImp : (sS.hyb.p0.outShare m).isSome = true → (sS.hyb.p0.beaverU m).isSome = true
  delivEq : (sS.hyb.p0.outShare m).isSome = (sF.mulSlots m).delivered 0
  abortEq : sS.hyb.p0.aborted m = (sF.mulSlots m).aborted 0

/-- Equality of `MulP0State` and `chal1Data`/`chal2Data` at session `m`. -/
structure P0SameAt (sS sS' : HComMulSimState) (m : ℕ) : Prop where
  req : sS'.hyb.p0.req m = sS.hyb.p0.req m := by rfl
  rBit : sS'.hyb.p0.rBit m = sS.hyb.p0.rBit m := by rfl
  otData : sS'.hyb.p0.otData m = sS.hyb.p0.otData m := by rfl
  chal1Done : sS'.hyb.p0.chal1Done m = sS.hyb.p0.chal1Done m := by rfl
  chal2 : sS'.hyb.p0.chal2 m = sS.hyb.p0.chal2 m := by rfl
  sessOk : sS'.hyb.p0.sessOk m = sS.hyb.p0.sessOk m := by rfl
  beaverD : sS'.hyb.p0.beaverD m = sS.hyb.p0.beaverD m := by rfl
  beaverU : sS'.hyb.p0.beaverU m = sS.hyb.p0.beaverU m := by rfl
  outShare : sS'.hyb.p0.outShare m = sS.hyb.p0.outShare m := by rfl
  aborted : sS'.hyb.p0.aborted m = sS.hyb.p0.aborted m := by rfl
  cd1 : sS'.chal1Data m = sS.chal1Data m := by rfl
  cd2 : sS'.chal2Data m = sS.chal2Data m := by rfl

namespace C1SessInv

variable {c κ m : ℕ} {sS sS' : HComMulSimState} {sF sF' : HComMulState}

private theorem init (c κ : ℕ) (C : Finset (Fin 2)) (m : ℕ) :
    C1SessInv c κ (HComMulSimState.init c κ) (HComMulState.init c C) m where
  req0Bounds _ h := by simp [HComMulState.init] at h
  reqSim _ h := by simp [HComMulSimState.init] at h
  rBitImp h := by simp [HComMulSimState.init] at h
  otDataImp _ h := by simp [HComMulSimState.init] at h
  chal1Eq _ := rfl
  chal1Imp _ _ _ _ h := by simp [HComMulSimState.init] at h
  chal2Eq _ := rfl
  chal2Imp _ _ _ _ h := by simp [HComMulSimState.init] at h
  sessOkImp _ h := by simp [HComMulSimState.init] at h
  beaverDImp _ h := by simp [HComMulSimState.init] at h
  beaverUNone _ := ⟨rfl, rfl⟩
  beaverUSome h := by simp [HComMulSimState.init] at h
  outImp h := by simp [HComMulSimState.init] at h
  delivEq := rfl
  abortEq := rfl

theorem deliv_false_of_beaverU_none (hs : C1SessInv c κ sS sF m)
    (hu : sS.hyb.p0.beaverU m = none) : (sF.mulSlots m).delivered 0 = false := by
  rw [← hs.delivEq]
  by_contra ht
  rw [Bool.not_eq_false] at ht
  have := hs.outImp ht
  simp [hu] at this

theorem deliv_false_of_sessOk_none (hs : C1SessInv c κ sS sF m) {j : ℕ} (hj : j < mulCheckReps κ)
    (hok : sS.hyb.p0.sessOk m j = none) : (sF.mulSlots m).delivered 0 = false := by
  refine hs.deliv_false_of_beaverU_none ?_
  cases hu : sS.hyb.p0.beaverU m with
  | none => rfl
  | some _ =>
    rcases hs.beaverUSome (by simp [hu]) with ⟨_, d, _, _, _, hd, _⟩
    have := (allNat_eq_true_iff _ _).mp (hs.beaverDImp d hd).1 j hj
    simp [hok] at this

theorem frame (hs : C1SessInv c κ sS sF m)
    (hp0 : P0SameAt sS sS' m)
    (hsl : sF'.mulSlots m = sF.mulSlots m)
    (hdel : ∀ j, c1OTDeliv sS' m j = c1OTDeliv sS m j)
    (hb0S : OptExt (sS.hcom.hcom.bank 0).bits (sS'.hcom.hcom.bank 0).bits)
    (hb1S : OptExt (sS.hcom.hcom.bank 1).bits (sS'.hcom.hcom.bank 1).bits)
    (hb0F : OptExt (sF.hcomAnd.hcom.bank 0).bits (sF'.hcomAnd.hcom.bank 0).bits) :
    C1SessInv c κ sS' sF' m where
  req0Bounds sp h := hs.req0Bounds sp (hsl ▸ h)
  reqSim sp h := hsl ▸ hs.reqSim sp (hp0.req ▸ h)
  rBitImp h := by
    obtain ⟨hm, hr, hbR⟩ := hs.rBitImp (hp0.rBit ▸ h)
    exact ⟨hm, hp0.req.symm ▸ hr, hb0S.isSome hbR⟩
  otDataImp j h := by
    obtain ⟨hj, hr, hmR, hmU⟩ := hs.otDataImp j (hp0.otData ▸ h)
    exact ⟨hj, hp0.rBit.symm ▸ hr, fun t ht => hb0S.isSome (hmR t ht),
      fun t ht => hb0S.isSome (hmU t ht)⟩
  chal1Eq j := by
    rw [hp0.cd1, hp0.chal1Done]
    exact hs.chal1Eq j
  chal1Imp j es ys as h := by
    obtain ⟨hod, hc⟩ := hs.chal1Imp j es ys as (hp0.cd1 ▸ h)
    exact ⟨hp0.otData.symm ▸ hod, fun c' vs hd => hc c' vs ((hdel j) ▸ hd)⟩
  chal2Eq j := by
    rw [hp0.chal2, hp0.cd2]
    exact hs.chal2Eq j
  chal2Imp j es ys as h := by
    obtain ⟨hod, hbC, hbV, hc, hgood⟩ := hs.chal2Imp j es ys as (hp0.cd2 ▸ h)
    have hCeq : c1BitC c κ sS'.hcom m j = c1BitC c κ sS.hcom m j := hb1S.getD_eq hbC _
    have hVeq : ∀ t < mulOTLen κ, c1BitV c κ sS'.hcom m j t = c1BitV c κ sS.hcom m j t :=
      fun t ht => hb1S.getD_eq (hbV t ht) _
    refine ⟨hp0.otData.symm ▸ hod, hb1S.isSome hbC, fun t ht => hb1S.isSome (hbV t ht),
      fun c' vs hd => hc c' vs ((hdel j) ▸ hd), ?_⟩
    rcases hgood with ⟨t, ht, hne⟩ | ⟨c', vs, hd, hce, hve⟩
    · left
      refine ⟨t, ht, ?_⟩
      have htl : mulCheckReps κ + t + 1 < mulOTLen κ := by
        dsimp [mulOTLen]
        omega
      rw [hVeq (mulCheckReps κ + t + 1) htl, hVeq 0 (by simp [mulOTLen]), hCeq]
      exact hne
    · right
      exact ⟨c', vs, (hdel j).trans hd, hCeq ▸ hce, (hVeq 0 (by simp [mulOTLen])) ▸ hve⟩
  sessOkImp j h := by
    obtain ⟨hcd, c', vs, hd, hce, hve⟩ := hs.sessOkImp j (hp0.sessOk ▸ h)
    rcases Option.isSome_iff_exists.mp hcd with ⟨⟨es, ys, as⟩, hcd'⟩
    obtain ⟨_, hbC, hbV, _, _⟩ := hs.chal2Imp j es ys as hcd'
    exact ⟨hp0.cd2.symm ▸ hcd, c', vs, (hdel j).trans hd,
      hce.trans (hb1S.getD_eq hbC _).symm,
      hve.trans (hb1S.getD_eq (hbV 0 (by simp [mulOTLen])) _).symm⟩
  beaverDImp d h := by
    obtain ⟨hall, hr, hba⟩ := hs.beaverDImp d (hp0.beaverD ▸ h)
    exact ⟨hp0.sessOk.symm ▸ hall, hp0.rBit.symm ▸ hr,
      fun sp hsp => hb0F.isSome (hba sp (hp0.req ▸ hsp))⟩
  beaverUNone h := by
    rw [hsl]
    exact hs.beaverUNone (hp0.beaverU ▸ h)
  beaverUSome h := by
    rcases hs.beaverUSome (hp0.beaverU ▸ h) with ⟨sp, d, u, v, hr, hd, hr1, hsh, hv, hu, hoc⟩
    have hall := (hs.beaverDImp d hd).1
    have hVeq : c1ExtractV c κ sS'.hcom m d = c1ExtractV c κ sS.hcom m d := by
      have hc2 : ∀ j < mulCheckReps κ,
          ((sS.hcom.hcom.bank 1).bits (slotRecvV c κ m j 0)).isSome = true ∧
          ((sS.hcom.hcom.bank 1).bits (slotChoiceC c κ m j)).isSome = true := fun j hj => by
        have hok := beq_iff_eq.mp ((allNat_eq_true_iff _ _).mp hall j hj)
        rcases Option.isSome_iff_exists.mp (hs.sessOkImp j hok).1 with ⟨⟨e, y, a⟩, hc2⟩
        have himp := hs.chal2Imp j e y a hc2
        exact ⟨himp.2.2.1 0 (by simp [mulOTLen]), himp.2.1⟩
      dsimp only [c1ExtractV, c1BitV, c1BitC]
      rw [xorRange_congr fun j hj => hb1S.getD_eq (hc2 j hj).1 _,
        xorRange_congr fun j hj => hb1S.getD_eq (hc2 j hj).2 _]
    exact ⟨sp, d, u, v, hp0.req.symm ▸ hr, hp0.beaverD.symm ▸ hd, hsl ▸ hr1, hsl ▸ hsh,
      hv.trans hVeq.symm, hb0F _ _ hu, hsl ▸ hoc⟩
  outImp h := hp0.beaverU ▸ hs.outImp (hp0.outShare ▸ h)
  delivEq := hp0.outShare ▸ hsl ▸ hs.delivEq
  abortEq := hp0.aborted ▸ hsl ▸ hs.abortEq

end C1SessInv

/-- Global OT invariant for `0 ∉ C ∧ 1 ∈ C`. -/
structure C1OTInv (c κ : ℕ) (p0 : MulP0State) (ot : MulOTSID → FixedLenOTState) : Prop where
  msgLen : ∀ sid, (ot sid).msgLen = mulOTLen κ
  sendImp : ∀ sid, (ot sid).ot.senderMsgs.isSome = true →
    sid.mId < c ∧ sid.rep < mulCheckReps κ ∧ p0.req sid.mId = some sid.spec ∧
    (p0.otData sid.mId sid.rep).isSome = true
  delivImp : ∀ sid, (ot sid).ot.delivered = true →
    (ot sid).ot.aborted = false ∧ (ot sid).ot.receiverChoice.isSome = true ∧
    ∃ msgs, (ot sid).ot.senderMsgs = some msgs ∧
      msgs.m₀.length = mulOTLen κ ∧ msgs.m₁.length = mulOTLen κ

/-- Support invariant for honest bank-`0` auxiliary slots. -/
@[expose] def C1Bank0Supp (c κ : ℕ) (p0 : MulP0State) (hS : HComAndState) : Prop :=
  ∀ id, c ≤ id → ((hS.hcom.bank 0).bits id).isSome = true →
    ∃ m < c, (id = slotR c κ m ∧ (p0.rBit m).isSome = true) ∨
      ∃ j < mulCheckReps κ, (p0.otData m j).isSome = true ∧
        ((∃ t < 2 * mulCheckReps κ, id = slotMaskR c κ m j t) ∨
         (∃ t < mulOTLen κ, id = slotMaskU c κ m j t))

/-- Global invariant for the `0 ∉ C ∧ 1 ∈ C` simulation proof. -/
structure C1Inv (c κ : ℕ) (C : Finset (Fin 2)) (s : HComMulSimState × HComMulState) : Prop where
  corruptEq : s.2.corrupt = C
  hcom : SplitHComInv c (c + c * mulSlotStride κ) C s.1.hcom s.2.hcomAnd
  ot : C1OTInv c κ s.1.hyb.p0 s.1.ot
  bank0Supp : C1Bank0Supp c κ s.1.hyb.p0 s.1.hcom
  sess : ∀ m, C1SessInv c κ s.1 s.2 m

namespace C1Inv

variable {c κ : ℕ} {C : Finset (Fin 2)} {sS sS' : HComMulSimState} {sF sF' : HComMulState}

theorem init (c κ : ℕ) (C : Finset (Fin 2)) :
    C1Inv c κ C (HComMulSimState.init c κ, HComMulState.init c C) where
  corruptEq := rfl
  hcom := SplitHComInv.init (Nat.le_add_right _ _) C
  ot := ⟨fun _ => rfl, fun _ h => by simp [HComMulSimState.init] at h,
    fun _ h => by simp [HComMulSimState.init] at h⟩
  bank0Supp _ _ h := by simp [HComMulSimState.init, HComAndState.init, HCom2State.init] at h
  sess := C1SessInv.init c κ C

theorem toMulOutAgree (h : C1Inv c κ C (sS, sF)) (h1 : (1 : Fin 2) ∈ C) :
    MulOutAgree c C sS sF where
  out0 _ m :=
    ⟨(h.sess m).delivEq,
      fun ho => by
        rcases (h.sess m).beaverUSome ((h.sess m).outImp ho) with ⟨_, _, _, _, _, _, _, hsh, _⟩
        dsimp only at hsh
        simp [hsh],
      fun _ _ => (h.sess m).abortEq⟩
  out1 hn := (hn h1).elim

theorem eff_eq_of_same (h : C1Inv c κ C (sS, sF))
    (hreq : sS'.hyb.p0.req = sS.hyb.p0.req)
    (hbd : sS'.hyb.p0.beaverD = sS.hyb.p0.beaverD)
    (hcd1 : sS'.chal1Data = sS.chal1Data)
    (hcd2 : sS'.chal2Data = sS.chal2Data)
    (hdel : ∀ m j, c1OTDeliv sS' m j = c1OTDeliv sS m j)
    (hb0F : OptExt (sF.hcomAnd.hcom.bank 0).bits (sF'.hcomAnd.hcom.bank 0).bits)
    (ω : C1CoinSpace c κ) :
    c1Eff c κ sS' sF' ω = c1Eff c κ sS sF ω := by
  have hR : ∀ m, c1EffR c κ sS' sF' ω m = c1EffR c κ sS sF ω m := fun m => by
    dsimp only [c1EffR]
    by_cases hm : m < c
    · simp only [hm, ↓reduceDIte, hbd, hreq]
      cases hd : sS.hyb.p0.beaverD m <;> cases hr : sS.hyb.p0.req m <;> dsimp only
      rw [hb0F.getD_eq (((h.sess m).beaverDImp _ hd).2.2 _ hr)]
    · simp only [hm, ↓reduceDIte]
  have hMR : ∀ m j t, c1EffMR c κ sS' sF' ω m j t = c1EffMR c κ sS sF ω m j t := fun m j t => by
    simp only [c1EffMR, hcd1, hcd2, hR m]
  have hU0 : ∀ m j, c1EffU0 c κ sS' sF' ω m j = c1EffU0 c κ sS sF ω m j := fun m j => by
    simp only [c1EffU0, hdel m j, hR m]
  ext m j t
  · exact hR m
  · exact hMR m j t
  · cases t with
    | zero => exact hU0 m j
    | succ t => simp only [c1Eff, c1EffMU, hcd1, hcd2, hdel m j, hU0 m j, hMR m j t]
  · rfl
  · rfl

theorem abort0 (h : C1Inv c κ C (sS, sF)) (mId : ℕ) :
    C1Inv c κ C
      ({ sS with hyb := { sS.hyb with p0 :=
          { sS.hyb.p0 with aborted := Function.update sS.hyb.p0.aborted mId true } } },
       sF.markAbort mId 0) where
  corruptEq := h.corruptEq
  hcom := h.hcom
  ot := ⟨h.ot.msgLen, h.ot.sendImp, h.ot.delivImp⟩
  bank0Supp := h.bank0Supp
  sess m := by
    by_cases hm : m = mId
    · subst hm
      have hs := h.sess m
      exact { hs with
        req0Bounds := by simpa [HComMulState.markAbort, HComMulState.setMul] using hs.req0Bounds
        reqSim := by simpa [HComMulState.markAbort, HComMulState.setMul] using hs.reqSim
        beaverUNone := by simpa [HComMulState.markAbort, HComMulState.setMul] using hs.beaverUNone
        beaverUSome := by simpa [HComMulState.markAbort, HComMulState.setMul] using hs.beaverUSome
        delivEq := by simpa [HComMulState.markAbort, HComMulState.setMul] using hs.delivEq
        abortEq := by simp [HComMulState.markAbort, HComMulState.setMul] }
    · exact (h.sess m).frame
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Function.update_of_ne hm _ _, rfl, rfl⟩
        (by simp [HComMulState.markAbort, HComMulState.setMul, hm])
        (fun _ => rfl) (OptExt.refl _) (OptExt.refl _) (OptExt.refl _)

end C1Inv

/-! ### Error budget -/

/-- Remaining `sendChal2` bad-event count across all `m < c, j < K`. -/
@[expose] def c1BudgetCount (c κ : ℕ) (p0 : MulP0State) : ℕ :=
  ∑ m : Fin c, ∑ j : Fin (mulCheckReps κ), if (p0.chal2 m.val j.val).isNone then 1 else 0

/-- Statistical error budget for `0 ∉ C ∧ 1 ∈ C`. -/
@[expose] noncomputable def c1Budget (c κ : ℕ) (s : HComMulSimState × HComMulState) : ℝ≥0∞ :=
  (c1BudgetCount c κ s.1.hyb.p0 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ

theorem c1Budget_init_le (c κ : ℕ) (s : HComMulSimState × HComMulState) :
    c1Budget c κ s ≤ (c : ℝ≥0∞) * (κ + 1 : ℕ) * (2 : ℝ≥0∞)⁻¹ ^ (κ + 1) := by
  have hcnt : c1BudgetCount c κ s.1.hyb.p0 ≤ c * (κ + 1) := by
    calc c1BudgetCount c κ s.1.hyb.p0
        ≤ ∑ _m : Fin c, ∑ _j : Fin (mulCheckReps κ), 1 :=
          Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
      _ = c * (κ + 1) := by
        simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
        rfl
  dsimp only [c1Budget, mulCheckReps]
  rw [← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt) zero_le

theorem c1Budget_chal2_drop {c κ mId j : ℕ} (hm : mId < c) (hj : j < mulCheckReps κ)
    {s s' : HComMulSimState × HComMulState} (es : List Bool)
    (hold : s.1.hyb.p0.chal2 mId j = none)
    (hnew : s'.1.hyb.p0.chal2 = Function.update s.1.hyb.p0.chal2 mId
      (Function.update (s.1.hyb.p0.chal2 mId) j (some es))) :
    (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ + c1Budget c κ s' = c1Budget c κ s := by
  have hcnt : c1BudgetCount c κ s'.1.hyb.p0 + 1 = c1BudgetCount c κ s.1.hyb.p0 := by
    dsimp only [c1BudgetCount]
    let mf : Fin c := ⟨mId, hm⟩
    let jf : Fin (mulCheckReps κ) := ⟨j, hj⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ mf),
      ← Finset.add_sum_erase (s := Finset.univ)
        (f := fun m : Fin c => ∑ k : Fin (mulCheckReps κ),
          if (s.1.hyb.p0.chal2 m.val k.val).isNone then 1 else 0) (Finset.mem_univ mf)]
    have her1 : ∑ x ∈ Finset.univ.erase mf,
          ∑ k : Fin (mulCheckReps κ), (if (s'.1.hyb.p0.chal2 x.val k.val).isNone then 1 else 0) =
        ∑ x ∈ Finset.univ.erase mf,
          ∑ k : Fin (mulCheckReps κ), (if (s.1.hyb.p0.chal2 x.val k.val).isNone then 1 else 0) :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun k _ => by
        have hne : x.val ≠ mId := fun he => (Finset.mem_erase.mp hx).1 (Fin.ext he)
        simp only [hnew, Function.update_of_ne hne]
    rw [her1]
    simp only [mf, hnew, Function.update_self]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jf),
      ← Finset.add_sum_erase (s := Finset.univ)
        (f := fun k : Fin (mulCheckReps κ) =>
          if (s.1.hyb.p0.chal2 mId k.val).isNone then 1 else 0) (Finset.mem_univ jf)]
    have her2 : ∑ k ∈ Finset.univ.erase jf,
          (if (Function.update (s.1.hyb.p0.chal2 mId) j (some es) k.val).isNone then 1 else 0) =
        ∑ k ∈ Finset.univ.erase jf,
          (if (s.1.hyb.p0.chal2 mId k.val).isNone then 1 else 0) :=
      Finset.sum_congr rfl fun k hk => by
        have hne : k.val ≠ j := fun he => (Finset.mem_erase.mp hk).1 (Fin.ext he)
        rw [Function.update_of_ne hne]
    rw [her2]
    simp only [jf, Function.update_self, hold, Option.isNone_some, Option.isNone_none,
      Bool.false_eq_true, ↓reduceIte]
    omega
  dsimp only [c1Budget]
  have h1 : (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ +
      (c1BudgetCount c κ s'.1.hyb.p0 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ =
      ((c1BudgetCount c κ s'.1.hyb.p0 + 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ mulCheckReps κ := by
    push_cast
    rw [add_mul, one_mul, add_comm]
  rw [h1, hcnt]

/-- Extract the opened `linB2` equations from a passing `verifyB2SimPure` run. -/
theorem verifyB2SimPure_passed_imp {c κ mId j : ℕ} {es ys as : List Bool} {h : HComAndState} :
    ∀ {n : ℕ} {r : List Bool},
      verifyB2SimPure c κ mId j es ys as n h = .passed r →
      ∀ t < n, (h.hcom.bank 1).opened
        (linB2 c κ mId j t (es.getD t false) (ys.getD t false)) = some (as.getD t false)
  | 0, _, _, _, ht => by omega
  | n + 1, r, hp, t, ht => by
    dsimp only [verifyB2SimPure] at hp
    cases hprev : verifyB2SimPure c κ mId j es ys as n h with
    | waiting | failed =>
      rw [hprev] at hp
      cases hp
    | passed r' =>
      rw [hprev] at hp
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | hteq
      · exact verifyB2SimPure_passed_imp hprev t hlt
      · rw [hteq]
        dsimp only at hp
        cases ho : (h.stepInput 0 (.queryOpen
            (linB2 c κ mId j n (es.getD n false) (ys.getD n false)))).1 with
        | none =>
          rw [ho] at hp
          cases hp
        | some o =>
          cases o with
          | openedLin _ b =>
            rw [ho] at hp
            dsimp only at hp
            split_ifs at hp with hb
            rw [← beq_iff_eq.mp hb]
            exact queryOpen_eq_openedLin_imp ho
          | _ =>
            rw [ho] at hp
            cases hp

end Cslib.Crypto.Protocols.UC
