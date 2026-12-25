/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBSPlusSig.Security.OracleHops
import CslibFrontier.Crypto.Computational.DiffieHellman.SampleExp
import CslibFrontier.Languages.Probabilistic.Oracle.QueryBoundedSimulation
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Internal Fiber Environments, Mask Bijections, and Handler-to-Tape Coupling for BBS+

Internal definitions and shared coupling lemmas under `Cslib.Crypto.BBSPlusSig.Internal` defining
the structured mask tuple `BBSMask6`, fiber bijections (`bbsRedMaskBijection`,
`bbsRedFalseFiberEquiv`), reduction vector/fiber environments (`bbsRedEnvOfVecs`, `bbsRedFiberEnv`)
and ideal branch games (`bbsQsdhIdealVecBranch`, `bbsQsdhIdealVecGame`), the statistical hop from
`qsdhExperimentAt` to `bbsQsdhIdealVecGame`, and the shared handler-to-tape coupling and
post-processing extraction lemmas used by both the Type-1 and Type-2 security proofs.

## Main definitions

* `Cslib.Crypto.BBSPlusSig.Internal.BBSMask6`: six-component mask-exponent tuple avoiding
  positional projection chains.
* `Cslib.Crypto.BBSPlusSig.Internal.bbsRedEnvOfVecs`,
  `Cslib.Crypto.BBSPlusSig.Internal.bbsRedFiberEnv`: reduction environments built from `ZMod q`
  mask tuples and fiber-reparameterized keys.
* `Cslib.Crypto.BBSPlusSig.Internal.bbsQsdhIdealVecBranch`,
  `Cslib.Crypto.BBSPlusSig.Internal.bbsQsdhIdealVecGame`: idealized uniform-exponent reduction
  branch and full games.

## Main results

* `Cslib.Crypto.BBSPlusSig.Internal.bbsQsdhExp_closeTo_vecGame`: statistical closeness between the
  real `(q + 1)`-SDH experiment on `bbsToQSDHAdversaryImpl` and `bbsQsdhIdealVecGame`.
* `Cslib.Crypto.BBSPlusSig.Internal.bbsRedEnv_runWith_of_step`: lifts step-level handler-to-tape
  agreement to full query-bounded oracle runs.
* `Cslib.Crypto.BBSPlusSig.Internal.bbsRedFiberEnv_post_win`: fiber-level sufficient condition for
  `bbsRedPost` to satisfy `bbsQsdhWin`.
-/

public section

namespace Cslib.Crypto.BBSPlusSig.Internal

open Cslib.Crypto.BBSPlusSig Cslib.Probability Turing.MultiTapeTM
open scoped Cslib.Crypto.BBSPlusSig.Internal ENNReal NNReal Cslib.Probability.PMF BonehBoyenSig

/-! ### Root-product list helpers -/

/-- Pulling out factor `k` from a linear-root product list. -/
theorem eraseIdx_prod_roots {q : ℕ} (x : ZMod q) :
    ∀ (k : ℕ) (xs : List ℕ), k < xs.length →
      (x + (xs.getD k 0 : ZMod q)) * rootsProd x (xs.eraseIdx k) = rootsProd x xs
  | _, [], h => by simp at h
  | 0, a :: xs, _ => by simp [rootsProd, List.getD]
  | k + 1, a :: xs, h => by
    have ih := eraseIdx_prod_roots x k xs (by simpa using h)
    simp only [rootsProd, List.getD, List.getElem?_cons_succ, List.eraseIdx_cons_succ,
      List.map_cons, List.prod_cons] at ih ⊢
    rw [mul_left_comm, ih]

/-! ### Structured mask tuples and fiber bijections -/

/-- Six-component mask tuple `(bg, gg, b₀, g₀Exp, bs, gs)` for the reduction environment. -/
structure BBSMask6 (q r : ℕ) where
  /-- `x`-coefficient mask for `g₀`. -/
  bg : ZMod q
  /-- Constant mask for `g₀`. -/
  gg : ZMod q
  /-- `x`-coefficient mask for `h₀`. -/
  b₀ : ZMod q
  /-- Constant mask for `h₀`. -/
  g₀Exp : ZMod q
  /-- `x`-coefficient masks for `h_1, …, h_r`. -/
  bs : Fin r → ZMod q
  /-- Constant masks for `h_1, …, h_r`. -/
  gs : Fin r → ZMod q

instance (q r : ℕ) [NeZero q] : Fintype (BBSMask6 q r) :=
  Fintype.ofEquiv (ZMod q × ZMod q × ZMod q × ZMod q × (Fin r → ZMod q) × (Fin r → ZMod q))
    ⟨fun ⟨bg, gg, b₀, g₀Exp, bs, gs⟩ => ⟨bg, gg, b₀, g₀Exp, bs, gs⟩,
     fun m => (m.bg, m.gg, m.b₀, m.g₀Exp, m.bs, m.gs),
     fun ⟨_, _, _, _, _, _⟩ => rfl, fun ⟨_, _, _, _, _, _⟩ => rfl⟩

instance (q r : ℕ) : Nonempty (BBSMask6 q r) := ⟨⟨0, 0, 0, 0, fun _ => 0, fun _ => 0⟩⟩

private structure BBSMask7 (q r qMax : ℕ) where
  masks : BBSMask6 q r
  es : Fin qMax → ZMod q

private def bbsRedTupleEsSwapEquiv (q r qMax : ℕ) :
    ((Fin qMax → ZMod q) × BBSMask6 q r) ≃ BBSMask7 q r qMax where
  toFun := fun ⟨es, masks⟩ => ⟨masks, es⟩
  invFun m := (m.es, m.masks)
  left_inv _ := rfl
  right_inv _ := rfl

private instance (q r qMax : ℕ) [NeZero q] : Fintype (BBSMask7 q r qMax) :=
  Fintype.ofEquiv _ (bbsRedTupleEsSwapEquiv q r qMax)

private instance (q r qMax : ℕ) : Nonempty (BBSMask7 q r qMax) :=
  ⟨⟨Classical.arbitrary _, fun _ => 0⟩⟩

/-- Affine bijection `g ↦ fVal * (b * x + g)` on `ZMod q` when `fVal ≠ 0`. -/
def bbsRedMaskBijection {q : ℕ} [Fact q.Prime] (fVal b x : ZMod q) (hf : fVal ≠ 0) :
    ZMod q ≃ ZMod q where
  toFun g := fVal * (b * x + g)
  invFun w := fVal⁻¹ * w - b * x
  left_inv g := by
    dsimp only
    rw [← mul_assoc, inv_mul_cancel₀ hf, one_mul, add_sub_cancel_left]
  right_inv w := by
    dsimp only
    rw [add_sub_cancel, ← mul_assoc, mul_inv_cancel₀ hf, one_mul]

/-- Linear combination identity for the inverse fiber bijection `(bbsRedMaskBijection ...).symm`. -/
theorem bbsRed_mask_lin {q r : ℕ} [Fact q.Prime] (fVal x : ZMod q) (hf : fVal ≠ 0)
    (bg b₀ : ZMod q) (bs : Fin r → ZMod q) (w : BBSKeyTuple q r)
    (s : ZMod q) (m : Fin r → ZMod q) :
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    bbsLinComb (φ bg w.w₀) (φ b₀ w.w₁) (fun i => φ (bs i) (w.wi i)) s m =
      fVal⁻¹ * bbsLinComb w.w₀ w.w₁ w.wi s m - bbsLinComb bg b₀ bs s m * x := by
  intro φ
  have hsum : (∑ i : Fin r, m i * φ (bs i) (w.wi i)) =
      fVal⁻¹ * (∑ i : Fin r, m i * w.wi i) - (∑ i : Fin r, m i * bs i) * x := by
    have hpt : ∀ i : Fin r, m i * φ (bs i) (w.wi i) =
        fVal⁻¹ * (m i * w.wi i) - (m i * bs i) * x := fun i => by
      simp only [φ, bbsRedMaskBijection, Equiv.coe_fn_symm_mk]
      ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  dsimp only [bbsLinComb]
  rw [hsum]
  simp only [φ, bbsRedMaskBijection, Equiv.coe_fn_symm_mk]
  ring

/-- Fiber reparameterization on `BBSMask6` mapping `(bg, w₀, b₀, w₁, bs, wi)` to mask exponents. -/
@[expose] def bbsRedFalseFiberEquiv (q r : ℕ) [Fact q.Prime] (fVal x : ZMod q) (hf : fVal ≠ 0) :
    BBSMask6 q r ≃ BBSMask6 q r where
  toFun m :=
    let φ (b : ZMod q) := (bbsRedMaskBijection fVal b x hf).symm
    ⟨m.bg, φ m.bg m.gg, m.b₀, φ m.b₀ m.g₀Exp, m.bs, fun i => φ (m.bs i) (m.gs i)⟩
  invFun m :=
    let ψ (b : ZMod q) := bbsRedMaskBijection fVal b x hf
    ⟨m.bg, ψ m.bg m.gg, m.b₀, ψ m.b₀ m.g₀Exp, m.bs, fun i => ψ (m.bs i) (m.gs i)⟩
  left_inv m := by
    rcases m with ⟨bg, w₀, b₀, w₁, bs, wi⟩
    simp only [BBSMask6.mk.injEq, true_and]
    exact ⟨Equiv.apply_symm_apply _ _, Equiv.apply_symm_apply _ _,
      funext fun i => Equiv.apply_symm_apply _ _⟩
  right_inv m := by
    rcases m with ⟨bg, gg, b₀, g₀, bs, gs⟩
    simp only [BBSMask6.mk.injEq, true_and]
    exact ⟨Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _,
      funext fun i => Equiv.symm_apply_apply _ _⟩

private def bbsRedVecsEquiv (q qMax r : ℕ) :
    BBSMask7 q r qMax ≃ (Fin (qMax + 2 * r + 4) → ZMod q) where
  toFun m k :=
    if h0 : k.val = 0 then m.masks.bg
    else if h1 : k.val = 1 then m.masks.gg
    else if h2 : k.val = 2 then m.masks.b₀
    else if h3 : k.val = 3 then m.masks.g₀Exp
    else if h4 : k.val < 4 + r then m.masks.bs ⟨k.val - 4, by omega⟩
    else if h5 : k.val < 4 + 2 * r then m.masks.gs ⟨k.val - (4 + r), by omega⟩
    else m.es ⟨k.val - (4 + 2 * r), by omega⟩
  invFun v :=
    ⟨⟨v 0, v 1, v 2, v 3,
      fun i => v ⟨4 + i.val, by omega⟩,
      fun i => v ⟨4 + r + i.val, by omega⟩⟩,
      fun i => v ⟨4 + 2 * r + i.val, by omega⟩⟩
  left_inv m := by
    rcases m with ⟨⟨bg, gg, b₀, g₀Exp, bs, gs⟩, es⟩
    have hm2 : 2 % (qMax + 2 * r + 4) = 2 := Nat.mod_eq_of_lt (by omega)
    have hm3 : 3 % (qMax + 2 * r + 4) = 3 := Nat.mod_eq_of_lt (by omega)
    simp only [BBSMask7.mk.injEq, BBSMask6.mk.injEq]
    refine ⟨⟨by simp, by simp, by simp [hm2], by simp [hm3], ?_, ?_⟩, ?_⟩ <;>
    · funext i
      split_ifs <;> first | omega | exact congrArg _ (Fin.ext (Nat.add_sub_cancel_left _ _))
  right_inv v := by
    ext ⟨k, hk⟩
    have hfin : ∀ (a : ℕ) (ha : a < qMax + 2 * r + 4), a = k → v ⟨a, ha⟩ = v ⟨k, hk⟩ :=
      fun _ _ h => congrArg v (Fin.ext h)
    have hmod : ∀ a : ℕ, a < 4 → a = k → a % (qMax + 2 * r + 4) = k := fun a ha h =>
      (Nat.mod_eq_of_lt (by omega)).trans h
    dsimp only
    split_ifs with h0 h1 h2 h3 h4 h5
    · exact congrArg v (Fin.ext h0.symm)
    · exact congrArg v (Fin.ext (hmod 1 (by omega) h1.symm))
    · exact congrArg v (Fin.ext (hmod 2 (by omega) h2.symm))
    · exact congrArg v (Fin.ext (hmod 3 (by omega) h3.symm))
    · exact hfin (4 + (k - 4)) (by omega) (by omega)
    · exact hfin (4 + r + (k - (4 + r))) (by omega) (by omega)
    · exact hfin (4 + 2 * r + (k - (4 + 2 * r))) (by omega) (by omega)

private def bbsKeyTupleEquiv (q r : ℕ) :
    (ZMod q × BBSKeyTuple q r) ≃ (Fin (r + 3) → ZMod q) where
  toFun := fun ⟨x, w⟩ k =>
    if h0 : k.val = 0 then w.w₀ else if h1 : k.val = 1 then w.w₁
    else if h2 : k.val = 2 then x else w.wi ⟨k.val - 3, by omega⟩
  invFun v := (v 2, bbsKeyVecToTuple v)
  left_inv := fun ⟨x, ⟨w₀, w₁, wi⟩⟩ => by
    have hm1 : 1 % (r + 3) = 1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : 2 % (r + 3) = 2 := Nat.mod_eq_of_lt (by omega)
    refine Prod.ext (by simp [hm2]) (BBSKeyTuple.ext (by simp [bbsKeyVecToTuple])
      (by simp [bbsKeyVecToTuple, hm1]) (funext fun i => ?_))
    simp only [bbsKeyVecToTuple, show i.val + 3 ≠ 0 by omega, show i.val + 3 ≠ 1 by omega,
      show i.val + 3 ≠ 2 by omega, ↓reduceDIte]
    exact congrArg wi (Fin.ext (Nat.add_sub_cancel_right i.val 3))
  right_inv v := by
    ext ⟨k, hk⟩
    have hmod : ∀ a < 3, a = k → a % (r + 3) = k := fun a ha h =>
      (Nat.mod_eq_of_lt (by omega)).trans h
    dsimp only [bbsKeyVecToTuple]
    split_ifs with h0 h1 h2
    · exact congrArg v (Fin.ext h0.symm)
    · exact congrArg v (Fin.ext (hmod 1 (by omega) h1.symm))
    · exact congrArg v (Fin.ext (hmod 2 (by omega) h2.symm))
    · exact congrArg v (Fin.ext (show k - 3 + 3 = k by omega))

/-! ### Reduction environments, ideal vector games, and `(q + 1)`-SDH hop -/

private def bbsRedExps {q r qMax : ℕ} (m : BBSMask6 q r) (es : Fin qMax → ZMod q) : List ℕ :=
  [m.bg.val, m.gg.val, m.b₀.val, m.g₀Exp.val] ++
    (List.ofFn fun i : Fin r => (m.bs i).val) ++
    (List.ofFn fun i : Fin r => (m.gs i).val) ++
    (List.ofFn fun i : Fin qMax => (es i).val)

/-- Build a `BBSRedEnv` from structured `ZMod q` masks `m : BBSMask6` and tape `es`. -/
noncomputable def bbsRedEnvOfVecs (P : BiDecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) (qMax : ℕ) (x : ZMod (P.G₀.order d))
    (b : Bool) (jStar : ℕ) (m : BBSMask6 (P.G₀.order d) r)
    (es : Fin qMax → ZMod (P.G₀.order d)) : BBSRedEnv P.toPairingGroupFamily :=
  bbsRedPrepareEnv P r
    ⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₀.powerTable d (qMax + 1) x⟩ b jStar
    (bbsRedExps m es)

/-- Fiber-reparameterized `BBSRedEnv` inducing the exact key-exponent tuple `w`. -/
@[expose] noncomputable def bbsRedFiberEnv (P : BiDecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) {qMax : ℕ} (x : ZMod (P.G₀.order d)) (b : Bool) (jStar : ℕ)
    {fVal : ZMod (P.G₀.order d)} (hf : fVal ≠ 0)
    (bg b₀ : ZMod (P.G₀.order d)) (bs : Fin r → ZMod (P.G₀.order d))
    (w : BBSKeyTuple (P.G₀.order d) r)
    (es : Fin qMax → ZMod (P.G₀.order d)) : BBSRedEnv P.toPairingGroupFamily :=
  haveI : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  let φ (z : ZMod (P.G₀.order d)) := (bbsRedMaskBijection fVal z x hf).symm
  bbsRedEnvOfVecs P r n d qMax x b jStar
    ⟨bg, φ bg w.w₀, b₀, φ b₀ w.w₁, bs, fun i => φ (bs i) (w.wi i)⟩ es

/-- Running the forger under `bbsRedHandler P r env` and evaluating `bbsQsdhWin ∘ bbsRedPost`. -/
noncomputable def bbsRedRunGame (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (r : ℕ) (adversary : Forger) (x : ZMod (P.G₀.order d))
    (env : BBSRedEnv P.toPairingGroupFamily) : Game :=
  ((ProbOracleComp.runWith (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
      (adversary env.base.n (bbsAdvInput P.toPairingGroupFamily d env.pre.pkWord)) []).map
    Prod.fst).map fun forged => bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env forged)

/-- Mode-`b` branch of the idealized uniform-exponent reduction game. -/
noncomputable def bbsQsdhIdealVecBranch (P : BiDecodablePairingGroupFamily)
    (r n : ℕ) (d : P.G₀.Desc) (qMax : ℕ) (adversary : Forger) (b : Bool) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (ZMod q)).bind fun x =>
    (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
      (PMF.uniformOfFintype (BBSMask7 q r qMax)).bind fun m7 =>
        bbsRedRunGame P d r adversary x (bbsRedEnvOfVecs P r n d qMax x b jStar.val m7.masks m7.es)

/-- Rewriting `bbsQsdhIdealVecBranch` with `es` sampled before `BBSMask6`. -/
theorem bbsQsdhIdealVecBranch_eq_es_bind (P : BiDecodablePairingGroupFamily)
    (r n : ℕ) (d : P.G₀.Desc) (qMax : ℕ) (adversary : Forger) (b : Bool) :
    let q := P.G₀.order d
    bbsQsdhIdealVecBranch P r n d qMax adversary b =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
          (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
            (PMF.uniformOfFintype (BBSMask6 q r)).bind fun m =>
              bbsRedRunGame P d r adversary x
                (bbsRedEnvOfVecs P r n d qMax x b jStar.val m es) := by
  intro q
  dsimp only [bbsQsdhIdealVecBranch]
  refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun jStar => ?_))
  relabel_uniform ← (bbsRedTupleEsSwapEquiv q r qMax) with p

/-- Full idealized uniform-exponent reduction game sampling the mode bit `b` uniformly. -/
noncomputable def bbsQsdhIdealVecGame (P : BiDecodablePairingGroupFamily)
    (r n : ℕ) (d : P.G₀.Desc) (qMax : ℕ) (adversary : Forger) : Game :=
  let q := P.G₀.order d
  (PMF.uniformOfFintype (ZMod q)).bind fun x =>
    (PMF.uniformOfFintype Bool).bind fun b =>
      (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
        (PMF.uniformOfFintype (BBSMask7 q r qMax)).bind fun m7 =>
          bbsRedRunGame P d r adversary x
            (bbsRedEnvOfVecs P r n d qMax x b jStar.val m7.masks m7.es)

private theorem list_drop_headD_of_ofFn {q : ℕ} {m : ℕ} (zs : Fin m → ℕ)
    (idx : ℕ) (hidx : idx < m) :
    ((List.ofFn zs).drop idx).headD 0 % q = ((zs ⟨idx, hidx⟩ : ZMod q)).val := by
  rw [List.headD_eq_head?, List.head?_drop, List.getElem?_ofFn, dite_eq_left hidx]
  simp [ZMod.val_natCast]

private theorem list_drop_take_map_of_ofFn {q : ℕ} {m : ℕ} (zs : Fin m → ℕ)
    (offset len : ℕ) (hle : offset + len ≤ m) :
    (((List.ofFn zs).drop offset).take len).map (· % q) =
      List.ofFn fun i : Fin len => ((zs ⟨offset + i.val, by omega⟩ : ZMod q)).val := by
  refine List.ext_getElem ?_ fun i hi1 hi2 => ?_
  · simp
    omega
  simp only [List.length_map, List.length_take, List.length_drop, List.length_ofFn] at hi1 hi2
  rw [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_ofFn,
    List.getElem_ofFn, ZMod.val_natCast]

private theorem list_drop_take_of_three_ofFn (a b c d : ℕ) {m1 m2 m3 : ℕ}
    (xs1 : Fin m1 → ℕ) (xs2 : Fin m2 → ℕ) (xs3 : Fin m3 → ℕ) :
    let exps := [a, b, c, d] ++ List.ofFn xs1 ++ List.ofFn xs2 ++ List.ofFn xs3
    exps.headD 0 = a ∧ (exps.drop 1).headD 0 = b ∧ (exps.drop 2).headD 0 = c ∧
      (exps.drop 3).headD 0 = d ∧
      ((exps.drop 4).take m1 = List.ofFn xs1) ∧
      ((exps.drop (4 + m1)).take m2 = List.ofFn xs2) ∧
      ((exps.drop (4 + (m1 + m2))).take m3 = List.ofFn xs3) := by
  intro exps
  have hdr4 : exps.drop 4 = List.ofFn xs1 ++ (List.ofFn xs2 ++ List.ofFn xs3) := by
    simp [exps, List.append_assoc]
  have hdrM1 : exps.drop (4 + m1) = List.ofFn xs2 ++ List.ofFn xs3 := by
    rw [← List.drop_drop, hdr4]
    simp
  have hdrM2 : exps.drop (4 + (m1 + m2)) = List.ofFn xs3 := by
    rw [← Nat.add_assoc, ← List.drop_drop, hdrM1]
    simp
  exact ⟨rfl, rfl, rfl, rfl, by rw [hdr4, List.take_left' (by simp)],
    by rw [hdrM1, List.take_left' (by simp)], by rw [hdrM2, List.take_of_length_le (by simp)]⟩

private theorem bbsRedPrepareEnv_ofFn_eq (P : BiDecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) (qMax : ℕ) (x : ZMod (P.G₀.order d)) (b : Bool) (jStar : ℕ)
    (zs : Fin (qMax + 2 * r + 4) → ℕ) :
    let pk₁Word := P.G₁.encode d (x • P.G₁.generator d)
    let powerWords := P.G₀.powerTable d (qMax + 1) x
    let v : Fin (qMax + 2 * r + 4) → ZMod (P.G₀.order d) := fun i => (zs i : ZMod (P.G₀.order d))
    let m7 := (bbsRedVecsEquiv (P.G₀.order d) qMax r).symm v
    bbsRedPrepareEnv P r ⟨n, d, pk₁Word, powerWords⟩ b jStar (List.ofFn zs) =
      bbsRedEnvOfVecs P r n d qMax x b jStar m7.masks m7.es := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  intro pk₁Word powerWords v m7
  rcases list_drop_take_of_three_ofFn (v 0).val (v 1).val (v 2).val (v 3).val
      (fun i : Fin r => (v ⟨4 + i.val, by omega⟩).val)
      (fun i : Fin r => (v ⟨4 + r + i.val, by omega⟩).val)
      (fun i : Fin qMax => (v ⟨4 + 2 * r + i.val, by omega⟩).val) with
    ⟨_, h2_1, h2_2, h2_3, h2_bs, h2_gs, h2_es⟩
  have hsc : ∀ (idx : ℕ) (hidx : idx < qMax + 2 * r + 4) {lhs : ℕ},
      lhs = (v ⟨idx, hidx⟩).val →
      ((List.ofFn zs).drop idx).headD 0 % P.G₀.order d = lhs % P.G₀.order d :=
    fun idx hidx {lhs} h => by
      rw [list_drop_headD_of_ofFn (q := P.G₀.order d) zs idx hidx, h,
        Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hsl : ∀ (off len : ℕ) (hle : off + len ≤ qMax + 2 * r + 4) {lhs : List ℕ},
      lhs = (List.ofFn fun i : Fin len => (v ⟨off + i.val, by omega⟩).val) →
      (((List.ofFn zs).drop off).take len).map (· % P.G₀.order d) = lhs.map (· % P.G₀.order d) :=
    fun off len hle {lhs} h => by
      rw [list_drop_take_map_of_ofFn (q := P.G₀.order d) zs off len hle, h, List.map_ofFn]
      exact congrArg List.ofFn (funext fun i => by simp [v, ZMod.val_natCast])
  have hlen : powerWords.length - 2 = qMax := by simp [powerWords]
  dsimp only [bbsRedEnvOfVecs, bbsRedExps, m7, bbsRedVecsEquiv, Equiv.coe_fn_symm_mk]
  refine bbsRedPrepareEnv_congr P r ⟨n, d, pk₁Word, powerWords⟩ b jStar _ _
    (by simp [v, ZMod.val_natCast]) (hsc 1 (by omega) h2_1) (hsc 2 (by omega) h2_2)
    (hsc 3 (by omega) h2_3) (hsl 4 r (by omega) h2_bs) (hsl (4 + r) r (by omega) h2_gs) ?_
  rw [hlen]
  exact hsl (4 + 2 * r) qMax (by omega)
    (by simpa only [show 4 + 2 * r = 4 + (r + r) by omega] using h2_es)

/-- Statistical closeness of `bbsQsdhIdealVecGame` and `qsdhExperimentAt` on
`bbsToQSDHAdversaryImpl`. -/
theorem bbsQsdhExp_closeTo_vecGame (P : BiDecodablePairingGroupFamily) (r n : ℕ)
    (d : P.G₀.Desc) (qMax : ℕ) (adversary : Forger) :
    CloseTo (bbsQsdhIdealVecGame P r n d qMax adversary)
      (qsdhExperimentAt P.toPairingGroupFamily d qMax (bbsToQSDHAdversaryImpl P r adversary) n)
      ((((qMax + 2 * r + 4 : ℕ) : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let q := P.G₀.order d
  let runVec (x : ZMod q) (b : Bool) (jStar : Fin (dyadicSize qMax))
      (v : Fin (qMax + 2 * r + 4) → ZMod q) : Game :=
    let m7 := (bbsRedVecsEquiv q qMax r).symm v
    bbsRedRunGame P d r adversary x (bbsRedEnvOfVecs P r n d qMax x b jStar.val m7.masks m7.es)
  have hlhs : bbsQsdhIdealVecGame P r n d qMax adversary =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
            (PMF.uniformOfFintype (Fin (qMax + 2 * r + 4) → ZMod q)).bind (runVec x b jStar) := by
    dsimp only [bbsQsdhIdealVecGame]
    refine congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun b =>
      congrArg (PMF.bind _) (funext fun jStar => ?_)))
    exact (Probability.PMF.uniformOfFintype_bind_bijective
      (bbsRedVecsEquiv q qMax r).symm.bijective fun _ => rfl).symm
  have hrhs : qsdhExperimentAt P.toPairingGroupFamily d qMax
        (bbsToQSDHAdversaryImpl P r adversary) n =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype Bool).bind fun b =>
          (PMF.uniformOfFintype (Fin (dyadicSize qMax))).bind fun jStar =>
            ((ProbComp.eval (OracleComp.replicateFin (qMax + 2 * r + 4)
                (P.G₀.sampleExp n d))).map fun v i => (v i : ZMod q)).bind (runVec x b jStar) := by
    dsimp only [qsdhExperimentAt, BonehBoyenSig.qsdhGame]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.pure_bind]
    refine congrArg (PMF.bind _) (funext fun x => ?_)
    rw [eval_bbsToQSDHAdversaryImpl P r n adversary _ (qMax := qMax)
      (by simp [PrimeOrderGroupFamily.length_powerTable])]
    simp only [← OracleComp.map_ofFn_replicateFin, ProbComp.eval_map, pmf_norm,
      Function.comp_def, bbsRedPrepareEnv_ofFn_eq]
    refine congrArg (PMF.bind _) (funext fun b => congrArg (PMF.bind _) (funext fun jStar =>
      congrArg (PMF.bind _) (funext fun zs => ?_)))
    dsimp only [runVec, bbsRedRunGame, bbsAdvInput]
    rw [show (bbsRedEnvOfVecs P r n d qMax x b jStar.val _ _).base.n = n from
      congrArg BBSRedBase.n (bbsRedPrepareEnv_fields P r _ b jStar.val _).1]
    simp only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, bbsQsdhWin]
    exact congrArg (PMF.bind _) (funext fun _ => congrArg PMF.pure (decide_eq_decide.2 Iff.rfl))
  rw [hlhs, hrhs]
  peel_binds
  simpa only [add_zero] using
    (P.G₀.closeTo_replicateFin_sampleExp n d (qMax + 2 * r + 4)).bind
      (fun v _ => CloseTo.refl (runVec x b jStar v))

/-- Decomposing `2 * bbsQsdhIdealVecGame true` into the sum of its `false` and `true` branches. -/
theorem qsdhIdealVecGame_two_mul_apply_true (P : BiDecodablePairingGroupFamily)
    (r n : ℕ) (d : P.G₀.Desc) (qMax : ℕ) (adversary : Forger) :
    let branch := bbsQsdhIdealVecBranch P r n d qMax adversary
    (2 : ℝ≥0∞) * (bbsQsdhIdealVecGame P r n d qMax adversary) true =
      (branch false) true + (branch true) true := by
  intro branch
  have hs : (bbsQsdhIdealVecGame P r n d qMax adversary) true =
      (2 : ℝ≥0∞)⁻¹ * (branch false) true + (2 : ℝ≥0∞)⁻¹ * (branch true) true := by
    dsimp only [bbsQsdhIdealVecGame, branch, bbsQsdhIdealVecBranch]
    simp_rw [uAvg_bind_apply]
    rw [uAvg_comm]
    dsimp only [uAvg]
    rw [Fintype.card_bool, Nat.cast_ofNat, Fintype.sum_bool, add_comm]
  rw [hs, mul_add, ← mul_assoc, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero (by simp),
    one_mul, one_mul]

/-! ### Fiber environment field equations, handler coupling, and post-processing win -/

section FiberEnv

variable (P : BiDecodablePairingGroupFamily) (r n : ℕ) (d : P.G₀.Desc) {qMax : ℕ}
  (x : ZMod (P.G₀.order d))

private theorem bbsRedEnvOfVecs_fields (b : Bool) (jStar : ℕ) (m : BBSMask6 (P.G₀.order d) r)
    (es : Fin qMax → ZMod (P.G₀.order d)) :
    let env := bbsRedEnvOfVecs P r n d qMax x b jStar m es
    BBSRedEnvFields P.toPairingGroupFamily n d (qMax := qMax) x env
        m.bg m.gg m.b₀ m.g₀Exp m.bs m.gs ∧
      env.vecs.es = (List.ofFn fun i => (es i).val) ∧
      env.vecs.jStar = jStar ∧
      env.pre.b = b ∧
      env.pre.fRoots =
        (if b && (jStar < qMax) then (List.ofFn fun i => (es i).val).eraseIdx jStar
        else List.ofFn fun i => (es i).val) ∧
      env.pre.fCoeffs = BonehBoyenSig.polyProd (P.G₀.order d) 1 env.pre.fRoots := by
  have : NeZero (P.G₀.order d) := ⟨(P.G₀.prime_order d).ne_zero⟩
  rcases list_drop_take_of_three_ofFn m.bg.val m.gg.val m.b₀.val m.g₀Exp.val
      (fun i : Fin r => (m.bs i).val) (fun i : Fin r => (m.gs i).val)
      (fun i : Fin qMax => (es i).val) with ⟨h0, h1, h2, h3, hbs, hgs, hes⟩
  have hpw : (P.G₀.powerTable d (qMax + 1) x).length - 2 = qMax := by
    simp [PrimeOrderGroupFamily.length_powerTable]
  obtain ⟨hbase, hbg, hgg, hb₀, hg₀, hbs', hgs', hes', hjStar, hb, hfRoots, hfCoeffs⟩ :=
    bbsRedPrepareEnv_fields P r
      ⟨n, d, P.G₁.encode d (x • P.G₁.generator d), P.G₀.powerTable d (qMax + 1) x⟩ b jStar
      (bbsRedExps m es)
  have hmapZ : ∀ {k : ℕ} (f : Fin k → ZMod (P.G₀.order d)),
      (List.ofFn fun i : Fin k => (f i).val).map (· % P.G₀.order d) =
        List.ofFn fun i : Fin k => (f i).val := fun f => by
    rw [List.map_ofFn]
    simp [Function.comp_def, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  have hmapEs : (((bbsRedExps m es).drop (4 + 2 * r)).take qMax).map (· % P.G₀.order d) =
      List.ofFn fun i => (es i).val := by
    dsimp only [bbsRedExps]
    rw [show 4 + 2 * r = 4 + (r + r) by omega, hes, hmapZ]
  have hsc : ∀ {a b : ℕ} {z : ZMod (P.G₀.order d)}, a = b % P.G₀.order d → b = z.val → a = z.val :=
    fun h1 h2 => by rw [h1, h2, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  dsimp only [bbsRedEnvOfVecs]
  dsimp only [bbsRedExps] at *
  refine ⟨⟨congrArg BBSRedBase.n hbase, congrArg BBSRedBase.d hbase,
      congrArg BBSRedBase.powerWords hbase, hsc hbg h0, hsc hgg h1, hsc hb₀ h2, hsc hg₀ h3,
      by rw [hbs', hbs, hmapZ], by rw [hgs', hgs, hmapZ]⟩,
    by rw [hes', hpw, hmapEs], hjStar, hb, by rw [hfRoots, hpw, hmapEs], hfCoeffs⟩

/-- Exact field identities for `bbsRedFiberEnv`. -/
theorem bbsRedFiberEnv_fields (b : Bool) (jStar : ℕ) {fVal : ZMod (P.G₀.order d)} (hf : fVal ≠ 0)
    (bg b₀ : ZMod (P.G₀.order d)) (bs : Fin r → ZMod (P.G₀.order d))
    (w : BBSKeyTuple (P.G₀.order d) r) (es : Fin qMax → ZMod (P.G₀.order d)) :
    have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
    let φ (z : ZMod (P.G₀.order d)) := (bbsRedMaskBijection fVal z x hf).symm
    let env := bbsRedFiberEnv P r n d x b jStar hf bg b₀ bs w es
    BBSRedEnvFields P.toPairingGroupFamily n d (qMax := qMax) x env
        bg (φ bg w.w₀) b₀ (φ b₀ w.w₁) bs (fun i => φ (bs i) (w.wi i)) ∧
      env.vecs.es = (List.ofFn fun i => (es i).val) ∧
      env.vecs.jStar = jStar ∧
      env.pre.b = b ∧
      env.pre.fRoots =
        (if b && (jStar < qMax) then (List.ofFn fun i => (es i).val).eraseIdx jStar
        else List.ofFn fun i => (es i).val) ∧
      env.pre.fCoeffs = BonehBoyenSig.polyProd (P.G₀.order d) 1 env.pre.fRoots := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  exact bbsRedEnvOfVecs_fields P r n d x b jStar _ es

private theorem bbsRedEnv_params_of_fRoots (b : Bool) (jStar : ℕ)
    (bg b₀ : ZMod (P.G₀.order d)) (bs : Fin r → ZMod (P.G₀.order d))
    (w : BBSKeyTuple (P.G₀.order d) r) (es : Fin qMax → ZMod (P.G₀.order d))
    {fVal : ZMod (P.G₀.order d)} (hf : fVal ≠ 0)
    (hfRoots : rootsProd x (bbsRedFiberEnv P r n d x b jStar hf bg b₀ bs w es).pre.fRoots = fVal) :
    let env := bbsRedFiberEnv P r n d x b jStar hf bg b₀ bs w es
    bbsRedEnvParams P.toPairingGroupFamily d r x fVal env = bbsRedKeyParams P d w ∧
      env.pre.pkWord = bbsRedKeyPK P d x w := by
  have hprime : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  have : NeZero (P.G₀.order d) := ⟨hprime.elim.ne_zero⟩
  intro env
  let φ (z : ZMod (P.G₀.order d)) := (bbsRedMaskBijection fVal z x hf).symm
  have hfld := (bbsRedFiberEnv_fields P r n d x b jStar hf bg b₀ bs w es).1
  have hparams : bbsRedEnvParams P.toPairingGroupFamily d r x fVal env = bbsRedKeyParams P d w := by
    have hget : ∀ {v : Fin r → ZMod (P.G₀.order d)} {ys : List ℕ},
        ys = List.ofFn (fun i => (v i).val) →
          ∀ i : Fin r, (ys.getD i.val 0 : ZMod (P.G₀.order d)) = v i :=
      fun h i => by simp [h, List.getD_eq_getElem?_getD]
    dsimp only [bbsRedEnvParams, bbsRedParamsOf, bbsRedKeyParams]
    rw [show env.masks.bg = bg.val from hfld.hbg, show env.masks.gg = (φ bg w.w₀).val from hfld.hgg,
      show env.masks.b₀ = b₀.val from hfld.hb₀,
      show env.masks.g₀Exp = (φ b₀ w.w₁).val from hfld.hg₀]
    simp only [ZMod.natCast_zmod_val, hget (show env.vecs.bs = _ from hfld.hbs),
      hget (show env.vecs.gs = _ from hfld.hgs), φ]
    simp [bbsRedMaskBijection, ← mul_assoc, mul_inv_cancel₀ hf]
  refine ⟨hparams, ?_⟩
  let p := bbsRedEnvParams P.toPairingGroupFamily d r x (rootsProd x env.pre.fRoots) env
  have hpk : env.pre.pkWord = encPKPayloadWord ⟨⟨P.G₀.encode d p.g₀, P.G₀.encode d p.h₀,
      List.ofFn fun i => P.G₀.encode d (p.h i)⟩, P.G₁.encode d (x • P.G₁.generator d)⟩ :=
    bbsRedPrepareEnv_pkWord P r n d (qMax := qMax) x b jStar
      (bbsRedExps ⟨bg, φ bg w.w₀, b₀, φ b₀ w.w₁, bs, fun i => φ (bs i) (w.wi i)⟩ es)
  rw [hpk]
  dsimp only [p]
  rw [hfRoots, hparams]
  rfl

/-- Unfolding `bbsRedRunGame` on a `bbsRedFiberEnv` whose root product equals `fVal`. -/
theorem bbsRedRunGame_fiberEnv_eq (adversary : Forger) (b : Bool) (jStar : ℕ)
    {fVal : ZMod (P.G₀.order d)} (hf : fVal ≠ 0)
    (bg b₀ : ZMod (P.G₀.order d)) (bs : Fin r → ZMod (P.G₀.order d))
    (w : BBSKeyTuple (P.G₀.order d) r) (es : Fin qMax → ZMod (P.G₀.order d))
    (hfRoots : rootsProd x (bbsRedFiberEnv P r n d x b jStar hf bg b₀ bs w es).pre.fRoots = fVal) :
    let env := bbsRedFiberEnv P r n d x b jStar hf bg b₀ bs w es
    bbsRedRunGame P d r adversary x env =
      (ProbOracleComp.runWith (fun req st => ProbComp.eval (bbsRedHandler P r env req st))
        (bbsAdvAt P d n adversary x w) []).map fun ((mW, sW), _) =>
          bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env (mW, sW)) := by
  intro env
  have hbaseN := (bbsRedFiberEnv_fields P r n d x b jStar hf bg b₀ bs w es).1.hn
  have hpk := (bbsRedEnv_params_of_fRoots P r n d x b jStar bg b₀ bs w es hf hfRoots).2
  dsimp only [bbsRedRunGame, bbsAdvAt]
  rw [hbaseN, hpk, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)

/-- Projection from the reduction handler's `List (ℕ × List ℕ)` state to the tape oracle's log. -/
@[expose] noncomputable def bbsStateProj (q : ℕ) (st : List (ℕ × List ℕ)) :
    List (ZMod q × List Bool) :=
  st.map fun p => ((p.1 : ZMod q), encList encNat p.2)

/-- Evaluation of `bbsRedHandler` at a non-special query index in `bbsRedFiberEnv`. -/
theorem bbsRedEnv_step_nonSpecial_eval (b : Bool) (jStar : ℕ)
    {fVal : ZMod (P.G₀.order d)} (hf : fVal ≠ 0)
    (bg b₀ : ZMod (P.G₀.order d)) (bs : Fin r → ZMod (P.G₀.order d))
    (w : BBSKeyTuple (P.G₀.order d) r) (es : Fin qMax → ZMod (P.G₀.order d))
    (req : Unit × List Bool) (m : Fin r → ZMod (P.G₀.order d))
    (hm : decodeMsgVector (P.G₀.order d) r req.2 = some m)
    (st : List (ℕ × List ℕ)) (hlen : st.length < qMax)
    (hnotSpec : ¬(b = true ∧ st.length = jStar ∧ jStar < qMax))
    (hroots :
      let rootsJ := if b && (jStar < qMax) then
        omitTwoIdx jStar st.length (List.ofFn fun i : Fin qMax => (es i).val)
      else (List.ofFn fun i : Fin qMax => (es i).val).eraseIdx st.length
      rootsJ.length ≤ qMax ∧ rootsProd x rootsJ = (x + es ⟨st.length, hlen⟩)⁻¹ * fVal) :
    let q := P.G₀.order d
    let env := bbsRedFiberEnv P r n d x b jStar hf bg b₀ bs w es
    let params := bbsRedKeyParams P d w
    let e := es ⟨st.length, hlen⟩
    let mNats := List.ofFn fun i : Fin r => (m i).val
    ProbComp.eval (bbsRedHandler P r env req st) =
      (ProbComp.eval (P.G₀.sampleExp n d)).map fun sRaw : ℕ =>
        (encSigPayloadWord ⟨P.G₀.encode d (signVal params x m e (sRaw : ZMod q)).A,
            e.val, (sRaw : ZMod q).val⟩,
          (e.val, mNats) :: st) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q env params e mNats
  let φ (z : ZMod q) := (bbsRedMaskBijection fVal z x hf).symm
  obtain ⟨hfld, hesL, hjStar, hb, _, _⟩ := bbsRedFiberEnv_fields P r n d x b jStar hf bg b₀ bs w es
  have hparEq : bbsRedParamsOf P.toPairingGroupFamily d r x fVal bg (φ bg w.w₀) b₀ (φ b₀ w.w₁)
      bs (fun i => φ (bs i) (w.wi i)) = params := by
    dsimp only [bbsRedParamsOf, params, bbsRedKeyParams, toBBSParams]
    simp [φ, bbsRedMaskBijection, ← mul_assoc, mul_inv_cancel₀ hf]
  have hqM : env.vecs.es.length = qMax := by rw [show env.vecs.es = _ from hesL, List.length_ofFn]
  have hcondF : (env.pre.b && (st.length == env.vecs.jStar) &&
      (env.vecs.jStar < env.vecs.es.length)) = false := by
    rw [show env.pre.b = b from hb, show env.vecs.jStar = jStar from hjStar, hqM]
    simpa [Bool.and_eq_true, beq_iff_eq] using hnotSpec
  rw [eval_bbsRedHandler_some P r env req st hfld.hn hfld.hd m hm]
  refine congrArg (PMF.map · _) (funext fun sRaw => ?_)
  simpa only [hparEq] using bbsRedHandlerPost_nonSpecial_encode P d (qMax := qMax) x env fVal
    bg (φ bg w.w₀) b₀ (φ b₀ w.w₁) bs (fun i => φ (bs i) (w.wi i)) hfld st.length m sRaw st
    e (by simp [show env.vecs.es = _ from hesL, e, List.getD_eq_getElem?_getD, hlen]) hcondF
    (by
      rw [show env.pre.b = b from hb, show env.vecs.jStar = jStar from hjStar, hqM,
        show env.vecs.es = _ from hesL]
      exact hroots)

/-- Step-level coupling of `bbsRedHandler` to `bbsTapeFunctionOracle` at any non-special query. -/
theorem bbsRedEnv_step_nonSpecial (b : Bool) (jStar : ℕ)
    {fVal : ZMod (P.G₀.order d)} (hf : fVal ≠ 0)
    (bg b₀ : ZMod (P.G₀.order d)) (bs : Fin r → ZMod (P.G₀.order d))
    (w : BBSKeyTuple (P.G₀.order d) r) (es : Fin qMax → ZMod (P.G₀.order d))
    (req : Unit × List Bool) (st : List (ℕ × List ℕ)) (hlen : st.length < qMax)
    (heNZ : x + es ⟨st.length, hlen⟩ ≠ 0)
    (hnotSpec : ¬(b = true ∧ st.length = jStar ∧ jStar < qMax))
    (hroots :
      let rootsJ := if b && (jStar < qMax) then
        omitTwoIdx jStar st.length (List.ofFn fun i : Fin qMax => (es i).val)
      else (List.ofFn fun i : Fin qMax => (es i).val).eraseIdx st.length
      rootsJ.length ≤ qMax ∧ rootsProd x rootsJ = (x + es ⟨st.length, hlen⟩)⁻¹ * fVal) :
    let q := P.G₀.order d
    let env := bbsRedFiberEnv P r n d x b jStar hf bg b₀ bs w es
    let params := bbsRedKeyParams P d w
    ((ProbComp.eval (bbsRedHandler P r env req st)).map (fun (a, s') => (a, bbsStateProj q s'))) =
      bbsTapeFunctionOracle P n d r params x es req (bbsStateProj q st) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro q env params
  cases hm : decodeMsgVector q r req.2 with
  | none =>
    rw [eval_bbsRedHandler_none P r env req st
      (bbsRedFiberEnv_fields P r n d x b jStar hf bg b₀ bs w es).1.hd hm,
      bbsTapeFunctionOracle_none P n d r params x es hm]
    simp
  | some m =>
    rw [bbsRedEnv_step_nonSpecial_eval P r n d x b jStar hf bg b₀ bs w es req m hm st
      hlen hnotSpec hroots, PMF.map_comp, bbsTapeFunctionOracle_some P n d r params x es hm]
    simp only [show (bbsStateProj q st).length = st.length by simp [bbsStateProj], hlen,
      ↓reduceDIte]
    refine congrArg (PMF.map · _) (funext fun sRaw => ?_)
    simp only [Function.comp_def, bbsSignResp_of_ne P d params x m heNZ, bbsStateProj,
      List.map_cons, ZMod.natCast_zmod_val, encodeMsgVector_eq_of_decode_eq_some hm]
    rfl

/-- Lifts step-level coupling between `bbsRedHandler` and `bbsTapeFunctionOracle` to full
query-bounded executions starting from any state of length at least `lo`. -/
theorem bbsRedEnv_runWith_of_step (env : BBSRedEnv P.toPairingGroupFamily)
    (params : Params (P.G₀.Carrier d) (P.G₁.Carrier d) (P.GT.Carrier d) (P.G₀.order d) r)
    (es : Fin qMax → ZMod (P.G₀.order d)) (lo : ℕ)
    (hstep : ∀ req (st : List (ℕ × List ℕ)), lo ≤ st.length → st.length < qMax →
      ((ProbComp.eval (bbsRedHandler P r env req st)).map
          (fun (a, s') => (a, bbsStateProj (P.G₀.order d) s'))) =
        bbsTapeFunctionOracle P n d r params x es req (bbsStateProj (P.G₀.order d) st))
    {α : Type} {k : ℕ} {prog : FunctionOracleComp Unit α} (hQ : prog.IsQueryBounded k)
    (st : List (ℕ × List ℕ)) (hlo : lo ≤ st.length) (hk : st.length + k ≤ qMax) :
    (ProbOracleComp.runWith (fun req s => ProbComp.eval (bbsRedHandler P r env req s)) prog st).map
        (fun (a, s') => (a, bbsStateProj (P.G₀.order d) s')) =
      ProbOracleComp.runWith (bbsTapeFunctionOracle P n d r params x es) prog
        (bbsStateProj (P.G₀.order d) st) := by
  let inv (rem : ℕ) (s : List (ℕ × List ℕ)) : Prop := lo ≤ s.length ∧ s.length + rem ≤ qMax
  have hcomm := (hQ.run_interpret_bind_comm_of_invariant
    (fun req s => ProbComp.eval (bbsRedHandler P r env req s))
    (fun (_ : Unit) => bbsTapeFunctionOracle P n d r params x es)
    (fun _ => PMF.pure ()) (bbsStateProj (P.G₀.order d)) inv (fun _ _ h => ⟨h.1, by omega⟩)
    (fun rem req s hs => ⟨by
      simp only [PMF.pure_map, PMF.pure_bind]
      rw [← hstep req s hs.1 (by omega), PMF.map_comp]
      rfl, fun ans s' hm => by
      obtain ⟨h1, h2⟩ := bbsRedHandler_length_bounds P r env req s hm
      exact ⟨hs.1.trans h1, by omega⟩⟩) ⟨hlo, hk⟩).1
  have hproj := congrArg (PMF.map Prod.snd) hcomm
  simp only [PMF.pure_map, PMF.pure_bind, PMF.map_bind,
    ← ProbOracleComp.runWith_eq_run_interpret] at hproj
  simpa only [PMF.map, Function.comp_def, PMF.bind_bind, PMF.pure_bind, Prod.eta,
    PMF.bind_pure] using hproj

/-- Fiber-level `(q + 1)`-SDH extraction criterion for `bbsRedPost` on `bbsRedFiberEnv`. -/
theorem bbsRedFiberEnv_post_win (b : Bool) (jStar : ℕ)
    {fVal : ZMod (P.G₀.order d)} (hf : fVal ≠ 0)
    (bg b₀ : ZMod (P.G₀.order d)) (bs : Fin r → ZMod (P.G₀.order d))
    (w : BBSKeyTuple (P.G₀.order d) r) (es : Fin qMax → ZMod (P.G₀.order d))
    {mStar : Fin r → ZMod (P.G₀.order d)} {aStar : P.G₀.Carrier d}
    {eStar sStar : ZMod (P.G₀.order d)}
    (hx : x ≠ 0)
    (hfRoots : rootsProd x (bbsRedFiberEnv P r n d x b jStar hf bg b₀ bs w es).pre.fRoots = fVal)
    (hver : Verify (bbsRedKeyParams P d w) (x • P.G₁.generator d) mStar ⟨aStar, eStar, sStar⟩)
    (hok :
      let env := bbsRedFiberEnv P r n d x b jStar hf bg b₀ bs w es
      x + eStar = 0 ∨
        (bbsLinComb bg b₀ bs sStar mStar * (-eStar) +
          (fVal⁻¹ * bbsLinComb w.w₀ w.w₁ w.wi sStar mStar -
            bbsLinComb bg b₀ bs sStar mStar * x)) * rootsProd (-eStar) env.pre.fRoots ≠ 0) :
    let env := bbsRedFiberEnv P r n d x b jStar hf bg b₀ bs w es
    bbsQsdhWin P.toPairingGroupFamily d x (bbsRedPost P r env
      (encodeMsgVector mStar, encSigPayloadWord ⟨P.G₀.encode d aStar, eStar.val, sStar.val⟩)) =
      true := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  intro env
  let q := P.G₀.order d
  have hparams := (bbsRedEnv_params_of_fRoots P r n d x b jStar bg b₀ bs w es hf hfRoots).1
  have hfld := (bbsRedFiberEnv_fields P r n d x b jStar hf bg b₀ bs w es).1
  have hB' : bbsLinComb env.masks.bg env.masks.b₀
      (fun i => (env.vecs.bs.getD i.val 0 : ZMod q)) sStar mStar =
      bbsLinComb bg b₀ bs sStar mStar := by
    simp [bbsLinComb, show env.masks.bg = bg.val from hfld.hbg,
      show env.masks.b₀ = b₀.val from hfld.hb₀, show env.vecs.bs = _ from hfld.hbs,
      List.getD_eq_getElem?_getD]
  have hC' : bbsLinComb env.masks.gg env.masks.g₀Exp
      (fun i => (env.vecs.gs.getD i.val 0 : ZMod q)) sStar mStar =
      fVal⁻¹ * bbsLinComb w.w₀ w.w₁ w.wi sStar mStar - bbsLinComb bg b₀ bs sStar mStar * x := by
    simp only [bbsLinComb, show env.masks.gg = _ from hfld.hgg,
      show env.masks.g₀Exp = _ from hfld.hg₀, show env.vecs.gs = _ from hfld.hgs,
      ZMod.natCast_zmod_val, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte,
      Option.getD_some]
    exact bbsRed_mask_lin fVal x hf bg b₀ bs w sStar mStar
  exact bbsRedPost_qsdhWin_of_verify P r n d (qMax := qMax) x hx b jStar _
    (mStar := mStar) (aStar := aStar) (eStar := eStar) (sStar := sStar)
    (by
      change Verify (bbsRedEnvParams _ d r x (rootsProd x env.pre.fRoots) env) _ _ _
      rw [hfRoots, hparams]
      exact hver)
    (by
      change x + eStar = 0 ∨
        (bbsLinComb (env.masks.bg : ZMod q) (env.masks.b₀ : ZMod q)
            (fun i => (env.vecs.bs.getD i.val 0 : ZMod q)) sStar mStar * (-eStar) +
          bbsLinComb (env.masks.gg : ZMod q) (env.masks.g₀Exp : ZMod q)
            (fun i => (env.vecs.gs.getD i.val 0 : ZMod q)) sStar mStar) *
          rootsProd (-eStar) env.pre.fRoots ≠ 0
      rw [hB', hC']
      exact hok)

end FiberEnv

/-- Rewriting `bbsUniformWordGameType` as an average over `(x, es, w)` under the tape oracle. -/
theorem bbsRed_evalType_pmf_eq (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (r n qMax : ℕ) (adversary : Forger)
    (hQ : BBSKeyQB P d r n qMax adversary) (isType1 : Bool) :
    let q := P.G₀.order d
    bbsUniformWordGameType P d r adversary n isType1 =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
          (PMF.uniformOfFintype (BBSKeyTuple q r)).bind fun w =>
            (bbsTapeRun P n d x w es (bbsAdvAt P d n adversary x w) []).map
              (bbsWinType P d r (bbsRedKeyPK P d x w) x isType1) := by
  intro q
  have h1 : bbsUniformWordGameType P d r adversary n isType1 =
      (PMF.uniformOfFintype (ZMod q)).bind fun x =>
        (PMF.uniformOfFintype (BBSKeyTuple q r)).bind fun w =>
          (PMF.uniformOfFintype (Fin qMax → ZMod q)).bind fun es =>
            (bbsTapeRun P n d x w es (bbsAdvAt P d n adversary x w) []).map
              (bbsWinType P d r (bbsRedKeyPK P d x w) x isType1) := by
    dsimp only [bbsUniformWordGameType]
    relabel_uniform ← (bbsKeyTupleEquiv q r) with p
    rcases p with ⟨x, w⟩
    obtain ⟨hx, hvec⟩ := Prod.mk.inj ((bbsKeyTupleEquiv q r).symm_apply_apply (x, w))
    rw [show (bbsKeyTupleEquiv q r) (x, w) 2 = x from hx,
      show bbsKeyVecToTuple ((bbsKeyTupleEquiv q r) (x, w)) = w from hvec]
    change (ProbOracleComp.runWith _ (bbsAdvAt P d n adversary x w) []).map _ = _
    rw [← runWith_bbsTapeWord_eq_uniform P n d r _ x _ (hQ x w), PMF.map_bind]
    rfl
  rw [h1]
  pmf_swap

end Cslib.Crypto.BBSPlusSig.Internal
