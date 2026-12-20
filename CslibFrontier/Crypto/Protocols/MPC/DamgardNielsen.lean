/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.AllToAll
public import CslibFrontier.Crypto.Protocols.MPC.Broadcast
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Linear
public import Mathlib.Data.Matrix.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.UniformRelabel

/-!
# Damgård–Nielsen `(t, 2t)` Double-Sharing and 1-Round Online Multiplication

This module formalizes standalone intermediate algebraic and hybrid-MPC building blocks toward
honest-majority Shamir multiplication (`#5293`) over a finite field `F`, inspired by the
double-sharing and online multiplication technique of Damgård and Nielsen (CRYPTO 2007) and built
on `Cslib.Crypto.Protocols.SecretSharing.Shamir` and `Cslib.Crypto.Protocols.MPC`:

1. **Random `(t, 2t)` Double-Sharings (`DoubleShare`, `doubleParams`, `DealtDoubleShare`,
   `sampleDoubleShare`, `doubleShareSpec`, `doubleShareWorld`):** a pair `([r]_t, [r]_{2t})` of
   independent Shamir sharings ([Shamir1979]) of the same secret `r : F` at degrees `t` and `2t`
   whenever `2 * t < Fintype.card Party`. We prove consistency (`reconstruct_degT_deal` and
   `reconstruct_deg2T_deal`) and `t`-threshold joint-view independence (`I.card ≤
   params.threshold`), showing that `(r, I.restrict sh)` is jointly uniform on `F × (I →
   DoubleShare F)` (`eval_map_secret_and_restrict_sampleDoubleShare`, and in batches via
   `eval_map_secrets_and_restrict_sampleDoubleShareBatch`).
2. **Vandermonde MDS Batch Extraction (`vandermondeExtractMatrix`, `vandermondeExtract`,
   `sampleDoubleShareBatch`, `dealWithCorrupt`, `eval_map_vandermondeExtract_dealWithCorrupt`):**
   combining `m` party-dealt double-sharings via the `(m - t) × m` Vandermonde MDS matrix over
   `params.point` extracts `m - t` independent uniform double-sharings whenever at most `t`
   corrupted parties supply arbitrary deterministic valid double-sharings. Every `(m - t) ×
   (m - t)` column submatrix of `vandermondeExtractMatrix` is invertible by
   `Matrix.det_vandermonde_ne_zero_iff`, yielding exact distributional equality with
   `sampleDoubleShareBatch`.
3. **1-Round Broadcast Online Multiplication (`dn07MulStep`, `dn07MulFinish`, `dn07MulSchedule`,
   `dn07MulProtocol`, `dn07MulFunctionality`, `dn07MulSim`):** given degree-`t` shares of `x` and
   `y` and a double-sharing `([r]_t, [r]_{2t})` from `doubleShareWorld`, parties locally compute
   `[x * y - r]_{2t}`, broadcast `d = x * y - r` in one all-to-all round, and locally output
   `[z]_t = d + [r]_t`. We prove all-party output reconstruction to `a * b` for all `2 * t < m`
   (`reconstruct_output_dn07MulProtocol`), exact simulation privacy on degree-`t` Shamir input
   shares for all `2 * t < m` (`idealJoint_eq_realJoint_dn07MulProtocol_of_shares`), and
   unconditional `PerfectSemiHonestPrivate` at the tight threshold `2 * t + 1 = m`
   (`perfectSemiHonestPrivate_dn07Mul`).

## Main results

* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.eval_map_secret_and_restrict_sampleDoubleShare`:
  joint uniformity of the secret and any `≤ t` coalition's view under `sampleDoubleShare`.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.eval_map_vandermondeExtract_dealWithCorrupt`:
  exact distributional equality of `vandermondeExtract` applied to `dealWithCorrupt` with
  `sampleDoubleShareBatch`.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.eval_map_secrets_and_restrict_sampleDoubleShareBatch`:
  joint uniformity of the secrets and any `≤ t` coalition's views under `sampleDoubleShareBatch`.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.evalWith_dn07MulProtocol`: world-parametric execution
  law for `dn07MulProtocol params` in any `doubleShareSpec F m` oracle world `W`.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.reconstruct_output_dn07MulProtocol`:
  all-party Lagrange reconstruction of `dn07MulProtocol` outputs to `a * b` on degree-`t` inputs.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.idealJoint_eq_realJoint_dn07MulProtocol_of_shares`:
  exact real/ideal joint view-and-output simulation on degree-`t` Shamir inputs for `2 * t < m`.
* `Cslib.Crypto.Protocols.MPC.DamgardNielsen.perfectSemiHonestPrivate_dn07Mul`:
  unconditional `PerfectSemiHonestPrivate` of `dn07MulProtocol` in `doubleShareWorld` at the
  tight threshold `2 * t + 1 = m`.

## Scope

* This module targets standalone building blocks (`#5293`) rather than a full end-to-end
  Damgård–Nielsen preprocessing-and-online MPC protocol, and therefore does not register a
  `CslibFrontierResults/` theorem entry.
* `dn07MulProtocol` uses a 1-round all-to-all broadcast (`O(n²)` field messages via
  `allToAllSchedule`) rather than the `O(n)` designated-king opening optimization.
* `dealWithCorrupt` models a standalone `ProbComp` with static deterministic valid adversarial
  dealings `adv : (i : I) → DealtDoubleShare` rather than an interactive subprotocol realizing
  `doubleShareWorld`; `eval_map_vandermondeExtract_dealWithCorrupt` characterizes the extracted
  output distribution (`sampleDoubleShareBatch`) without modeling joint input-share views of
  corrupted dealers.
* `PerfectSemiHonestPrivate` for `dn07MulProtocol` is proved against unbounded `ProbComp`
  simulators under passive (semi-honest) static corruptions.

## References

* [A. Shamir, *How to Share a Secret*][Shamir1979].
* Background technique: Ivan Damgård and Jesper Buus Nielsen, "Scalable and Unconditionally
  Secure Multiparty Computation", CRYPTO 2007.
-/

public section

namespace Cslib.Crypto.Protocols.MPC.DamgardNielsen

open Cslib.Probability Cslib.ProbComp
open Cslib.Crypto.Protocols.SecretSharing
open Cslib.Crypto.Protocols.MPC

/-! ### 1. Random `(t, 2t)` Double-Sharings -/

/-- Shamir parameters at degree `2 * params.threshold` sharing the exact same evaluation points
as `params`, valid whenever `2 * params.threshold < Fintype.card Party`. -/
@[expose, reducible] def doubleParams {F Party : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party) :
    Shamir.Params F Party where
  threshold := 2 * params.threshold
  threshold_lt_card := h2t
  point := params.point
  point_injective := params.point_injective
  point_nonzero := params.point_nonzero

/-- One party's share pair in a Damgård–Nielsen `(t, 2t)` double-sharing. -/
structure DoubleShare (F : Type*) where
  /-- Degree-`t` Shamir share `[r]_t`. -/
  degT : F
  /-- Degree-`2t` Shamir share `[r]_{2t}` of the same secret `r`. -/
  deg2T : F
  deriving DecidableEq, Repr

namespace DoubleShare

/-- Extensionality for `DoubleShare`. -/
@[ext] theorem ext {F : Type*} {x y : DoubleShare F} (h1 : x.degT = y.degT)
    (h2 : x.deg2T = y.deg2T) : x = y := by
  cases x; cases y; congr

instance {F : Type*} [Fintype F] : Fintype (DoubleShare F) :=
  Fintype.ofEquiv (F × F)
    { toFun := fun p => ⟨p.fst, p.snd⟩
      invFun := fun s => (s.degT, s.deg2T)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

instance {F : Type*} [Zero F] : Zero (DoubleShare F) :=
  ⟨⟨0, 0⟩⟩

instance {F : Type*} [Zero F] : Nonempty (DoubleShare F) :=
  ⟨0⟩

instance {F : Type*} [Add F] : Add (DoubleShare F) :=
  ⟨fun x y => ⟨x.degT + y.degT, x.deg2T + y.deg2T⟩⟩

instance {F : Type*} [Neg F] : Neg (DoubleShare F) :=
  ⟨fun x => ⟨-x.degT, -x.deg2T⟩⟩

instance {F : Type*} [Sub F] : Sub (DoubleShare F) :=
  ⟨fun x y => ⟨x.degT - y.degT, x.deg2T - y.deg2T⟩⟩

instance {F : Type*} [SMul F F] : SMul F (DoubleShare F) :=
  ⟨fun c x => ⟨c • x.degT, c • x.deg2T⟩⟩

@[simp] theorem zero_degT {F : Type*} [Zero F] : (0 : DoubleShare F).degT = 0 := rfl
@[simp] theorem zero_deg2T {F : Type*} [Zero F] : (0 : DoubleShare F).deg2T = 0 := rfl
@[simp] theorem add_degT {F : Type*} [Add F] (x y : DoubleShare F) :
    (x + y).degT = x.degT + y.degT := rfl
@[simp] theorem add_deg2T {F : Type*} [Add F] (x y : DoubleShare F) :
    (x + y).deg2T = x.deg2T + y.deg2T := rfl
@[simp] theorem neg_degT {F : Type*} [Neg F] (x : DoubleShare F) : (-x).degT = -x.degT := rfl
@[simp] theorem neg_deg2T {F : Type*} [Neg F] (x : DoubleShare F) : (-x).deg2T = -x.deg2T := rfl
@[simp] theorem sub_degT {F : Type*} [Sub F] (x y : DoubleShare F) :
    (x - y).degT = x.degT - y.degT := rfl
@[simp] theorem sub_deg2T {F : Type*} [Sub F] (x y : DoubleShare F) :
    (x - y).deg2T = x.deg2T - y.deg2T := rfl
@[simp] theorem smul_degT {F : Type*} [SMul F F] (c : F) (x : DoubleShare F) :
    (c • x).degT = c • x.degT := rfl
@[simp] theorem smul_deg2T {F : Type*} [SMul F F] (c : F) (x : DoubleShare F) :
    (c • x).deg2T = c • x.deg2T := rfl

instance {F : Type*} [AddCommGroup F] : AddCommGroup (DoubleShare F) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance {F : Type*} [Field F] : Module F (DoubleShare F) where
  one_smul a := by ext <;> simp
  mul_smul a b x := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [mul_add]
  add_smul a b x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

@[simp] theorem sum_degT {ι F : Type*} [AddCommGroup F] (S : Finset ι)
    (f : ι → DoubleShare F) : (∑ j ∈ S, f j).degT = ∑ j ∈ S, (f j).degT :=
  map_sum (⟨⟨degT, rfl⟩, fun _ _ => rfl⟩ : DoubleShare F →+ F) f S

@[simp] theorem sum_deg2T {ι F : Type*} [AddCommGroup F] (S : Finset ι)
    (f : ι → DoubleShare F) : (∑ j ∈ S, f j).deg2T = ∑ j ∈ S, (f j).deg2T :=
  map_sum (⟨⟨deg2T, rfl⟩, fun _ _ => rfl⟩ : DoubleShare F →+ F) f S

end DoubleShare

/-- Extract the degree-`t` share vector from a double-sharing across all parties. -/
@[expose] def degTShares {F Party : Type*} (sh : Party → DoubleShare F) : Party → F :=
  fun i => (sh i).degT

/-- Extract the degree-`2t` share vector from a double-sharing across all parties. -/
@[expose] def deg2TShares {F Party : Type*} (sh : Party → DoubleShare F) : Party → F :=
  fun i => (sh i).deg2T

@[simp] theorem degTShares_apply {F Party : Type*} (sh : Party → DoubleShare F) (i : Party) :
    degTShares sh i = (sh i).degT := rfl

@[simp] theorem deg2TShares_apply {F Party : Type*} (sh : Party → DoubleShare F) (i : Party) :
    deg2TShares sh i = (sh i).deg2T := rfl

/-- Complete witness data (secret and both Shamir tail randomness vectors) for a valid `(t, 2t)`
double-sharing. -/
structure DealtDoubleShare {F Party : Type*} [Field F] [Fintype Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party) where
  /-- Shared field secret `r`. -/
  secret : F
  /-- Degree-`< t` tail coefficients for `[r]_t`. -/
  randT : Shamir.Randomness params
  /-- Degree-`< 2t` tail coefficients for `[r]_{2t}`. -/
  rand2T : Shamir.Randomness (doubleParams params h2t)

namespace DealtDoubleShare

section
variable {F Party : Type*} [Field F] [Fintype Party]
  {params : Shamir.Params F Party} {h2t : 2 * params.threshold < Fintype.card Party}

/-- Extensionality for `DealtDoubleShare`. -/
@[ext] theorem ext {x y : DealtDoubleShare params h2t} (hs : x.secret = y.secret)
    (hT : x.randT = y.randT) (h2 : x.rand2T = y.rand2T) : x = y := by
  cases x; cases y; congr

instance [Fintype F] : Fintype (DealtDoubleShare params h2t) :=
  Fintype.ofEquiv
    (F × Shamir.Randomness params × Shamir.Randomness (doubleParams params h2t))
    { toFun := fun (sec, rT, r2T) => ⟨sec, rT, r2T⟩
      invFun := fun d => (d.secret, d.randT, d.rand2T)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Deal party shares from a `DealtDoubleShare`. -/
@[expose] noncomputable def deal (d : DealtDoubleShare params h2t) (i : Party) :
    DoubleShare F where
  degT := Shamir.share params d.randT d.secret i
  deg2T := Shamir.share (doubleParams params h2t) d.rand2T d.secret i

@[simp] theorem deal_degT (d : DealtDoubleShare params h2t) (i : Party) :
    (d.deal i).degT = Shamir.share params d.randT d.secret i := rfl

@[simp] theorem deal_deg2T (d : DealtDoubleShare params h2t) (i : Party) :
    (d.deal i).deg2T = Shamir.share (doubleParams params h2t) d.rand2T d.secret i := rfl

/-- Reconstructing all degree-`t` shares of `d.deal` recovers `d.secret`. -/
@[simp] theorem reconstruct_degT_deal (d : DealtDoubleShare params h2t) :
    Shamir.Polynomial.reconstruct params.point (degTShares d.deal) = d.secret :=
  Shamir.Polynomial.reconstruct_share_eq_secret params d.randT d.secret

/-- Reconstructing all degree-`2t` shares of `d.deal` recovers `d.secret`. -/
@[simp] theorem reconstruct_deg2T_deal (d : DealtDoubleShare params h2t) :
    Shamir.Polynomial.reconstruct params.point (deg2TShares d.deal) = d.secret :=
  Shamir.Polynomial.reconstruct_share_eq_secret (doubleParams params h2t) d.rand2T d.secret

instance : Zero (DealtDoubleShare params h2t) := ⟨⟨0, 0, 0⟩⟩
instance : Nonempty (DealtDoubleShare params h2t) := ⟨0⟩
instance : Add (DealtDoubleShare params h2t) :=
  ⟨fun x y => ⟨x.secret + y.secret, x.randT + y.randT, x.rand2T + y.rand2T⟩⟩
instance : Neg (DealtDoubleShare params h2t) :=
  ⟨fun x => ⟨-x.secret, -x.randT, -x.rand2T⟩⟩
instance : Sub (DealtDoubleShare params h2t) :=
  ⟨fun x y => ⟨x.secret - y.secret, x.randT - y.randT, x.rand2T - y.rand2T⟩⟩
instance : SMul F (DealtDoubleShare params h2t) :=
  ⟨fun c x => ⟨c * x.secret, c • x.randT, c • x.rand2T⟩⟩

@[simp] theorem zero_secret : (0 : DealtDoubleShare params h2t).secret = 0 := rfl
@[simp] theorem zero_randT : (0 : DealtDoubleShare params h2t).randT = 0 := rfl
@[simp] theorem zero_rand2T : (0 : DealtDoubleShare params h2t).rand2T = 0 := rfl
@[simp] theorem add_secret (x y : DealtDoubleShare params h2t) :
    (x + y).secret = x.secret + y.secret := rfl
@[simp] theorem add_randT (x y : DealtDoubleShare params h2t) :
    (x + y).randT = x.randT + y.randT := rfl
@[simp] theorem add_rand2T (x y : DealtDoubleShare params h2t) :
    (x + y).rand2T = x.rand2T + y.rand2T := rfl
@[simp] theorem neg_secret (x : DealtDoubleShare params h2t) : (-x).secret = -x.secret := rfl
@[simp] theorem neg_randT (x : DealtDoubleShare params h2t) : (-x).randT = -x.randT := rfl
@[simp] theorem neg_rand2T (x : DealtDoubleShare params h2t) : (-x).rand2T = -x.rand2T := rfl
@[simp] theorem sub_secret (x y : DealtDoubleShare params h2t) :
    (x - y).secret = x.secret - y.secret := rfl
@[simp] theorem sub_randT (x y : DealtDoubleShare params h2t) :
    (x - y).randT = x.randT - y.randT := rfl
@[simp] theorem sub_rand2T (x y : DealtDoubleShare params h2t) :
    (x - y).rand2T = x.rand2T - y.rand2T := rfl
@[simp] theorem smul_secret (c : F) (x : DealtDoubleShare params h2t) :
    (c • x).secret = c * x.secret := rfl
@[simp] theorem smul_randT (c : F) (x : DealtDoubleShare params h2t) :
    (c • x).randT = c • x.randT := rfl
@[simp] theorem smul_rand2T (c : F) (x : DealtDoubleShare params h2t) :
    (c • x).rand2T = c • x.rand2T := rfl

instance : AddCommGroup (DealtDoubleShare params h2t) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

instance : Module F (DealtDoubleShare params h2t) where
  one_smul a := by ext <;> simp
  mul_smul a b x := by ext <;> simp [mul_assoc]
  smul_zero a := by ext <;> simp
  smul_add a x y := by ext <;> simp [mul_add]
  add_smul a b x := by ext <;> simp [add_mul]
  zero_smul x := by ext <;> simp

/-- Dealing the zero `DealtDoubleShare` produces zero party shares. -/
theorem deal_zero (i : Party) : (0 : DealtDoubleShare params h2t).deal i = 0 :=
  DoubleShare.ext (Shamir.share_zero params i) (Shamir.share_zero (doubleParams params h2t) i)

/-- Dealing `x + y` adds the dealt shares pointwise. -/
theorem deal_add (x y : DealtDoubleShare params h2t) (i : Party) :
    (x + y).deal i = x.deal i + y.deal i :=
  DoubleShare.ext (Shamir.share_add params x.randT y.randT x.secret y.secret i)
    (Shamir.share_add (doubleParams params h2t) x.rand2T y.rand2T x.secret y.secret i)

/-- Dealing `c • x` scales the dealt shares pointwise by `c`. -/
theorem deal_smul (c : F) (x : DealtDoubleShare params h2t) (i : Party) :
    (c • x).deal i = c • x.deal i :=
  DoubleShare.ext (Shamir.share_smul params c x.randT x.secret i)
    (Shamir.share_smul (doubleParams params h2t) c x.rand2T x.secret i)

/-- Dealing commutes with finite sums. -/
theorem deal_sum {κ : Type*} (S : Finset κ) (f : κ → DealtDoubleShare params h2t)
    (i : Party) : (∑ j ∈ S, f j).deal i = ∑ j ∈ S, (f j).deal i :=
  map_sum (⟨⟨(·.deal i), deal_zero i⟩, fun x y => deal_add x y i⟩ :
    DealtDoubleShare params h2t →+ DoubleShare F) f S

@[simp] theorem sum_secret {κ : Type*} (S : Finset κ) (f : κ → DealtDoubleShare params h2t) :
    (∑ j ∈ S, f j).secret = ∑ j ∈ S, (f j).secret :=
  map_sum (⟨⟨secret, rfl⟩, fun _ _ => rfl⟩ : DealtDoubleShare params h2t →+ F) f S

@[simp] theorem sum_randT {κ : Type*} (S : Finset κ) (f : κ → DealtDoubleShare params h2t) :
    (∑ j ∈ S, f j).randT = ∑ j ∈ S, (f j).randT :=
  map_sum (⟨⟨randT, rfl⟩, fun _ _ => rfl⟩ :
    DealtDoubleShare params h2t →+ Shamir.Randomness params) f S

@[simp] theorem sum_rand2T {κ : Type*} (S : Finset κ) (f : κ → DealtDoubleShare params h2t) :
    (∑ j ∈ S, f j).rand2T = ∑ j ∈ S, (f j).rand2T :=
  map_sum (⟨⟨rand2T, rfl⟩, fun _ _ => rfl⟩ :
    DealtDoubleShare params h2t →+ Shamir.Randomness (doubleParams params h2t)) f S

end
end DealtDoubleShare

/-- Sample a uniformly random `(t, 2t)` double-sharing `([r]_t, [r]_{2t})` over `F`. -/
@[expose] noncomputable def sampleDoubleShare {F Party : Type} [Field F] [Fintype F] [Fintype Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party) :
    ProbComp (Party → DoubleShare F) := do
  let d ← ProbComp.uniform (DealtDoubleShare params h2t)
  return DealtDoubleShare.deal d

private theorem eval_sampleDoubleShare {F Party : Type} [Field F] [Fintype F] [Fintype Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party) :
    ProbComp.eval (sampleDoubleShare params h2t) =
      (PMF.uniformOfFintype (DealtDoubleShare params h2t)).map DealtDoubleShare.deal := by
  simp only [sampleDoubleShare, bind_pure_comp, pmf_norm, ProbComp.eval_uniform]

/-- **`t`-Threshold Joint-View Independence for Double-Sharings:** for every unauthorized
coalition `I` (`I.card ≤ params.threshold`), the reconstructed secret and the coalition's
`DoubleShare` view `(r, I.restrict sh)` under `sampleDoubleShare` are jointly uniform (hence
the coalition view reveals zero information about `r` and is marginally uniform). -/
theorem eval_map_secret_and_restrict_sampleDoubleShare {F Party : Type}
    [Field F] [Fintype F] [Fintype Party] [DecidableEq Party]
    (params : Shamir.Params F Party) (h2t : 2 * params.threshold < Fintype.card Party)
    (I : Finset Party) (hI : I.card ≤ params.threshold) :
    (ProbComp.eval (sampleDoubleShare params h2t)).map
        (fun sh => (Shamir.Polynomial.reconstruct params.point (degTShares sh), I.restrict sh)) =
      PMF.uniformOfFintype (F × (I → DoubleShare F)) := by
  have hI2 : I.card ≤ (doubleParams params h2t).threshold :=
    le_trans hI (Nat.le_mul_of_pos_left _ two_pos)
  let viewHom : DealtDoubleShare params h2t →+ F × (I → DoubleShare F) :=
    ⟨⟨fun d => (d.secret, I.restrict d.deal),
      Prod.ext rfl (funext fun i => DealtDoubleShare.deal_zero i.val)⟩,
      fun x y => Prod.ext rfl (funext fun i => DealtDoubleShare.deal_add x y i.val)⟩
  rw [eval_sampleDoubleShare, PMF.map_comp]
  simpa only [Function.comp_def, DealtDoubleShare.reconstruct_degT_deal, viewHom,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
    PMF.uniformOfFintype_map_addHom viewHom fun ⟨y, view⟩ =>
      ⟨⟨y, Shamir.interpCoeffs params I hI y (fun i => (view i).degT),
          Shamir.interpCoeffs (doubleParams params h2t) I hI2 y (fun i => (view i).deg2T)⟩,
        Prod.ext rfl (funext fun i => DoubleShare.ext
          (Shamir.share_interpCoeffs params I hI y _ i)
          (Shamir.share_interpCoeffs (doubleParams params h2t) I hI2 y _ i))⟩

/-- `m`-party ideal oracle specification for a `(t, 2t)` double-sharing. -/
@[expose, reducible] def doubleShareSpec (F : Type) (m : ℕ) : MultiOracleSpec where
  Op := Unit
  arity _ := m
  Query _ _ := Unit
  Answer _ _ := DoubleShare F

/-- Memoryless multi-oracle world answering `()` queries via `sampleDoubleShare`. -/
noncomputable def doubleShareWorld {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m) :
    MultiOracleWorld (doubleShareSpec F m) :=
  fun () _ => sampleDoubleShare params ((Fintype.card_fin m).symm ▸ h2t)

/-! ### 2. Vandermonde MDS Batch Extraction -/

/-- The `(m - t) × m` Vandermonde MDS extraction matrix with entry `(params.point j) ^ (i : ℕ)`.
Every `(m - t) × (m - t)` column submatrix is invertible over `F`. -/
@[expose] def vandermondeExtractMatrix {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) :
    Matrix (Fin (m - params.threshold)) (Fin m) F :=
  fun i j => (params.point j) ^ (i : ℕ)

/-- Apply `vandermondeExtractMatrix` linearly across `m` party-dealt double-sharings to produce
`m - t` extracted double-sharings. -/
@[expose] def vandermondeExtract {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (sh : Fin m → Fin m → DoubleShare F) :
    Fin (m - params.threshold) → Fin m → DoubleShare F :=
  fun i p => ∑ j : Fin m, vandermondeExtractMatrix params i j • sh j p

/-- Sample `k` independent uniform `(t, 2t)` double-sharings. -/
noncomputable def sampleDoubleShareBatch {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m) (k : ℕ) :
    ProbComp (Fin k → Fin m → DoubleShare F) := do
  let ds ← ProbComp.uniform
    (Fin k → DealtDoubleShare params ((Fintype.card_fin m).symm ▸ h2t))
  return fun i => (ds i).deal

private theorem eval_sampleDoubleShareBatch {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m) (k : ℕ) :
    ProbComp.eval (sampleDoubleShareBatch params h2t k) =
      (PMF.uniformOfFintype
        (Fin k → DealtDoubleShare params ((Fintype.card_fin m).symm ▸ h2t))).map
          (fun ds i => (ds i).deal) := by
  simp only [sampleDoubleShareBatch, bind_pure_comp, pmf_norm, ProbComp.eval_uniform]

/-- Experiment where honest parties `j ∈ Iᶜ` deal independent uniform double-sharings and
corrupted parties `i ∈ I` supply arbitrary deterministic valid double-sharings `adv i`. -/
noncomputable def dealWithCorrupt {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m))
    (adv : (i : I) → DealtDoubleShare params ((Fintype.card_fin m).symm ▸ h2t)) :
    ProbComp (Fin m → Fin m → DoubleShare F) := do
  let hon ← ProbComp.uniform
    ((j : (Iᶜ : Finset (Fin m))) → DealtDoubleShare params ((Fintype.card_fin m).symm ▸ h2t))
  return fun j =>
    if hj : j ∈ I then (adv ⟨j, hj⟩).deal else (hon ⟨j, Finset.mem_compl.mpr hj⟩).deal

private noncomputable def vandermondeExtractLinHom {F : Type} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) :
    ((j : (Iᶜ : Finset (Fin m))) → DealtDoubleShare params ((Fintype.card_fin m).symm ▸ h2t)) →+
      (Fin (m - params.threshold) → DealtDoubleShare params ((Fintype.card_fin m).symm ▸ h2t)) where
  toFun hon i := ∑ j : (Iᶜ : Finset (Fin m)), vandermondeExtractMatrix params i j.val • hon j
  map_zero' := funext fun i => by simp
  map_add' x y := funext fun i => by simp [smul_add, Finset.sum_add_distrib]

private theorem vandermondeExtractLinHom_surjective {F : Type} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (hI : I.card ≤ params.threshold) :
    Function.Surjective (vandermondeExtractLinHom params h2t I) := by
  classical
  obtain ⟨H₀, hH₀, hcard⟩ := Finset.exists_subset_card_eq (s := (Iᶜ : Finset (Fin m)))
    (n := m - params.threshold) (by simpa [Finset.card_compl] using Nat.sub_le_sub_left hI m)
  let eH : Fin (m - params.threshold) ≃ H₀ :=
    (Fintype.equivFinOfCardEq (by simpa [Fintype.card_coe] using hcard)).symm
  let A := Matrix.transpose (Matrix.vandermonde fun c => params.point (eH c).val)
  have hdet : IsUnit A.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
    exact params.point_injective.comp (Subtype.val_injective.comp eH.injective)
  intro out
  refine ⟨∑ c, Pi.single (⟨(eH c).val, hH₀ (eH c).property⟩ : (Iᶜ : Finset (Fin m)))
    (∑ r, A⁻¹ c r • out r), funext fun i => ?_⟩
  simp only [map_sum, Finset.sum_apply, vandermondeExtractLinHom, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  have hmul (r) : ∑ c, vandermondeExtractMatrix params i (eH c).val * A⁻¹ c r = (A * A⁻¹) i r := by
    simp [A, Matrix.mul_apply, vandermondeExtractMatrix, Matrix.vandermonde_apply]
  simp [hmul, Matrix.mul_nonsing_inv A hdet, Matrix.one_apply]

/-- **Vandermonde Batch Extraction Uniformity and Independence:** when `I.card ≤ params.threshold`
and corrupted parties `I` deal arbitrary deterministic valid double-sharings `adv`, applying
`vandermondeExtract` yields a distribution of `m - params.threshold` double-sharings identical to
`sampleDoubleShareBatch` (`m - params.threshold` independent uniform `sampleDoubleShare`s). -/
theorem eval_map_vandermondeExtract_dealWithCorrupt {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (hI : I.card ≤ params.threshold)
    (adv : (i : I) → DealtDoubleShare params ((Fintype.card_fin m).symm ▸ h2t)) :
    (ProbComp.eval (dealWithCorrupt params h2t I adv)).map (vandermondeExtract params) =
      ProbComp.eval (sampleDoubleShareBatch params h2t (m - params.threshold)) := by
  let advShift i := ∑ j : I, vandermondeExtractMatrix params i j.val • adv j
  rw [eval_sampleDoubleShareBatch, ← PMF.uniformOfFintype_map_add_right advShift,
    ← PMF.uniformOfFintype_map_addHom (vandermondeExtractLinHom params h2t I)
      (vandermondeExtractLinHom_surjective params h2t I hI)]
  simp only [dealWithCorrupt, bind_pure_comp, pmf_norm, ProbComp.eval_uniform]
  congr 1
  refine funext fun hon => funext fun i => funext fun p => ?_
  simp only [vandermondeExtract, vandermondeExtractLinHom, advShift, AddMonoidHom.coe_mk,
    ZeroHom.coe_mk, Pi.add_apply, DealtDoubleShare.deal_add, DealtDoubleShare.deal_sum,
    DealtDoubleShare.deal_smul]
  rw [← Finset.sum_add_sum_compl I, add_comm]
  congr 1
  · rw [← Finset.sum_attach (Iᶜ : Finset (Fin m))]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp [Finset.mem_compl.mp hj]
  · rw [← Finset.sum_attach I]
    exact Finset.sum_congr rfl fun ⟨j, hj⟩ _ => by simp [hj]

/-- **Batch Joint-View Independence for `sampleDoubleShareBatch`:** for any unauthorized
coalition `I` (`I.card ≤ params.threshold`), the `k` secrets and the `k` coalition share views
are jointly uniform on `(Fin k → F) × (Fin k → (I → DoubleShare F))`. -/
theorem eval_map_secrets_and_restrict_sampleDoubleShareBatch {F : Type} [Field F] [Fintype F]
    {m k : ℕ} (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (hI : I.card ≤ params.threshold) :
    (ProbComp.eval (sampleDoubleShareBatch params h2t k)).map
        (fun sh =>
          (fun l => Shamir.Polynomial.reconstruct params.point (degTShares (sh l)),
           fun l => I.restrict (sh l))) =
      PMF.uniformOfFintype ((Fin k → F) × (Fin k → (I → DoubleShare F))) := by
  rw [← PMF.uniformOfFintype_map_equiv
      (Equiv.arrowProdEquivProdArrow (Fin k) (fun _ => F) (fun _ => I → DoubleShare F)),
    ← PMF.pi_uniformOfFintype]
  simp_rw [← eval_map_secret_and_restrict_sampleDoubleShare
      params ((Fintype.card_fin m).symm ▸ h2t) I hI,
    eval_sampleDoubleShare, eval_sampleDoubleShareBatch, ← PMF.pi_uniformOfFintype,
    PMF.map_comp, PMF.pi_map, PMF.map_comp]
  rfl

/-! ### 3. Damgård–Nielsen 1-Round Online Multiplication -/

/-- Local masked degree-`2t` difference computed by each party in DN07 multiplication:
`x_i * y_i - [r]_{2t, i}`. -/
@[expose] def dn07MulStep {F : Type*} [Ring F] (xy_i : F × F) (r2T_i : F) : F :=
  xy_i.fst * xy_i.snd - r2T_i

/-- Local degree-`t` output share computed by each party from the opened difference `u`
(`d = reconstruct u`): `d + [r]_{t, i}`. -/
@[expose] noncomputable def dn07MulFinish {F : Type*} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (u : Fin m → F) (rT_i : F) : F :=
  Shamir.Polynomial.reconstruct params.point u + rT_i

/-- Schedule for DN07 1-round online multiplication: one joint query to `doubleShareSpec F m`,
followed by one broadcast round exchanging field elements `F`. -/
@[expose, reducible] def dn07MulSchedule (F : Type) (m : ℕ) :
    Schedule m (doubleShareSpec F m) :=
  .oracle () (Function.Embedding.refl (Fin m)) ::
    allToAllSchedule m (spec := doubleShareSpec F m) F

/-- Damgård–Nielsen 1-round online multiplication protocol in the `doubleShareSpec F m`-hybrid
model:
1. All `m` parties query `doubleShareSpec F m` to receive `ds_i = ([r]_{t, i}, [r]_{2t, i})`.
2. Each party `i` broadcasts `dn07MulStep xy_i ds_i.deg2T = x_i * y_i - [r]_{2t, i}`.
3. Each party `i` reconstructs `d = reconstruct msgs` and outputs `d + ds_i.degT`. -/
noncomputable def dn07MulProtocol {F : Type} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) :
    Protocol m (doubleShareSpec F m) (dn07MulSchedule F m)
      (fun _ => F × F) (fun _ => Unit) (fun _ => F) :=
  oracleBroadcastProtocol (spec := doubleShareSpec F m) ()
    (fun _ _ => ())
    (fun _ xy_i ds_i => dn07MulStep xy_i ds_i.deg2T)
    (fun _ msgs ds_i => dn07MulFinish params msgs ds_i.degT)

/-- Evaluating `dn07MulProtocol params` in any `doubleShareSpec` world `W` queries `W ()` once,
broadcasts `dn07MulStep` values, and finishes with `dn07MulFinish`. -/
theorem evalWith_dn07MulProtocol {F : Type} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (W : MultiOracleWorld (doubleShareSpec F m))
    (xy : Fin m → F × F) :
    (dn07MulProtocol params).evalWith W xy =
      (ProbComp.eval (W () (fun _ => ()))).map fun ans =>
        let msgs : Fin m → F := fun j => dn07MulStep (xy j) (ans j).deg2T
        (fun i => oracleBroadcastView (spec := doubleShareSpec F m) () i (xy i) (ans i) msgs,
         fun i => dn07MulFinish params msgs (ans i).degT) := by
  rw [dn07MulProtocol, evalWith_oracleBroadcastProtocol]

private theorem evalWith_dn07MulProtocol_doubleShareWorld {F : Type} [Field F] [Fintype F]
    {m : ℕ} (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (xy : Fin m → F × F) :
    (dn07MulProtocol params).evalWith (doubleShareWorld params h2t) xy =
      (PMF.uniformOfFintype (DealtDoubleShare params ((Fintype.card_fin m).symm ▸ h2t))).map
        fun d =>
          let sh : Fin m → DoubleShare F := d.deal
          let msgs : Fin m → F := fun j => dn07MulStep (xy j) (sh j).deg2T
          (fun i => oracleBroadcastView (spec := doubleShareSpec F m) () i (xy i) (sh i) msgs,
           fun i => dn07MulFinish params msgs (sh i).degT) := by
  rw [evalWith_dn07MulProtocol, doubleShareWorld, eval_sampleDoubleShare, PMF.map_comp]
  rfl

private theorem dn07MulStep_deg2T_eq {F : Type} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (xy : Fin m → F × F)
    (rW : Shamir.Randomness (doubleParams params ((Fintype.card_fin m).symm ▸ h2t)))
    (sec : F) (hxy : ∀ j, (xy j).fst * (xy j).snd =
      Shamir.share (doubleParams params ((Fintype.card_fin m).symm ▸ h2t)) rW sec j)
    (d : DealtDoubleShare params ((Fintype.card_fin m).symm ▸ h2t)) (j : Fin m) :
    dn07MulStep (xy j) (d.deal j).deg2T =
      Shamir.share (doubleParams params ((Fintype.card_fin m).symm ▸ h2t))
        (rW - d.rand2T) (sec - d.secret) j := by
  simp only [dn07MulStep, hxy j, DealtDoubleShare.deal_deg2T]
  exact (Shamir.share_sub (doubleParams params ((Fintype.card_fin m).symm ▸ h2t))
    rW d.rand2T sec d.secret j).symm

private theorem dn07MulFinish_eq_share_of_deg2T {F : Type} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (xy : Fin m → F × F)
    (rW : Shamir.Randomness (doubleParams params ((Fintype.card_fin m).symm ▸ h2t)))
    (sec : F) (hxy : ∀ j, (xy j).fst * (xy j).snd =
      Shamir.share (doubleParams params ((Fintype.card_fin m).symm ▸ h2t)) rW sec j)
    (d : DealtDoubleShare params ((Fintype.card_fin m).symm ▸ h2t)) (i : Fin m) :
    dn07MulFinish params (fun j => dn07MulStep (xy j) (d.deal j).deg2T) (d.deal i).degT =
      Shamir.share params d.randT sec i := by
  rw [dn07MulFinish, funext (dn07MulStep_deg2T_eq params h2t xy rW sec hxy d),
    Shamir.Polynomial.reconstruct_share_eq_secret
      (doubleParams params ((Fintype.card_fin m).symm ▸ h2t))]
  simpa only [DealtDoubleShare.deal_degT, add_comm, add_sub_cancel] using
    (Shamir.share_add_const params d.randT d.secret (sec - d.secret) i).symm

/-- Output correctness of `dn07MulProtocol` on degree-`t` Shamir inputs: on every execution in
the support of `doubleShareWorld`, all-party Lagrange reconstruction of the outputs recovers
`a * b` (for fresh uniform degree-`t` output shares, see
`idealJoint_eq_realJoint_dn07MulProtocol_of_shares`). -/
theorem reconstruct_output_dn07MulProtocol {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (r₁ r₂ : Shamir.Randomness params) (a b : F)
    {res : ((i : Fin m) → PartyView (fun _ => F × F) (fun _ => Unit) (dn07MulSchedule F m) i) ×
      ((i : Fin m) → F)}
    (hres : res ∈ ((dn07MulProtocol params).evalWith (doubleShareWorld params h2t)
      (fun j => (Shamir.share params r₁ a j, Shamir.share params r₂ b j))).support) :
    Shamir.Polynomial.reconstruct params.point res.snd = a * b := by
  rw [evalWith_dn07MulProtocol_doubleShareWorld, PMF.mem_support_map_iff] at hres
  obtain ⟨d, _, rfl⟩ := hres
  have hout := funext (dn07MulFinish_eq_share_of_deg2T params h2t
    (fun j => (Shamir.share params r₁ a j, Shamir.share params r₂ b j))
    (Shamir.mulTailCoeffs a r₁ b r₂) (a * b)
    (fun j => (Shamir.eval_sharingPolynomial_mul params r₁ r₂ a b j).symm) d)
  simpa only [hout] using Shamir.Polynomial.reconstruct_share_eq_secret params d.randT (a * b)

/-- Ideal randomized DN07 multiplication functionality: outputs a fresh uniform degree-`t`
Shamir sharing of `Shamir.Polynomial.reconstruct params.point (fun j => (xy j).fst * (xy j).snd)`
(which equals `a * b` whenever `2 * params.threshold < m` and `xy` are degree-`t` shares of `a`
and `b`). -/
@[expose] noncomputable def dn07MulFunctionality {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (xy : Fin m → F × F) : ProbComp (Fin m → F) := do
  let rOut ← ProbComp.uniform (Shamir.Randomness params)
  return Shamir.share params rOut
    (Shamir.Polynomial.reconstruct params.point (fun j => (xy j).fst * (xy j).snd))

/-- Coalition simulator for `dn07MulProtocol` in `doubleShareWorld`: samples a uniformly
random opened masked value `d` and degree-`2t` polynomial tail `rU` for `u = [d]_{2t}`, then
programs each corrupted party `i ∈ I`'s double-share as `([z_i]_t - d, x_i * y_i - u_i)`. -/
noncomputable def dn07MulSim {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) :
    CoalitionSimulator (dn07MulSchedule F m)
      (fun _ => F × F) (fun _ => Unit) (fun _ => F) I :=
  fun xyI outI => do
    let d ← ProbComp.uniform F
    let rU ← ProbComp.uniform
      (Shamir.Randomness (doubleParams params ((Fintype.card_fin m).symm ▸ h2t)))
    let u : Fin m → F :=
      fun j => Shamir.share (doubleParams params ((Fintype.card_fin m).symm ▸ h2t)) rU d j
    return fun i =>
      oracleBroadcastView (spec := doubleShareSpec F m) () i.val (xyI i)
        { degT := outI i - d
          deg2T := (xyI i).fst * (xyI i).snd - u i.val }
        u

private theorem idealJoint_eq_realJoint_dn07MulProtocol_of_deg2T {F : Type} [Field F] [Fintype F]
    {m : ℕ} (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (xy : Fin m → F × F)
    (rW : Shamir.Randomness (doubleParams params ((Fintype.card_fin m).symm ▸ h2t)))
    (sec : F) (hxy : ∀ j, (xy j).fst * (xy j).snd =
      Shamir.share (doubleParams params ((Fintype.card_fin m).symm ▸ h2t)) rW sec j) :
    ProbComp.eval (idealJoint (dn07MulFunctionality params) I (dn07MulSim params h2t I) xy) =
      (dn07MulProtocol params).realJoint (doubleShareWorld params h2t) I xy := by
  have hrec := (congrArg (Shamir.Polynomial.reconstruct params.point) (funext hxy)).trans
    (Shamir.Polynomial.reconstruct_share_eq_secret
      (doubleParams params ((Fintype.card_fin m).symm ▸ h2t)) rW sec)
  rw [Protocol.realJoint, evalWith_dn07MulProtocol_doubleShareWorld]
  simp only [idealJoint, dn07MulFunctionality, dn07MulSim, hrec, Finset.restrict, pmf_norm,
    ProbComp.eval_uniform]
  relabel_uniform
    ({ toFun := fun d : DealtDoubleShare params ((Fintype.card_fin m).symm ▸ h2t) =>
        (d.randT, sec - d.secret, rW - d.rand2T)
       invFun := fun (rT, d, r2T) => ⟨sec - d, rT, rW - r2T⟩
       left_inv := fun ⟨_, _, _⟩ => by simp only [sub_sub_cancel]
       right_inv := fun ⟨_, _, _⟩ => by simp only [sub_sub_cancel] } :
      DealtDoubleShare params ((Fintype.card_fin m).symm ▸ h2t) ≃ _) with dd
  have hmsgs := funext (dn07MulStep_deg2T_eq params h2t xy rW sec hxy dd)
  refine congrArg PMF.pure (Prod.ext (funext fun i => ?_)
    (funext (dn07MulFinish_eq_share_of_deg2T params h2t xy rW sec hxy dd)))
  simp only [Equiv.coe_fn_mk, Prod.map_apply, Finset.restrict, id_eq, ← hmsgs]
  congr 1
  refine DoubleShare.ext ?_ (by simp [dn07MulStep])
  simpa only [DealtDoubleShare.deal_degT, add_sub_cancel, add_sub_cancel_right] using
    (congrArg (· - (sec - dd.secret))
      (Shamir.share_add_const params dd.randT dd.secret (sec - dd.secret) i.val)).symm

/-- **DN07 Online Privacy on Degree-`t` Shamir Inputs:** for any `2 * params.threshold < m`
and any degree-`t` Shamir input shares `(x, y)`, the ideal joint distribution under
`dn07MulFunctionality` and `dn07MulSim` equals the real joint view-and-output distribution of
`dn07MulProtocol` for every static coalition `I`. -/
theorem idealJoint_eq_realJoint_dn07MulProtocol_of_shares {F : Type} [Field F] [Fintype F]
    {m : ℕ} (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (I : Finset (Fin m)) (r₁ r₂ : Shamir.Randomness params) (a b : F) :
    ProbComp.eval (idealJoint (dn07MulFunctionality params) I (dn07MulSim params h2t I)
        (fun j => (Shamir.share params r₁ a j, Shamir.share params r₂ b j))) =
      (dn07MulProtocol params).realJoint (doubleShareWorld params h2t) I
        (fun j => (Shamir.share params r₁ a j, Shamir.share params r₂ b j)) :=
  idealJoint_eq_realJoint_dn07MulProtocol_of_deg2T params h2t I _
    (Shamir.mulTailCoeffs a r₁ b r₂) (a * b)
    (fun j => (Shamir.eval_sharingPolynomial_mul params r₁ r₂ a b j).symm)

private theorem exists_deg2T_of_card_eq {F : Type} [Field F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (h2t1 : 2 * params.threshold + 1 = m) (w : Fin m → F) :
    ∃ rW : Shamir.Randomness (doubleParams params ((Fintype.card_fin m).symm ▸ h2t)),
      ∀ j : Fin m,
        w j = Shamir.share (doubleParams params ((Fintype.card_fin m).symm ▸ h2t)) rW
          (Shamir.Polynomial.reconstruct params.point w) j := by
  let dp := doubleParams params ((Fintype.card_fin m).symm ▸ h2t)
  let j₀ : Fin m := ⟨0, by omega⟩
  have hE : (Finset.univ.erase j₀).card ≤ dp.threshold := by
    simp [dp, ← h2t1]
  let sec := Shamir.Polynomial.reconstruct params.point w
  let rW := Shamir.interpCoeffs dp (Finset.univ.erase j₀) hE sec (fun i => w i.val)
  have hmem (j : Fin m) (hj : j ≠ j₀) : Shamir.share dp rW sec j = w j :=
    Shamir.share_interpCoeffs dp _ hE sec (fun i => w i.val) ⟨j, by simp [hj]⟩
  refine ⟨rW, fun j => if hj : j = j₀ then ?_ else (hmem j hj).symm⟩
  subst hj
  have hrec : Shamir.Polynomial.reconstruct params.point (fun i => Shamir.share dp rW sec i) =
      Shamir.Polynomial.reconstruct params.point w :=
    Shamir.Polynomial.reconstruct_share_eq_secret dp rW sec
  rw [Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero,
    Shamir.Polynomial.reconstruct_eq_sum_lagrangeWeightAtZero,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
    Finset.sum_congr rfl fun i hi => by rw [hmem i (Finset.mem_erase.mp hi).1]] at hrec
  exact (mul_right_cancel₀ (Shamir.Polynomial.lagrangeWeightAtZero_ne_zero
    params.point_injective params.point_nonzero j₀) (add_right_cancel hrec)).symm

/-- **Unconditional DN07 Multiplication Privacy at Tight Threshold `2 * t + 1 = m`:**
every `m`-vector uniquely determines a degree-`≤ 2t` polynomial, so `dn07MulProtocol` is
perfectly semi-honest private against all static coalitions (and in particular every coalition
`I.card ≤ params.threshold`). -/
theorem perfectSemiHonestPrivate_dn07Mul {F : Type} [Field F] [Fintype F] {m : ℕ}
    (params : Shamir.Params F (Fin m)) (h2t : 2 * params.threshold < m)
    (h2t1 : 2 * params.threshold + 1 = m) :
    PerfectSemiHonestPrivate (dn07MulProtocol params) (doubleShareWorld params h2t)
      (dn07MulFunctionality params) (dn07MulSim params h2t) := by
  intro I xy
  obtain ⟨rW, hrW⟩ := exists_deg2T_of_card_eq params h2t h2t1 (fun j => (xy j).fst * (xy j).snd)
  exact idealJoint_eq_realJoint_dn07MulProtocol_of_deg2T params h2t I xy rW
    (Shamir.Polynomial.reconstruct params.point (fun j => (xy j).fst * (xy j).snd)) hrW

end Cslib.Crypto.Protocols.MPC.DamgardNielsen
