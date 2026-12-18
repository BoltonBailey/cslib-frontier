/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Lens
public import CslibFrontier.Probability.BitString
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Tactic.PMFSwap

/-!
# Uniform Resampling and Lazy-Coin Exposition Along a `StateLens`

Resampling and coordinate-exposition helpers for uniform finite distributions `PMF.uniformOfFintype`
along a lawful `Cslib.StateLens`.

## Main results

* `Cslib.StateLens.uniform_bind_set`: updating a lens-focused coordinate with an independent
  uniform draw leaves `PMF.uniformOfFintype` invariant.
* `Cslib.StateLens.uniform_expose`: expose a per-row bijective function of the focused coordinate
  as an independent outer `PMF.uniformOfFintype` draw.
* `Cslib.StateLens.uniform_resample_uniformList`: `BitString.uniformList` version of
  `uniform_bind_set`.
* `Cslib.StateLens.uniform_expose_uniformList`,
  `Cslib.StateLens.uniform_expose_xor_uniformList`,
  `Cslib.StateLens.uniform_expose_xor_uniformList_pair`,
  `Cslib.StateLens.uniform_expose_row_except`: expose a `BitString.uniformList` draw via a
  per-row bijection, coordinatewise XOR masking, or all coordinates except a hidden index `jStar`.
-/

public section

namespace Cslib.StateLens

open Cslib.BitString Cslib.Probability

/-- Resampling the coordinate focused by `L` inside `PMF.uniformOfFintype Ω` leaves the
distribution unchanged. -/
theorem uniform_bind_set {Ω α β : Type*} [Fintype Ω] [Nonempty Ω] [Fintype α] [Nonempty α]
    (L : StateLens Ω α) (k : Ω → PMF β) :
    (PMF.uniformOfFintype Ω).bind (fun ω =>
        (PMF.uniformOfFintype α).bind fun a => k (L.set ω a)) =
      (PMF.uniformOfFintype Ω).bind k := by
  let swap : Ω × α → Ω × α := fun ⟨ω, a⟩ => (L.set ω a, L.get ω)
  have hswap : Function.Involutive swap := fun ⟨ω, a⟩ => by
    simp [swap, L.set_set, L.set_get, L.get_set]
  exact PMF.uniformOfFintype_bind_bind_fst_equiv hswap.toPerm k

/-- Expose a per-row bijective function `f` of the coordinate focused by `L` as an independent
outer uniform draw. -/
theorem uniform_expose {Ω α β : Type*} [Fintype Ω] [Nonempty Ω] [Fintype α] [Nonempty α]
    (L : StateLens Ω α) (f : Ω → α) (hf : ∀ ω, Function.Bijective fun a => f (L.set ω a))
    (k : α → Ω → PMF β) (hk : ∀ a ω x, k a (L.set ω x) = k a ω) :
    (PMF.uniformOfFintype Ω).bind (fun ω => k (f ω) ω) =
      (PMF.uniformOfFintype α).bind fun a =>
        (PMF.uniformOfFintype Ω).bind fun ω => k a ω := by
  rw [← L.uniform_bind_set fun ω => k (f ω) ω]
  calc
    (PMF.uniformOfFintype Ω).bind (fun ω =>
        (PMF.uniformOfFintype α).bind fun x => k (f (L.set ω x)) (L.set ω x))
      = (PMF.uniformOfFintype Ω).bind (fun ω =>
          (PMF.uniformOfFintype α).bind fun a => k a ω) := by
          congr 1 with ω : 1
          exact PMF.uniformOfFintype_bind_bijective (hf ω) fun x =>
            hk (f (L.set ω x)) ω x
    _ = _ := by pmf_swap

/-- Resampling a bit-vector coordinate via `BitString.uniformList` leaves `PMF.uniformOfFintype Ω`
unchanged. -/
theorem uniform_resample_uniformList {Ω β : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (L : StateLens Ω (Fin n → Bool)) (k : Ω → PMF β) :
    (PMF.uniformOfFintype Ω).bind (fun ω =>
        (uniformList n).bind fun xs => k (L.set ω fun t => xs.getD t.val false)) =
      (PMF.uniformOfFintype Ω).bind k := by
  have hget : ∀ g : Fin n → Bool, (fun t : Fin n => (List.ofFn g).getD t.val false) = g :=
    fun g => funext fun t => by simp [List.getD_eq_getElem?_getD]
  simp only [uniformList, PMF.bind_map, Function.comp_def, hget]
  exact L.uniform_bind_set k

/-- Expose a per-row bijective bit-vector `List.ofFn (f ω)` as an independent outer
`BitString.uniformList n` draw. -/
theorem uniform_expose_uniformList {Ω β : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (L : StateLens Ω (Fin n → Bool)) (f : Ω → Fin n → Bool)
    (hf : ∀ ω, Function.Bijective fun a => f (L.set ω a))
    (k : List Bool → Ω → PMF β) (hk : ∀ xs ω x, k xs (L.set ω x) = k xs ω) :
    (PMF.uniformOfFintype Ω).bind (fun ω => k (List.ofFn (f ω)) ω) =
      (uniformList n).bind fun xs => (PMF.uniformOfFintype Ω).bind fun ω => k xs ω := by
  simp only [uniformList, PMF.bind_map, Function.comp_def]
  exact L.uniform_expose f hf (fun g ω => k (List.ofFn g) ω) fun g ω x => hk _ ω x

/-- Expose an XOR-masked bit-vector coordinate `List.ofFn (fun t => L.get ω t ^^ mask ω t)` as an
independent outer `BitString.uniformList n` draw. -/
theorem uniform_expose_xor_uniformList {Ω β : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (L : StateLens Ω (Fin n → Bool)) (mask : Ω → Fin n → Bool)
    (hmask : ∀ ω x, mask (L.set ω x) = mask ω)
    (k : List Bool → Ω → PMF β) (hk : ∀ xs ω x, k xs (L.set ω x) = k xs ω) :
    (PMF.uniformOfFintype Ω).bind (fun ω =>
        k (List.ofFn fun t => L.get ω t ^^ mask ω t) ω) =
      (uniformList n).bind fun xs => (PMF.uniformOfFintype Ω).bind fun ω => k xs ω := by
  refine L.uniform_expose_uniformList (fun ω t => L.get ω t ^^ mask ω t) (fun ω => ?_) k hk
  have hpi : Function.Bijective (fun (a : Fin n → Bool) (t : Fin n) => a t ^^ mask ω t) := by
    refine Function.Involutive.bijective fun a => funext fun t => ?_
    dsimp only
    cases a t <;> cases mask ω t <;> rfl
  simpa [L.get_set, hmask] using hpi

/-- Expose two XOR-masked bit-vector coordinates simultaneously as independent outer
`BitString.uniformList K` draws. -/
theorem uniform_expose_xor_uniformList_pair {Ω β : Type*} [Fintype Ω] [Nonempty Ω] {K : ℕ}
    (LR LU : StateLens Ω (Fin K → Bool)) (mR mU : Ω → Fin K → Bool)
    (hmR : ∀ ω x, mR (LR.set ω x) = mR ω)
    (hmU_U : ∀ ω x, mU (LU.set ω x) = mU ω)
    (hmU_R : ∀ ω x, mU (LR.set ω x) = mU ω)
    (hgetU_R : ∀ ω x, LU.get (LR.set ω x) = LU.get ω)
    (k : List Bool → List Bool → Ω → PMF β)
    (hkR : ∀ ys as ω x, k ys as (LR.set ω x) = k ys as ω)
    (hkU : ∀ ys as ω x, k ys as (LU.set ω x) = k ys as ω) :
    (PMF.uniformOfFintype Ω).bind (fun ω =>
        k (List.ofFn fun t => LR.get ω t ^^ mR ω t)
          (List.ofFn fun t => LU.get ω t ^^ mU ω t) ω) =
      (uniformList K).bind fun ys => (uniformList K).bind fun as =>
        (PMF.uniformOfFintype Ω).bind fun ω => k ys as ω := by
  rw [LR.uniform_expose_xor_uniformList mR hmR
    (fun ys ω => k ys (List.ofFn fun t => LU.get ω t ^^ mU ω t) ω)
    (fun ys ω x => by simp only [hgetU_R, hmU_R, hkR])]
  exact congrArg _ (funext fun ys =>
    LU.uniform_expose_xor_uniformList mU hmU_U (k ys) (hkU ys))

/-- Exposing a fresh uniform bit-vector `cs` for all coordinates `j ≠ jStar` while keeping
coordinate `jStar` hidden in `L.get ω jStar` preserves `PMF.uniformOfFintype Ω`. -/
theorem uniform_expose_row_except {Ω β : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    (L : StateLens Ω (Fin n → Bool)) (jStar : Fin n)
    (G : (Fin n → Bool) → Ω → PMF β)
    (hG : ∀ g ω x, G g (L.set ω x) = G g ω) :
    (PMF.uniformOfFintype Ω).bind (fun ω => G (L.get ω) ω) =
      (uniformList n).bind fun cs =>
        (PMF.uniformOfFintype Ω).bind fun ω =>
          G (Function.update (fun k => cs.getD k.val false) jStar (L.get ω jStar)) ω := by
  have hget : ∀ g : Fin n → Bool, (fun k : Fin n => (List.ofFn g).getD k.val false) = g :=
    fun g => funext fun k => by simp [List.getD_eq_getElem?_getD]
  simp only [uniformList, PMF.bind_map, Function.comp_def, hget]
  let Lc : StateLens Ω Bool := L.comp (StateLens.funUpdate jStar)
  have hGc : ∀ g ω b, G g (Lc.set ω b) = G g ω := fun g ω b => hG g ω _
  have hinner : ∀ g : Fin n → Bool,
      (PMF.uniformOfFintype Ω).bind (fun ω => G (Function.update g jStar (L.get ω jStar)) ω) =
        (PMF.uniformOfFintype Ω).bind fun ω =>
          (PMF.uniformOfFintype Bool).bind fun b => G (Function.update g jStar b) ω := fun g => by
    rw [← Lc.uniform_bind_set fun ω => G (Function.update g jStar (L.get ω jStar)) ω]
    congr 1 with ω : 1
    congr 1 with b : 1
    have hgs : L.get (Lc.set ω b) jStar = b := Lc.get_set ω b
    rw [hgs, hGc]
  simp_rw [hinner]
  rw [PMF.bind_comm]
  have hcol : ∀ ω, (PMF.uniformOfFintype (Fin n → Bool)).bind (fun g =>
        (PMF.uniformOfFintype Bool).bind fun b => G (Function.update g jStar b) ω) =
      (PMF.uniformOfFintype (Fin n → Bool)).bind fun g => G g ω :=
    fun ω => (StateLens.funUpdate jStar).uniform_bind_set (fun g => G g ω)
  simp_rw [hcol]
  rw [← L.uniform_bind_set fun ω => G (L.get ω) ω]
  congr 1 with ω : 1
  congr 1 with g : 1
  rw [L.get_set, hG]

end Cslib.StateLens
