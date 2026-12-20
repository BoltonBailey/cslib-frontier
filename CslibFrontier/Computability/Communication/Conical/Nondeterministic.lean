/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.Nondeterministic.Basic
public import CslibFrontier.Computability.QueryComplexity.OneSided
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Computability.Communication.Conical.IP16

/-!
# Constant-size lifting to nondeterministic communication

Compose each coordinate with ordinary inner product modulo two on sixteen bits.
For a promise problem, allow both answers off the promise. The relation version
tests the width at any word where the opposite answer is forbidden. For total
functions, taking the maximum gives the usual one-sided certificate complexity.
-/

public section

namespace Cslib.Communication.Conical

open QueryComplexity

/-- If the answer `a` is required at `b` and forcing it to be legal there needs at least
`d` coordinates, the lifted relation requires at least `d` nondeterministic bits for `a`. -/
theorem le_ecomplexity_ip16 {n d : ℕ} {R : BitString n → Bool → Prop} {a : Bool}
    {b : BitString n} (hb : ¬ R b (!a))
    (hd : ∀ S : Finset (Fin n), (∀ z, (∀ i ∈ S, z i = b i) → R z a) → d ≤ S.card) :
    (d : ℕ∞) ≤ Nondeterministic.ecomplexity a
      (fun x y : Fin n → BitString 16 => R (fun i => x i ⬝ᵥ y i)) Set.univ Set.univ := by
  refine Nondeterministic.le_ecomplexity_iff.mpr ?_
  rintro k ⟨C, hs, hc⟩
  have h := certificate_lifting_ip16 (P := fun z => R z a) hd
    (fun j => (C j).1) (fun j => (C j).2)
    (fun j x hx y hy => hs j x trivial hx y trivial hy)
    (fun x y he => hc x trivial y trivial (by simpa only [he] using hb))
  rw [BitString.card] at h
  exact_mod_cast (Nat.pow_le_pow_iff_right (by decide)).mp h

/-- For either output of any total Boolean function, one-sided certificate complexity
lower-bounds nondeterministic communication after lifting by sixteen-bit inner product. -/
theorem certificateComplexityFor_le_ecomplexityFun_ip16 {n : ℕ}
    (f : BooleanFunction n) (a : Bool) :
    (certificateComplexityFor f a : ℕ∞) ≤ Nondeterministic.ecomplexityFun a
      (fun x y : Fin n → BitString 16 => f (fun i => x i ⬝ᵥ y i)) Set.univ Set.univ := by
  refine Nondeterministic.le_ecomplexityFun_iff.mpr fun k hk => ?_
  suffices certificateComplexityFor f a ≤ k by exact_mod_cast this
  apply Finset.sup_le
  intro b h
  have hb := (Finset.mem_filter.mp h).2
  have hle := le_ecomplexity_ip16 (R := fun z v => f z = v) (b := b) (a := a)
    (d := certificateComplexityAt f b) (by simp [hb])
    (fun _ hS => certificateComplexityAt_le fun z hz => (hS z hz).trans hb.symm)
  exact_mod_cast hle.trans hk.ecomplexity_le

end Cslib.Communication.Conical
