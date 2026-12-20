/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Marginal

/-!
# Exact couplings of discrete probability laws

`IsCoupling` specifies the first and second marginals of a joint PMF. The diagonal law couples a
PMF with itself, and swapping the coordinates swaps the marginals. The independent product law
provides a coupling of any two PMFs.
-/

public section

namespace Cslib.Probability.PMF

/-- Exact coupling of two discrete distributions `P : PMF β` and `Q : PMF γ`. -/
@[expose] def IsCoupling {β γ : Type*} (ω : PMF (β × γ)) (P : PMF β) (Q : PMF γ) : Prop :=
  ω.map Prod.fst = P ∧ ω.map Prod.snd = Q

/-- Independent product coupling `P ⊗ Q` of any two discrete distributions. -/
@[expose] noncomputable def indepCoupling {β γ : Type*} (P : PMF β) (Q : PMF γ) : PMF (β × γ) :=
  P.bind fun a => Q.map (a, ·)

/-- The independent product `indepCoupling P Q` is an exact coupling of `P` and `Q`. -/
theorem isCoupling_indepCoupling {β γ : Type*} (P : PMF β) (Q : PMF γ) :
    IsCoupling (indepCoupling P Q) P Q :=
  ⟨map_fst_bind_pair P fun _ => Q, map_snd_bind_pair_const P Q⟩

/-- The diagonal distribution couples any discrete law `P` with itself. -/
theorem IsCoupling.refl {β : Type*} (P : PMF β) :
    IsCoupling (P.map fun a => (a, a)) P P :=
  ⟨map_map_eq_self P fun _ => rfl, map_map_eq_self P fun _ => rfl⟩

/-- Swapping coordinates swaps the marginals of an exact coupling. -/
theorem IsCoupling.symm {β γ : Type*} {ω : PMF (β × γ)} {P : PMF β} {Q : PMF γ}
    (h : IsCoupling ω P Q) : IsCoupling (ω.map Prod.swap) Q P :=
  ⟨(PMF.map_comp ..).trans h.2, (PMF.map_comp ..).trans h.1⟩

end Cslib.Probability.PMF
