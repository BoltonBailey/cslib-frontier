/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.RefreshNetworkContraction

/-!
# Local data determine the indexed refresh template

For two terms on the same grid, the old block widths, grid direction and
numerical indices determine the expander widths and the entire template.
The regions being compared may differ, as in a lane translation.

`width_eq_indexed` computes a single expander width directly from
the block widths and the admitted row, without a template comparison.
-/

public section

namespace Cslib.RotationMap.PortTemplate

variable {n : ℕ} {D K : Type} {G : RotationMap (Fin n) D}

/-- A port template is fixed, together with its announced widths, by its anchor, header, copy
count, base widths, table and payload. -/
private theorem heq_of_fields {old old' : RefreshTie (Fin n) → ℕ} (ho : old = old')
    {a a' : Fin n × D → ℕ} (T : G.PortTemplate old a K) (T' : G.PortTemplate old' a' K)
    (hanchor : T.anchor = T'.anchor) (hheader : T.headerWidth = T'.headerWidth)
    (hcopies : T.copies = T'.copies) (hbase : T.base = T'.base) (htable : HEq T.table T'.table)
    (hpayload : T.payload = T'.payload) : a = a' ∧ HEq T T' := by
  subst ho
  obtain ⟨f, an, hw, cp, bs, tb, fi, pl, we⟩ := T
  obtain ⟨f', an', hw', cp', bs', tb', fi', pl', we'⟩ := T'
  dsimp only at hanchor hheader hcopies hbase htable hpayload
  subst hanchor hheader hcopies hbase hpayload
  obtain rfl := eq_of_heq htable
  obtain rfl : a = a' := funext fun e => (we e).trans (we' e).symm
  obtain rfl : f = f' := Subsingleton.elim _ _
  exact ⟨rfl, HEq.rfl⟩

end Cslib.RotationMap.PortTemplate

namespace Cslib.Circuits.Frontier.PortRefresh.BundlePlan.PortTerm

open PartyTensor RotationMap

variable {X D K : Type} [Fintype D] {n : ℕ}
  {G : RotationMap (Fin n) D} {P P' : BundlePlan X n}

/-- The width of an expander edge is the header length times the copy count plus
its admitted index. The template need not follow a prescribed table. -/
theorem width_eq_indexed {t : P.PortTerm (G := G) (K := K)} {d₀ B s C : ℕ} {rate : ℚ}
    (ip : t.IndexedPayload d₀ B s rate C) (x : X) (e : Fin n × D) :
    t.width x e = WireEnergyGrid.copies (Finset.univ.sup (P.blockWidth x)) B s * s +
      ((ip.indices x).val e).val := by
  rw [(t.template x).width_eq e, ← ip.copies_eq x, ← ip.header_eq x, ← ip.payload_eq x e]

/-- Two terms on the same grid have the same expander widths and template at
possibly different regions if the old block widths, direction and indices agree. -/
theorem template_heq_of_indexed {t : P.PortTerm (G := G) (K := K)}
    {t' : P'.PortTerm (G := G) (K := K)} {d₀ B s C : ℕ} {rate : ℚ}
    (ip : t.IndexedPayload d₀ B s rate C) (ip' : t'.IndexedPayload d₀ B s rate C) {i₀ : D}
    {S : (z : RefreshTie (Fin n) → Fin (B + 1)) → RefreshTable G (fun a => s * (z a).val) K}
    {dir dir' : X → RefreshTie (Fin n) → Fin (B + 1)} (fg : t.FollowsGrid i₀ S dir)
    (fg' : t'.FollowsGrid i₀ S dir') (x x' : X) (hblock : P.blockWidth x = P'.blockWidth x')
    (hdir : dir x = dir' x')
    (hidx : ∀ e, ((ip.indices x).val e).val = ((ip'.indices x').val e).val) :
    t.width x = t'.width x' ∧ HEq (t.template x) (t'.template x') := by
  refine PortTemplate.heq_of_fields hblock _ _ ((fg.anchor x).trans (fg'.anchor x').symm)
    ((ip.header_eq x).symm.trans (ip'.header_eq x')) ?_ ?_ ?_
    (funext fun e => (ip.payload_eq x e).symm.trans ((hidx e).trans (ip'.payload_eq x' e)))
  · rw [← ip.copies_eq x, ← ip'.copies_eq x', hblock]
  · rw [fg.base x, fg'.base x', hdir]
  · refine (fg.table_eq x).trans ?_
    rw [hdir]
    exact (fg'.table_eq x').symm

end Cslib.Circuits.Frontier.PortRefresh.BundlePlan.PortTerm
