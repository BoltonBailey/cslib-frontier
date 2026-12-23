/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.TFNP
public import CslibFrontier.Computability.Complexity.Classes.Oracle.CoNP
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List -- shake: keep
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option -- shake: keep

/-!
# Search problems relative to an oracle

The classes of `CslibFrontier.Computability.Complexity.Classes.TFNP` relativize as `P` and `NP` do
in `CslibFrontier.Computability.Complexity.Classes.Oracle`: `ComputableInPolyTime` is replaced by
`ComputableInPolyTimeWithOracle A` for an oracle language `A`, and nothing else changes.

* `Cslib.Complexity.FNPWithOracle A enc`: relations whose graph is polynomially balanced and in
  `P` relative to `A`.
* `Cslib.Complexity.FPSearchWithOracle A enc`: the relations in `FNPWithOracle A enc` solved in
  polynomial time relative to `A`, with outputs encoded by `encSilentOption encBits`.
* `Cslib.Complexity.TFNPWithOracle A enc`: the total relations in `FNPWithOracle A enc`.

Relative to every oracle, `NP` is the class of domains of `FNP` relations
(`Cslib.Complexity.mem_NPWithOracle_iff_exists_FNPWithOracle`), and the argument of Megiddo and
Papadimitriou [MegiddoPapadimitriou1991] goes through: if every `TFNP` relation is solved in
polynomial time relative to `A`, then `NP ∩ coNP ⊆ P` relative to `A`
(`Cslib.Complexity.NPWithOracle_inter_coNPWithOracle_subset_PWithOracle`). The parts of the
argument that concern only relations (`Cslib.Complexity.searchSum_iff`,
`Cslib.Complexity.SolvesSearch.mem_searchDomain_iff_headD`) are shared with the unrelativized
proof.

## Main definitions

* `Cslib.Complexity.FNPWithOracle`, `Cslib.Complexity.FPSearchWithOracle`,
  `Cslib.Complexity.TFNPWithOracle`.

## Main results

* `Cslib.Complexity.mem_FNPWithOracle`: `FNP` relative to `A` with a polynomial bound and a
  decider.
* `Cslib.Complexity.mem_NPWithOracle_iff_exists_FNPWithOracle`: `NP` relative to `A` is the class
  of domains of `FNP` relations relative to `A`.
* `Cslib.Complexity.searchDomain_mem_PWithOracle`: domains of `FPSearch` relations are in `P`,
  relative to `A`.
* `Cslib.Complexity.NPWithOracle_inter_coNPWithOracle_subset_PWithOracle`: if
  `TFNP ⊆ FPSearch` relative to `A`, then `NP ∩ coNP ⊆ P` relative to `A`.

## References

* [N. Megiddo, C. H. Papadimitriou, *On total functions, existence theorems and computational
  complexity*][MegiddoPapadimitriou1991]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

variable {α : Type} {A : Set (List Bool)} {enc : α ↪ List Bool} {R S : α → List Bool → Prop}

/-! ### The classes -/

/-- The search problems in `FNP` relative to the oracle language `A`: relations whose graph is
polynomially balanced and in `P` relative to `A`. This is `Cslib.Complexity.FNP` with `P` replaced
by `PWithOracle A`. -/
def FNPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | PolyBalanced enc (searchGraph R) ∧ searchGraph R ∈ PWithOracle A (encProd enc encBits)}

/-- The search problems in `FNPWithOracle A enc` solved in polynomial time relative to the oracle
language `A`: `Cslib.Complexity.FPSearch` relative to `A`. -/
def FPSearchWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) :
    Set (α → List Bool → Prop) :=
  {R | R ∈ FNPWithOracle A enc ∧ ∃ f : α → Option (List Bool),
    ComputableInPolyTimeWithOracle A f enc (encSilentOption encBits) ∧ SolvesSearch R f}

/-- The total search problems in `FNPWithOracle A enc`: `Cslib.Complexity.TFNP` relative to the
oracle language `A`. This matches classical `TFNP^A` when `Set.range enc ∈ PWithOracle A encBits`
(in particular for `encBits` or a `Turing.MultiTapeTM.Decoder`-equipped encoding); on an arbitrary
promise subtype, `IsTotalSearch` enforces totality only over `α`. -/
def TFNPWithOracle (A : Set (List Bool)) (enc : α ↪ List Bool) : Set (α → List Bool → Prop) :=
  {R | R ∈ FNPWithOracle A enc ∧ IsTotalSearch R}

theorem mem_FNPWithOracle_iff : R ∈ FNPWithOracle A enc ↔
    PolyBalanced enc (searchGraph R) ∧ searchGraph R ∈ PWithOracle A (encProd enc encBits) :=
  Iff.rfl

/-- **`FNP` relative to `A` with a polynomial bound and a decider**: `Cslib.Complexity.mem_FNP`
relative to the oracle language `A`. -/
theorem mem_FNPWithOracle : R ∈ FNPWithOracle A enc ↔
    (∃ p : Polynomial ℕ, ∀ a w, R a w → w.length ≤ p.eval (enc a).length) ∧
      ∃ V : α × List Bool → Bool,
        ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool ∧
          ∀ a w, R a w ↔ V (a, w) = true :=
  and_congr polyBalanced_searchGraph_iff (exists_congr fun _ => and_congr_right' Prod.forall)

/-! ### Domains, `NP` and `P` -/

/-- **Domains of `FNP` relations are in `NP`, relative to every oracle**: the domain is the
projection of the graph. -/
theorem searchDomain_mem_NPWithOracle (hR : R ∈ FNPWithOracle A enc) :
    searchDomain R ∈ NPWithOracle A enc :=
  ⟨_, hR.1, hR.2, image_fst_searchGraph⟩

/-- The search problem of a verifier computed in polynomial time relative to `A` is in `FNP`
relative to `A`. -/
theorem verifierSearch_mem_FNPWithOracle {p : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTimeWithOracle A V (encProd enc encBits) encBool) :
    verifierSearch enc p V ∈ FNPWithOracle A enc := mem_FNPWithOracle.2
  ⟨⟨p, fun _ _ h => h.1.le⟩,
    fun x => decide (x.2.length = p.eval (enc x.1).length) && V x,
    hV.map_with (g := fun x b => decide (x.2.length = p.eval (enc x.1).length) && b) (by fun_prop),
    fun _ _ => by simp only [verifierSearch, Bool.and_eq_true, decide_eq_true_eq]⟩

/-- **`NP` relative to `A` is the class of domains of `FNP` relations relative to `A`.** -/
theorem mem_NPWithOracle_iff_exists_FNPWithOracle {L : Set α} :
    L ∈ NPWithOracle A enc ↔ ∃ R ∈ FNPWithOracle A enc, searchDomain R = L :=
  ⟨fun ⟨W, hW, hWP, hL⟩ => ⟨fun a w => (a, w) ∈ W, ⟨hW, hWP⟩, image_fst_searchGraph.symm.trans hL⟩,
    fun ⟨_, hR, hL⟩ => hL ▸ searchDomain_mem_NPWithOracle hR⟩

/-- **Domains of `FPSearch` relations are in `P`, relative to every oracle**: test whether the
solver finds a solution. -/
theorem searchDomain_mem_PWithOracle (hR : R ∈ FPSearchWithOracle A enc) :
    searchDomain R ∈ PWithOracle A enc :=
  let ⟨_, f, hf, hsolve⟩ := hR
  ⟨fun a => (f a).isSome, hf.map (g := Option.isSome) (by fun_prop),
    fun _ => hsolve.isSome_iff.symm⟩

/-! ### Disjoint sums and `NP ∩ coNP` -/

/-- `FNP` relative to `A` is closed under disjoint sums. -/
theorem searchSum_mem_FNPWithOracle (hR : R ∈ FNPWithOracle A enc)
    (hS : S ∈ FNPWithOracle A enc) : searchSum R S ∈ FNPWithOracle A enc := by
  obtain ⟨⟨p, hp⟩, V, hV, hRV⟩ := mem_FNPWithOracle.1 hR
  obtain ⟨⟨q, hq⟩, W, hW, hSW⟩ := mem_FNPWithOracle.1 hS
  have htail : ComputableInPolyTime (fun x : α × List Bool => (x.1, x.2.tail))
      (encProd enc encBits) (encProd enc encBits) := by fun_prop
  exact mem_FNPWithOracle.2 ⟨⟨p + q + 1, fun _ _ => length_le_of_searchSum hp hq⟩,
    fun x => !x.2.isEmpty && if x.2.headD false then V (x.1, x.2.tail) else W (x.1, x.2.tail),
    ((hV.preprocess htail).prod (hW.preprocess htail)).map_with
      (g := fun x vw => !x.2.isEmpty && if x.2.headD false then vw.1 else vw.2) (by fun_prop),
    searchSum_iff hRV hSW⟩

/-- **If every `TFNP` relation is in `FPSearch` relative to `A`, then `NP ∩ coNP ⊆ P` relative to
`A`**: the argument of Megiddo and Papadimitriou [MegiddoPapadimitriou1991] relativizes. For a
problem `L` in `NP ∩ coNP` relative to `A`, the disjoint sum of search problems with domains `L`
and `Lᶜ` is total, and a solver tells which of the two a solution belongs to. -/
theorem NPWithOracle_inter_coNPWithOracle_subset_PWithOracle
    (h : TFNPWithOracle A enc ⊆ FPSearchWithOracle A enc) :
    NPWithOracle A enc ∩ coNPWithOracle A enc ⊆ PWithOracle A enc := by
  rintro L ⟨hL, hL'⟩
  obtain ⟨R, hR, rfl⟩ := mem_NPWithOracle_iff_exists_FNPWithOracle.1 hL
  obtain ⟨S, hS, hSL⟩ := mem_NPWithOracle_iff_exists_FNPWithOracle.1 hL'
  obtain ⟨-, f, hf, hsolve⟩ := h ⟨searchSum_mem_FNPWithOracle hR hS,
    isTotalSearch_searchSum fun a => by rw [hSL]; exact em _⟩
  exact ⟨fun a => ((f a).getD []).headD false,
    hf.map (g := fun o => (o.getD []).headD false) (by fun_prop),
    hsolve.mem_searchDomain_iff_headD (hSL ▸ disjoint_compl_right)⟩

end Cslib.Complexity
