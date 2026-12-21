/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Complexity
public import CslibFrontier.Computability.Circuit.Replication
public import CslibFrontier.Computability.DecisionTree.Leaves
import CslibFrontier.Computability.Circuit.Boolean.Combinators

/-!
# Circuit factorization of adaptive table access

A decision tree whose labels specify input-dependent table addresses can be evaluated by first
computing every distinct address, then evaluating the table independently at those addresses, and
finally selecting the appropriate leaf output. The address computation and the final decoder do
not depend on the table.

The address circuit preserves sharing between the bits of each address. The decoder uses a
four-gate multiplexer at each internal node for each output bit. Repeated query labels need only
one table evaluation, including when they occur on different branches.

## Main results

* `Cslib.DecisionTree.exists_tableFactorization`: factor an adaptive table computation through
  a direct product of the table, with separate circuit-size bounds for address preparation and
  decoding.
-/

public section

namespace Cslib.DecisionTree

open Circuits Circuits.Boolean

variable {ι β : Type*}

private theorem complexity_eval_le [DecidableEq ι] {n B : ℕ}
    (t : DecisionTree ι β) (query : ι → BooleanFunction n) (out : β → BooleanFunction n)
    (hquery : ∀ i ∈ t.allQueries, Circuits.complexity interpretation (single (query i)) = 0)
    (hout : ∀ b, Circuits.complexity interpretation (single (out b)) ≤ B) :
    Circuits.complexity interpretation (single fun x => out (t.eval (fun i => query i x)) x) ≤
      B * t.leafCount + 4 * t.nodeCount := by
  induction t with
  | leaf b => simpa [leafCount] using hout b
  | node i left right ihl ihr =>
    rw [show (fun x => out ((node i left right).eval (fun j => query j x)) x) =
        fun x => if query i x then out (right.eval (fun j => query j x)) x
          else out (left.eval (fun j => query j x)) x from
      funext fun x => by cases h : query i x <;> simp [h]]
    grind [complexity_ite_le (query i) (fun x => out (right.eval (fun j => query j x)) x)
        (fun x => out (left.eval (fun j => query j x)) x),
      hquery i (by simp [allQueries]), ihl fun j hj => hquery j (by simp [allQueries, hj]),
      ihr fun j hj => hquery j (by simp [allQueries, hj]), leafCount, nodeCount_node, Nat.mul_add]

/-- An adaptive decision tree factors through one nonadaptive batch containing every distinct
query label. The two surrounding functions are independent of the Boolean table `F`.

The address bound counts a whole multi-output circuit for each distinct label, preserving
sharing between its address bits. The output hypothesis bounds each bit of each leaf output;
the decoder pays this bound for every structural leaf and four gates per structural node.
The statement also covers an empty query set and zero input, address, or output width. -/
theorem exists_tableFactorization [DecidableEq ι] {n L p A B : ℕ}
    (t : DecisionTree ι β) (addr : ι → BitString n → BitString L)
    (out : β → BitString n → BitString p)
    (haddr : ∀ i ∈ t.allQueries, Circuits.complexity interpretation (addr i) ≤ A)
    (hout : ∀ b j, Circuits.complexity interpretation (single fun x => out b x j) ≤ B) :
    ∃ (batch : BitString n → BitString (t.allQueries.card * L))
      (decode : BitString (n + t.allQueries.card) → BitString p),
      Circuits.complexity interpretation batch ≤ t.allQueries.card * A ∧
      Circuits.complexity interpretation decode ≤ p * (B * t.leafCount + 4 * t.nodeCount) ∧
      ∀ (F : BooleanFunction L) (x : BitString n),
        decode (Fin.append x (directProduct F t.allQueries.card (batch x))) =
          out (t.eval (fun i => F (addr i x))) x := by
  classical
  let e := t.allQueries.equivFin
  let batch (x : BitString n) := BitString.blocksEquiv.symm fun j => addr (e.symm j).val x
  let query (i : ι) (z : BitString (n + t.allQueries.card)) :=
    if hi : i ∈ t.allQueries then z (Fin.natAdd n (e ⟨i, hi⟩)) else false
  refine ⟨batch, fun z => out (t.eval (query · z)) (z ∘ Fin.castAdd t.allQueries.card),
    (complexity_sharedFamily_le (I := interpretation) _).trans <|
      (Finset.sum_le_sum fun j _ => haddr _ (e.symm j).property).trans_eq (by simp),
    ?_, fun F x => ?_⟩
  · have hquery i (hi : i ∈ t.allQueries) :
        Circuits.complexity interpretation (single (query i)) = 0 :=
      (show query i = fun z => z (Fin.natAdd n (e ⟨i, hi⟩)) from funext fun _ => dite_eq_left hi) ▸
        complexity_wiring (I := interpretation) (fun _ : Fin 1 => Fin.natAdd n (e ⟨i, hi⟩))
    exact (complexity_pi_le _).trans <|
      (Finset.sum_le_sum fun j _ => complexity_eval_le t query
        (fun b z => out b (z ∘ Fin.castAdd t.allQueries.card) j) hquery fun b =>
          (complexity_comp_le (I := interpretation) (· ∘ Fin.castAdd t.allQueries.card)
            (single fun x => out b x j)).trans <| by
              simpa only [complexity_wiring, Nat.zero_add] using hout b j).trans_eq (by simp)
  · exact congrArg₂ out (t.eval_eq_of_forall_mem_queries fun i hi => by
        have his := t.queries_subset_allQueries _ hi
        simp [query, his, directProduct, batch])
      (funext (Fin.append_left _ _))

end Cslib.DecisionTree
