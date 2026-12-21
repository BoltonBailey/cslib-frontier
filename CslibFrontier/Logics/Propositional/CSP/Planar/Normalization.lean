/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.BitString.CyclicDifference.Boundary
public import CslibFrontier.Foundations.Data.BitString.DeltaMatroid.Operations
public import CslibFrontier.Logics.Propositional.CSP.Planar.Crossover
public import CslibFrontier.Logics.Propositional.CSP.PrimitivePositive.Operations
import CslibFrontier.Foundations.Data.List.Counting

/-!
# Ordered normalization of a cyclic exchange obstruction

This is an original reconstruction of the combinatorial argument missing from
[DvorakKupec2015], §4, printed p. 440, Lemma 6 (ICALP 2015 version,
DOI 10.1007/978-3-662-47672-7_35). That version supplies the statement only.
The source's ordered difference convention is `cyclicDifference`; its standardized endpoint
is the existing `IsStandardizedInconsistent`. Nonemptiness is explicit, so an empty relation
cannot supply a spurious failed exchange.

The finite program records only cyclic rotation, adjacent equality identification and the
specific two-difference cap. Its execution changes actual CSP scopes, starting with one literal
of the input relation and one or two disequality spokes per port. There are no Boolean constants.
This module does not declare a planar expressibility relation or prove a geometric realization,
planar substitution, hardness reduction, or running-time bound. Realizing each recorded operation
remains separate work.

## Main definitions

* `Cslib.BitString.CyclicExchangeObstruction`: feasible failed-exchange invariant.
* `Cslib.Logic.PL.CSP.Normalization.Program`: typed finite ordered boundary operations.
* `Cslib.Logic.PL.CSP.Normalization.Construction`: the twist, rotation and completed recipe.

## Main results

* `Cslib.Logic.PL.CSP.Normalization.exists_construction`: arbitrary-arity normalization.
* `Cslib.Logic.PL.CSP.Normalization.Construction.gadget`: the actual finite conjunction.
* `Cslib.Logic.PL.CSP.Normalization.Construction.numAux_bound`: at most `3n-4` auxiliaries.
-/

public section

namespace Cslib.Logic.PL.CSP.Normalization

open Cslib.BitString

/-- The two symbols used by normalization: one input relation and binary disequality. -/
inductive Symbol where
  /-- The original relation, of arbitrary arity. -/
  | relation
  /-- Boolean disequality, of arity two. -/
  | disequality
  deriving DecidableEq

/-- Reconstruct a normalization symbol from its constructor index. -/
add_decl_doc Symbol.ofNat_ctorIdx

/-- Declared widths of normalization constraints. -/
@[expose] def arity (n : ℕ) : Symbol → ℕ
  | .relation => n
  | .disequality => 2

open Classical in
/-- Width-guarded interpretation of the original relation and disequality.
The classical membership decision is fixed-language preprocessing, with no runtime claim. -/
@[expose] noncomputable def sem {n : ℕ} (R : Set (Fin n → Bool)) :
    Symbol → List Bool → Bool
  | .relation, xs => if h : xs.length = n then
      decide ((fun i : Fin n => xs[i.val]'(by omega)) ∈ R) else false
  | .disequality, [a, b] => decide (a ≠ b)
  | .disequality, _ => false

/-- The input symbol evaluates its tuple in exactly the original port order. -/
@[simp] theorem sem_relation {n : ℕ} (R : Set (Fin n → Bool)) (x : Fin n → Bool) :
    sem R .relation (List.ofFn x) = true ↔ x ∈ R := by
  simp [sem]

/-- Binary disequality has exactly its ordinary Boolean semantics. -/
@[simp] theorem sem_disequality {n : ℕ} (R : Set (Fin n → Bool)) (a b : Bool) :
    sem R .disequality [a, b] = true ↔ a ≠ b := by
  simp [sem]

/-- The initial twist relation: translate all original ports by a fixed feasible tuple. -/
@[expose] def twist {n : ℕ} (R : Set (Fin n → Bool)) (a : Fin n → Bool) :
    Set (Fin n → Bool) := {x | x + a ∈ R}

/-- A single original constraint and radial disequality chains. The first `n` auxiliaries
are the inner ports; the next `n` are the middle ports for the two-edge chains. A flipped port
uses one disequality; an unchanged port uses two. Free and inner labels remain distinct. -/
@[expose] def twistBody {n : ℕ} (a : Fin n → Bool) :
    CSP Symbol (Fin n ⊕ Fin (n + n)) :=
  ⟨.relation, List.ofFn (fun i : Fin n => Sum.inr (i.castAdd n))⟩ ::
    (List.finRange n).flatMap (fun i =>
      if a i then [⟨.disequality, [.inr (i.castAdd n), .inl i]⟩]
      else [⟨.disequality, [.inr (i.castAdd n), .inr (i.natAdd n)]⟩,
        ⟨.disequality, [.inr (i.natAdd n), .inl i]⟩])

/-- The initial conjunction uses at most `1+2n` constraints and total scope width `5n`. -/
theorem twistBody_size {n : ℕ} (a : Fin n → Bool) :
    (twistBody a).length ≤ 1 + 2 * n ∧ (twistBody a).vars.length ≤ 5 * n := by
  simp only [twistBody, vars, List.length_cons, List.flatMap_cons, List.length_append,
    List.length_ofFn, List.flatMap_assoc]
  exact ⟨(Nat.add_le_add_right (List.length_flatMap_le (k := 2)
      fun i _ => by cases a i <;> simp) 1).trans (by grind [List.length_finRange]),
    (Nat.add_le_add_left (List.length_flatMap_le (k := 4)
      fun i _ => by cases a i <;> simp) n).trans (by grind [List.length_finRange])⟩

/-- Exact scope widths of the initial conjunction, including arities zero and one. -/
theorem wellFormed_twistBody {n : ℕ} (a : Fin n → Bool) :
    WellFormed (arity n) (twistBody a) := fun c hc =>
  (List.mem_cons.mp hc).elim (fun h => by simp [h, arity]) fun hc => by
    obtain ⟨i, _, hc⟩ := List.mem_flatMap.mp hc
    split_ifs at hc <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    · rcases hc with rfl
      rfl
    · rcases hc with rfl | rfl <;> rfl

/-- The existential witnesses of the initial twist are exactly the spoke equations and
one original relation test. Unused middle ports on flipped spokes are unrestricted. -/
theorem eval_twistBody_iff {n : ℕ} (R : Set (Fin n → Bool)) (a x : Fin n → Bool)
    (b : Fin (n + n) → Bool) :
    (twistBody a).eval (sem R) (Sum.elim x b) = true ↔
      (fun i => b (i.castAdd n)) ∈ R ∧
      ∀ i, if a i then b (i.castAdd n) ≠ x i
        else b (i.castAdd n) ≠ b (i.natAdd n) ∧ b (i.natAdd n) ≠ x i := by
  simp only [twistBody, eval, List.all_cons, List.all_flatMap, Bool.and_eq_true, Constraint.eval,
    List.map_ofFn, sem_relation, Function.comp_def, Sum.elim_inr, List.all_eq_true,
    List.mem_finRange, forall_true_left]
  exact and_congr_right fun _ => forall_congr' fun i => by cases ha : a i <;> simp

/-- The actual twist gadget; it uses one original literal and at most two disequalities
per port, with `2n` auxiliary labels. -/
@[expose] noncomputable def twistGadget {n : ℕ} (R : Set (Fin n → Bool))
    (a : Fin n → Bool) : PPGadget (arity n) (sem R) (twist R a) where
  numAux := n + n
  body := twistBody a
  wellFormed := wellFormed_twistBody a
  correct x := by
    simp only [eval_twistBody_iff]
    exact ⟨fun hx => ⟨Fin.addCases (x + a) (fun i => !x i),
        by simpa only [Fin.addCases_left, twist, Set.mem_ofPred_eq] using hx,
        fun i => by grind [Pi.add_apply, Bool.add_eq_xor]⟩,
      fun ⟨b, hb, hs⟩ => show x + a ∈ R from
        (show (fun i => b (i.castAdd n)) = x + a from
          funext fun i => by grind [hs i, Pi.add_apply, Bool.add_eq_xor]) ▸ hb⟩

/-- A cyclic change of starting port, with orientation preserved. -/
@[expose] def rotate {n : ℕ} (e : Fin n) (P : Set (Fin n → Bool)) :
    Set (Fin n → Bool) := {y | y ∘ (finCycle e).symm ∈ P}

instance {n : ℕ} (e : Fin n) (P : Set (Fin n → Bool)) [DecidablePred (· ∈ P)] :
    DecidablePred (· ∈ rotate e P) := fun y =>
  inferInstanceAs (Decidable (y ∘ (finCycle e).symm ∈ P))

/-- A finite typed sequence of the permitted ordered boundary operations. It is executable
program data; its constructors are coordinate maps, not planar closure assumptions. -/
inductive Program : ℕ → ℕ → Type where
  /-- Keep the current ordered boundary. -/
  | done (n : ℕ) : Program n n
  /-- Change only the cyclic starting port. -/
  | rotate {n m : ℕ} (e : Fin n) (rest : Program n m) : Program n m
  /-- Identify adjacent ports and delete the redundant port, with the explicit wraparound map. -/
  | zero {n m : ℕ} (i : Fin (n + 2)) (rest : Program (n + 1) m) : Program (n + 2) m
  /-- Identify old ports 1 and 3 and hide old port 2; retain free order `0,1,4,…`.
The lower bound excludes degenerate short boundaries in the intended geometric realization. -/
  | cap {n m : ℕ} (large : 2 ≤ n) (rest : Program (n + 2) m) : Program (n + 4) m

/-- Execute the recorded coordinate maps on boundary relations. -/
@[expose] def Program.eval {n m : ℕ} (p : Program n m) (P : Set (Fin n → Bool)) :
    Set (Fin m → Bool) := match p with
  | .done _ => P
  | .rotate e rest => rest.eval (Normalization.rotate e P)
  | .zero i rest => rest.eval (zeroRestriction i P)
  | .cap _ rest => rest.eval (capRelation P)

/-- Compile the recorded operations by relabeling the actual conjunction. The cap adds exactly
one fresh auxiliary; rotation and zero deletion add none. No original constraints are replaced. -/
@[expose] def Program.gadget {Rel : Type} {ar : Rel → ℕ} {s : Rel → List Bool → Bool} :
    {n m : ℕ} → (p : Program n m) → {P : Set (Fin n → Bool)} →
      (g : PPGadget ar s P) → PPGadget ar s (p.eval P)
  | _, _, .done _, _, g => g
  | _, _, .rotate e rest, _, g => rest.gadget (g.relabelFree (finCycle e).symm)
  | _, _, .zero i rest, _, g => rest.gadget (g.relabelFree (zeroPort i))
  | _, _, .cap _ rest, _, g => rest.gadget (g.substitute capPort)

end Cslib.Logic.PL.CSP.Normalization

namespace Cslib.BitString

/-- A failed-exchange witness with distinguished difference literally at coordinate 0.
The witness may have proper support before zero deletion. Feasibility of both the witness and
the zero tuple prevents empty intermediate relations. -/
structure CyclicExchangeObstruction {n : ℕ} (P : Set (Fin (n + 1) → Bool))
    (d : Fin (n + 1) → Bool) : Prop where
  /-- Complementing all ports preserves membership. -/
  selfComplementary : IsSelfComplementary P
  /-- The all-false original tuple is feasible. -/
  zero_mem : (fun _ => false) ∈ P
  /-- The nonzero difference witness is feasible. -/
  feasible : d ∈ cyclicDifferenceRelation P
  /-- The distinguished difference is coordinate 0. -/
  first : d 0 = true
  /-- Every two-coordinate exchange involving 0 within the witness support fails. -/
  forbidden : ∀ j, j ≠ 0 → d j = true → flipOn {0, j} (fun _ => false) ∉ cyclicDifferenceRelation P

/-- Zero-conditioned deletion preserves the failed-exchange witness and its distinguished edge. -/
theorem CyclicExchangeObstruction.zero {n : ℕ} {P : Set (Fin (n + 2) → Bool)}
    {d : Fin (n + 2) → Bool} (h : CyclicExchangeObstruction P d) (i : Fin (n + 2))
    (hi : d i = false) :
    CyclicExchangeObstruction (zeroRestriction i P) (d ∘ differencePort i) :=
  have hi0 : i ≠ 0 := fun he => by simp [he, h.first] at hi
  ⟨fun _ => h.selfComplementary _, h.zero_mem,
    (mem_cyclicDifferenceRelation_zeroRestriction i P _).mpr ⟨d, h.feasible, hi, rfl⟩,
    by simpa only [Function.comp_apply, differencePort_zero i hi0] using h.first,
    fun j hj hd hp =>
      let ⟨s, hs, hsi, hsd⟩ := (mem_cyclicDifferenceRelation_zeroRestriction i P _).mp hp
      h.forbidden _ (differencePort_zero i hi0 ▸ Fin.succAbove_right_injective.ne hj) hd
        (eq_pair_of_zero_restriction i hi0 j s hsi hsd ▸ hs)⟩

-- Even support containing 0 and too small to have four points is itself the forbidden pair.
private theorem CyclicExchangeObstruction.four_le_card_support {n : ℕ}
    {P : Set (Fin (n + 1) → Bool)} {d : Fin (n + 1) → Bool}
    (h : CyclicExchangeObstruction P d) : 4 ≤ (Finset.univ.filter fun i => d i = true).card := by
  set S := Finset.univ.filter fun i => d i = true
  have h0 : 0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, h.first⟩
  by_contra! hlt
  have := Finset.card_erase_add_one h0
  have : S.card % 2 ≠ 1 := of_decide_eq_false (parityOn_mem_cyclicDifferenceRelation h.feasible)
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (show (S.erase 0).card = 1 by omega)
  have ⟨hj0, hjs⟩ := Finset.mem_erase.mp (hj ▸ Finset.mem_singleton_self j)
  exact h.forbidden j hj0 (Finset.mem_filter.1 hjs).2 (by
    simpa only [hj ▸ Finset.insert_erase h0, S, ← Bool.ne_false_iff, ne_comm (b := false),
      flipOn_filter_ne] using h.feasible)

/-- No failed-exchange witness fits on fewer than four cyclic difference coordinates. -/
theorem CyclicExchangeObstruction.four_le {n : ℕ} {P : Set (Fin (n + 1) → Bool)}
    {d : Fin (n + 1) → Bool} (h : CyclicExchangeObstruction P d) : 4 ≤ n + 1 :=
  h.four_le_card_support.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))

/-- The witnessed failed exchange rules out the even delta-matroid axiom. -/
theorem CyclicExchangeObstruction.not_isEvenDeltaMatroid {n : ℕ}
    {P : Set (Fin (n + 1) → Bool)} {d : Fin (n + 1) → Bool}
    (h : CyclicExchangeObstruction P d) : ¬IsEvenDeltaMatroid (cyclicDifferenceRelation P) :=
  fun hd => (hd.exchange (i := 0) ⟨_, h.zero_mem, cyclicDifference_const _ false⟩
    h.feasible (by simp [h.first])).elim fun j ⟨hj, hjd, hf⟩ =>
    h.forbidden j hj (by simpa using hjd) hf

/-- At arity four, the witness must be the full set of differences. -/
theorem CyclicExchangeObstruction.eq_full {P : Set (Fin 4 → Bool)} {d : Fin 4 → Bool}
    (h : CyclicExchangeObstruction P d) : d = fun _ => true :=
  funext fun i => Finset.filter_card_eq
    ((Finset.card_le_univ (α := Fin 4) _).antisymm h.four_le_card_support) i (Finset.mem_univ i)

/-- The terminal relation is standardized in precisely the recorded cyclic port order. -/
theorem CyclicExchangeObstruction.standardized {P : Set (Fin 4 → Bool)} {d : Fin 4 → Bool}
    (h : CyclicExchangeObstruction P d) : IsStandardizedInconsistent P :=
  ⟨h.selfComplementary, fun x hx => (mem_cyclicDifferenceRelation_iff h.selfComplementary x).mp <|
      ((by decide : ∀ x : Fin 4 → Bool, x ∈ cross →
        cyclicDifference x = (fun _ => false) ∨ cyclicDifference x = fun _ => true) x hx).elim
        (· ▸ ⟨_, h.zero_mem, cyclicDifference_const 4 false⟩) (· ▸ h.eq_full ▸ h.feasible),
    fun x hx => (Decidable.em (x 0 = x 1)).imp_right fun he =>
      (by decide : ∀ x : Fin 4 → Bool, cyclicDifference x = (fun _ => true) →
        x 0 = x 2 ∧ x 0 ≠ x 1 ∧ x 1 = x 3) x <| CyclicExchangeObstruction.eq_full
        ⟨h.selfComplementary, h.zero_mem, ⟨x, hx, rfl⟩, Bool.xor_iff_ne.2 he,
          fun j hj _ => h.forbidden j hj (congrFun h.eq_full j)⟩⟩

/-- When all candidate quartets fail, the cap preserves the full-support obstruction.
Every putative new pair has exactly the two lifts ruled out by the hypotheses. -/
theorem CyclicExchangeObstruction.cap {n : ℕ} {P : Set (Fin (n + 4) → Bool)}
    (h : CyclicExchangeObstruction P (fun _ => true))
    (hq : ∀ k : Fin (n + 4), 3 ≤ k.val →
      flipOn {0, 1, 2, k} (fun _ => false) ∉ cyclicDifferenceRelation P) :
    CyclicExchangeObstruction (capRelation P) (fun _ => true) :=
  have hcomp (x : Fin (n + 2) → Bool) : x ∈ capRelation P → (fun i => !x i) ∈ capRelation P
    | ⟨z, hz⟩ => ⟨fun i => !z i, capPort_not x z ▸ (h.selfComplementary _).mp hz⟩
  ⟨fun y => ⟨hcomp y, fun hy => by simpa only [Bool.not_not] using hcomp _ hy⟩,
    ⟨fun _ => false, by simpa using h.zero_mem⟩,
    (mem_cyclicDifferenceRelation_capRelation P _).mpr ⟨_, h.feasible, rfl, rfl⟩, rfl,
    fun j hj _ hp => let ⟨s, hs, h12, hsd⟩ := (mem_cyclicDifferenceRelation_capRelation P _).mp hp
      (eq_pair_or_quartet_of_cap j hj s h12 hsd).elim
        (fun he => h.forbidden _ ((capDifferencePort_eq_zero_iff j).not.mpr hj) rfl (he ▸ hs))
        (fun he => hq _ (three_le_val_capDifferencePort hj) (he ▸ hs))⟩

/-- Any feasible quartet gives a fresh obstruction witness in the same relation.
It is this quartet, not the previous full tuple, that survives the finishing zero restrictions. -/
theorem CyclicExchangeObstruction.quartet {n : ℕ} {P : Set (Fin (n + 4) → Bool)}
    (h : CyclicExchangeObstruction P (fun _ => true)) (k : Fin (n + 4))
    (hk : flipOn {0, 1, 2, k} (fun _ => false) ∈ cyclicDifferenceRelation P) :
    CyclicExchangeObstruction P (flipOn {0, 1, 2, k} (fun _ => false)) :=
  ⟨h.selfComplementary, h.zero_mem, hk, by simp [flipOn], fun j hj _ => h.forbidden j hj rfl⟩

end Cslib.BitString

namespace Cslib.Logic.PL.CSP.Normalization

open Cslib.BitString

/-- Normalize an arbitrary-arity obstruction by a finite sequence of the recorded maps.
Zero differences are deleted until none remain, and each recursive call strictly decreases
the actual arity. -/
theorem exists_program_of_obstruction (n : ℕ) (P : Set (Fin (n + 1) → Bool))
    (d : Fin (n + 1) → Bool) (h : CyclicExchangeObstruction P d) :
    ∃ p : Program (n + 1) 4, IsStandardizedInconsistent (p.eval P) := match n, P, d, h with
  | 0, _, _, h | 1, _, _, h | 2, _, _, h => absurd h.four_le (by omega)
  | 3, _, _, h => ⟨.done 4, h.standardized⟩
  | 4, _, _, h =>
    let ⟨i, hi⟩ := Function.ne_iff.mp (fun hd : _ = fun _ => true =>
      absurd (hd ▸ parityOn_mem_cyclicDifferenceRelation h.feasible) (by decide))
    (exists_program_of_obstruction 3 _ _ (h.zero i (Bool.eq_false_iff.2 hi))).elim fun p hp =>
      ⟨.zero i p, hp⟩
  | r + 5, P, d, h =>
    let zero {d'} (hd' : CyclicExchangeObstruction P d') i (hi : d' i = false) :=
      (exists_program_of_obstruction (r + 4) _ _ (hd'.zero i hi)).elim fun p hp => ⟨.zero i p, hp⟩
    (Classical.em (d = fun _ => true)).elim
      (fun hd => (Classical.em (∃ k : Fin (r + 6), 3 ≤ k.val ∧
        flipOn {0, 1, 2, k} (fun _ => false) ∈ cyclicDifferenceRelation P)).elim
        (fun ⟨k, _, hk⟩ => zero ((hd ▸ h).quartet k hk)
          (if k.val = 3 then ⟨4, by omega⟩ else ⟨3, by omega⟩)
          (by split_ifs <;>
            simp [flipOn, Fin.ext_iff, Nat.mod_eq_of_lt (by omega : 2 < r + 6)] <;> omega))
        fun hq => (exists_program_of_obstruction (r + 3) (capRelation P) (fun _ => true)
          ((hd ▸ h).cap fun k hk hf => hq ⟨k, hk, hf⟩)).elim fun p hp =>
          ⟨@Program.cap (r + 2) 4 (by omega) p, by simpa only [Program.eval] using hp⟩)
      fun hne =>
        let ⟨i, hi⟩ := Function.ne_iff.mp hne
        zero h i (Bool.eq_false_iff.2 hi)

/-- Twisting preserves simultaneous complementation of all original ports. -/
theorem isSelfComplementary_twist {n : ℕ} {R : Set (Fin n → Bool)}
    (hR : IsSelfComplementary R) (a : Fin n → Bool) : IsSelfComplementary (twist R a) :=
  fun x => by simpa [twist, Pi.add_def, Bool.add_eq_xor, Bool.not_xor] using hR (x + a)

/-- A cyclic change of starting port preserves self-complementarity. -/
theorem isSelfComplementary_rotate {n : ℕ} {P : Set (Fin n → Bool)}
    (hP : IsSelfComplementary P) (e : Fin n) : IsSelfComplementary (rotate e P) :=
  fun y => hP (y ∘ (finCycle e).symm)

/-- The actual twist and initial cyclic rotation normalize a genuine failed exchange.
The tuple `a` is feasible in the original relation, and every exchange along the difference
support of `a` and `b` is ruled out by `hf`. -/
theorem obstruction_twist_rotate {n : ℕ} {R : Set (Fin (n + 1) → Bool)}
    (hR : IsSelfComplementary R) (a b : Fin (n + 1) → Bool) (ha : a ∈ R) (hb : b ∈ R)
    (e : Fin (n + 1)) (he : cyclicDifference a e ≠ cyclicDifference b e)
    (hf : ∀ j, cyclicDifference a j ≠ cyclicDifference b j →
      flipOn {e, j} (cyclicDifference a) ∉ cyclicDifferenceRelation R) :
    CyclicExchangeObstruction (rotate e (twist R a))
      ((cyclicDifference b + cyclicDifference a) ∘ finCycle e) := by
  refine ⟨isSelfComplementary_rotate (isSelfComplementary_twist hR a) e,
    by simpa [rotate, twist, Pi.add_def, Bool.add_eq_xor] using ha,
    ⟨(b + a) ∘ finCycle e, by
        simpa [rotate, twist, Function.comp_def, Pi.add_def, Bool.add_eq_xor, Bool.xor_assoc]
          using hb,
      by rw [cyclicDifference_comp_finCycle, cyclicDifference_add]⟩,
    Bool.xor_iff_ne.2 (by simpa using he.symm), fun j _ hd ⟨x, hx, hdx⟩ =>
    hf (finCycle e j) (Bool.xor_iff_ne.1 hd).symm ⟨(x ∘ (finCycle e).symm) + a, hx, ?_⟩⟩
  refine funext fun k => ?_
  simp only [cyclicDifference_add, cyclicDifference_comp_finCycle_symm, hdx, Pi.add_apply,
    Function.comp_apply, flipOn, Finset.mem_insert, Finset.mem_singleton, Equiv.symm_apply_eq,
    finCycle_apply, zero_add, Bool.add_eq_xor]
  split_ifs <;> simp

/-- A nonempty cyclic-difference relation that is not an even delta-matroid has a genuine
failed exchange. Even parity is automatic, so neither parity nor emptiness causes the failure. -/
theorem exists_failed_exchange {n : ℕ} {R : Set (Fin n → Bool)} (hne : R.Nonempty)
    (hn : ¬IsEvenDeltaMatroid (cyclicDifferenceRelation R)) :
    ∃ a ∈ R, ∃ b ∈ R, ∃ e, cyclicDifference a e ≠ cyclicDifference b e ∧
      ∀ j, cyclicDifference a j ≠ cyclicDifference b j →
        flipOn {e, j} (cyclicDifference a) ∉ cyclicDifferenceRelation R := by
  by_contra! h
  exact hn ⟨⟨(cyclicDifferenceRelation_nonempty_iff R).mpr hne,
    fun _ _ ⟨a, ha, hxa⟩ ⟨b, hb, hyb⟩ e he => hxa ▸ hyb ▸ h a ha b hb e (hxa.symm ▸ hyb.symm ▸ he)⟩,
    fun _ _ hx hy => (parityOn_mem_cyclicDifferenceRelation hx).trans
      (parityOn_mem_cyclicDifferenceRelation hy).symm⟩

/-- A completed finite normalization recipe. Its starting tuple is feasible in the input,
and the first operation is the specified cyclic rotation of the twisted literal. -/
structure Construction {n : ℕ} (R : Set (Fin n → Bool)) where
  /-- Feasible tuple used by the disequality spokes. -/
  tuple : Fin n → Bool
  /-- The twist is chosen at a feasible original tuple. -/
  tuple_mem : tuple ∈ R
  /-- Original difference moved to boundary coordinate 0. -/
  start : Fin n
  /-- Finite ordered boundary operations after the initial rotation. -/
  reduction : Program n 4
  /-- The executed relation is standardized in the resulting free-port order. -/
  standardized : IsStandardizedInconsistent (reduction.eval (rotate start (twist R tuple)))

/-- The four-ary relation defined by the recorded normalization recipe. -/
@[expose] def Construction.target {n : ℕ} {R : Set (Fin n → Bool)}
    (c : Construction R) : Set (Fin 4 → Bool) :=
  c.reduction.eval (rotate c.start (twist R c.tuple))

/-- The executed actual finite gadget for the normalized relation, starting with one original
literal and its twist spokes. Its correctness follows at every step from exact scope relabeling. -/
@[expose] noncomputable def Construction.gadget {n : ℕ} {R : Set (Fin n → Bool)}
    (c : Construction R) : PPGadget (arity n) (sem R) c.target :=
  (Program.rotate c.start c.reduction).gadget (twistGadget R c.tuple)

/-- Arbitrary-arity ordered combinatorial normalization, with no expressibility, solver,
classification or reduction premise. The result contains an executable finite operation trace
and an actual equality-free `{R,N}` gadget for a standardized four-ary relation.
Geometric realization of the recorded operations and the full planar hardness theorem remain
separate obligations; this does not assert the planar expressibility conclusion of Lemma 6. -/
theorem exists_construction {n : ℕ} (R : Set (Fin n → Bool)) (hne : R.Nonempty)
    (hR : IsSelfComplementary R) (hn : ¬IsEvenDeltaMatroid (cyclicDifferenceRelation R)) :
    4 ≤ n ∧ Nonempty (Construction R) := by
  obtain ⟨a, ha, b, hb, e, he, hf⟩ := exists_failed_exchange hne hn
  rcases n with _ | n
  · exact e.elim0
  · have ho := obstruction_twist_rotate hR a b ha hb e he hf
    exact ⟨ho.four_le, (exists_program_of_obstruction n _ _ ho).elim fun p h => ⟨⟨a, ha, e, p, h⟩⟩⟩

/-- Number of caps, each introducing exactly one hidden port. -/
@[expose] def Program.caps {n m : ℕ} (p : Program n m) : ℕ := match p with
  | .done _ => 0
  | .rotate _ rest => rest.caps
  | .zero _ rest => rest.caps
  | .cap _ rest => rest.caps + 1

/-- Number of boundary reductions; the initial cyclic rotation is not counted. -/
@[expose] def Program.reductions {n m : ℕ} (p : Program n m) : ℕ := match p with
  | .done _ => 0
  | .rotate _ rest => rest.reductions
  | .zero _ rest => rest.reductions + 1
  | .cap _ rest => rest.reductions + 1

/-- Every cap removes two boundary ports. -/
theorem Program.caps_bound {n m : ℕ} (p : Program n m) : 2 * p.caps + m ≤ n := by
  induction p <;> simp_all only [caps] <;> omega

/-- Every nonrotation operation removes at least one boundary port. -/
theorem Program.reductions_bound {n m : ℕ} (p : Program n m) : p.reductions + m ≤ n := by
  induction p <;> simp_all only [reductions] <;> omega

/-- Execution keeps exactly the original ordered sequence of relation symbols.
Only variable labels in their scopes change. -/
theorem Program.gadget_symbols {Rel : Type} {ar : Rel → ℕ} {s : Rel → List Bool → Bool}
    {n m : ℕ} (p : Program n m) {P : Set (Fin n → Bool)} (g : PPGadget ar s P) :
    (p.gadget g).body.map Constraint.rel = g.body.map Constraint.rel := by
  induction p <;> simp_all [gadget, Normalization.rotate, zeroRestriction, capRelation,
    PPGadget.relabelFree, PPGadget.substitute, CSP.relabel, Constraint.relabel]

/-- Scope relabeling keeps the exact total number of variable occurrences. -/
theorem Program.gadget_width {Rel : Type} {ar : Rel → ℕ} {s : Rel → List Bool → Bool}
    {n m : ℕ} (p : Program n m) {P : Set (Fin n → Bool)} (g : PPGadget ar s P) :
    (p.gadget g).body.vars.length = g.body.vars.length := by
  induction p <;> simp_all [gadget, Normalization.rotate, zeroRestriction, capRelation,
    PPGadget.relabelFree, PPGadget.substitute, vars_relabel]

/-- The cap adds precisely one fresh auxiliary label; all old auxiliaries survive. -/
theorem Program.gadget_numAux {Rel : Type} {ar : Rel → ℕ} {s : Rel → List Bool → Bool}
    {n m : ℕ} (p : Program n m) {P : Set (Fin n → Bool)} (g : PPGadget ar s P) :
    (p.gadget g).numAux = g.numAux + p.caps := by
  induction p <;> simp_all [gadget, caps, Normalization.rotate, zeroRestriction, capRelation,
    PPGadget.relabelFree, PPGadget.substitute]
  omega

/-- The final gadget has at most `3n-4` auxiliaries, counting the redundant twist labels. -/
theorem Construction.numAux_bound {n : ℕ} {R : Set (Fin n → Bool)}
    (c : Construction R) : c.gadget.numAux ≤ 3 * n - 4 := by
  have := (Program.rotate c.start c.reduction).caps_bound
  simpa only [Construction.gadget, Program.gadget_numAux, twistGadget] using
    (by omega : n + n + (Program.rotate c.start c.reduction).caps ≤ 3 * n - 4)

/-- The final body retains the initial constraint and scope-width bounds. -/
theorem Construction.body_bounds {n : ℕ} {R : Set (Fin n → Bool)}
    (c : Construction R) : c.gadget.body.length ≤ 1 + 2 * n ∧
      c.gadget.body.vars.length ≤ 5 * n := by
  rw [← List.length_map (f := Constraint.rel), Construction.gadget, Program.gadget_symbols,
    Program.gadget_width, List.length_map]
  exact twistBody_size c.tuple

end Cslib.Logic.PL.CSP.Normalization
