/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.EncLen

/-!
# Strict oracle PPT list traversal

Running an oracle PPT program on each element of an efficiently computed list is strict oracle
PPT without requiring a caller-supplied output bound or fallback element: `IsOraclePPTOn.length_le`
bounds every supported encoded result uniformly across all external oracles. The traversal
maintains the remaining items and the results in order. Sending a list of queries and keeping a
prefix of each reply is a specialization.

## Main results

* `Cslib.Probability.IsOraclePPTOn.mapMWith`: certify a traversal whose per-item program can read
  the original input, requiring neither an explicit output-length bound nor a fallback element.
* `Cslib.Probability.IsOraclePPTOn.mapM_query_take`: the traversal `List.mapM` of truncated
  external queries is strict oracle PPT.
* `Cslib.Probability.IsOraclePPTOn.findSomeM?With`: certify a short-circuiting `List.findSomeM?`
  scan whose selector can read the original input, without an explicit output-length bound or
  fallback element.
-/

public section

namespace Cslib.Probability

open Turing.MultiTapeTM

variable {Operation α Item Result : Type} [DecidableEq Operation] {input : α ↪ List Bool}

private def mapMStep (fallback : Item) (program : Item → FunctionOracleComp Operation Result)
    (state : List Item × List Result) : FunctionOracleComp Operation (List Item × List Result) :=
  (fun result => (state.1.tail, state.2 ++ [result])) <$> program (state.1.headD fallback)

omit [DecidableEq Operation] in
private theorem iterate_mapMStep (fallback : Item)
    (program : Item → FunctionOracleComp Operation Result) (xs : List Item) (acc : List Result) :
    Prod.snd <$> OracleComp.iterate xs.length (mapMStep fallback program) (xs, acc) =
      (acc ++ ·) <$> xs.mapM program := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, OracleComp.iterate_succ_bind, mapMStep, List.headD_cons,
      List.tail_cons, List.mapM_cons, map_bind, bind_map_left, ih, List.append_assoc,
      List.singleton_append]
    simp only [map_pure, bind_pure_comp]

/-- Traverse an efficiently computed list with a strict oracle-PPT program capturing the input,
requiring neither an explicit output-length bound nor a fallback element: `IsOraclePPTOn.length_le`
bounds every supported encoded result uniformly across all external oracles. -/
theorem IsOraclePPTOn.mapMWith {item : Item ↪ List Bool} {output : Result ↪ List Bool}
    {list : α → List Item} {program : α → Item → FunctionOracleComp Operation Result}
    (hlist : ComputableInPolyTime list input (encList item))
    (hprogram : IsOraclePPTOn (encProd input item) output (fun p => program p.1 p.2)) :
    IsOraclePPTOn input (encList output) (fun a => (list a).mapM (program a)) := by
  have : Finite Operation := hprogram.finite_operations
  rcases isEmpty_or_nonempty Item with _ | ⟨⟨fallback⟩⟩
  · convert (ComputableInPolyTime.const ([] : List Result)).isOraclePPTOn (Operation := Operation)
      (input := input) (output := encList output) using 1
    funext a
    cases list a with | nil => rfl | cons x _ => exact isEmptyElim x
  · obtain ⟨c, d, hlen⟩ := hprogram.length_le
    let encState := encProd (encList item) (encList output)
    have hstep : IsOraclePPTOn (encProd input encState) encState
        (fun p : α × List Item × List Result => mapMStep fallback (program p.1) p.2) :=
      (hprogram.preprocess (prepare := fun p : α × List Item × List Result =>
        (p.1, p.2.1.headD fallback)) (by polytime)).map_with
        (f := fun (p : α × List Item × List Result) res => (p.2.1.tail, p.2.2 ++ [res]))
        (by polytime)
    let B (a : α) : ℕ := c * (2 * (input a).length + (encList item (list a)).length + 2) ^ d
    let inv (a : α) (i : ℕ) (st : List Item × List Result) : Prop :=
      st.1 = (list a).drop i ∧ (encList output st.2).length ≤ i * (2 * B a + 2)
    let size (a : α) : ℕ :=
      2 * (encList item (list a)).length + 1 + (list a).length * (2 * B a + 2)
    have hsize : PolyBounded (fun a => (input a).length) size := by
      have hlistPoly := hlist.polyBounded_length
      have hlenPoly := hlistPoly.mono fun a => length_le_length_encList item (list a)
      dsimp only [size, B]
      growth_poly
    have hloop := (IsOraclePPTOn.iterateWith_spec (count := fun a => (list a).length)
      (step := fun a => mapMStep fallback (program a))
      (hcount := by polytime) (hinitial := hlist.prod (ComputableInPolyTime.const []))
      hstep inv (fun a => ⟨rfl, by simp only [encList_nil, List.length_nil, Nat.zero_mul, le_rfl]⟩)
      (fun a i ⟨rem, acc⟩ hi ⟨hrem, haccLen⟩ next hnext => by
        dsimp only at hrem haccLen
        simp only [mapMStep, hrem, List.drop_eq_getElem_cons hi, List.headD_cons,
          List.tail_cons] at hnext
        obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
        obtain ⟨State, oracle, s, s', hrun⟩ :=
          (ProbOracleComp.mem_support_iff_exists (hne := fun _ => ⟨[]⟩)).mp hr
        rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
        have hxlen := length_le_encList_of_mem item (List.getElem_mem hi)
        have hrB : (output r).length ≤ B a :=
          (hlen (a, (list a)[i]) State oracle s s' r hrun).trans
            (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len) d))
        refine ⟨rfl, ?_⟩
        have hmul : (i + 1) * (2 * B a + 2) = i * (2 * B a + 2) + (2 * B a + 2) := Nat.succ_mul _ _
        enc_len [encList_append, List.append_nil])
      hsize fun a i ⟨rem, acc⟩ hi ⟨hrem, haccLen⟩ => by
        have hdrop := SizedListEncoding.length_drop_le (encA := item) (encL := encList item)
          (list a) i
        have hmul : i * (2 * B a + 2) ≤ (list a).length * (2 * B a + 2) := Nat.mul_le_mul_right _ hi
        dsimp only [encState, size] at hrem haccLen ⊢
        rw [hrem]
        enc_len).1
    simpa only [iterate_mapMStep, List.nil_append, id_map'] using
      hloop.map (ComputableInPolyTime.snd (encList item) (encList output))

/-- Querying channel `op` on each word of an efficiently computed list, in order, and keeping the
first `limit a` bits of each reply is strict oracle PPT. -/
theorem IsOraclePPTOn.mapM_query_take [Finite Operation] (op : Operation)
    {list : α → List (List Bool)} {limit : α → ℕ}
    (hlist : ComputableInPolyTime list input (encList encBits))
    (hlimit : ComputableInPolyTime limit input encUnary) :
    IsOraclePPTOn input (encList encBits) (fun a =>
      (list a).mapM fun x => List.take (limit a) <$>
        ProbOracleComp.query (spec := fun _ : Operation × List Bool => List Bool) (op, x)) :=
  IsOraclePPTOn.mapMWith hlist (IsOraclePPTOn.query_take op (by polytime) (by polytime))

private def findSomeMStep (fallback : Item)
    (select : Item → FunctionOracleComp Operation (Option Result))
    (state : List Item × Option Result) :
    FunctionOracleComp Operation (List Item × Option Result) :=
  if state.2.isSome || state.1.isEmpty then
    pure ([], state.2)
  else
    (fun r => if r.isSome then ([], r) else (state.1.tail, none)) <$>
      select (state.1.headD fallback)

omit [DecidableEq Operation] in
private theorem iterate_findSomeMStep (fallback : Item)
    (select : Item → FunctionOracleComp Operation (Option Result)) (xs : List Item) :
    Prod.snd <$> OracleComp.iterate xs.length (findSomeMStep fallback select) (xs, none) =
      xs.findSomeM? select := by
  induction xs with
  | nil => simp [List.findSomeM?_nil]
  | cons x xs ih =>
    rw [List.length_cons, OracleComp.iterate_succ_bind]
    simp only [findSomeMStep, Option.isSome_none, List.isEmpty_cons, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, List.findSomeM?_cons,
      map_bind, bind_map_left]
    refine congrArg (Bind.bind (select x)) (funext fun r => ?_)
    cases r with
    | none => simpa only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] using ih
    | some v =>
      have hpure : findSomeMStep fallback select ([], some v) = pure ([], some v) := by
        simp [findSomeMStep]
      simp [OracleComp.iterate_eq_pure xs.length _ _ hpure]

/-- Scan an efficiently computed list with a short-circuiting strict oracle-PPT selector capturing
the input, requiring neither an explicit output-length bound nor a fallback element:
`IsOraclePPTOn.length_le` bounds every supported encoded result uniformly across all external
oracles. -/
theorem IsOraclePPTOn.findSomeM?With {item : Item ↪ List Bool} {output : Result ↪ List Bool}
    {list : α → List Item} {select : α → Item → FunctionOracleComp Operation (Option Result)}
    (hlist : ComputableInPolyTime list input (encList item))
    (hselect : IsOraclePPTOn (encProd input item) (encSilentOption output)
      (fun p => select p.1 p.2)) :
    IsOraclePPTOn input (encSilentOption output) (fun a => (list a).findSomeM? (select a)) := by
  have : Finite Operation := hselect.finite_operations
  rcases isEmpty_or_nonempty Item with _ | ⟨⟨fallback⟩⟩
  · convert (ComputableInPolyTime.const (none : Option Result)).isOraclePPTOn
      (Operation := Operation) (input := input) (output := encSilentOption output) using 1
    funext a
    cases list a with | nil => simp [List.findSomeM?_nil] | cons x _ => exact isEmptyElim x
  · obtain ⟨c, d, hlen⟩ := hselect.length_le
    let encState := encProd (encList item) (encSilentOption output)
    have hstep : IsOraclePPTOn (encProd input encState) encState
        (fun p : α × List Item × Option Result => findSomeMStep fallback (select p.1) p.2) :=
      IsOraclePPTOn.ite (by polytime)
        (by polytime : ComputableInPolyTime
          (fun p : α × List Item × Option Result => (([] : List Item), p.2.2))
          (encProd input encState) encState).isOraclePPTOn
        ((hselect.preprocess (prepare := fun p : α × List Item × Option Result =>
          (p.1, p.2.1.headD fallback)) (by polytime)).map_with
          (f := fun (p : α × List Item × Option Result) r =>
            if r.isSome then ([], r) else (p.2.1.tail, none)) (by polytime))
    let B (a : α) : ℕ := c * (2 * (input a).length + (encList item (list a)).length + 2) ^ d
    let inv (a : α) (i : ℕ) (st : List Item × Option Result) : Prop :=
      (st.2 = none ∧ st.1 = (list a).drop i) ∨
        (st.1 = [] ∧ (encSilentOption output st.2).length ≤ B a)
    let size (a : α) : ℕ := 2 * (encList item (list a)).length + 1 + B a
    have hsize : PolyBounded (fun a => (input a).length) size := by
      have _ := hlist.polyBounded_length
      dsimp only [size, B]
      growth_poly
    have hloop := (IsOraclePPTOn.iterateWith_spec (count := fun a => (list a).length)
      (step := fun a => findSomeMStep fallback (select a))
      (hcount := by polytime) (hinitial := hlist.prod (ComputableInPolyTime.const none))
      hstep inv (fun a => Or.inl ⟨rfl, rfl⟩)
      (fun a i ⟨rem, found⟩ hi hinv next hnext => by
        dsimp only [inv] at hinv
        rcases hinv with ⟨rfl, rfl⟩ | ⟨rfl, hB⟩
        · simp only [findSomeMStep, List.drop_eq_getElem_cons hi, Option.isSome_none,
            List.isEmpty_cons, Bool.or_false, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
            List.tail_cons] at hnext
          obtain ⟨r, hr, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hnext
          cases r with
          | none => exact Or.inl ⟨rfl, rfl⟩
          | some v =>
            obtain ⟨State, oracle, s, s', hrun⟩ :=
              (ProbOracleComp.mem_support_iff_exists (hne := fun _ => ⟨[]⟩)).mp hr
            rw [← ProbOracleComp.runWith_eq_run_interpret] at hrun
            have _ := length_le_encList_of_mem item (List.getElem_mem hi)
            exact Or.inr ⟨rfl, (hlen (a, (list a)[i]) State oracle s s' (some v) hrun).trans
              (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by enc_len) d))⟩
        · simp only [findSomeMStep, List.isEmpty_nil, Bool.or_true, ↓reduceIte] at hnext
          exact (OracleComp.eq_of_mem_supportWith_pure hnext) ▸ Or.inr ⟨rfl, hB⟩)
      hsize fun a i ⟨rem, found⟩ _ hinv => by
        dsimp only [inv, encState, size] at hinv ⊢
        rcases hinv with ⟨rfl, rfl⟩ | ⟨rfl, hB⟩
        · have _ := SizedListEncoding.length_drop_le (encA := item) (encL := encList item)
            (list a) i
          enc_len
        · enc_len).1
    simpa only [iterate_findSomeMStep] using
      hloop.map (ComputableInPolyTime.snd (encList item) (encSilentOption output))

end Cslib.Probability
