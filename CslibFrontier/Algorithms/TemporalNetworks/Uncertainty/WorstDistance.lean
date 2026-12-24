/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Closure
public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.VeeProjection
import Batteries.Data.Vector.Lemmas
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential
import CslibFrontier.Algorithms.TemporalNetworks.SimpleTemporalNetwork
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Card

/-!
# Worst-case distances with uncertain durations

In a network with uncertain durations the shortest path between two time-points depends on the
durations. This file computes the longest that it can get, for dispatchable networks.

## Main definitions

* `ExtendedSTNU.worstDist`: the computation. It first finds the shortest distances along nonnegative
  entries, with every link at its greatest duration. Then it goes through rounds, one for each
  time-point in a given list. A round tries all negative entries as the first step, with every link
  at its least duration. A wait gives one more way to go on: if it ends early, then along the link,
  and otherwise from the start of the link.

## Main results

* `ExtendedSTNU.IsDispatchable.worstDist_le_iff`: in a well-formed dispatchable network, with a
  list of all time-points, this is the strongest bound that all schedules respect, for all
  durations.
* `ExtendedSTNU.vee_of_worstDist_le`: a bound that is computed is reached by a vee-path, for all
  durations. For this the network need not be dispatchable, only well-formed and without negative
  cycles.
* `ExtendedSTNU.worstDist_eq_worstDistImpl`: `@[csimp]` theorem replacing `worstDist` during
  compilation with a materialized all-pairs table builder (`worstDistImpl`).

## The proof

*Not too small.* A first step and a vee-path make a vee-path, if the first step is negative. A wait
that ends early leads to the start of the link, and from there one can go on along the link and then
along nonnegative entries.

*Not too large.* For a given end `y` there are durations for which all shortest paths to `y`, from
all time-points, are as long as they can get (`exists_worst`). To see this, let `F x` be a bound for
the distance from `x` to `y`. If `F` respects the requirements, the bounds of the links, and for a
wait of `x` for `k` at least one of

  `F x ≤ F (N.tgt k)` and `F x ≤ N.wait x k + F (N.act k)`,

then `F (N.act k) - F (N.tgt k)` is an allowed duration of `k`, and with these durations nothing is
shorter than `F` (`Meets.exists_situation`). The distances for any durations have these properties,
and so has the greater of two solutions. There are finitely many ways to choose between the two
inequalities, so there is a greatest solution.

These durations may be wrong for the computation, which has links at their least or greatest
durations. So for one starting point `x` some of them change (`Probe`). The links that end in `x`,
and those for which the wait of `x` already gives a bound as small as the distance, get their least
duration. Of the others, those that no negative path leads to from `x` get their greatest, and the
rest keep theirs. The distance from `x` does not get longer, because it was the longest.
Dispatchability gives a vee-path of this length for the new durations, and a round of the
computation can follow its first step. Only if it uses a link that was made shorter, then the last
such link shows that the wait is the better way.

## Differences from the source

[HunsbergerPosenato2024Minimal][HunsbergerPosenato2024Minimal] calls these distances `d*` and
computes them with *stand-in* edges. After a first set, more are added in up to `k` rounds for `k`
links (Algorithm 2, Theorems 3 and 4, Corollary 1). Here nothing is added. The rounds follow the
negative entries, which form no cycles, and nested uses of several links need no special treatment.
The network has to be well-formed. There is no claim about running time.

## References

* [Hunsberger and Posenato, *Converting Simple Temporal Networks with Uncertainty into Minimal
  Equivalent Dispatchable Form*][HunsbergerPosenato2024Minimal], Algorithm 2 and Theorems 3 and 4.
-/

namespace Cslib.Algorithms.TemporalNetworks.ExtendedSTNU

open ShortestPaths VeeWalk

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G] [Fintype K] [DecidableEq V]

/-- The nonnegative entries for the greatest durations. -/
@[expose] public def nonnegPart (N : ExtendedSTNU V K G) (x z : V) : WithTop G :=
  if 0 ≤ N.projection N.upper x z then N.projection N.upper x z else ⊤

/-- The negative entries for the least durations. -/
@[expose] public def negPart (N : ExtendedSTNU V K G) (x z : V) : WithTop G :=
  if N.projection N.lower x z < 0 then N.projection N.lower x z else ⊤

/-- The shortest distances along nonnegative entries for the greatest durations. -/
@[expose] public def nonnegDist (N : ExtendedSTNU V K G) (ks : List V) (x y : V) : WithTop G :=
  if x = y then 0 else
    match close N.nonnegPart ks with
    | .inl _ => ⊤
    | .inr d => d x y

/-- One round: a negative step first, and for each wait both ways to go on. -/
@[expose] public def worstStep [Fintype V] (N : ExtendedSTNU V K G) (p f : V → WithTop G) (x : V) :
    WithTop G :=
  f x ⊓ (Finset.univ.inf fun z => N.negPart x z + f z) ⊓
    Finset.univ.inf fun k => p (N.tgt k) ⊔ (N.wait x k + f (N.act k))

/-- The computation of the longest that the shortest path from `x` to `y` can get. It is correct for
well-formed dispatchable networks if `ks` contains all time-points
(`IsDispatchable.worstDist_le_iff`). -/
@[expose] public def worstDist [Fintype V] (N : ExtendedSTNU V K G) (ks : List V) (x y : V) :
    WithTop G :=
  let p := fun z => N.nonnegDist ks z y
  (N.worstStep p)^[ks.length] p x

/-! ### Materialized compiler implementation of `worstDist` -/

section WorstDistImpl

private def findIdxAux {α : Type*} [DecidableEq α] {n : ℕ} (v : Vector α n) (x : α) (i : ℕ) :
    Option (Fin n) :=
  if h : i < n then
    if v.get ⟨i, h⟩ = x then some ⟨i, h⟩ else findIdxAux v x (i + 1)
  else none
termination_by n - i

private theorem findIdxAux_eq_some {α : Type*} [DecidableEq α] {n : ℕ} (v : Vector α n)
    (x : α) (i : ℕ) (idx : Fin n) (h : findIdxAux v x i = some idx) :
    v.get idx = x := by
  unfold findIdxAux at h
  by_cases hlt : i < n
  · rw [dite_eq_left hlt] at h
    by_cases heq : v.get ⟨i, hlt⟩ = x
    · rw [ite_eq_left heq] at h
      cases h
      exact heq
    · rw [ite_eq_right heq] at h
      exact findIdxAux_eq_some v x (i + 1) idx h
  · rw [dite_eq_right hlt] at h
    cases h
termination_by n - i

private def listFindIdx {α : Type*} [DecidableEq α] {n : ℕ} (v : Vector α n) :
    List α → Option (List (Fin n))
  | [] => some []
  | a :: as =>
    match findIdxAux v a 0, listFindIdx v as with
    | some idx, some idxs => some (idx :: idxs)
    | _, _ => none

private theorem listFindIdx_eq_some {α : Type*} [DecidableEq α] {n : ℕ} (v : Vector α n) :
    ∀ (l : List α) (idxs : List (Fin n)), listFindIdx v l = some idxs → idxs.map v.get = l
  | [], idxs, h => by
    simp only [listFindIdx, Option.some.injEq] at h
    subst h
    rfl
  | a :: as, idxs, h => by
    dsimp only [listFindIdx] at h
    cases ha : findIdxAux v a 0 with
    | none => simp only [ha] at h; cases h
    | some idx =>
      cases has : listFindIdx v as with
      | none => simp only [ha, has] at h; cases h
      | some rest =>
        simp only [ha, has, Option.some.injEq] at h
        subst h
        simp only [List.map_cons, findIdxAux_eq_some v a 0 idx ha,
          listFindIdx_eq_some v as rest has]

private def vecFindIdx {α β : Type*} [DecidableEq α] {n c : ℕ} (v : Vector α n)
    (ls : Vector β c) (f : β → α) : Option (Vector (Fin n) c) :=
  match h : listFindIdx v (ls.toList.map f) with
  | none => none
  | some idxs =>
    some ⟨idxs.toArray, by
      have hlen := congrArg List.length (listFindIdx_eq_some v (ls.toList.map f) idxs h)
      simp only [List.length_map, Vector.length_toList] at hlen
      simpa using hlen⟩

private theorem vecFindIdx_get {α β : Type*} [DecidableEq α] {n c : ℕ} (v : Vector α n)
    (ls : Vector β c) (f : β → α) (res : Vector (Fin n) c)
    (h : vecFindIdx v ls f = some res) (j : Fin c) :
    v.get (res.get j) = f (ls.get j) := by
  unfold vecFindIdx at h
  split at h
  · cases h
  · rename_i idxs hidxs
    cases h
    have hm := listFindIdx_eq_some v (ls.toList.map f) idxs hidxs
    have hget := congrArg (fun l : List α => l[j.val]?) hm
    have hj : j.val < idxs.length := by
      have hlen := congrArg List.length hm
      simp only [List.length_map, Vector.length_toList] at hlen
      omega
    have hj' : j.val < ls.toList.length := by simp
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hj',
      Option.map_some, Option.some.injEq, Vector.getElem_toList] at hget
    simpa [Vector.get] using hget

private def closeMat {n : ℕ} (M : Vector (Vector (WithTop G) n) n) :
    List (Fin n) → Option (Vector (Vector (WithTop G) n) n)
  | [] => some M
  | p :: ps =>
    if (M.get p).get p < 0 then
      none
    else
      let rowP := M.get p
      let M' := Vector.ofFn fun a =>
        let rowA := M.get a
        let ca := rowA.get p
        match ca with
        | ⊤ => rowA
        | (_ : G) => Vector.ofFn fun b => min (rowA.get b) (ca + rowP.get b)
      closeMat M' ps

omit [DecidableEq V] in
private theorem closeMat_spec {n : ℕ} (vs : Vector V n) :
    ∀ (ps : List (Fin n)) (D : V → V → WithTop G) (M : Vector (Vector (WithTop G) n) n),
      (∀ a b : Fin n, (M.get a).get b = D (vs.get a) (vs.get b)) →
      match closeMat M ps, close D (ps.map vs.get) with
      | none, .inl _ => True
      | some M', .inr d => ∀ a b : Fin n, (M'.get a).get b = d (vs.get a) (vs.get b)
      | _, _ => False
  | [], D, M, hM => by
    simpa only [closeMat, List.map_nil, close, closeWith] using hM
  | p :: ps, D, M, hM => by
    simp only [closeMat, List.map_cons, close, closeWith]
    by_cases hneg : (M.get p).get p < 0
    · have hdiag : D (vs.get p) (vs.get p) < 0 := by simpa only [hM p p] using hneg
      rw [ite_eq_left hneg, ite_eq_left hdiag]
      trivial
    · have hdiag : ¬ D (vs.get p) (vs.get p) < 0 := by simpa only [hM p p] using hneg
      rw [ite_eq_right hneg, ite_eq_right hdiag]
      refine closeMat_spec vs ps (relax D (vs.get p)) _ fun a b => ?_
      simp only [Vector.get_ofFn]
      cases hca : (M.get a).get p with
      | top =>
        have hDa : D (vs.get a) (vs.get p) = ⊤ := by rwa [← hM a p]
        simp [relax, hM, hDa]
      | coe g =>
        have hDa : D (vs.get a) (vs.get p) = g := by rwa [← hM a p]
        simp [relax, Vector.get_ofFn, hM, hDa]

private def negRow {n : ℕ} (vs : Vector V n) (N : ExtendedSTNU V K G) (i : Fin n) :
    List (Fin n × G) :=
  (List.finRange n).filterMap fun z =>
    match (let w := N.projection N.lower (vs.get i) (vs.get z); if w < 0 then w else ⊤) with
    | ⊤ => none
    | (g : G) => some (z, g)

private def waitRow {n c : ℕ} (vs : Vector V n) (ls : Vector K c)
    (actIdxs tgtIdxs : Vector (Fin n) c) (N : ExtendedSTNU V K G) (i : Fin n) :
    List (Fin n × Fin n × G) :=
  (List.finRange c).filterMap fun j =>
    match N.wait (vs.get i) (ls.get j) with
    | ⊤ => none
    | (w : G) => some (tgtIdxs.get j, actIdxs.get j, w)

private def worstStepVec {n : ℕ} (negAdj : Vector (List (Fin n × G)) n)
    (waitAdj : Vector (List (Fin n × Fin n × G)) n)
    (p f : Vector (WithTop G) n) : Vector (WithTop G) n :=
  Vector.ofFn fun i =>
    let acc1 := (negAdj.get i).foldl
      (fun acc ⟨z, g⟩ => acc ⊓ ((g : WithTop G) + f.get z)) (f.get i)
    (waitAdj.get i).foldl
      (fun acc ⟨ti, ai, w⟩ => acc ⊓ (p.get ti ⊔ ((w : WithTop G) + f.get ai))) acc1

private def worstIterVec {n : ℕ} (negAdj : Vector (List (Fin n × G)) n)
    (waitAdj : Vector (List (Fin n × Fin n × G)) n)
    (p : Vector (WithTop G) n) : ℕ → Vector (WithTop G) n → Vector (WithTop G) n
  | 0, f => f
  | r + 1, f =>
    let f' := worstStepVec negAdj waitAdj p f
    if f' = f then f else worstIterVec negAdj waitAdj p r f'

private theorem worstIterVec_fixed {n : ℕ} (negAdj : Vector (List (Fin n × G)) n)
    (waitAdj : Vector (List (Fin n × Fin n × G)) n) (p f : Vector (WithTop G) n)
    (h : worstStepVec negAdj waitAdj p f = f) (r : ℕ) :
    worstIterVec negAdj waitAdj p r f = f := by
  cases r with
  | zero => rfl
  | succ r => simp only [worstIterVec, h, ite_true]

private def worstStepOn (vs : List V) (ls : List K) (N : ExtendedSTNU V K G)
    (p f : V → WithTop G) (x : V) : WithTop G :=
  f x ⊓ ((vs : Multiset V).map fun z => N.negPart x z + f z).inf ⊓
    ((ls : Multiset K).map fun k => p (N.tgt k) ⊔ (N.wait x k + f (N.act k))).inf

private def worstDistOnSpec (vs : List V) (ls : List K) (N : ExtendedSTNU V K G)
    (ks : List V) (x y : V) : WithTop G :=
  let p := fun z => N.nonnegDist ks z y
  (worstStepOn vs ls N p)^[ks.length] p x

private theorem worstDistOnSpec_perm {vs₁ vs₂ : List V} {ls₁ ls₂ : List K}
    (hvs : List.Perm vs₁ vs₂) (hls : List.Perm ls₁ ls₂) (N : ExtendedSTNU V K G)
    (ks : List V) (x y : V) :
    worstDistOnSpec vs₁ ls₁ N ks x y = worstDistOnSpec vs₂ ls₂ N ks x y := by
  have hstep : worstStepOn vs₁ ls₁ N = worstStepOn vs₂ ls₂ N := by
    funext p f u
    simp only [worstStepOn, Multiset.coe_eq_coe.mpr hvs, Multiset.coe_eq_coe.mpr hls]
  simp only [worstDistOnSpec, hstep]

private theorem foldl_negRow_aux {n : ℕ} (vs : Vector V n) (N : ExtendedSTNU V K G) (i : Fin n)
    (f : Vector (WithTop G) n) :
    ∀ (l : List (Fin n)) (init : WithTop G),
      (l.filterMap fun z =>
        match (let w := N.projection N.lower (vs.get i) (vs.get z); if w < 0 then w else ⊤) with
        | ⊤ => none
        | (g : G) => some (z, g)).foldl
        (fun acc ⟨z, g⟩ => acc ⊓ ((g : WithTop G) + f.get z)) init =
      init ⊓ (l.map fun z => N.negPart (vs.get i) (vs.get z) + f.get z).foldr (· ⊓ ·) ⊤
  | [], init => by simp
  | z :: l, init => by
    simp only [List.filterMap_cons, List.map_cons, List.foldr_cons]
    have hdef : (let w := N.projection N.lower (vs.get i) (vs.get z); if w < 0 then w else ⊤) =
        N.negPart (vs.get i) (vs.get z) := rfl
    rw [hdef]
    cases h : N.negPart (vs.get i) (vs.get z) with
    | top =>
      simp only [WithTop.top_add, top_inf_eq]
      exact foldl_negRow_aux vs N i f l init
    | coe g =>
      simp only [List.foldl_cons]
      rw [foldl_negRow_aux vs N i f l (init ⊓ ((g : WithTop G) + f.get z)), inf_assoc]

omit [Fintype K] [DecidableEq V] in
private theorem foldl_waitRow_aux {n c : ℕ} (vs : Vector V n) (ls : Vector K c)
    (actIdxs tgtIdxs : Vector (Fin n) c) (N : ExtendedSTNU V K G) (i : Fin n)
    (p f : Vector (WithTop G) n) :
    ∀ (l : List (Fin c)) (init : WithTop G),
      (l.filterMap fun j =>
        match N.wait (vs.get i) (ls.get j) with
        | ⊤ => none
        | (w : G) => some (tgtIdxs.get j, actIdxs.get j, w)).foldl
        (fun acc ⟨ti, ai, w⟩ => acc ⊓ (p.get ti ⊔ ((w : WithTop G) + f.get ai))) init =
      init ⊓ (l.map fun j =>
        p.get (tgtIdxs.get j) ⊔ (N.wait (vs.get i) (ls.get j) + f.get (actIdxs.get j))).foldr
        (· ⊓ ·) ⊤
  | [], init => by simp
  | j :: l, init => by
    simp only [List.filterMap_cons, List.map_cons, List.foldr_cons]
    cases h : N.wait (vs.get i) (ls.get j) with
    | top =>
      simp only [WithTop.top_add, sup_top_eq, top_inf_eq]
      exact foldl_waitRow_aux vs ls actIdxs tgtIdxs N i p f l init
    | coe w =>
      simp only [List.foldl_cons]
      rw [foldl_waitRow_aux vs ls actIdxs tgtIdxs N i p f l
        (init ⊓ (p.get (tgtIdxs.get j) ⊔ ((w : WithTop G) + f.get (actIdxs.get j)))), inf_assoc]

private theorem worstStepVec_get {n c : ℕ} (vs : Vector V n) (ls : Vector K c)
    (actIdxs tgtIdxs : Vector (Fin n) c) (N : ExtendedSTNU V K G)
    (hact : ∀ j : Fin c, vs.get (actIdxs.get j) = N.act (ls.get j))
    (htgt : ∀ j : Fin c, vs.get (tgtIdxs.get j) = N.tgt (ls.get j))
    (pVec fVec : Vector (WithTop G) n) (pFn fFn : V → WithTop G)
    (hp : ∀ i : Fin n, pVec.get i = pFn (vs.get i))
    (hf : ∀ i : Fin n, fVec.get i = fFn (vs.get i)) (i : Fin n) :
    (worstStepVec (Vector.ofFn (negRow vs N))
        (Vector.ofFn (waitRow vs ls actIdxs tgtIdxs N)) pVec fVec).get i =
      worstStepOn vs.toList ls.toList N pFn fFn (vs.get i) := by
  simp only [worstStepVec, Vector.get_ofFn, negRow, waitRow, worstStepOn,
    foldl_negRow_aux, foldl_waitRow_aux]
  have hvs : vs.toList = (List.finRange n).map vs.get :=
    List.ext_getElem (by simp) fun j _ _ => by simp [Vector.get]
  have hls : ls.toList = (List.finRange c).map ls.get :=
    List.ext_getElem (by simp) fun j _ _ => by simp [Vector.get]
  rw [hf i, hvs, hls]
  simp only [Multiset.map_coe, Multiset.inf_coe, List.map_map, Function.comp_def, hf, hp,
    hact, htgt]

private theorem worstIterVec_get {n c : ℕ} (vs : Vector V n) (ls : Vector K c)
    (actIdxs tgtIdxs : Vector (Fin n) c) (N : ExtendedSTNU V K G)
    (hact : ∀ j : Fin c, vs.get (actIdxs.get j) = N.act (ls.get j))
    (htgt : ∀ j : Fin c, vs.get (tgtIdxs.get j) = N.tgt (ls.get j))
    (pVec : Vector (WithTop G) n) (pFn : V → WithTop G)
    (hp : ∀ i : Fin n, pVec.get i = pFn (vs.get i)) :
    ∀ (r : ℕ) (fVec : Vector (WithTop G) n) (fFn : V → WithTop G),
      (∀ i : Fin n, fVec.get i = fFn (vs.get i)) → ∀ i : Fin n,
        (worstIterVec (Vector.ofFn (negRow vs N))
            (Vector.ofFn (waitRow vs ls actIdxs tgtIdxs N)) pVec r fVec).get i =
          (worstStepOn vs.toList ls.toList N pFn)^[r] fFn (vs.get i)
  | 0, fVec, fFn, hf, i => by simp [worstIterVec, hf]
  | r + 1, fVec, fFn, hf, i => by
    have hf' : ∀ j : Fin n,
        (worstStepVec (Vector.ofFn (negRow vs N))
          (Vector.ofFn (waitRow vs ls actIdxs tgtIdxs N)) pVec fVec).get j =
          worstStepOn vs.toList ls.toList N pFn fFn (vs.get j) :=
      fun j => worstStepVec_get vs ls actIdxs tgtIdxs N hact htgt pVec fVec pFn fFn hp hf j
    rw [Function.iterate_succ_apply,
      ← worstIterVec_get vs ls actIdxs tgtIdxs N hact htgt pVec pFn hp r _ _ hf' i]
    dsimp only [worstIterVec]
    split_ifs with hfix
    · rw [hfix, worstIterVec_fixed _ _ _ _ hfix]
    · rfl

/-- Precomputes the materialized all-pairs worst-case distance table for `worstDistImpl` given
enumerations `vs` of vertices and `ls` of links. Returns `none` only when a pivot in `ks` or a link
endpoint is missing from `vs`. -/
public def worstDistTable (vs : List V) (ls : List K) (N : ExtendedSTNU V K G)
    (ks : List V) :
    Option (Vector V vs.length × Vector (Vector (WithTop G) vs.length) vs.length) :=
  let vsVec : Vector V vs.length := ⟨vs.toArray, List.size_toArray⟩
  let lsVec : Vector K ls.length := ⟨ls.toArray, List.size_toArray⟩
  match listFindIdx vsVec ks, vecFindIdx vsVec lsVec N.act, vecFindIdx vsVec lsVec N.tgt with
  | some kIdxs, some actIdxs, some tgtIdxs =>
    let initNonneg := Vector.ofFn fun a => Vector.ofFn fun b =>
      let w := N.projection N.upper (vsVec.get a) (vsVec.get b)
      if 0 ≤ w then w else ⊤
    let closed := closeMat initNonneg kIdxs
    let negAdj := Vector.ofFn (negRow vsVec N)
    let waitAdj := Vector.ofFn (waitRow vsVec lsVec actIdxs tgtIdxs N)
    let cols := Vector.ofFn fun yi =>
      let yv := vsVec.get yi
      let pVec := Vector.ofFn fun i =>
        if vsVec.get i = yv then 0
        else
          match closed with
          | none => ⊤
          | some M => (M.get i).get yi
      worstIterVec negAdj waitAdj pVec ks.length pVec
    some (vsVec, cols)
  | _, _, _ => none

/-- Looks up `(x, y)` in a precomputed `worstDistTable`, falling back to the unmaterialized
list-based specification only when the table is `none` or an endpoint is missing from `vs`. -/
public def worstDistLookup (vs : List V) (ls : List K) (N : ExtendedSTNU V K G)
    (ks : List V)
    (tbl : Option (Vector V vs.length × Vector (Vector (WithTop G) vs.length) vs.length))
    (x y : V) : WithTop G :=
  match tbl with
  | some (vsVec, cols) =>
    match findIdxAux vsVec x 0, findIdxAux vsVec y 0 with
    | some xi, some yi => (cols.get yi).get xi
    | _, _ => worstDistOnSpec vs ls N ks x y
  | none => worstDistOnSpec vs ls N ks x y

private theorem worstDistLookup_eq_spec (vs : List V) (ls : List K) (N : ExtendedSTNU V K G)
    (ks : List V) (x y : V) :
    worstDistLookup vs ls N ks (worstDistTable vs ls N ks) x y =
      worstDistOnSpec vs ls N ks x y := by
  dsimp only [worstDistLookup, worstDistTable]
  set vsVec : Vector V vs.length := ⟨vs.toArray, List.size_toArray⟩
  set lsVec : Vector K ls.length := ⟨ls.toArray, List.size_toArray⟩
  cases hk : listFindIdx vsVec ks; · rfl
  cases hact : vecFindIdx vsVec lsVec N.act; · rfl
  cases htgt : vecFindIdx vsVec lsVec N.tgt; · rfl
  dsimp only
  cases hx : findIdxAux vsVec x 0; · rfl
  cases hy : findIdxAux vsVec y 0; · rfl
  rename_i kIdxs actIdxs tgtIdxs xi yi
  have hxk : vsVec.get xi = x := findIdxAux_eq_some vsVec x 0 xi hx
  have hyk : vsVec.get yi = y := findIdxAux_eq_some vsVec y 0 yi hy
  set initNonneg : Vector (Vector (WithTop G) vs.length) vs.length :=
    Vector.ofFn fun a => Vector.ofFn fun b =>
      let w := N.projection N.upper (vsVec.get a) (vsVec.get b)
      if 0 ≤ w then w else ⊤
  have hclose := closeMat_spec vsVec kIdxs N.nonnegPart initNonneg
    (fun a b => by simp [initNonneg, nonnegPart])
  rw [listFindIdx_eq_some vsVec ks kIdxs hk] at hclose
  have hp : ∀ i : Fin vs.length,
      (Vector.ofFn fun i : Fin vs.length =>
        if vsVec.get i = vsVec.get yi then 0
        else match closeMat initNonneg kIdxs with
        | none => ⊤
        | some M => (M.get i).get yi).get i = N.nonnegDist ks (vsVec.get i) y := by
    intro i
    simp only [Vector.get_ofFn, nonnegDist, hyk]
    split_ifs with hiy
    · rfl
    · cases hc1 : closeMat initNonneg kIdxs <;> cases hc2 : close N.nonnegPart ks <;>
        simp only [hc1, hc2] at hclose
      · rfl
      · simpa only [hyk] using hclose i yi
  have hvs_toList : vsVec.toList = vs := by simp [vsVec]
  have hls_toList : lsVec.toList = ls := by simp [lsVec]
  have hres := worstIterVec_get vsVec lsVec actIdxs tgtIdxs N
    (vecFindIdx_get vsVec lsVec N.act actIdxs hact)
    (vecFindIdx_get vsVec lsVec N.tgt tgtIdxs htgt)
    _ (fun z => N.nonnegDist ks z y) hp ks.length _ (fun z => N.nonnegDist ks z y) hp xi
  simpa only [Vector.get_ofFn, hvs_toList, hls_toList, hxk, worstDistOnSpec] using hres

/-- Permutation invariance of `worstDistLookup` applied to `worstDistTable`, used to lift the
materialized table over `Finset.univ.val`. -/
public theorem worstDistLookup_perm (N : ExtendedSTNU V K G) (ks : List V)
    {vs₁ vs₂ : List V} {ls₁ ls₂ : List K} (hvs : List.Perm vs₁ vs₂) (hls : List.Perm ls₁ ls₂) :
    (fun x y => worstDistLookup vs₁ ls₁ N ks (worstDistTable vs₁ ls₁ N ks) x y) =
      (fun x y => worstDistLookup vs₂ ls₂ N ks (worstDistTable vs₂ ls₂ N ks) x y) := by
  funext x y
  rw [worstDistLookup_eq_spec, worstDistLookup_eq_spec, worstDistOnSpec_perm hvs hls]

/-- Materialized compiler implementation of `worstDist`: computes `close N.nonnegPart ks`, the
negative-edge and wait adjacency lists, and the `ks.length`-round distance tables once per
`(N, ks)`, avoiding super-exponential unmemoized re-evaluation and LCNF arity-lifting. -/
@[expose, macro_inline] public def worstDistImpl [Fintype V] (N : ExtendedSTNU V K G)
    (ks : List V) : V → V → WithTop G :=
  Quot.lift
    (fun vs : List V =>
      Quot.lift
        (fun ls : List K =>
          have tbl := worstDistTable vs ls N ks
          fun x y => worstDistLookup vs ls N ks tbl x y)
        (fun _ _ hls => worstDistLookup_perm N ks (List.Perm.refl vs) hls)
        (Finset.univ : Finset K).val)
    (fun _ _ hvs => by
      refine Quot.inductionOn (Finset.univ : Finset K).val fun ls => ?_
      exact worstDistLookup_perm N ks hvs (List.Perm.refl ls))
    (Finset.univ : Finset V).val

/-- Proved compiler replacement of `worstDist` by `worstDistImpl`. -/
@[csimp] public theorem worstDist_eq_worstDistImpl : @worstDist = @worstDistImpl := by
  funext V K G _ _ _ _ _ N ks
  dsimp only [worstDistImpl]
  generalize hV : (Finset.univ : Finset V).val = mV
  refine Quot.inductionOn mV (fun vs hV => ?_) hV
  dsimp only
  generalize hK : (Finset.univ : Finset K).val = mK
  refine Quot.inductionOn mK (fun ls hK => ?_) hK
  dsimp only
  funext x y
  rw [worstDistLookup_eq_spec]
  dsimp only [worstDist, worstDistOnSpec]
  have hstep : worstStepOn vs ls N = N.worstStep := by
    funext p f u
    simp only [worstStepOn, worstStep, Finset.inf_def]
    exact congrArg₂ (· ⊓ ·)
      (congrArg₂ (· ⊓ ·) rfl (congrArg Multiset.inf (congrArg (Multiset.map _) hV.symm)))
      (congrArg Multiset.inf (congrArg (Multiset.map _) hK.symm))
  rw [hstep]

end WorstDistImpl

variable [IsOrderedAddMonoid G] {N : ExtendedSTNU V K G} {ω : K → G} {C d : V → V → WithTop G}
  {F : V → WithTop G} {ks : List V} {x y z : V} {a b c w : G} {k : K}

/-! ### Signs -/

omit [IsOrderedAddMonoid G] in
/-- An entry of the nonnegative part is one for the greatest durations. -/
public theorem nonnegPart_eq (h : N.nonnegPart x z = c) :
    N.projection N.upper x z = c ∧ 0 ≤ c := by
  unfold nonnegPart at h
  split_ifs at h with h0
  · exact ⟨h, by rw [h] at h0; exact_mod_cast h0⟩
  · simp at h

omit [IsOrderedAddMonoid G] in
/-- An entry of the negative part is one for the least durations. -/
public theorem negPart_eq (h : N.negPart x z = c) : N.projection N.lower x z = c ∧ c < 0 := by
  unfold negPart at h
  split_ifs at h with h0
  · exact ⟨h, by rw [h] at h0; exact_mod_cast h0⟩
  · simp at h

omit [IsOrderedAddMonoid G] in
/-- The entries of the nonnegative part are nonnegative. -/
public theorem zero_le_nonnegPart (x z : V) : 0 ≤ N.nonnegPart x z := by
  unfold nonnegPart; split_ifs with h
  · exact h
  · exact le_top

/-- What is needed of the durations in all that follows. -/
public structure Good (N : ExtendedSTNU V K G) (ω : K → G) : Prop where
  low : ∀ k, 0 < N.lower k
  situation : N.IsSituation ω

omit [Fintype K] [DecidableEq V] [IsOrderedAddMonoid G] in
/-- The durations are positive. -/
public theorem Good.pos (h : Good N ω) (k : K) : 0 < ω k := (h.low k).trans_le (h.situation k).1

omit [Fintype K] [DecidableEq V] [IsOrderedAddMonoid G] in
private theorem Good.upper (h : Good N ω) (k : K) : 0 < N.upper k :=
  (h.pos k).trans_le (h.situation k).2

/-- An entry of the nonnegative part bounds one for the durations `ω`, which is nonnegative too. -/
public theorem Good.nonnegPart (h : Good N ω) (hc : N.nonnegPart x z = c) :
    ∃ c' ≤ c, 0 ≤ c' ∧ N.projection ω x z = (c' : G) := by
  obtain ⟨h₁, h₂⟩ := nonnegPart_eq hc
  have h3 : 0 ≤ N.projection N.upper x z := by rw [h₁]; exact_mod_cast h₂
  have h0 : 0 ≤ N.projection ω x z :=
    (projection_nonneg_iff h.pos).mpr ((projection_nonneg_iff h.upper).mp h3)
  have : N.projection ω x z ≤ c := by
    rcases projection_le_coe_iff.mp h₁.le with h' | ⟨k, ⟨ha, ht, h'⟩ | ⟨ha, h'⟩⟩
    · exact projection_le_coe_iff.mpr (.inl h')
    · exact projection_le_coe_iff.mpr (.inr ⟨k, .inl ⟨ha, ht, (h.situation k).2.trans h'⟩⟩)
    · have h4 := ((projection_nonneg_iff h.upper).mp h3).2 k ha
      rcases h' with ⟨ht, -⟩ | h'
      · exact absurd ht h4.1
      · refine projection_le_coe_iff.mpr
          (.inr ⟨k, .inr ⟨ha, .inr (sup_le (le_sup_left.trans h') ?_)⟩⟩)
        have := h.pos k
        exact_mod_cast (by grind : -ω k ≤ c)
  obtain ⟨c', hc', hle⟩ := WithTop.le_coe_iff.mp this
  exact ⟨c', hle, by rw [hc'] at h0; exact_mod_cast h0, hc'⟩

/-- A negative entry does not get larger if the links that start at its end take longer. -/
private theorem projection_le_of_neg {ω₀ : K → G} (hc : N.projection ω₀ x z ≤ c) (h0 : c < 0)
    (hpos : ∀ k, 0 < ω₀ k) (hle : ∀ k, N.act k = z → ω₀ k ≤ ω k) : N.projection ω x z ≤ c := by
  rcases projection_le_coe_iff.mp hc with h' | ⟨k, ⟨-, -, h'⟩ | ⟨ha, h'⟩⟩
  · exact projection_le_coe_iff.mpr (.inl h')
  · exact absurd (hpos k) (by grind)
  · have hk : -ω k ≤ -ω₀ k := neg_le_neg (hle k ha)
    refine projection_le_coe_iff.mpr (.inr ⟨k, .inr ⟨ha, ?_⟩⟩)
    rcases h' with ⟨ht, h'⟩ | h'
    · exact .inl ⟨ht, hk.trans h'⟩
    · exact .inr ((sup_le_sup_left (by exact_mod_cast hk) _).trans h')

/-- An entry of the negative part bounds one for the durations `ω`, which is negative too. -/
public theorem Good.negPart (h : Good N ω) (hc : N.negPart x z = c) :
    ∃ c' ≤ c, c' < 0 ∧ N.projection ω x z = (c' : G) := by
  obtain ⟨h₁, h₂⟩ := negPart_eq hc
  have : N.projection ω x z ≤ c :=
    projection_le_of_neg h₁.le h₂ h.low fun k _ => (h.situation k).1
  obtain ⟨c', hc', hle⟩ := WithTop.le_coe_iff.mp this
  exact ⟨c', hle, hle.trans_lt h₂, hc'⟩

/-! ### Soundness -/

/-- A walk along nonnegative entries for the greatest durations. -/
public theorem exists_walk_of_nonnegDist (h : N.nonnegDist ks x y ≤ (w : WithTop G)) :
    ∃ b ≤ w, Walk (fun i j => N.nonnegPart j i) (0 ≤ ·) y x b := by
  unfold nonnegDist at h
  split_ifs at h with hxy
  · subst hxy
    exact ⟨0, by exact_mod_cast h, .nil _⟩
  · split at h
    · simp at h
    · rename_i d hd
      obtain ⟨b, hb, hle⟩ := WithTop.le_coe_iff.mp h
      obtain ⟨p, hp, rfl⟩ := exists_isWalk_walkWeight_eq_of_close_eq_inr hd hb
      refine ⟨_, hle, (walk_of_arcs hp fun a _ => ?_).2⟩
      have := zero_le_nonnegPart (N := N) a.val.1 a.val.2
      rw [← coe_distanceGraph_weight N.nonnegPart a] at this
      exact_mod_cast this

/-- A walk along the nonnegative part is one for the durations `ω`, with at most the same weight. -/
public theorem Good.walk (h : Good N ω) (hw : Walk (fun i j => N.nonnegPart j i) (0 ≤ ·) y x b) :
    ∃ b' ≤ b, Walk (fun i j => N.projection ω j i) (0 ≤ ·) y x b' := by
  induction hw with
  | nil => exact ⟨0, le_rfl, .nil _⟩
  | cons hc _ _ ih =>
    obtain ⟨b', hb', ih⟩ := ih
    obtain ⟨c', hc', h0, he⟩ := h.nonnegPart hc
    exact ⟨_, add_le_add hc' hb', .cons he h0 ih⟩

omit [Fintype K] [DecidableEq V] in
/-- Both parts of a finite sum are finite. -/
public theorem exists_of_add_le {u v : WithTop G} (h : u + v ≤ (w : G)) :
    ∃ a b : G, u = a ∧ v = b ∧ a + b ≤ w := by
  cases u with
  | top => simp at h
  | coe a => cases v with
    | top => simp at h
    | coe b => exact ⟨a, b, rfl, rfl, by exact_mod_cast h⟩

omit [Fintype K] [DecidableEq V] [IsOrderedAddMonoid G] in
/-- Every situation of a well-formed network is good. -/
public theorem WellFormed.good (hN : N.WellFormed) (hω : N.IsSituation ω) : Good N ω :=
  ⟨hN.lower_pos, hω⟩

omit [IsOrderedAddMonoid G] [Fintype K] [DecidableEq V] in
/-- The entries of waits are negative. -/
public theorem WellFormed.neg_of_wait (hN : N.WellFormed) (hq : N.wait x k = c) : c < 0 := by
  have := hN.wait_neg x k (by simp [hq])
  rw [hq] at this
  exact_mod_cast this

/-- How a vee-path goes on at a wait. -/
public theorem vee_of_wait (hN : N.WellFormed) (hω : N.IsSituation ω) (hd : IsDistanceMatrix d)
    (hC : ∀ i j, d i j ≤ N.projection ω i j) (hq : N.wait x k = c)
    (h₁ : c ≤ -ω k → ∃ b ≤ w, Walk (fun i j => N.nonnegPart j i) (0 ≤ ·) y (N.tgt k) b)
    (h₂ : -ω k < c → ∃ e, c + e ≤ w ∧ Vee (N.projection ω) (N.act k) y e) :
    Vee (N.projection ω) x y w := by
  have good := hN.good hω
  have hp := projection_wait (N := N) (ω := ω) x k
  rw [hq, ← WithTop.coe_max] at hp
  obtain ⟨e, he, heq⟩ := WithTop.le_coe_iff.mp hp
  have hpos := good.pos k
  have hc0 := hN.neg_of_wait hq
  have he0 : e < 0 := by grind
  by_cases hqk : c ≤ -ω k
  · obtain ⟨b, hb, g⟩ := h₁ hqk
    obtain ⟨b', hb', g⟩ := good.walk g
    obtain ⟨l, hl', hlk⟩ := WithTop.le_coe_iff.mp (projection_act_tgt (N := N) (ω := ω) k)
    have hl0 : 0 ≤ l := by
      have h₁ := (hC _ _).trans_eq hl'
      have h₂ := (hC (N.tgt k) (N.act k)).trans (projection_tgt_act k)
      have := hd.nonneg_add h₁ h₂
      grind
    exact ⟨N.act k, e + 0, b' + (l + 0), .cons he he0 (.nil _),
      g.append (.cons hl' hl0 (.nil _)), by grind⟩
  · obtain ⟨f, hf, hv⟩ := h₂ (not_le.mp hqk)
    exact (Vee.cons he he0 hv).mono_right (by grind)

/-- Every bound that the rounds find is reached by a vee-path. -/
public theorem vee_of_iterate [Fintype V] (hN : N.WellFormed) (hω : N.IsSituation ω)
    (hd : IsDistanceMatrix d) (hC : ∀ i j, d i j ≤ N.projection ω i j) (n : ℕ) :
    ∀ x (w : G), (N.worstStep fun z => N.nonnegDist ks z y)^[n]
      (fun z => N.nonnegDist ks z y) x ≤ w → Vee (N.projection ω) x y w := by
  have good := hN.good hω
  induction n with
  | zero =>
    intro x w h
    obtain ⟨b, hb, h⟩ := exists_walk_of_nonnegDist h
    obtain ⟨b', hb', h⟩ := good.walk h
    exact ⟨x, 0, b', .nil _, h, by grind⟩
  | succ n ih =>
    intro x w h
    rw [Function.iterate_succ_apply', worstStep, inf_le_iff, inf_le_iff,
      Finset.inf_le_iff (WithTop.coe_lt_top w), Finset.inf_le_iff (WithTop.coe_lt_top w)] at h
    rcases h with (h | ⟨z, -, h⟩) | ⟨k, -, h⟩
    · exact ih x w h
    · obtain ⟨c, e, hc, he, hce⟩ := exists_of_add_le h
      obtain ⟨c', hc', h0, hp⟩ := good.negPart hc
      exact (Vee.cons hp h0 (ih z e he.le)).mono_right (by grind)
    · obtain ⟨h₁, h₂⟩ := sup_le_iff.mp h
      obtain ⟨q, e, hq, he, hqe⟩ := exists_of_add_le h₂
      exact vee_of_wait hN hω hd hC hq
        (fun _ => (exists_walk_of_nonnegDist h₁).imp fun _ h => ⟨h.1, h.2⟩)
        fun _ => ⟨e, hqe, ih _ e he.le⟩

/-! ### One situation is the worst for all starting points -/

/-- What the worst distances to one time-point satisfy. -/
private structure Meets (N : ExtendedSTNU V K G) (F : V → WithTop G) : Prop where
  req : ∀ x z, F x ≤ N.req x z + F z
  act : ∀ k, F (N.act k) ≤ N.upper k + F (N.tgt k)
  tgt : ∀ k, F (N.tgt k) ≤ ((-N.lower k : G) : WithTop G) + F (N.act k)
  wait : ∀ x k, F x ≤ F (N.tgt k) ⊔ (N.wait x k + F (N.act k))

private theorem meets_of_isDistanceMatrix (hω : N.IsSituation ω) (hd : IsDistanceMatrix d)
    (hC : ∀ i j, d i j ≤ N.projection ω i j) (y : V) : N.Meets fun x => d x y where
  req x z := (hd.tri x y z).trans
    (add_le_add_left ((hC x z).trans (projection_le_req x z)) _)
  act k := (hd.tri _ y (N.tgt k)).trans (add_le_add_left ((hC _ _).trans
    ((projection_act_tgt k).trans (by exact_mod_cast (hω k).2))) _)
  tgt k := (hd.tri _ y (N.act k)).trans (add_le_add_left ((hC _ _).trans
    ((projection_tgt_act k).trans
      (by exact_mod_cast neg_le_neg (hω k).1))) _)
  wait x k := by
    have h₁ := (hC _ _).trans (projection_wait x k)
    have h₂ := (hC _ _).trans (projection_act_tgt k)
    refine (hd.tri x y (N.act k)).trans ?_
    rcases le_sup_iff.mp h₁ with h | h
    · exact le_sup_of_le_right (add_le_add_left h _)
    · refine le_sup_of_le_left ((add_le_add_left h _).trans ?_)
      refine (add_le_add_right ((hd.tri _ y (N.tgt k)).trans (add_le_add_left h₂ _)) _).trans_eq ?_
      rw [← add_assoc, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero, zero_add]

omit [Fintype K] [DecidableEq V] in
private theorem Vee.le_add (hF : ∀ x z, F x ≤ C x z + F z) (h : Vee C x y w) :
    F x ≤ (w : WithTop G) + F y := by
  obtain ⟨z, a, b, ha, hb, hab⟩ := h
  have h₁ : F x ≤ (a : WithTop G) + F z := by
    clear hab hb
    induction ha with
    | nil => simp
    | cons hc _ _ ih =>
      rw [WithTop.coe_add, add_assoc]
      exact (hF _ _).trans (by rw [hc]; exact add_le_add_right ih _)
  have h₂ : F z ≤ (b : WithTop G) + F y := by
    clear hab ha h₁
    induction hb with
    | nil => simp
    | cons hc _ _ ih =>
      refine ih.trans ?_
      rw [add_comm (_ : G), WithTop.coe_add, add_assoc]
      exact add_le_add_right ((hF _ _).trans_eq (by rw [hc])) _
  refine h₁.trans ((add_le_add_right h₂ _).trans ?_)
  rw [← add_assoc, ← WithTop.coe_add]
  exact add_le_add_left (by exact_mod_cast hab) _

/-- For each solution there are durations for which nothing is shorter. -/
private theorem Meets.exists_situation (h : N.Meets F) (hlow : ∀ k, N.lower k ≤ N.upper k) :
    ∃ ω, N.IsSituation ω ∧ ∀ x z, F x ≤ N.projection ω x z + F z := by
  classical
  have key : ∀ k, ∃ t : G, N.lower k ≤ t ∧ t ≤ N.upper k ∧
      F (N.act k) ≤ (t : WithTop G) + F (N.tgt k) ∧
      F (N.tgt k) ≤ ((-t : G) : WithTop G) + F (N.act k) := by
    intro k
    have h₁ := h.act k
    have h₂ := h.tgt k
    cases ha : F (N.act k) with
    | top =>
      cases ht : F (N.tgt k) with
      | top => exact ⟨N.lower k, le_rfl, hlow k, by simp, by simp⟩
      | coe c => rw [ha, ht, ← WithTop.coe_add] at h₁; simp at h₁
    | coe a =>
      cases ht : F (N.tgt k) with
      | top => rw [ha, ht, ← WithTop.coe_add] at h₂; simp at h₂
      | coe c =>
        rw [ha, ht] at h₁ h₂
        norm_cast at h₁ h₂
        exact ⟨a - c, by grind, by grind, by exact_mod_cast (by grind : a ≤ a - c + c),
          by exact_mod_cast (by grind : c ≤ -(a - c) + a)⟩
  choose ω h₁ h₂ h₃ h₄ using key
  refine ⟨ω, fun k => ⟨h₁ k, h₂ k⟩, fun x z => ?_⟩
  cases hp : N.projection ω x z with
  | top => simp
  | coe c =>
    rcases projection_le_coe_iff.mp hp.le with h' | ⟨k, ⟨rfl, rfl, h'⟩ | ⟨rfl, ⟨rfl, h'⟩ | h'⟩⟩
    · exact (h.req x z).trans (add_le_add_left h' _)
    · exact (h₃ k).trans (add_le_add_left (by exact_mod_cast h') _)
    · exact (h₄ k).trans (add_le_add_left (by exact_mod_cast h') _)
    · obtain ⟨g₁, g₂⟩ := sup_le_iff.mp h'
      exact (h.wait x k).trans (sup_le ((h₄ k).trans (add_le_add_left g₂ _))
        (add_le_add_left g₁ _))

/-- Shortest distances `dd ω` for all durations `ω`, reached by vee-paths. -/
public structure Dists (N : ExtendedSTNU V K G) (dd : (K → G) → V → V → WithTop G) : Prop where
  ref : ∀ ω, N.IsSituation ω → IsDistanceMatrix (dd ω)
  le : ∀ ω, N.IsSituation ω → ∀ i j, dd ω i j ≤ N.projection ω i j
  vees : ∀ ω, N.IsSituation ω → HasVees (N.projection ω) (dd ω)

variable {dd : (K → G) → V → V → WithTop G}

private theorem Dists.dominate (D : N.Dists dd) (hN : N.WellFormed) (h : N.Meets F)
    (h0 : F y ≤ 0) : ∃ ω, N.IsSituation ω ∧ ∀ x, F x ≤ dd ω x y := by
  obtain ⟨ω, hω, hF⟩ := h.exists_situation hN.lower_le_upper
  refine ⟨ω, hω, fun x => ?_⟩
  cases hw : dd ω x y with
  | top => exact le_top
  | coe w =>
    exact (Vee.le_add hF (D.vees ω hω x y w hw)).trans (add_le_of_nonpos_right h0)

omit [Fintype K] [DecidableEq V] in
private theorem Meets.sup {F' : V → WithTop G} (h : N.Meets F) (h' : N.Meets F') :
    N.Meets fun x => F x ⊔ F' x where
  req x z := sup_le ((h.req x z).trans (add_le_add_right le_sup_left _))
    ((h'.req x z).trans (add_le_add_right le_sup_right _))
  act k := sup_le ((h.act k).trans (add_le_add_right le_sup_left _))
    ((h'.act k).trans (add_le_add_right le_sup_right _))
  tgt k := sup_le ((h.tgt k).trans (add_le_add_right le_sup_left _))
    ((h'.tgt k).trans (add_le_add_right le_sup_right _))
  wait x k := sup_le
    ((h.wait x k).trans (sup_le_sup le_sup_left (add_le_add_right le_sup_left _)))
    ((h'.wait x k).trans (sup_le_sup le_sup_right (add_le_add_right le_sup_right _)))

open Classical in
/-- What the projections have in common in which the same waits can end early. -/
private noncomputable def common (N : ExtendedSTNU V K G) (τ : V → K → Prop)
    (x z : V) : WithTop G :=
  N.req x z ⊓ Finset.univ.inf fun k =>
    (if N.act k = x ∧ N.tgt k = z then (N.upper k : WithTop G) else ⊤) ⊓
    (if N.tgt k = x ∧ N.act k = z then ((-N.lower k : G) : WithTop G) else ⊤) ⊓
    (if τ x k ∧ N.tgt k = z then 0 else ⊤) ⊓ if ¬ τ x k ∧ N.act k = z then N.wait x k else ⊤

omit [IsOrderedAddMonoid G] in
private theorem le_common_iff {τ : V → K → Prop} {b : WithTop G} : b ≤ N.common τ x z ↔
    b ≤ N.req x z ∧ ∀ k, (N.act k = x → N.tgt k = z → b ≤ N.upper k) ∧
      (N.tgt k = x → N.act k = z → b ≤ ((-N.lower k : G) : WithTop G)) ∧
      (τ x k → N.tgt k = z → b ≤ 0) ∧ (¬ τ x k → N.act k = z → b ≤ N.wait x k) := by
  have h : ∀ (p q : Prop) [Decidable (p ∧ q)] (u : WithTop G),
      b ≤ (if p ∧ q then u else ⊤) ↔ (p → q → b ≤ u) := fun p q _ u => by
    split_ifs <;> simp_all
  simp only [common, le_inf_iff, Finset.le_inf_iff, Finset.mem_univ, true_imp_iff, h, and_assoc]

/-- **One situation is the worst for all starting points.** -/
private theorem exists_worst [Finite V] (D : N.Dists dd) (hN : N.WellFormed) (y : V)
    (hs : ∀ ω, N.IsSituation ω → ∃ s : V → G, ∀ i j, (s j : WithTop G) ≤ s i + dd ω i j) :
    ∃ ω, N.IsSituation ω ∧ ∀ ω', N.IsSituation ω' → ∀ x, dd ω' x y ≤ dd ω x y := by
  classical
  let Ω := {ω // N.IsSituation ω}
  let r : Ω → Ω → Prop := fun ω ω' => ∀ x, dd ω.val x y ≤ dd ω'.val x y
  have : IsTrans Ω r := ⟨fun _ _ _ h h' x => (h x).trans (h' x)⟩
  have : Nonempty Ω := ⟨N.lower, fun k => ⟨le_rfl, hN.lower_le_upper k⟩⟩
  have hr : IsDirected Ω r := ⟨fun ω ω' => by
    obtain ⟨ω₂, h₂, h⟩ := D.dominate hN (y := y)
      ((meets_of_isDistanceMatrix ω.property (D.ref _ ω.property) (D.le _ ω.property) y).sup
        (meets_of_isDistanceMatrix ω'.property (D.ref _ ω'.property) (D.le _ ω'.property) y))
      (by simp [(D.ref _ ω.property).self, (D.ref _ ω'.property).self])
    exact ⟨⟨ω₂, h₂⟩, fun x => le_sup_left.trans (h x), fun x => le_sup_right.trans (h x)⟩⟩
  let τ : Ω → V → K → Prop := fun ω x k => N.wait x k ≤ ((-ω.val k : G) : WithTop G)
  have low : ∀ ω : Ω, ∀ x z, dd ω.val x z ≤ N.common (τ ω) x z := by
    intro ω x z
    have hp := le_projection_iff.mp (D.le _ ω.property x z)
    refine le_common_iff.mpr ⟨hp.1, fun k => ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_, fun h₁ h₂ => ?_,
      fun h₁ h₂ => ?_⟩⟩
    · exact ((hp.2 k).1 h₁ h₂).trans (by exact_mod_cast (ω.property k).2)
    · exact (((hp.2 k).2 h₂).1 h₁).trans (by exact_mod_cast neg_le_neg (ω.property k).1)
    · subst h₂
      have g₁ := (((le_projection_iff.mp (D.le _ ω.property x (N.act k))).2 k).2 rfl).2
      rw [sup_eq_right.mpr h₁] at g₁
      have g₂ := ((le_projection_iff.mp (D.le _ ω.property (N.act k) (N.tgt k))).2 k).1 rfl rfl
      simpa using (D.ref _ ω.property).le_add g₁ g₂
    · have g₁ := ((hp.2 k).2 h₂).2
      rwa [sup_eq_left.mpr (not_le.mp h₁).le] at g₁
  have up : ∀ t : Set.range τ, ∃ ω' : Ω, ∀ ω, τ ω = t → r ω ω' := by
    rintro ⟨_, ω₀, rfl⟩
    obtain ⟨s, hs⟩ := hs _ ω₀.property
    obtain ⟨e, he⟩ := exists_isShortestDistanceMatrix_iff.mpr
      ⟨s, (isFeasiblePotential_distanceGraph_iff (D := N.common (τ ω₀))).mpr fun i j =>
        (hs i j).trans (add_le_add_right (low ω₀ i j) _)⟩
    have hle : ∀ {x z} {b : WithTop G}, N.common (τ ω₀) x z ≤ b → e x y ≤ b + e z y :=
      fun h => (he.tri _ y _).trans (add_le_add_left ((he.le _ _).trans h) _)
    have hin := fun x z => le_common_iff.mp (le_refl (N.common (τ ω₀) x z))
    have hwait : ∀ x k, e x y ≤ e (N.tgt k) y ⊔ (N.wait x k + e (N.act k) y) := fun x k => by
      by_cases h : τ ω₀ x k
      · exact le_sup_of_le_left ((hle (((hin x _).2 k).2.2.1 h rfl)).trans (zero_add _).le)
      · exact le_sup_of_le_right (hle (((hin x _).2 k).2.2.2 h rfl))
    obtain ⟨ω', h₁, h₂⟩ := D.dominate hN (y := y) (F := fun x => e x y)
      ⟨fun x z => hle (hin x z).1, fun k => hle (((hin _ _).2 k).1 rfl rfl),
        fun k => hle (((hin _ _).2 k).2.1 rfl rfl), hwait⟩ (he.self y).le
    refine ⟨⟨ω', h₁⟩, fun ω hω x => le_trans ?_ (h₂ x)⟩
    have hω : τ ω = τ ω₀ := hω
    exact (D.ref _ ω.property).le_of_isRealizedByWalks (fun i j => hω ▸ low ω i j) he.walk x y
  choose f hf using up
  obtain ⟨ω, hω⟩ := (directed_id (r := r)).finite_le f
  exact ⟨ω.val, ω.property, fun ω' h' x =>
    (hf ⟨_, ⟨ω', h'⟩, rfl⟩ ⟨ω', h'⟩ rfl x).trans (hω _ x)⟩

/-! ### Exactness -/

/-- Between the two time-points there is a walk of negative entries. -/
private def Below (N : ExtendedSTNU V K G) : V → V → Prop :=
  Relation.TransGen fun x z => N.projection N.lower x z < 0

private theorem Below.neg (h : N.Below x z) (hN : N.WellFormed) (hω : N.IsSituation ω)
    (hd : IsDistanceMatrix d) (hC : ∀ i j, d i j ≤ N.projection ω i j) :
    ∃ a : G, a < 0 ∧ d x z ≤ (a : WithTop G) := by
  have key : ∀ {u v}, N.projection N.lower u v < 0 → ∃ a : G, a < 0 ∧ d u v ≤ (a : WithTop G) := by
    intro u v h
    have := (hC u v).trans_lt ((projection_neg_iff hN.lower_pos (hN.good hω).pos).mp h)
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp (this.trans (WithTop.coe_lt_top 0)).ne
    exact ⟨a, by rw [← ha] at this; exact_mod_cast this, ha.ge⟩
  induction h with
  | single h => exact key h
  | tail _ h ih =>
    obtain ⟨a, ha, h₁⟩ := ih
    obtain ⟨b, hb, h₂⟩ := key h
    exact ⟨a + b, by grind, hd.le_add h₁ h₂⟩

private theorem nonnegDist_nonneg : 0 ≤ N.nonnegDist ks x y := by
  cases h : N.nonnegDist ks x y with
  | top => exact le_top
  | coe w =>
    obtain ⟨b, hb, hw⟩ := exists_walk_of_nonnegDist h.le
    exact_mod_cast hw.nonneg.trans hb

private theorem nonnegDist_le_add (hks : ∀ v, v ∈ ks) :
    N.nonnegDist ks x y ≤ N.nonnegPart x z + N.nonnegDist ks z y := by
  by_cases hxy : x = y
  · rw [nonnegDist, ite_eq_left hxy]
    exact add_nonneg (zero_le_nonnegPart _ _) nonnegDist_nonneg
  have := Finite.of_injective (fun v => (⟨v, hks v⟩ : {v // v ∈ ks})) fun _ _ h => by simpa using h
  have := Fintype.ofFinite V
  obtain ⟨d, hd⟩ := (exists_isFeasiblePotential_iff_close_eq_inr (D := N.nonnegPart) hks).mp
    ⟨fun _ => 0, isFeasiblePotential_distanceGraph_iff.mpr fun i j => by
      simpa using zero_le_nonnegPart i j⟩
  by_cases hzy : z = y
  · subst hzy
    simpa [nonnegDist, hxy, hd] using le_of_close_eq_inr hd x z
  · simp only [nonnegDist, hxy, hzy, hd, ite_false]
    exact (le_add_of_close_eq_inr hd (hks z) x y).trans
      (add_le_add_left (le_of_close_eq_inr hd x z) _)

/-- Durations that show for one starting point `x` that nothing is shorter. Compared with the worst
durations `ω`, the links in `L` are at their least, and the others may only be longer, but not if a
walk of negative entries leads from `x` to their start. -/
private structure Probe (N : ExtendedSTNU V K G) (ω ω' : K → G) (L : K → Prop) (x : V) : Prop where
  situation : N.IsSituation ω'
  eq_lower : ∀ k, L k → ω' k = N.lower k
  le : ∀ k, ¬ L k → ω k ≤ ω' k
  eq_upper : ∀ k, ¬ L k → ¬ N.Below x (N.act k) → ω' k = N.upper k
  ge : ∀ k, N.Below x (N.act k) → ω' k ≤ ω k

omit [IsOrderedAddMonoid G] in
private theorem exists_probe (hN : N.WellFormed) (hω : N.IsSituation ω) (L : K → Prop) (x : V) :
    ∃ ω', N.Probe ω ω' L x := by
  classical
  refine ⟨fun k => if L k then N.lower k else if N.Below x (N.act k) then ω k else N.upper k,
    fun k => ?_, fun k h => by simp [h], fun k h => ?_, fun k h h' => by simp [h, h'],
    fun k h => ?_⟩
  · have := hN.lower_le_upper k
    have := hω k
    split_ifs
    · exact ⟨le_rfl, by assumption⟩
    · assumption
    · exact ⟨by assumption, le_rfl⟩
  · simp only [h, ite_false]
    split_ifs
    · exact le_rfl
    · exact (hω k).2
  · simp only [h, ite_true]
    split_ifs
    · exact (hω k).1
    · exact le_rfl

/-- The nonnegative half of a vee-path with weight `b` is as long as it has to be. -/
private def Honest (N : ExtendedSTNU V K G) (ks : List V) (F : V → WithTop G) (f : G) (y u : V)
    (b : G) : Prop :=
  F u ≤ b ∧ (b ≤ F u → F u ≤ f → N.nonnegDist ks u y ≤ b)

variable {ω' : K → G} {L : K → Prop} {f : G}

/-- The nonnegative half of a vee-path. -/
private theorem Probe.forward (P : N.Probe ω ω' L x) (hN : N.WellFormed) (hks : ∀ v, v ∈ ks)
    (hd : IsDistanceMatrix d) (hC : ∀ i j, d i j ≤ N.projection ω' i j)
    (hF : ∀ u z, F u ≤ N.projection ω u z + F z) (hy : F y = 0)
    (hx : ∀ u, N.Below x u → F u ≤ f → False) {u : V}
    (h : Walk (N.projection ω') (0 ≤ ·) u y b) : N.Honest ks F f y u b ∨ ∃ k, L k ∧ ∃ p b' : G,
      d u (N.tgt k) ≤ p ∧ p + b' = b ∧ N.Honest ks F f y (N.tgt k) b' := by
  have good := hN.good P.situation
  induction h with
  | nil => exact .inl ⟨by simp [hy], fun _ _ => by simp [nonnegDist]⟩
  | @cons u z y c b hc h0 _ ih =>
    have dc := (hC u z).trans_eq hc
    rcases ih hy with ⟨h₁, h₂⟩ | ⟨k, hk, p, b', h₁, rfl, h₂⟩
    swap
    · exact .inr ⟨k, hk, c + p, b', hd.le_add dc h₁, add_assoc _ _ _, h₂⟩
    have sg := (projection_nonneg_iff good.pos).mp
      (show 0 ≤ N.projection ω' u z by rw [hc]; exact_mod_cast h0)
    have arc : (∃ k, L k ∧ N.tgt k = z) ∨
        N.projection ω u z ≤ c ∧ (F u ≤ f → N.projection N.upper u z ≤ c) := by
      rcases projection_le_coe_iff.mp hc.le with h' | ⟨k, ⟨rfl, rfl, h'⟩ | ⟨ha, ⟨ht, -⟩ | h'⟩⟩
      · exact .inr ⟨projection_le_coe_iff.mpr (.inl h'), fun _ =>
          projection_le_coe_iff.mpr (.inl h')⟩
      · by_cases hk : L k
        · exact .inl ⟨k, hk, rfl⟩
        · refine .inr ⟨projection_le_coe_iff.mpr (.inr ⟨k, .inl ⟨rfl, rfl, (P.le k hk).trans h'⟩⟩),
            fun hu => projection_le_coe_iff.mpr (.inr ⟨k, .inl ⟨rfl, rfl, ?_⟩⟩)⟩
          rwa [← P.eq_upper k hk fun h => hx _ h hu]
      · exact absurd ht (sg.2 k ha).1
      · have h3 := le_sup_left.trans h'
        exact absurd (sg.2 k ha).2 (not_le.mpr (hN.wait_neg u k
          (ne_top_of_le_ne_top WithTop.coe_ne_top h3)))
    rcases arc with ⟨k, hk, rfl⟩ | ⟨g₁, g₂⟩
    · exact .inr ⟨k, hk, c, b, dc, rfl, h₁, h₂⟩
    · refine .inl ⟨?_, fun h₃ h₄ => ?_⟩
      · rw [WithTop.coe_add]
        exact (hF u z).trans (add_le_add g₁ h₁)
      · obtain ⟨v, hv, hvb⟩ := WithTop.le_coe_iff.mp h₁
        have h₅ := (h₃.trans (hF u z)).trans (add_le_add_left g₁ _)
        have h₆ := h₃.trans h₄
        rw [hv] at h₅ h₂
        norm_cast at h₅ h₆
        have h₇ := h₂ (by exact_mod_cast (by grind : b ≤ v)) (by exact_mod_cast (by grind : v ≤ f))
        rw [WithTop.coe_add]
        refine (nonnegDist_le_add hks (z := z)).trans (add_le_add ?_ h₇)
        rw [nonnegPart, ite_eq_left ((projection_nonneg_iff good.upper).mpr sg)]
        exact g₂ h₄

/-- The negative half of a vee-path. -/
private theorem Probe.descend (P : N.Probe ω ω' L x) (hN : N.WellFormed)
    (hF : ∀ u z, F u ≤ N.projection ω u z + F z) {u m : V}
    (h : Walk (N.projection ω') (· < 0) u m a) (hu : N.Below x u) :
    F u ≤ (a : WithTop G) + F m := by
  have good := hN.good P.situation
  induction h with
  | nil => simp
  | @cons u z y c b hc h0 _ ih =>
    have hz : N.Below x z := hu.tail ((projection_neg_iff good.pos hN.lower_pos).mp
      (by rw [hc]; exact_mod_cast h0))
    rw [WithTop.coe_add, add_assoc]
    refine (hF u z).trans (add_le_add ?_ (ih hz))
    exact projection_le_of_neg hc.le h0 good.pos fun k hk => P.ge k (hk ▸ hz)

section Iterate
variable [Fintype V]

omit [IsOrderedAddMonoid G] in
/-- The rounds only lower the bounds. -/
public theorem iterate_worstStep_le (p : V → WithTop G) (n : ℕ) (x : V) :
    (N.worstStep p)^[n] p x ≤ p x := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', worstStep]
    exact (inf_le_left.trans inf_le_left).trans ih

/-- The last round, if the rounds before were enough for the time-points below `x`. -/
private theorem iterate_le_worst_step (D : N.Dists dd) (hN : N.WellFormed) (hks : ∀ v, v ∈ ks)
    (hω : N.IsSituation ω) (hmax : ∀ ω', N.IsSituation ω' → ∀ x, dd ω' x y ≤ dd ω x y) (n : ℕ)
    (x : V) (f : G) (hf : dd ω x y = f) (ih : ∀ z, N.Below x z → ∃ m, n = m + 1 ∧ ∀ g : G,
      dd ω z y = g → (N.worstStep fun z => N.nonnegDist ks z y)^[m]
        (fun z => N.nonnegDist ks z y) z ≤ g) :
    (N.worstStep fun z => N.nonnegDist ks z y)^[n] (fun z => N.nonnegDist ks z y) x ≤ f := by
  have hd := D.ref ω hω
  have hF : ∀ u z, dd ω u y ≤ N.projection ω u z + dd ω z y := fun u z =>
    (hd.tri u y z).trans (add_le_add_left (D.le ω hω u z) _)
  -- The links for which a wait of `x` could be the answer, and those that end in `x`.
  obtain ⟨ω', P⟩ := exists_probe hN hω (fun k => N.tgt k = x ∨
    dd ω (N.tgt k) y ⊔ (N.wait x k + dd ω (N.act k) y) ≤ (f : WithTop G)) x
  have good := hN.good P.situation
  have hd' := D.ref ω' P.situation
  have hC' := D.le ω' P.situation
  have hx : ∀ u, N.Below x u → dd ω u y ≤ (f : WithTop G) → False := by
    intro u h hu
    obtain ⟨a, ha, h'⟩ := h.neg hN hω hd (D.le ω hω)
    obtain ⟨b, hb, hbf⟩ := WithTop.le_coe_iff.mp hu
    have := hd.le_add h' hb.le
    rw [hf] at this
    norm_cast at this
    grind
  obtain ⟨w, hw, hwf⟩ := WithTop.le_coe_iff.mp ((hmax ω' P.situation x).trans_eq hf)
  obtain ⟨z, a, b, ha, hb, hab⟩ := D.vees ω' P.situation x y w hw
  have base := N.iterate_worstStep_le (fun z => N.nonnegDist ks z y) n x
  rcases P.forward hN hks hd' hC' hF (hd.self y) hx (Walk.unflip hb) with
    ⟨h₁, h₂⟩ | ⟨k, hk, p, b', hp, rfl, h₁, h₂⟩
  · dsimp only at h₁ h₂
    cases ha with
    | nil =>
      have hbf : (b : WithTop G) ≤ f := by exact_mod_cast (by grind : b ≤ f)
      exact base.trans ((h₂ (by rwa [hf]) hf.le).trans hbf)
    | @cons _ z₁ _ c a' hc h0 ha =>
      have hneg : N.projection N.lower x z₁ < 0 :=
        (projection_neg_iff good.pos hN.lower_pos).mp (by rw [hc]; exact_mod_cast h0)
      have hz : N.Below x z₁ := .single hneg
      obtain ⟨g, hg, hga⟩ := WithTop.le_coe_iff.mp
        (((P.descend hN hF ha hz).trans (add_le_add_right h₁ _)).trans_eq
          (WithTop.coe_add _ _).symm)
      have hcf : ((c + g : G) : WithTop G) ≤ f := by exact_mod_cast (by grind : c + g ≤ f)
      suffices hlow : N.projection N.lower x z₁ ≤ c by
        obtain ⟨m, rfl, ih'⟩ := ih z₁ hz
        rw [Function.iterate_succ_apply', worstStep]
        refine (inf_le_left.trans inf_le_right).trans
          ((Finset.inf_le (Finset.mem_univ z₁)).trans ?_)
        rw [negPart, ite_eq_left hneg]
        exact (add_le_add hlow (ih' g hg)).trans hcf
      rcases projection_le_coe_iff.mp hc.le with h' | ⟨k, ⟨-, -, h'⟩ | ⟨rfl, h'⟩⟩
      · exact projection_le_coe_iff.mpr (.inl h')
      · exact absurd (good.pos k) (by grind)
      refine projection_le_coe_iff.mpr (.inr ⟨k, .inr ⟨rfl, ?_⟩⟩)
      rcases h' with ⟨ht, h'⟩ | h'
      · exact .inl ⟨ht, by rwa [← P.eq_lower k (.inl ht)]⟩
      · have hk : N.tgt k = x ∨
            dd ω (N.tgt k) y ⊔ (N.wait x k + dd ω (N.act k) y) ≤ (f : WithTop G) := by
          by_contra hk
          refine hk (.inr (sup_le ?_ ?_))
          · have e := le_antisymm (P.ge k hz) (P.le k hk)
            have h₃ := hd.le_add ((D.le ω hω _ _).trans
              (projection_tgt_act k)) hg.le
            refine h₃.trans (le_trans ?_ hcf)
            have := le_sup_right.trans h'
            rw [e] at this
            norm_cast at this ⊢
            grind
          · rw [hg]
            exact (add_le_add_left (le_sup_left.trans h') _).trans hcf
        exact .inr (by rwa [← P.eq_lower k hk])
  · dsimp only at h₁ h₂
    have dxt := hd'.le_add (ha.le hd' hC') hp
    obtain ⟨t, ht, htb⟩ := WithTop.le_coe_iff.mp h₁
    have h₃ := hd'.le_add dxt ((hmax ω' P.situation _).trans_eq ht)
    rw [hw] at h₃
    norm_cast at h₃
    obtain rfl : t = b' := by grind
    rcases hk with rfl | hk
    · rw [ht] at hf h₂
      have hf : t = f := by exact_mod_cast hf
      subst hf
      exact base.trans (h₂ le_rfl le_rfl)
    · obtain ⟨h₄, h₅⟩ := sup_le_iff.mp hk
      obtain ⟨q, g, hq, hg, hqg⟩ := exists_of_add_le h₅
      have hneg : N.projection N.lower x (N.act k) < 0 := by
        refine (projection_wait x k).trans_lt (sup_lt_iff.mpr
          ⟨hN.wait_neg x k (by simp [hq]), ?_⟩)
        have := hN.lower_pos k
        exact_mod_cast (by grind : -N.lower k < 0)
      obtain ⟨m, rfl, ih'⟩ := ih _ (.single hneg)
      rw [Function.iterate_succ_apply', worstStep]
      refine inf_le_right.trans ((Finset.inf_le (Finset.mem_univ k)).trans (sup_le ?_ ?_))
      · exact (h₂ ht.ge h₄).trans (ht.symm.le.trans h₄)
      · rw [hq]
        exact (add_le_add_right (ih' g hg) _).trans (by exact_mod_cast hqg)

/-- **The rounds reach the worst distances.** -/
private theorem iterate_le_worst (D : N.Dists dd) (hN : N.WellFormed) (hks : ∀ v, v ∈ ks)
    (hω : N.IsSituation ω) (hmax : ∀ ω', N.IsSituation ω' → ∀ x, dd ω' x y ≤ dd ω x y) (n : ℕ) :
    ∀ x, {z | N.Below x z}.ncard ≤ n → ∀ f : G, dd ω x y = f →
      (N.worstStep fun z => N.nonnegDist ks z y)^[n] (fun z => N.nonnegDist ks z y) x ≤ f := by
  have hd := D.ref ω hω
  -- Each negative step leads to fewer time-points.
  have fewer : ∀ {x z}, N.Below x z → {v | N.Below z v}.ncard < {v | N.Below x v}.ncard := by
    intro x z h
    refine Set.ncard_lt_ncard ⟨fun v hv => h.trans hv, fun hs => ?_⟩
    obtain ⟨a, ha, h'⟩ := (hs h : N.Below z z).neg hN hω hd (D.le ω hω)
    rw [hd.self] at h'
    exact absurd ha (not_lt.mpr (by exact_mod_cast h'))
  induction n with
  | zero =>
    exact fun x hx f hf => N.iterate_le_worst_step D hN hks hω hmax 0 x f hf fun z hz => by
      have := fewer hz
      omega
  | succ n ih =>
    intro x hx f hf
    refine N.iterate_le_worst_step D hN hks hω hmax (n + 1) x f hf fun z hz => ⟨n, rfl, ?_⟩
    exact ih z (by have := fewer hz; omega)

end Iterate

/-! ### The worst distances -/

/-- A dispatchable network has shortest distances for all durations. They are below every matrix
that all schedules respect. -/
public theorem IsDispatchable.exists_dists [Nontrivial G] (h : N.IsDispatchable) :
    ∃ dd, N.Dists dd ∧ (∀ ω, N.IsSituation ω → ∃ s : V → G, ∀ i j,
      (s j : WithTop G) ≤ s i + dd ω i j) ∧ ∀ ω, N.IsSituation ω → ∀ E : V → V → WithTop G,
        (∀ s : V → G, (∀ i j, (s j : WithTop G) ≤ s i + N.projection ω i j) →
          ∀ i j, (s j : WithTop G) ≤ s i + E i j) → ∀ i j, dd ω i j ≤ E i j := by
  have ref : ∀ ω, ∃ d, N.IsSituation ω → _ := fun ω => by
    by_cases hω : N.IsSituation ω
    · exact (exists_isDistanceMatrix (h ω hω)).imp fun d hd _ => hd
    · exact ⟨fun _ _ => 0, fun h => absurd h hω⟩
  choose dd hdd using ref
  refine ⟨dd, ⟨fun ω hω => (hdd ω hω).1, fun ω hω => (hdd ω hω).2.1,
    fun ω hω => (hdd ω hω).2.2.1⟩, fun ω hω => ?_, fun ω hω => (hdd ω hω).2.2.2⟩
  exact (h ω hω).exists_schedule.imp fun _ =>
    ((hdd ω hω).2.2.1.meets_iff (hdd ω hω).2.1).mp

/-- Bounds from `worstDist` are reached by vee-paths, even if the network is not dispatchable. -/
public theorem vee_of_worstDist_le [Fintype V] (hN : N.WellFormed)
    (hω : N.IsSituation ω) (hd : IsDistanceMatrix d) (hC : ∀ i j, d i j ≤ N.projection ω i j)
    (h : N.worstDist ks x y ≤ (w : WithTop G)) : Vee (N.projection ω) x y w :=
  vee_of_iterate hN hω hd hC ks.length x w h

/-- **The rounds compute the longest that a shortest path can get.** In a dispatchable network
`worstDist` is the strongest bound that all schedules respect, for all durations. -/
public theorem IsDispatchable.worstDist_le_iff [Fintype V] [Nontrivial G] (h : N.IsDispatchable)
    (hN : N.WellFormed) (hks : ∀ v, v ∈ ks) : N.worstDist ks x y ≤ (w : WithTop G) ↔
      ∀ ω, N.IsSituation ω → ∀ s : V → G,
        (∀ i j, (s j : WithTop G) ≤ s i + N.projection ω i j) → s y ≤ s x + w := by
  classical
  obtain ⟨dd, D, hs, hE⟩ := h.exists_dists
  constructor
  · intro hw ω hω s hs
    obtain ⟨z, a, b, ha, hb, hab⟩ :=
      vee_of_iterate hN hω (D.ref ω hω) (D.le ω hω) ks.length x w hw
    have h₁ := (D.ref ω hω).le_add (ha.le (D.ref ω hω) (D.le ω hω))
      ((Walk.unflip hb).le (D.ref ω hω) (D.le ω hω))
    have h₂ := (((D.vees ω hω).meets_iff (D.le ω hω)).mp hs x y).trans (add_le_add_right h₁ _)
    norm_cast at h₂
    exact h₂.trans (add_le_add_right hab _)
  · intro hw
    obtain ⟨ω, hω, hmax⟩ := exists_worst D hN y hs
    have hle := hE ω hω (fun i j => if i = x ∧ j = y then w else ⊤) (fun s hs i j => by
      split_ifs with hij
      · obtain ⟨rfl, rfl⟩ := hij
        exact_mod_cast hw ω hω s hs
      · simp) x y
    simp only [and_self, ite_true] at hle
    obtain ⟨f, hf, hfw⟩ := WithTop.le_coe_iff.mp hle
    refine (iterate_le_worst D hN hks hω hmax ks.length x ?_ f hf).trans (by exact_mod_cast hfw)
    calc {z | N.Below x z}.ncard ≤ Nat.card V := Set.ncard_le_card _
      _ = Fintype.card V := Nat.card_eq_fintype_card
      _ ≤ ks.toFinset.card := by
        rw [show ks.toFinset = Finset.univ from Finset.eq_univ_of_forall (by simpa using hks),
          Finset.card_univ]
      _ ≤ ks.length := ks.toFinset_card_le

end Cslib.Algorithms.TemporalNetworks.ExtendedSTNU
