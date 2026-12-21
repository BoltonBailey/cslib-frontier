/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import CslibFrontier.Logics.Propositional.Resolution.PebblingSpace
public import CslibFrontier.Logics.Propositional.Resolution.Regular.DAG
public import CslibFrontier.Logics.Propositional.Resolution.TreeLike
import CslibFrontier.Foundations.Data.Finset.CardFilter
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import CslibFrontier.Logics.Propositional.Resolution.TreeLikeSpace

/-!
# Tree-like versus regular resolution on XOR-pebbling pyramids

Build the regular refutation in topological order, then compare its linear size with
the tree-like lower bound obtained from clause space in `treeLike_ssubset_regular`.
-/

public section

namespace Cslib.Logic.PL

/-! ### 4. `Tree-Like ⊊ Regular` via XOR-pebbling on pyramids -/

section TreeLikeVsRegular

open Cslib.Pebbling
open Cslib.Logic.PL.CNF.PebblingSpace

variable {V : Type*}

private inductive RawStep (V : Type*) : Type _
  | mem (c : Clause V) : RawStep V
  | resolve (v : V) (left right : ℕ) : RawStep V

private def rawClause [DecidableEq V] (st : List (RawStep V)) (i : ℕ) : Clause V :=
  match st[i]? with
  | some (.mem c) => c
  | some (.resolve v l r) =>
      if l < i ∧ r < i then (rawClause st l).resolvent (rawClause st r) v else []
  | none => []
termination_by i

private theorem rawClause_mem [DecidableEq V] {st : List (RawStep V)} {i : ℕ} {c : Clause V}
    (h : st[i]? = some (.mem c)) : rawClause st i = c := by
  rw [rawClause, h]

private theorem rawClause_resolve [DecidableEq V] {st : List (RawStep V)} {i : ℕ}
    {v : V} {l r : ℕ} (h : st[i]? = some (.resolve v l r)) (hl : l < i) (hr : r < i) :
    rawClause st i = (rawClause st l).resolvent (rawClause st r) v := by
  rw [rawClause, h]
  simp only [hl, hr, and_self, ↓reduceIte]

private def RawStepValid [DecidableEq V] (φ : CNF V) (st : List (RawStep V)) (i : ℕ) : Prop :=
  match st[i]? with
  | some (.mem c) => c ∈ φ
  | some (.resolve v l r) =>
      l < i ∧ r < i ∧ (v, true) ∈ rawClause st l ∧ (v, false) ∈ rawClause st r
  | none => True

private def RawValid [DecidableEq V] (φ : CNF V) (st : List (RawStep V)) : Prop :=
  ∀ i < st.length, RawStepValid φ st i

private inductive RawPath (st : List (RawStep V)) : ℕ → List V → Prop
  | mem {i : ℕ} {c : Clause V} : st[i]? = some (.mem c) → RawPath st i []
  | resolve_left {i : ℕ} {v : V} {l r : ℕ} {vs : List V} :
      st[i]? = some (.resolve v l r) → l < i → RawPath st l vs → RawPath st i (v :: vs)
  | resolve_right {i : ℕ} {v : V} {l r : ℕ} {vs : List V} :
      st[i]? = some (.resolve v l r) → r < i → RawPath st r vs → RawPath st i (v :: vs)

private def RawExtends (st st' : List (RawStep V)) : Prop :=
  ∃ post, st' = st ++ post

private theorem rawExtends_refl (st : List (RawStep V)) : RawExtends st st :=
  ⟨[], by simp⟩

private theorem rawExtends_trans {s₁ s₂ s₃ : List (RawStep V)} :
    RawExtends s₁ s₂ → RawExtends s₂ s₃ → RawExtends s₁ s₃ :=
  fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ => ⟨p₁ ++ p₂, by simp only [hp₁, hp₂, List.append_assoc]⟩

private theorem rawExtends_length {st st' : List (RawStep V)} :
    RawExtends st st' → st.length ≤ st'.length :=
  fun ⟨_, h⟩ => by simp [h]

private theorem rawExtends_getElem? {st st' : List (RawStep V)} :
    RawExtends st st' → ∀ {i : ℕ}, i < st.length → st'[i]? = st[i]? :=
  fun ⟨_, h⟩ _ hi => h ▸ List.getElem?_append_left hi

private theorem rawExtends_rawClause [DecidableEq V] {st st' : List (RawStep V)}
    (h : RawExtends st st') {i : ℕ} (hi : i < st.length) :
    rawClause st' i = rawClause st i :=
  Nat.strongRecOn i (fun i ih hi => by
    have hg := rawExtends_getElem? h hi
    match hs : st[i]? with
    | none => exact absurd (List.getElem?_eq_none_iff.1 hs) (by omega)
    | some (.mem c) => rw [rawClause_mem (hg.trans hs), rawClause_mem hs]
    | some (.resolve v l r) =>
      by_cases hlt : l < i ∧ r < i
      · rw [rawClause_resolve (hg.trans hs) hlt.1 hlt.2, rawClause_resolve hs hlt.1 hlt.2,
          ih l hlt.1 (lt_trans hlt.1 hi), ih r hlt.2 (lt_trans hlt.2 hi)]
      · simp only [rawClause, hg.trans hs, hs, hlt, ↓reduceIte]) hi

private theorem rawStepValid_of_rawExtends [DecidableEq V] {φ : CNF V}
    {st st' : List (RawStep V)} (hext : RawExtends st st') {i : ℕ} (hi : i < st.length)
    (hv : RawStepValid φ st i) : RawStepValid φ st' i := by
  have hg := rawExtends_getElem? hext hi
  match hs : st[i]? with
  | none => simp only [RawStepValid, hg.trans hs]
  | some (.mem _) => simpa only [RawStepValid, hs, hg.trans hs] using hv
  | some (.resolve _ _ _) =>
    simp only [RawStepValid, hs] at hv
    simpa only [RawStepValid, hg.trans hs, rawExtends_rawClause hext (lt_trans hv.1 hi),
      rawExtends_rawClause hext (lt_trans hv.2.1 hi)] using hv

private theorem rawPath_of_getElem?_eq {st₁ st₂ : List (RawStep V)} {m : ℕ}
    (heq : ∀ j < m, st₁[j]? = st₂[j]?) :
    ∀ {i : ℕ}, i < m → ∀ {vs : List V}, RawPath st₁ i vs → RawPath st₂ i vs
  | _, hi, _, .mem hj => .mem ((heq _ hi).symm.trans hj)
  | _, hi, _, .resolve_left hj hl hs =>
    .resolve_left ((heq _ hi).symm.trans hj) hl (rawPath_of_getElem?_eq heq (lt_trans hl hi) hs)
  | _, hi, _, .resolve_right hj hr hs =>
    .resolve_right ((heq _ hi).symm.trans hj) hr (rawPath_of_getElem?_eq heq (lt_trans hr hi) hs)

private theorem rawExtends_rawPath_iff {st st' : List (RawStep V)} (hext : RawExtends st st')
    {i : ℕ} (hi : i < st.length) (vs : List V) : RawPath st' i vs ↔ RawPath st i vs :=
  ⟨rawPath_of_getElem?_eq (fun _ h => rawExtends_getElem? hext h) hi,
   rawPath_of_getElem?_eq (fun _ h => (rawExtends_getElem? hext h).symm) hi⟩

private theorem rawStep_append_at (st : List (RawStep V)) (x : RawStep V) :
    (st ++ [x])[st.length]? = some x := by
  simp

private theorem rawExtends_append_single (st : List (RawStep V)) (x : RawStep V) :
    RawExtends st (st ++ [x]) :=
  ⟨[x], rfl⟩

private theorem rawValid_append_mem [DecidableEq V] {φ : CNF V} {st : List (RawStep V)}
    (hval : RawValid φ st) {c : Clause V} (hc : c ∈ φ) : RawValid φ (st ++ [.mem c]) := fun i hi =>
  (Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hi)).elim
    (fun hi' => rawStepValid_of_rawExtends (rawExtends_append_single st (.mem c)) hi' (hval i hi'))
    (fun heq => by simpa only [heq, RawStepValid, rawStep_append_at] using hc)

private theorem rawPath_append_mem {st : List (RawStep V)} {c : Clause V} {vs : List V} :
    RawPath (st ++ [.mem c]) st.length vs → vs = []
  | .mem _ => rfl
  | .resolve_left h .. | .resolve_right h .. => nomatch (rawStep_append_at st _).symm.trans h

private theorem raw_push_resolve [DecidableEq V] {φ : CNF V} {st : List (RawStep V)}
    (hval : RawValid φ st) {v : V} {l r : ℕ} (hl : l < st.length) (hr : r < st.length)
    (hvl : (v, true) ∈ rawClause st l) (hvr : (v, false) ∈ rawClause st r)
    {Pl Pr : V → Prop}
    (hpl : ∀ vs, RawPath st l vs → vs.Nodup ∧ ∀ x ∈ vs, Pl x)
    (hpr : ∀ vs, RawPath st r vs → vs.Nodup ∧ ∀ x ∈ vs, Pr x)
    (hnl : ¬ Pl v) (hnr : ¬ Pr v) :
    let st' := st ++ [.resolve v l r]
    RawValid φ st' ∧
    rawClause st' st.length = (rawClause st l).resolvent (rawClause st r) v ∧
    ∀ vs, RawPath st' st.length vs → vs.Nodup ∧ ∀ x ∈ vs, x = v ∨ Pl x ∨ Pr x := by
  have hext := rawExtends_append_single st (.resolve v l r)
  refine ⟨fun i hi => (Nat.lt_succ_iff_lt_or_eq.1 (by simpa using hi)).elim
    (fun hilt => rawStepValid_of_rawExtends hext hilt (hval i hilt))
    (fun heq => by simpa only [heq, RawStepValid, rawStep_append_at, rawExtends_rawClause hext hl,
      rawExtends_rawClause hext hr] using ⟨hl, hr, hvl, hvr⟩),
    by rw [rawClause_resolve (rawStep_append_at st _) hl hr, rawExtends_rawClause hext hl,
      rawExtends_rawClause hext hr], fun vs hp => ?_⟩
  have hbr {Q : V → Prop} {vs' : List V} (h : vs'.Nodup ∧ ∀ x ∈ vs', Q x)
      (hn : ¬ Q v) (himp : ∀ x, Q x → Pl x ∨ Pr x) :
      (v :: vs').Nodup ∧ ∀ x ∈ v :: vs', x = v ∨ Pl x ∨ Pr x :=
    ⟨List.nodup_cons.2 ⟨fun hv => hn (h.2 _ hv), h.1⟩, fun x hx =>
      (List.mem_cons.1 hx).elim Or.inl fun hx' => Or.inr (himp x (h.2 x hx'))⟩
  cases hp with
  | mem h => exact nomatch (rawStep_append_at st _).symm.trans h
  | resolve_left h _ hsub =>
    rcases RawStep.resolve.inj (Option.some.inj ((rawStep_append_at st _).symm.trans h)) with
      ⟨rfl, rfl, _⟩
    exact hbr (hpl _ ((rawExtends_rawPath_iff hext hl _).1 hsub)) hnl fun _ => Or.inl
  | resolve_right h _ hsub =>
    rcases RawStep.resolve.inj (Option.some.inj ((rawStep_append_at st _).symm.trans h)) with
      ⟨rfl, _, rfl⟩
    exact hbr (hpr _ ((rawExtends_rawPath_iff hext hr _).1 hsub)) hnr fun _ => Or.inr

private def rawToDAGStep {V : Type*} (st : List (RawStep V)) (i : Fin st.length) :
    DAGStep V i.val :=
  match st[i.val]? with
  | some (.mem c) => .mem c
  | some (.resolve v l r) =>
      if hl : l < i.val ∧ r < i.val then .resolve v ⟨l, hl.1⟩ ⟨r, hl.2⟩ else .mem []
  | none => .mem []

private theorem rawToDAGStep_spec [DecidableEq V] {φ : CNF V} {st : List (RawStep V)}
    (hval : RawValid φ st) (i : Fin st.length) :
    (∃ c, st[i.val]? = some (.mem c) ∧ c ∈ φ ∧ rawToDAGStep st i = .mem c) ∨
    (∃ (v : V) (l r : ℕ) (hl : l < i.val) (hr : r < i.val),
      st[i.val]? = some (.resolve v l r) ∧
      (v, true) ∈ rawClause st l ∧ (v, false) ∈ rawClause st r ∧
      rawToDAGStep st i = .resolve v ⟨l, hl⟩ ⟨r, hr⟩) := by
  have hvi := hval i.val i.isLt
  match hs : st[i.val]? with
  | none => exact absurd (List.getElem?_eq_none_iff.1 hs) (by omega)
  | some (.mem c) =>
    exact Or.inl ⟨c, rfl, by simpa only [RawStepValid, hs] using hvi,
      by simp only [rawToDAGStep, hs]⟩
  | some (.resolve v l r) =>
    simp only [RawStepValid, hs] at hvi
    exact Or.inr ⟨v, l, r, hvi.1, hvi.2.1, rfl, hvi.2.2.1, hvi.2.2.2,
      by simp only [rawToDAGStep, hs, hvi.1, hvi.2.1, and_self, ↓reduceDIte]⟩

private theorem dagClause_rawToDAGStep [DecidableEq V] {φ : CNF V} {st : List (RawStep V)}
    (hval : RawValid φ st) (i : Fin st.length) :
    dagClause (rawToDAGStep st) i = rawClause st i.val := by
  induction i using Fin.strong_induction_on with
  | _ i ih =>
    rcases rawToDAGStep_spec hval i with ⟨c, hs, _, hst⟩ | ⟨v, l, r, hl, hr, hs, _, _, hst⟩
    · rw [dagClause_mem _ hst, rawClause_mem hs]
    · rw [dagClause_resolve _ hst, rawClause_resolve hs hl hr,
        ih ⟨l, lt_trans hl i.isLt⟩ hl, ih ⟨r, lt_trans hr i.isLt⟩ hr]

private theorem toResolutionDAG_of_raw [DecidableEq V] {φ : CNF V}
    {st : List (RawStep V)} (hval : RawValid φ st) {root : ℕ} (hroot_lt : root < st.length)
    (hroot_nil : rawClause st root = []) (hreg : ∀ vs, RawPath st root vs → vs.Nodup) :
    φ.RegularRefutableInSize st.length := by
  let P : CNF.ResolutionDAG φ :=
    ⟨st.length, rawToDAGStep st, fun i =>
      (rawToDAGStep_spec hval i).elim
        (fun ⟨_, _, hc, hst⟩ => by simpa only [DAGStepValid, hst] using hc)
        (fun ⟨_, _, _, _, _, _, h1, h2, hst⟩ => by
          simpa only [DAGStepValid, hst, dagClause_rawToDAGStep hval] using ⟨h1, h2⟩),
      ⟨root, hroot_lt⟩, by rw [dagClause_rawToDAGStep hval, hroot_nil]⟩
  have hpath : ∀ (i : Fin P.size) (vs : List V), P.DAGPath i vs → RawPath st i.val vs :=
    fun i vs hp => by
      induction hp with
      | @mem j _ hm =>
        exact (rawToDAGStep_spec hval j).elim (fun ⟨_, hs, _, _⟩ => .mem hs)
          fun ⟨_, _, _, _, _, _, _, _, he⟩ => nomatch he.symm.trans hm
      | @resolve_left j _ l _ _ hm _ ih =>
        exact (rawToDAGStep_spec hval j).elim (fun ⟨_, _, _, he⟩ => nomatch he.symm.trans hm)
          fun ⟨_, l', _, _, _, hs, _, _, he⟩ => match DAGStep.resolve.inj (he.symm.trans hm) with
            | ⟨rfl, hleq, _⟩ =>
              .resolve_left ((show l' = l.val from congrArg Fin.val hleq) ▸ hs) l.isLt ih
      | @resolve_right j _ _ r _ hm _ ih =>
        exact (rawToDAGStep_spec hval j).elim (fun ⟨_, _, _, he⟩ => nomatch he.symm.trans hm)
          fun ⟨_, _, r', _, _, hs, _, _, he⟩ => match DAGStep.resolve.inj (he.symm.trans hm) with
            | ⟨rfl, _, hreq⟩ =>
              .resolve_right ((show r' = r.val from congrArg Fin.val hreq) ▸ hs) r.isLt ih
  exact ⟨P, fun vs hp => hreg vs (hpath P.root vs hp), le_rfl⟩

private def RawNodePred {V : Type*} (st : List (RawStep (V × Bool))) (i : ℕ)
    (P : V → Prop) : Prop :=
  ∀ vs, RawPath st i vs → vs.Nodup ∧ ∀ l ∈ vs, P l.1

private theorem rawNodePred_of_rawExtends {V : Type*} {st st' : List (RawStep (V × Bool))}
    (hext : RawExtends st st') {i : ℕ} (hi : i < st.length) {P : V → Prop}
    (hp : RawNodePred st i P) : RawNodePred st' i P := fun vs h =>
  hp vs ((rawExtends_rawPath_iff hext hi vs).1 h)

private theorem rawNodePred_mono {V : Type*} {st : List (RawStep (V × Bool))} {i : ℕ}
    {P Q : V → Prop} (hp : RawNodePred st i P) (hm : ∀ w, P w → Q w) : RawNodePred st i Q :=
  fun vs h => ⟨(hp vs h).1, fun l hl => hm l.1 ((hp vs h).2 l hl)⟩

private theorem resolve_xor_pair_raw {V : Type*} [DecidableEq V] {φ : CNF (V × Bool)}
    {st : List (RawStep (V × Bool))} (hval : RawValid φ st) {u : V}
    {tail : Clause (V × Bool)} (hu : ∀ l ∈ tail, l.1.1 ≠ u)
    {i_f i_t i₀ i₁ : ℕ}
    (hif : i_f < st.length) (hit : i_t < st.length) (hi₀ : i₀ < st.length) (hi₁ : i₁ < st.length)
    (hcf : ∀ l, l ∈ rawClause st i_f ↔ l ∈ xorTrueClause u false ++ tail)
    (hct : ∀ l, l ∈ rawClause st i_t ↔ l ∈ xorTrueClause u true ++ tail)
    (hc₀ : ∀ l, l ∈ rawClause st i₀ ↔ l ∈ xorFalseClause u false)
    (hc₁ : ∀ l, l ∈ rawClause st i₁ ↔ l ∈ xorFalseClause u true)
    {Qf Qt Q₀ Q₁ : V → Prop}
    (hqf : RawNodePred st i_f Qf) (hqt : RawNodePred st i_t Qt)
    (hq₀ : RawNodePred st i₀ Q₀) (hq₁ : RawNodePred st i₁ Q₁)
    (hnf : ¬ Qf u) (hnt : ¬ Qt u) (hn₀ : ¬ Q₀ u) (hn₁ : ¬ Q₁ u) :
    ∃ st' i₃,
      RawExtends st st' ∧
      st'.length = st.length + 3 ∧
      i₃ < st'.length ∧
      RawValid φ st' ∧
      (∀ l, l ∈ rawClause st' i₃ ↔ l ∈ tail) ∧
      RawNodePred st' i₃ (fun w => w = u ∨ Qf w ∨ Qt w ∨ Q₀ w ∨ Q₁ w) := by
  let st₁ := st ++ [.resolve (u, false) i_f i₁]
  have hext₁ : RawExtends st st₁ := rawExtends_append_single st _
  have hr₁_lt : st.length < st₁.length := by simp [st₁]
  obtain ⟨hval₁, hcl₁, hr₁_path⟩ := raw_push_resolve (v := (u, false)) hval hif hi₁
    ((hcf _).2 (by simp [xorTrueClause])) ((hc₁ _).2 (by simp [xorFalseClause]))
    (Pl := fun p => Qf p.1) (Pr := fun p => Q₁ p.1) hqf hq₁ hnf hn₁
  have hr₁_cl : ∀ l, l ∈ rawClause st₁ st.length ↔ l = ((u, true), false) ∨ l ∈ tail := fun l => by
    simp only [st₁, hcl₁, Clause.mem_resolvent, hcf, hc₁, xorTrueClause, xorFalseClause,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    grind
  let st₂ := st₁ ++ [.resolve (u, false) i₀ i_t]
  have hext₁₂ : RawExtends st₁ st₂ := rawExtends_append_single st₁ _
  have hr₂_lt : st₁.length < st₂.length := by simp [st₂]
  obtain ⟨hval₂, hcl₂, hr₂_path⟩ := raw_push_resolve (v := (u, false)) hval₁ (lt_trans hi₀ hr₁_lt)
    (lt_trans hit hr₁_lt) (rawExtends_rawClause hext₁ hi₀ ▸ (hc₀ _).2 (by simp [xorFalseClause]))
    (rawExtends_rawClause hext₁ hit ▸ (hct _).2 (by simp [xorTrueClause]))
    (Pl := fun p => Q₀ p.1) (Pr := fun p => Qt p.1)
    (rawNodePred_of_rawExtends hext₁ hi₀ hq₀) (rawNodePred_of_rawExtends hext₁ hit hqt) hn₀ hnt
  have hr₂_cl : ∀ l, l ∈ rawClause st₂ st₁.length ↔ l = ((u, true), true) ∨ l ∈ tail := fun l => by
    rw [show rawClause st₂ st₁.length =
      (rawClause st₁ i₀).resolvent (rawClause st₁ i_t) (u, false) from hcl₂]
    simp only [Clause.mem_resolvent, rawExtends_rawClause hext₁ hi₀, rawExtends_rawClause hext₁ hit,
      hc₀, hct, xorTrueClause, xorFalseClause, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false]
    grind
  let st₃ := st₂ ++ [.resolve (u, true) st₁.length st.length]
  obtain ⟨hval₃, hcl₃, hr₃_path⟩ := raw_push_resolve (v := (u, true)) hval₂ hr₂_lt
    (lt_trans hr₁_lt hr₂_lt)
    ((hr₂_cl _).2 (Or.inl rfl)) (rawExtends_rawClause hext₁₂ hr₁_lt ▸ (hr₁_cl _).2 (Or.inl rfl))
    hr₂_path (fun vs hp => hr₁_path vs ((rawExtends_rawPath_iff hext₁₂ hr₁_lt vs).1 hp))
    (by grind) (by grind)
  refine ⟨st₃, st₂.length,
    rawExtends_trans (rawExtends_trans hext₁ hext₁₂) (rawExtends_append_single st₂ _),
    by simp [st₃, st₂, st₁], by simp [st₃], hval₃, fun l => by
      rw [show rawClause st₃ st₂.length =
          (rawClause st₂ st₁.length).resolvent (rawClause st₂ st.length) (u, true) from hcl₃]
      simp only [Clause.mem_resolvent, hr₂_cl, rawExtends_rawClause hext₁₂ hr₁_lt, hr₁_cl]
      grind [hu l],
    fun vs hp => ⟨(hr₃_path vs hp).1, fun l hl => by grind [(hr₃_path vs hp).2 l hl]⟩⟩

private def HasXorFalsePair {h : ℕ}
    (st : List (RawStep (PyramidVertex h × Bool))) (v : PyramidVertex h) : Prop :=
  ∃ i₀ i₁, i₀ < st.length ∧ i₁ < st.length ∧
    (∀ l, l ∈ rawClause st i₀ ↔ l ∈ xorFalseClause v false) ∧
    (∀ l, l ∈ rawClause st i₁ ↔ l ∈ xorFalseClause v true) ∧
    RawNodePred st i₀ (fun w => w.level < v.level) ∧
    RawNodePred st i₁ (fun w => w.level < v.level)

private theorem HasXorFalsePair.of_rawExtends {h : ℕ}
    {st st' : List (RawStep (PyramidVertex h × Bool))} {v : PyramidVertex h}
    (hext : RawExtends st st') (hp : HasXorFalsePair st v) : HasXorFalsePair st' v := by
  obtain ⟨i₀, i₁, hi₀, hi₁, hc₀, hc₁, hp₀, hp₁⟩ := hp
  exact ⟨i₀, i₁, lt_of_lt_of_le hi₀ (rawExtends_length hext),
    lt_of_lt_of_le hi₁ (rawExtends_length hext),
    fun l => rawExtends_rawClause hext hi₀ ▸ hc₀ l,
    fun l => rawExtends_rawClause hext hi₁ ▸ hc₁ l,
    rawNodePred_of_rawExtends hext hi₀ hp₀, rawNodePred_of_rawExtends hext hi₁ hp₁⟩

private theorem peel_xorFan_raw {h : ℕ} (lvl : ℕ)
    (us : List (PyramidVertex h)) (tail : Clause (PyramidVertex h × Bool))
    {st : List (RawStep (PyramidVertex h × Bool))}
    (hval : RawValid (xorPebbling (pyramid h) (PyramidVertex.top h)) st)
    (hus_nd : us.Nodup) (hus_lvl : ∀ u ∈ us, u.level = lvl)
    (htail : ∀ u ∈ us, ∀ l ∈ tail, l.1.1 ≠ u)
    (hfan : ∀ c ∈ xorFan us tail, c ∈ xorPebbling (pyramid h) (PyramidVertex.top h))
    (hdone : ∀ u ∈ us, HasXorFalsePair st u) :
    ∃ st' i_out,
      RawExtends st st' ∧
      st'.length ≤ st.length + (4 * 2 ^ us.length - 3) ∧
      i_out < st'.length ∧
      RawValid (xorPebbling (pyramid h) (PyramidVertex.top h)) st' ∧
      (∀ l, l ∈ rawClause st' i_out ↔ l ∈ tail) ∧
      RawNodePred st' i_out (fun w => w ∈ us ∨ w.level < lvl) := by
  induction us generalizing tail st with
  | nil =>
    exact ⟨st ++ [.mem tail], st.length, rawExtends_append_single st _, by simp, by simp,
      rawValid_append_mem hval (hfan tail List.mem_cons_self),
      fun _ => by rw [rawClause_mem (rawStep_append_at st _)],
      fun _ hp => rawPath_append_mem hp ▸ ⟨List.nodup_nil, fun _ hl => nomatch hl⟩⟩
  | cons u us ih =>
    rw [List.nodup_cons] at hus_nd
    have htail_b (b : Bool) (w : PyramidVertex h) (hw : w ∈ us) l
        (hl : l ∈ xorTrueClause u b ++ tail) : l.1.1 ≠ w := by
      simp only [xorTrueClause, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
      grind [htail w (.tail u hw) l]
    obtain ⟨st₁, i_f, hext₁, hlen₁, hif, hval₁, hcf, hpf⟩ :=
      ih (xorTrueClause u false ++ tail) hval hus_nd.2 (fun w hw => hus_lvl w (.tail u hw))
        (htail_b false) (fun c hc => hfan c (List.mem_append_left _ hc))
        (fun w hw => hdone w (.tail u hw))
    obtain ⟨st₂, i_t, hext₁₂, hlen₂, hit, hval₂, hct, hpt⟩ :=
      ih (xorTrueClause u true ++ tail) hval₁ hus_nd.2 (fun w hw => hus_lvl w (.tail u hw))
        (htail_b true) (fun c hc => hfan c (List.mem_append_right _ hc))
        (fun w hw => (hdone w (.tail u hw)).of_rawExtends hext₁)
    have hext₀₂ := rawExtends_trans hext₁ hext₁₂
    obtain ⟨i₀, i₁, hi₀₂, hi₁₂, hc₀₂, hc₁₂, hp₀₂, hp₁₂⟩ :=
      (hdone u List.mem_cons_self).of_rawExtends hext₀₂
    have hu_nQ : ¬ (u ∈ us ∨ u.level < lvl) := by grind [hus_lvl u List.mem_cons_self]
    obtain ⟨st₃, i₃, hext₂₃, hlen₃, hi₃, hval₃, hcl₃, hp₃⟩ :=
      resolve_xor_pair_raw hval₂ (htail u List.mem_cons_self)
        (lt_of_lt_of_le hif (rawExtends_length hext₁₂)) hit hi₀₂ hi₁₂
        (fun l => rawExtends_rawClause hext₁₂ hif ▸ hcf l) hct hc₀₂ hc₁₂
        (rawNodePred_of_rawExtends hext₁₂ hif hpf) hpt hp₀₂ hp₁₂
        hu_nQ hu_nQ (Nat.lt_irrefl _) (Nat.lt_irrefl _)
    have hpow : 1 ≤ 2 ^ us.length := Nat.one_le_two_pow
    exact ⟨st₃, i₃, rawExtends_trans hext₀₂ hext₂₃,
      by simp only [List.length_cons, Nat.pow_succ]; omega, hi₃, hval₃, hcl₃,
      rawNodePred_mono hp₃ fun w hw => by grind⟩

private theorem build_level_raw {h : ℕ} (k : ℕ)
    {st₀ : List (RawStep (PyramidVertex h × Bool))}
    (hval₀ : RawValid (xorPebbling (pyramid h) (PyramidVertex.top h)) st₀)
    (hdone₀ : ∀ v : PyramidVertex h, v.level < k → HasXorFalsePair st₀ v)
    (xs : List (PyramidVertex h)) (hnd : xs.Nodup) (hlvl : ∀ v ∈ xs, v.level = k) :
    ∃ st : List (RawStep (PyramidVertex h × Bool)),
      RawExtends st₀ st ∧
      RawValid (xorPebbling (pyramid h) (PyramidVertex.top h)) st ∧
      st.length ≤ st₀.length + 26 * xs.length ∧
      (∀ v : PyramidVertex h, v.level < k ∨ v ∈ xs → HasXorFalsePair st v) := by
  induction xs with
  | nil =>
    exact ⟨st₀, rawExtends_refl st₀, hval₀, by simp, fun v hv => hv.elim (hdone₀ v) (nomatch ·)⟩
  | cons v xs ih =>
    obtain ⟨st₁, hext₁, hval₁, hlen₁, hdone₁⟩ :=
      ih (List.nodup_cons.1 hnd).2 fun w hw => hlvl w (.tail v hw)
    have hv_lvl : v.level = k := hlvl v List.mem_cons_self
    let us := (Finset.univ.filter fun u => (pyramid h).Adj u v).toList
    have hus_lvl : ∀ u ∈ us, u.level + 1 = k := fun u hu => by
      grind [(pyramid_adj.1 (Finset.mem_filter.1 (Finset.mem_toList.1 hu)).2).1]
    have hdone_us : ∀ u ∈ us, HasXorFalsePair st₁ u := fun u hu =>
      hdone₁ u (Or.inl (hus_lvl u hu ▸ Nat.lt_succ_self _))
    have htail_u (b : Bool) (u : PyramidVertex h) (hu : u ∈ us)
        (l : Literal (PyramidVertex h × Bool)) (hl : l ∈ xorFalseClause v b) : l.1.1 ≠ u := by
      simp only [xorFalseClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      grind [hus_lvl u hu]
    obtain ⟨st₂, i₀v, hext₁₂, hlen₂, hi₀v, hval₂, hc₀v, hp₀v⟩ :=
      peel_xorFan_raw (k - 1) us (xorFalseClause v false) hval₁ (Finset.nodup_toList _)
        (fun u hu => Nat.eq_sub_of_add_eq (hus_lvl u hu)) (htail_u false)
        (fun _ hc => mem_xorPebbling_of_mem_xorFan _ _ v false hc) hdone_us
    obtain ⟨st₃, i₁v, hext₂₃, hlen₃, hi₁v, hval₃, hc₁v, hp₁v⟩ :=
      peel_xorFan_raw (k - 1) us (xorFalseClause v true) hval₂ (Finset.nodup_toList _)
        (fun u hu => Nat.eq_sub_of_add_eq (hus_lvl u hu)) (htail_u true)
        (fun _ hc => mem_xorPebbling_of_mem_xorFan _ _ v true hc)
        fun u hu => (hdone_us u hu).of_rawExtends hext₁₂
    have hpow_le : 2 ^ us.length ≤ 2 ^ 2 := Nat.pow_le_pow_right (n := 2) (by decide)
      (by simpa only [us, Finset.length_toList] using pyramid_inDeg_le_two h v)
    have hext₁₃ := rawExtends_trans hext₁₂ hext₂₃
    exact ⟨st₃, rawExtends_trans hext₁ hext₁₃, hval₃, by simp only [List.length_cons]; omega,
      fun w hw => if hv : w = v then hv ▸
        have hlt_w : ∀ z, (z ∈ us ∨ z.level < k - 1) → z.level < v.level := fun z hz =>
          hz.elim (fun hzu => (hv_lvl.symm ▸ hus_lvl z hzu) ▸ Nat.lt_succ_self _) fun _ => by omega
        ⟨i₀v, i₁v, lt_of_lt_of_le hi₀v (rawExtends_length hext₂₃), hi₁v,
          fun l => rawExtends_rawClause hext₂₃ hi₀v ▸ hc₀v l, hc₁v,
          rawNodePred_mono (rawNodePred_of_rawExtends hext₂₃ hi₀v hp₀v) hlt_w,
          rawNodePred_mono hp₁v hlt_w⟩
      else (hdone₁ w (hw.imp id fun h => (List.mem_cons.1 h).resolve_left hv)).of_rawExtends hext₁₃⟩

private theorem build_vertices_raw {h : ℕ} (k : ℕ) :
    ∃ st : List (RawStep (PyramidVertex h × Bool)),
      RawValid (xorPebbling (pyramid h) (PyramidVertex.top h)) st ∧
      st.length ≤ 26 * (Finset.univ.filter fun v : PyramidVertex h => v.level < k).card ∧
      ∀ v : PyramidVertex h, v.level < k → HasXorFalsePair st v := by
  induction k with
  | zero => exact ⟨[], fun _ hi => by simp at hi, by simp, fun _ hv => by omega⟩
  | succ k ih =>
    obtain ⟨st₀, hval₀, hlen₀, hdone₀⟩ := ih
    let levelVerts := (Finset.univ.filter fun v : PyramidVertex h => v.level = k).toList
    obtain ⟨st', _, hval', hlen', hdone'⟩ := build_level_raw k hval₀ hdone₀ levelVerts
      (Finset.nodup_toList _) fun v hv => (Finset.mem_filter.1 (Finset.mem_toList.1 hv)).2
    have hcard_eq : (Finset.univ.filter fun v : PyramidVertex h => v.level < k + 1).card =
        (Finset.univ.filter fun v : PyramidVertex h => v.level < k).card + levelVerts.length := by
      rw [Finset.length_toList]
      exact Finset.card_filter_eq_add _ (fun _ _ => by omega) (fun _ _ _ => by omega)
    exact ⟨st', hval', by omega, fun v hv => hdone' v <|
      (Nat.lt_succ_iff_lt_or_eq.1 hv).imp id fun heq =>
        Finset.mem_toList.2 (Finset.mem_filter.2 ⟨Finset.mem_univ v, heq⟩)⟩

/-- **Regular Resolution upper bound on XOR-pebbling pyramids**: for every height `h`,
`xorPebbling (pyramid h) (.top h)` has a **Regular** Resolution refutation of linear size at most
`13 * (h + 1) * (h + 2) + 5` (`= 13 * N + 5`, matching `refutableInSize_xorPebbling_pyramid`). -/
theorem regularRefutableInSize_xorPebbling_pyramid (h : ℕ) :
    (xorPebbling (pyramid h) (PyramidVertex.top h)).RegularRefutableInSize
      (13 * (h + 1) * (h + 2) + 5) := by
  let t := PyramidVertex.top h
  obtain ⟨st₀, hval₀, hlen₀, hdone₀⟩ := build_vertices_raw (h := h) (h + 1)
  have hfan : ∀ c ∈ xorFan [t] [], c ∈ xorPebbling (pyramid h) t := fun c hc => by
    rcases (show c = xorTrueClause t false ∨ c = xorTrueClause t true by
      simpa [xorFan] using hc) with rfl | rfl <;>
      exact xorTrueClause_mem_xorPebbling (pyramid h) t _
  obtain ⟨st₃, i₃, _, hlen₃, hi₃, hval₃, hcl₃, hp₃⟩ :=
    peel_xorFan_raw h [t] [] hval₀ (List.nodup_singleton t)
      (fun u hu => List.mem_singleton.1 hu ▸ rfl) (fun _ _ _ hl => nomatch hl) hfan
      (fun u hu => List.mem_singleton.1 hu ▸ hdone₀ t (by simp [t, PyramidVertex.top]))
  have hcard : (Finset.univ.filter fun v : PyramidVertex h => v.level < h + 1).card ≤
      (h + 1) * (h + 2) / 2 := (Finset.card_le_univ _).trans_eq (PyramidVertex.card h)
  exact (toResolutionDAG_of_raw hval₃ hi₃
    (List.eq_nil_iff_forall_not_mem.2 fun l hl => nomatch (hcl₃ l).1 hl)
    fun vs hp => (hp₃ vs hp).1).mono (by
      simp only [List.length_singleton, mul_assoc] at hlen₃ ⊢
      omega)

/-- **Exponential Tree-Like Resolution lower bound on XOR-pebbling pyramids**: every tree-like
Resolution refutation `d` of `xorPebbling (pyramid h) (.top h)` has size satisfying
`2 ^ ((h - 5) / 4) ≤ d.size + 1`. -/
theorem two_pow_le_size_add_one_xorPebbling_pyramid {h : ℕ}
    (d : (xorPebbling (pyramid h) (PyramidVertex.top h)).Derivation []) :
    2 ^ ((h - 5) / 4) ≤ d.size + 1 :=
  if hh : h < 5 then by simp only [show (h - 5) / 4 = 0 by omega, pow_zero]; omega
  else CNF.Derivation.two_pow_le_size_add_one d fun hsp => by
    have := le_clauseSpace_xorPebbling_pyramid (by omega) hsp
    omega

/-- **`Tree-Like ⊊ Regular`** (originally [Urquhart1995]): established here via the XOR-pebbling
pyramid family (`xorPebbling (pyramid h) (.top h)`), combining the Ben-Sasson–Nordström / Klawe
linear Regular upper bound and pyramid clause-space lower bound ([Nordstrom2013];
[Nordstrom2015Survey]; [BussNordstrom2021]; [Klawe1985]; `PebblingSpace.lean`) with Esteban–Torán's
tree-size lower bound ([EstebanToran2001]; [Toran2004]; `TreeLikeSpace.lean`), so linear Regular
refutations contrast with superpolynomial (quantitatively `2 ^ ((h - 5) / 4)`) tree-like bounds. -/
theorem treeLike_ssubset_regular :
    (∀ h, (xorPebbling (pyramid h) (PyramidVertex.top h)).RegularRefutableInSize
        (13 * Fintype.card (PyramidVertex h × Bool) + 5)) ∧
    PolynomiallyBounded (fun n => 13 * n + 5) ∧
    ∀ {p : ℕ → ℕ}, PolynomiallyBounded p →
      ∀ᶠ h in Filter.atTop,
        ∀ d : (xorPebbling (pyramid h) (PyramidVertex.top h)).Derivation [],
          p (Fintype.card (PyramidVertex h × Bool)) < d.size := by
  have hcard (h : ℕ) : Fintype.card (PyramidVertex h × Bool) = (h + 1) * (h + 2) := by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self (h + 1)
    simp only [Fintype.card_prod, Fintype.card_bool, PyramidVertex.card, hk]; omega
  refine ⟨fun h => (hcard h).symm ▸
      (mul_assoc 13 (h + 1) (h + 2) ▸ regularRefutableInSize_xorPebbling_pyramid h),
    by fun_prop, fun {p} hp => ?_⟩
  obtain ⟨c, d, hpb⟩ := polynomiallyBounded_iff_le.1 hp
  have hdom : PolynomiallyBounded fun m => c * ((4 * m + 10) ^ 2 + 1) ^ d + 2 := by fun_prop
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 hdom.eventually_lt_two_pow
  refine Filter.eventually_atTop.2 ⟨4 * M + 5, fun h hh tr => ?_⟩
  let m := (h - 5) / 4
  have hle_var : (h + 1) * (h + 2) ≤ (4 * m + 10) ^ 2 :=
    (sq (4 * m + 10)).symm ▸ Nat.mul_le_mul (by omega) (by omega)
  have hp_le : p (Fintype.card (PyramidVertex h × Bool)) + 2 ≤ 2 ^ m :=
    (Nat.add_le_add_right ((hpb _).trans (Nat.mul_le_mul_left c
      (Nat.pow_le_pow_left (Nat.add_le_add_right (hcard h ▸ hle_var) 1) d))) 2).trans
      (hM m (by omega)).le
  have hlb : 2 ^ m ≤ tr.size + 1 := two_pow_le_size_add_one_xorPebbling_pyramid tr
  omega

end TreeLikeVsRegular

end Cslib.Logic.PL
