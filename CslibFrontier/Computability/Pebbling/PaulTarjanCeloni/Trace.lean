/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Pebbling.Basic
public import CslibFrontier.Computability.Pebbling.PaulTarjanCeloni.FanIn
public import CslibFrontier.Computability.Pebbling.PaulTarjanCeloni.Superconcentrator
public import CslibFrontier.Init
import CslibFrontier.Tactic.FinsetCard

/-!
# Black-pebbling traces, placement sets, and interval-counting machinery

Indexed trace wrapper `PebblingTrace` over `Cslib.Pebbling.BlackStep` runs, together with the
interval placement-counting lemmas needed for the Paul–Tarjan–Celoni recursion:

* `PebblingTrace`, `PebblingTrace.ofMTr`, `PebblingTrace.step_place`, and `PebblingTrace.restrict`:
  indexed trace representation and restriction along an injective subgraph embedding.
* `IsPlaced`, `placedSet`, `mem_cfg_or_isPlaced_le`, `avoidingPath_isPlaced`, `sc_isPlaced_lower`,
  `placedSet_pred_of_placed`, `expander_fanIn_placed`, and `placedSet_pred_ge_of_first_drop`:
  backward placement propagation and first-drop placement bounds.
-/

public section

namespace Cslib.Pebbling.PaulTarjanCeloni

/-- Indexed black-pebbling trace of length `len`, allowing stutter (`none`) moves for clean
restriction to embedded subgraphs. -/
structure PebblingTrace {V : Type*} [DecidableEq V] (G : Digraph V) where
  /-- Number of steps. -/
  len : ℕ
  /-- Pebble configuration at time `t`. -/
  cfg : ℕ → Finset V
  /-- Move taken at step `t` (`none` for a stutter step). -/
  move : ℕ → Option (Move V)
  /-- Step validity for every `t < len`. -/
  step_spec : ∀ t < len, match move t with
    | none => cfg (t + 1) = cfg t
    | some m => BlackStep G (cfg t) m (cfg (t + 1))

/-- Convert a budgeted `blackPebbleGame` multi-step run into an indexed `PebblingTrace`. -/
theorem PebblingTrace.ofMTr {V : Type*} [DecidableEq V]
    {G : Digraph V} {s : ℕ} {c0 c_end : Finset V} {ms : List (Move V)}
    (hc0 : c0.card ≤ s) (h : (blackPebbleGame G s).MTr c0 ms c_end) :
    ∃ tr : PebblingTrace G, tr.len = ms.length ∧ tr.cfg 0 = c0 ∧ tr.cfg tr.len = c_end ∧
      ∀ t ≤ tr.len, (tr.cfg t).card ≤ s := by
  induction h with
  | @refl c =>
    exact ⟨⟨0, fun _ => c, fun _ => none, fun _ h0 => absurd h0 (by omega)⟩,
      rfl, rfl, rfl, fun _ _ => hc0⟩
  | @stepL c1 m c2 ms' c3 htr _ ih =>
    obtain ⟨hstep, hc2⟩ := htr
    obtain ⟨tr, hlen, h0, hend, hcard⟩ := ih hc2
    exact ⟨⟨tr.len + 1,
      fun | 0 => c1 | t + 1 => tr.cfg t,
      fun | 0 => some m | t + 1 => tr.move t,
      fun | 0, _ => by simpa only [h0] using hstep
          | t + 1, ht => tr.step_spec t (Nat.lt_of_succ_lt_succ ht)⟩,
      by simp [hlen], rfl, hend,
      fun | 0, _ => hc0
          | t + 1, ht => hcard t (Nat.le_of_succ_le_succ ht)⟩

/-- Unpack a `place v` move at step `t < tr.len`. -/
theorem PebblingTrace.step_place {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {t : ℕ} {v : V} (ht : t < tr.len) (hm : tr.move t = some (.place v)) :
    (∀ u, G.Adj u v → u ∈ tr.cfg t) ∧ tr.cfg (t + 1) = insert v (tr.cfg t) := by
  have hs := tr.step_spec t ht
  rw [hm] at hs
  generalize hc : tr.cfg (t + 1) = c' at hs
  cases hs with
  | place hpre => exact ⟨hpre, rfl⟩

private theorem PebblingTrace.mem_cfg_succ_cases {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {t : ℕ} (ht : t < tr.len) {v : V} (hv : v ∈ tr.cfg (t + 1)) :
    v ∈ tr.cfg t ∨ tr.move t = some (.place v) := by
  have hs := tr.step_spec t ht
  cases hm : tr.move t with
  | none =>
    rw [hm] at hs
    exact Or.inl (hs ▸ hv)
  | some mv =>
    rw [hm] at hs
    generalize hc : tr.cfg (t + 1) = c' at hv hs
    cases hs with
    | place => exact (Finset.mem_insert.1 hv).elim (fun h => Or.inr (h ▸ rfl)) Or.inl
    | remove => exact Or.inl (Finset.mem_erase.1 hv).2

/-- `IsPlaced tr a b v` holds when trace `tr` places a pebble on `v` at some step `t ∈ [a, b)`. -/
@[expose] def IsPlaced {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a b : ℕ) (v : V) : Prop :=
  ∃ t, a ≤ t ∧ t < b ∧ tr.move t = some (.place v)

private theorem isPlaced_mono {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a' a b b' : ℕ} {v : V}
    (ha : a' ≤ a) (hb : b ≤ b') (hv : IsPlaced tr a b v) : IsPlaced tr a' b' v :=
  let ⟨t, ht1, ht2, hm⟩ := hv
  ⟨t, by omega, by omega, hm⟩

/-- The set of indices `i : Fin L` whose vertex `f i` is placed during the interval `[a, b)`. -/
noncomputable def placedSet {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a b : ℕ) {L : ℕ} (f : Fin L → V) : Finset (Fin L) :=
  open Classical in Finset.univ.filter fun i : Fin L => IsPlaced tr a b (f i)

/-- Membership characterization for `placedSet`. -/
theorem mem_placedSet {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a b : ℕ) {L : ℕ} (f : Fin L → V) (i : Fin L) :
    i ∈ placedSet tr a b f ↔ IsPlaced tr a b (f i) := by
  classical simp [placedSet]

/-- An empty time interval `[a, a)` places no vertices. -/
theorem placedSet_self {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a : ℕ) {L : ℕ} (f : Fin L → V) :
    placedSet tr a a f = ∅ := by
  ext i
  simp only [mem_placedSet, Finset.notMem_empty, iff_false]
  rintro ⟨t, ht1, ht2, _⟩
  omega

/-- Monotonicity of `placedSet` cardinality under interval enlargement. -/
theorem placedSet_card_mono {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a' a b b' : ℕ} {L : ℕ} (f : Fin L → V)
    (ha : a' ≤ a) (hb : b ≤ b') :
    (placedSet tr a b f).card ≤ (placedSet tr a' b' f).card :=
  Finset.card_le_card fun i hi => by
    simp only [mem_placedSet] at hi ⊢
    exact isPlaced_mono tr ha hb hi

/-- Subadditivity of `placedSet` cardinality when splitting `[a, b)` at `m`. -/
theorem placedSet_card_split {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) (a m b : ℕ) {L : ℕ} (f : Fin L → V) :
    (placedSet tr a b f).card ≤ (placedSet tr a m f).card + (placedSet tr m b f).card := by
  have hsub : placedSet tr a b f ⊆ placedSet tr a m f ∪ placedSet tr m b f := fun i hi => by
    obtain ⟨t, ht1, ht2, hm⟩ := (mem_placedSet tr a b f i).1 hi
    simp only [Finset.mem_union, mem_placedSet]
    by_cases htm : t < m
    · exact Or.inl ⟨t, ht1, htm, hm⟩
    · exact Or.inr ⟨t, by omega, ht2, hm⟩
  finset_card

/-- Reindexing `f : Fin m₁ → V` along `Fin.cast` preserves `(placedSet tr a b f).card`. -/
theorem placedSet_card_cast {V : Type*} [DecidableEq V] {m₁ m₂ : ℕ} {G : Digraph V}
    (h : m₁ = m₂) (tr : PebblingTrace G) (a b : ℕ) (f : Fin m₁ → V) :
    (placedSet tr a b fun i : Fin m₂ => f (Fin.cast h.symm i)).card =
      (placedSet tr a b f).card :=
  Finset.card_bij (fun i _ => Fin.cast h.symm i)
    (fun i hi => by simpa only [mem_placedSet] using hi)
    (fun _ _ _ _ heq => Fin.ext (congrArg (Fin.val : Fin m₁ → ℕ) heq))
    (fun j hj => ⟨Fin.cast h j, by
      rw [mem_placedSet, show Fin.cast h.symm (Fin.cast h j) = j from Fin.ext rfl]
      exact (mem_placedSet tr a b f j).1 hj, Fin.ext rfl⟩)

private theorem mem_cfg_or_isPlaced {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {v : V} :
    ∀ k a, a + k ≤ tr.len → v ∈ tr.cfg (a + k) → v ∈ tr.cfg a ∨ IsPlaced tr a (a + k) v
  | 0, _, _, hv => Or.inl hv
  | k + 1, a, hlen, hv => by
    rw [show a + (k + 1) = a + k + 1 by omega] at hv ⊢
    rcases tr.mem_cfg_succ_cases (by omega) hv with hv_prev | hmv
    · exact (mem_cfg_or_isPlaced tr k a (by omega) hv_prev).imp_right
        (isPlaced_mono tr le_rfl (by omega))
    · exact Or.inr ⟨a + k, by omega, by omega, hmv⟩

/-- Any vertex pebbled at time `b ≥ a` was either already pebbled at time `a` or placed during
`[a, b)`. -/
theorem mem_cfg_or_isPlaced_le {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {v : V} {a b : ℕ}
    (hab : a ≤ b) (hblen : b ≤ tr.len) (hv : v ∈ tr.cfg b) :
    v ∈ tr.cfg a ∨ IsPlaced tr a b v := by
  have hb : b = a + (b - a) := by omega
  rw [hb] at hv ⊢
  exact mem_cfg_or_isPlaced tr (b - a) a (by omega) hv

private theorem PebblingTrace.pred_mem_or_isPlaced {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a b : ℕ} (hblen : b ≤ tr.len) {u v : V}
    (huv : G.Adj u v) (hv : IsPlaced tr a b v) :
    u ∈ tr.cfg a ∨ IsPlaced tr a b u := by
  obtain ⟨t, ht1, ht2, hmv⟩ := hv
  exact (mem_cfg_or_isPlaced_le tr ht1 (by omega)
    ((tr.step_place (by omega) hmv).1 u huv)).imp_right (isPlaced_mono tr le_rfl (by omega))

/-- At the first strict drop `t0 > a` below `K` pebbles, if `M ≥ 2` injective vertices are placed
during `[a, t0)`, then `a + 1 < t0` and all `M` placements already occurred in `[a, t0 - 1)`. -/
theorem placedSet_pred_ge_of_first_drop {V : Type*} [DecidableEq V]
    {G : Digraph V} (tr : PebblingTrace G) {a t0 K M L : ℕ} (f : Fin L → V)
    (hf : Function.Injective f) (ht0a : a + 1 ≤ t0) (ht0len : t0 ≤ tr.len)
    (ht0c : (tr.cfg t0).card < K) (ht0ge : ∀ t, a + 1 ≤ t → t < t0 → K ≤ (tr.cfg t).card)
    (hM : 2 ≤ M) (hpl : M ≤ (placedSet tr a t0 f).card) :
    a + 1 < t0 ∧ M ≤ (placedSet tr a (t0 - 1) f).card := by
  have hgt : a + 1 < t0 := by
    by_contra hle
    have heq : t0 = a + 1 := by omega
    have hc1 : (placedSet tr a (a + 1) f).card ≤ 1 := Finset.card_le_one.2 fun i hi j hj => by
      obtain ⟨t1, _, _, hm1⟩ := (mem_placedSet tr a (a + 1) f i).1 hi
      obtain ⟨t2, _, _, hm2⟩ := (mem_placedSet tr a (a + 1) f j).1 hj
      rw [show t1 = a by omega] at hm1
      rw [show t2 = a by omega, hm1] at hm2
      injection hm2 with hmv
      injection hmv with hfv
      exact hf hfv
    rw [heq] at hpl
    omega
  have hnot_place : ∀ v, tr.move (t0 - 1) ≠ some (.place v) := fun v hm => by
    have hcfg := (tr.step_place (by omega) hm).2
    rw [show t0 - 1 + 1 = t0 by omega] at hcfg
    have hprev := ht0ge (t0 - 1) (by omega) (by omega)
    finset_card
  have hsub : placedSet tr a t0 f ⊆ placedSet tr a (t0 - 1) f := fun i hi => by
    obtain ⟨s, hs1, hs2, hms⟩ := (mem_placedSet tr a t0 f i).1 hi
    refine (mem_placedSet tr a (t0 - 1) f i).2 ⟨s, hs1, ?_, hms⟩
    by_cases hseq : s = t0 - 1
    · exact absurd (hseq ▸ hms) (hnot_place (f i))
    · omega
  exact ⟨hgt, hpl.trans (Finset.card_le_card hsub)⟩

/-- Placing the endpoint of a `(tr.cfg a)`-avoiding path during `[a, b)` forces its source to be
placed during `[a, b)`. -/
theorem avoidingPath_isPlaced {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a b : ℕ} (hblen : b ≤ tr.len)
    {u v : V} (hp : AvoidingPath G (tr.cfg a) u v) (hv : IsPlaced tr a b v) :
    IsPlaced tr a b u := by
  induction hp with
  | here _ => exact hv
  | @step x y _ hx hxy _ ih =>
    exact (tr.pred_mem_or_isPlaced hblen hxy (ih hv)).resolve_left hx

/-- Superconcentrator placement transfer: placing outputs of an embedded `SCData m` forces at least
`(#placed outputs) - (#initial pebbles in SC)` inputs to be placed. -/
theorem sc_isPlaced_lower {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a b m : ℕ} (hblen : b ≤ tr.len)
    (sc : SCData m) (f : Fin sc.nV → V) (hf_inj : Function.Injective f)
    (hf_adj : ∀ u v, sc.adj u v → G.Adj (f u) (f v)) :
    (placedSet tr a b fun y : Fin m => f (sc.outIdx y)).card -
        (tr.cfg a ∩ Finset.univ.image f).card ≤
      (placedSet tr a b fun x : Fin m => f (sc.inIdx x)).card := by
  classical
  let outF : Fin m → V := fun y => f (sc.outIdx y)
  let inF : Fin m → V := fun x => f (sc.inIdx x)
  let Y := placedSet tr a b outF
  let P := placedSet tr a b inF
  let U_sc : Finset (Fin sc.nV) := Finset.univ.filter fun u => f u ∈ tr.cfg a
  have hU_card : U_sc.card ≤ (tr.cfg a ∩ Finset.univ.image f).card :=
    Finset.card_le_card_of_injOn f
      (fun u hu => Finset.mem_inter.2
        ⟨(Finset.mem_filter.1 hu).2, Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩⟩)
      fun _ _ _ _ h => hf_inj h
  have hle : Y.card ≤ P.card + U_sc.card := by
    by_contra hlt
    let X : Finset (Fin m) := Finset.univ \ P
    have hX_card : X.card = m - P.card := by finset_card
    have hY_le_m : Y.card ≤ m := by finset_card
    obtain ⟨X', hX'sub, hX'card⟩ := Finset.exists_subset_card_eq (min_le_left X.card Y.card)
    obtain ⟨x, hxX', y, hyY, hpath⟩ :=
      sc.sc_prop U_sc X' Y (by omega) (hX'card.le.trans (min_le_right _ _))
    have hpathG : AvoidingPath G (tr.cfg a) (inF x) (outF y) :=
      AvoidingPath.map (G := ⟨sc.adj⟩) (H := G) f hf_adj
        (fun _ hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩) hpath
    have hx_pl := avoidingPath_isPlaced tr hblen hpathG ((mem_placedSet tr a b outF y).1 hyY)
    exact (Finset.mem_sdiff.1 (hX'sub hxX')).2 ((mem_placedSet tr a b inF x).2 hx_pl)
  change Y.card - (tr.cfg a ∩ Finset.univ.image f).card ≤ P.card
  omega

/-- Single-edge placement transfer across an injective predecessor map `pred` into `target`. -/
theorem placedSet_pred_of_placed {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a b L : ℕ} (hblen : b ≤ tr.len)
    (pred target : Fin L → V) (hpred_inj : Function.Injective pred)
    (hadj : ∀ i, G.Adj (pred i) (target i)) :
    (placedSet tr a b target).card - (tr.cfg a ∩ Finset.univ.image pred).card ≤
      (placedSet tr a b pred).card := by
  have hdiff : (placedSet tr a b target \ placedSet tr a b pred).card ≤
      (tr.cfg a ∩ Finset.univ.image pred).card := by
    refine Finset.card_le_card_of_injOn pred (fun i hi => ?_) fun _ _ _ _ h => hpred_inj h
    obtain ⟨hiS, hiP⟩ := Finset.mem_sdiff.1 hi
    rcases tr.pred_mem_or_isPlaced hblen (hadj i) ((mem_placedSet tr a b target i).1 hiS) with
      h0 | hp
    · exact Finset.mem_inter.2 ⟨h0, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
    · exact absurd ((mem_placedSet tr a b pred i).2 hp) hiP
  finset_card

/-- Bipartite-expander fan-in placement transfer: if enough `eL` targets are placed modulo pebbles
initially in the fan-in trees `eTree`, vertex expansion forces `c1` leaves `eR` to be placed. -/
theorem expander_fanIn_placed {V : Type*} [DecidableEq V] {G : Digraph V}
    (tr : PebblingTrace G) {a b L R deg k1 k2 c1 c2 : ℕ} (hb : b ≤ tr.len) (hdeg : 2 ≤ deg)
    (f : Fin L → Fin deg → Fin R)
    (hf : ∀ S : Finset (Fin L), k1 ≤ S.card →
      k2 ≤ (S.biUnion fun x => Finset.univ.image (f x)).card)
    (eL : Fin L → V) (eR : Fin R → V) (eTree : Fin L → Fin (deg - 1) → V)
    (heR : Function.Injective eR)
    (heTree : Function.Injective fun p : Fin L × Fin (deg - 1) => eTree p.1 p.2)
    (htgt : ∀ l, G.Adj (eTree l ⟨0, by omega⟩) (eL l))
    (htree : ∀ l h bit,
      G.Adj (fanInTarget deg (eTree l) (fun b' => eR (f l b')) h bit) (eTree l h))
    (hL : k1 + (tr.cfg a ∩ Finset.univ.image
      fun p : Fin L × Fin (deg - 1) => eTree p.1 p.2).card ≤ (placedSet tr a b eL).card)
    (hR : (tr.cfg a ∩ Finset.univ.image eR).card ≤ c2) (hc : c1 + c2 ≤ k2) :
    c1 ≤ (placedSet tr a b eR).card := by
  classical
  let T := placedSet tr a b eL
  let S' := T.filter fun x => ∀ h : Fin (deg - 1), eTree x h ∉ tr.cfg a
  have hS'_sub : S' ⊆ placedSet tr a b (fun x => eTree x ⟨0, by omega⟩) := fun x hx => by
    obtain ⟨hxT, hx_notU⟩ := Finset.mem_filter.1 hx
    exact (mem_placedSet tr a b _ x).2
      ((tr.pred_mem_or_isPlaced hb (htgt x)
        ((mem_placedSet tr a b eL x).1 hxT)).resolve_left (hx_notU ⟨0, by omega⟩))
  have hT_diff : (T \ S').card ≤ (tr.cfg a ∩ Finset.univ.image
      fun p : Fin L × Fin (deg - 1) => eTree p.1 p.2).card := by
    let U := tr.cfg a ∩ Finset.univ.image fun p : Fin L × Fin (deg - 1) => eTree p.1 p.2
    have hsub : T \ S' ⊆ T.filter fun x => ∃ h : Fin (deg - 1), eTree x h ∈ U := fun x hx => by
      obtain ⟨hxT, hxnot⟩ := Finset.mem_sdiff.1 hx
      simp only [S', Finset.mem_filter, not_and, not_forall, not_not] at hxnot
      obtain ⟨h, hh⟩ := hxnot hxT
      exact Finset.mem_filter.2 ⟨hxT, h, Finset.mem_inter.2
        ⟨hh, Finset.mem_image.2 ⟨(x, h), Finset.mem_univ _, rfl⟩⟩⟩
    exact (Finset.card_le_card hsub).trans
      (card_filter_exists_le T U eTree fun x₁ x₂ h₁ h₂ heq =>
        congrArg Prod.fst (heTree (a₁ := (x₁, h₁)) (a₂ := (x₂, h₂)) heq))
  have hS'_ge : k1 ≤ S'.card := by finset_card
  have hN_ge := hf S' hS'_ge
  have hN_diff : ((S'.biUnion fun x => Finset.univ.image (f x)) \ placedSet tr a b eR).card ≤
      (tr.cfg a ∩ Finset.univ.image eR).card := by
    refine Finset.card_le_card_of_injOn eR (fun r hr => ?_) fun _ _ _ _ h => heR h
    obtain ⟨hrN, hrP⟩ := Finset.mem_sdiff.1 hr
    obtain ⟨x, hxS', hrx⟩ := Finset.mem_biUnion.1 hrN
    obtain ⟨b0, _, hb0⟩ := Finset.mem_image.1 hrx
    by_cases hmem : eR r ∈ tr.cfg a
    · exact Finset.mem_inter.2 ⟨hmem, Finset.mem_image.2 ⟨r, Finset.mem_univ _, rfl⟩⟩
    · have hpath := fanInAvoiding hdeg (eTree x) (fun b => eR (f x b))
        (htree x) (Finset.mem_filter.1 hxS').2 b0 (hb0 ▸ hmem)
      rw [hb0] at hpath
      exact absurd ((mem_placedSet tr a b eR r).2
        (avoidingPath_isPlaced tr hb hpath ((mem_placedSet tr a b _ x).1 (hS'_sub hxS')))) hrP
  finset_card

private noncomputable def restrictVertex {V W : Type*} (embed : W → V) (v : V) : Option W :=
  Function.extend embed some (fun _ => none) v

private theorem restrictVertex_eq_some_iff {V W : Type*} {embed : W → V}
    (hinj : Function.Injective embed) (v : V) (w : W) :
    restrictVertex embed v = some w ↔ embed w = v := by
  dsimp only [restrictVertex]
  by_cases hv : ∃ w', embed w' = v
  · obtain ⟨w', rfl⟩ := hv
    rw [hinj.extend_apply]
    simp only [Option.some.injEq, hinj.eq_iff, eq_comm]
  · rw [Function.extend_apply' _ _ _ hv]
    simp only [reduceCtorEq, false_iff]
    exact fun h => hv ⟨w, h⟩

private noncomputable def restrictMove {V W : Type*} (embed : W → V) :
    Option (Move V) → Option (Move W)
  | none => none
  | some (.place v) => (restrictVertex embed v).map Move.place
  | some (.remove v) => (restrictVertex embed v).map Move.remove

private theorem restrictMove_eq_some_place_iff {V W : Type*} {embed : W → V}
    (hinj : Function.Injective embed) (m : Option (Move V)) (w : W) :
    restrictMove embed m = some (.place w) ↔ m = some (.place (embed w)) := by
  cases m with
  | none => simp [restrictMove]
  | some mv =>
    cases mv with
    | place v => simp [restrictMove, restrictVertex_eq_some_iff hinj, eq_comm]
    | remove v => simp [restrictMove]

private theorem PebblingTrace.restrict_step_spec {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype W] {G : Digraph V} {H : Digraph W} (tr : PebblingTrace G)
    (embed : W → V) (hinj : Function.Injective embed)
    (hadj : ∀ u v, H.Adj u v → G.Adj (embed u) (embed v)) (t : ℕ) (ht : t < tr.len) :
    let cfg : ℕ → Finset W := fun s => Finset.univ.filter fun u => embed u ∈ tr.cfg s
    match restrictMove embed (tr.move t) with
    | none => cfg (t + 1) = cfg t
    | some mv => BlackStep H (cfg t) mv (cfg (t + 1)) := by
  have hs := tr.step_spec t ht
  generalize tr.move t = mv at hs ⊢
  cases mv with
  | none => exact congrArg (fun c => Finset.univ.filter fun u => embed u ∈ c) hs
  | some mv =>
    generalize hc' : tr.cfg (t + 1) = c' at hs
    cases hs with
    | @place v hpre =>
      dsimp only [restrictMove]
      cases hrv : restrictVertex embed v with
      | some w =>
        obtain rfl := (restrictVertex_eq_some_iff hinj v w).1 hrv
        rw [Option.map_some, hc']
        convert BlackStep.place (G := H) fun u hu =>
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hpre (embed u) (hadj u w hu)⟩
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hinj.eq_iff]
      | none =>
        rw [Option.map_none, hc']
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          or_iff_right fun heq => Option.some_ne_none u
            (((restrictVertex_eq_some_iff hinj v u).2 heq).symm.trans hrv)]
    | @remove v =>
      dsimp only [restrictMove]
      cases hrv : restrictVertex embed v with
      | some w =>
        obtain rfl := (restrictVertex_eq_some_iff hinj v w).1 hrv
        rw [Option.map_some, hc']
        convert BlackStep.remove (G := H)
          (C := Finset.univ.filter fun u => embed u ∈ tr.cfg t) (v := w)
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hinj.ne_iff]
      | none =>
        rw [Option.map_none, hc']
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
          and_iff_right fun heq => Option.some_ne_none u
            (((restrictVertex_eq_some_iff hinj v u).2 heq).symm.trans hrv)]

/-- Restrict a black-pebbling trace on `G` to an injectively embedded subgraph `H`. -/
noncomputable def PebblingTrace.restrict {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype W] {G : Digraph V} {H : Digraph W} (tr : PebblingTrace G)
    (embed : W → V) (hinj : Function.Injective embed)
    (hadj : ∀ u v, H.Adj u v → G.Adj (embed u) (embed v)) : PebblingTrace H where
  len := tr.len
  cfg t := Finset.univ.filter fun u => embed u ∈ tr.cfg t
  move t := restrictMove embed (tr.move t)
  step_spec t ht := PebblingTrace.restrict_step_spec tr embed hinj hadj t ht

/-- Trace restriction preserves trace length. -/
@[simp] theorem PebblingTrace.restrict_len {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype W] {G : Digraph V} {H : Digraph W} (tr : PebblingTrace G)
    (embed : W → V) (hinj : Function.Injective embed)
    (hadj : ∀ u v, H.Adj u v → G.Adj (embed u) (embed v)) :
    (tr.restrict embed hinj hadj).len = tr.len := by rfl

/-- Pebble count of a restricted trace equals pebbles of the ambient trace on `image embed`. -/
@[simp] theorem PebblingTrace.restrict_cfg_card {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype W] {G : Digraph V} {H : Digraph W} (tr : PebblingTrace G)
    (embed : W → V) (hinj : Function.Injective embed)
    (hadj : ∀ u v, H.Adj u v → G.Adj (embed u) (embed v)) (t : ℕ) :
    ((tr.restrict embed hinj hadj).cfg t).card = (tr.cfg t ∩ Finset.univ.image embed).card :=
  Finset.card_bij (fun u _ => embed u)
    (fun u hu => Finset.mem_inter.2
      ⟨(Finset.mem_filter.1 hu).2, Finset.mem_image.2 ⟨u, Finset.mem_univ _, rfl⟩⟩)
    (fun _ _ _ _ h => hinj h)
    (fun _ hv => by
      obtain ⟨hcfg, himg⟩ := Finset.mem_inter.1 hv
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.1 himg
      exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcfg⟩, rfl⟩)

/-- Placement set on a restricted trace agrees with the ambient trace along `embed ∘ f`. -/
@[simp] theorem PebblingTrace.restrict_placedSet {V W : Type*} [DecidableEq V] [DecidableEq W]
    [Fintype W] {G : Digraph V} {H : Digraph W} (tr : PebblingTrace G)
    (embed : W → V) (hinj : Function.Injective embed)
    (hadj : ∀ u v, H.Adj u v → G.Adj (embed u) (embed v))
    (a b : ℕ) {L : ℕ} (f : Fin L → W) :
    placedSet (tr.restrict embed hinj hadj) a b f = placedSet tr a b (embed ∘ f) := by
  ext i
  simp only [mem_placedSet, IsPlaced, PebblingTrace.restrict, Function.comp_def,
    restrictMove_eq_some_place_iff hinj]

end Cslib.Pebbling.PaulTarjanCeloni
