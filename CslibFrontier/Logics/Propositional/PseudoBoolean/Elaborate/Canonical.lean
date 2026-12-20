/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Key
import Batteries.Data.Array.QSort
import CslibFrontier.Logics.Propositional.PseudoBoolean.CuttingPlanes
import Mathlib.Tactic.Ring

/-!
# The canonical forms of the VeriPB elaborator agree with the kernel

The elaborator (`Cslib.Logic.PL.VeriPB.Elab`) computes the constraints of `pol` steps in its own
canonical form, `Cslib.Logic.PL.VeriPB.Elab.Key`: the terms of the normal form sorted by variable,
and the degree. Its operations on canonical forms (`Cslib.Logic.PL.VeriPB.Elab.fadd`, which merges
the sorted terms, `fmul`, `fdiv`, `fsat`, `fweaken`) run in linear time, where the kernel's rules
(`Cslib.Logic.PL.PBConstr.add`, …) normalize in quadratic time. This file proves that they agree:
each operation on canonical forms computes the canonical form of the kernel's result (for all
constraints in the case of multiplication, division by a positive divisor, saturation and weakening;
on constraints with distinct variables in the case of addition; and on constraints in normal form in
the case of the parsed-constraint fast paths).

The main predicates and agreement theorems are public, for downstream proofs of elaborator
faithfulness (#8782) under ordinary imports.

## Main definitions

* `Cslib.Logic.PL.VeriPB.Elab.Key.WF`: the terms of a canonical form are sorted strictly by
  variable and have positive coefficients.
* `Cslib.Logic.PL.VeriPB.Elab.Key.Rep`: a canonical form lists the terms of a constraint in some
  order, with its degree.
* `Cslib.Logic.PL.VeriPB.Elab.Normal`: terms on distinct variables with positive coefficients, as
  the kernel's normal form (`Cslib.Logic.PL.PBConstr.normalize`) and the parser produce them.

## Main results

* `Cslib.Logic.PL.VeriPB.Elab.keyOf_spec`, `Cslib.Logic.PL.VeriPB.Elab.eq_keyOf`: `keyOf c` is the
  unique well-formed canonical form of `c.normalize`.
* `Cslib.Logic.PL.VeriPB.Elab.fadd_keyOf`, `Cslib.Logic.PL.VeriPB.Elab.fmul_keyOf`,
  `Cslib.Logic.PL.VeriPB.Elab.fdiv_keyOf`, `Cslib.Logic.PL.VeriPB.Elab.fsat_keyOf`,
  `Cslib.Logic.PL.VeriPB.Elab.fweaken_keyOf`, `Cslib.Logic.PL.VeriPB.Elab.litKey_eq`: the
  operations on canonical forms agree with the kernel's rules (on constraints with distinct
  variables for `fadd_keyOf`, and for a positive divisor in `fdiv_keyOf`; `fadd` through the
  private `mergeTerms_spec`).
* `Cslib.Logic.PL.VeriPB.Elab.keyOfParsed_eq`, `Cslib.Logic.PL.VeriPB.Elab.normalizeParsed_eq`,
  `Cslib.Logic.PL.VeriPB.Elab.negateParsed_eq`: on a constraint in normal form, `keyOfParsed` is
  `keyOf`, and `normalizeParsed` and `negateParsed` are the kernel's normalization and negation.
* `Cslib.Logic.PL.VeriPB.Elab.normal_normalize`, `Cslib.Logic.PL.VeriPB.Elab.holds_ofKey_keyOf`,
  `Cslib.Logic.PL.VeriPB.Elab.keyOf_ofKey`, `Cslib.Logic.PL.VeriPB.Elab.keyOf_normalize`,
  `Cslib.Logic.PL.VeriPB.Elab.keyOf_eq_keyOf_iff`,
  `Cslib.Logic.PL.VeriPB.Elab.isContradiction_keyOf`: normalized constraints are in normal form,
  `ofKey (keyOf c)` has the same satisfying assignments as `c`, `keyOf` inverts `ofKey`, two
  constraints have the same canonical form exactly when their normal forms agree up to order, and
  `Key.isContradiction` is the kernel's test.

The kernel's results are characterized by signed coefficients: terms in normal form are
determined up to order by the signed coefficient of each variable (`Normal.perm_of_sc`), which
normalization keeps (`sc_normalize`), and the degree of the normal form is the degree less the
constants of the negative literals, plus those that remain (`degree_normalize`).

Addition is compared on constraints whose terms are on distinct variables because
`Cslib.Logic.PL.PBConstr.add` is not invariant under normalizing its arguments when a variable
repeats: `x + ¬x ≥ 0` normalizes to `0 ≥ 0`, but its sum with `2 x ≥ 2` is `2 x ≥ 1`, not
`2 x ≥ 2`. Zero-coefficient terms on distinct variables do not change the signed coefficients or
the negative-literal sum, so distinctness of variables suffices for `fadd_keyOf` without
positivity. The constraints the kernel's `pol` rule meets in the clausal and `pol` fragment are in
normal form (in particular, on distinct variables): the results of rules are normalized, and that
the parser's constraints have positive coefficients on distinct variables is the parser invariant
of #8782, not proved here.
-/

public section

namespace Cslib.Logic.PL.VeriPB.Elab

open PBConstr

/-! ### Signed coefficients -/

/-- The signed coefficient of the variable `v` in a list of terms: the sum of `a` over its terms
`a v` and of `-a` over its terms `a ¬v`. -/
private def sc (ts : List (ℕ × Literal ℕ)) (v : ℕ) : ℤ :=
  ((ts.filter (termVar · == v)).map termCoeff).sum

@[local simp]
private theorem sc_nil (v : ℕ) : sc [] v = 0 := rfl

@[local simp]
private theorem sc_cons (t : ℕ × Literal ℕ) (ts : List (ℕ × Literal ℕ)) (v : ℕ) :
    sc (t :: ts) v = (if termVar t = v then termCoeff t else 0) + sc ts v := by
  by_cases h : termVar t = v <;> simp [sc, h]

@[local simp]
private theorem sc_append (ts us : List (ℕ × Literal ℕ)) (v : ℕ) :
    sc (ts ++ us) v = sc ts v + sc us v := by
  simp [sc]

private theorem _root_.List.Perm.sc_eq {ts us : List (ℕ × Literal ℕ)} (h : ts.Perm us) (v : ℕ) :
    sc ts v = sc us v :=
  ((h.filter _).map _).sum_eq

private theorem _root_.List.Perm.negSum_eq {ts us : List (ℕ × Literal ℕ)} (h : ts.Perm us) :
    negSum ts = negSum us :=
  (h.map _).sum_eq

private theorem _root_.List.Perm.coeffSum_eq {ts us : List (ℕ × Literal ℕ)} (h : ts.Perm us) :
    coeffSum ts = coeffSum us :=
  (h.map _).sum_eq

/-- The coefficient of the variable `v` in a linear form. -/
private def lc (L : List (ℕ × ℤ)) (v : ℕ) : ℤ := ((L.filter (·.1 == v)).map (·.2)).sum

@[local simp]
private theorem lc_nil (v : ℕ) : lc [] v = 0 := rfl

@[local simp]
private theorem lc_cons (e : ℕ × ℤ) (L : List (ℕ × ℤ)) (v : ℕ) :
    lc (e :: L) v = (if e.1 = v then e.2 else 0) + lc L v := by
  by_cases h : e.1 = v <;> simp [lc, h]

@[local simp]
private theorem lc_insertCoeff (u : ℕ) (a : ℤ) (L : List (ℕ × ℤ)) (v : ℕ) :
    lc (insertCoeff u a L) v = lc L v + if u = v then a else 0 := by
  induction L with
  | nil => simp [insertCoeff]
  | cons e L ih =>
    obtain ⟨w, b⟩ := e
    unfold insertCoeff
    split_ifs <;> simp_all
    omega

@[local simp]
private theorem lc_toLinear (ts : List (ℕ × Literal ℕ)) (v : ℕ) : lc (toLinear ts) v = sc ts v := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [toLinear, List.foldr_cons, ← toLinear]
    simp [ih]
    omega

@[local simp]
private theorem sc_filterMap_entryTerm (L : List (ℕ × ℤ)) (v : ℕ) :
    sc (L.filterMap entryTerm) v = lc L v := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨w, b⟩ := e
    simp only [List.filterMap_cons, entryTerm, lc_cons, ← ih]
    split_ifs <;> simp [termCoeff] <;> omega

@[local simp]
private theorem negSum_filterMap_entryTerm (L : List (ℕ × ℤ)) :
    negSum (L.filterMap entryTerm) = negMass L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨w, b⟩ := e
    simp only [List.filterMap_cons, entryTerm, negMass, List.map_cons, List.sum_cons]
    split_ifs <;> simp [negSum, negMass, termPos] at ih ⊢ <;> omega

/-- Normalization keeps the signed coefficients. -/
@[local simp]
private theorem sc_normalize (c : PBConstr) (v : ℕ) : sc c.normalize.terms v = sc c.terms v := by
  simp [normalize, fromLinear]

/-- The degree of the normal form: the degree, less the constants moved out of the negative
literals, plus those of the negative literals that remain. -/
private theorem degree_normalize (c : PBConstr) :
    c.normalize.degree = ((c.degree : ℤ) - negSum c.terms + negSum c.normalize.terms).toNat := by
  simp [normalize, fromLinear]

private theorem negSum_normalize_of_nodup {c : PBConstr} (hc : (c.terms.map termVar).Nodup) :
    negSum c.normalize.terms = negSum c.terms := by
  rw [normalize, fromLinear]
  dsimp only
  rw [negSum_filterMap_entryTerm, toLinear_of_nodup hc, negMass_map_reverse]

private theorem degree_normalize_of_nodup {c : PBConstr} (hc : (c.terms.map termVar).Nodup) :
    c.normalize.degree = c.degree := by
  rw [degree_normalize, negSum_normalize_of_nodup hc]
  omega

/-! ### Terms in normal form -/

/-- Terms in normal form: on distinct variables, with positive coefficients. -/
@[expose] def Normal (ts : List (ℕ × Literal ℕ)) : Prop :=
  (ts.map termVar).Nodup ∧ ∀ t ∈ ts, 0 < t.1

/-- The terms of a normalized constraint are in normal form. -/
theorem normal_normalize (c : PBConstr) : Normal c.normalize.terms :=
  ⟨nodup_termVar_normalize c, fun _ ht => pos_of_mem_normalize ht⟩

private theorem Normal.perm {ts us : List (ℕ × Literal ℕ)} (h : Normal ts) (hp : ts.Perm us) :
    Normal us :=
  ⟨(hp.map _).nodup_iff.1 h.1, fun t ht => h.2 t (hp.mem_iff.2 ht)⟩

private theorem sc_eq_zero {ts : List (ℕ × Literal ℕ)} {v : ℕ} (h : v ∉ ts.map termVar) :
    sc ts v = 0 := by
  have hf : ts.filter (termVar · == v) = [] :=
    List.filter_eq_nil_iff.2 fun t ht he => h (beq_iff_eq.1 he ▸ List.mem_map_of_mem ht)
  simp [sc, hf]

private theorem sc_of_mem {ts : List (ℕ × Literal ℕ)} (h : (ts.map termVar).Nodup)
    {t : ℕ × Literal ℕ} (ht : t ∈ ts) : sc ts (termVar t) = termCoeff t := by
  induction ts with
  | nil => simp at ht
  | cons s ts ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · simp [sc_eq_zero h.1]
    · have hne : termVar s ≠ termVar t := fun he => h.1 (he ▸ List.mem_map_of_mem ht)
      simp [ih h.2 ht, hne]

private theorem eq_of_termCoeff_eq {t u : ℕ × Literal ℕ} (ht : 0 < t.1) (hu : 0 < u.1)
    (hv : termVar t = termVar u) (hc : termCoeff t = termCoeff u) : t = u := by
  obtain ⟨a, v, b⟩ := t
  obtain ⟨a', v', b'⟩ := u
  cases b <;> cases b' <;> simp_all [termCoeff] <;> omega

/-- Terms in normal form are determined, up to their order, by their signed coefficients. -/
private theorem Normal.perm_of_sc {ts us : List (ℕ × Literal ℕ)} (hts : Normal ts)
    (hus : Normal us) (h : ∀ v, sc ts v = sc us v) : ts.Perm us := by
  have key : ∀ {xs ys : List (ℕ × Literal ℕ)}, Normal xs → Normal ys → (∀ v, sc xs v = sc ys v) →
      ∀ t ∈ xs, t ∈ ys := fun {xs ys} hxs hys hxy t ht => by
    have h1 := (hxy (termVar t)).symm.trans (sc_of_mem hxs.1 ht)
    by_cases hm : termVar t ∈ ys.map termVar
    · obtain ⟨u, hu, hut⟩ := List.mem_map.1 hm
      rw [← hut, sc_of_mem hys.1 hu] at h1
      rwa [← eq_of_termCoeff_eq (hys.2 u hu) (hxs.2 t ht) hut h1]
    · rw [sc_eq_zero hm] at h1
      have := hxs.2 t ht
      obtain ⟨a, v, b⟩ := t
      cases b <;> simp [termCoeff] at h1 <;> omega
  exact (List.perm_ext_iff_of_nodup hts.1.of_map hus.1.of_map).2 fun t =>
    ⟨key hts hus h t, key hus hts (fun v => (h v).symm) t⟩

/-! ### Canonical forms -/

/-- The term of a term of a canonical form. -/
private def tk (t : KTerm) : ℕ × Literal ℕ := (t.coeff, t.var, t.pos)

/-- The term of a canonical form of a term. -/
private def kt (t : ℕ × Literal ℕ) : KTerm := ⟨termVar t, termPos t, t.1⟩

@[local simp]
private theorem tk_kt (t : ℕ × Literal ℕ) : tk (kt t) = t := by
  obtain ⟨a, v, b⟩ := t
  rfl

@[local simp]
private theorem kt_tk (t : KTerm) : kt (tk t) = t := rfl

@[local simp]
private theorem termVar_tk (t : KTerm) : termVar (tk t) = t.var := rfl

@[local simp]
private theorem termPos_tk (t : KTerm) : termPos (tk t) = t.pos := rfl

private theorem termCoeff_tk (t : KTerm) :
    termCoeff (tk t) = if t.pos then (t.coeff : ℤ) else -t.coeff := by
  obtain ⟨_, b, _⟩ := t
  cases b <;> rfl

@[local simp]
private theorem fst_tk (t : KTerm) : (tk t).1 = t.coeff := rfl

@[local simp]
private theorem ofKey_terms (k : Key) : (ofKey k).terms = k.terms.toList.map tk := rfl

@[local simp]
private theorem ofKey_degree (k : Key) : (ofKey k).degree = k.degree := rfl

/-- A well-formed canonical form: its terms sorted strictly by variable, with positive
coefficients. -/
@[expose] def Key.WF (k : Key) : Prop :=
  k.terms.toList.Pairwise (·.var < ·.var) ∧ ∀ t ∈ k.terms.toList, 0 < t.coeff

/-- `k` is the constraint `c` up to the order of its terms. -/
@[expose] def Key.Rep (k : Key) (c : PBConstr) : Prop :=
  (ofKey k).terms.Perm c.terms ∧ (ofKey k).degree = c.degree

private theorem Key.WF.normal {k : Key} (hk : k.WF) : Normal (k.terms.toList.map tk) := by
  refine ⟨?_, fun t ht => ?_⟩
  · rw [List.map_map]
    exact (List.pairwise_map.2 (hk.1.imp Nat.ne_of_lt)).nodup
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    exact hk.2 u hu

private theorem Key.Rep.normal {k : Key} {c : PBConstr} (hk : k.WF) (h : k.Rep c) :
    Normal c.terms :=
  hk.normal.perm h.1

/-- A constraint has one well-formed canonical form. -/
private theorem Key.ext_of_rep {k k' : Key} {c : PBConstr} (hk : k.WF) (hk' : k'.WF)
    (h : k.Rep c) (h' : k'.Rep c) : k = k' := by
  have hp : k.terms.toList.Perm k'.terms.toList := by
    simpa [ofKey_terms, List.map_map, Function.comp_def] using (h.1.trans h'.1.symm).map kt
  have := hp.eq_of_pairwise (le := fun a b : KTerm => a.var < b.var)
    (fun _ _ _ _ h1 h2 => (Nat.lt_asymm h1 h2).elim) hk.1 hk'.1
  cases k
  cases k'
  exact congrArg₂ Key.mk (Array.ext' this) (h.2.trans h'.2.symm)

private theorem Key.Rep.perm {k : Key} {c d : PBConstr} (h : k.Rep c) (hp : c.terms.Perm d.terms)
    (hd : c.degree = d.degree) : k.Rep d :=
  ⟨h.1.trans hp, h.2.trans hd⟩

/-- A normalized constraint is in normal form up to the order of its terms. -/
private theorem normalize_perm {c : PBConstr} (hc : Normal c.terms) :
    c.normalize.terms.Perm c.terms ∧ c.normalize.degree = c.degree := by
  rw [normalize_of_nodup hc.1 hc.2]
  exact ⟨List.reverse_perm _, rfl⟩


/-! ### Addition -/

private theorem toList_drop_of_lt {x : Array KTerm} {i : ℕ} (h : i < x.size) :
    x.toList.drop i = x[i] :: x.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp

private theorem toList_drop_of_le {x : Array KTerm} {i : ℕ} (h : ¬ i < x.size) :
    x.toList.drop i = [] :=
  List.drop_eq_nil_of_le (by grind)

/-- The invariant of `Cslib.Logic.PL.VeriPB.Elab.mergeTerms`: the terms merged so far and the two
remaining lists are sorted strictly by variable, with positive coefficients, and the merged terms
come before the remaining ones. -/
private def MergeInv (out X Y : List KTerm) : Prop :=
  out.Pairwise (·.var < ·.var) ∧ X.Pairwise (·.var < ·.var) ∧ Y.Pairwise (·.var < ·.var) ∧
    (∀ t ∈ out ++ X ++ Y, 0 < t.coeff) ∧ ∀ a ∈ out, ∀ b ∈ X ++ Y, a.var < b.var

/-- Appending terms `emit` to `out` while advancing `(X, Y)` to `(X', Y')` preserves `MergeInv`. -/
private theorem MergeInv.step {out emit X Y X' Y' : List KTerm} (h : MergeInv out X Y)
    (hX : X' ⊆ X) (hY : Y' ⊆ Y) (hX' : X'.Pairwise (·.var < ·.var))
    (hY' : Y'.Pairwise (·.var < ·.var)) (hemit : emit.Pairwise (·.var < ·.var))
    (hpos : ∀ w ∈ emit, 0 < w.coeff) (hlo : ∀ a ∈ out, ∀ w ∈ emit, a.var < w.var)
    (hhi : ∀ w ∈ emit, ∀ b ∈ X' ++ Y', w.var < b.var) :
    MergeInv (out ++ emit) X' Y' :=
  ⟨List.pairwise_append.2 ⟨h.1, hemit, hlo⟩, hX', hY', fun u hu => by grind [h.2.2.2.1],
    fun a ha b hb => (List.mem_append.1 ha).elim
      (fun ha => h.2.2.2.2 a ha b (by grind)) (fun ha => hhi a ha b hb)⟩

/-- The result `r` of `Cslib.Logic.PL.VeriPB.Elab.mergeTerms` from the merged terms `out`, the
remaining lists `X` and `Y` and the degree decrement `dec`: sorted terms with positive coefficients,
whose signed coefficients are the sums of those of `out`, `X` and `Y`, and, in the degree
decrement, the constants of the negative literals that cancel. -/
private abbrev MergeOut (r : Array KTerm × ℕ) (out X Y : List KTerm) (dec : ℕ) : Prop :=
  r.1.toList.Pairwise (·.var < ·.var) ∧ (∀ t ∈ r.1.toList, 0 < t.coeff) ∧
    (∀ v, sc (r.1.toList.map tk) v = sc (out.map tk) v + sc (X.map tk) v + sc (Y.map tk) v) ∧
    negSum (r.1.toList.map tk) + r.2 =
      negSum (out.map tk) + dec + negSum (X.map tk) + negSum (Y.map tk)

private theorem MergeInv.symm {out X Y : List KTerm} (h : MergeInv out X Y) :
    MergeInv out Y X :=
  ⟨h.1, h.2.2.1, h.2.1, fun t ht => h.2.2.2.1 t (by grind),
    fun a ha b hb => h.2.2.2.2 a ha b (by grind)⟩

private theorem MergeOut.symm {r : Array KTerm × ℕ} {out X Y : List KTerm} {dec : ℕ}
    (h : MergeOut r out X Y dec) : MergeOut r out Y X dec :=
  ⟨h.1, h.2.1, fun v => (h.2.2.1 v).trans (by ac_rfl), h.2.2.2.trans (by ac_rfl)⟩

/-- Central transfer step for `MergeOut`: consuming prefixes `X₀`, `Y₀` while emitting `emit` and
recording degree decrement `δ` preserves `MergeOut` whenever signed coefficients and negative mass
are conserved. -/
private theorem MergeOut.step {r : Array KTerm × ℕ} {out emit X₀ X' Y₀ Y' : List KTerm}
    {dec δ : ℕ}
    (hsc : ∀ v, sc (emit.map tk) v = sc (X₀.map tk) v + sc (Y₀.map tk) v)
    (hneg : negSum (emit.map tk) + δ = negSum (X₀.map tk) + negSum (Y₀.map tk))
    (h : MergeOut r (out ++ emit) X' Y' (dec + δ)) :
    MergeOut r out (X₀ ++ X') (Y₀ ++ Y') dec :=
  ⟨h.1, h.2.1, fun v => by
      have := h.2.2.1 v
      have := hsc v
      simp only [List.map_append, sc_append] at *
      omega,
    by
      have := h.2.2.2
      simp only [List.map_append, negSum_append] at *
      omega⟩

/-- Combining heads `p` and `q` on the same variable into `emit` (0 or 1 terms) with decrement
`δ`. -/
private theorem MergeOut.combine {r : Array KTerm × ℕ} {out X Y emit : List KTerm} {p q : KTerm}
    {dec δ : ℕ} (h : MergeInv out (p :: X) (q :: Y)) (hv : p.var = q.var)
    (ih : MergeInv (out ++ emit) X Y → MergeOut r (out ++ emit) X Y (dec + δ))
    (hemit : emit.Pairwise (·.var < ·.var)) (hvar : ∀ w ∈ emit, w.var = p.var)
    (hpos : ∀ w ∈ emit, 0 < w.coeff)
    (hsc : ∀ v, sc (emit.map tk) v = sc ([p].map tk) v + sc ([q].map tk) v)
    (hneg : negSum (emit.map tk) + δ = negSum ([p].map tk) + negSum ([q].map tk)) :
    MergeOut r out (p :: X) (q :: Y) dec := by
  let hX := List.pairwise_cons.1 h.2.1
  let hY := List.pairwise_cons.1 h.2.2.1
  exact MergeOut.step (X₀ := [p]) (Y₀ := [q]) hsc hneg <| ih <|
    h.step (List.subset_cons_self _ _) (List.subset_cons_self _ _) hX.2 hY.2 hemit hpos
      (fun a ha w hw => hvar w hw ▸ h.2.2.2.2 a ha p (by simp))
      (fun w hw b hb => hvar w hw ▸ (List.mem_append.1 hb).elim (hX.1 b) (hv ▸ hY.1 b))

private theorem MergeOut.pushLeft {r : Array KTerm × ℕ} {out X Y : List KTerm} {p : KTerm}
    {dec : ℕ} (h : MergeInv out (p :: X) Y) (hY : ∀ b ∈ Y, p.var < b.var)
    (ih : MergeInv (out ++ [p]) X Y → MergeOut r (out ++ [p]) X Y dec) :
    MergeOut r out (p :: X) Y dec := by
  let hX := List.pairwise_cons.1 h.2.1
  exact MergeOut.step (X₀ := [p]) (Y₀ := []) (emit := [p]) (δ := 0) (by simp) (by simp) <| ih <|
    h.step (List.subset_cons_self _ _) (List.Subset.refl _) hX.2 h.2.2.1
      (List.pairwise_singleton _ _) (by simpa using h.2.2.2.1 p (by simp))
      (fun a ha w hw => List.mem_singleton.1 hw ▸ h.2.2.2.2 a ha p (by simp))
      (fun w hw b hb => List.mem_singleton.1 hw ▸ (List.mem_append.1 hb).elim (hX.1 b) (hY b))

private theorem MergeOut.pushRight {r : Array KTerm × ℕ} {out X Y : List KTerm} {q : KTerm}
    {dec : ℕ} (h : MergeInv out X (q :: Y)) (hX : ∀ b ∈ X, q.var < b.var)
    (ih : MergeInv (out ++ [q]) X Y → MergeOut r (out ++ [q]) X Y dec) :
    MergeOut r out X (q :: Y) dec :=
  (MergeOut.pushLeft h.symm hX fun h' => (ih h'.symm).symm).symm

/-- Combining two terms on the same variable into `0` or `1` canonical terms and a degree
decrement. -/
private def mergePair (p q : KTerm) : List KTerm × ℕ :=
  if p.pos == q.pos then ([⟨p.var, p.pos, p.coeff + q.coeff⟩], 0)
  else if q.coeff < p.coeff then ([⟨p.var, p.pos, p.coeff - q.coeff⟩], q.coeff)
  else if p.coeff < q.coeff then ([⟨q.var, q.pos, q.coeff - p.coeff⟩], p.coeff)
  else ([], p.coeff)

/-- Unified head-combination step on two terms of the same variable (same sign, partial
cancellation in either direction, or exact cancellation). -/
private theorem MergeOut.combinePair {r : Array KTerm × ℕ} {out X Y : List KTerm} {p q : KTerm}
    {dec : ℕ} (h : MergeInv out (p :: X) (q :: Y)) (hv : p.var = q.var)
    (ih : MergeInv (out ++ (mergePair p q).1) X Y →
      MergeOut r (out ++ (mergePair p q).1) X Y (dec + (mergePair p q).2)) :
    MergeOut r out (p :: X) (q :: Y) dec := by
  have hp0 : 0 < p.coeff := h.2.2.2.1 p (by simp)
  have hq0 : 0 < q.coeff := h.2.2.2.1 q (by simp)
  refine MergeOut.combine h hv ih ?_ ?_ ?_ (fun v => ?_) ?_
  · unfold mergePair
    split_ifs <;> simp
  · unfold mergePair
    split_ifs <;> simp [hv]
  · unfold mergePair
    split_ifs <;> simp <;> omega
  · unfold mergePair
    cases hp : p.pos <;> cases hq : q.pos <;>
      simp only [beq_iff_eq, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;>
      (try split_ifs) <;>
      simp only [List.map_cons, List.map_nil, sc_cons, sc_nil, termVar_tk, termCoeff_tk,
        hv, hp, hq, Bool.false_eq_true, ↓reduceIte, add_zero] <;> split_ifs <;> omega
  · unfold mergePair
    cases hp : p.pos <;> cases hq : q.pos <;>
      simp only [beq_iff_eq, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte] <;>
      (try split_ifs) <;> simp [hp, hq] <;> omega

/-- What `Cslib.Logic.PL.VeriPB.Elab.mergeTerms` computes from sorted terms with positive
coefficients. -/
private theorem mergeTerms_spec (x y : Array KTerm) (i j : ℕ) (out : Array KTerm) (dec : ℕ)
    (h : MergeInv out.toList (x.toList.drop i) (y.toList.drop j)) :
    MergeOut (mergeTerms x y i j out dec) out.toList (x.toList.drop i) (y.toList.drop j) dec := by
  fun_induction mergeTerms x y i j out dec with
  | case1 i j out dec hi hj p q hpq ih =>
    simp only [toList_drop_of_lt hi, toList_drop_of_lt hj, Array.toList_push] at h ih ⊢
    exact MergeOut.pushLeft h (List.forall_mem_cons.2
      ⟨hpq, fun b hb => hpq.trans ((List.pairwise_cons.1 h.2.2.1).1 b hb)⟩) ih
  | case2 i j out dec hi hj p q hpq hqp ih =>
    simp only [toList_drop_of_lt hi, toList_drop_of_lt hj, Array.toList_push] at h ih ⊢
    exact MergeOut.pushRight h (List.forall_mem_cons.2
      ⟨hqp, fun b hb => hqp.trans ((List.pairwise_cons.1 h.2.1).1 b hb)⟩) ih
  | case3 i j out dec hi hj p q hpq hqp hpos ih =>
    simp only [toList_drop_of_lt hi, toList_drop_of_lt hj, Array.toList_push] at h ih ⊢
    exact MergeOut.combinePair h (by grind) (by simpa [mergePair, p, q, hpos] using ih)
  | case4 i j out dec hi hj p q hpq hqp hpos hc ih =>
    simp only [toList_drop_of_lt hi, toList_drop_of_lt hj, Array.toList_push] at h ih ⊢
    exact MergeOut.combinePair h (by grind) (by simpa [mergePair, p, q, hpos, hc] using ih)
  | case5 i j out dec hi hj p q hpq hqp hpos hc hc' ih =>
    simp only [toList_drop_of_lt hi, toList_drop_of_lt hj, Array.toList_push] at h ih ⊢
    exact MergeOut.combinePair h (by grind) (by simpa [mergePair, p, q, hpos, hc, hc'] using ih)
  | case6 i j out dec hi hj p q hpq hqp hpos hc hc' ih =>
    simp only [toList_drop_of_lt hi, toList_drop_of_lt hj] at h ⊢
    exact MergeOut.combinePair h (by grind) (by simpa [mergePair, p, q, hpos, hc, hc'] using ih)
  | case7 i j out dec hi hj ih =>
    simp only [toList_drop_of_lt hi, toList_drop_of_le hj, Array.toList_push] at h ih ⊢
    exact MergeOut.pushLeft h (by simp) ih
  | case8 i j out dec hi hj ih =>
    simp only [toList_drop_of_le hi, toList_drop_of_lt hj, Array.toList_push] at h ih ⊢
    exact MergeOut.pushRight h (by simp) ih
  | case9 i j out dec hi hj =>
    simp only [toList_drop_of_le hi, toList_drop_of_le hj] at h ⊢
    exact ⟨h.1, fun t ht => h.2.2.2.1 t (by simp [ht]), fun v => by simp, by simp⟩

/-! ### The kernel's rules on canonical forms -/

/-- A well-formed canonical form whose terms are a permutation of `E` is the normal form of
`⟨E, D⟩`. -/
private theorem rep_normalize_of_perm {k : Key} {E : List (ℕ × Literal ℕ)} {D : ℕ} (hk : k.WF)
    (hp : (k.terms.toList.map tk).Perm E) (hd : k.degree = D) : k.Rep (normalize ⟨E, D⟩) := by
  have hE : Normal E := hk.normal.perm hp
  rw [normalize_of_nodup hE.1 hE.2]
  exact ⟨hp.trans (List.reverse_perm _).symm, hd⟩

/-- A well-formed canonical form with the signed coefficients of `c` and the degree that
normalization gives is the normal form of `c`. -/
private theorem rep_normalize {k : Key} {c : PBConstr} (hk : k.WF)
    (hs : ∀ v, sc (k.terms.toList.map tk) v = sc c.terms v)
    (hd : k.degree = ((c.degree : ℤ) - negSum c.terms + negSum (k.terms.toList.map tk)).toNat) :
    k.Rep c.normalize := by
  have hp : (k.terms.toList.map tk).Perm c.normalize.terms :=
    hk.normal.perm_of_sc (normal_normalize c) fun v => (hs v).trans (sc_normalize c v).symm
  refine ⟨hp, ?_⟩
  rw [ofKey_degree, degree_normalize, hd, hp.negSum_eq]

private theorem sc_eq_zero_of_coeff {ts : List (ℕ × Literal ℕ)} (h : ∀ t ∈ ts, t.1 = 0) (v : ℕ) :
    sc ts v = 0 ∧ negSum ts = 0 := by
  induction ts with
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    obtain ⟨ih1, ih2⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    obtain ⟨a, w, b⟩ := t
    have ha : a = 0 := h _ List.mem_cons_self
    subst ha
    cases b <;> simp [termCoeff, ih1, ih2]

/-- The canonical form `⟨#[], 0⟩` of `0 ≥ 0` is the normal form of a constraint of degree `0`
whose coefficients are all `0`. -/
private theorem rep_zero {E : List (ℕ × Literal ℕ)} (h : ∀ t ∈ E, t.1 = 0) :
    Key.Rep ⟨#[], 0⟩ (normalize ⟨E, 0⟩) :=
  rep_normalize ⟨List.Pairwise.nil, by simp⟩ (fun v => ((sc_eq_zero_of_coeff h v).1).symm)
    (by simp [(sc_eq_zero_of_coeff h 0).2])

private theorem sum_coeff_foldl (l : List KTerm) (a : ℕ) :
    l.foldl (· + ·.coeff) a = a + coeffSum (l.map tk) := by
  induction l generalizing a with
  | nil => simp
  | cons t l ih =>
    rw [List.foldl_cons, ih]
    simp
    omega

private theorem fadd_spec {k k' : Key} {c d : PBConstr} (hk : k.WF) (hk' : k'.WF)
    (h : k.Rep c.normalize) (h' : k'.Rep d.normalize)
    (hc : (c.terms.map termVar).Nodup) (hd : (d.terms.map termVar).Nodup) :
    (fadd k k').WF ∧ (fadd k k').Rep (c.add d) := by
  have he : (Array.mkEmpty (k.terms.size + k'.terms.size) : Array KTerm).toList = [] := rfl
  have hm := mergeTerms_spec k.terms k'.terms 0 0 (.mkEmpty (k.terms.size + k'.terms.size)) 0
    ⟨List.Pairwise.nil, by simpa using hk.1, by simpa using hk'.1, fun t ht => by
      simp only [he, List.drop_zero, List.nil_append, List.mem_append] at ht
      exact ht.elim (hk.2 t) (hk'.2 t), by simp⟩
  simp only [MergeOut, List.drop_zero, he, List.map_nil, sc_nil, negSum_nil, zero_add] at hm
  obtain ⟨h1, h2, h3, h4⟩ := hm
  refine ⟨⟨h1, h2⟩, rep_normalize ⟨h1, h2⟩ (fun v => by
      dsimp only [fadd, PBConstr.add]
      rw [h3, sc_append, ← ofKey_terms, h.1.sc_eq, sc_normalize, ← ofKey_terms, h'.1.sc_eq,
        sc_normalize]) ?_⟩
  have e1 := h.1.negSum_eq.trans (negSum_normalize_of_nodup hc)
  have e2 := h'.1.negSum_eq.trans (negSum_normalize_of_nodup hd)
  have hd1 : k.degree = c.degree := h.2.trans (degree_normalize_of_nodup hc)
  have hd2 : k'.degree = d.degree := h'.2.trans (degree_normalize_of_nodup hd)
  simp only [fadd, negSum_append, ofKey_terms, hd1, hd2] at *
  omega

private theorem sc_map_mul (m : ℕ) (ts : List (ℕ × Literal ℕ)) (v : ℕ) :
    sc (ts.map fun t => (m * t.1, t.2)) v = m * sc ts v := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨a, w, b⟩ := t
    by_cases h : w = v <;> cases b <;> simp [termCoeff, h, ih] <;> ring

private theorem int_toNat_nat_mul (m : ℕ) (z : ℤ) : ((m : ℤ) * z).toNat = m * z.toNat := by
  cases z with
  | ofNat n => exact_mod_cast Int.toNat_natCast (m * n)
  | negSucc n =>
    simp [Int.toNat_of_nonpos
      (Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg m) (Int.negSucc_lt_zero n).le)]

/-- Mapping a variable-preserving, positivity-preserving transform over a well-formed canonical
form preserves `Key.WF`. -/
private theorem Key.WF.map_var {k : Key} {f : KTerm → KTerm} {d : ℕ} (hk : k.WF)
    (hv : ∀ t, (f t).var = t.var) (hc : ∀ t ∈ k.terms.toList, 0 < (f t).coeff) :
    Key.WF ⟨k.terms.map f, d⟩ :=
  ⟨by simpa [List.pairwise_map, hv] using hk.1, fun t ht => by
    obtain ⟨u, hu, rfl⟩ := by simpa [Array.toList_map] using ht
    exact hc u (Array.mem_def.1 hu)⟩

private theorem fmul_spec {k : Key} {c : PBConstr} (hk : k.WF) (h : k.Rep c.normalize) (m : ℕ) :
    (fmul k m).WF ∧ (fmul k m).Rep (c.mul m) := by
  unfold fmul PBConstr.mul
  split
  · subst ‹m = 0›
    exact ⟨⟨List.Pairwise.nil, by simp⟩, by
      simpa using rep_zero (E := c.terms.map fun t => (0 * t.1, t.2))
        (List.forall_mem_map.2 fun _ _ => by simp)⟩
  · rename_i hm
    have hw := hk.map_var (f := fun t => { t with coeff := m * t.coeff }) (d := m * k.degree)
      (fun _ => rfl) (fun u hu => Nat.mul_pos (by omega) (hk.2 u hu))
    have hmap : ((k.terms.map fun t => { t with coeff := m * t.coeff }).toList.map tk) =
        (k.terms.toList.map tk).map fun t => (m * t.1, t.2) := by
      simp [List.map_map, Function.comp_def, tk]
    refine ⟨hw, rep_normalize hw (fun v => by
        dsimp only
        rw [hmap, sc_map_mul, sc_map_mul, ← ofKey_terms, h.1.sc_eq, sc_normalize]) ?_⟩
    dsimp only
    rw [hmap, negSum_map_mul, negSum_map_mul, ← ofKey_terms, h.1.negSum_eq, ← ofKey_degree, h.2,
      degree_normalize, ← int_toNat_nat_mul]
    congr 1
    push_cast
    ring

private theorem fdiv_spec {k : Key} {c : PBConstr} (hk : k.WF) (hn : k.Rep c.normalize) {m : ℕ}
    (hm : 0 < m) : (fdiv k m).WF ∧ (fdiv k m).Rep (c.div m) := by
  have hw : (fdiv k m).WF :=
    hk.map_var (fun _ => rfl) fun u hu => Nat.div_pos (by have := hk.2 u hu; omega) hm
  refine ⟨hw, rep_normalize_of_perm hw ?_ (congrArg (ceilDiv · m) hn.2)⟩
  simpa [fdiv, List.map_map, Function.comp_def, tk] using hn.1.map (fun t => (ceilDiv t.1 m, t.2))

private theorem fsat_spec {k : Key} {c : PBConstr} (hk : k.WF) (hn : k.Rep c.normalize) :
    (fsat k).WF ∧ (fsat k).Rep c.saturate := by
  by_cases h0 : k.degree = 0
  · refine ⟨by simp [fsat, h0, Key.WF], ?_⟩
    simp only [fsat, h0, ↓reduceIte, PBConstr.saturate, ← hn.2, ofKey_degree]
    exact rep_zero (List.forall_mem_map.2 fun _ _ => by simp)
  · have hfsat : fsat k = ⟨k.terms.map fun t =>
        if t.coeff ≤ k.degree then t else { t with coeff := k.degree }, k.degree⟩ := by
      simp only [fsat, h0, ↓reduceIte]
      split
      · rename_i hall
        cases k
        congr 1
        exact Array.ext (by simp) fun i hi _ => by
          simp [of_decide_eq_true (Array.all_eq_true_iff_forall_mem.1 hall _
            (Array.getElem_mem hi))]
      · rfl
    rw [hfsat]
    have hw := hk.map_var
      (f := fun t => if t.coeff ≤ k.degree then t else { t with coeff := k.degree })
      (d := k.degree) (fun t => by split <;> rfl) fun u hu => by
        grind [hk.2 u hu]
    refine ⟨hw, rep_normalize_of_perm hw (List.Perm.trans (List.Perm.of_eq ?_)
      (hn.1.map (fun t => (min t.1 c.normalize.degree, t.2)))) hn.2⟩
    simp only [Array.toList_map, List.map_map, ofKey_terms]
    refine List.map_congr_left fun t _ => ?_
    simp only [← hn.2, ofKey_degree, Function.comp_def, tk]
    by_cases ht : t.coeff ≤ k.degree
    · simp [ht]
    · simp [ht, Nat.min_eq_right (by omega : k.degree ≤ t.coeff)]

private theorem fweaken_spec {k : Key} {c : PBConstr} (hk : k.WF) (hn : k.Rep c.normalize)
    (v : ℕ) : (fweaken k v).WF ∧ (fweaken k v).Rep (c.weaken v) := by
  have hw : (fweaken k v).WF :=
    ⟨by simpa [fweaken] using hk.1.filter _, fun t ht => by
      simp only [fweaken, Array.toList_filter, List.mem_filter] at ht
      exact hk.2 t ht.1⟩
  have hflt : ∀ p : KTerm → Bool, ∀ q : ℕ × Literal ℕ → Bool, (∀ t, q (tk t) = p t) →
      (k.terms.filter p).toList.map tk = (k.terms.toList.map tk).filter q := fun p q hpq => by
    rw [Array.toList_filter, List.filter_map]
    simp [Function.comp_def, hpq]
  refine ⟨hw, rep_normalize_of_perm hw ?_ ?_⟩
  · rw [fweaken]
    dsimp only
    rw [hflt (·.var != v) (termVar · != v) fun _ => rfl]
    exact hn.1.filter (termVar · != v)
  · simp only [fweaken, ← Array.foldl_toList, sum_coeff_foldl, zero_add, ← hn.2]
    rw [hflt (·.var == v) (termVar · == v) fun _ => rfl]
    exact congrArg (k.degree - ·) (hn.1.filter (termVar · == v)).coeffSum_eq


/-! ### `keyOf` -/

/-- The terms of a constraint in normal form, sorted by variable as `keyOfParsed` sorts them,
form a well-formed canonical form of it. -/
private theorem sortKey_spec {E : PBConstr} (hE : Normal E.terms) :
    Key.WF ⟨(E.terms.toArray.map kt).qsort (fun a b => a.var < b.var), E.degree⟩ ∧
      Key.Rep ⟨(E.terms.toArray.map kt).qsort (fun a b => a.var < b.var), E.degree⟩ E := by
  have hp : ((E.terms.toArray.map kt).qsort (fun a b => a.var < b.var)).toList.Perm
      (E.terms.toArray.map kt).toList := Array.perm_iff_toList_perm.1 Array.qsort_perm
  have hs := Array.pairwise_qsort (xs := E.terms.toArray.map kt) (lt := fun a b => a.var < b.var)
    (fun _ _ => by grind) (fun _ _ _ => by grind)
  have hp' : ((E.terms.toArray.map kt).qsort (fun a b => a.var < b.var)).toList.map tk
      |>.Perm E.terms := by simpa [List.map_map, Function.comp_def] using hp.map tk
  have hnd : (((E.terms.toArray.map kt).qsort (fun a b => a.var < b.var)).toList.map
      (·.var)).Nodup := by
    simpa [List.map_map, Function.comp_def] using (hp'.map termVar).nodup_iff.2 hE.1
  refine ⟨⟨(hs.and (List.pairwise_map.1 hnd)).imp (by grind), fun t ht => ?_⟩, hp', rfl⟩
  simpa using hE.2 (tk t) (hp'.mem_iff.1 (List.mem_map_of_mem ht))

/-- The first loop of `keyOf`: the linear form with the positions of its variables
(`Cslib.Logic.PL.PBConstr.linStep`), and the degree less the constants of the negative
literals. -/
private def keyStep (t : ℕ × Literal ℕ) (s : PBConstr.LinAcc × ℤ) :
    PBConstr.LinAcc × ℤ :=
  (PBConstr.linStep t s.1, if termPos t then s.2 else s.2 - t.1)

/-- The second loop of `keyOf`: the terms of the linear form, and the degree. -/
private def keyStep2 (e : ℕ × ℤ) (s : ℤ × Array KTerm) : ℤ × Array KTerm :=
  match entryTerm e with
  | some t => (if termPos t then s.1 else s.1 - e.2, s.2.push (kt t))
  | none => s

private theorem keyOf_eq_foldl (c : PBConstr) : keyOf c =
    let s := c.terms.foldl (fun s t => keyStep t s) (⟨∅, #[]⟩, c.degree)
    let r := s.1.entries.foldl (fun r e => keyStep2 e r) (s.2, #[])
    ⟨r.2.qsort fun a b => a.var < b.var, r.1.toNat⟩ := by
  have hf1 : (fun (t : ℕ × Literal ℕ) (r : PBConstr.LinAcc × ℤ) =>
      (if (!termPos t) = true then pure (.yield (PBConstr.linStep t r.1, r.2 - t.1))
       else pure (.yield (PBConstr.linStep t r.1, r.2)) : Id (ForInStep _))) =
      fun t s => pure (.yield (keyStep t s)) :=
    funext fun t => funext fun s => by cases ht : termPos t <;> simp [keyStep, ht]
  have hf2 : (fun (e : ℕ × ℤ) (s : ℤ × Array KTerm) =>
      if e.2 > 0 then (pure (.yield (s.1, s.2.push ⟨e.1, true, e.2.toNat⟩)) : Id (ForInStep _))
      else if e.2 < 0 then pure (.yield (s.1 - e.2, s.2.push ⟨e.1, false, (-e.2).toNat⟩))
      else pure (.yield s)) = fun e s => pure (.yield (keyStep2 e s)) :=
    funext fun e => funext fun s => by
      unfold keyStep2 entryTerm
      by_cases h1 : 0 < e.2
      · simp [h1, kt]
      · by_cases h2 : e.2 < 0 <;> simp [h1, h2, kt]
  unfold keyOf
  simp only [Id.run]
  rw [show (forIn c.terms _ _) = pure (c.terms.foldl (fun s t => keyStep t s) (⟨∅, #[]⟩, c.degree))
    from by rw [hf1, List.forIn_pure_yield_eq_foldl]]
  simp only [pure_bind]
  rw [hf2, Array.forIn_pure_yield_eq_foldl]
  rfl

/-- The first loop of `keyOf` builds the linear form of `Cslib.Logic.PL.PBConstr.insertCoeff`, in
the order of the terms. -/
private theorem keyStep_foldl (ts : List (ℕ × Literal ℕ)) (s : PBConstr.LinAcc × ℤ)
    (L : List (ℕ × ℤ)) (h : PBConstr.LinAcc.Rep s.1 L) :
    PBConstr.LinAcc.Rep (ts.foldl (fun s t => keyStep t s) s).1
      (ts.foldl (fun L t => insertCoeff (termVar t) (termCoeff t) L) L) ∧
      (ts.foldl (fun s t => keyStep t s) s).2 = s.2 - negSum ts := by
  induction ts generalizing s L with
  | nil => exact ⟨h, by simp [negSum]⟩
  | cons t ts ih =>
    obtain ⟨ih1, ih2⟩ := ih (keyStep t s) _ (h.linStep t)
    refine ⟨ih1, ?_⟩
    rw [List.foldl_cons, ih2]
    simp only [keyStep, negSum, List.map_cons, List.sum_cons, Nat.cast_add]
    split <;> push_cast <;> ring

private theorem insertCoeff_foldl (ts : List (ℕ × Literal ℕ)) (L : List (ℕ × ℤ))
    (hL : (L.map (·.1)).Nodup) :
    ((ts.foldl (fun L t => insertCoeff (termVar t) (termCoeff t) L) L).map (·.1)).Nodup ∧
      ∀ v, lc (ts.foldl (fun L t => insertCoeff (termVar t) (termCoeff t) L) L) v =
        lc L v + sc ts v := by
  induction ts generalizing L with
  | nil => exact ⟨hL, fun v => by simp [sc_nil]⟩
  | cons t ts ih =>
    obtain ⟨ih1, ih2⟩ := ih _ (nodup_map_fst_insertCoeff hL)
    refine ⟨ih1, fun v => ?_⟩
    rw [List.foldl_cons, ih2, lc_insertCoeff, sc_cons]
    ring

/-- The second loop of `keyOf` reads the terms of the linear form, as
`Cslib.Logic.PL.PBConstr.fromLinear` does. -/
private theorem keyStep2_foldl (L : List (ℕ × ℤ)) (r : ℤ × Array KTerm) :
    (L.foldl (fun r e => keyStep2 e r) r).2.toList = r.2.toList ++ (L.filterMap entryTerm).map kt ∧
      (L.foldl (fun r e => keyStep2 e r) r).1 = r.1 + negMass L := by
  induction L generalizing r with
  | nil => simp [negMass]
  | cons e L ih =>
    obtain ⟨ih1, ih2⟩ := ih (keyStep2 e r)
    rw [List.foldl_cons, ih1, ih2]
    simp only [negMass, List.map_cons, List.sum_cons, List.filterMap_cons, keyStep2, entryTerm]
    split_ifs <;> simp <;> omega

/-- `Cslib.Logic.PL.VeriPB.Elab.keyOf` computes a well-formed canonical form of the normal form. -/
theorem keyOf_spec (c : PBConstr) : (keyOf c).WF ∧ (keyOf c).Rep c.normalize := by
  obtain ⟨hrep, hd⟩ := keyStep_foldl c.terms (⟨∅, #[]⟩, c.degree) [] PBConstr.LinAcc.Rep.empty
  obtain ⟨hnd, hlc⟩ := insertCoeff_foldl c.terms [] (by simp)
  set L := c.terms.foldl (fun L t => insertCoeff (termVar t) (termCoeff t) L) []
  set s := c.terms.foldl (fun s t => keyStep t s) (⟨∅, #[]⟩, (c.degree : ℤ))
  obtain ⟨h1, h2⟩ := keyStep2_foldl s.1.entries.toList (s.2, #[])
  have hE : Normal (fromLinear L ((c.degree : ℤ) - negSum c.terms)).terms :=
    ⟨nodup_termVar_fromLinear hnd _, fun _ ht => pos_of_mem_fromLinear ht⟩
  have hkey : keyOf c = ⟨(fromLinear L ((c.degree : ℤ) - negSum c.terms)).terms.toArray.map kt
      |>.qsort (fun a b => a.var < b.var),
      (fromLinear L ((c.degree : ℤ) - negSum c.terms)).degree⟩ := by
    rw [keyOf_eq_foldl]
    dsimp only
    rw [← Array.foldl_toList,
      show (s.1.entries.toList.foldl (fun r e => keyStep2 e r) (s.2, #[])).2 =
        (fromLinear L ((c.degree : ℤ) - negSum c.terms)).terms.toArray.map kt from
        Array.ext' (by
          rw [h1, hrep.entries_toList]
          simp [fromLinear]),
      h2, hd, hrep.entries_toList]
    rfl
  rw [hkey]
  obtain ⟨hw, hr⟩ := sortKey_spec hE
  have hp := hE.perm_of_sc (normal_normalize c) fun v => by simp [fromLinear, hlc]
  refine ⟨hw, hr.perm hp ?_⟩
  simp [degree_normalize, ← hp.negSum_eq, fromLinear]

/-- A well-formed canonical form of a constraint is the one `keyOf` computes. -/
theorem eq_keyOf {k : Key} {c : PBConstr} (hk : k.WF) (h : k.Rep c) : k = keyOf c := by
  have ⟨h1, h2⟩ := keyOf_spec c
  have hp := normalize_perm (h.normal hk)
  exact Key.ext_of_rep hk h1 h (h2.perm hp.1 hp.2)

/-! ### Main results -/

/-- `keyOf` of a constraint in normal form, as the parser produces, is `keyOfParsed`. -/
theorem keyOfParsed_eq {c : PBConstr} (hc : Normal c.terms) : keyOfParsed c = keyOf c :=
  have h := sortKey_spec (E := c) hc
  eq_keyOf h.1 h.2

/-- On a constraint in normal form, as the parser produces, `normalizeParsed` is the kernel's
normalization (`Cslib.Logic.PL.PBConstr.normalize`). -/
theorem normalizeParsed_eq {c : PBConstr} (hc : Normal c.terms) :
    normalizeParsed c = c.normalize :=
  (normalize_of_nodup hc.1 hc.2).symm

/-- On a constraint in normal form, as the parser produces, `negateParsed` is the kernel's
negation (`Cslib.Logic.PL.PBConstr.negate`). -/
theorem negateParsed_eq {c : PBConstr} (hc : Normal c.terms) : negateParsed c = c.negate := by
  rw [negate, normalize_of_nodup hc.1 hc.2, negateParsed]
  simp [coeffSum, List.map_reverse, List.sum_reverse]

/-- Addition in canonical form is the kernel's (`Cslib.Logic.PL.PBConstr.add`), on constraints
whose terms are on distinct variables. -/
theorem fadd_keyOf {c d : PBConstr} (hc : (c.terms.map termVar).Nodup)
    (hd : (d.terms.map termVar).Nodup) :
    fadd (keyOf c) (keyOf d) = keyOf (c.add d) :=
  have h := fadd_spec (keyOf_spec c).1 (keyOf_spec d).1 (keyOf_spec c).2 (keyOf_spec d).2 hc hd
  eq_keyOf h.1 h.2

/-- Multiplication in canonical form is the kernel's (`Cslib.Logic.PL.PBConstr.mul`). -/
theorem fmul_keyOf (c : PBConstr) (m : ℕ) : fmul (keyOf c) m = keyOf (c.mul m) :=
  have h := fmul_spec (keyOf_spec c).1 (keyOf_spec c).2 m
  eq_keyOf h.1 h.2

/-- Division in canonical form is the kernel's (`Cslib.Logic.PL.PBConstr.div`), by a positive
divisor. -/
theorem fdiv_keyOf (c : PBConstr) {m : ℕ} (hm : 0 < m) : fdiv (keyOf c) m = keyOf (c.div m) :=
  have h := fdiv_spec (keyOf_spec c).1 (keyOf_spec c).2 hm
  eq_keyOf h.1 h.2

/-- Saturation in canonical form is the kernel's (`Cslib.Logic.PL.PBConstr.saturate`). -/
theorem fsat_keyOf (c : PBConstr) : fsat (keyOf c) = keyOf c.saturate :=
  have h := fsat_spec (keyOf_spec c).1 (keyOf_spec c).2
  eq_keyOf h.1 h.2

/-- Weakening in canonical form is the kernel's (`Cslib.Logic.PL.PBConstr.weaken`). -/
theorem fweaken_keyOf (c : PBConstr) (v : ℕ) : fweaken (keyOf c) v = keyOf (c.weaken v) :=
  have h := fweaken_spec (keyOf_spec c).1 (keyOf_spec c).2 v
  eq_keyOf h.1 h.2

/-- `litKey` is the canonical form of the literal axiom (`Cslib.Logic.PL.PBConstr.litAxiom`). -/
theorem litKey_eq (l : Literal ℕ) : litKey l = keyOf (litAxiom l) :=
  eq_keyOf ⟨by simp [litKey], by simp [litKey]⟩ ⟨by simp [litKey, litAxiom, ofKey], rfl⟩

/-- The constraint of a canonical form has the satisfying assignments of the constraint. -/
theorem holds_ofKey_keyOf (σ : ℕ → Bool) (c : PBConstr) :
    (ofKey (keyOf c)).Holds σ ↔ c.Holds σ := by
  rw [← holds_normalize σ c]
  unfold Holds lhs
  rw [((keyOf_spec c).2.1.map _).sum_eq, (keyOf_spec c).2.2]

/-- `keyOf` inverts `ofKey` on well-formed canonical forms. -/
theorem keyOf_ofKey {k : Key} (hk : k.WF) : keyOf (ofKey k) = k :=
  (eq_keyOf hk ⟨List.Perm.refl _, rfl⟩).symm

/-- Canonical forms are those of the normal forms. -/
theorem keyOf_normalize (c : PBConstr) : keyOf c.normalize = keyOf c :=
  (eq_keyOf (keyOf_spec c).1 (keyOf_spec c).2).symm

/-- Two constraints have the same canonical form exactly when their normal forms agree up to the
order of their terms. -/
theorem keyOf_eq_keyOf_iff {c d : PBConstr} : keyOf c = keyOf d ↔
    c.normalize.terms.Perm d.normalize.terms ∧ c.normalize.degree = d.normalize.degree := by
  constructor
  · intro h
    have h1 := (keyOf_spec c).2
    have h2 := (keyOf_spec d).2
    rw [h] at h1
    exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩
  · rintro ⟨hp, hd⟩
    exact (eq_keyOf (keyOf_spec c).1 ((keyOf_spec c).2.perm hp hd)).trans (keyOf_normalize d)

/-- A canonical form is a contradiction exactly when the normal form is. -/
theorem isContradiction_keyOf (c : PBConstr) :
    (keyOf c).isContradiction = decide c.normalize.IsContradiction := by
  have h := (keyOf_spec c).2
  unfold Key.isContradiction
  rw [← Array.foldl_toList, sum_coeff_foldl, zero_add, ← ofKey_terms, h.1.coeffSum_eq,
    ← ofKey_degree, h.2]
  rfl


end Cslib.Logic.PL.VeriPB.Elab
