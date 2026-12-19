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
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    simp [ih h.2, Ne.symm h.1]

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

private theorem sc_tk_cons (t : KTerm) (ts : List KTerm) (v : ℕ) :
    sc ((t :: ts).map tk) v = (if t.var = v then (if t.pos then (t.coeff : ℤ) else -t.coeff)
      else 0) + sc (ts.map tk) v := by
  rw [List.map_cons, sc_cons]
  rfl

private theorem negSum_tk_cons (t : KTerm) (ts : List KTerm) :
    negSum ((t :: ts).map tk) = (if t.pos then 0 else t.coeff) + negSum (ts.map tk) := by
  obtain ⟨v, b, a⟩ := t
  cases b <;> simp [negSum, tk, termPos]

private theorem toList_drop_of_lt {x : Array KTerm} {i : ℕ} (h : i < x.size) :
    x.toList.drop i = x[i] :: x.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp

private theorem toList_drop_of_le {x : Array KTerm} {i : ℕ} (h : ¬ i < x.size) :
    x.toList.drop i = [] :=
  List.drop_eq_nil_of_le (by
    simp only [Array.length_toList]
    omega)

/-- The invariant of `Cslib.Logic.PL.VeriPB.Elab.mergeTerms`: the terms merged so far and the two
remaining lists are sorted strictly by variable, with positive coefficients, and the merged terms
come before the remaining ones. -/
private def MergeInv (out X Y : List KTerm) : Prop :=
  out.Pairwise (·.var < ·.var) ∧ X.Pairwise (·.var < ·.var) ∧ Y.Pairwise (·.var < ·.var) ∧
    (∀ t ∈ out ++ X ++ Y, 0 < t.coeff) ∧ ∀ a ∈ out, ∀ b ∈ X ++ Y, a.var < b.var

/-- Appending a term `t` to the merged terms keeps the invariant, when it comes after them and
before the remaining terms. -/
private theorem MergeInv.push {out X Y X' Y' : List KTerm} (h : MergeInv out X Y) {t : KTerm}
    (hX : X' ⊆ X) (hY : Y' ⊆ Y) (hX' : X'.Pairwise (·.var < ·.var))
    (hY' : Y'.Pairwise (·.var < ·.var)) (ht : 0 < t.coeff)
    (hlo : ∀ a ∈ out, a.var < t.var) (hhi : ∀ b ∈ X' ++ Y', t.var < b.var) :
    MergeInv (out ++ [t]) X' Y' := by
  obtain ⟨h1, -, -, h4, h5⟩ := h
  refine ⟨List.pairwise_append.2 ⟨h1, List.pairwise_singleton _ _, fun a ha b hb =>
      List.mem_singleton.1 hb ▸ hlo a ha⟩,
    hX', hY', fun u hu => by grind, fun a ha b hb => by grind⟩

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

private theorem MergeInv.pushBoth {out X Y : List KTerm} {p q w : KTerm}
    (h : MergeInv out (p :: X) (q :: Y)) (hv : p.var = q.var) (hwv : w.var = p.var)
    (hwc : 0 < w.coeff) : MergeInv (out ++ [w]) X Y :=
  let hX := List.pairwise_cons.1 h.2.1
  let hY := List.pairwise_cons.1 h.2.2.1
  h.push (List.subset_cons_self _ _) (List.subset_cons_self _ _) hX.2 hY.2 hwc
    (fun a ha => hwv ▸ h.2.2.2.2 a ha p (by simp))
    fun b hb => (List.mem_append.1 hb).elim (fun hb => hwv ▸ hX.1 b hb)
      (fun hb => hwv ▸ hv ▸ hY.1 b hb)

private theorem MergeOut.symm {r : Array KTerm × ℕ} {out X Y : List KTerm} {dec : ℕ}
    (h : MergeOut r out X Y dec) : MergeOut r out Y X dec :=
  ⟨h.1, h.2.1, fun v => (h.2.2.1 v).trans (by ac_rfl), h.2.2.2.trans (by ac_rfl)⟩

private theorem MergeOut.pushLeft {r : Array KTerm × ℕ} {out X Y : List KTerm} {p : KTerm}
    {dec : ℕ} (h : MergeInv out (p :: X) Y) (hY : ∀ b ∈ Y, p.var < b.var)
    (ih : MergeInv (out ++ [p]) X Y → MergeOut r (out ++ [p]) X Y dec) :
    MergeOut r out (p :: X) Y dec := by
  let hX := List.pairwise_cons.1 h.2.1
  obtain ⟨r1, r2, r3, r4⟩ := ih (h.push (List.subset_cons_self _ _) (List.Subset.refl _)
    hX.2 h.2.2.1 (h.2.2.2.1 p (by simp))
    (fun a ha => h.2.2.2.2 a ha p (by simp))
    fun b hb => (List.mem_append.1 hb).elim (hX.1 b) (hY b))
  refine ⟨r1, r2, fun v => ?_, ?_⟩
  · simp [r3 v]
    omega
  · simp only [List.map_append, negSum_append, negSum_tk_cons, List.map_nil, negSum_nil] at r4 ⊢
    omega

private theorem MergeOut.pushRight {r : Array KTerm × ℕ} {out X Y : List KTerm} {q : KTerm}
    {dec : ℕ} (h : MergeInv out X (q :: Y)) (hX : ∀ b ∈ X, q.var < b.var)
    (ih : MergeInv (out ++ [q]) X Y → MergeOut r (out ++ [q]) X Y dec) :
    MergeOut r out X (q :: Y) dec :=
  (MergeOut.pushLeft h.symm hX fun h' => (ih h'.symm).symm).symm

private theorem MergeOut.mergeSame {r : Array KTerm × ℕ} {out X Y : List KTerm} {p q : KTerm}
    {dec : ℕ} (h : MergeInv out (p :: X) (q :: Y)) (hpq : ¬ p.var < q.var) (hqp : ¬ q.var < p.var)
    (hpos : (p.pos == q.pos) = true)
    (ih : MergeInv (out ++ [⟨p.var, p.pos, p.coeff + q.coeff⟩]) X Y →
      MergeOut r (out ++ [⟨p.var, p.pos, p.coeff + q.coeff⟩]) X Y dec) :
    MergeOut r out (p :: X) (q :: Y) dec := by
  have hv : p.var = q.var := by omega
  have hs : p.pos = q.pos := by simpa using hpos
  obtain ⟨r1, r2, r3, r4⟩ := ih (h.pushBoth hv rfl (Nat.add_pos_left (h.2.2.2.1 p (by simp)) _))
  refine ⟨r1, r2, fun v => ?_, ?_⟩
  · have := r3 v
    simp only [List.map_append, sc_append, sc_tk_cons, List.map_nil, sc_nil, hv, hs,
      add_zero] at this ⊢
    by_cases hq : q.var = v <;> cases hqp' : q.pos <;> simp [hq, hqp'] at this ⊢ <;> omega
  · simp only [List.map_append, negSum_append, negSum_tk_cons, List.map_nil, negSum_nil, hs,
      add_zero] at r4 ⊢
    cases hqp' : q.pos <;> simp [hqp'] at r4 ⊢ <;> omega

/-- The step of `Cslib.Logic.PL.VeriPB.Elab.mergeTerms` on heads `p` and `q` of one variable with
opposite signs and `q.coeff < p.coeff`: `p` survives with `p.coeff - q.coeff`, and `q.coeff` goes
into the degree decrement. -/
private theorem MergeOut.cancelLeft {r : Array KTerm × ℕ} {out X Y : List KTerm} {p q : KTerm}
    {dec : ℕ} (h : MergeInv out (p :: X) (q :: Y)) (hpq : ¬ p.var < q.var) (hqp : ¬ q.var < p.var)
    (hpos : ¬ (p.pos == q.pos) = true) (hlt : q.coeff < p.coeff)
    (ih : MergeInv (out ++ [⟨p.var, p.pos, p.coeff - q.coeff⟩]) X Y →
      MergeOut r (out ++ [⟨p.var, p.pos, p.coeff - q.coeff⟩]) X Y (dec + q.coeff)) :
    MergeOut r out (p :: X) (q :: Y) dec := by
  have hv : p.var = q.var := by omega
  have hs : p.pos = !q.pos := by cases hp : p.pos <;> cases hq : q.pos <;> simp_all
  obtain ⟨r1, r2, r3, r4⟩ := ih (h.pushBoth hv rfl (Nat.sub_pos_of_lt hlt))
  refine ⟨r1, r2, fun v => ?_, ?_⟩
  · have := r3 v
    simp only [List.map_append, sc_append, sc_tk_cons, List.map_nil, sc_nil, hv, hs,
      add_zero] at this ⊢
    by_cases hq : q.var = v <;> cases hqp' : q.pos <;> simp [hq, hqp'] at this ⊢ <;> omega
  · simp only [List.map_append, negSum_append, negSum_tk_cons, List.map_nil, negSum_nil, hs,
      add_zero] at r4 ⊢
    cases hqp' : q.pos <;> simp [hqp'] at r4 ⊢ <;> omega

private theorem MergeOut.dropCancel {r : Array KTerm × ℕ} {out X Y : List KTerm} {p q : KTerm}
    {dec : ℕ} (h : MergeInv out (p :: X) (q :: Y)) (hpq : ¬ p.var < q.var) (hqp : ¬ q.var < p.var)
    (hpos : ¬ (p.pos == q.pos) = true) (hc : ¬ q.coeff < p.coeff) (hc' : ¬ p.coeff < q.coeff)
    (ih : MergeInv out X Y → MergeOut r out X Y (dec + p.coeff)) :
    MergeOut r out (p :: X) (q :: Y) dec := by
  have hv : p.var = q.var := by omega
  have hs : p.pos = !q.pos := by cases hp : p.pos <;> cases hq : q.pos <;> simp_all
  have he : p.coeff = q.coeff := by omega
  obtain ⟨r1, r2, r3, r4⟩ := ih ⟨h.1, (List.pairwise_cons.1 h.2.1).2,
    (List.pairwise_cons.1 h.2.2.1).2, fun t ht => h.2.2.2.1 t (by grind),
    fun a ha b hb => h.2.2.2.2 a ha b (by grind)⟩
  refine ⟨r1, r2, fun v => ?_, ?_⟩
  · have := r3 v
    simp only [sc_tk_cons, hv, hs, he] at this ⊢
    by_cases hq : q.var = v <;> cases q.pos <;> simp [hq] at this ⊢ <;> omega
  · simp only [negSum_tk_cons, hs, he] at r4 ⊢
    cases q.pos <;> simp at r4 ⊢ <;> omega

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
    exact MergeOut.mergeSame h hpq hqp hpos ih
  | case4 i j out dec hi hj p q hpq hqp hpos hc ih =>
    simp only [toList_drop_of_lt hi, toList_drop_of_lt hj, Array.toList_push] at h ih ⊢
    exact MergeOut.cancelLeft h hpq hqp hpos hc ih
  | case5 i j out dec hi hj p q hpq hqp hpos hc hc' ih =>
    simp only [toList_drop_of_lt hi, toList_drop_of_lt hj, Array.toList_push] at h ih ⊢
    exact (MergeOut.cancelLeft h.symm hqp hpq
      (fun h => hpos (beq_iff_eq.2 (beq_iff_eq.1 h).symm)) hc'
      fun h' => (ih h'.symm).symm).symm
  | case6 i j out dec hi hj p q hpq hqp hpos hc hc' ih =>
    simp only [toList_drop_of_lt hi, toList_drop_of_lt hj] at h ⊢
    exact MergeOut.dropCancel h hpq hqp hpos hc hc' ih
  | case7 i j out dec hi hj ih =>
    simp only [toList_drop_of_lt hi, toList_drop_of_le hj, Array.toList_push] at h ih ⊢
    exact MergeOut.pushLeft h (by simp) ih
  | case8 i j out dec hi hj ih =>
    simp only [toList_drop_of_le hi, toList_drop_of_lt hj, Array.toList_push] at h ih ⊢
    exact MergeOut.pushRight h (by simp) ih
  | case9 i j out dec hi hj =>
    simp only [toList_drop_of_le hi, toList_drop_of_le hj] at h ⊢
    exact ⟨h.1, fun t ht => h.2.2.2.1 t (by simp [ht]), fun v => by simp [sc_nil],
      by simp [negSum_nil]⟩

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

private theorem fmul_spec {k : Key} {c : PBConstr} (hk : k.WF) (h : k.Rep c.normalize) (m : ℕ) :
    (fmul k m).WF ∧ (fmul k m).Rep (c.mul m) := by
  unfold fmul PBConstr.mul
  split
  · subst ‹m = 0›
    exact ⟨⟨List.Pairwise.nil, by simp⟩, by
      simpa using rep_zero (E := c.terms.map fun t => (0 * t.1, t.2))
        (List.forall_mem_map.2 fun _ _ => by simp)⟩
  · rename_i hm
    have hw : Key.WF ⟨k.terms.map fun t => { t with coeff := m * t.coeff }, m * k.degree⟩ :=
      ⟨by simpa [List.pairwise_map] using hk.1, fun t ht => by
        simp only [Array.toList_map, List.mem_map] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        exact Nat.mul_pos (by omega) (hk.2 u hu)⟩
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

private theorem ceilDiv_pos {a k : ℕ} (ha : 0 < a) (hk : 0 < k) : 0 < ceilDiv a k :=
  Nat.div_pos (by omega) hk

private theorem fdiv_spec {k : Key} {c : PBConstr} (hk : k.WF) (hn : k.Rep c.normalize) {m : ℕ}
    (hm : 0 < m) : (fdiv k m).WF ∧ (fdiv k m).Rep (c.div m) := by
  have hw : (fdiv k m).WF :=
    ⟨by simpa [fdiv, List.pairwise_map] using hk.1, fun t ht => by
      simp only [fdiv, Array.toList_map, List.mem_map] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      exact ceilDiv_pos (hk.2 u hu) hm⟩
  refine ⟨hw, rep_normalize_of_perm hw ?_ (by
    rw [← hn.2]
    rfl)⟩
  simpa [fdiv, List.map_map, Function.comp_def, tk] using hn.1.map (fun t => (ceilDiv t.1 m, t.2))

private theorem fsat_spec {k : Key} {c : PBConstr} (hk : k.WF) (hn : k.Rep c.normalize) :
    (fsat k).WF ∧ (fsat k).Rep c.saturate := by
  unfold fsat PBConstr.saturate
  dsimp only
  split
  · rename_i h0
    refine ⟨⟨List.Pairwise.nil, by simp⟩, ?_⟩
    rw [← hn.2, ofKey_degree, h0]
    exact rep_zero (List.forall_mem_map.2 fun _ _ => by simp)
  · rename_i h0
    split
    · rename_i hall
      refine ⟨hk, rep_normalize_of_perm hk ?_ hn.2⟩
      have hid : (k.terms.toList.map tk).map (fun t => (min t.1 c.normalize.degree, t.2)) =
          k.terms.toList.map tk := by
        rw [List.map_map]
        refine List.map_congr_left fun u hu => ?_
        have := of_decide_eq_true (Array.all_eq_true_iff_forall_mem.1 hall u (Array.mem_def.2 hu))
        simp [← hn.2, tk, Nat.min_eq_left this]
      simpa [hid] using hn.1.map (fun t => (min t.1 c.normalize.degree, t.2))
    · have hw : Key.WF ⟨k.terms.map fun t =>
          if t.coeff ≤ k.degree then t else { t with coeff := k.degree }, k.degree⟩ :=
        ⟨by
          simpa [List.pairwise_map] using
            hk.1.imp fun {a b} hab => by split <;> split <;> exact hab,
         fun t ht => by
          obtain ⟨u, hu, rfl⟩ := by simpa [Array.toList_map] using ht
          split
          · exact hk.2 u (Array.mem_def.1 hu)
          · exact Nat.pos_of_ne_zero h0⟩
      refine ⟨hw, rep_normalize_of_perm hw (List.Perm.trans (List.Perm.of_eq ?_)
        (hn.1.map (fun t => (min t.1 c.normalize.degree, t.2)))) hn.2⟩
      simp only [Array.toList_map, List.map_map, ofKey_terms]
      refine List.map_congr_left fun t _ => ?_
      simp only [← hn.2, ofKey_degree, Function.comp_def, tk]
      split
      · simp [*]
      · simp [Nat.min_eq_right (by omega : k.degree ≤ t.coeff)]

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
      (E.terms.toArray.map kt).toList :=
    Array.perm_iff_toList_perm.1 Array.qsort_perm
  have hs := Array.pairwise_qsort (xs := E.terms.toArray.map kt) (lt := fun a b => a.var < b.var)
    (fun _ _ h1 h2 => Nat.lt_asymm (of_decide_eq_true h1) (of_decide_eq_true h2))
    (fun _ _ _ h1 h2 h3 =>
      Nat.not_le_of_gt (of_decide_eq_true h3)
        ((Nat.le_of_not_lt (h2 ∘ decide_eq_true)).trans (Nat.le_of_not_lt (h1 ∘ decide_eq_true))))
  have hp' : ((E.terms.toArray.map kt).qsort (fun a b => a.var < b.var)).toList.map tk
      |>.Perm E.terms := by
    simpa [List.map_map, Function.comp_def] using hp.map tk
  have hnd : (((E.terms.toArray.map kt).qsort (fun a b => a.var < b.var)).toList.map
      (·.var)).Nodup := by
    simpa [List.map_map, Function.comp_def] using (hp'.map termVar).nodup_iff.2 hE.1
  refine ⟨⟨?_, fun t ht => ?_⟩, hp', rfl⟩
  · refine (hs.and (List.pairwise_map.1 hnd)).imp ?_
    rintro a b ⟨h1, h2⟩
    simp only [decide_eq_true_eq] at h1
    omega
  · have := hE.2 (tk t) (hp'.mem_iff.1 (List.mem_map_of_mem ht))
    simpa using this

private theorem forIn_list_id {α β : Type} (l : List α) (init : β)
    (f : α → β → Id (ForInStep β)) (g : α → β → β) (h : ∀ a b, f a b = pure (.yield (g a b))) :
    forIn l init f = pure (l.foldl (fun b a => g a b) init) := by
  have : f = fun a b => pure (.yield (g a b)) := funext fun a => funext fun b => h a b
  subst this
  exact List.forIn_pure_yield_eq_foldl _ _

private theorem forIn_array_id {α β : Type} (l : Array α) (init : β)
    (f : α → β → Id (ForInStep β)) (g : α → β → β) (h : ∀ a b, f a b = pure (.yield (g a b))) :
    forIn l init f = pure (l.foldl (fun b a => g a b) init) := by
  have : f = fun a b => pure (.yield (g a b)) := funext fun a => funext fun b => h a b
  subst this
  exact Array.forIn_pure_yield_eq_foldl _ _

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
  unfold keyOf
  simp only [Id.run]
  rw [forIn_list_id _ _ _ keyStep (fun t s => by
    unfold keyStep
    cases termPos t <;> rfl)]
  generalize List.foldl (fun b a => keyStep a b) (⟨∅, #[]⟩, ↑c.degree) c.terms = s
  rw [pure_bind]
  rw [forIn_array_id _ _ _ keyStep2 (fun e s => by
    unfold keyStep2 entryTerm
    by_cases h1 : 0 < e.2
    · simp [h1, kt]
    · by_cases h2 : e.2 < 0
      · simp [h1, h2, kt]
      · simp [h1, h2])]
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
    rw [← Array.foldl_toList]
    have hL' : s.1.entries.toList = L := hrep.entries_toList
    have harr : (s.1.entries.toList.foldl (fun r e => keyStep2 e r) (s.2, #[])).2 =
        (fromLinear L ((c.degree : ℤ) - negSum c.terms)).terms.toArray.map kt := by
      apply Array.ext'
      rw [h1, hL']
      simp [fromLinear]
    rw [harr, h2, hd, hL']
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
