/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Core
import CslibFrontier.Foundations.Data.Array.QSort
import CslibFrontier.Logics.Propositional.PseudoBoolean.CuttingPlanes
import CslibFrontier.Logics.Propositional.PseudoBoolean.Fast
import Mathlib.Tactic.Ring
-- The proofs read the elaborator's private canonical forms and operations (`keyOf`, `fadd`, …).
import all CslibFrontier.Logics.Propositional.PseudoBoolean.Elaborate.Core
-- and the private lemmas on linear forms of the compiled kernel checker.
import all CslibFrontier.Logics.Propositional.PseudoBoolean.Fast

/-!
# The canonical forms of the VeriPB elaborator agree with the kernel

The elaborator (`Cslib.Logic.PL.VeriPB.Elab`) computes the constraints of `pol` steps in its own
canonical form, a private `Key`: the terms of the normal form sorted by variable, and the degree.
Its operations on canonical forms (`fadd`, which merges the sorted terms, `fmul`, `fdiv`, `fsat`,
`fweaken`) run in linear time, where the kernel's rules (`Cslib.Logic.PL.PBConstr.add`, …)
normalize in quadratic time. This file proves that they agree: on constraints in normal form,
each operation on canonical forms computes the canonical form of the kernel's result.

All results are private, since they are about the elaborator's private definitions, which they
read through `import all`; the proofs of faithfulness of the elaborator (#8782) use them the same
way.

## Main definitions

* `Key.WF k`: the terms of `k` are sorted strictly by variable and have positive coefficients.
* `Key.Rep k c`: `k` lists the terms of `c` in some order, with its degree.
* `Normal ts`: terms on distinct variables with positive coefficients, as the kernel's normal form
  (`Cslib.Logic.PL.PBConstr.normalize`) and the parser produce them.

## Main results

* `keyOf_spec`: `keyOf c` is a well-formed canonical form of `c.normalize`, and `eq_keyOf`: it is
  the only one.
* `fadd_keyOf`, `fmul_keyOf`, `fdiv_keyOf`, `fsat_keyOf`, `fweaken_keyOf`, `litKey_eq`: the
  operations on canonical forms are the kernel's rules, for constraints in normal form and, for
  `fdiv`, a positive divisor; `fadd` through `mergeTerms_spec`.
* `keyOfParsed_eq`: on a constraint in normal form, `keyOfParsed` is `keyOf`.
* `canon_perm`, `holds_canon`, `keyOf_ofKey`, `keyOf_normalize`, `keyOf_eq_keyOf_iff`,
  `isContradiction_keyOf`: `canon` is the normal form up to the order of terms, `keyOf` inverts
  `ofKey`, two constraints have the same canonical form exactly when their normal forms agree up
  to order, and `Key.isContradiction` is the kernel's test.

The kernel's results are characterized by signed coefficients: terms in normal form are
determined up to order by the signed coefficient of each variable (`Normal.perm_of_sc`), which
normalization keeps (`sc_normalize`), and the degree of the normal form is the degree less the
constants of the negative literals, plus those that remain (`degree_normalize`).

The rules are compared on constraints in normal form because the kernel's rules are not
invariant under normalizing their arguments: `x + ¬x ≥ 0` normalizes to `0 ≥ 0`, but its sum with
`2 x ≥ 2` is `2 x ≥ 1`, not `2 x ≥ 2`. The constraints the kernel's `pol` rule meets in the
clausal and `pol` fragment are in normal form: the results of rules are normalized, and that the
parser's constraints have positive coefficients on distinct variables is the parser invariant of
#8782, not proved here.
-/

-- The results are about the elaborator's private definitions, so they are private too; the proofs
-- of the elaborator's faithfulness read them through `import all`.
set_option linter.privateModule false

public section

namespace Cslib.Logic.PL.VeriPB.Elab

open PBConstr

/-! ### Signed coefficients -/

/-- The signed coefficient of the variable `v` in a list of terms: the sum of `a` over its terms
`a v` and of `-a` over its terms `a ¬v`. -/
private def sc (ts : List (ℕ × Literal ℕ)) (v : ℕ) : ℤ :=
  ((ts.filter (termVar · == v)).map termCoeff).sum

private theorem sc_nil (v : ℕ) : sc [] v = 0 := rfl

private theorem sc_cons (t : ℕ × Literal ℕ) (ts : List (ℕ × Literal ℕ)) (v : ℕ) :
    sc (t :: ts) v = (if termVar t = v then termCoeff t else 0) + sc ts v := by
  unfold sc
  by_cases h : termVar t = v <;> simp [h]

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

private theorem lc_insertCoeff (u : ℕ) (a : ℤ) (L : List (ℕ × ℤ)) (v : ℕ) :
    lc (insertCoeff u a L) v = lc L v + if u = v then a else 0 := by
  induction L with
  | nil => by_cases h : u = v <;> simp [insertCoeff, lc, h]
  | cons e L ih =>
    obtain ⟨w, b⟩ := e
    by_cases hw : w = u
    · subst hw
      by_cases h : w = v <;> simp [insertCoeff, lc, h]; ring
    · simp only [insertCoeff, hw, ↓reduceIte]
      unfold lc at ih ⊢
      by_cases h : w = v <;> simp [h, ih]; ring

private theorem lc_toLinear (ts : List (ℕ × Literal ℕ)) (v : ℕ) : lc (toLinear ts) v = sc ts v := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [sc_cons, toLinear, List.foldr_cons, ← toLinear, lc_insertCoeff, ih]
    ring

private theorem sc_filterMap_entryTerm (L : List (ℕ × ℤ)) (v : ℕ) :
    sc (L.filterMap entryTerm) v = lc L v := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨w, b⟩ := e
    have hl : lc ((w, b) :: L) v = (if w = v then b else 0) + lc L v := by
      unfold lc; by_cases h : w = v <;> simp [h]
    rw [hl, ← ih, List.filterMap_cons]
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [show entryTerm (w, b) = some ((-b).toNat, w, false) by simp [entryTerm, hb.not_gt, hb],
        sc_cons]
      by_cases h : w = v <;> simp [h, termCoeff]; omega
    · rw [show entryTerm (w, 0) = none by simp [entryTerm]]
      by_cases h : w = v <;> simp [h]
    · rw [show entryTerm (w, b) = some (b.toNat, w, true) by simp [entryTerm, hb], sc_cons]
      by_cases h : w = v <;> simp [h, termCoeff]; omega

private theorem negSum_filterMap_entryTerm (L : List (ℕ × ℤ)) :
    negSum (L.filterMap entryTerm) = negMass L := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    obtain ⟨w, b⟩ := e
    have hm : negMass ((w, b) :: L) = (-b).toNat + negMass L := by simp [negMass]
    rw [hm, ← ih, List.filterMap_cons]
    rcases lt_trichotomy b 0 with hb | rfl | hb
    · rw [show entryTerm (w, b) = some ((-b).toNat, w, false) by simp [entryTerm, hb.not_gt, hb]]
      simp [negSum]
    · rw [show entryTerm (w, 0) = none by simp [entryTerm]]; simp
    · rw [show entryTerm (w, b) = some (b.toNat, w, true) by simp [entryTerm, hb]]
      simp [negSum]; omega

/-- Normalization keeps the signed coefficients. -/
private theorem sc_normalize (c : PBConstr) (v : ℕ) : sc c.normalize.terms v = sc c.terms v := by
  rw [normalize, fromLinear]
  dsimp only
  rw [sc_filterMap_entryTerm, lc_toLinear]

/-- The degree of the normal form: the degree, less the constants moved out of the negative
literals, plus those of the negative literals that remain. -/
private theorem degree_normalize (c : PBConstr) :
    c.normalize.degree = ((c.degree : ℤ) - negSum c.terms + negSum c.normalize.terms).toNat := by
  rw [normalize, fromLinear]
  dsimp only
  rw [negSum_filterMap_entryTerm]

/-! ### Terms in normal form -/

/-- Terms in normal form: on distinct variables, with positive coefficients. -/
private def Normal (ts : List (ℕ × Literal ℕ)) : Prop :=
  (ts.map termVar).Nodup ∧ ∀ t ∈ ts, 0 < t.1

private theorem normal_normalize (c : PBConstr) : Normal c.normalize.terms :=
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
    rw [sc_cons, ih h.2]
    simp [Ne.symm h.1]

private theorem sc_of_mem {ts : List (ℕ × Literal ℕ)} (h : (ts.map termVar).Nodup)
    {t : ℕ × Literal ℕ} (ht : t ∈ ts) : sc ts (termVar t) = termCoeff t := by
  induction ts with
  | nil => simp at ht
  | cons s ts ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [sc_cons]
    rcases List.mem_cons.1 ht with rfl | ht
    · rw [sc_eq_zero h.1]; simp
    · have hne : termVar s ≠ termVar t := fun he => h.1 (he ▸ List.mem_map_of_mem ht)
      rw [ih h.2 ht]; simp [hne]

private theorem eq_of_termCoeff_eq {t u : ℕ × Literal ℕ} (ht : 0 < t.1) (hu : 0 < u.1)
    (hv : termVar t = termVar u) (hc : termCoeff t = termCoeff u) : t = u := by
  obtain ⟨a, v, b⟩ := t
  obtain ⟨a', v', b'⟩ := u
  simp only [termVar_mk] at hv
  subst hv
  cases b <;> cases b' <;> simp_all [termCoeff] <;> omega

/-- Terms in normal form are determined, up to their order, by their signed coefficients. -/
private theorem Normal.perm_of_sc {ts us : List (ℕ × Literal ℕ)} (hts : Normal ts)
    (hus : Normal us) (h : ∀ v, sc ts v = sc us v) : ts.Perm us := by
  have key : ∀ {ts us : List (ℕ × Literal ℕ)}, Normal ts → Normal us → (∀ v, sc ts v = sc us v) →
      ∀ t ∈ ts, t ∈ us := by
    intro ts us hts hus h t ht
    have h1 := (h (termVar t)).symm.trans (sc_of_mem hts.1 ht)
    by_cases hm : termVar t ∈ us.map termVar
    · obtain ⟨u, hu, hut⟩ := List.mem_map.1 hm
      rw [← hut, sc_of_mem hus.1 hu] at h1
      rw [← eq_of_termCoeff_eq (hus.2 u hu) (hts.2 t ht) hut h1]
      exact hu
    · rw [sc_eq_zero hm] at h1
      have := hts.2 t ht
      obtain ⟨a, v, b⟩ := t
      cases b <;> simp [termCoeff] at h1 <;> omega
  exact (List.perm_ext_iff_of_nodup hts.1.of_map hus.1.of_map).2 fun t =>
    ⟨key hts hus h t, key hus hts (fun v => (h v).symm) t⟩

/-! ### Canonical forms -/

/-- The term of a term of a canonical form. -/
private def tk (t : KTerm) : ℕ × Literal ℕ := (t.coeff, t.var, t.pos)

/-- The term of a canonical form of a term. -/
private def kt (t : ℕ × Literal ℕ) : KTerm := ⟨termVar t, termPos t, t.1⟩

@[simp] private theorem tk_kt (t : ℕ × Literal ℕ) : tk (kt t) = t := by
  obtain ⟨a, v, b⟩ := t; rfl

@[simp] private theorem kt_tk (t : KTerm) : kt (tk t) = t := rfl

@[simp] private theorem termVar_tk (t : KTerm) : termVar (tk t) = t.var := rfl

@[simp] private theorem termPos_tk (t : KTerm) : termPos (tk t) = t.pos := rfl

@[simp] private theorem fst_tk (t : KTerm) : (tk t).1 = t.coeff := rfl

private theorem ofKey_terms (k : Key) : (ofKey k).terms = k.1.toList.map tk := rfl

private theorem ofKey_degree (k : Key) : (ofKey k).degree = k.2 := rfl

/-- A well-formed canonical form: its terms sorted strictly by variable, with positive
coefficients. -/
private def Key.WF (k : Key) : Prop :=
  k.1.toList.Pairwise (·.var < ·.var) ∧ ∀ t ∈ k.1.toList, 0 < t.coeff

/-- `k` is the constraint `c` up to the order of its terms. -/
private def Key.Rep (k : Key) (c : PBConstr) : Prop :=
  (k.1.toList.map tk).Perm c.terms ∧ k.2 = c.degree

private theorem Key.WF.normal {k : Key} (hk : k.WF) : Normal (k.1.toList.map tk) := by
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
  have hp : k.1.toList.Perm k'.1.toList := by
    simpa [List.map_map, Function.comp_def] using (h.1.trans h'.1.symm).map kt
  have := hp.eq_of_pairwise (le := fun a b : KTerm => a.var < b.var)
    (fun _ _ _ _ h1 h2 => (Nat.lt_asymm h1 h2).elim) hk.1 hk'.1
  exact Prod.ext (Array.ext' this) (h.2.trans h'.2.symm)

private theorem Key.Rep.perm {k : Key} {c d : PBConstr} (h : k.Rep c) (hp : c.terms.Perm d.terms)
    (hd : c.degree = d.degree) : k.Rep d :=
  ⟨h.1.trans hp, h.2.trans hd⟩

/-- A normalized constraint is in normal form up to the order of its terms. -/
private theorem normalize_perm {c : PBConstr} (hc : Normal c.terms) :
    c.normalize.terms.Perm c.terms ∧ c.normalize.degree = c.degree := by
  rw [normalize_of_nodup hc.1 hc.2]
  exact ⟨List.reverse_perm _, rfl⟩

private theorem Key.Rep.normalize {k : Key} {c : PBConstr} (hk : k.WF) (h : k.Rep c) :
    k.Rep c.normalize :=
  h.perm (normalize_perm (h.normal hk)).1.symm (normalize_perm (h.normal hk)).2.symm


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
  List.drop_eq_nil_of_le (by simp; omega)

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
  refine ⟨List.pairwise_append.2 ⟨h1, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩,
    hX', hY', fun u hu => ?_, fun a ha b hb => ?_⟩
  · rw [List.mem_singleton.1 hb]; exact hlo a ha
  · simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with ((hu | rfl) | hu) | hu
    · exact h4 u (by simp [hu])
    · exact ht
    · exact h4 u (by simp [hX hu])
    · exact h4 u (by simp [hY hu])
  · simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · refine h5 a ha b ?_
      rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_append_left _ (hX hb)
      · exact List.mem_append_right _ (hY hb)
    · exact hhi b hb

private theorem sc_tk_append (l : List KTerm) (t : KTerm) (v : ℕ) :
    sc ((l ++ [t]).map tk) v = sc (l.map tk) v + sc ([t].map tk) v := by
  rw [List.map_append, sc_append]

private theorem negSum_tk_append (l : List KTerm) (t : KTerm) :
    negSum ((l ++ [t]).map tk) = negSum (l.map tk) + negSum ([t].map tk) := by
  simp [negSum]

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
  ⟨h.1, h.2.2.1, h.2.1,
    fun t ht => h.2.2.2.1 t (by simp only [List.mem_append] at ht ⊢; tauto),
    fun a ha b hb => h.2.2.2.2 a ha b (by simp only [List.mem_append] at hb ⊢; exact hb.symm)⟩

private theorem MergeInv.pushBoth {out X Y : List KTerm} {p q w : KTerm}
    (h : MergeInv out (p :: X) (q :: Y)) (hv : p.var = q.var) (hwv : w.var = p.var)
    (hwc : 0 < w.coeff) : MergeInv (out ++ [w]) X Y :=
  let hX := List.pairwise_cons.1 h.2.1
  let hY := List.pairwise_cons.1 h.2.2.1
  h.push (List.subset_cons_self _ _) (List.subset_cons_self _ _) hX.2 hY.2 hwc
    (fun a ha => hwv ▸ h.2.2.2.2 a ha p (List.mem_append_left _ List.mem_cons_self))
    fun b hb => (List.mem_append.1 hb).elim (fun hb => hwv ▸ hX.1 b hb)
      (fun hb => hwv ▸ hv ▸ hY.1 b hb)

private theorem sc_tk_cons' (t : KTerm) (ts : List KTerm) (v : ℕ) :
    sc ((t :: ts).map tk) v = sc ([t].map tk) v + sc (ts.map tk) v := by
  rw [← List.singleton_append, List.map_append, sc_append]

private theorem negSum_tk_cons' (t : KTerm) (ts : List KTerm) :
    negSum ((t :: ts).map tk) = negSum ([t].map tk) + negSum (ts.map tk) := by
  simp [negSum]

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
    (fun a ha => h.2.2.2.2 a ha p (List.mem_append_left _ List.mem_cons_self))
    fun b hb => (List.mem_append.1 hb).elim (hX.1 b) (hY b))
  refine ⟨r1, r2, fun v => ?_, ?_⟩
  · rw [r3 v, sc_tk_append, sc_tk_cons' p X]; ac_rfl
  · rw [r4, negSum_tk_append, negSum_tk_cons' p X]; ac_rfl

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
  have hv : p.var = q.var := Nat.le_antisymm (Nat.le_of_not_gt hqp) (Nat.le_of_not_gt hpq)
  have hs : p.pos = q.pos := by simpa using hpos
  have hpos' : 0 < p.coeff + q.coeff := Nat.add_pos_left
    (h.2.2.2.1 p (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))) _
  obtain ⟨r1, r2, r3, r4⟩ := ih (h.pushBoth hv rfl hpos')
  refine ⟨r1, r2, fun v => ?_, ?_⟩
  · have hsc : sc ([⟨p.var, p.pos, p.coeff + q.coeff⟩].map tk) v =
        sc ([p].map tk) v + sc ([q].map tk) v := by
      simp only [sc_tk_cons, List.map_nil, sc_nil, hv, hs, add_zero]
      by_cases hq : q.var = v
      · (cases q.pos <;> simp [hq, Nat.cast_add]); ring
      · simp [hq]
    rw [r3 v, sc_tk_append, hsc, sc_tk_cons' p X, sc_tk_cons' q Y]; ac_rfl
  · have hneg : negSum ([⟨p.var, p.pos, p.coeff + q.coeff⟩].map tk) =
        negSum ([p].map tk) + negSum ([q].map tk) := by
      simp only [negSum_tk_cons, List.map_nil, negSum_nil, hs, add_zero]
      cases q.pos <;> simp
    rw [r4, negSum_tk_append, hneg, negSum_tk_cons' p X, negSum_tk_cons' q Y]; ac_rfl

/-- The step of `Cslib.Logic.PL.VeriPB.Elab.mergeTerms` on heads `p` and `q` of one variable with
opposite signs and different coefficients: the term `w` of the larger coefficient survives with
the difference of the coefficients, and the coefficient of the other term `u` goes into the degree
decrement. -/
private theorem MergeOut.cancel {r : Array KTerm × ℕ} {out X Y : List KTerm} {p q w u : KTerm}
    {dec : ℕ} (h : MergeInv out (p :: X) (q :: Y)) (hpq : ¬ p.var < q.var) (hqp : ¬ q.var < p.var)
    (hpos : ¬ (p.pos == q.pos) = true) (hw : w = p ∧ u = q ∨ w = q ∧ u = p)
    (hlt : u.coeff < w.coeff)
    (ih : MergeInv (out ++ [⟨w.var, w.pos, w.coeff - u.coeff⟩]) X Y →
      MergeOut r (out ++ [⟨w.var, w.pos, w.coeff - u.coeff⟩]) X Y (dec + u.coeff)) :
    MergeOut r out (p :: X) (q :: Y) dec := by
  have hv : p.var = q.var := Nat.le_antisymm (Nat.le_of_not_gt hqp) (Nat.le_of_not_gt hpq)
  have hs : p.pos = !q.pos := by revert hpos; cases p.pos <;> cases q.pos <;> simp
  have hwv : w.var = p.var := by rcases hw with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [hv]
  have hwuv : w.var = u.var := by rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hv]
  have hwus : w.pos = !u.pos := by
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hs
    · revert hs; cases w.pos <;> cases u.pos <;> simp
  obtain ⟨r1, r2, r3, r4⟩ := ih (h.pushBoth hv hwv (Nat.sub_pos_of_lt hlt))
  refine ⟨r1, r2, fun v => ?_, ?_⟩
  · have hsc : sc ([⟨w.var, w.pos, w.coeff - u.coeff⟩].map tk) v =
        sc ([w].map tk) v + sc ([u].map tk) v := by
      simp only [sc_tk_cons, List.map_nil, sc_nil, hwuv, hwus, add_zero]
      by_cases hvu : u.var = v
      · cases u.pos <;> simp [hvu, Nat.cast_sub hlt.le] <;> ring
      · simp [hvu]
    rw [r3 v, sc_tk_append, hsc, sc_tk_cons' p X, sc_tk_cons' q Y]
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ac_rfl
  · have hneg : negSum ([⟨w.var, w.pos, w.coeff - u.coeff⟩].map tk) + u.coeff =
        negSum ([w].map tk) + negSum ([u].map tk) := by
      simp only [negSum_tk_cons, List.map_nil, negSum_nil, hwus, add_zero]
      (cases u.pos <;> simp); omega
    rw [r4, negSum_tk_append, negSum_tk_cons' p X, negSum_tk_cons' q Y]
    rcases hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

private theorem MergeOut.dropCancel {r : Array KTerm × ℕ} {out X Y : List KTerm} {p q : KTerm}
    {dec : ℕ} (h : MergeInv out (p :: X) (q :: Y)) (hpq : ¬ p.var < q.var) (hqp : ¬ q.var < p.var)
    (hpos : ¬ (p.pos == q.pos) = true) (hc : ¬ q.coeff < p.coeff) (hc' : ¬ p.coeff < q.coeff)
    (ih : MergeInv out X Y → MergeOut r out X Y (dec + p.coeff)) :
    MergeOut r out (p :: X) (q :: Y) dec := by
  have hv : p.var = q.var := Nat.le_antisymm (Nat.le_of_not_gt hqp) (Nat.le_of_not_gt hpq)
  have hs : p.pos = !q.pos := by revert hpos; cases p.pos <;> cases q.pos <;> simp
  have he : p.coeff = q.coeff := Nat.le_antisymm (Nat.le_of_not_gt hc) (Nat.le_of_not_gt hc')
  obtain ⟨r1, r2, r3, r4⟩ := ih ⟨h.1, (List.pairwise_cons.1 h.2.1).2,
    (List.pairwise_cons.1 h.2.2.1).2,
    fun t ht => h.2.2.2.1 t (by
      simp only [List.mem_append, List.mem_cons] at ht ⊢
      rcases ht with (h1 | h2) | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr (Or.inr h2))
      · exact Or.inr (Or.inr h3)),
    fun a ha b hb => h.2.2.2.2 a ha b (by
      simp only [List.mem_append, List.mem_cons] at hb ⊢
      exact hb.elim (fun h1 => Or.inl (Or.inr h1)) (fun h2 => Or.inr (Or.inr h2)))⟩
  refine ⟨r1, r2, fun v => ?_, ?_⟩
  · have h0 : sc ([p].map tk) v + sc ([q].map tk) v = 0 := by
      simp only [sc_tk_cons, List.map_nil, sc_nil, hv, hs, he, add_zero]
      by_cases hq : q.var = v
      · cases q.pos <;> simp [hq]
      · simp [hq]
    rw [r3 v, sc_tk_cons' p X, sc_tk_cons' q Y]; omega
  · have h0 : p.coeff = negSum ([p].map tk) + negSum ([q].map tk) := by
      simp only [negSum_tk_cons, List.map_nil, negSum_nil, hs, he, add_zero]
      cases q.pos <;> simp
    rw [r4, negSum_tk_cons' p X, negSum_tk_cons' q Y, h0]; ac_rfl

/-- What `Cslib.Logic.PL.VeriPB.Elab.mergeTerms` computes from sorted terms with positive
coefficients. -/
private theorem mergeTerms_spec (x y : Array KTerm) (i j : ℕ) (out : Array KTerm) (dec : ℕ)
    (h : MergeInv out.toList (x.toList.drop i) (y.toList.drop j)) :
    MergeOut (mergeTerms x y i j out dec) out.toList (x.toList.drop i) (y.toList.drop j) dec := by
  fun_induction mergeTerms x y i j out dec with
  | case1 i j out dec hi hj p q hpq ih =>
    rw [toList_drop_of_lt hi, toList_drop_of_lt hj] at h ⊢
    rw [toList_drop_of_lt hj, Array.toList_push] at ih
    exact MergeOut.pushLeft h (List.forall_mem_cons.2
      ⟨hpq, fun b hb => hpq.trans ((List.pairwise_cons.1 h.2.2.1).1 b hb)⟩) ih
  | case2 i j out dec hi hj p q hpq hqp ih =>
    rw [toList_drop_of_lt hi, toList_drop_of_lt hj] at h ⊢
    rw [toList_drop_of_lt hi, Array.toList_push] at ih
    exact MergeOut.pushRight h (List.forall_mem_cons.2
      ⟨hqp, fun b hb => hqp.trans ((List.pairwise_cons.1 h.2.1).1 b hb)⟩) ih
  | case3 i j out dec hi hj p q hpq hqp hpos ih =>
    rw [toList_drop_of_lt hi, toList_drop_of_lt hj] at h ⊢
    rw [Array.toList_push] at ih
    exact MergeOut.mergeSame h hpq hqp hpos ih
  | case4 i j out dec hi hj p q hpq hqp hpos hc ih =>
    rw [toList_drop_of_lt hi, toList_drop_of_lt hj] at h ⊢
    rw [Array.toList_push] at ih
    exact MergeOut.cancel h hpq hqp hpos (Or.inl ⟨rfl, rfl⟩) hc ih
  | case5 i j out dec hi hj p q hpq hqp hpos hc hc' ih =>
    rw [toList_drop_of_lt hi, toList_drop_of_lt hj] at h ⊢
    rw [Array.toList_push] at ih
    exact MergeOut.cancel h hpq hqp hpos (Or.inr ⟨rfl, rfl⟩) hc' ih
  | case6 i j out dec hi hj p q hpq hqp hpos hc hc' ih =>
    rw [toList_drop_of_lt hi, toList_drop_of_lt hj] at h ⊢
    exact MergeOut.dropCancel h hpq hqp hpos hc hc' ih
  | case7 i j out dec hi hj ih =>
    rw [toList_drop_of_lt hi, toList_drop_of_le hj] at h ⊢
    rw [toList_drop_of_le hj, Array.toList_push] at ih
    exact MergeOut.pushLeft h (by simp) ih
  | case8 i j out dec hi hj ih =>
    rw [toList_drop_of_le hi, toList_drop_of_lt hj] at h ⊢
    rw [toList_drop_of_le hi, Array.toList_push] at ih
    exact MergeOut.pushRight h (by simp) ih
  | case9 i j out dec hi hj =>
    rw [toList_drop_of_le hi, toList_drop_of_le hj] at h ⊢
    exact ⟨h.1, fun t ht => h.2.2.2.1 t (by simp [ht]), fun v => by simp [sc_nil],
      by simp [negSum_nil]⟩

/-! ### The kernel's rules on canonical forms -/

/-- A well-formed canonical form whose terms are a permutation of `E` is the normal form of
`⟨E, D⟩`. -/
private theorem rep_normalize_of_perm {k : Key} {E : List (ℕ × Literal ℕ)} {D : ℕ} (hk : k.WF)
    (hp : (k.1.toList.map tk).Perm E) (hd : k.2 = D) : k.Rep (normalize ⟨E, D⟩) := by
  have hE : Normal E := hk.normal.perm hp
  rw [normalize_of_nodup hE.1 hE.2]
  exact ⟨hp.trans (List.reverse_perm _).symm, hd⟩

/-- A well-formed canonical form with the signed coefficients of `c` and the degree that
normalization gives is the normal form of `c`. -/
private theorem rep_normalize {k : Key} {c : PBConstr} (hk : k.WF)
    (hs : ∀ v, sc (k.1.toList.map tk) v = sc c.terms v)
    (hd : k.2 = ((c.degree : ℤ) - negSum c.terms + negSum (k.1.toList.map tk)).toNat) :
    k.Rep c.normalize := by
  have hp : (k.1.toList.map tk).Perm c.normalize.terms :=
    hk.normal.perm_of_sc (normal_normalize c) fun v => (hs v).trans (sc_normalize c v).symm
  refine ⟨hp, ?_⟩
  rw [degree_normalize, hd, hp.negSum_eq]

private theorem sc_eq_zero_of_coeff {ts : List (ℕ × Literal ℕ)} (h : ∀ t ∈ ts, t.1 = 0) (v : ℕ) :
    sc ts v = 0 ∧ negSum ts = 0 := by
  induction ts with
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    obtain ⟨ih1, ih2⟩ := ih fun u hu => h u (List.mem_cons_of_mem _ hu)
    have ht := h t List.mem_cons_self
    obtain ⟨a, w, b⟩ := t
    simp only at ht
    subst ht
    refine ⟨?_, ?_⟩
    · rw [sc_cons, ih1]; cases b <;> simp [termCoeff]
    · simp only [negSum, List.map_cons, List.sum_cons] at ih2 ⊢
      rw [ih2]; cases b <;> rfl

/-- The canonical form `(#[], 0)` of `0 ≥ 0` is the normal form of a constraint of degree `0`
whose coefficients are all `0`. -/
private theorem rep_zero {E : List (ℕ × Literal ℕ)} (h : ∀ t ∈ E, t.1 = 0) :
    Key.Rep (#[], 0) (normalize ⟨E, 0⟩) := by
  refine rep_normalize ⟨List.Pairwise.nil, by simp⟩ (fun v => ?_) ?_
  · exact ((sc_eq_zero_of_coeff h v).1).symm
  · simp [(sc_eq_zero_of_coeff h 0).2]

private theorem sum_coeff_foldl (l : List KTerm) (a : ℕ) :
    l.foldl (· + ·.coeff) a = a + coeffSum (l.map tk) := by
  induction l generalizing a with
  | nil => simp
  | cons t l ih => rw [List.foldl_cons, ih, List.map_cons, coeffSum_cons, fst_tk]; omega

private theorem fadd_spec {k k' : Key} {c d : PBConstr} (hk : k.WF) (hk' : k'.WF) (h : k.Rep c)
    (h' : k'.Rep d) : (fadd k k').WF ∧ (fadd k k').Rep (c.add d) := by
  have he : (Array.mkEmpty (k.1.size + k'.1.size) : Array KTerm).toList = [] := rfl
  have hm := mergeTerms_spec k.1 k'.1 0 0 (.mkEmpty (k.1.size + k'.1.size)) 0
    ⟨List.Pairwise.nil, by simpa using hk.1, by simpa using hk'.1, fun t ht => by
      simp only [he, List.drop_zero, List.nil_append, List.mem_append] at ht
      exact ht.elim (hk.2 t) (hk'.2 t), by simp⟩
  simp only [MergeOut, List.drop_zero, he, List.map_nil, sc_nil, zero_add] at hm
  obtain ⟨h1, h2, h3, h4⟩ := hm
  unfold fadd
  refine ⟨⟨h1, h2⟩, rep_normalize ⟨h1, h2⟩ (fun v => ?_) ?_⟩
  · rw [h3, sc_append, h.1.sc_eq, h'.1.sc_eq]
  · dsimp only
    have e1 := h.1.negSum_eq
    have e2 := h'.1.negSum_eq
    have hn : negSum (c.terms ++ d.terms) = negSum c.terms + negSum d.terms := by
      simp [negSum]
    have h0 : negSum ([] : List (ℕ × Literal ℕ)) = 0 := rfl
    rw [hn, h.2, h'.2]
    omega

private theorem fmul_spec {k : Key} {c : PBConstr} (hk : k.WF) (h : k.Rep c) (m : ℕ) :
    (fmul k m).WF ∧ (fmul k m).Rep (c.mul m) := by
  unfold fmul PBConstr.mul
  split
  · rename_i hm
    subst hm
    refine ⟨⟨List.Pairwise.nil, by simp⟩, ?_⟩
    simpa using rep_zero (E := c.terms.map fun t => (0 * t.1, t.2)) (by
      intro t ht; obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht; simp)
  · rename_i hm
    have hw : Key.WF (k.1.map fun t => { t with coeff := m * t.coeff }, m * k.2) :=
      ⟨by simpa [List.pairwise_map] using hk.1, fun t ht => by
        simp only [Array.toList_map, List.mem_map] at ht
        obtain ⟨u, hu, rfl⟩ := ht
        exact Nat.mul_pos (by omega) (hk.2 u hu)⟩
    refine ⟨hw, rep_normalize_of_perm hw ?_ (by rw [h.2])⟩
    simpa [List.map_map, Function.comp_def, tk] using h.1.map (fun t => (m * t.1, t.2))

private theorem ceilDiv_pos {a k : ℕ} (ha : 0 < a) (hk : 0 < k) : 0 < ceilDiv a k := by
  unfold ceilDiv
  exact Nat.div_pos (by omega) hk

private theorem fdiv_spec {k : Key} {c : PBConstr} (hk : k.WF) (h : k.Rep c) {m : ℕ}
    (hm : 0 < m) : (fdiv k m).WF ∧ (fdiv k m).Rep (c.div m) := by
  have hn := h.normalize hk
  have hw : (fdiv k m).WF :=
    ⟨by simpa [fdiv, List.pairwise_map] using hk.1, fun t ht => by
      simp only [fdiv, Array.toList_map, List.mem_map] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      exact ceilDiv_pos (hk.2 u hu) hm⟩
  refine ⟨hw, rep_normalize_of_perm hw ?_ (by rw [← hn.2]; rfl)⟩
  simpa [fdiv, List.map_map, Function.comp_def, tk] using
    hn.1.map (fun t => (ceilDiv t.1 m, t.2))

private theorem fsat_spec {k : Key} {c : PBConstr} (hk : k.WF) (h : k.Rep c) :
    (fsat k).WF ∧ (fsat k).Rep c.saturate := by
  have hn := h.normalize hk
  unfold fsat PBConstr.saturate
  dsimp only
  split
  · rename_i h0
    refine ⟨⟨List.Pairwise.nil, by simp⟩, ?_⟩
    rw [← hn.2, h0]
    exact rep_zero (by intro t ht; obtain ⟨u, -, rfl⟩ := List.mem_map.1 ht; simp)
  · rename_i h0
    split
    · rename_i hall
      refine ⟨hk, rep_normalize_of_perm hk ?_ hn.2⟩
      have hid : (k.1.toList.map tk).map (fun t => (min t.1 c.normalize.degree, t.2)) =
          k.1.toList.map tk := by
        rw [List.map_map]
        refine List.map_congr_left fun u hu => ?_
        have := Array.all_eq_true_iff_forall_mem.1 hall u (Array.mem_def.2 hu)
        rw [← hn.2]
        simp only [decide_eq_true_eq] at this
        simp [tk, Nat.min_eq_left this]
      rw [← hid]
      exact hn.1.map _
    · have hw : Key.WF (k.1.map fun t => if t.coeff ≤ k.2 then t else { t with coeff := k.2 },
          k.2) :=
        ⟨by
          simp only [Array.toList_map]
          refine List.pairwise_map.2 (hk.1.imp ?_)
          intro a b hab
          split <;> split <;> exact hab, fun t ht => by
          simp only [Array.toList_map, List.mem_map] at ht
          obtain ⟨u, hu, rfl⟩ := ht
          split
          · exact hk.2 u hu
          · exact Nat.pos_of_ne_zero h0⟩
      refine ⟨hw, rep_normalize_of_perm hw ?_ hn.2⟩
      refine List.Perm.trans (List.Perm.of_eq ?_)
        (hn.1.map (fun t => (min t.1 c.normalize.degree, t.2)))
      simp only [Array.toList_map, List.map_map]
      refine List.map_congr_left fun t _ => ?_
      rw [← hn.2]
      simp only [Function.comp_def, tk]
      split
      · rename_i hle; simp [Nat.min_eq_left hle]
      · rename_i hle; simp [Nat.min_eq_right (by omega : k.2 ≤ t.coeff)]

private theorem fweaken_spec {k : Key} {c : PBConstr} (hk : k.WF) (h : k.Rep c) (v : ℕ) :
    (fweaken k v).WF ∧ (fweaken k v).Rep (c.weaken v) := by
  have hn := h.normalize hk
  have hw : (fweaken k v).WF :=
    ⟨by simpa [fweaken] using hk.1.filter _, fun t ht => by
      simp only [fweaken, Array.toList_filter, List.mem_filter] at ht
      exact hk.2 t ht.1⟩
  refine ⟨hw, rep_normalize_of_perm hw ?_ ?_⟩
  · have : (k.1.filter (·.var != v)).toList.map tk = (k.1.toList.map tk).filter (termVar · != v) :=
      by rw [Array.toList_filter, List.filter_map]; rfl
    simp only [fweaken]
    rw [this]
    exact hn.1.filter _
  · simp only [fweaken]
    rw [← Array.foldl_toList, sum_coeff_foldl, zero_add, ← hn.2]
    have : (k.1.filter (·.var == v)).toList.map tk = (k.1.toList.map tk).filter (termVar · == v) :=
      by rw [Array.toList_filter, List.filter_map]; rfl
    rw [this]
    exact congrArg (k.2 - ·) (hn.1.filter _).coeffSum_eq


/-! ### `keyOf` -/

private theorem lt_var_asymm (a b : KTerm) :
    (decide (a.var < b.var)) = true → (decide (b.var < a.var)) = false := by
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]; omega

private theorem lt_var_neg (a b c : KTerm) :
    (decide (a.var < b.var)) = false → (decide (b.var < c.var)) = false →
      (decide (a.var < c.var)) = false := by
  simp only [decide_eq_false_iff_not]; omega

/-- The terms of a constraint in normal form, sorted by variable as `keyOfParsed` sorts them,
form a well-formed canonical form of it. -/
private theorem sortKey_spec {E : PBConstr} (hE : Normal E.terms) :
    Key.WF ((E.terms.toArray.map kt).qsort (fun a b => a.var < b.var), E.degree) ∧
      Key.Rep ((E.terms.toArray.map kt).qsort (fun a b => a.var < b.var), E.degree) E := by
  have hp := Array.qsort_perm (E.terms.toArray.map kt) (fun a b => a.var < b.var)
  have hs := Array.pairwise_qsort (E.terms.toArray.map kt) (fun a b => a.var < b.var)
    lt_var_asymm lt_var_neg
  have hp' : ((E.terms.toArray.map kt).qsort (fun a b => a.var < b.var)).toList.map tk
      |>.Perm E.terms := by
    simpa [List.map_map, Function.comp_def] using hp.map tk
  have hnd : (((E.terms.toArray.map kt).qsort (fun a b => a.var < b.var)).toList.map
      (·.var)).Nodup := by
    simpa [List.map_map, Function.comp_def] using (hp'.map termVar).nodup_iff.2 hE.1
  refine ⟨⟨?_, fun t ht => ?_⟩, hp', rfl⟩
  · refine (hs.and (List.pairwise_map.1 hnd)).imp ?_
    rintro a b ⟨h1, h2⟩
    simp only [decide_eq_false_iff_not] at h1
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
private def keyStep (t : ℕ × Literal ℕ) (s : Std.HashMap ℕ ℕ × Array (ℕ × ℤ) × ℤ) :
    Std.HashMap ℕ ℕ × Array (ℕ × ℤ) × ℤ :=
  let a := PBConstr.linStep t ⟨s.1, s.2.1⟩
  (a.pos, a.entries, if termPos t then s.2.2 else s.2.2 - t.1)

/-- The second loop of `keyOf`: the terms of the linear form, and the degree. -/
private def keyStep2 (e : ℕ × ℤ) (s : ℤ × Array KTerm) : ℤ × Array KTerm :=
  match entryTerm e with
  | some t => (if termPos t then s.1 else s.1 - e.2, s.2.push (kt t))
  | none => s

private theorem keyOf_eq_foldl (c : PBConstr) : keyOf c =
    let s := c.terms.foldl (fun s t => keyStep t s) (∅, #[], c.degree)
    let r := s.2.1.foldl (fun r e => keyStep2 e r) (s.2.2, #[])
    (r.2.qsort fun a b => a.var < b.var, r.1.toNat) := by
  unfold keyOf
  simp only [Id.run]
  rw [forIn_list_id _ _ _ keyStep (fun t s => by
    unfold keyStep PBConstr.linStep termCoeff
    cases ht : termPos t <;> cases s.1[termVar t]? <;> simp)]
  generalize List.foldl (fun b a => keyStep a b) (∅, #[], ↑c.degree) c.terms = s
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
private theorem keyStep_foldl (ts : List (ℕ × Literal ℕ)) (s : Std.HashMap ℕ ℕ × Array (ℕ × ℤ) × ℤ)
    (L : List (ℕ × ℤ)) (h : PBConstr.LinAcc.Rep ⟨s.1, s.2.1⟩ L) :
    PBConstr.LinAcc.Rep ⟨(ts.foldl (fun s t => keyStep t s) s).1,
        (ts.foldl (fun s t => keyStep t s) s).2.1⟩
      (ts.foldl (fun L t => insertCoeff (termVar t) (termCoeff t) L) L) ∧
      (ts.foldl (fun s t => keyStep t s) s).2.2 = s.2.2 - negSum ts := by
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
    have hm : negMass (e :: L) = (-e.2).toNat + negMass L := by simp [negMass]
    rw [hm, List.filterMap_cons]
    unfold keyStep2 entryTerm
    by_cases h1 : 0 < e.2
    · simp [h1]; omega
    · by_cases h2 : e.2 < 0
      · simp [h1, h2]; omega
      · simp [h1, h2]; omega

/-- `Cslib.Logic.PL.VeriPB.Elab.keyOf` computes a well-formed canonical form of the normal form. -/
private theorem keyOf_spec (c : PBConstr) : (keyOf c).WF ∧ (keyOf c).Rep c.normalize := by
  have h0 : PBConstr.LinAcc.Rep ⟨(∅ : Std.HashMap ℕ ℕ), #[]⟩ [] := ⟨rfl, fun v => by simp⟩
  obtain ⟨⟨hL, -⟩, hd⟩ := keyStep_foldl c.terms (∅, #[], c.degree) [] h0
  obtain ⟨hnd, hlc⟩ := insertCoeff_foldl c.terms [] (by simp)
  set L := c.terms.foldl (fun L t => insertCoeff (termVar t) (termCoeff t) L) [] with hLdef
  set s := c.terms.foldl (fun s t => keyStep t s) (∅, #[], (c.degree : ℤ)) with hs
  obtain ⟨h1, h2⟩ := keyStep2_foldl s.2.1.toList (s.2.2, #[])
  have hE : Normal (fromLinear L ((c.degree : ℤ) - negSum c.terms)).terms := by
    refine ⟨nodup_termVar_fromLinear hnd _, fun t ht => ?_⟩
    obtain ⟨e, -, he⟩ := List.mem_filterMap.1 ht
    unfold entryTerm at he
    split_ifs at he <;> cases he <;> omega
  have hkey : keyOf c = ((fromLinear L ((c.degree : ℤ) - negSum c.terms)).terms.toArray.map kt
      |>.qsort (fun a b => a.var < b.var),
      (fromLinear L ((c.degree : ℤ) - negSum c.terms)).degree) := by
    rw [keyOf_eq_foldl]
    dsimp only
    rw [← hs, ← Array.foldl_toList]
    have hL' : s.2.1.toList = L := hL
    have harr : (s.2.1.toList.foldl (fun r e => keyStep2 e r) (s.2.2, #[])).2 =
        (fromLinear L ((c.degree : ℤ) - negSum c.terms)).terms.toArray.map kt := by
      apply Array.ext'
      rw [h1, hL']
      simp [fromLinear]
    have hdeg : (s.2.1.toList.foldl (fun r e => keyStep2 e r) (s.2.2, #[])).1 =
        (c.degree : ℤ) - negSum c.terms + negMass L := by
      rw [h2, hd, hL']
    rw [harr, hdeg]
    rfl
  rw [hkey]
  obtain ⟨hw, hr⟩ := sortKey_spec hE
  have hp := hE.perm_of_sc (normal_normalize c) fun v => by
    simp only [fromLinear]
    rw [sc_filterMap_entryTerm, hlc, sc_normalize]
    simp [lc]
  refine ⟨hw, hr.perm hp ?_⟩
  rw [degree_normalize, ← hp.negSum_eq]
  simp only [fromLinear]
  rw [negSum_filterMap_entryTerm]

/-- A well-formed canonical form of a constraint is the one `keyOf` computes. -/
private theorem eq_keyOf {k : Key} {c : PBConstr} (hk : k.WF) (h : k.Rep c) : k = keyOf c := by
  have hc := h.normal hk
  have ⟨h1, h2⟩ := keyOf_spec c
  exact Key.ext_of_rep hk h1 h
    (h2.perm (normalize_perm hc).1 (normalize_perm hc).2)

/-- On terms in normal form, `keyOf` is the constraint up to the order of its terms. -/
private theorem rep_keyOf {c : PBConstr} (hc : Normal c.terms) : (keyOf c).Rep c :=
  (keyOf_spec c).2.perm (normalize_perm hc).1 (normalize_perm hc).2

/-! ### Main results -/

/-- `keyOf` of a constraint in normal form, as the parser produces, is `keyOfParsed`. -/
private theorem keyOfParsed_eq {c : PBConstr} (hd : (c.terms.map termVar).Nodup)
    (hpos : ∀ t ∈ c.terms, 0 < t.1) : keyOfParsed c = keyOf c :=
  have h := sortKey_spec (E := c) ⟨hd, hpos⟩
  eq_keyOf h.1 h.2

/-- Addition in canonical form is the kernel's (`Cslib.Logic.PL.PBConstr.add`), on constraints
in normal form. -/
private theorem fadd_keyOf {c d : PBConstr} (hc : Normal c.terms) (hd : Normal d.terms) :
    fadd (keyOf c) (keyOf d) = keyOf (c.add d) :=
  have h := fadd_spec (keyOf_spec c).1 (keyOf_spec d).1 (rep_keyOf hc) (rep_keyOf hd)
  eq_keyOf h.1 h.2

/-- Multiplication in canonical form is the kernel's (`Cslib.Logic.PL.PBConstr.mul`), on a
constraint in normal form. -/
private theorem fmul_keyOf {c : PBConstr} (hc : Normal c.terms) (m : ℕ) :
    fmul (keyOf c) m = keyOf (c.mul m) :=
  have h := fmul_spec (keyOf_spec c).1 (rep_keyOf hc) m
  eq_keyOf h.1 h.2

/-- Division in canonical form is the kernel's (`Cslib.Logic.PL.PBConstr.div`), on a constraint
in normal form, by a positive divisor. -/
private theorem fdiv_keyOf {c : PBConstr} (hc : Normal c.terms) {m : ℕ} (hm : 0 < m) :
    fdiv (keyOf c) m = keyOf (c.div m) :=
  have h := fdiv_spec (keyOf_spec c).1 (rep_keyOf hc) hm
  eq_keyOf h.1 h.2

/-- Saturation in canonical form is the kernel's (`Cslib.Logic.PL.PBConstr.saturate`), on a
constraint in normal form. -/
private theorem fsat_keyOf {c : PBConstr} (hc : Normal c.terms) :
    fsat (keyOf c) = keyOf c.saturate :=
  have h := fsat_spec (keyOf_spec c).1 (rep_keyOf hc)
  eq_keyOf h.1 h.2

/-- Weakening in canonical form is the kernel's (`Cslib.Logic.PL.PBConstr.weaken`), on a
constraint in normal form. -/
private theorem fweaken_keyOf {c : PBConstr} (hc : Normal c.terms) (v : ℕ) :
    fweaken (keyOf c) v = keyOf (c.weaken v) :=
  have h := fweaken_spec (keyOf_spec c).1 (rep_keyOf hc) v
  eq_keyOf h.1 h.2

/-- `litKey` is the canonical form of the literal axiom (`Cslib.Logic.PL.PBConstr.litAxiom`). -/
private theorem litKey_eq (l : Literal ℕ) : litKey l = keyOf (litAxiom l) :=
  eq_keyOf ⟨by simp [litKey], by simp [litKey]⟩ ⟨by simp [litKey, litAxiom, tk], rfl⟩

/-- The constraint of a canonical form is the normal form up to the order of its terms. -/
private theorem canon_perm (c : PBConstr) :
    (canon c).terms.Perm c.normalize.terms ∧ (canon c).degree = c.normalize.degree :=
  (keyOf_spec c).2

/-- The constraint of a canonical form has the satisfying assignments of the constraint. -/
private theorem holds_canon (σ : ℕ → Bool) (c : PBConstr) : (canon c).Holds σ ↔ c.Holds σ := by
  rw [← holds_normalize σ c]
  unfold Holds lhs
  rw [((canon_perm c).1.map _).sum_eq, (canon_perm c).2]

/-- `keyOf` inverts `ofKey` on well-formed canonical forms. -/
private theorem keyOf_ofKey {k : Key} (hk : k.WF) : keyOf (ofKey k) = k :=
  (eq_keyOf hk ⟨List.Perm.refl _, rfl⟩).symm

/-- Canonical forms are those of the normal forms. -/
private theorem keyOf_normalize (c : PBConstr) : keyOf c.normalize = keyOf c :=
  (eq_keyOf (keyOf_spec c).1 (keyOf_spec c).2).symm

/-- Two constraints have the same canonical form exactly when their normal forms agree up to the
order of their terms. -/
private theorem keyOf_eq_keyOf_iff {c d : PBConstr} : keyOf c = keyOf d ↔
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
private theorem isContradiction_keyOf (c : PBConstr) :
    (keyOf c).isContradiction = decide c.normalize.IsContradiction := by
  have h := (keyOf_spec c).2
  unfold Key.isContradiction
  rw [← Array.foldl_toList, sum_coeff_foldl, zero_add]
  have e1 : coeffSum ((keyOf c).1.toList.map tk) = coeffSum c.normalize.terms :=
    h.1.coeffSum_eq
  rw [e1, h.2]
  rfl


end Cslib.Logic.PL.VeriPB.Elab
