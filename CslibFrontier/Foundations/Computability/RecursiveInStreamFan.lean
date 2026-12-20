/-
Copyright (c) 2026 viniciusdepadua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: viniciusdepadua
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Computability.RecursiveInStream

/-!
# The effective fan theorem for computable maps on Baire space

A map on Baire space that is computable relative to a total oracle `p` and total on a compact box
`box b = {x | ∀ n, x n ≤ b n}`, for instance on Cantor space `cantorSpace = box (fun _ => 1)`, is
uniformly continuous there: each output entry depends on a finite prefix of the input, and the
length of the prefix can be chosen uniformly in the input. Compactness gives such a length `m n`
for each output entry `n`. The content of the *effective* fan theorem is that the modulus `m` is
itself computable: relative to `p` for Cantor space, relative to `p ⊕ b` for a box.

The proof computes the modulus by a search over the following test, which is decidable from finite
prefixes of `p` and `b`. At stage `k`, run the stage-bounded evaluator `Code.evaln` of the code `c`
at the output entry `n`, for `2 * k` steps, against the join of the length-`k` prefix of `p` with
each of the finitely many length-`k` prefixes `σ` of points of the box (`private def test`). The
test passes when every such run halts. Compactness of the box shows that some stage passes
(`private theorem exists_test`): around each point of the box the computation halts on a cylinder,
and finitely many cylinders cover the box. Conversely, at a passing stage `k`, all points of the box
that agree below `k` give runs against the same finite oracle prefix, which halt, so the outputs
agree (`private theorem eq_of_test`). The modulus is the least passing stage, found by an unbounded
search over a test that is primitive recursive in the prefixes
(`private theorem hasUniformCode_modulus`).

## Main definitions

* `Cslib.ForMathlib.Nat.RecursiveIn.box`: the compact box `{x | ∀ n, x n ≤ b n}` in Baire space.
* `Cslib.ForMathlib.Nat.RecursiveIn.cantorSpace`: Cantor space `{x | ∀ n, x n ≤ 1}` as a subset of
  Baire space.

## Main results

* `Cslib.ForMathlib.Nat.RecursiveIn.StreamComputableIn.exists_uniformModulus_box`: a map computable
  relative to `p` and total on `box b` has a uniform modulus of continuity on `box b` that is
  computable relative to `p ⊕ b`.
* `Cslib.ForMathlib.Nat.RecursiveIn.StreamComputableIn.exists_uniformModulus`: the effective fan
  theorem for Cantor space, with a modulus computable relative to `p`.
* `Cslib.ForMathlib.Nat.RecursiveIn.StreamComputable.exists_computable_uniformModulus`: for a
  computable map the modulus is computable.

## Implementation notes

The statements are original formalizations of the standard effective uniform continuity on a
compact set; they do not formalize a specific numbered theorem of a source. The map `F` is a
partial map as in `CslibFrontier.Foundations.Computability.RecursiveInStream`, with
`StreamComputableIn p F` meaning that one code computes `F` relative to `p ⊕ x` on the domain of
`F`; totality of `F` is assumed only on the box. The conclusion compares the outputs on the box
through the proofs of totality on the box, `(F x).get (hdom x hx) n`.

The only information about `p` and `b` that the test uses at stage `k` is their length-`k`
prefixes, which is why the modulus is computable from them although the existence of a passing
stage rests on compactness.

## References

* [K. Weihrauch, *Computable Analysis: An Introduction*][Weihrauch2000]: background on type-2
  machines, and on computable maps on compact sets; no locator verified.
* [S. C. Kleene and R. E. Vesley, *The Foundations of Intuitionistic
  Mathematics*][KleeneVesley1965]: background on the fan theorem and neighbourhood functions; no
  locator verified.

The result is standard, but no source stating it in this form has been checked, so no locator is
claimed.
-/

public section

open Encodable Denumerable PiNat
open _root_.Nat.RecursiveIn (Code)
open _root_.Nat.RecursiveIn.Code
open scoped Cslib.ForMathlib.Partrec Computability

namespace Cslib.ForMathlib.Nat.RecursiveIn

/-- The compact box `{x | ∀ n, x n ≤ b n}` in Baire space, the product of the finite intervals
`[0, b n]`. -/
def box (b : ℕ → ℕ) : Set (ℕ → ℕ) := Set.pi Set.univ fun n => Set.Iic (b n)

/-- Membership in a box is the entrywise bound. -/
@[simp] theorem mem_box {b x : ℕ → ℕ} : x ∈ box b ↔ ∀ n, x n ≤ b n := by
  simp [box, Pi.le_def]

/-- A box is compact: it is a product of finite sets, by Tychonoff's theorem. -/
theorem isCompact_box (b : ℕ → ℕ) : IsCompact (box b) :=
  isCompact_univ_pi fun n => (Set.finite_Iic (b n)).isCompact

/-- Cantor space `{x | ∀ n, x n ≤ 1}` of binary sequences, as a subset of Baire space. -/
def cantorSpace : Set (ℕ → ℕ) := box fun _ => 1

/-- Membership in Cantor space says that every entry is `0` or `1`. -/
@[simp] theorem mem_cantorSpace {x : ℕ → ℕ} : x ∈ cantorSpace ↔ ∀ n, x n ≤ 1 :=
  mem_box

namespace Code

/-! ### The finite test -/

/-- The lists `σ` of length `k` with `σ i ≤ τ i` for `i < k`, where `τ` is the list of bounds. -/
private def boxLists (τ : List ℕ) (k : ℕ) : List (List ℕ) :=
  Nat.rec [[]] (fun j L => L.flatMap fun σ => (List.range (τ.getD j 0 + 1)).map fun a => σ ++ [a])
    k

private theorem mem_boxLists {τ σ : List ℕ} {k : ℕ} (h : σ ∈ boxLists τ k) :
    σ.length = k ∧ ∀ i < k, σ.getD i 0 ≤ τ.getD i 0 := by
  induction k generalizing σ with
  | zero => simp_all [boxLists]
  | succ k ih =>
    obtain ⟨ρ, hρ, a, ha, rfl⟩ : ∃ ρ ∈ boxLists τ k, ∃ a ≤ τ.getD k 0, ρ ++ [a] = σ := by
      simpa [boxLists, Nat.lt_succ_iff] using h
    obtain ⟨hlen, hle⟩ := ih hρ
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hik | rfl
    · have := hle i hik
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < ρ.length by omega)]
        using this
    · simpa [List.getD_eq_getElem?_getD, hlen] using ha

private theorem prefixOf_mem_boxLists {b x : ℕ → ℕ} (hx : x ∈ box b) (K : ℕ) :
    ∀ j ≤ K, prefixOf x j ∈ boxLists (prefixOf b K) j := by
  intro j
  induction j with
  | zero => intro _; simp [prefixOf, boxLists]
  | succ j ih =>
    intro hj
    have hb : (prefixOf b K).getD j 0 = b j := by
      simp [List.getD_eq_getElem?_getD, prefixOf, List.getElem?_range (show j < K by omega)]
    have : prefixOf x (j + 1) = prefixOf x j ++ [x j] := by
      simp [prefixOf, List.range_succ]
    rw [this]
    have hmem : prefixOf x j ∈ boxLists (prefixOf b K) j := ih (by omega)
    simp only [boxLists, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨prefixOf x j, hmem, x j, by rw [hb]; exact Nat.lt_succ_of_le (mem_box.1 hx j), rfl⟩

private theorem primrec_boxLists : _root_.Primrec₂ boxLists :=
  open _root_.Primrec in
  nat_rec (const [[]]) (list_flatMap (snd.comp snd)
    (list_map (list_range.comp (_root_.Primrec.succ.comp ((list_getD 0).comp (fst.comp fst)
      (fst.comp (snd.comp fst))))) (list_append.comp (snd.comp fst)
      (list_cons.comp snd (const []))).to₂).to₂).to₂

/-- The join of two total oracles, as a total oracle. -/
private def jn (p x : ℕ → ℕ) : ℕ → ℕ := fun n =>
  cond n.bodd (2 * x n.div2 + 1) (2 * p n.div2)

private theorem join_eq_jn (p x : ℕ → ℕ) :
    ((p : ℕ →. ℕ) ⊕ (x : ℕ →. ℕ)) = ((jn p x : ℕ → ℕ) : ℕ →. ℕ) :=
  Cslib.ForMathlib.Partrec.join_coe p x

private theorem jn_mem_cylinder {p x z : ℕ → ℕ} {s : ℕ} (h : z ∈ cylinder x s) :
    jn p z ∈ cylinder (jn p x) s := by
  rw [mem_cylinder_iff] at h ⊢
  intro i hi
  have : i.div2 < s := lt_of_le_of_lt (by simp [Nat.div2_val, Nat.div_le_self]) hi
  simp only [jn, h _ this]

/-- The first `2 * k` values of the join of an oracle with prefix `τ` and an input with prefix
`σ`. -/
private def jlist (τ σ : List ℕ) (k : ℕ) : List ℕ :=
  (List.range (2 * k)).map fun i =>
    cond i.bodd (2 * σ.getD i.div2 0 + 1) (2 * τ.getD i.div2 0)

private theorem jlist_prefixOf (p x : ℕ → ℕ) (k : ℕ) :
    jlist (prefixOf p k) (prefixOf x k) k = prefixOf (jn p x) (2 * k) := by
  unfold jlist prefixOf jn
  refine List.map_congr_left fun i hi => ?_
  have : i.div2 < k := by
    have := List.mem_range.1 hi
    simp only [Nat.div2_val]
    omega
  simp [List.getD_eq_getElem?_getD, this]

private theorem primrec_jlist :
    _root_.Primrec fun a : List ℕ × List ℕ × ℕ => jlist a.1 a.2.1 a.2.2 :=
  open _root_.Primrec in
  list_map (list_range.comp (nat_mul.comp (const 2) (snd.comp snd)))
    (cond (nat_bodd.comp snd)
      (nat_add.comp (nat_mul.comp (const 2)
        ((list_getD 0).comp (fst.comp (snd.comp fst)) (nat_div2.comp snd))) (const 1))
      (nat_mul.comp (const 2) ((list_getD 0).comp (fst.comp fst) (nat_div2.comp snd)))).to₂

/-- The stage-`k` test for `c` at the output entry `n`, given the length-`k` prefixes `τ` of the
oracle and `β` of the bound: the stage-`2k` run of `c` halts against the join of `τ` with every
list `σ` of length `k` below `β`. -/
private def test (c : Code) (n k : ℕ) (τ β : List ℕ) : Bool :=
  (boxLists β k).all fun σ => (evaln (jlist τ σ k) (2 * k) c n).isSome

private theorem primrec_test (c : Code) :
    _root_.Primrec fun a : (ℕ × ℕ) × List ℕ × List ℕ => test c a.1.1 a.1.2 a.2.1 a.2.2 :=
  open _root_.Primrec in
  list_all (primrec_boxLists.comp (snd.comp snd) (snd.comp fst))
    (option_isSome.comp (primrec_evaln.comp
      ((primrec_jlist.comp ((fst.comp (snd.comp fst)).pair
        (snd.pair (snd.comp (fst.comp fst))))).pair
        (((nat_mul.comp (const 2) (snd.comp (fst.comp fst))).pair (const c)).pair
          (fst.comp (fst.comp fst)))))).to₂

/-! ### Soundness and completeness of the test -/

/-- The extension of a finite list by zeros to an infinite sequence. -/
private def ext (σ : List ℕ) : ℕ → ℕ := fun i => σ.getD i 0

private theorem prefixOf_ext (σ : List ℕ) : prefixOf (ext σ) σ.length = σ := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [ext, List.getD_eq_getElem?_getD, h2]

private theorem ext_mem_box {b : ℕ → ℕ} {σ : List ℕ} {K : ℕ}
    (h : σ ∈ boxLists (prefixOf b K) K) : ext σ ∈ box b := by
  obtain ⟨hlen, hle⟩ := mem_boxLists h
  refine mem_box.2 fun i => ?_
  by_cases hi : i < K
  · have h1 := hle i hi
    have h2 : (prefixOf b K).getD i 0 = b i := by
      simp [List.getD_eq_getElem?_getD, prefixOf, List.getElem?_range hi]
    rwa [h2] at h1
  · simp [ext, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none_iff.2 (show σ.length ≤ i by omega)]

private theorem mem_eval_jn {p x : ℕ → ℕ} {c : Code} {n : ℕ} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hc : ComputesStream (p : ℕ →. ℕ) c F) {y : ℕ → ℕ} (hy : y ∈ F x) :
    y n ∈ eval ((jn p x : ℕ → ℕ) : ℕ →. ℕ) c n := by
  rw [← join_eq_jn, hc x y hy]
  exact Part.mem_some _

/-- Some stage passes the test: a finite subcover of the box by the cylinders on which the
computation halts. -/
private theorem exists_test {p b : ℕ → ℕ} {c : Code} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hc : ComputesStream (p : ℕ →. ℕ) c F) (hdom : ∀ x ∈ box b, (F x).Dom) (n : ℕ) :
    ∃ k, test c n k (prefixOf p k) (prefixOf b k) = true := by
  have key : ∀ x ∈ box b, ∃ s, (evaln (prefixOf (jn p x) s) s c n).isSome := by
    intro x hx
    obtain ⟨s, hs⟩ := mem_eval_iff_exists_evaln.1
      (mem_eval_jn (p := p) (c := c) (n := n) hc (Part.get_mem (hdom x hx)))
    exact ⟨s, Option.isSome_of_mem hs⟩
  classical
  choose! s hs using key
  obtain ⟨t, htC, hsub⟩ := (isCompact_box b).elim_nhds_subcover (fun x => cylinder x (s x))
    fun x _ => (isOpen_cylinder _ x (s x)).mem_nhds (self_mem_cylinder x _)
  refine ⟨t.sup s, ?_⟩
  unfold test
  rw [List.all_eq_true]
  intro σ hσ
  have hlen := (mem_boxLists hσ).1
  obtain ⟨x, hxt, hzx⟩ := Set.mem_iUnion₂.1 (hsub (ext_mem_box hσ))
  have hle : s x ≤ t.sup s := Finset.le_sup hxt
  have h1 := hs x (htC x hxt)
  rw [← prefixOf_eq_iff.2 (jn_mem_cylinder (p := p) hzx)] at h1
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h1
  have e : jlist (prefixOf p (t.sup s)) σ (t.sup s) = prefixOf (jn p (ext σ)) (2 * t.sup s) := by
    rw [← jlist_prefixOf, ← hlen, prefixOf_ext]
  rw [e]
  exact Option.isSome_of_mem (evaln_mono (prefixOf_prefix _ (by omega)) (by omega) hv)

/-- Agreement below a passing stage forces agreement of the outputs. -/
private theorem eq_of_test {p b : ℕ → ℕ} {c : Code} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hc : ComputesStream (p : ℕ →. ℕ) c F) {n k : ℕ}
    (ht : test c n k (prefixOf p k) (prefixOf b k) = true)
    {x y : ℕ → ℕ} (hx : x ∈ box b) (hxy : ∀ i < k, x i = y i) {a a' : ℕ → ℕ}
    (ha : a ∈ F x) (ha' : a' ∈ F y) : a n = a' n := by
  unfold test at ht
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1
    (List.all_eq_true.1 ht _ (prefixOf_mem_boxLists hx k k le_rfl))
  have hyx : prefixOf y k = prefixOf x k :=
    prefixOf_eq_iff.2 (mem_cylinder_iff.2 fun i hi => (hxy i hi).symm)
  rw [jlist_prefixOf] at hv
  have hv' : v ∈ evaln (prefixOf (jn p y) (2 * k)) (2 * k) c n := by
    rw [← jlist_prefixOf, hyx, jlist_prefixOf]
    exact Option.mem_def.2 hv
  have h1 := evaln_sound (prefixOf_mem _ _) (Option.mem_def.2 hv)
  have h2 := evaln_sound (prefixOf_mem _ _) hv'
  exact (Part.mem_unique (mem_eval_jn (p := p) (c := c) (n := n) hc ha) h1).trans
    (Part.mem_unique h2 (mem_eval_jn (p := p) (c := c) (n := n) hc ha'))

/-! ### Computing the modulus -/

/-- One code searches, relative to `p ⊕ b`, for the least stage that passes the test for `c`
at `n`. -/
private theorem hasUniformCode_modulus (c : Code) :
    HasUniformCode (fun i : (ℕ → ℕ) × (ℕ → ℕ) => (i.1 : ℕ →. ℕ) ⊕ (i.2 : ℕ →. ℕ))
      fun i n => Nat.rfind fun k => Part.some (test c n k (prefixOf i.1 k) (prefixOf i.2 k)) := by
  obtain ⟨e, he⟩ := hasUniformCode_prefixOf
  have hpre₁ : HasUniformCode (fun i : (ℕ → ℕ) × (ℕ → ℕ) => (i.1 : ℕ →. ℕ) ⊕ (i.2 : ℕ →. ℕ))
      fun i k => Part.some (encode (prefixOf i.1 k)) :=
    ⟨subst e joinLeft, fun i => by rw [eval_subst, eval_joinLeft, he]⟩
  have hpre₂ : HasUniformCode (fun i : (ℕ → ℕ) × (ℕ → ℕ) => (i.1 : ℕ →. ℕ) ⊕ (i.2 : ℕ →. ℕ))
      fun i k => Part.some (encode (prefixOf i.2 k)) :=
    ⟨subst e joinRight, fun i => by rw [eval_subst, eval_joinRight, he]⟩
  have hwith : HasUniformCode (fun i : (ℕ → ℕ) × (ℕ → ℕ) => (i.1 : ℕ →. ℕ) ⊕ (i.2 : ℕ →. ℕ))
      fun i q => Part.some (Nat.pair q (Nat.pair (encode (prefixOf i.1 q.unpair.2))
        (encode (prefixOf i.2 q.unpair.2)))) :=
    ((HasUniformCode.of_computable Computable.id).pair
      ((hpre₁.comp (HasUniformCode.of_computable
        (Computable.snd.comp Computable.unpair))).pair
        (hpre₂.comp (HasUniformCode.of_computable
          (Computable.snd.comp Computable.unpair))))).of_eq
      fun _ _ => by simp [Seq.seq]
  have hh : Computable fun w : ℕ =>
      bif test c w.unpair.1.unpair.1 w.unpair.1.unpair.2 (ofNat (List ℕ) w.unpair.2.unpair.1)
        (ofNat (List ℕ) w.unpair.2.unpair.2) then 0 else 1 :=
    open _root_.Primrec in
    (cond ((primrec_test c).comp (((fst.comp (_root_.Primrec.unpair.comp
      (fst.comp _root_.Primrec.unpair))).pair
      (snd.comp (_root_.Primrec.unpair.comp (fst.comp _root_.Primrec.unpair)))).pair
      (((_root_.Primrec.ofNat (List ℕ)).comp (fst.comp (_root_.Primrec.unpair.comp
        (snd.comp _root_.Primrec.unpair)))).pair
        ((_root_.Primrec.ofNat (List ℕ)).comp (snd.comp (_root_.Primrec.unpair.comp
          (snd.comp _root_.Primrec.unpair)))))))
      (const 0) (const 1)).to_comp
  have htest := (HasUniformCode.of_computable hh).comp hwith
  refine htest.rfind.of_eq fun i a => ?_
  congr 1
  funext k
  simp

end Code

/-- **The effective fan theorem on a box.** Let `F` be a partial map on Baire space that is
computable relative to a total oracle `p` and total on the compact box `box b`. Then there is a
uniform modulus of continuity `m` on `box b` that is computable relative to `p ⊕ b`: for every
output entry `n`, any two points of the box that agree below `m n` have the same `n`-th output.

Compactness of the box alone gives a modulus; the content is that it is computable from the
oracle, because the modulus is the least stage of a test that reads only finite prefixes of `p`
and `b`. Totality on the box is used for the existence of a passing stage and to state the
conclusion. -/
theorem StreamComputableIn.exists_uniformModulus_box {p b : ℕ → ℕ} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : StreamComputableIn (p : ℕ →. ℕ) F) (hdom : ∀ x ∈ box b, (F x).Dom) :
    ∃ m : ℕ → ℕ, (m : ℕ →. ℕ) ≤ᵀ ((p : ℕ →. ℕ) ⊕ (b : ℕ →. ℕ)) ∧
      ∀ n, ∀ x (hx : x ∈ box b) y (hy : y ∈ box b), (∀ i < m n, x i = y i) →
        (F x).get (hdom x hx) n = (F y).get (hdom y hy) n := by
  obtain ⟨c, hc⟩ := hF
  have ex := Code.exists_test hc hdom
  refine ⟨fun n => Nat.find (ex n), ?_, fun n x hx y hy hxy => ?_⟩
  · obtain ⟨d, hd⟩ := Code.hasUniformCode_modulus c
    refine turingReducible_iff_exists_code.2 ⟨d, ?_⟩
    rw [hd (p, b)]
    funext n
    refine Part.eq_some_iff.2 (Nat.mem_rfind.2 ⟨Part.mem_some_iff.2 (Nat.find_spec (ex n)).symm,
      fun {k} hk => Part.mem_some_iff.2 ?_⟩)
    simpa using Nat.find_min (ex n) hk
  · exact Code.eq_of_test hc (Nat.find_spec (ex n)) hx hxy (Part.get_mem _) (Part.get_mem _)

/-- **The effective fan theorem for Cantor space.** Let `F` be a partial map on Baire space that is
computable relative to a total oracle `p` and total on Cantor space `cantorSpace`. Then there is a
uniform modulus of continuity `m` on Cantor space that is computable relative to `p`: for every
output entry `n`, any two binary sequences that agree below `m n` have the same `n`-th output.

Compactness of Cantor space alone gives a modulus; the content is that it is computable from `p`.
This is `StreamComputableIn.exists_uniformModulus_box` for the constant bound `1`. -/
theorem StreamComputableIn.exists_uniformModulus {p : ℕ → ℕ} {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : StreamComputableIn (p : ℕ →. ℕ) F) (hdom : ∀ x ∈ cantorSpace, (F x).Dom) :
    ∃ m : ℕ → ℕ, (m : ℕ →. ℕ) ≤ᵀ (p : ℕ →. ℕ) ∧
      ∀ n, ∀ x (hx : x ∈ cantorSpace) y (hy : y ∈ cantorSpace), (∀ i < m n, x i = y i) →
        (F x).get (hdom x hx) n = (F y).get (hdom y hy) n := by
  obtain ⟨m, hm, h⟩ := StreamComputableIn.exists_uniformModulus_box (b := fun _ => 1) hF hdom
  exact ⟨m, hm.trans (Cslib.ForMathlib.join_le _ _ _ (TuringReducible.refl _)
    (Partrec.recursiveIn (Computable.const 1).partrec)), h⟩

/-- **The effective fan theorem for computable maps.** A computable partial map on Baire space that
is total on Cantor space has a computable uniform modulus of continuity on Cantor space. -/
theorem StreamComputable.exists_computable_uniformModulus {F : (ℕ → ℕ) →. (ℕ → ℕ)}
    (hF : StreamComputable F) (hdom : ∀ x ∈ cantorSpace, (F x).Dom) :
    ∃ m : ℕ → ℕ, Computable m ∧
      ∀ n, ∀ x (hx : x ∈ cantorSpace) y (hy : y ∈ cantorSpace), (∀ i < m n, x i = y i) →
        (F x).get (hdom x hx) n = (F y).get (hdom y hy) n := by
  obtain ⟨m, hm, h⟩ := StreamComputableIn.exists_uniformModulus hF hdom
  exact ⟨m, hm.partrec_of_const (s := 0), h⟩

end Cslib.ForMathlib.Nat.RecursiveIn
