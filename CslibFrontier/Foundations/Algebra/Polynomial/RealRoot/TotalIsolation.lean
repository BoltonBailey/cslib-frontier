/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.BitBounds

/-!
# Certified Real-Root Isolation with Disjoint Closed Isolating Intervals

This module refines the Sturm-bisection isolator `isolateRoots` into `isolateRootsTotal` (together
with the `Polynomial ℚ` wrapper `isolatePolyRootsTotal`), separating any adjacent isolating
intervals that share a non-root midpoint (`separateTouching`) so that consecutive intervals satisfy
strict separation `J₁.upper < J₂.lower` and define pairwise disjoint closed real intervals
`Set.Icc (J.lower : ℝ) (J.upper : ℝ)`.

For every squarefree `p : ℚ[X]` (represented computably by any `cs : List ℚ` with
`ofCoeffList cs = p`, or via `isolatePolyRootsTotal p`), the returned intervals are in strictly
monotone bijection with `{x : ℝ // Polynomial.aeval x p = 0}`, and every endpoint satisfies
explicit polynomial dyadic numerator and denominator bit bounds under `HasCoeffBitBound B cs`.

## Main definitions

* `Cslib.RealRoot.separateMidLoop`, `Cslib.RealRoot.separatePair`, `Cslib.RealRoot.separateChain`,
  `Cslib.RealRoot.separateTouching`: computable boundary separation producing strictly disjoint
  closed intervals (`J₁.upper < J₂.lower`).
* `Cslib.RealRoot.isolateRootsTotal`, `Cslib.RealRoot.totalIsolatedRoot`: computable real-root
  isolator returning pairwise disjoint closed intervals and root bijection on `List ℚ`.
* `Cslib.RealRoot.isolatePolyRootsTotal`, `Cslib.RealRoot.polyTotalIsolatedRoot`: `Polynomial ℚ`
  wrappers.

## Main results

* `Cslib.RealRoot.isolateRootsTotal_isIsolatingFor`,
  `Cslib.RealRoot.isolateRootsTotal_pairwise_lt`,
  `Cslib.RealRoot.isolateRootsTotal_pairwise_disjoint`,
  `Cslib.RealRoot.isolateRootsTotal_bijective`,
  `Cslib.RealRoot.isolateRootsTotal_bijective_of_squarefree`: soundness, strict separation,
  closed-interval disjointness, and strictly monotone bijection onto
  `{x : ℝ // Polynomial.aeval x p = 0}`.
* `Cslib.RealRoot.isolateRootsTotal_endpoint_bounds`,
  `Cslib.RealRoot.isolateRootsTotal_endpoint_bounds_of_bitBound`: dyadic numerator and denominator
  bounds on all returned endpoints.
* `Cslib.RealRoot.isolateRootsTotal_spec_of_eq`: combined specification on `List ℚ`.
* `Cslib.RealRoot.isolatePolyRootsTotal_bijective`,
  `Cslib.RealRoot.isolatePolyRootsTotal_pairwise_disjoint`,
  `Cslib.RealRoot.isolatePolyRootsTotal_endpoint_bounds_of_bitBound`: `Polynomial ℚ` theorems.

## References

`separateTouching`, `isolateRootsTotal` (refining `isolateRoots`, which may return touching
intervals, into strictly separated pairwise-disjoint closed intervals on squarefree input, with
dyadic endpoint bit bounds under `HasCoeffBitBound B cs`), and the polynomial-time certification
in `CslibFrontier.Computability.Complexity.RealAlgebraic.RootIsolation` are this library's own
construction, distinct from the mathematical Sturm-counting and root-separation ingredients below;
[BasuPollackRoy2006], §10.2, Algorithm 10.4 (pp. 373–374, over integer coefficients using
Bernstein coefficient variation and returning open rational intervals and singleton rational roots)
is related work.

* [BasuPollackRoy2006], Theorem 2.50, p. 52 (Sturm counting ingredient; adapted to `(a, b]` over
  `ℝ`)
* [Mahler1964], pp. 257–262 (discriminant/Mahler-measure separation ingredient; equation locator
  unverified)
* [Mignotte1982], Theorem 3 (pp. 260–261) and Theorem 5 with integral corollary (p. 262; Landau
  norm comparison and root-separation ingredients)
-/

public section

namespace Cslib.RealRoot

open Polynomial

/-! ### Boundary separation into strictly disjoint closed intervals -/

/-- Bisect `(a, m]` and `(m, b]` around a non-root midpoint `m` until finding `(u₁', l₂')` with
`u₁' < l₂'`, no roots in `(u₁', m]`, and no roots in `(m, l₂']`. -/
@[expose] def separateMidLoop (seq : List (List ℚ)) :
    ℕ → ℚ → ℚ → ℚ → ℕ → ℚ × ℚ
  | 0, a, _, b, _ => (a, b)
  | fuel + 1, a, m, b, vm =>
    let m₁ := (a + m) / 2
    if sturmVariationsList seq m₁ = vm then
      (m₁, m)
    else
      let m₂ := (m + b) / 2
      if sturmVariationsList seq m₂ = vm then
        (m, m₂)
      else
        separateMidLoop seq fuel m₁ m m₂ vm

/-- Dyadic bound for `separateMidLoop`: `fuel` steps increase the dyadic exponent by at most
`fuel`. -/
theorem separateMidLoop_dyadicBounded (seq : List (List ℚ)) :
    ∀ (fuel B e : ℕ) (a m b : ℚ) (vm : ℕ),
      DyadicBounded B e a → DyadicBounded B e m → DyadicBounded B e b →
      let p := separateMidLoop seq fuel a m b vm
      DyadicBounded B (e + fuel) p.1 ∧ DyadicBounded B (e + fuel) p.2
  | 0, _, _, _, _, _, _, ha, _, hb => ⟨ha, hb⟩
  | fuel + 1, B, e, a, m, b, vm, ha, hm, hb => by
    simp only [separateMidLoop]
    split_ifs
    · exact ⟨(ha.mid hm).mono (by omega), hm.mono (by omega)⟩
    · exact ⟨hm.mono (by omega), (hm.mid hb).mono (by omega)⟩
    · simpa only [Nat.add_right_comm, Nat.add_assoc] using separateMidLoop_dyadicBounded seq fuel B
        (e + 1) _ m _ vm (ha.mid hm) (hm.mono (by omega)) (hm.mid hb)

private theorem exists_root_Ioc_of_var_pos {cs : List ℚ} (hsep : (ofCoeffList cs).Separable)
    {u v : ℚ} (huv : u ≤ v)
    (hpos : 1 ≤ sturmVariationsList (sturmSeqList cs) u -
      sturmVariationsList (sturmSeqList cs) v) :
    ∃ r : ℝ, (u : ℝ) < r ∧ r ≤ (v : ℝ) ∧ ((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot r :=
  let ⟨r, hr⟩ := Finset.card_pos.mp (card_roots_Ioc_eq hsep huv ▸ hpos)
  ⟨r, (mem_roots_filter_iff hsep).mp hr⟩

private theorem separateMidLoop_spec {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    ∀ (fuel depth : ℕ) (a m b : ℚ),
      depth + fuel = mignotteBisectionDepth cs →
      a < m →
      m < b →
      sturmVariationsList (sturmSeqList cs) a - sturmVariationsList (sturmSeqList cs) m = 1 →
      sturmVariationsList (sturmSeqList cs) m - sturmVariationsList (sturmSeqList cs) b = 1 →
      ¬((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot (m : ℝ) →
      (b - a : ℝ) ≤ 2 * (cauchyBoundNat cs : ℝ) / (2 : ℝ) ^ depth →
      let res := separateMidLoop (sturmSeqList cs) fuel a m b
        (sturmVariationsList (sturmSeqList cs) m)
      let pR := (ofCoeffList cs).map (algebraMap ℚ ℝ)
      res.1 ≤ m ∧ m ≤ res.2 ∧ res.1 < res.2 ∧
        (∀ r : ℝ, (res.1 : ℝ) < r → r ≤ (m : ℝ) → ¬pR.IsRoot r) ∧
        (∀ r : ℝ, (m : ℝ) < r → r ≤ (res.2 : ℝ) → ¬pR.IsRoot r)
  | 0, depth, a, m, b, hsum, ham, hmb, hca, hcb, hnotm, hwidth => by
    obtain ⟨_, har₁, hr₁m, hr₁⟩ := exists_root_Ioc_of_var_pos hsep ham.le (by omega)
    obtain ⟨_, hmr₂, hr₂b, hr₂⟩ := exists_root_Ioc_of_var_pos hsep hmb.le (by omega)
    exact (not_two_roots_of_width_le hsep hr₁ hr₂
      ((lt_of_le_of_ne hr₁m fun h => hnotm (h ▸ hr₁)).trans hmr₂)
      har₁.le hr₂b (by omega) hwidth).elim
  | fuel + 1, depth, a, m, b, hsum, ham, hmb, hca, hcb, hnotm, hwidth => by
    dsimp only [separateMidLoop]
    split_ifs with h1 h2
    · exact ⟨(add_div_two_lt_right.mpr ham).le, le_rfl, add_div_two_lt_right.mpr ham,
        fun _ => no_root_Ioc_of_card_eq_zero hsep (add_div_two_lt_right.mpr ham).le
          (h1 ▸ Nat.sub_self _),
        fun _ h1 h2 => (h1.not_ge h2).elim⟩
    · exact ⟨le_rfl, (left_lt_add_div_two.mpr hmb).le, left_lt_add_div_two.mpr hmb,
        fun _ h1 h2 => (h1.not_ge h2).elim,
        fun _ => no_root_Ioc_of_card_eq_zero hsep (left_lt_add_div_two.mpr hmb).le
          (h2 ▸ Nat.sub_self _)⟩
    · have := sturmVariationsList_antitone hsep (left_lt_add_div_two.mpr ham).le
      have := sturmVariationsList_antitone hsep (add_div_two_lt_right.mpr ham).le
      have := sturmVariationsList_antitone hsep (left_lt_add_div_two.mpr hmb).le
      have := sturmVariationsList_antitone hsep (add_div_two_lt_right.mpr hmb).le
      exact separateMidLoop_spec hsep fuel (depth + 1) _ m _ (by omega)
        (add_div_two_lt_right.mpr ham) (left_lt_add_div_two.mpr hmb)
        (by omega) (by omega) hnotm <| by
          rw [pow_succ, ← div_div]
          push_cast
          linarith

/-- Separate the boundary between two consecutive isolating intervals `I₁` and `I₂`, returning
`(u₁', l₂')` with `I₁.lower ≤ u₁' ≤ I₁.upper`, `I₂.lower ≤ l₂' ≤ I₂.upper`, and `u₁' < l₂'`. -/
@[expose] def separatePair (t : List ℚ) (seq : List (List ℚ)) (depth : ℕ)
    (I₁ I₂ : RootInterval) : ℚ × ℚ :=
  if I₁.upper < I₂.lower then
    (I₁.upper, I₂.lower)
  else if evalCoeffList I₁.lower t = 0 then
    (I₁.lower, I₂.lower)
  else
    let vm := sturmVariationsList seq I₁.upper
    separateMidLoop seq depth I₁.lower I₁.upper I₂.upper vm

/-- Dyadic bound for `separatePair`. -/
theorem separatePair_dyadicBounded (t : List ℚ) (seq : List (List ℚ))
    (depth B e : ℕ) (I₁ I₂ : RootInterval)
    (h1l : DyadicBounded B e I₁.lower) (h1u : DyadicBounded B e I₁.upper)
    (h2l : DyadicBounded B e I₂.lower) (h2u : DyadicBounded B e I₂.upper) :
    let p := separatePair t seq depth I₁ I₂
    DyadicBounded B (e + depth) p.1 ∧ DyadicBounded B (e + depth) p.2 := by
  simp only [separatePair]
  split_ifs
  · exact ⟨h1u.mono (by omega), h2l.mono (by omega)⟩
  · exact ⟨h1l.mono (by omega), h2l.mono (by omega)⟩
  · exact separateMidLoop_dyadicBounded seq depth B e I₁.lower I₁.upper I₂.upper _ h1l h1u h2u

private theorem lt_and_var_sub_eq_one_of_isIsolatingFor {cs : List ℚ}
    (hsep : (ofCoeffList cs).Separable) {I : RootInterval}
    (hiso : I.IsIsolatingFor ((ofCoeffList cs).map (algebraMap ℚ ℝ)))
    (hnotl : ¬((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot (I.lower : ℝ)) :
    I.lower < I.upper ∧
      sturmVariationsList (sturmSeqList cs) I.lower -
        sturmVariationsList (sturmSeqList cs) I.upper = 1 := by
  obtain ⟨r₀, ⟨hl, hu, hr₀⟩, huniq⟩ := hiso.2
  have hlt : (I.lower : ℝ) < r₀ := lt_of_le_of_ne hl fun h => hnotl (h ▸ hr₀)
  refine ⟨Rat.cast_lt.mp (hlt.trans_le hu), (card_roots_Ioc_eq hsep hiso.1).trans ?_⟩
  convert Finset.card_singleton r₀
  ext x
  rw [mem_roots_filter_iff hsep, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2, h3⟩ => huniq x ⟨h1.le, h2, h3⟩, fun h => h ▸ ⟨hlt, hu, hr₀⟩⟩

private theorem separatePair_spec {cs : List ℚ} (hsep : (ofCoeffList cs).Separable)
    {I₁ I₂ : RootInterval}
    (hiso₁ : I₁.IsIsolatingFor ((ofCoeffList cs).map (algebraMap ℚ ℝ)))
    (hiso₂ : I₂.IsIsolatingFor ((ofCoeffList cs).map (algebraMap ℚ ℝ)))
    (hb₁ : -(cauchyBoundNat cs : ℚ) ≤ I₁.lower)
    (hb₂ : I₂.upper ≤ (cauchyBoundNat cs : ℚ))
    (hgap : IntervalGapOk ((ofCoeffList cs).map (algebraMap ℚ ℝ)) I₁ I₂) :
    let res := separatePair (CoeffList.trim cs) (sturmSeqList cs)
      (mignotteBisectionDepth cs) I₁ I₂
    let pR := (ofCoeffList cs).map (algebraMap ℚ ℝ)
    res.1 ≤ I₁.upper ∧ I₂.lower ≤ res.2 ∧ res.1 < res.2 ∧
      (∀ r : ℝ, (I₁.lower : ℝ) ≤ r ∧ r ≤ (I₁.upper : ℝ) ∧ pR.IsRoot r → r ≤ (res.1 : ℝ)) ∧
      (∀ r : ℝ, (I₂.lower : ℝ) ≤ r ∧ r ≤ (I₂.upper : ℝ) ∧ pR.IsRoot r → (res.2 : ℝ) ≤ r) := by
  simp only [separatePair]
  split_ifs with hlt hel
  · exact ⟨le_rfl, le_rfl, hlt, fun _ h => h.2.1, fun _ h => h.1⟩
  · obtain ⟨heq_m, hnotm⟩ := Or.resolve_left hgap hlt
    have hl_root : ((ofCoeffList cs).map (algebraMap ℚ ℝ)).IsRoot (I₁.lower : ℝ) :=
      (eval_rat_eq_zero_iff cs I₁.lower).mp hel
    exact ⟨hiso₁.1, le_rfl,
      heq_m ▸ lt_of_le_of_ne hiso₁.1 fun h => hnotm (congrArg (Rat.cast (K := ℝ)) h ▸ hl_root),
      fun r hr => (hiso₁.2.unique hr ⟨le_rfl, Rat.cast_le.mpr hiso₁.1, hl_root⟩).le, fun _ h => h.1⟩
  · obtain ⟨heq_m, hnotm⟩ := Or.resolve_left hgap hlt
    obtain ⟨ham, hca⟩ := lt_and_var_sub_eq_one_of_isIsolatingFor hsep hiso₁ fun h =>
      hel ((eval_rat_eq_zero_iff cs I₁.lower).mpr h)
    obtain ⟨hmb, hcb⟩ := lt_and_var_sub_eq_one_of_isIsolatingFor hsep hiso₂ (heq_m ▸ hnotm)
    obtain ⟨hm2, hm3, hmlt, hno1, hno2⟩ := separateMidLoop_spec hsep (mignotteBisectionDepth cs) 0
      I₁.lower I₁.upper I₂.upper (Nat.zero_add _) ham (heq_m ▸ hmb) hca (heq_m ▸ hcb) hnotm <| by
        simpa only [pow_zero, div_one, Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
          using Rat.cast_le (K := ℝ).mpr
            (show I₂.upper - I₁.lower ≤ 2 * (cauchyBoundNat cs : ℚ) by linarith)
    exact ⟨hm2, heq_m ▸ hm3, hmlt,
      fun r ⟨_, hru, hrr⟩ => le_of_not_gt fun hgt => hno1 r hgt hru hrr,
      fun r ⟨hrl, _, hrr⟩ => le_of_not_gt fun hgt =>
        hno2 r (lt_of_le_of_ne (congrArg (Rat.cast (K := ℝ)) heq_m ▸ hrl)
          fun h => hnotm (h ▸ hrr)) hgt.le hrr⟩

/-- Walk a chain of isolating intervals carrying an updated `curLower` endpoint and separating
every adjacent pair. -/
@[expose] def separateChain (t : List ℚ) (seq : List (List ℚ)) (depth : ℕ)
    (curLower : ℚ) : List RootInterval → List RootInterval
  | [] => []
  | [I] => [{ lower := curLower, upper := I.upper }]
  | I₁ :: I₂ :: rest =>
    let p := separatePair t seq depth I₁ I₂
    { lower := curLower, upper := p.1 } :: separateChain t seq depth p.2 (I₂ :: rest)

/-- Separate all touching adjacent boundaries in a list of isolating intervals. -/
@[expose] def separateTouching (t : List ℚ) (seq : List (List ℚ)) (depth : ℕ) :
    List RootInterval → List RootInterval
  | [] => []
  | I₀ :: rest => separateChain t seq depth I₀.lower (I₀ :: rest)

private theorem separateChain_length (t : List ℚ) (seq : List (List ℚ)) (depth : ℕ) :
    ∀ (L : List RootInterval) (curLower : ℚ),
      (separateChain t seq depth curLower L).length = L.length
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: I₂ :: rest, _ => congrArg Nat.succ (separateChain_length t seq depth (I₂ :: rest) _)

theorem separateTouching_length (t : List ℚ) (seq : List (List ℚ)) (depth : ℕ)
    (L : List RootInterval) :
    (separateTouching t seq depth L).length = L.length :=
  match L with
  | [] => rfl
  | I₀ :: rest => separateChain_length t seq depth (I₀ :: rest) I₀.lower

/-- Dyadic bound for `separateChain`. -/
theorem separateChain_dyadicBounded (t : List ℚ) (seq : List (List ℚ))
    (depth B e : ℕ) :
    ∀ (L : List RootInterval) (curLower : ℚ),
      DyadicBounded B (e + depth) curLower →
      (∀ I ∈ L, DyadicBounded B e I.lower ∧ DyadicBounded B e I.upper) →
      ∀ J ∈ separateChain t seq depth curLower L,
        DyadicBounded B (e + depth) J.lower ∧ DyadicBounded B (e + depth) J.upper
  | [], _, _, _ => fun _ h => (List.not_mem_nil h).elim
  | [_], _, hcur, hL => fun _ h =>
      List.mem_singleton.mp h ▸ ⟨hcur, (hL _ List.mem_cons_self).2.mono (by omega)⟩
  | I₁ :: I₂ :: rest, _, hcur, hL => fun J hJ =>
      have hp := separatePair_dyadicBounded t seq depth B e I₁ I₂ (hL _ List.mem_cons_self).1
        (hL _ List.mem_cons_self).2 (hL _ (List.mem_cons_of_mem _ List.mem_cons_self)).1
        (hL _ (List.mem_cons_of_mem _ List.mem_cons_self)).2
      (List.mem_cons.mp hJ).elim (· ▸ ⟨hcur, hp.1⟩)
        (separateChain_dyadicBounded t seq depth B e (I₂ :: rest) _ hp.2
          (fun I hI => hL I (List.mem_cons_of_mem I₁ hI)) J)

private theorem isolating_shrink {pR : ℝ[X]} {I : RootInterval} {l u : ℚ}
    (hiso : I.IsIsolatingFor pR) (hl : I.lower ≤ l) (hu : u ≤ I.upper)
    (hrl : ∀ r : ℝ, (I.lower : ℝ) ≤ r ∧ r ≤ (I.upper : ℝ) ∧ pR.IsRoot r → (l : ℝ) ≤ r)
    (hru : ∀ r : ℝ, (I.lower : ℝ) ≤ r ∧ r ≤ (I.upper : ℝ) ∧ pR.IsRoot r → r ≤ (u : ℝ)) :
    ({ lower := l, upper := u } : RootInterval).IsIsolatingFor pR ∧
      ∀ r : ℝ, ((I.lower : ℝ) ≤ r ∧ r ≤ (I.upper : ℝ) ∧ pR.IsRoot r) →
        (l : ℝ) ≤ r ∧ r ≤ (u : ℝ) :=
  let ⟨r₀, hr₀, huniq⟩ := hiso.2
  ⟨⟨Rat.cast_le.mp ((hrl r₀ hr₀).trans (hru r₀ hr₀)), r₀, ⟨hrl r₀ hr₀, hru r₀ hr₀, hr₀.2.2⟩,
    fun r ⟨h1, h2, h3⟩ =>
      huniq r ⟨(Rat.cast_le.mpr hl).trans h1, h2.trans (Rat.cast_le.mpr hu), h3⟩⟩,
    fun r hr => ⟨hrl r hr, hru r hr⟩⟩

private theorem separateChain_spec {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    ∀ (rest : List RootInterval) (I₀ : RootInterval) (curLower : ℚ),
      let pR := (ofCoeffList cs).map (algebraMap ℚ ℝ)
      let b : ℚ := (cauchyBoundNat cs : ℚ)
      (∀ I ∈ I₀ :: rest, I.IsIsolatingFor pR ∧ -b ≤ I.lower ∧ I.upper ≤ b) →
      (I₀ :: rest).Pairwise (IntervalGapOk pR) →
      I₀.lower ≤ curLower →
      (∀ r : ℝ, (I₀.lower : ℝ) ≤ r ∧ r ≤ (I₀.upper : ℝ) ∧ pR.IsRoot r → (curLower : ℝ) ≤ r) →
      let out := separateChain (CoeffList.trim cs) (sturmSeqList cs) (mignotteBisectionDepth cs)
        curLower (I₀ :: rest)
      (∀ J ∈ out, curLower ≤ J.lower) ∧
      out.Pairwise (fun A B => A.upper < B.lower) ∧
      ∀ (k : ℕ) (hk : k < (I₀ :: rest).length),
        let I := (I₀ :: rest)[k]
        let J := out[k]'(by rw [separateChain_length]; exact hk)
        J.IsIsolatingFor pR ∧
          ∀ r : ℝ, ((I.lower : ℝ) ≤ r ∧ r ≤ (I.upper : ℝ) ∧ pR.IsRoot r) →
            (J.lower : ℝ) ≤ r ∧ r ≤ (J.upper : ℝ)
  | [], I₀, curLower, hiso_all, _, hcur_le, hcur_root =>
    ⟨by simp [separateChain], List.pairwise_singleton _ _, fun
      | 0, _ => isolating_shrink (hiso_all I₀ List.mem_cons_self).1 hcur_le le_rfl hcur_root
          (fun _ h => h.2.1)
      | _ + 1, hk => (Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ hk)).elim⟩
  | I₁ :: rest', I₀, curLower, hiso_all, hpw, hcur_le, hcur_root => by
    have hI₀ := hiso_all I₀ List.mem_cons_self
    rcases List.pairwise_cons.mp hpw with ⟨hgap, hpw_tail⟩
    rcases separatePair_spec hsep hI₀.1 (hiso_all I₁ (List.mem_cons_of_mem _ List.mem_cons_self)).1
        hI₀.2.1 (hiso_all I₁ (List.mem_cons_of_mem _ List.mem_cons_self)).2.2
        (hgap I₁ List.mem_cons_self) with ⟨hp2, hp3, hplt, hproot1, hproot2⟩
    rcases separateChain_spec hsep rest' I₁ _ (fun I hI => hiso_all I (List.mem_cons_of_mem I₀ hI))
        hpw_tail hp3 hproot2 with ⟨htail_low, htail_pw, htail_idx⟩
    have h0 := isolating_shrink hI₀.1 hcur_le hp2 hcur_root hproot1
    exact ⟨fun J hJ => (List.mem_cons.mp hJ).elim (· ▸ le_rfl) fun hB =>
        h0.1.1.trans (hplt.trans_le (htail_low J hB)).le,
      List.pairwise_cons.mpr ⟨fun B hB => hplt.trans_le (htail_low B hB), htail_pw⟩,
      fun | 0, _ => h0 | k' + 1, hk => htail_idx k' (Nat.lt_of_succ_lt_succ hk)⟩

/-! ### Computable isolator returning strictly disjoint closed intervals -/

/-- Computable Sturm-bisection real-root isolator on `List ℚ` returning strictly disjoint closed
rational intervals (`J₁.upper < J₂.lower`). -/
@[expose] def isolateRootsTotal (cs : List ℚ) : List RootInterval :=
  let t := CoeffList.trim cs
  if t.isEmpty then
    []
  else
    let seq := sturmSeqList cs
    let b : ℚ := (cauchyBoundNat cs : ℚ)
    let depth := mignotteBisectionDepth cs
    let vLeft := sturmVariationsList seq (-b)
    let vRight := sturmVariationsList seq b
    let raw := isolateIoc t seq depth depth (-b) b vLeft vRight
    separateTouching t seq depth raw

theorem isolateRootsTotal_eq_separateTouching (cs : List ℚ) :
    isolateRootsTotal cs =
      separateTouching (CoeffList.trim cs) (sturmSeqList cs) (mignotteBisectionDepth cs)
        (isolateRoots cs) := by
  simp only [isolateRootsTotal, isolateRoots]
  split_ifs <;> rfl

/-- `isolateRootsTotal cs` has the exact same length as `isolateRoots cs`. -/
theorem isolateRootsTotal_length_eq (cs : List ℚ) :
    (isolateRootsTotal cs).length = (isolateRoots cs).length := by
  rw [isolateRootsTotal_eq_separateTouching, separateTouching_length]

/-- Unconditional dyadic numerator and denominator bounds on every endpoint in
`isolateRootsTotal cs`. -/
theorem isolateRootsTotal_endpoint_bounds (cs : List ℚ) :
    ∀ J ∈ isolateRootsTotal cs,
      let b := cauchyBoundNat cs
      let e := 3 * mignotteBisectionDepth cs
      DyadicBounded b e J.lower ∧ DyadicBounded b e J.upper ∧
        J.lower.den ≤ 2 ^ e ∧ J.upper.den ≤ 2 ^ e ∧
        Int.natAbs J.lower.num ≤ b * 2 ^ e ∧ Int.natAbs J.upper.num ≤ b * 2 ^ e := by
  rw [isolateRootsTotal_eq_separateTouching]
  cases hL : isolateRoots cs with
  | nil => simp [separateTouching]
  | cons I₀ rest =>
    exact fun J hJ =>
      have ⟨hlow, hup⟩ := (Nat.succ_mul 2 _).symm ▸ separateChain_dyadicBounded (CoeffList.trim cs)
        (sturmSeqList cs) (mignotteBisectionDepth cs) (cauchyBoundNat cs)
        (2 * mignotteBisectionDepth cs) (I₀ :: rest) I₀.lower
        ((isolateRoots_dyadicBounded cs I₀ (hL ▸ List.mem_cons_self)).1.mono (by omega))
        (fun I hI => isolateRoots_dyadicBounded cs I (hL ▸ hI)) J hJ
      ⟨hlow, hup, hlow.den_le, hup.den_le, hlow.natAbs_num_le, hup.natAbs_num_le⟩

private theorem isolateRootsTotal_spec {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    let pR := (ofCoeffList cs).map (algebraMap ℚ ℝ)
    (isolateRootsTotal cs).Pairwise (fun A B => A.upper < B.lower) ∧
      ∀ (k : ℕ) (hk : k < (isolateRoots cs).length),
        let I := (isolateRoots cs)[k]
        let J := (isolateRootsTotal cs)[k]'(by rw [isolateRootsTotal_length_eq]; exact hk)
        J.IsIsolatingFor pR ∧
          ∀ r : ℝ, ((I.lower : ℝ) ≤ r ∧ r ≤ (I.upper : ℝ) ∧ pR.IsRoot r) →
            (J.lower : ℝ) ≤ r ∧ r ≤ (J.upper : ℝ) := by
  by_cases hnil : isolateRoots cs = []
  · exact ⟨by simp [isolateRootsTotal_eq_separateTouching, hnil, separateTouching],
      fun _ hk => (Nat.not_lt_zero _ (hnil ▸ hk)).elim⟩
  · obtain ⟨I₀, rest, hL⟩ := List.exists_cons_of_ne_nil hnil
    have htot : isolateRootsTotal cs = separateChain (CoeffList.trim cs) (sturmSeqList cs)
        (mignotteBisectionDepth cs) I₀.lower (I₀ :: rest) :=
      (isolateRootsTotal_eq_separateTouching cs).trans (congrArg _ hL)
    have hsc := (separateChain_spec hsep rest I₀ I₀.lower
      (fun I hI => ⟨isolateRoots_isIsolatingFor hsep I (hL ▸ hI),
        isolateRoots_mem_cauchy hsep I (hL ▸ hI)⟩)
      (hL ▸ isolateRoots_intervalGapOk hsep) le_rfl (fun _ h => h.1)).2
    exact ⟨htot ▸ hsc.1, fun k hk => by
      simpa only [List.getElem_of_eq hL hk, List.getElem_of_eq htot _] using hsc.2 k (hL ▸ hk)⟩

/-- Soundness: every interval in `isolateRootsTotal cs` isolates a unique real root of
`(ofCoeffList cs).map (algebraMap ℚ ℝ)`. -/
theorem isolateRootsTotal_isIsolatingFor {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    ∀ J ∈ isolateRootsTotal cs, J.IsIsolatingFor ((ofCoeffList cs).map (algebraMap ℚ ℝ)) :=
  fun _ hJ =>
    let ⟨idx, hidx, h⟩ := List.mem_iff_getElem.mp hJ
    h ▸ ((isolateRootsTotal_spec hsep).2 idx (isolateRootsTotal_length_eq cs ▸ hidx)).1

/-- Soundness in `Polynomial.aeval` form: every interval `J ∈ isolateRootsTotal cs` satisfies
`J.lower ≤ J.upper` and contains a unique `x : ℝ` with `Polynomial.aeval x (ofCoeffList cs) = 0`. -/
theorem isolateRootsTotal_aeval_unique {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    ∀ J ∈ isolateRootsTotal cs, J.lower ≤ J.upper ∧
      ∃! x : ℝ, x ∈ Set.Icc (J.lower : ℝ) (J.upper : ℝ) ∧
        Polynomial.aeval x (ofCoeffList cs) = 0 := fun J hJ => by
  obtain ⟨hle, r₀, ⟨hl, hu, hr₀⟩, huniq⟩ := isolateRootsTotal_isIsolatingFor hsep J hJ
  simp only [IsRoot.def, Polynomial.eval_map_algebraMap] at hr₀ huniq
  exact ⟨hle, r₀, ⟨⟨hl, hu⟩, hr₀⟩, fun x ⟨⟨hxl, hxu⟩, hx0⟩ => huniq x ⟨hxl, hxu, hx0⟩⟩

/-- Strict separation: every pair of intervals in `isolateRootsTotal cs` satisfies
`J₁.upper < J₂.lower`. -/
theorem isolateRootsTotal_pairwise_lt {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    (isolateRootsTotal cs).Pairwise (fun J₁ J₂ => J₁.upper < J₂.lower) :=
  (isolateRootsTotal_spec hsep).1

/-- Closed-interval disjointness: the closed intervals `Set.Icc (J.lower : ℝ) (J.upper : ℝ)` of
`isolateRootsTotal cs` are pairwise disjoint. -/
theorem isolateRootsTotal_pairwise_disjoint {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    (isolateRootsTotal cs).Pairwise
      (Function.onFun Disjoint fun J => Set.Icc (J.lower : ℝ) (J.upper : ℝ)) :=
  (isolateRootsTotal_pairwise_lt hsep).imp fun hlt =>
    Set.disjoint_left.mpr fun _ hx₁ hx₂ =>
      (hx₁.2.trans_lt (Rat.cast_lt.mpr hlt)).not_ge hx₂.1

/-- The unique real root `x : ℝ` with `Polynomial.aeval x (ofCoeffList cs) = 0` inside the `i`-th
interval of `isolateRootsTotal cs`. -/
noncomputable def totalIsolatedRoot {cs : List ℚ} (hsep : (ofCoeffList cs).Separable)
    (i : Fin (isolateRootsTotal cs).length) :
    {x : ℝ // Polynomial.aeval x (ofCoeffList cs) = 0} :=
  let i₀ : Fin (isolateRoots cs).length := ⟨i.val, (isolateRootsTotal_length_eq cs) ▸ i.isLt⟩
  let r := isolatedRoot hsep i₀
  ⟨r.val, by
    have h := r.property
    rwa [IsRoot.def, Polynomial.eval_map_algebraMap] at h⟩

/-- `totalIsolatedRoot hsep i` lies in the `i`-th closed interval of `isolateRootsTotal cs`. -/
theorem totalIsolatedRoot_mem {cs : List ℚ} (hsep : (ofCoeffList cs).Separable)
    (i : Fin (isolateRootsTotal cs).length) :
    let J := (isolateRootsTotal cs)[i]
    (totalIsolatedRoot hsep i).val ∈ Set.Icc (J.lower : ℝ) (J.upper : ℝ) :=
  let i₀ : Fin (isolateRoots cs).length := ⟨i.val, isolateRootsTotal_length_eq cs ▸ i.isLt⟩
  ((isolateRootsTotal_spec hsep).2 i.val i₀.isLt).2 _
    ⟨(isolatedRoot_mem hsep i₀).1, (isolatedRoot_mem hsep i₀).2, (isolatedRoot hsep i₀).property⟩

/-- The real roots indexed by `totalIsolatedRoot hsep` are strictly increasing. -/
theorem totalIsolatedRoot_strictMono {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    StrictMono (fun i : Fin (isolateRootsTotal cs).length => (totalIsolatedRoot hsep i).val) :=
  fun _ _ hij => isolatedRoot_strictMono hsep hij

/-- Bijection between `Fin (isolateRootsTotal cs).length` and
`{x : ℝ // Polynomial.aeval x (ofCoeffList cs) = 0}` for separable `ofCoeffList cs`. -/
theorem isolateRootsTotal_bijective {cs : List ℚ} (hsep : (ofCoeffList cs).Separable) :
    Function.Bijective (totalIsolatedRoot hsep) := by
  refine ⟨fun _ _ h => (totalIsolatedRoot_strictMono hsep).injective (congrArg Subtype.val h),
    fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨i₀, hi₀⟩ := (isolateRoots_bijective hsep).2
    ⟨x, by rwa [IsRoot.def, Polynomial.eval_map_algebraMap]⟩
  exact ⟨⟨i₀.val, (isolateRootsTotal_length_eq cs).symm ▸ i₀.isLt⟩,
    Subtype.ext (show (isolatedRoot hsep i₀).val = _ from congrArg Subtype.val hi₀)⟩

/-- Squarefree bijection form for `isolateRootsTotal cs`. -/
theorem isolateRootsTotal_bijective_of_squarefree {cs : List ℚ}
    (hsq : Squarefree (ofCoeffList cs)) :
    Function.Bijective (totalIsolatedRoot (PerfectField.separable_iff_squarefree.mpr hsq)) :=
  isolateRootsTotal_bijective (PerfectField.separable_iff_squarefree.mpr hsq)

/-- Explicit polynomial endpoint numerator and denominator bounds in `(cs.length, B)` under
`HasCoeffBitBound B cs`: every returned endpoint has denominator `≤ 2 ^ E` and numerator
`natAbs ≤ 3 * 2 ^ (2 * B + E)`, where `E = 3 * (cs.length + 2) ^ 2 * (B + 2)`. -/
theorem isolateRootsTotal_endpoint_bounds_of_bitBound {B : ℕ} {cs : List ℚ}
    (hB : HasCoeffBitBound B cs) :
    ∀ J ∈ isolateRootsTotal cs,
      let E := 3 * (cs.length + 2) ^ 2 * (B + 2)
      J.lower.den ≤ 2 ^ E ∧ J.upper.den ≤ 2 ^ E ∧
        Int.natAbs J.lower.num ≤ 3 * 2 ^ (2 * B + E) ∧
        Int.natAbs J.upper.num ≤ 3 * 2 ^ (2 * B + E) := fun J hJ => by
  rcases isolateRootsTotal_endpoint_bounds cs J hJ with ⟨_, _, hlden, huden, hlnum, hunum⟩
  have hpow : 2 ^ (3 * mignotteBisectionDepth cs) ≤ 2 ^ (3 * (cs.length + 2) ^ 2 * (B + 2)) :=
    Nat.pow_le_pow_right zero_lt_two
      ((Nat.mul_le_mul_left 3 (mignotteBisectionDepth_le_of_bitBound hB)).trans_eq
        (Nat.mul_assoc 3 _ _).symm)
  have hmul : cauchyBoundNat cs * 2 ^ (3 * mignotteBisectionDepth cs) ≤
      3 * 2 ^ (2 * B + 3 * (cs.length + 2) ^ 2 * (B + 2)) :=
    (Nat.mul_le_mul (show cauchyBoundNat cs ≤ 3 * 2 ^ (2 * B) by
        linarith [cauchyBoundNat_le_of_bitBound hB, @Nat.one_le_two_pow (2 * B)]) hpow).trans_eq
      (by rw [Nat.pow_add, mul_assoc])
  exact ⟨hlden.trans hpow, huden.trans hpow, hlnum.trans hmul, hunum.trans hmul⟩

/-- Combined specification of the computable isolator `isolateRootsTotal cs` for any squarefree
`p : ℚ[X]` represented by `cs : List ℚ` (`ofCoeffList cs = p`) with coefficient bit bound `B`:
isolating `aeval` soundness, strict separation `J₁.upper < J₂.lower`, pairwise disjoint closed real
intervals `Set.Icc`, strictly monotone bijection onto `{x : ℝ // Polynomial.aeval x p = 0}`, and
polynomial dyadic endpoint numerator/denominator bounds. -/
theorem isolateRootsTotal_spec_of_eq {B : ℕ} {cs : List ℚ} {p : ℚ[X]}
    (hp : ofCoeffList cs = p) (hsq : Squarefree p) (hB : HasCoeffBitBound B cs) :
    (∀ J ∈ isolateRootsTotal cs, J.lower ≤ J.upper ∧
      ∃! x : ℝ, x ∈ Set.Icc (J.lower : ℝ) (J.upper : ℝ) ∧ Polynomial.aeval x p = 0) ∧
    (isolateRootsTotal cs).Pairwise (fun J₁ J₂ => J₁.upper < J₂.lower) ∧
    (isolateRootsTotal cs).Pairwise
      (Function.onFun Disjoint fun J => Set.Icc (J.lower : ℝ) (J.upper : ℝ)) ∧
    (∃ f : Fin (isolateRootsTotal cs).length → {x : ℝ // Polynomial.aeval x p = 0},
      Function.Bijective f ∧
      StrictMono (fun i => (f i).val) ∧
      ∀ i,
        let J := (isolateRootsTotal cs)[i]
        (f i).val ∈ Set.Icc (J.lower : ℝ) (J.upper : ℝ)) ∧
    (∀ J ∈ isolateRootsTotal cs,
      let E := 3 * (cs.length + 2) ^ 2 * (B + 2)
      J.lower.den ≤ 2 ^ E ∧ J.upper.den ≤ 2 ^ E ∧
        Int.natAbs J.lower.num ≤ 3 * 2 ^ (2 * B + E) ∧
        Int.natAbs J.upper.num ≤ 3 * 2 ^ (2 * B + E)) := by
  subst hp
  have hsep := PerfectField.separable_iff_squarefree.mpr hsq
  exact ⟨isolateRootsTotal_aeval_unique hsep, isolateRootsTotal_pairwise_lt hsep,
    isolateRootsTotal_pairwise_disjoint hsep,
    ⟨totalIsolatedRoot hsep, isolateRootsTotal_bijective hsep, totalIsolatedRoot_strictMono hsep,
      totalIsolatedRoot_mem hsep⟩, isolateRootsTotal_endpoint_bounds_of_bitBound hB⟩

/-! ### `Polynomial ℚ` wrappers -/

/-- Pure list of strictly disjoint isolating rational intervals for `p : ℚ[X]`. -/
noncomputable def isolatePolyRootsTotal (p : ℚ[X]) : List RootInterval :=
  isolateRootsTotal (p.coeffsBelow (p.natDegree + 1))

theorem isolatePolyRootsTotal_eq (p : ℚ[X]) :
    isolatePolyRootsTotal p = isolateRootsTotal (p.coeffsBelow (p.natDegree + 1)) := by
  rfl

/-- Recovering `p.coeffsBelow (p.natDegree + 1)` from a coefficient list `cs` of length
`p.natDegree + 1` representing `p`. -/
theorem coeffsBelow_eq_of_ofCoeffList {cs : List ℚ} {p : ℚ[X]}
    (hp : ofCoeffList cs = p) (hlen : cs.length = p.natDegree + 1) :
    p.coeffsBelow (p.natDegree + 1) = cs := by
  refine List.ext_getElem (by rw [Polynomial.length_coeffsBelow, hlen]) fun i hi1 hi2 => ?_
  simpa only [Polynomial.coeff_ofCoeffList, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2, Option.getD_some] using
    congrArg (fun q : ℚ[X] => q.coeff i)
      ((Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_self p.natDegree)).trans hp.symm)

/-- Soundness for `isolatePolyRootsTotal p` on squarefree `p : ℚ[X]`. -/
theorem isolatePolyRootsTotal_isIsolatingFor {p : ℚ[X]} (hsq : Squarefree p) :
    ∀ J ∈ isolatePolyRootsTotal p, J.IsIsolatingFor (p.map (algebraMap ℚ ℝ)) := by
  simpa only [isolatePolyRootsTotal,
    Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_self p.natDegree)] using
    isolateRootsTotal_isIsolatingFor (polySeparable hsq)

/-- `Polynomial.aeval` soundness for `isolatePolyRootsTotal p` on squarefree `p : ℚ[X]`. -/
theorem isolatePolyRootsTotal_aeval_unique {p : ℚ[X]} (hsq : Squarefree p) :
    ∀ J ∈ isolatePolyRootsTotal p, J.lower ≤ J.upper ∧
      ∃! x : ℝ, x ∈ Set.Icc (J.lower : ℝ) (J.upper : ℝ) ∧ Polynomial.aeval x p = 0 := fun J hJ => by
  simpa only [Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_self p.natDegree)] using
    isolateRootsTotal_aeval_unique (polySeparable hsq) J hJ

/-- Strict separation `J₁.upper < J₂.lower` for `isolatePolyRootsTotal p`. -/
theorem isolatePolyRootsTotal_pairwise_lt {p : ℚ[X]} (hsq : Squarefree p) :
    (isolatePolyRootsTotal p).Pairwise (fun J₁ J₂ => J₁.upper < J₂.lower) :=
  isolateRootsTotal_pairwise_lt (polySeparable hsq)

/-- Pairwise disjointness of closed intervals `Set.Icc (J.lower : ℝ) (J.upper : ℝ)` for
`isolatePolyRootsTotal p`. -/
theorem isolatePolyRootsTotal_pairwise_disjoint {p : ℚ[X]} (hsq : Squarefree p) :
    (isolatePolyRootsTotal p).Pairwise
      (Function.onFun Disjoint fun J => Set.Icc (J.lower : ℝ) (J.upper : ℝ)) :=
  isolateRootsTotal_pairwise_disjoint (polySeparable hsq)

/-- The unique real root `x : ℝ` with `Polynomial.aeval x p = 0` inside the `i`-th interval of
`isolatePolyRootsTotal p`. -/
noncomputable def polyTotalIsolatedRoot {p : ℚ[X]} (hsq : Squarefree p)
    (i : Fin (isolatePolyRootsTotal p).length) :
    {x : ℝ // Polynomial.aeval x p = 0} :=
  let r := totalIsolatedRoot (polySeparable hsq) i
  ⟨r.val, by
    have heq : ofCoeffList (p.coeffsBelow (p.natDegree + 1)) = p :=
      Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_self p.natDegree)
    simpa only [heq] using r.property⟩

/-- Membership of `polyTotalIsolatedRoot hsq i` in the `i`-th closed interval of
`isolatePolyRootsTotal p`. -/
theorem polyTotalIsolatedRoot_mem {p : ℚ[X]} (hsq : Squarefree p)
    (i : Fin (isolatePolyRootsTotal p).length) :
    let J := (isolatePolyRootsTotal p)[i]
    (polyTotalIsolatedRoot hsq i).val ∈ Set.Icc (J.lower : ℝ) (J.upper : ℝ) :=
  totalIsolatedRoot_mem (polySeparable hsq) i

/-- `polyTotalIsolatedRoot hsq` is strictly increasing across
`Fin (isolatePolyRootsTotal p).length`. -/
theorem polyTotalIsolatedRoot_strictMono {p : ℚ[X]} (hsq : Squarefree p) :
    StrictMono (fun i : Fin (isolatePolyRootsTotal p).length =>
      (polyTotalIsolatedRoot hsq i).val) :=
  totalIsolatedRoot_strictMono (polySeparable hsq)

/-- For every squarefree `p : ℚ[X]`, `polyTotalIsolatedRoot hsq` is a bijection onto
`{x : ℝ // Polynomial.aeval x p = 0}`. -/
theorem isolatePolyRootsTotal_bijective {p : ℚ[X]} (hsq : Squarefree p) :
    Function.Bijective (polyTotalIsolatedRoot hsq) := by
  refine ⟨fun _ _ h => (polyTotalIsolatedRoot_strictMono hsq).injective (congrArg Subtype.val h),
    fun ⟨x, hx⟩ => ?_⟩
  obtain ⟨i, hi⟩ := (isolateRootsTotal_bijective (polySeparable hsq)).2
    ⟨x, by rwa [Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_self _)]⟩
  exact ⟨i, Subtype.ext
    (show (totalIsolatedRoot (polySeparable hsq) i).val = _ from congrArg Subtype.val hi)⟩

/-- Polynomial dyadic numerator/denominator bounds on all endpoints of `isolatePolyRootsTotal p`
given a bit-length bound `B` on `p`'s coefficients. -/
theorem isolatePolyRootsTotal_endpoint_bounds_of_bitBound {B : ℕ} {p : ℚ[X]}
    (hB : ∀ i ≤ p.natDegree, Int.natAbs (p.coeff i).num ≤ 2 ^ B ∧ (p.coeff i).den ≤ 2 ^ B) :
    ∀ J ∈ isolatePolyRootsTotal p,
      let E := 3 * (p.natDegree + 3) ^ 2 * (B + 2)
      J.lower.den ≤ 2 ^ E ∧ J.upper.den ≤ 2 ^ E ∧
        Int.natAbs J.lower.num ≤ 3 * 2 ^ (2 * B + E) ∧
        Int.natAbs J.upper.num ≤ 3 * 2 ^ (2 * B + E) := fun J hJ => by
  simpa only [Polynomial.length_coeffsBelow] using
    isolateRootsTotal_endpoint_bounds_of_bitBound (cs := p.coeffsBelow (p.natDegree + 1))
      (List.forall_mem_map.mpr fun i hi => hB i (Nat.lt_succ_iff.mp (List.mem_range.mp hi))) J hJ

end Cslib.RealRoot
