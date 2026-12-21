/-
Copyright (c) 2026 Bo Peng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bo Peng
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Realization.Structure
public import CslibFrontier.DataStructure.Memory.TripleFrame
public import Mathlib.NumberTheory.PrimeCounting
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.RecordOps
import CslibFrontier.Tactic.UpdateSimp

/-!
# Linear sieve

`linearSieve n` computes the least prime factor of every number up to `n` and the list of the
primes up to `n`, in `O(n)` memory operations. For `i = 2, …, n` it reads `lpf[i]`; a zero means
that `i` is prime, and the program writes `lpf[i] = i` and appends `i` to the list. It then sets
`lpf[i * p] = p` for every listed prime `p ≤ min (lpf[i]) (n / i)`, in increasing order, stopping
at the first larger prime.

Each composite `c ≤ n` is written exactly once, by `i = c / minFac c` and `p = minFac c`: the pairs
`(i, p)` visited are in bijection with the composites up to `n` (`card_cofactor_eq`). Comparing
`p` with `n / i`, rather than `i * p` with `n`, forms the product `i * p` only when it is at most
`n`, so the specification asks only that the two output arrays be addressable at the word size.

Gries and Misra [GriesMisra1978] give a linear sieve that also yields the factorization of every
number up to `n`; Pritchard [Pritchard1987] surveys the family of linear sieves. This module uses
the least-prime-factor-array form; the statement and proof are original.

The cost in `linearSieve_spec` counts memory operations. The certificate `realizes_linearSieve`
charges no local work beyond them, so the compiled word-RAM program runs within a fixed constant
times `8 * n + 6` instructions.

## Main definitions

* `SieveResult`: the output record of the sieve, the least-prime-factor array, the prime array and
  the number of primes, with its five-word encoding.
* `linearSieve`: the `Memory.Prog` program.

## Main results

* `linearSieve_spec`: `Memory.FramedTriple` with cost `8 * n + 5`, no pre-existing cell modified,
  `lpf[c] = minFac c` for `2 ≤ c ≤ n` (and `0` below `2`), and the primes up to `n` listed in
  increasing order.
* `realizes_linearSieve`: `Realizes .exact` certificate with no local work beyond the memory
  charge.

## References

* [D. Gries and J. Misra, *A linear sieve algorithm for finding prime numbers*][GriesMisra1978]
* [P. Pritchard, *Linear prime-number sieves: a family tree*][Pritchard1987]
-/

public section

namespace Cslib.Algorithms.WordRAM.LinearSieve

open Cslib.DataStructure Cslib.WordRAM Cslib.WordRAM.Realization Finset

/-! ## Least prime factors and cofactors -/

/-- Multiplying `i ≥ 2` by a prime `p ≤ minFac i` gives a number whose least prime factor is
`p`. -/
private theorem minFac_mul_of_le {i p : ℕ} (hi : 2 ≤ i) (hp : p.Prime) (hle : p ≤ i.minFac) :
    (i * p).minFac = p := by
  refine le_antisymm (Nat.minFac_le_of_dvd hp.two_le (dvd_mul_left p i)) ?_
  have hq := Nat.minFac_prime (show i * p ≠ 1 by nlinarith [hp.two_le])
  rcases hq.dvd_mul.mp (Nat.minFac_dvd (i * p)) with h | h
  · exact hle.trans (Nat.minFac_le_of_dvd hq.two_le h)
  · exact ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).ge

/-- The composites `c` with cofactor `c / minFac c = i` are exactly the products `i * p` with a
prime `p ≤ minFac i`. -/
private theorem cofactor_eq_iff {i c : ℕ} (hi : 2 ≤ i) :
    (2 ≤ c ∧ ¬c.Prime ∧ c / c.minFac = i) ↔ ∃ p, p.Prime ∧ p ≤ i.minFac ∧ c = i * p :=
  ⟨fun ⟨hc, _, hdiv⟩ =>
    have hceq : c = i * c.minFac := by rw [← hdiv, Nat.div_mul_cancel (Nat.minFac_dvd c)]
    ⟨c.minFac, Nat.minFac_prime (by omega),
      Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega)).two_le
        (hceq ▸ (Nat.minFac_dvd i).mul_right _), hceq⟩,
   fun ⟨p, hp, hle, h⟩ =>
    ⟨by nlinarith [hp.two_le], h ▸ Nat.not_prime_mul (by omega) hp.one_lt.ne',
      by rw [h, minFac_mul_of_le hi hp hle, Nat.mul_div_cancel _ hp.pos]⟩⟩

/-- The composites up to `n` with cofactor `i` are as many as the primes up to
`min (minFac i) (n / i)`. -/
private theorem card_cofactor_eq {n i : ℕ} (hi : 2 ≤ i) :
    #{c ∈ range (n + 1) | 2 ≤ c ∧ ¬c.Prime ∧ c / c.minFac = i} =
      Nat.count Nat.Prime (min i.minFac (n / i) + 1) := by
  rw [Nat.count_eq_card_filter_range]
  refine (Finset.card_nbij' (fun p => i * p) (fun c => c / i) ?_ ?_
    (fun p _ => Nat.mul_div_cancel_left p (by omega)) fun c hc => ?_).symm
  · intro p hp
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨Nat.lt_succ_of_le ((Nat.mul_le_mul_left i (by omega)).trans (Nat.mul_div_le n i)),
      (cofactor_eq_iff hi).mpr ⟨p, hp.2, by omega, rfl⟩⟩
  · intro c hc
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hc ⊢
    obtain ⟨p, hp, hle, rfl⟩ := (cofactor_eq_iff hi).mp hc.2
    rw [Nat.mul_div_cancel_left _ (by omega)]
    exact ⟨Nat.lt_succ_of_le (le_min hle ((Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith))),
      hp⟩
  · obtain ⟨p, -, -, rfl⟩ := (cofactor_eq_iff hi).mp (mem_filter.mp hc).2
    exact congrArg (i * ·) (Nat.mul_div_cancel_left p (by omega))

/-- The listed primes up to `m` are the first `count Prime (m + 1)`. -/
private theorem nth_le_iff {j m : ℕ} :
    Nat.nth Nat.Prime j ≤ m ↔ j < Nat.count Nat.Prime (m + 1) :=
  ((Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).trans Nat.lt_succ_iff).symm

private theorem exists_nth_iff {i m c : ℕ} :
    (∃ j < Nat.count Nat.Prime (m + 1), c = i * Nat.nth Nat.Prime j) ↔
      ∃ p, p.Prime ∧ p ≤ m ∧ c = i * p :=
  ⟨fun ⟨j, hj, h⟩ => ⟨_, Nat.prime_nth_prime j, nth_le_iff.mpr hj, h⟩,
   fun ⟨p, hp, hpm, h⟩ => ⟨Nat.count Nat.Prime p, Nat.count_strict_mono hp (by omega),
     (Nat.nth_count hp).symm ▸ h⟩⟩

/-- Composites up to `n` whose cofactor is at least `k`: they pay for the marking loops still to
come. -/
private def ahead (n k : ℕ) : ℕ := #{c ∈ range (n + 1) | 2 ≤ c ∧ ¬c.Prime ∧ k ≤ c / c.minFac}

private theorem ahead_eq (n k : ℕ) :
    ahead n k = ahead n (k + 1) +
      #{c ∈ range (n + 1) | 2 ≤ c ∧ ¬c.Prime ∧ c / c.minFac = k} := by
  unfold ahead
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ _ _ => by omega),
    ← Finset.filter_or]
  exact congrArg Finset.card (Finset.filter_congr fun _ _ => by grind)

private theorem ahead_le (n k : ℕ) : ahead n k ≤ n + 1 :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- `c` carries its least prime factor once the outer loop has reached `i`: it is a prime below
`i`, or a composite whose cofactor `c / minFac c` is below `i`. -/
private def Marked (i c : ℕ) : Prop := 2 ≤ c ∧ (c.Prime → c < i) ∧ c / c.minFac < i

private instance (i : ℕ) : DecidablePred (Marked i) :=
  fun c => inferInstanceAs (Decidable (2 ≤ c ∧ (c.Prime → c < i) ∧ c / c.minFac < i))

private theorem not_marked_two (c : ℕ) : ¬Marked 2 c := by
  rintro ⟨h2, hp, hdiv⟩
  by_cases hc : c.Prime
  · linarith [hp hc]
  · linarith [Nat.minFac_le_div (by omega) hc, (Nat.minFac_prime (by omega : c ≠ 1)).two_le]

private theorem marked_iff_of_lt {i c : ℕ} (h : c < i) : Marked i c ↔ 2 ≤ c :=
  ⟨fun hm => hm.1, fun h2 => ⟨h2, fun _ => h, (Nat.div_le_self _ _).trans_lt h⟩⟩

/-- Step `i` marks the prime `i` itself and the composites with cofactor `i`. -/
private theorem marked_succ {n i c : ℕ} (hi : 2 ≤ i) (hc : c ≤ n) :
    Marked (i + 1) c ↔ (Marked i c ∨ (c = i ∧ i.Prime)) ∨
      ∃ p, p.Prime ∧ p ≤ min i.minFac (n / i) ∧ c = i * p := by
  have hcof : (∃ p, p.Prime ∧ p ≤ min i.minFac (n / i) ∧ c = i * p) ↔
      2 ≤ c ∧ ¬c.Prime ∧ c / c.minFac = i := by
    rw [cofactor_eq_iff hi]
    exact exists_congr fun p => ⟨fun ⟨hp, hle, h⟩ => ⟨hp, hle.trans (min_le_left _ _), h⟩,
      fun ⟨hp, hle, h⟩ => ⟨hp, le_min hle ((Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)),
        h⟩⟩
  rw [hcof, Marked, Marked]
  have : c.Prime → c / c.minFac = 1 := fun hp => by rw [hp.minFac_eq, Nat.div_self hp.pos]
  grind

/-! ## The program -/

/-- Mark `i * p` for the next listed prime `p`, if `p ≤ m`; otherwise stop by jumping to the
end of the list. The environment holds the two array bases, `i`, `m` and the list length. -/
private def markStep : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((lpf, primes, i, m, cnt), j) => do
    let p ← Memory.read (primes + j)
    if p ≤ m then do
      Memory.write (lpf + i * p) p
      pure (j + 1)
    else pure cnt

/-- Mark `i * p` for every listed prime `p ≤ m`, in increasing order. -/
private def markLoop : ℕ × ℕ × ℕ × ℕ × ℕ → Memory.Prog ℕ
  | (lpf, primes, i, m, cnt) =>
    boundedWhile (fun (_, _, _, _, c) j => j < c) markStep (lpf, primes, i, m, cnt) cnt 0

/-- One outer step at `i`: if `lpf[i] = 0`, record `i` as prime; then mark `i * p` for the listed
primes `p ≤ min (lpf[i]) (n / i)`. -/
private def sieveStep : (ℕ × ℕ × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | ((n, lpf, primes), (i, cnt)) => do
    let l ← Memory.read (lpf + i)
    if l = 0 then do
      Memory.write (lpf + i) i
      Memory.write (primes + cnt) i
      let _ ← markLoop (lpf, primes, i, min i (n / i), cnt + 1)
      pure (i + 1, cnt + 1)
    else do
      let _ ← markLoop (lpf, primes, i, min l (n / i), cnt)
      pure (i + 1, cnt)

/-- The output of the linear sieve up to `n`. -/
structure SieveResult where
  /-- The least-prime-factor array of `n + 1` cells. -/
  lpf : Block
  /-- The prime array of `n + 1` cells, whose first `primeCount` cells list the primes up to `n`. -/
  primes : Block
  /-- The number `π n` of primes up to `n`. -/
  primeCount : ℕ

/-- Faithful five-word encoding of `SieveResult` as
`[lpf.base, lpf.length, primes.base, primes.length, primeCount]`. -/
word_enc_structure encSieveResult : SieveResult where
  lpf : blockWords,
  primes : blockWords,
  primeCount : wordWords

instance : WordEncoding SieveResult := ⟨5, encSieveResult⟩

/-- The linear sieve up to `n`. It allocates the least-prime-factor array `lpf` of `n + 1` zeroed
cells and the prime array of `n + 1` uninitialized cells, and returns both with the number `π n` of
primes up to `n`; only the first `π n` cells of the prime array are written. -/
def linearSieve (n : ℕ) : Memory.Prog SieveResult := do
  let lpf ← Memory.allocBlock (n + 1)
  let primes ← Memory.allocBlockDirty (n + 1)
  let r ← boundedWhile (fun d a => a.1 < d.1 + 1) sieveStep (n, lpf.base, primes.base) n (2, 0)
  pure ⟨lpf, primes, r.2⟩

/-! ## Realization -/

private def markStepSafe (w : ℕ) (p : (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let lpf := p.1.1
  let primes := p.1.2.1
  let i := p.1.2.2.1
  let m := p.1.2.2.2.1
  let j := p.2
  primes + j < s.frontier ∧ Fits w (j + 1) ∧
    (s.mem (primes + j) ≤ m → lpf + i * s.mem (primes + j) < s.frontier)

private theorem realizes_markStep :
    Realizes .exact markStep WordEncoding.encode WordEncoding.encode markStepSafe
      (fun _ _ => 0) := by
  realize
  all_goals
    rcases h with ⟨h1, h2, h3⟩
    fits [hmem.frontier_fits]

private def markLoopSafe (w : ℕ) (e : ℕ × ℕ × ℕ × ℕ × ℕ) (s : Memory.State) : Prop :=
  whileSafe (fun (_, _, _, _, c) j => j < c) markStep markStepSafe w e e.2.2.2.2 0 s

private theorem realizes_markLoop :
    Realizes .exact markLoop WordEncoding.encode WordEncoding.encode markLoopSafe
      (fun _ _ => 0) := by
  realize [realizes_markStep]
  exact fun _ => whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl) (fun _ _ _ => id) h

private def sieveStepSafe (w : ℕ) (p : (ℕ × ℕ × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let n := p.1.1
  let lpf := p.1.2.1
  let primes := p.1.2.2
  let i := p.2.1
  let cnt := p.2.2
  lpf + i < s.frontier ∧ primes + cnt < s.frontier ∧ 0 < i ∧ Fits w (i + 1) ∧
    Fits w (cnt + 1) ∧
    (s.mem (lpf + i) = 0 → markLoopSafe w (lpf, primes, i, min i (n / i), cnt + 1)
      ⟨Function.update (Function.update s.mem (lpf + i) i) (primes + cnt) i, s.frontier⟩) ∧
    (s.mem (lpf + i) ≠ 0 →
      markLoopSafe w (lpf, primes, i, min (s.mem (lpf + i)) (n / i), cnt) s)

private theorem realizes_sieveStep :
    Realizes .exact sieveStep WordEncoding.encode WordEncoding.encode sieveStepSafe
      (fun _ _ => 0) := by
  realize [realizes_markLoop]
  all_goals
    rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    first | assumption | exact Nat.ne_of_gt h3 | exact h6 ‹_› | exact h7 ‹_› | fits

/-! ## Specification -/

/-- The state before step `i`, with `cnt` primes listed: the primes below `i` are listed in order,
and `lpf` holds `minFac c` at the marked `c ≤ n` and `0` at the others. -/
private def SieveInv (w n lpf primes F i cnt : ℕ) (u : Memory.State) : Prop :=
  cnt = Nat.count Nat.Prime i ∧ u.frontier = F ∧ Memory.WellFormed w u ∧
    (∀ c ≤ n, u.mem (lpf + c) = if Marked i c then c.minFac else 0) ∧
    ∀ j < cnt, u.mem (primes + j) = Nat.nth Nat.Prime j

open Classical in
/-- Marking with the listed primes up to `m = min (minFac i) (n / i)` completes `SieveInv` at
`i + 1` in at most `2 * (π m + 1)` memory operations. -/
private theorem markLoop_spec {w n lpf primes F i cnt : ℕ} {t : Memory.State}
    (hwf : Memory.WellFormed w t) (htfr : t.frontier = F) (hi : 2 ≤ i) (hin : i ≤ n)
    (hlay : lpf + (n + 1) ≤ primes) (hF : primes + (n + 1) ≤ F)
    (hcnt : cnt = Nat.count Nat.Prime (i + 1))
    (hpr : ∀ j < cnt, t.mem (primes + j) = Nat.nth Nat.Prime j)
    (hlpv : ∀ c ≤ n, t.mem (lpf + c) = if Marked i c ∨ (c = i ∧ i.Prime) then c.minFac else 0) :
    markLoopSafe w (lpf, primes, i, min i.minFac (n / i), cnt) t ∧
    Memory.FramedTriple w t (markLoop (lpf, primes, i, min i.minFac (n / i), cnt))
      (2 * (Nat.count Nat.Prime (min i.minFac (n / i) + 1) + 1))
      (Set.Ico lpf (primes + (n + 1))) fun _ t' => SieveInv w n lpf primes F (i + 1) cnt t' := by
  set m := min i.minFac (n / i)
  set P := Nat.count Nat.Prime (m + 1)
  have hPc : P ≤ cnt := hcnt ▸ Nat.count_monotone _
    (Nat.succ_le_succ ((min_le_left _ _).trans (Nat.minFac_le (by omega))))
  have hcn : cnt ≤ n + 1 := hcnt ▸ (Nat.count_le (p := Nat.Prime)).trans (by omega)
  let I : ℕ → Memory.State → Prop := fun j u =>
    (j ≤ P ∨ j = cnt) ∧ u.frontier = F ∧
      (∀ a, (a < lpf ∨ lpf + (n + 1) ≤ a) → u.mem a = t.mem a) ∧
      ∀ c ≤ n, u.mem (lpf + c) =
        if ∃ j' < min j P, c = i * Nat.nth Nat.Prime j' then c.minFac else t.mem (lpf + c)
  obtain ⟨hsafe, hv, hstop, ⟨⟨hjP, hfr', hout, hmarks⟩, hwf'⟩, hmod, hcost⟩ :=
    boundedWhile_potential_spec (fun ((_, _, _, _, c) : ℕ × ℕ × ℕ × ℕ × ℕ) j => j < c)
      markStep markStepSafe w (lpf, primes, i, m, cnt) 0 (fun j u => I j u ∧ Memory.WellFormed w u)
      (fun j _ => cnt - j) (fun j _ => 2 * (P + 1 - j)) (Set.Ico lpf (primes + (n + 1)))
      (fun j _ _ hr hg => by dsimp only at hg; omega)
      (fun j u ⟨⟨hjP, hufr, hout, hmarks⟩, huwf⟩ hg => by
        dsimp only at hg ⊢
        have hfit := huwf.frontier_fits
        have hpj : u.mem (primes + j) = Nat.nth Nat.Prime j :=
          (hout _ (Or.inr (by omega))).trans (hpr j hg)
        have hip {p : ℕ} (hle : p ≤ m) : i * p ≤ n :=
          (Nat.mul_le_mul_left i (hle.trans (min_le_right _ _))).trans (Nat.mul_div_le n i)
        have hft : Memory.FramedTriple w u (markStep ((lpf, primes, i, m, cnt), j)) 2
            (Set.Ico lpf (primes + (n + 1))) fun j' u' =>
              I j' u' ∧ cnt - j' < cnt - j ∧ 2 + 2 * (P + 1 - j') ≤ 2 * (P + 1 - j) := by
          dsimp only [markStep]
          framed_triple [hpj]
          · linarith [hip ‹_›]
          · exact ⟨by omega, by linarith [hip ‹_›]⟩
          · have hjlt : j < P := nth_le_iff.mp ‹_›
            have := hip ‹_›
            refine ⟨⟨by omega, hufr, fun a ha => by update_simp using hout a ha, fun c hc => ?_⟩,
              by omega, by omega⟩
            dsimp only
            by_cases hcj : c = i * Nat.nth Nat.Prime j
            · subst hcj
              rw [Function.update_self, ite_eq_left ⟨j, by omega, rfl⟩,
                minFac_mul_of_le hi (Nat.prime_nth_prime j) ((‹_› : _ ≤ m).trans (min_le_left _ _))]
            · rw [Function.update_of_ne (by omega), hmarks c hc]
              exact if_congr ⟨fun ⟨j', hj', h⟩ => ⟨j', by omega, h⟩,
                fun ⟨j', hj', h⟩ => ⟨j', by grind, h⟩⟩ rfl rfl
          · have := nth_le_iff.not.mp ‹_›
            exact ⟨⟨Or.inr rfl, hufr, hout, fun c hc => by
              rw [hmarks c hc, show min cnt P = P by omega, show min j P = P by omega]⟩,
              by omega, by omega⟩
        obtain ⟨hv, hc, hmod, ⟨hI', hrank, hpot⟩, hwf'⟩ :=
          framedTriple_iff_realization.mp (hft.wellFormed huwf)
        dsimp only [markStepSafe]
        exact ⟨⟨by omega, by fits, fun hle => by linarith [hip hle]⟩,
          hv, by omega, hmod, ⟨hI', hwf'⟩, hrank⟩)
      cnt 0 t ⟨⟨Or.inl (Nat.zero_le _), htfr, fun _ _ => rfl, fun c _ => by simp⟩, hwf⟩ (by omega)
  dsimp only [markLoop] at hstop hcost ⊢
  have hmin : ∀ r, ¬r < cnt → (r ≤ P ∨ r = cnt) → min r P = P := by omega
  refine ⟨hsafe, framedTriple_iff_realization.mpr ⟨hv, by omega, hmod, hcnt, hfr', hwf',
    fun c hc => ?_, fun j hj => (hout _ (Or.inr (by omega))).trans (hpr j hj)⟩⟩
  have := marked_succ (n := n) hi hc
  rw [hmarks c hc, hmin _ hstop hjP, hlpv c hc]
  simp only [P, m, exists_nth_iff]
  split_ifs <;> grind

open Classical in
/-- Step `i ≤ n` lists `i` if it is prime, marks the composites with cofactor `i`, and costs at
most five memory operations plus two for each composite it marks. -/
private theorem sieveStep_spec {w n lpf primes F i cnt : ℕ} {u : Memory.State}
    (hlay : lpf + (n + 1) ≤ primes) (hF : primes + (n + 1) ≤ F)
    (hi : 2 ≤ i) (hin : i ≤ n) (hI : SieveInv w n lpf primes F i cnt u) :
    sieveStepSafe w ((n, lpf, primes), (i, cnt)) u ∧
    Memory.FramedTriple w u (sieveStep ((n, lpf, primes), (i, cnt)))
      (5 + 2 * #{c ∈ range (n + 1) | 2 ≤ c ∧ ¬c.Prime ∧ c / c.minFac = i})
      (Set.Ico lpf (primes + (n + 1)))
      fun r u' => r.1 = i + 1 ∧ SieveInv w n lpf primes F (i + 1) r.2 u' := by
  obtain ⟨hcnt, hufr, huwf, hlp, hpr⟩ := hI
  rw [card_cofactor_eq hi]
  have hfit := huwf.frontier_fits
  have hcn : cnt ≤ n := hcnt ▸ (Nat.count_le (p := Nat.Prime)).trans hin
  dsimp only [sieveStepSafe, sieveStep]
  by_cases hp : i.Prime
  · have hl0 : u.mem (lpf + i) = 0 := by rw [hlp i hin, ite_eq_right fun h => (h.2.1 hp).false]
    have hwf1 : Memory.WellFormed w
        ⟨Function.update (Function.update u.mem (lpf + i) i) (primes + cnt) i, u.frontier⟩ :=
      (huwf.step (o := .write (lpf + i) i) ⟨by omega, by fits⟩).step (o := .write (primes + cnt) i)
        ⟨show primes + cnt < u.frontier by omega, by fits⟩
    obtain ⟨hsafeM, hftM⟩ := markLoop_spec (cnt := cnt + 1) hwf1 hufr hi hin hlay hF
      (by simp [Nat.count_succ, hp, hcnt])
      (fun j hj => by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with h | rfl
        · update_simp using hpr j h
        · simp [hcnt, Nat.nth_count hp])
      (fun c hc => by
        by_cases hci : c = i
        · subst hci
          update_simp
          simp [hp]
        · update_simp
          simpa [hci] using hlp c hc)
    obtain ⟨_, t, -, -, hftM', -, hIt⟩ := hftM.exists_eq
    have hmin : min i (n / i) = min i.minFac (n / i) := by rw [hp.minFac_eq]
    refine ⟨⟨by omega, by omega, by omega, by fits, by fits,
      fun _ => hmin ▸ hsafeM, fun h => absurd hl0 h⟩, ?_⟩
    framed_triple [hl0, hmin]
  · have hl : u.mem (lpf + i) = i.minFac := by
      rw [hlp i hin, ite_eq_left ⟨hi, fun h => absurd h hp,
        Nat.div_lt_self (by omega) (Nat.minFac_prime (by omega : i ≠ 1)).one_lt⟩]
    obtain ⟨hsafeM, hftM⟩ := markLoop_spec (cnt := cnt) huwf hufr hi hin hlay hF
      (by simp [Nat.count_succ, hp, hcnt]) hpr (fun c hc => by simpa [hp] using hlp c hc)
    obtain ⟨_, t, -, -, hftM', -, hIt⟩ := hftM.exists_eq
    refine ⟨⟨by omega, by omega, by omega, by fits, by fits,
      fun h => absurd (hl ▸ h) (Nat.minFac_pos i).ne', fun _ => hl ▸ hsafeM⟩, ?_⟩
    framed_triple [hl, (Nat.minFac_pos i).ne']

private theorem linearSieve_pipeline {w n : ℕ} {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + 2 * (n + 1))) :
    whileSafe (fun d a => a.1 < d.1 + 1) sieveStep sieveStepSafe w
      (n, s.frontier, s.frontier + (n + 1)) n (2, 0)
      ⟨clear s.mem s.frontier (n + 1), s.frontier + (n + 1) + (n + 1)⟩ ∧
    Memory.FramedTriple w s (linearSieve n) (8 * n + 5) ∅ fun r s' =>
      r = { lpf := ⟨s.frontier, n + 1⟩, primes := ⟨s.frontier + (n + 1), n + 1⟩,
            primeCount := Nat.primeCounting n } ∧
      s'.frontier = s.frontier + 2 * (n + 1) ∧ Memory.WellFormed w s' ∧
      (∀ c ≤ n, s'.mem (s.frontier + c) = if 2 ≤ c then c.minFac else 0) ∧
      ∀ j < Nat.primeCounting n, s'.mem (s.frontier + (n + 1) + j) = Nat.nth Nat.Prime j := by
  let t₀ : Memory.State := ⟨clear s.mem s.frontier (n + 1), s.frontier + (n + 1) + (n + 1)⟩
  have hwf₀ := (hwf.step (o := .alloc (n + 1)) (show Fits w _ by fits)).step
    (o := .allocDirty (n + 1)) (show Fits w (s.frontier + (n + 1) + (n + 1)) by fits)
  obtain ⟨hsafe, hv, hstop, ⟨hi2, himax, hcnt, hfr, hwf', hlp, hpr⟩, hmod, hcost⟩ :=
    boundedWhile_potential_spec (fun d a => a.1 < d.1 + 1) sieveStep sieveStepSafe w
      (n, s.frontier, s.frontier + (n + 1)) 5
      (fun a u => 2 ≤ a.1 ∧ a.1 ≤ max (n + 1) 2 ∧
        SieveInv w n s.frontier (s.frontier + (n + 1)) (s.frontier + (n + 1) + (n + 1)) a.1 a.2 u)
      (fun a _ => n + 1 - a.1) (fun a _ => 2 * ahead n a.1)
      (Set.Ico s.frontier (s.frontier + (n + 1) + (n + 1)))
      (fun a _ _ hr hg => by dsimp only at hr hg; omega)
      (fun ⟨i, cnt⟩ u ⟨hi2, himax, hI⟩ hg => by
        dsimp only at hi2 himax hI hg ⊢
        obtain ⟨hsafe, hft⟩ := sieveStep_spec le_rfl le_rfl hi2 (by omega) hI
        obtain ⟨hv, hc, hmod, hr1, hI'⟩ := framedTriple_iff_realization.mp hft
        have := ahead_eq n i
        exact ⟨hsafe, hv, hr1.symm ▸ (by omega : _ + 2 * ahead n (i + 1) ≤ _), hmod,
          ⟨by omega, by omega, hr1 ▸ hI'⟩, by omega⟩)
      n (2, 0) t₀ ⟨le_rfl, le_max_right _ _, by decide, rfl, hwf₀,
        fun c hc => (clear_of_owns (Block.owns_add (b := ⟨s.frontier, n + 1⟩)
          (Nat.lt_succ_of_le hc))).trans (ite_eq_right (not_marked_two c)).symm,
        fun _ h => absurd h (by omega)⟩
      (by dsimp only; omega)
  dsimp only at hstop hi2 himax hcost
  have hft' := (framedTriple_iff_realization (c := 2 * ahead n 2 + 5 * (n - 1))
    (Q := fun r t => r = _ ∧ t = _)).mpr ⟨hv, by omega, hmod, rfl, rfl⟩
  have hcnt' : _ = Nat.primeCounting n := hcnt.trans <|
    (congrArg (Nat.count Nat.Prime) (by omega : _ = max (n + 1) 2)).trans <| by
      cases n <;> simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ, Nat.not_prime_one]
  refine ⟨hsafe, Memory.FramedTriple.frame_empty_of_ge_frontier
    (S := Set.Ico s.frontier (s.frontier + 2 * (n + 1))) ?_ fun _ ha => ha.1⟩
  have := ahead_le n 2
  dsimp only [linearSieve]
  framed_triple
  exact ⟨by rw [hcnt'], by omega, hwf',
    fun c hc => (hlp c hc).trans (if_congr (marked_iff_of_lt (by omega)) rfl rfl), hcnt' ▸ hpr⟩

/-- **Linear sieve.** From a well-formed state with room for `2 * (n + 1)` more cells,
`linearSieve n` allocates the arrays `lpf` and `primes` of `n + 1` cells each at the frontier,
modifies no cell allocated before, costs at most `8 * n + 5`, and returns both blocks and the
number `π n` of primes up to `n`. Afterwards `lpf[c] = minFac c` for `2 ≤ c ≤ n` and `lpf[c] = 0`
for `c < 2`, and `primes[j] = Nat.nth Nat.Prime j` for `j < π n`, counting from `primes[0] = 2`. -/
theorem linearSieve_spec {w n : ℕ} {s : Memory.State} (hwf : Memory.WellFormed w s)
    (hfit : Fits w (s.frontier + 2 * (n + 1))) :
    Memory.FramedTriple w s (linearSieve n) (8 * n + 5) ∅ fun r s' =>
      r = { lpf := ⟨s.frontier, n + 1⟩, primes := ⟨s.frontier + (n + 1), n + 1⟩,
            primeCount := Nat.primeCounting n } ∧
      s'.frontier = s.frontier + 2 * (n + 1) ∧ Memory.WellFormed w s' ∧
      (∀ c ≤ n, s'.mem (s.frontier + c) = if 2 ≤ c then c.minFac else 0) ∧
      ∀ j < Nat.primeCounting n, s'.mem (s.frontier + (n + 1) + j) = Nat.nth Nat.Prime j :=
  (linearSieve_pipeline hwf hfit).2

/-- `Realizes .exact` certificate for `linearSieve` with zero local work, for every word size at
which the two output arrays are addressable. -/
theorem realizes_linearSieve :
    Realizes .exact linearSieve WordEncoding.encode WordEncoding.encode
      (fun w n s => Fits w (s.frontier + 2 * (n + 1))) (fun _ _ => 0) := by
  realize [realizes_sieveStep]
  · fits
  · fits
  · exact fun _ => whileSafe_imp _ _ (fun _ => Iff.rfl) (fun _ => rfl) (fun _ _ _ => id)
      (linearSieve_pipeline hmem h).1

end Cslib.Algorithms.WordRAM.LinearSieve
