/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.BoundedQuery
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Hypothesis
public import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Search
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Complexity.Classes.NP.Closure
import CslibFrontier.Computability.Complexity.Classes.NP.TruthTable
import CslibFrontier.Computability.Complexity.Classes.NP.UniqueRefinement
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.Pad
import CslibFrontier.Computability.Complexity.Classes.Oracle.TwoQueries.ProofSystem
import CslibFrontier.Tactic.PolyTime

/-!
# Single-valued refinements of witness relations under `P^{NP} = P^{NP[1]}`

[Fortnow2026, Theorem 19]: under `P^{NP[1]} = P^{NP[2]}`, every polynomial-time relation `W (x, y)`
whose witnesses `y` have the length `ℓ (|x|)` of a polynomial has a sub-relation `G ⊆ W` in
`NP ∩ coNP` with exactly one `y` for every `x` that has a witness. The proof uses Section 3 of the
paper and `P^{NP} = P^{NP[1]}`, not the collapse of the hierarchy. The latter equality follows from
the two-queries hypothesis [Fortnow2026, Theorem 2], a result of Buhrman and Fortnow (*Two
queries*, J. Comput. Syst. Sci. 59, 1999); here it is a hypothesis,
`Cslib.Complexity.TwoQueries.PNPCollapse`.

The bits of a witness found by self-reduction against `SAT` form a problem in `P^{NP}`, so by the
hypothesis and Equation (1) the `j`th bit is `p_j(x) ⊕ s(q_j(x))` for polynomial-time `p_j` and
`q_j`. The requests `q_j(x)` are padded until the gap decoder `V` is right on every question of
the self-reduction. The procedure `Φ` runs the self-reduction `ℓ` times, answering with
`V (q_j(x), ·)`, and returns the first witness that checks. The relation `G` holds of `(x, y)` when
`Φ(x) = y`, or when `Φ` fails and the answers `s(q_j(x))` have certificates, a satisfying
assignment or an `R`-proof, from which `y` is recovered.

## Main definitions

* `Cslib.Complexity.TwoQueries.PNPCollapse`: `P^{NP} ⊆ P^{NP[1]}`, a consequence of the two-queries
  hypothesis by [Fortnow2026, Theorem 2], and conversely
  (`Cslib.Complexity.TwoQueries.PNPCollapse.twoQueryHypothesis`).

## Main results

* `Cslib.Complexity.TwoQueries.exists_refinement`: [Fortnow2026, Theorem 19], first claim.
* `Cslib.Complexity.TwoQueries.PNPCollapse.exists_xor_form`: Equation (1) of [Fortnow2026] for
  every language of `P^{NP}` under `PNPCollapse`.

## References

* [L. Fortnow, *If Two Queries Equal One, the Polynomial Hierarchy Collapses to One
  Query*][Fortnow2026]
-/

@[expose] public section

namespace Cslib.Complexity.TwoQueries

open Cslib.Logic.PL Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-- **`P^{NP} ⊆ P^{NP[1]}`**: every language decided in polynomial time with adaptive requests to
the satisfiable formulas is decided with one request. By [Fortnow2026, Theorem 2], due to
Buhrman and Fortnow, this follows from `TwoQueryHypothesis`, which is not proved here; the converse
is `Cslib.Complexity.TwoQueries.PNPCollapse.twoQueryHypothesis`. -/
def PNPCollapse : Prop :=
  PWithOracle (encCNF '' SAT) encBits ⊆ PWithOracleQueries (encCNF '' SAT) (fun _ => 1) encBits

/-- `P^{NP} ⊆ P^{NP[1]}` gives the two-queries hypothesis `P^{NP[2]} ⊆ P^{NP[1]}`: two requests are
in particular polynomially many. -/
theorem PNPCollapse.twoQueryHypothesis (HP : PNPCollapse) : TwoQueryHypothesis :=
  fun _ hL => HP (PWithOracleQueries_subset_PWithOracle hL)

open Classical in
/-- Under `P^{NP} ⊆ P^{NP[1]}`, a problem decided in polynomial time with requests to the
satisfiable formulas is `p ⊕ s ∘ q` for polynomial-time `p` and `q` [Fortnow2026, Equation (1)],
for every instance type with a total polynomial-time decoder. -/
theorem PNPCollapse.exists_xor_form (HP : PNPCollapse) {α : Type} {enc : α ↪ List Bool}
    (D : Decoder enc) {L : Set α} (hL : L ∈ PWithOracle (encCNF '' SAT) enc) :
    ∃ (p : α → Bool) (q : α → Str), ComputableInPolyTime p enc encBool ∧
      ComputableInPolyTime q enc encBits ∧
      ∀ a, a ∈ L ↔ xor (p a) (decide (q a ∈ encCNF '' SAT)) = true := by
  classical
  obtain ⟨f, hf, hfL⟩ := hL
  have hL' : {w : Str | D.decode w ∈ L} ∈ PWithOracle (encCNF '' SAT) encBits :=
    ⟨fun w => f (D.decode w), hf.preprocess D.computableInPolyTime, fun w => hfL _⟩
  obtain ⟨p, q, hp, hq, hiff⟩ := TwoQueries.exists_xor_form (HP hL')
  have henc : ComputableInPolyTime (fun a => enc a) enc encBits := .of_eq fun _ => rfl
  refine ⟨fun a => p (enc a), fun a => q (enc a), hp.comp henc, hq.comp henc, fun a => ?_⟩
  rw [← hiff (enc a)]
  simp [D.decode_enc]

section Main

local notation "𝒮" => (encCNF '' SAT : Set Str)

/-- The search for a witness of `x`, answered by the gap decoder `V` under the request `u (x, j)`.
-/
def cand (ℓ : Polynomial ℕ) (f : Str × Str → Str) (V : Str × Str → Bool) (u : Str × ℕ → Str)
    (a : Str × ℕ) : Str :=
  srch ℓ f (fun a z => V (u a, z)) (fun a : Str × ℕ => a.1) a

/-- The searches for the requests `u (x, 0), …, u (x, ℓ (|x|) - 1)`. -/
private def candList (ℓ : Polynomial ℕ) (f : Str × Str → Str) (V : Str × Str → Bool)
    (u : Str × ℕ → Str) (x : Str) : List Str :=
  (List.range (ℓ.eval x.length)).map fun j => cand ℓ f V u (x, j)

/-- **A gap makes the search succeed** [Fortnow2026, Remark 7]: if the request `u (x, j)` is
unsatisfiable, has no `R`-proof and is longer than the formulas of the reduction, then the
search answered by the gap decoder finds a witness of `x` whenever there is one. -/
theorem cand_mem {W : Set (Str × Str)} {ℓ : Polynomial ℕ} {f : Str × Str → Str} {N : Polynomial ℕ}
    {E : Set Str} {V : Str × Str → Bool} {u : Str × ℕ → Str}
    (hℓ : ∀ x y, (x, y) ∈ W → y.length = ℓ.eval x.length)
    (hf : ∀ x s, f (x, s) ∈ 𝒮 ↔ (x, s) ∈ Extends W)
    (hfN : ∀ x s, s.length ≤ ℓ.eval x.length → (f (x, s)).length ≤ N.eval x.length)
    (hVc : ∀ u z, u ∉ 𝒮 → u ∉ E → z.length ≤ u.length → (V (u, z) = true ↔ z ∈ 𝒮))
    {x : Str} {j : ℕ} (hu : N.eval x.length ≤ (u (x, j)).length)
    (hnot : u (x, j) ∉ 𝒮) (hnotE : u (x, j) ∉ E) (hex : ∃ y, (x, y) ∈ W) :
    (x, cand ℓ f V u (x, j)) ∈ W := by
  refine srch_mem hℓ hf (D := fun a z => V (u a, z)) (xof := fun a : Str × ℕ => a.1)
    (a := (x, j)) (fun s hs => ?_) hex
  refine hVc _ _ hnot hnotE ((hfN x _ ?_).trans hu)
  dsimp only at hs
  simp only [List.length_append, List.length_singleton]
  omega

open Classical in
/-- The bits of the witness that the search against the satisfiable formulas finds are
`p ⊕ s ∘ u` for a polynomial-time `p` and polynomial-time requests `u (x, j)`, padded to be at
least `N (|x|)` long: the bits form a language in `P^{NP}`, hence in `P^{NP[1]}` by
`PNPCollapse`. -/
private theorem exists_padded_bits (HP : PNPCollapse) {ℓ : Polynomial ℕ} {f : Str × Str → Str}
    (hf : ComputableInPolyTime f (encProd encBits encBits) encBits) (N : Polynomial ℕ) :
    ∃ (p : Str × ℕ → Bool) (u : Str × ℕ → Str),
      ComputableInPolyTime p (encProd encBits encUnary) encBool ∧
      ComputableInPolyTime u (encProd encBits encUnary) encBits ∧
      (∀ a, N.eval a.1.length ≤ (u a).length) ∧
      ∀ x j, (srch ℓ f (fun _ z => decide (z ∈ 𝒮)) (fun x : Str => x) x).getD j false =
        xor (p (x, j)) (decide (u (x, j) ∈ 𝒮)) := by
  have hlam : ComputableInPolyTimeWithOracle 𝒮
      (srch ℓ f (fun _ z => decide (z ∈ 𝒮)) (fun x : Str => x)) encBits encBits :=
    srch_cipt hf ComputableInPolyTime.id'
      ((computableInPolyTimeWithOracle_mem 𝒮).preprocess (ComputableInPolyTime.snd encBits encBits))
  set lam := srch ℓ f (fun _ z => decide (z ∈ 𝒮)) (fun x : Str => x) with hlamdef
  have hLB : {a : Str × ℕ | (lam a.1).getD a.2 false = true} ∈
      PWithOracle 𝒮 (encProd encBits encUnary) := by
    refine ⟨fun a => (lam a.1).getD a.2 false, ?_, fun a => Iff.rfl⟩
    refine (hlam.preprocess (ComputableInPolyTime.fst encBits encUnary)).map_with
      (g := fun a l => l.getD a.2 false) ?_
    polytime
  obtain ⟨p, q, hp, hq, hpq⟩ :=
    HP.exists_xor_form (Decoder.pair Decoder.bits Decoder.unary) hLB
  have hm : ComputableInPolyTime (fun a : Str × ℕ => N.eval a.1.length)
      (encProd encBits encUnary) encUnary :=
    (unary_eval N).comp ((encoding_length encBits).comp (ComputableInPolyTime.fst encBits encUnary))
  obtain ⟨pd, hpd, hpdA, hpdlen⟩ := exists_pad hm
  refine ⟨p, fun a => pd (a, q a), hp, hpd.comp (ComputableInPolyTime.id'.prod hq),
    fun a => hpdlen a (q a), fun x j => ?_⟩
  have h := hpq (x, j)
  rw [decide_eq_decide.mpr (hpdA (x, j) (q (x, j))).symm] at h
  exact Bool.eq_iff_iff.mpr h

/-- The bit `p ⊕ s` of the witness satisfies the certificate for the answer when the request is
either satisfiable (`s`) or has an `R`-proof (`e`). -/
private theorem bit_cert {s e : Prop} [Decidable s] (p : Bool) (h : s ∨ e) :
    (s ∧ xor p (xor p (decide s)) = true) ∨ (e ∧ ¬xor p (xor p (decide s)) = true) := by
  by_cases hs : s
  · simp [hs]
  · simp [hs, h.resolve_left hs]

/-- A string that has the certificate for the answer is the bit `p ⊕ s`. -/
private theorem eq_of_bit_cert {s e : Prop} [Decidable s] (p y : Bool) (hse : ¬(s ∧ e))
    (h : (s ∧ xor p y = true) ∨ (e ∧ ¬xor p y = true)) : y = xor p (decide s) := by
  rcases h with ⟨hs, hg⟩ | ⟨he, hg⟩
  · cases p <;> cases y <;> simp_all
  · have hs : ¬s := fun hs => hse ⟨hs, he⟩
    cases p <;> cases y <;> simp_all

open Classical in
/-- **[Fortnow2026, Theorem 19]**, the first claim. Assume `P^{NP} ⊆ P^{NP[1]}`, which is
equivalent to the two-queries hypothesis `P^{NP[1]} = P^{NP[2]}` by [Fortnow2026, Theorem 2] (the
direction from the hypothesis is not proved here). For every polynomial-time relation `W (x, y)`
whose witnesses have the length `ℓ (|x|)` of a polynomial there is a sub-relation `G ⊆ W` in
`NP ∩ coNP` with exactly one `y` for every `x` that has a witness (and none for the others, as
`G ⊆ W`). -/
theorem exists_refinement (HP : PNPCollapse)
    {W : Set (Str × Str)} (hW : W ∈ P (encProd encBits encBits)) {ℓ : Polynomial ℕ}
    (hℓ : ∀ x y, (x, y) ∈ W → y.length = ℓ.eval x.length) :
    ∃ G : Set (Str × Str), G ⊆ W ∧ G ∈ NP (encProd encBits encBits) ∧
      G ∈ coNP (encProd encBits encBits) ∧ ∀ x, (∃ y, (x, y) ∈ W) → ∃! y, (x, y) ∈ G := by
  obtain ⟨E, V, hE, hEA, hV, -, hVc⟩ := gap_decoding HP.twoQueryHypothesis
  obtain ⟨f, N, hf, hfA, hfN⟩ := exists_reduction hW hℓ
  obtain ⟨c, hc, hcW⟩ := mem_P.mp hW
  -- the witness found by the self-reduction against the oracle `SAT`, and its bits
  set lam := srch ℓ f (fun _ z => decide (z ∈ 𝒮)) (fun x : Str => x) with hlamdef
  have hlam_mem : ∀ x, (∃ y, (x, y) ∈ W) → (x, lam x) ∈ W := fun x hex =>
    srch_mem hℓ hfA (D := fun _ z => decide (z ∈ 𝒮)) (xof := fun x : Str => x) (a := x)
      (fun s _ => by simp) hex
  obtain ⟨p, u, hp, hu, hulen, hbit⟩ := exists_padded_bits (ℓ := ℓ) HP hf N
  -- the searches answered by the gap decoder, and the first that checks
  have hcand : ComputableInPolyTime (cand ℓ f V u) (encProd encBits encUnary) encBits :=
    srch_polyTime (D := fun a z => V (u a, z)) (xof := fun a : Str × ℕ => a.1) hf
      (ComputableInPolyTime.fst encBits encUnary)
      (hV.comp ((hu.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
  have hcl : ComputableInPolyTime (candList ℓ f V u) encBits (encList encBits) :=
    ComputableInPolyTime.listTabulate (n := fun x : Str => ℓ.eval x.length)
      (g := fun x j => cand ℓ f V u (x, j))
      ((unary_eval ℓ).comp (encoding_length encBits)) hcand
  set found : Str → Bool := fun x => (candList ℓ f V u x).any fun y => c (x, y) with hfounddef
  set phi : Str → Str :=
    fun x => ((candList ℓ f V u x).find? fun y => c (x, y)).getD [] with hphidef
  have hfound : ComputableInPolyTime found encBits encBool :=
    ComputableInPolyTime.anyWithInput hcl hc
  have hphi : ComputableInPolyTime phi encBits encBits :=
    ComputableInPolyTime.optionGetDWithInput (ComputableInPolyTime.findWithInput hcl hc)
      (ComputableInPolyTime.const [])
  have hphi_mem : ∀ x, found x = true → (x, phi x) ∈ W := by
    intro x hx
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr (by simpa [hfounddef] using hx) :
        ((candList ℓ f V u x).find? fun y => c (x, y)).isSome = true)
    have := List.find?_some hy
    simpa [hphidef, hy] using (hcW _).mpr this
  -- the certificates for the answers: a satisfying assignment or an `R`-proof of the request
  let gd : Set ((Str × Str) × ℕ) := {t | xor (p (t.1.1, t.2)) (t.1.2.getD t.2 false) = true}
  let Z : Set ((Str × Str) × ℕ) := gd.ite {t | u (t.1.1, t.2) ∈ 𝒮} {t | u (t.1.1, t.2) ∈ E}
  have hpre : ∀ S : Set Str, S ∈ NP encBits →
      {t : (Str × Str) × ℕ | u (t.1.1, t.2) ∈ S} ∈
        NP (encProd (encProd encBits encBits) encUnary) :=
    fun S hS =>
      PolyTimeReducible.mem_NP ⟨fun t => u (t.1.1, t.2), by polytime, fun _ => Iff.rfl⟩ hS
  have hZ : Z ∈ NP (encProd (encProd encBits encBits) encUnary) :=
    ite_mem_NP ⟨fun t => xor (p (t.1.1, t.2)) (t.1.2.getD t.2 false), by polytime, fun _ => Iff.rfl⟩
      (hpre _ image_SAT_mem_NP) (hpre _ hE)
  have hCert : {r : Str × Str | ∀ j < ℓ.eval r.1.length, (r, j) ∈ Z} ∈
      NP (encProd encBits encBits) :=
    PolyTimeCTTReducible.mem_NP
      ⟨fun r : Str × Str => ℓ.eval r.1.length, id, ⟨by polytime, by polytime⟩, fun _ => Iff.rfl⟩ hZ
  have hZmem : ∀ x y j, ((x, y), j) ∈ Z ↔
      (u (x, j) ∈ 𝒮 ∧ xor (p (x, j)) (y.getD j false) = true) ∨
        (u (x, j) ∈ E ∧ ¬ xor (p (x, j)) (y.getD j false) = true) := fun _ _ _ => Iff.rfl
  -- no gap: every request of a failed search is certified, so the bits of `lam x` are
  have hcert_lam : ∀ x, (∃ y, (x, y) ∈ W) → found x = false →
      ∀ j < ℓ.eval x.length, ((x, lam x), j) ∈ Z := by
    intro x hex hx j hj
    rw [hZmem, hbit]
    refine bit_cert _ ?_
    by_contra hcon
    push Not at hcon
    have hmem := cand_mem hℓ hfA hfN hVc (u := u) (hulen (x, j)) hcon.1 hcon.2 hex
    have : found x = true := List.any_eq_true.mpr ⟨cand ℓ f V u (x, j),
      List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, (hcW (x, cand ℓ f V u (x, j))).mp hmem⟩
    exact absurd (hx.symm.trans this) (by decide)
  have hcert_unique : ∀ x y, (x, y) ∈ W → (∀ j < ℓ.eval x.length, ((x, y), j) ∈ Z) →
      y = lam x := by
    intro x y hy hZy
    refine List.ext_getElem (by rw [hℓ x y hy, length_srch ..]) fun j hj hj' => ?_
    have h1 : y.getD j false = y[j] := by simp [List.getD_eq_getElem?_getD, hj]
    have h2 : (lam x).getD j false = (lam x)[j] := by simp [List.getD_eq_getElem?_getD, hj']
    rw [← h1, ← h2, hbit]
    exact eq_of_bit_cert _ _ (fun h => hEA _ h.2 h.1) ((hZmem x y j).mp (hZy j (hℓ x y hy ▸ hj)))
  exact exists_refinement_of_selector hW (fun x y h => (hℓ x y h).le) hfound hphi hphi_mem hCert
    fun x hex hx => ⟨lam x, ⟨hlam_mem x hex, hcert_lam x hex hx⟩,
      fun y hy => hcert_unique x y hy.1 hy.2⟩

end Main

end Cslib.Complexity.TwoQueries
