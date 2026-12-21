/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PolyTime.CSP.CrossAdjacentTransposition
import CslibFrontier.Computability.PolyTime.CSP.StateSize
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.List.Swap

import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation

/-!
# Executing a finite schedule of adjacent CROSS transpositions

`CrossInsertion.transposeSchedule` folds the existing positioned program in request order.
Only successful binary guards count toward old-name doubling. Raw invalid steps retain the
entire current State. The value word follows ordinary adjacent swaps, while actual names
follow the existing fresh-name program; no raw cycle or inverse pair is canceled.

This original schedule executor is a step toward
[#3091](https://github.com/cslib-community/cslib-frontier/issues/3091), not a sorter,
planarization compiler, recognition algorithm or hardness theorem. Atom assembly, trace
generation, metadata, group fusion/hiding and final reduction remain separate obligations.

## Main definitions

* `CrossInsertion.transposeSchedule`: execute every requested positioned step in order.

## Main results

* `CrossInsertion.accepted_transposeSchedule`: internally derived full checker preservation.
* `CrossInsertion.recover_transposeSchedule`: recover one source assignment and the whole word.
* `CrossInsertion.eval_transposeSchedule_iff`: extension on every `2^k` old name.
* `CrossInsertion.components_transposeSchedule`: exact rows, occurrences, ports and symbols.
* `CrossInsertion.computableInPolyTime_transposeSchedule`: all-raw plain runtime with an
  internally proved prefix storage bound.
-/

public section

namespace Cslib.Complexity.CSP.CrossInsertion

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Logic.PL.CSP.Crossover
open OrderedBoundary Graph Cslib.BitString Turing.MultiTapeTM
open Cslib.ForMathlib.List (swap_adjacent_eq_take_drop)

variable {Rel : Type} {ar : Rel → ℕ} {sem : Rel → List Bool → Bool}
variable (g : PPGadget ar sem cross) (w : GadgetWitness g)

/-- Execute the existing raw positioned program in exactly the listed order. Binary
positions remain data; invalid guards execute the existing whole-State identity branch. -/
@[expose] def transposeSchedule (I : State Rel) (js : List ℕ) : State Rel :=
  js.foldl (fun J j => transposeAdjacent g w J j) I

private theorem transposeSchedule_snoc (I : State Rel) (js : List ℕ) (j : ℕ) :
    transposeSchedule g w I (js ++ [j]) = transposeAdjacent g w (transposeSchedule g w I js) j := by
  simp only [transposeSchedule, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem countP_snoc (n : ℕ) (js : List ℕ) (j : ℕ) :
    (js ++ [j]).countP (fun t => decide (t + 1 < n)) =
      js.countP (fun t => decide (t + 1 < n)) + if j + 1 < n then 1 else 0 := by
  simp

/-- An all-invalid schedule preserves the entire input, including malformed surplus data. -/
theorem transposeSchedule_eq_self (I : State Rel) (js : List ℕ)
    (h : ∀ j ∈ js, I.ports.length ≤ j + 1) : transposeSchedule g w I js = I := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [transposeSchedule, List.foldl_cons, transposeAdjacent_invalid g w I j (h j (by simp))]
    exact ih (fun k hk => h k (by simp [hk]))

/-- Every executed step supplies the complete checker result for the next fold state. -/
theorem accepted_transposeSchedule (I : State Rel) (js : List ℕ) (h : I.Accepted) :
    (transposeSchedule g w I js).Accepted := by
  induction js using List.reverseRecOn with
  | nil => exact h
  | append_singleton js j ih =>
    rw [transposeSchedule_snoc]
    exact accepted_transposeAdjacent g w _ j ih

/-- Exact arity is preserved for every raw schedule, independently of semantics. -/
theorem wellFormed_transposeSchedule_iff (I : State Rel) (js : List ℕ) :
    (transposeSchedule g w I js).body.WellFormed ar ↔ I.body.WellFormed ar := by
  induction js using List.reverseRecOn with
  | nil => rfl
  | append_singleton js j ih =>
    rw [transposeSchedule_snoc, wellFormed_transposeAdjacent_iff]
    exact ih

/-- The exact component recurrence counts only successful guards. The symbol word keeps
all old rows in order and appends one fixed gadget word per successful request. -/
theorem components_transposeSchedule (I : State Rel) (js : List ℕ) :
    let k := js.countP (fun j => decide (j+1<I.ports.length))
    let K := transposeSchedule g w I js
    K.body.length = I.body.length + k * g.body.length ∧
    K.body.occurrences.length = I.body.occurrences.length + k * g.body.occurrences.length ∧
    K.ports.length = I.ports.length ∧
    K.body.map Constraint.rel = I.body.map Constraint.rel ++
      (List.replicate k (g.body.map Constraint.rel)).flatten := by
  induction js using List.reverseRecOn with
  | nil => simp [transposeSchedule]
  | append_singleton js j ih =>
    dsimp only at ih ⊢
    rw [transposeSchedule_snoc]
    have hc := counts_transposeAdjacent g w (transposeSchedule g w I js) j
    have hr := relations_transposeAdjacent g w (transposeSchedule g w I js) j
    rw [ih.2.2.1] at hc hr
    rw [countP_snoc]
    by_cases h : j+1<I.ports.length <;>
      simp only [h, ↓reduceIte, add_zero] at *
    · rcases hc with ⟨hq, hm, hp⟩
      refine ⟨by rw [hq, ih.1]; ring,
        by rw [hm, ih.2.1]; ring, hp, ?_⟩
      rw [hr, ih.2.2.2, List.replicate_add]
      simp [List.flatten_append, List.append_assoc]
    · simp only [zero_mul, add_zero, List.append_nil] at hc hr
      exact ⟨hc.1.trans ih.1, hc.2.1.trans ih.2.1, hc.2.2, hr.trans ih.2.2.2⟩

private theorem recover_step (I : State Rel) (j : ℕ) (τ : ℕ → Bool)
    (ht : (transposeAdjacent g w I j).body.eval sem τ = true) :
    let e := if j+1<I.ports.length then 1 else 0
    I.body.eval sem (fun z => τ (2^e*z)) = true ∧
      (transposeAdjacent g w I j).ports.map τ =
        (I.ports.map (fun z => τ (2^e*z))).swap j (j+1) := by
  dsimp only
  by_cases h : j+1<I.ports.length
  · obtain ⟨L, x, y, R, hL, hports, hI⟩ := I.exists_split_ports h
    obtain ⟨heval, hmap⟩ : I.body.eval sem (fun z => τ (2*z)) = true ∧
        (transposeAdjacent g w I j).ports.map τ =
          L.map (fun z => τ (2*z)) ++ [τ (2*y),τ (2*x)] ++ R.map (fun z => τ (2*z)) := by
      simpa only [← hI, hL] using recover_transposeAdjacent g w I.body L x y R I.rotation τ
        (by simpa only [← hI, hL] using ht)
    simp only [h, ↓reduceIte, pow_one]
    refine ⟨heval, hmap.trans ?_⟩
    rw [hports, List.map_append, List.map_append, List.map_cons, List.map_cons,
      List.map_nil, ← hL, ← List.length_map (f := fun z => τ (2*z))]
    simp [swap_adjacent_eq_take_drop, List.drop_append]
  · rw [transposeAdjacent_invalid g w I j (by omega)] at ht ⊢
    simp only [h, ↓reduceIte, pow_zero, one_mul, swap_adjacent_eq_take_drop, List.length_map]
    exact ⟨ht, rfl⟩

/-- Recover source satisfaction and the entire scheduled value word from ONE satisfying
output. The recovered assignment reads every original name at `2^k*z`, including unused
names. No checker, distinctness or arity hypothesis is needed. -/
theorem recover_transposeSchedule (I : State Rel) (js : List ℕ) (τ : ℕ → Bool)
    (ht : (transposeSchedule g w I js).body.eval sem τ = true) :
    let swap := fun (ps : List Bool) (j : ℕ) =>
      if h : j+1<ps.length then ps.take j ++ [ps[j+1],ps[j]'(by omega)] ++ ps.drop (j+2)
      else ps
    let k := js.countP (fun j => decide (j+1<I.ports.length))
    I.body.eval sem (fun z => τ (2^k*z)) = true ∧
      (transposeSchedule g w I js).ports.map τ =
        js.foldl swap (I.ports.map (fun z => τ (2^k*z))) := by
  dsimp only
  simp_rw [← swap_adjacent_eq_take_drop]
  induction js using List.reverseRecOn generalizing τ with
  | nil =>
    simp only [transposeSchedule, List.foldl_nil, List.countP_nil, pow_zero, one_mul] at ht ⊢
    exact ⟨ht, trivial⟩
  | append_singleton js j ih =>
    let J := transposeSchedule g w I js
    have hp := (components_transposeSchedule g w I js).2.2.1
    let e := if j+1<I.ports.length then 1 else 0
    have hstep := recover_step g w J j τ (by rwa [transposeSchedule_snoc] at ht)
    rw [hp] at hstep
    have hprior := ih (fun z => τ (2^e*z)) hstep.1
    have hass : (fun z => τ (2^e*(2^(js.countP (fun t => decide (t+1<I.ports.length)))*z))) =
        (fun z => τ (2^((js++[j]).countP (fun t => decide (t+1<I.ports.length)))*z)) :=
      funext fun z => congrArg τ (by simp only [countP_snoc, e, pow_add]; ring)
    refine ⟨by simpa only [hass] using hprior.1, ?_⟩
    rw [transposeSchedule_snoc, hstep.2, hprior.2, List.foldl_append, List.foldl_cons,
      List.foldl_nil, hass]

private theorem forward_step (I : State Rel) (j : ℕ) (σ : ℕ → Bool)
    (hs : I.body.eval sem σ = true) :
    let e := if j+1<I.ports.length then 1 else 0
    ∃ τ : ℕ → Bool, (transposeAdjacent g w I j).body.eval sem τ = true ∧
      (∀ z, τ (2^e*z) = σ z) := by
  dsimp only
  by_cases h : j+1<I.ports.length
  · obtain ⟨L, x, y, R, hL, _, hI⟩ := I.exists_split_ports h
    obtain ⟨τ, ht, ha, _⟩ := (eval_transposeAdjacent_iff g w I.body L x y R I.rotation σ).mp hs
    exact ⟨τ, by simpa only [← hI, hL] using ht, by simpa only [ite_eq_left h, pow_one] using ha⟩
  · exact ⟨σ, by rwa [transposeAdjacent_invalid g w I j (by omega)],
      by simp only [h, ↓reduceIte, pow_zero, one_mul, implies_true]⟩

/-- Universal old-name extension for the literal schedule. `k` counts only successful
guards; zero successful requests have the ordinary identity lift. -/
theorem eval_transposeSchedule_iff (I : State Rel) (js : List ℕ) (σ : ℕ → Bool) :
    let swap := fun (ps : List Bool) (j : ℕ) =>
      if h : j+1<ps.length then ps.take j ++ [ps[j+1],ps[j]'(by omega)] ++ ps.drop (j+2)
      else ps
    let k := js.countP (fun j => decide (j+1<I.ports.length))
    I.body.eval sem σ = true ↔ ∃ τ : ℕ → Bool,
      (transposeSchedule g w I js).body.eval sem τ = true ∧
      (∀ z, τ (2^k*z)=σ z) ∧
      (transposeSchedule g w I js).ports.map τ = js.foldl swap (I.ports.map σ) := by
  dsimp only
  simp_rw [← swap_adjacent_eq_take_drop]
  constructor
  · intro hs
    have hext : ∃ τ : ℕ → Bool, (transposeSchedule g w I js).body.eval sem τ = true ∧
        ∀ z, τ (2^(js.countP (fun j => decide (j+1<I.ports.length)))*z)=σ z := by
      induction js using List.reverseRecOn with
      | nil => exact ⟨σ, hs, by simp⟩
      | append_singleton js j ih =>
        obtain ⟨ν, hν, ha⟩ := ih
        let J := transposeSchedule g w I js
        obtain ⟨τ, ht, he⟩ := forward_step g w J j ν hν
        have hp := (components_transposeSchedule g w I js).2.2.1
        rw [hp] at he
        refine ⟨τ, by rwa [transposeSchedule_snoc], fun z => ?_⟩
        simpa [List.countP_append, pow_add, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          using (he (2^(js.countP (fun t => decide (t+1<I.ports.length)))*z)).trans (ha z)
    obtain ⟨τ, ht, ha⟩ := hext
    have hr := (recover_transposeSchedule g w I js τ ht).2
    simp_rw [← swap_adjacent_eq_take_drop, funext ha] at hr
    exact ⟨τ, ht, ha, hr⟩
  · rintro ⟨τ, ht, ha, _⟩
    simpa only [funext ha] using (recover_transposeSchedule g w I js τ ht).1

/-- Every successful request increases the maximum binary name width by at most one;
invalid requests preserve the whole State. The bound includes unused boundary names. -/
theorem name_width_transposeSchedule_le (I : State Rel) (js : List ℕ) (W : ℕ)
    (hW : ∀ z ∈ I.body.vars ++ I.ports, z.size ≤ W) :
    ∀ z ∈ (transposeSchedule g w I js).body.vars ++ (transposeSchedule g w I js).ports,
      z.size ≤ max W (2*g.numAux+7).size +
        js.countP (fun j => decide (j+1<I.ports.length)) := by
  induction js using List.reverseRecOn with
  | nil => exact fun z hz => (hW z hz).trans (le_max_left _ _)
  | append_singleton js j ih =>
    let J := transposeSchedule g w I js
    have hp := (components_transposeSchedule g w I js).2.2.1
    by_cases h : j+1<I.ports.length
    · obtain ⟨L, x, y, R, hL, hports, hJ⟩ := J.exists_split_ports (hp.symm ▸ h)
      have hb := name_width_transposeAdjacent_le g w J.body L x y R J.rotation _
        (by simpa only [← hports] using ih)
      rw [← hJ, hL] at hb
      intro z hz
      rw [countP_snoc, ite_eq_left h]
      exact (hb z (by rwa [transposeSchedule_snoc] at hz)).trans (by omega)
    · intro z hz
      rw [transposeSchedule_snoc, transposeAdjacent_invalid g w J j (by rw [hp]; omega)] at hz
      rw [countP_snoc, ite_eq_right h, add_zero]
      exact ih z hz

private theorem prefix_storage (I : State Rel) (js : List ℕ) :
    let k := js.countP (fun j => decide (j+1<I.ports.length))
    let J := transposeSchedule g w I js
    (k=0 → J=I) ∧ (0<k → J.rotation.successor.length =
      2*(J.body.occurrences.length+I.ports.length) ∧
      ∀ v ∈ J.rotation.successor,
        v.size ≤ (2*(J.body.occurrences.length+I.ports.length+4)).size) := by
  induction js using List.reverseRecOn with
  | nil => exact ⟨fun _ => rfl, by simp⟩
  | append_singleton js j ih =>
    let J := transposeSchedule g w I js
    obtain ⟨_, _, hp, _⟩ := components_transposeSchedule g w I js
    by_cases h : j+1<I.ports.length
    · have hgood : j+1<J.ports.length := hp.symm ▸ h
      obtain ⟨_, hm, _⟩ := counts_transposeAdjacent g w J j
      simp only [ite_eq_left hgood, one_mul] at hm
      dsimp only
      rw [countP_snoc, ite_eq_left h]
      refine ⟨by omega, fun _ => ?_⟩
      simpa only [transposeSchedule_snoc, J, hm, hp] using storage_transposeAdjacent g w J j hgood
    · have hbad : J.ports.length ≤ j+1 := by rw [hp]; omega
      dsimp only
      rw [countP_snoc, ite_eq_right h, add_zero, transposeSchedule_snoc,
        transposeAdjacent_invalid g w J j hbad]
      exact ih

private def symbolMass (encRel : Rel ↪ List Bool) (F : CSP Rel ℕ) : ℕ :=
  ((F.map Constraint.rel).map (fun r => (encRel r).length)).sum

private theorem prefix_symbol_mass (encRel : Rel ↪ List Bool) (I : State Rel) (js : List ℕ) :
    symbolMass encRel (transposeSchedule g w I js).body = symbolMass encRel I.body +
      js.countP (fun j => decide (j+1<I.ports.length)) *
        ((g.body.map Constraint.rel).map (fun r => (encRel r).length)).sum := by
  have h := (components_transposeSchedule g w I js).2.2.2
  unfold symbolMass
  rw [h, List.map_append, List.sum_append]
  congr 1
  generalize js.countP (fun j => decide (j+1<I.ports.length)) = k
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, List.flatten_cons, Nat.succ_mul, Nat.add_comm]

private def templateBudget (encRel : Rel ↪ List Bool) : ℕ :=
  8 + g.body.length + g.body.occurrences.length + (2*g.numAux+7).size +
    ((g.body.map Constraint.rel).map (fun r => (encRel r).length)).sum

private def scheduleBudget (encRel : Rel ↪ List Bool) (p : State Rel × List ℕ) : ℕ :=
  let C := templateBudget g encRel
  let U := (encState encRel p.1).length + p.1.body.occurrences.length + p.2.length + 1
  64*(8*(C+1)*U+1)^3

private theorem prefix_size (encRel : Rel ↪ List Bool) (I : State Rel) (js s : List ℕ)
    (hs : s <+: js) :
    (encState encRel (transposeSchedule g w I s)).length ≤ scheduleBudget g encRel (I,js) := by
  let S := (encState encRel I).length
  let C := templateBudget g encRel
  let U := S + I.body.occurrences.length + js.length + 1
  let K := (C + 1) * U
  let L := 8 * (C + 1) * U
  let k := s.countP (fun j => decide (j + 1 < I.ports.length))
  let J := transposeSchedule g w I s
  have hb := State.component_size_le_encoding encRel I
  have hk : k ≤ js.length := (List.countP_le_length).trans hs.length_le
  have hc := components_transposeSchedule g w I s
  have hC : 8 ≤ C ∧ g.body.length ≤ C ∧ g.body.occurrences.length ≤ C ∧
      (2 * g.numAux + 7).size ≤ C ∧
      ((g.body.map Constraint.rel).map (fun r => (encRel r).length)).sum ≤ C := by
    dsimp only [C, templateBudget]; omega
  have hKU : U ≤ K ∧ C ≤ K ∧ 9 ≤ K ∧ L = 8 * K := by
    dsimp only [K, L, U]
    exact ⟨by simpa only [Nat.one_mul] using Nat.mul_le_mul_right _ (by omega : 1 ≤ C + 1),
      by simpa only [Nat.mul_one] using Nat.mul_le_mul (by omega : C ≤ C + 1) (by omega : 1 ≤ _),
      by simpa only [Nat.mul_one] using Nat.mul_le_mul (by omega : 9 ≤ C + 1) (by omega : 1 ≤ _),
      by ring⟩
  have hSU : S ≤ U := by dsimp only [U]; omega
  have hkU : k ≤ U := hk.trans (by dsimp only [U]; omega)
  have hadd {a b : ℕ} (ha : a ≤ U) (hb : b ≤ C) : a + k * b ≤ K :=
    (Nat.add_le_add ha (Nat.mul_le_mul hkU hb)).trans_eq (by dsimp only [K]; ring)
  have hq : J.body.length ≤ K := hc.1 ▸ hadd (hb.1.trans hSU) hC.2.1
  have hm : J.body.occurrences.length ≤ K := hc.2.1 ▸ hadd (by dsimp only [U]; omega) hC.2.2.1
  have hp : J.ports.length ≤ K := hc.2.2.1 ▸ (hb.2.1.trans hSU).trans hKU.1
  have hr : symbolMass encRel J.body ≤ K :=
    (prefix_symbol_mass g w encRel I s) ▸ hadd (hb.2.2.2.1.trans hSU) hC.2.2.2.2
  have hw : ∀ z ∈ J.body.vars ++ J.ports, z.size ≤ L := fun z hz => by
    have hx : z.size ≤ max S (2 * g.numAux + 7).size + k :=
      name_width_transposeSchedule_le g w I s S hb.2.2.2.2 z hz
    have hmax : max S (2 * g.numAux + 7).size ≤ K :=
      max_le (hSU.trans hKU.1) (hC.2.2.2.1.trans hKU.2.1)
    have hkK : k ≤ K := hkU.trans hKU.1
    omega
  have hstore := prefix_storage g w I s
  have hD : J.rotation.successor.length ≤ L ∧ ∀ v ∈ J.rotation.successor, v.size ≤ L := by
    by_cases hzero : k = 0
    · dsimp only [J]
      rw [hstore.1 hzero]
      have hSL : S ≤ L := (hSU.trans hKU.1).trans (by omega)
      refine ⟨hb.2.2.1.trans hSL, fun v hv => ?_⟩
      have hx := SizedListEncoding.length_elem_le (encA := encNat)
        (encL := encList encNat) I.rotation.successor v hv
      rw [encNat_apply, Nat.size_eq_bits_len] at hx
      have htab : (encList encNat I.rotation.successor).length ≤ S := by
        dsimp only [S]
        enc_len [encState_apply, encStateFields, Graph.encRotationCertificate_apply,
          Graph.encRotationCertificateFields]
      exact hx.trans (htab.trans hSL)
    · obtain ⟨ht1, ht2⟩ := hstore.2 (by omega : 0 < k)
      dsimp only [J] at hm ht1 ht2 ⊢
      have hi : I.ports.length ≤ K := (hb.2.1.trans hSU).trans hKU.1
      refine ⟨by omega, fun v hv => ?_⟩
      have hx := (ht2 v hv).trans (Nat.size_le_self _)
      omega
  exact State.encoding_length_le encRel J L (hq.trans (by omega)) (hm.trans (by omega))
    (hp.trans (by omega)) hD.1 (hr.trans (by omega)) hw hD.2


private theorem budget_poly (encRel : Rel ↪ List Bool) :
    PolyBounded (fun p : State Rel × List ℕ =>
      (encProd (encState encRel) (encList encNat) p).length) (scheduleBudget g encRel) := by
  have _ : ComputableInPolyTime (fun p : State Rel × List ℕ => p.1.body.occurrences.length)
      (encProd (encState encRel) (encList encNat)) encUnary := by polytime
  unfold scheduleBudget
  growth_poly


/-- Execute every raw binary request in plain polynomial time. The actual framed schedule
funds the fold and each positioned step caps binary positions by port length. Reachable
prefix storage is bounded internally from actual components and encoded symbol payload,
not from a caller growth hypothesis or iterated polynomial output-size bound. -/
theorem computableInPolyTime_transposeSchedule (encRel : Rel ↪ List Bool) :
    ComputableInPolyTime (fun p : State Rel × List ℕ => transposeSchedule g w p.1 p.2)
      (encProd (encState encRel) (encList encNat)) (encState encRel) :=
  (ComputableInPolyTime.foldl_spec (by polytime) (by polytime)
    (computableInPolyTime_transposeAdjacent g w encRel)
    (fun p consumed J => J=transposeSchedule g w p.1 consumed)
    (fun _ => rfl)
    (fun p consumed J j _ hJ => by
      simp only [hJ, transposeSchedule, List.foldl_append, List.foldl_cons, List.foldl_nil])
    (budget_poly g encRel)
    (fun p consumed J hp hJ => by rw [hJ]; exact prefix_size g w encRel p.1 p.2 consumed hp)).1

end Cslib.Complexity.CSP.CrossInsertion
