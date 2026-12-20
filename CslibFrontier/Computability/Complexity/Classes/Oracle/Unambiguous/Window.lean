/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.Password
public import CslibFrontier.Computability.Complexity.Classes.Oracle.Unambiguous.FiniteModel

/-!
# A finite range of variable password instances as a layered model

Only instances of ranks between the new input length `n` and the computation horizon `u`
can vary. Grouping open instances by doubly-exponential rank layers `n^(2^ℓ) ≤ r < n^(2^(ℓ+1))`
realizes the password oracle and candidate tests as a `HiddenValues.Model` of `d + 1` layers
and width `u`.
-/

public section

namespace Cslib.Complexity.PasswordOracle

open Finset Turing.MultiTapeTM Polynomial HiddenValues

/-- Rank includes time, tag, and input length. -/
@[expose] noncomputable def rank (v : Verifier) (x : List Bool) : ℕ :=
  v.machine.clock (2 * x.length + 1 + v.bound.eval x.length) + x.length + tag v + 1

/-- The free parameters at the current stage only include this range of instances. -/
abbrev Instance (n u : ℕ) :=
  {p : Verifier × List Bool // n ≤ rank p.1 p.2 ∧ rank p.1 p.2 ≤ u}

/-- The password has quadratically more bits than the rank. -/
theorem size_eq (v : Verifier) (x : List Bool) :
    (size v).eval x.length = 3 * rank v x ^ 2 := by
  simp [size, rank, ClockedOracleMachine.clock]

variable {ι : Type} {W : ι → Type} {n u : ℕ}

/-- An address denotes either an exceptional row or a password instance. -/
abbrev Address (ι : Type) (n u : ℕ) := ι ⊕ Instance n u

/-- A row holds a column, and an instance holds a password of exactly its coded length. -/
@[expose] def Value (W : ι → Type) {n u : ℕ} : Address ι n u → Type
  | .inl i => W i
  | .inr p => Fin ((size p.val.1).eval p.val.2.length) → Bool

/-- The array of independent choices for the entire stage. -/
abbrev Choices (W : ι → Type) (n u : ℕ) := ∀ a : Address ι n u, Value W a

open Classical in
/-- The suffix `f (i, y)` locates column `y` in row `i` of the free block.
The exceptional bit is `pol` and every other bit is its complement. -/
@[expose] noncomputable def stage (b : ℕ → Block) (f : (Σ i, W i) → List Bool) (pol : Bool)
    (X : Choices W n u) (Y : Finset ι) (i : ℕ) : Block :=
  if i < n then b i else
    ⟨{x | i = n ∧ ((∃ p, f p = x ∧ p.1 ∉ Y ∧ X (.inl p.1) = p.2) ↔ pol = true)},
      fun v x j => if h : n ≤ rank v x ∧ rank v x ≤ u then
        if hj : j < (size v).eval x.length then
          X (.inr ⟨(v, x), h⟩) ⟨j, hj⟩ else false else false⟩

/-- All previously chosen blocks below the current length are preserved. -/
theorem stage_lt (b : ℕ → Block) (f : (Σ i, W i) → List Bool) (pol : Bool)
    (X : Choices W n u) (Y : Finset ι) {i : ℕ} (hi : i < n) :
    stage b f pol X Y i = b i := by
  simp [stage, hi]

variable (b : ℕ → Block) (f : (Σ i, W i) → List Bool) (pol : Bool)

/-- Membership of a row suffix is precisely the exceptional-column test. -/
theorem stage_row (hf : Function.Injective f) (X : Choices W n u) (Y : Finset ι)
    (p : Σ i, W i) (hp : (f p).length + 1 = n) :
    false :: f p ∈ oracle (stage b f pol X Y) ↔
      ((p.1 ∉ Y ∧ X (.inl p.1) = p.2) ↔ pol = true) := by
  classical
  simp only [mem_free, hp, stage, Nat.lt_irrefl, ↓reduceIte, Set.mem_ofPred, true_and]
  exact iff_congr ⟨fun ⟨_, hq, hy⟩ => hf hq ▸ hy, fun h => ⟨p, rfl, h⟩⟩ Iff.rfl

private theorem rank_le_size (v : Verifier) (x : List Bool) :
    rank v x ≤ (size v).eval x.length := by
  nlinarith [size_eq v x]

/-- Reading a password in the chosen range recovers its array coordinate. -/
private theorem stage_password (X : Choices W n u) (Y : Finset ι) (p : Instance n u) :
    password (stage b f pol X Y) p.val.1 p.val.2 = List.ofFn (X (.inr p)) := by
  classical
  exact congrArg List.ofFn <| funext fun i => by
    simp only [stage, ite_eq_right (not_lt.mpr (p.property.1.trans (rank_le_size ..))),
      dite_eq_left p.property, dite_eq_left i.isLt]

open Classical in
/-- Rows can be erased directly. A code is enabled by its original verifier. -/
@[expose] noncomputable def enabled (X : Choices W n u) (Y : Finset ι) :
    Address ι n u → Bool
  | .inl i => decide (i ∉ Y)
  | .inr p => decide (accepts (oracle (stage b f pol X Y)) p.val.1 p.val.2)

/-- Acceptance of a clocked machine run on `oracle (stage b f pol X Y)`. -/
@[expose] noncomputable def runBit (M : ClockedOracleMachine) (x : List Bool)
    (X : Choices W n u) (Y : Finset ι) : Bool :=
  OracleComp.interpret (m := Id) (languageOracle (oracle (stage b f pol X Y))) (M.accept x)

/-- The clock on every legal witness for an instance is smaller than the rank. -/
private theorem clock_lt_rank (v : Verifier) (x w : List Bool)
    (hw : w.length = v.bound.eval x.length) :
    v.machine.clock (encProd encBits encBits (x, w)).length < rank v x := by
  simp only [length_encProd, encBits_apply, hw, rank]; omega

private theorem fixed_short (X Z : Choices W n u) (Y D : Finset ι) (s : List Bool)
    (hs : s.length < n) :
    s ∈ oracle (stage b f pol X Y) ↔ s ∈ oracle (stage b f pol Z D) :=
  mem_congr (m := s.length) (fun _ hi =>
    (stage_lt _ _ _ _ _ (hi.trans_lt hs)).trans (stage_lt _ _ _ _ _ (hi.trans_lt hs)).symm) s le_rfl

private theorem fixed_old (v : Verifier) (x y : List Bool) (hr : rank v x < n)
    (X Z : Choices W n u) (Y D : Finset ι) :
    request v (x, y) ∈ oracle (stage b f pol X Y) ↔
      request v (x, y) ∈ oracle (stage b f pol Z D) := by
  rw [request_iff, request_iff, show password (stage b f pol X Y) v x =
      password (stage b f pol Z D) v x by
    simp only [password, stage]
    split_ifs
    · rfl
    · simp only [dite_eq_right (show ¬(n ≤ rank v x ∧ rank v x ≤ u) by omega)]]
  exact and_congr_right fun _ => accepts_congr v x fun w hw s hs =>
    fixed_short b f pol X Z Y D s (hs.trans_lt ((clock_lt_rank v x w hw).trans hr))

/-- Every query of length at most `u` is either constant across all `(X, Y)` or reads a
single `(a, y)` pair whose rank (if a password) satisfies `3 * rank^2 ≤ s.length`. -/
private theorem query_classify (hf : Function.Injective f) (s : List Bool) (hs : s.length ≤ u) :
    ∃ o : Option (Σ a : Address ι n u, Value W a),
      (∀ p ∈ o, match p.1 with
        | .inl _ => True | .inr q => 3 * rank q.val.1 q.val.2 ^ 2 ≤ s.length) ∧
      ∀ (X : Choices W n u) (Y : Finset ι) (Z : Choices W n u) (D : Finset ι),
        (∀ p ∈ o, (enabled b f pol Z D p.1 = true ∧ Z p.1 = p.2) ↔
          (enabled b f pol X Y p.1 = true ∧ X p.1 = p.2)) →
        (s ∈ oracle (stage b f pol Z D) ↔ s ∈ oracle (stage b f pol X Y)) := by
  classical
  by_cases h : ∃ (B : Choices W n u) (E : Finset ι), s ∈ oracle (stage b f pol B E)
  case neg => exact ⟨none, by simp, fun _ _ _ _ _ => iff_of_false (fun hz => h ⟨_, _, hz⟩)
    (fun hx => h ⟨_, _, hx⟩)⟩
  obtain ⟨B, E, hb⟩ := h
  rcases (mem_iff _ _).mp hb with ⟨x, rfl, hx⟩ | ⟨v, x, rfl, _⟩
  · by_cases hlen : x.length + 1 < n
    · exact ⟨none, by simp, fun X Y Z D _ => fixed_short b f pol Z X D Y _ hlen⟩
    simp only [List.length_cons, stage, ite_eq_right hlen, Set.mem_ofPred] at hx
    by_cases hi : ∃ p, f p = x
    · obtain ⟨p, rfl⟩ := hi
      exact ⟨some ⟨.inl p.1, p.2⟩, by simp, fun X Y Z D hread => by
        simpa only [stage_row _ _ _ hf _ _ _ hx.1, enabled, decide_eq_true_iff] using
          iff_congr (hread _ rfl) Iff.rfl⟩
    have hno (U : Choices W n u) (F : Finset ι) :
        ¬∃ p, f p = x ∧ p.1 ∉ F ∧ U (.inl p.1) = p.2 := fun ⟨p, hp, _⟩ => hi ⟨p, hp⟩
    exact ⟨none, by simp, fun X Y Z D _ => by
      simp only [mem_free, hx.1, stage, Nat.lt_irrefl, ↓reduceIte, Set.mem_ofPred, true_and, hno]⟩
  by_cases hr : rank v x < n
  · exact ⟨none, by simp, fun X Y Z D _ => fixed_old b f pol v x _ hr Z X D Y⟩
  have hsize : 3 * rank v x ^ 2 ≤ (request v (x, password (stage b f pol B E) v x)).length := by
    simp only [request, length_encProd, encBits_apply, List.length_cons, password_length, size_eq]
    omega
  let p : Instance n u := ⟨(v, x), le_of_not_gt hr,
    (rank_le_size v x).trans (by rw [size_eq]; exact hsize.trans hs)⟩
  refine ⟨some ⟨.inr p, B (.inr p)⟩, by simpa using hsize, fun X Y Z D hread => ?_⟩
  have read (U : Choices W n u) (F : Finset ι) :
      request v (x, password (stage b f pol B E) v x) ∈ oracle (stage b f pol U F) ↔
      enabled b f pol U F (.inr p) = true ∧ U (.inr p) = B (.inr p) := by
    simp only [request_iff, show password (stage b f pol U F) v x = _ from
        stage_password b f pol U F p, show password (stage b f pol B E) v x = _ from
        stage_password b f pol B E p, enabled, decide_eq_true_iff]
    exact and_comm.trans (and_congr_right fun _ => List.ofFn_injective.eq_iff.trans eq_comm)
  exact (read Z D).trans ((hread _ rfl).trans (read X Y).symm)

/-- A single clocked run of clock `≤ c ≤ u` at `(X, Y)` yields a term of width `≤ c`
using only rows and password instances `q` with `3 * rank(q)^2 ≤ c`. -/
private theorem exists_term_of_run (hf : Function.Injective f) {c : ℕ} (hcu : c ≤ u)
    (M : ClockedOracleMachine) (x : List Bool) (hc : M.clock x.length ≤ c)
    (X : Choices W n u) (Y : Finset ι) :
    ∃ τ : Term (Value W), #τ.pos + #τ.neg ≤ c ∧
      (∀ a ∈ τ.addresses, match a with
        | .inl _ => True
        | .inr q => 3 * rank q.val.1 q.val.2 ^ 2 ≤ c) ∧
      τ.Holds X (enabled b f pol X Y) ∧
      ∀ Z D, τ.Holds Z (enabled b f pol Z D) → runBit b f pol M x Z D = runBit b f pol M x X Y := by
  classical
  let l := OracleComp.queriesWith (languageOracle (oracle (stage b f pol X Y))) (M.run x)
  have hqlen (q : Unit × List Bool) (hq : q ∈ l) : q.2.length ≤ c :=
    (M.length_le_of_mem_queriesWith_run x _ q hq).trans hc
  choose pick hpick_rank hpick_read using fun q : {q // q ∈ l} =>
    query_classify (n := n) b f pol hf q.val.2 ((hqlen q.val q.property).trans hcu)
  let S : Finset (Σ a : Address ι n u, Value W a) := (l.attach.filterMap pick).toFinset
  let P (p : Σ a : Address ι n u, Value W a) : Prop := enabled b f pol X Y p.1 = true ∧ X p.1 = p.2
  refine ⟨⟨S.filter P, S.filter fun p => ¬ P p⟩, ?_, ?_,
    ⟨fun _ hp => (mem_filter.mp hp).2, fun _ hp => (mem_filter.mp hp).2⟩, fun Z D hZ => ?_⟩
  · rw [card_filter_add_card_filter_not]
    exact (List.toFinset_card_le _).trans <| (List.length_filterMap_le ..).trans <| by
      simpa only [List.length_attach] using (M.length_queriesWith_run_le x _).trans hc
  · rintro (_ | r) ha
    · trivial
    · obtain ⟨p, hp, hp1⟩ : ∃ p ∈ S, p.1 = .inr r := (Term.mem_addresses.mp ha).elim
        (fun ⟨p, hp, h⟩ => ⟨p, (mem_filter.mp hp).1, h⟩)
        fun ⟨p, hp, h⟩ => ⟨p, (mem_filter.mp hp).1, h⟩
      obtain ⟨q, _, hq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp hp)
      exact (by simpa only [hp1] using hpick_rank q p hq :
        3 * rank r.val.1 r.val.2 ^ 2 ≤ q.val.2.length).trans (hqlen q.val q.property)
  · exact (interpret_languageOracle_congr (M.accept x) (A := oracle (stage b f pol X Y))
      (B := oracle (stage b f pol Z D)) fun q hq =>
        let hql : q ∈ l := by simpa only [ClockedOracleMachine.queriesWith_accept] using hq
        hpick_read ⟨q, hql⟩ X Y Z D fun p hp =>
          let hpS : p ∈ S := List.mem_toFinset.mpr <|
            List.mem_filterMap.mpr ⟨⟨q, hql⟩, List.mem_attach _ _, hp⟩
          if hP : P p then iff_of_true (hZ.1 p (mem_filter.mpr ⟨hpS, hP⟩)) hP
          else iff_of_false (hZ.2 p (mem_filter.mpr ⟨hpS, hP⟩)) hP).1

/-- A test is witnessed by clocked runs of clock at most `u`. -/
@[expose] def HasPath (test : Choices W n u → Finset ι → Bool) : Prop :=
  ∀ X Y, test X Y = true →
    ∃ (M : ClockedOracleMachine) (x : List Bool), M.clock x.length ≤ u ∧
      ∀ Z D, runBit b f pol M x Z D = runBit b f pol M x X Y → test Z D = true

private theorem exists_rankLayer {d : ℕ} (hd : u < n ^ (2 ^ d)) (p : Instance n u) :
    ∃ ℓ : ℕ, rank p.val.1 p.val.2 < n ^ (2 ^ (ℓ + 1)) := by
  cases d with
  | zero => exact (not_le_of_gt (by simpa using hd) (p.property.1.trans p.property.2)).elim
  | succ d' => exact ⟨d', p.property.2.trans_lt hd⟩

/-- Layer index `ℓ < d` of an open instance `p : Instance n u`, chosen as the smallest `ℓ`
with `rank p < n ^ (2 ^ (ℓ + 1))`. -/
private noncomputable def rankLayer {d : ℕ} (hd : u < n ^ (2 ^ d)) (p : Instance n u) : Fin d :=
  ⟨Nat.find (exists_rankLayer hd p), by
    by_contra hge
    have hle : d ≤ Nat.find (exists_rankLayer hd p) := Nat.le_of_not_lt hge
    cases d with
    | zero =>
      simp only [pow_zero, pow_one] at hd
      exact not_le_of_gt hd (p.property.1.trans p.property.2)
    | succ d' =>
      exact Nat.find_min (exists_rankLayer hd p) (show d' < Nat.find _ by omega)
        (p.property.2.trans_lt hd)⟩

private theorem rank_lt_of_rankLayer {d : ℕ} (hd : u < n ^ (2 ^ d)) (p : Instance n u) :
    rank p.val.1 p.val.2 < n ^ (2 ^ ((rankLayer hd p).val + 1)) :=
  Nat.find_spec (exists_rankLayer hd p)

private theorem rankLayer_lt_of_sq_lt {d : ℕ} (hd : u < n ^ (2 ^ d))
    (p q : Instance n u) (hsq : 3 * rank q.val.1 q.val.2 ^ 2 < rank p.val.1 p.val.2) :
    (rankLayer hd q).val < (rankLayer hd p).val := by
  by_contra hge
  have hlt := rank_lt_of_rankLayer hd p
  rw [pow_succ 2, pow_mul] at hlt
  have := Nat.pow_le_pow_left (show n ^ (2 ^ (rankLayer hd p).val) ≤ rank q.val.1 q.val.2 by
    cases hℓ : (rankLayer hd p).val with
    | zero => simpa using q.property.1
    | succ k => exact Nat.le_of_not_lt <|
        Nat.find_min (exists_rankLayer hd q) (show k < (rankLayer hd q).val by omega)) 2
  omega

/-- Realize the password oracle through horizon `u` and a family of candidate tests `Top`
as a layered `HiddenValues.Model` of `d + 1` layers and width `u`. -/
theorem exists_stage_model [Finite ι] [∀ i, Finite (W i)] [Finite (Instance n u)]
    {Top : Type} (hf : Function.Injective f) {d : ℕ} (hd : u < n ^ (2 ^ d))
    (test : Top → Choices W n u → Finset ι → Bool) (hpath : ∀ g, HasPath b f pol (test g)) :
    ∃ M : Model ι (Instance n u) Top (@Value ι W n u) d u,
      (∀ X Y a, M.enabled X Y a = enabled b f pol X Y a) ∧
      (∀ X Y g, M.evalTest X Y (.inr g) = test g X Y) := by
  classical
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite (Instance n u)
  let : ∀ a, Fintype (@Value ι W n u a) := fun
    | .inl i => Fintype.ofFinite (W i)
    | .inr p => Fintype.ofFinite (Fin ((size p.val.1).eval p.val.2.length) → Bool)
  let : Fintype (Term (@Value ι W n u)) :=
    Fintype.ofInjective (fun t => (t.pos, t.neg)) fun ⟨_, _⟩ ⟨_, _⟩ h => by simpa using h
  let M : Model ι (Instance n u) Top (@Value ι W n u) d u :=
    ⟨rankLayer hd, Sum.elim
      (fun p => univ.filter fun τ => #τ.pos + #τ.neg ≤ u ∧
        (∀ a ∈ τ.addresses, match a with
          | .inl _ => True | .inr q => (rankLayer hd q).val < (rankLayer hd p).val) ∧
        ∀ X Y, τ.Holds X (enabled b f pol X Y) → enabled b f pol X Y (.inr p) = true)
      (fun g => univ.filter fun τ => #τ.pos + #τ.neg ≤ u ∧
        ∀ X Y, τ.Holds X (enabled b f pol X Y) → test g X Y = true),
      fun g _ hτ => by cases g <;> exact (mem_filter.mp hτ).2.1,
      fun _ _ hτ a ha => by cases a <;> exact (mem_filter.mp hτ).2.2.1 _ ha⟩
  have hen (X Y) : ∀ a, M.enabled X Y a = enabled b f pol X Y a
    | .inl i => by simp [M.enabled_inl, enabled]
    | .inr p => by
      generalize hℓ : (M.layer p).val = ℓ
      induction ℓ using Nat.strong_induction_on generalizing p with
      | ind ℓ ih =>
        have hagree {τ : Term (@Value ι W n u)}
            (hlyr : ∀ a ∈ τ.addresses, match a with
              | .inl _ => True | .inr q => (M.layer q).val < (M.layer p).val) :
            ∀ c ∈ τ.addresses, M.enabled X Y c = enabled b f pol X Y c
          | .inl _, _ => by simp [M.enabled_inl, enabled]
          | .inr q, hc => ih _ (hℓ ▸ hlyr _ hc) q rfl
        rw [M.enabled_inr, Bool.eq_iff_iff, M.evalTest_eq_true_iff]
        exact ⟨fun ⟨τ, hτ, hh⟩ => (mem_filter.mp hτ).2.2.2 X Y
            (hh.of_agree fun c hc => (hagree (mem_filter.mp hτ).2.2.1 c hc).symm),
          fun hacc =>
            let ⟨w, hw, hr⟩ := of_decide_eq_true hacc
            let hclt := clock_lt_rank p.val.1 p.val.2 w hw
            let ⟨τ, hτw, hτaddr, hτholds, hτrun⟩ := exists_term_of_run b f pol hf
              (hclt.le.trans p.property.2) p.val.1.machine (encProd encBits encBits (p.val.2, w))
              le_rfl X Y
            have hτlyr : ∀ c ∈ τ.addresses, match c with
                | .inl _ => True | .inr q => (M.layer q).val < (M.layer p).val
              | .inl _, _ => trivial
              | .inr q, hc => rankLayer_lt_of_sq_lt hd p q ((hτaddr _ hc).trans_lt hclt)
            ⟨τ, mem_filter.mpr ⟨mem_univ _, hτw.trans (hclt.le.trans p.property.2), hτlyr,
              fun Z D hZ => decide_eq_true ⟨w, hw, (hτrun Z D hZ).trans hr⟩⟩,
              hτholds.of_agree (hagree hτlyr)⟩⟩
  refine ⟨M, hen, fun X Y g => Bool.eq_iff_iff.mpr <| (M.evalTest_eq_true_iff ..).trans
    ⟨fun ⟨τ, hτ, hh⟩ => (mem_filter.mp hτ).2.2 X Y (hh.of_agree fun a _ => (hen X Y a).symm),
    fun hacc =>
      let ⟨Mac, x, hclock, hrun⟩ := hpath g X Y hacc
      let ⟨τ, hτw, _, hτholds, hτrun⟩ := exists_term_of_run b f pol hf le_rfl Mac x hclock X Y
      ⟨τ, mem_filter.mpr ⟨mem_univ _, hτw, fun Z D hZ => hrun Z D (hτrun Z D hZ)⟩,
        hτholds.of_agree fun a _ => hen X Y a⟩⟩⟩

end Cslib.Complexity.PasswordOracle
