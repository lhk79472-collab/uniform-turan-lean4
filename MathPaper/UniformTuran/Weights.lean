import MathPaper.UniformTuran.VarianceMain
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The maximal-weight bound `M = k(1-d)`

This file starts the formalisation of Lemma `lem:weights` of Section 3:
the pair-closure probability, its partial derivatives, and the stationarity
argument which produces the bound `M = k(1-d)`.
-/

namespace UniformTuran

open Finset

section GoodWord

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The "all pairs are allowed" event. -/
def GoodWord (R : PairRelations k γ) (c : Fin k → γ) : Prop :=
  ∀ i j : Fin k, i < j → (c i, c j) ∈ R i j

instance goodWordDecidable (R : PairRelations k γ) : DecidablePred (GoodWord R) :=
  fun c => by
    unfold GoodWord
    infer_instance

/-- The palette whose allowed words are exactly the pair-closed words. -/
def closurePalette (R : PairRelations k γ) : Palette k γ :=
  ⟨pairClosure R⟩

lemma mem_pairClosure_iff_good (R : PairRelations k γ) (c : Fin k → γ) :
    c ∈ (closurePalette R).allowed ↔ GoodWord R c := by
  simp [closurePalette, mem_pairClosure, GoodWord]

/-- `d = Pr(⋂_e B_e^c)` is the weighted density of the pair closure. -/
lemma weightedDensity_closurePalette_eq_eventProb
    (μ : γ → ℝ) (R : PairRelations k γ) :
    weightedDensity μ (closurePalette R) = eventProb μ (GoodWord R) := by
  classical
  have h₁ : weightedDensity μ (closurePalette R)
      = ∑ c ∈ (Finset.univ.filter (GoodWord R)), wordWeight μ c := by
    unfold weightedDensity
    congr 1
  rw [h₁, Finset.sum_filter]
  unfold eventProb
  simp

/-- The partial derivative of `d` in the direction of the colour `a`,
written out as a sum of conditional probabilities. -/
noncomputable def partialD (μ : γ → ℝ) (R : PairRelations k γ) (a : γ) : ℝ :=
  ∑ i : Fin k, condWeight μ (GoodWord R) i a

end GoodWord


section ProbabilityBounds

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma eventProb_le_one {μ : γ → ℝ} (hμ : IsProbability μ) {k : ℕ}
    (P : (Fin k → γ) → Prop) [DecidablePred P] : eventProb μ P ≤ 1 := by
  classical
  have h₁ : eventProb μ P ≤ ∑ c : Fin k → γ, wordWeight μ c := by
    unfold eventProb
    apply Finset.sum_le_sum
    intro c _
    by_cases hc : P c
    · rw [if_pos hc]
    · rw [if_neg hc]
      exact wordWeight_nonneg hμ.1 c
  rwa [sum_wordWeight_eq_one hμ.2] at h₁

/-- Monotonicity of the conditional weight in the event. -/
lemma eventProb_congr {μ : γ → ℝ} {k : ℕ} {P Q : (Fin k → γ) → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ c, P c ↔ Q c) :
    eventProb μ P = eventProb μ Q := by
  classical
  unfold eventProb
  apply Finset.sum_congr rfl
  intro c _
  by_cases hp : P c
  · rw [if_pos hp, if_pos ((h c).mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp ((h c).mpr hq))]

/-- Monotonicity of the event probability. -/
lemma eventProb_mono {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a) {k : ℕ}
    {P Q : (Fin k → γ) → Prop} [DecidablePred P] [DecidablePred Q]
    (h : ∀ c, P c → Q c) : eventProb μ P ≤ eventProb μ Q := by
  classical
  unfold eventProb
  apply Finset.sum_le_sum
  intro c _
  by_cases hp : P c
  · have hq : Q c := h c hp
    rw [if_pos hp, if_pos hq]
  · rw [if_neg hp]
    by_cases hq : Q c
    · rw [if_pos hq]
      exact wordWeight_nonneg hμ c
    · rw [if_neg hq]

/-- The probability of the complement event. -/
lemma eventProb_compl {μ : γ → ℝ} (hμ : IsProbability μ) {k : ℕ}
    (P : (Fin k → γ) → Prop) [DecidablePred P] :
    eventProb μ (fun c => ¬ P c) = 1 - eventProb μ P := by
  classical
  unfold eventProb
  rw [← sum_wordWeight_eq_one (k := k) hμ.2, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : P c
  · simp [hc]
  · simp [hc]

lemma condWeight_mono {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a) {k : ℕ}
    {P Q : (Fin k → γ) → Prop} [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ c, P c → Q c) (v : Fin k) (a : γ) :
    condWeight μ P v a ≤ condWeight μ Q v a := by
  classical
  unfold condWeight
  apply Finset.sum_le_sum
  intro c _
  by_cases hP : P c
  · have hQ : Q c := hPQ c hP
    simp [hP, hQ]
  · by_cases hQ : Q c
    · simp [hP, hQ]
      exact Finset.prod_nonneg (fun i _ => hμ (c i))
    · simp [hP, hQ]

end ProbabilityBounds

section CondWeightTools

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- Congruence of the conditional weight in the event. -/
lemma condWeight_congr {μ : γ → ℝ} {P Q : (Fin k → γ) → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ c, P c ↔ Q c) (u : Fin k) (a : γ) :
    condWeight μ P u a = condWeight μ Q u a := by
  classical
  unfold condWeight
  apply Finset.sum_congr rfl
  intro c _
  have hpq : (if P c then (1 : ℝ) else 0) = (if Q c then (1 : ℝ) else 0) := by
    by_cases hp : P c
    · rw [if_pos hp, if_pos ((h c).mp hp)]
    · rw [if_neg hp, if_neg (fun hq => hp ((h c).mpr hq))]
  rw [hpq]

/-- The conditional weight of the sure event is one. -/
lemma condWeight_true {μ : γ → ℝ} (hμ : ∑ x, μ x = 1) (u : Fin k) (a : γ) :
    condWeight μ (fun _ => True) u a = 1 := by
  classical
  unfold condWeight
  let g : Fin k → γ → ℝ := fun t =>
    if t = u then (fun y => if y = a then (1 : ℝ) else 0) else μ
  have hpoint : ∀ c : Fin k → γ,
      (if c u = a then (∏ t ∈ Finset.univ.erase u, μ (c t)) else 0)
        = ∏ t : Fin k, g t (c t) := by
    intro c
    by_cases hcu : c u = a
    · rw [if_pos hcu]
      have hgu : g u (c u) = 1 := by simp [g, hcu]
      have hrest : (∏ t ∈ Finset.univ.erase u, μ (c t))
          = ∏ t ∈ Finset.univ.erase u, g t (c t) := by
        apply Finset.prod_congr rfl
        intro t ht
        have htu : t ≠ u := (Finset.mem_erase.mp ht).1
        simp [g, htu]
      rw [hrest]
      rw [← Finset.mul_prod_erase Finset.univ (fun t => g t (c t))
        (Finset.mem_univ u), hgu, one_mul]
    · rw [if_neg hcu]
      have hgu0 : g u (c u) = 0 := by simp [g, hcu]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ u) hgu0
  have hsimp : (∑ c ∈ Finset.univ.filter (fun c : Fin k → γ => c u = a),
        (∏ t ∈ Finset.univ.erase u, μ (c t))
          * (if (fun _ => (True : Prop)) c then (1 : ℝ) else 0))
      = ∑ c : Fin k → γ,
          (if c u = a then (∏ t ∈ Finset.univ.erase u, μ (c t)) else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro c _
    by_cases h : c u = a
    · rw [if_pos h, if_pos h]
      simp only [if_true, mul_one]
    · rw [if_neg h, if_neg h]
  rw [hsimp]
  simp only [hpoint]
  have hprod := Finset.sum_prod_piFinset (s := (Finset.univ : Finset γ))
    (g := fun (t : Fin k) (x : γ) => g t x)
  rw [Fintype.piFinset_univ] at hprod
  rw [hprod]
  have hgu : (∑ x : γ, g u x) = 1 := by simp [g]
  have ho : ∀ t : Fin k, t ≠ u → (∑ x : γ, g t x) = 1 := by
    intro t htu
    simp [g, htu, hμ]
  rw [← Finset.mul_prod_erase Finset.univ (fun t : Fin k => ∑ x : γ, g t x)
    (Finset.mem_univ u), hgu, one_mul]
  apply Finset.prod_eq_one
  intro t ht
  exact ho t (Finset.mem_erase.mp ht).1

end CondWeightTools

section WeightsBound

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The union of all bad pair events. -/
def BadUnion (R : PairRelations k γ) (c : Fin k → γ) : Prop :=
  ∃ p q : Fin k, p < q ∧ (c p, c q) ∉ R p q

instance badUnionDecidable (R : PairRelations k γ) : DecidablePred (BadUnion R) :=
  fun c => by
    unfold BadUnion
    infer_instance

lemma badEdge_subset_badUnion (R : PairRelations k γ) {i j : Fin k} (hij : i < j) :
    ∀ c : Fin k → γ, BadEdge R i j c → BadUnion R c := by
  intro c hc
  exact ⟨i, j, hij, hc⟩

/-- `BadUnion` and `GoodWord` are complementary. -/
lemma badUnion_compl (R : PairRelations k γ) (c : Fin k → γ) :
    BadUnion R c ↔ ¬ GoodWord R c := by
  constructor
  · rintro ⟨p, q, hpq, hbad⟩ hgood
    exact hbad (hgood p q hpq)
  · intro hnot
    by_contra hall
    apply hnot
    intro p q hpq
    by_contra hbad
    exact hall ⟨p, q, hpq, hbad⟩

/-- The two complementary conditional weights sum to one. -/
lemma condWeight_badUnion_add (R : PairRelations k γ) {μ : γ → ℝ}
    (hμ : ∑ x, μ x = 1) (u : Fin k) (a : γ) :
    condWeight μ (BadUnion R) u a + condWeight μ (GoodWord R) u a = 1 := by
  classical
  have hsplit : condWeight μ (BadUnion R) u a + condWeight μ (GoodWord R) u a
      = condWeight μ (fun c => BadUnion R c ∨ GoodWord R c) u a := by
    unfold condWeight
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hb : BadUnion R c
    · have hg : ¬ GoodWord R c := (badUnion_compl R c).mp hb
      have hbq : (if (fun _ => True : (Fin k → γ) → Prop) c then (1 : ℝ) else 0)
          = (if (BadUnion R c ∨ GoodWord R c) then (1 : ℝ) else 0) := by
        rw [if_pos trivial, if_pos (Or.inl hb)]
      simp [hb, hg]
    · by_cases hg : GoodWord R c
      · simp [hb, hg]
      · simp [hb, hg]
  rw [hsplit]
  have htrue : condWeight μ (fun c => BadUnion R c ∨ GoodWord R c) u a
      = condWeight μ (fun _ => True) u a := by
    apply condWeight_congr
    intro c
    constructor
    · intro _; trivial
    · intro _
      by_cases hg : GoodWord R c
      · exact Or.inr hg
      · exact Or.inl ((badUnion_compl R c).mpr hg)
  rw [htrue, condWeight_true hμ u a]

/-- **Lemma `lem:weights`**, consequence part: the stationarity identity bounds
every conditional bad probability by `k(1-d)`. -/
theorem weights_bound (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ)
    (hstat : ∀ a : γ, μ a ≠ 0 →
      partialD μ R a = (k : ℝ) * eventProb μ (GoodWord R)) :
    ∀ (i j : Fin k) (v : Fin k) (a : γ), i < j → (v = i ∨ v = j) →
      μ a ≠ 0 → fcond μ R i j v a
        ≤ (k : ℝ) * (1 - eventProb μ (GoodWord R)) := by
  classical
  intro i j v a hij hv ha
  have hstep1 : fcond μ R i j v a ≤ condWeight μ (BadUnion R) v a := by
    unfold fcond condProb
    rw [if_neg ha]
    exact condWeight_mono hμ.1 (badEdge_subset_badUnion R hij) v a
  have hstep2 : condWeight μ (BadUnion R) v a
      ≤ ∑ u : Fin k, condWeight μ (BadUnion R) u a := by
    have hsingle := Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin k)))
      (f := fun u => condWeight μ (BadUnion R) u a)
      (fun u _ => condWeight_nonneg hμ.1 _ u a) (Finset.mem_univ v)
    simpa using hsingle
  have hstep3 : (∑ u : Fin k, condWeight μ (BadUnion R) u a)
      = (k : ℝ) * (1 - eventProb μ (GoodWord R)) := by
    have hsum : (∑ u : Fin k, condWeight μ (BadUnion R) u a)
        = (k : ℝ) - partialD μ R a := by
      have hcomp : ∀ u : Fin k, condWeight μ (BadUnion R) u a
          = 1 - condWeight μ (GoodWord R) u a := by
        intro u
        have h := condWeight_badUnion_add R hμ.2 u a
        linarith
      simp_rw [hcomp]
      rw [Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [nsmul_eq_mul]
    rw [hsum, hstat a ha]
    ring
  calc fcond μ R i j v a
      ≤ condWeight μ (BadUnion R) v a := hstep1
    _ ≤ ∑ u : Fin k, condWeight μ (BadUnion R) u a := hstep2
    _ = (k : ℝ) * (1 - eventProb μ (GoodWord R)) := hstep3

end WeightsBound

section Stationary

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The law of total probability in the `condWeight` form. -/
lemma eventProb_eq_sum_mul_condWeight {μ : γ → ℝ} {k : ℕ}
    (P : (Fin k → γ) → Prop) [DecidablePred P] (v : Fin k) :
    eventProb μ P = ∑ a : γ, μ a * condWeight μ P v a := by
  classical
  have hstep : ∀ a : γ,
      (∑ c ∈ (Finset.univ : Finset (Fin k → γ)).filter (fun c => c v = a),
          (if P c then wordWeight μ c else (0 : ℝ)))
        = μ a * condWeight μ P v a := by
    intro a
    unfold condWeight
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨-, hcv⟩ := hc
    rw [← hcv, wordWeight,
      ← Finset.mul_prod_erase Finset.univ (fun i => μ (c i)) (Finset.mem_univ v)]
    by_cases hp : P c <;> simp [hp]
  have hpart : eventProb μ P
      = ∑ a : γ, ∑ c ∈ (Finset.univ : Finset (Fin k → γ)).filter (fun c => c v = a),
          (if P c then wordWeight μ c else (0 : ℝ)) := by
    unfold eventProb
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin k → γ)) (fun c => c v)
      (fun c => if P c then wordWeight μ c else 0)]
  rw [hpart]
  exact Finset.sum_congr rfl (fun a _ => hstep a)

/-- Homogeneity: the weighted sum of the partial derivatives is `k*d`. -/
lemma sum_mul_partialD (hk : 0 < k) {μ : γ → ℝ} (R : PairRelations k γ) :
    (∑ a : γ, μ a * partialD μ R a)
      = (k : ℝ) * eventProb μ (GoodWord R) := by
  classical
  unfold partialD
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ i : Fin k,
      (∑ a : γ, μ a * condWeight μ (GoodWord R) i a)
        = eventProb μ (GoodWord R) :=
    fun i => (eventProb_eq_sum_mul_condWeight (μ := μ) (GoodWord R) i).symm
  simp_rw [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Lemma `lem:weights`**: the stationarity of the pair-closure probability at
a maximum gives the bound `M = k(1-d)`.

The hypothesis `hstationary` is the conclusion of the weight-transfer
(maximisation) argument; the rest of the lemma is proved here. -/
theorem weights_bound_of_stationary (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ)
    (hstationary : ∀ a b : γ, μ a ≠ 0 → μ b ≠ 0 →
      partialD μ R a = partialD μ R b) :
    ∀ (i j : Fin k) (v : Fin k) (a : γ), i < j → (v = i ∨ v = j) →
      μ a ≠ 0 → fcond μ R i j v a
        ≤ (k : ℝ) * (1 - eventProb μ (GoodWord R)) := by
  classical
  -- some colour carries positive weight
  have hexists : ∃ b : γ, μ b ≠ 0 := by
    by_contra h
    push Not at h
    have hs := hμ.2
    simp [h] at hs
  obtain ⟨b0, hb0⟩ := hexists
  have hL : partialD μ R b0 = (k : ℝ) * eventProb μ (GoodWord R) := by
    have hsum := sum_mul_partialD hk R (μ := μ)
    have hconst : (∑ a : γ, μ a * partialD μ R a)
        = (∑ a : γ, μ a) * partialD μ R b0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : μ a = 0
      · simp [ha]
      · rw [hstationary a b0 ha hb0]
    rw [hconst, hμ.2, one_mul] at hsum
    exact hsum
  have hstat : ∀ a : γ, μ a ≠ 0 →
      partialD μ R a = (k : ℝ) * eventProb μ (GoodWord R) := by
    intro a ha
    rw [← hL]
    exact hstationary a b0 ha hb0
  exact weights_bound hk hμ R hstat

end Stationary

end UniformTuran
