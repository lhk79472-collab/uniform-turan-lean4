import MathPaper.UniformTuran.Perturb
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Stationarity at a maximal weight

Here we combine the perturbation expansion with the elementary one-variable
calculus fact that a local maximum of a differentiable function has zero
derivative.  This completes the weight-transfer step of Lemma `lem:weights`.
-/

namespace UniformTuran

open Finset
open Filter Topology

section Monomial

lemma hasDerivAt_monomial_zero (e : ℕ) (A : ℝ) :
    HasDerivAt (fun t : ℝ => t ^ e * A) (if e = 1 then A else 0) 0 := by
  have h := (hasDerivAt_pow e (0 : ℝ)).mul_const A
  convert h using 1
  by_cases he : e = 1
  · subst e
    simp
  · have hzero : (e : ℝ) * (0 : ℝ) ^ (e - 1) * A = 0 := by
      rcases Nat.eq_zero_or_pos e with rfl | hpos
      · simp
      · have hge : 2 ≤ e := by omega
        have hne : e - 1 ≠ 0 := by omega
        simp [zero_pow hne]
    simp [he, hzero]

lemma hasDerivAt_sum_powers_zero {ι : Type*} (S : Finset ι)
    (e : ι → ℕ) (A : ι → ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i ∈ S, t ^ (e i) * A i)
      (∑ i ∈ S, if e i = 1 then A i else 0) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))
  | insert a s ha ih =>
      have h1 := hasDerivAt_monomial_zero (e a) (A a)
      have h2 := ih
      have h := h1.add h2
      convert h using 1
      · funext t
        simp [Finset.sum_insert ha]
      · rw [Finset.sum_insert ha]

end Monomial

section Stationarity

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The coefficient attached to a subset `T` in the perturbation expansion. -/
noncomputable def perturbCoeff (μ v : γ → ℝ) (R : PairRelations k γ)
    (T : Finset (Fin k)) : ℝ :=
  ∑ c ∈ (closurePalette R).allowed,
    (∏ i ∈ T, μ (c i)) * ∏ i ∈ Finset.univ \ T, v (c i)

/-- The derivative at zero of the perturbed weighted density. -/
lemma hasDerivAt_weightedDensity_perturb (μ v : γ → ℝ) (R : PairRelations k γ) :
    HasDerivAt (fun t : ℝ => weightedDensity (fun x => μ x + t * v x)
        (closurePalette R))
      (∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
        if (Finset.univ \ T).card = 1 then perturbCoeff μ v R T else 0) 0 := by
  have h := hasDerivAt_sum_powers_zero
    (Finset.univ : Finset (Fin k)).powerset
    (fun T : Finset (Fin k) => (Finset.univ \ T).card)
    (fun T => perturbCoeff μ v R T)
  convert h using 1
  funext t
  rw [weightedDensity_perturb_eq]
  rfl

/-- The unique singleton complement identity: summing over subsets with a
one-element complement equals summing over the erased position. -/
lemma sum_card_one_complement {M : Type*} [AddCommMonoid M] {k : ℕ}
    (F : Finset (Fin k) → M) :
    (∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
        if (Finset.univ \ T).card = 1 then F T else 0)
      = ∑ i : Fin k, F (Finset.univ.erase i) := by
  classical
  have hdiff : ∀ i : Fin k,
      (Finset.univ : Finset (Fin k)) \ (Finset.univ.erase i) = {i} := by
    intro i
    ext j
    simp [Finset.mem_erase]
  have hfilt : (Finset.univ : Finset (Fin k)).powerset.filter
      (fun T => (Finset.univ \ T).card = 1)
      = Finset.univ.image (fun i : Fin k => (Finset.univ : Finset (Fin k)).erase i) := by
    ext T
    constructor
    · intro hT
      rw [Finset.mem_filter, Finset.mem_powerset] at hT
      have hTc : (Finset.univ \ T).card = 1 := hT.2
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hTc
      have hi_not_T : i ∉ T := by
        have : i ∈ (Finset.univ : Finset (Fin k)) \ T := by
          rw [hi]
          simp
        exact (Finset.mem_sdiff.mp this).2
      refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
      symm
      apply Finset.ext
      intro x
      constructor
      · intro hxT
        rw [Finset.mem_erase]
        exact ⟨fun hxi => hi_not_T (hxi ▸ hxT), Finset.mem_univ _⟩
      · intro hx
        rw [Finset.mem_erase] at hx
        by_contra hxnot
        have hxmem : x ∈ (Finset.univ : Finset (Fin k)) \ T :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxnot⟩
        rw [hi] at hxmem
        simp at hxmem
        exact hx.1 hxmem
    · intro hT
      rw [Finset.mem_image] at hT
      obtain ⟨i, _, rfl⟩ := hT
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [hdiff i]
      simp
  rw [← Finset.sum_filter]
  rw [hfilt, Finset.sum_image]
  intro i _ j _ hij
  by_contra hne
  dsimp only at hij
  have hmem : i ∈ (Finset.univ : Finset (Fin k)).erase j := by
    rw [Finset.mem_erase]
    exact ⟨hne, Finset.mem_univ _⟩
  have hmem' : i ∈ (Finset.univ : Finset (Fin k)).erase i := by
    rw [hij]
    exact hmem
  simp at hmem'

/-- **Stationarity at a maximum**: if `μ` maximises the pair-closure density
over probability laws, then all partial derivatives on the support are equal. -/
theorem stationary_of_isMax (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ)
    (hmax : ∀ ν : γ → ℝ, IsProbability ν →
      weightedDensity ν (closurePalette R)
        ≤ weightedDensity μ (closurePalette R))
    {a b : γ} (ha : μ a ≠ 0) (hb : μ b ≠ 0) :
    partialD μ R a = partialD μ R b := by
  classical
  by_cases hab : a = b
  · subst b
    rfl
  -- perturbation direction `v = 1_b - 1_a`
  let v : γ → ℝ := fun x => if x = b then 1 else if x = a then -1 else 0
  have hv : ∀ x, v x = (if x = b then 1 else if x = a then -1 else 0) := fun _ => rfl
  let F : ℝ → ℝ := fun t => weightedDensity (fun x => μ x + t * v x)
    (closurePalette R)
  -- `0` is a local maximum of `F`
  have ha_pos : 0 < μ a := by
    rcases (hμ.1 a).lt_or_eq with h | h
    · exact h
    · exact absurd h.symm ha
  have hb_pos : 0 < μ b := by
    rcases (hμ.1 b).lt_or_eq with h | h
    · exact h
    · exact absurd h.symm hb
  let δ : ℝ := min (μ a) (μ b) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hloc : IsLocalMax F 0 := by
    rw [IsLocalMax]
    have hball : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) :=
      Metric.ball_mem_nhds 0 hδ
    filter_upwards [hball] with t ht
    have ht_abs : |t| < δ := by
      rwa [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have ht_upper : t < δ := (lt_of_le_of_lt (le_abs_self t) ht_abs)
    have ht_lower : -t < δ := lt_of_le_of_lt (neg_le_abs t) ht_abs
    have hprob : IsProbability (fun x => μ x + t * v x) := by
      constructor
      · intro x
        by_cases hxb : x = b
        · subst x
          have hv1 : v b = 1 := by simp [v]
          dsimp only
          rw [hv1]
          have : -t < δ := ht_lower
          dsimp [δ] at this
          have hmin := min_le_right (μ a) (μ b)
          nlinarith
        · by_cases hxa : x = a
          · subst x
            have hv1 : v a = -1 := by simp [v, hxb]
            dsimp only
            rw [hv1]
            have : t < δ := ht_upper
            dsimp [δ] at this
            have hmin := min_le_left (μ a) (μ b)
            nlinarith
          · have hv0 : v x = 0 := by simp [v, hxb, hxa]
            dsimp only
            rw [hv0]
            simpa using hμ.1 x
      · have hvsum : (∑ x : γ, v x) = 0 := by
          dsimp [v]
          have hsplit : ∀ x : γ,
              (if x = b then (1 : ℝ) else if x = a then -1 else 0)
                = (if x = b then (1 : ℝ) else 0)
                  - (if x = a then (1 : ℝ) else 0) := by
            intro x
            by_cases hx : x = b
            · have hne : x ≠ a := fun h => hab (hx.symm.trans h).symm
              simp only [if_pos hx, if_neg hne]
              norm_num
            · by_cases h2 : x = a
              · simp only [if_neg hx, if_pos h2]
                norm_num
              · simp only [if_neg hx, if_neg h2]
                norm_num
          simp_rw [hsplit]
          rw [Finset.sum_sub_distrib]
          have hb' : (∑ x : γ, if x = b then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_ite_eq']
            simp
          have ha' : (∑ x : γ, if x = a then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_ite_eq']
            simp
          rw [hb', ha']
          norm_num
        have : (∑ x : γ, (μ x + t * v x)) = 1 + t * (∑ x, v x) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [hμ.2]
        rw [this, hvsum, mul_zero, add_zero]
    calc F t ≤ weightedDensity μ (closurePalette R) := hmax _ hprob
      _ = F 0 := by
        dsimp [F]
        simp
  have hderiv := hasDerivAt_weightedDensity_perturb (μ := μ) (v := v) R
  have hzero := hloc.hasDerivAt_eq_zero hderiv
  -- identify the derivative with `∂_b d - ∂_a d`
  let S0 := ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
    if (Finset.univ \ T).card = 1 then perturbCoeff μ v R T else 0
  have hS : S0 = ∑ i : Fin k,
      (∑ c ∈ (closurePalette R).allowed,
        (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, μ (c j))
          * (∏ j ∈ Finset.univ \ ((Finset.univ : Finset (Fin k)).erase i), v (c j))) := by
    dsimp [S0]
    rw [sum_card_one_complement]
    apply Finset.sum_congr rfl
    intro i _
    unfold perturbCoeff
    apply Finset.sum_congr rfl
    intro c _
    congr 1
  have hS' : S0 = partialD μ R b - partialD μ R a := by
    rw [hS]
    exact sum_coeff_one_eq μ R hab v hv
  have hzeroS : S0 = 0 := by simpa [S0] using hzero
  rw [hS'] at hzeroS
  linarith

end Stationarity

section FullWeightsLemma

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- **Lemma `lem:weights`** in the maximisation form: after choosing a
probability law maximising the pair-closure density, every conditional bad
probability is bounded by `k(1-d)`. -/
theorem weights_bound_of_isMax (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ)
    (hmax : ∀ ν : γ → ℝ, IsProbability ν →
      weightedDensity ν (closurePalette R)
        ≤ weightedDensity μ (closurePalette R)) :
    ∀ (i j : Fin k) (v : Fin k) (a : γ), i < j → (v = i ∨ v = j) →
      μ a ≠ 0 → fcond μ R i j v a
        ≤ (k : ℝ) * (1 - eventProb μ (GoodWord R)) := by
  apply weights_bound_of_stationary hk hμ R
  intro a b ha hb
  exact stationary_of_isMax hk hμ R hmax ha hb

end FullWeightsLemma

end UniformTuran
