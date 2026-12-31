import MathPaper.UniformTuran.Forest

/-!
# Perturbing a weight vector

We expand `∏ i, (μ (c i) + t * v (c i))` in powers of `t`.  This is the
algebraic input for the weight-transfer (maximisation) step of
Lemma `lem:weights`.
-/

namespace UniformTuran

open Finset

section ProdExpansion

variable {k : ℕ} {γ : Type*} [Fintype γ]

/-- Expansion of a perturbed product in powers of `t`: the coefficient of
`t^0` uses `μ` on the whole index set, and the other coefficients are indexed
by the set of positions where the perturbation is used. -/
lemma prod_perturb_eq (μ v : γ → ℝ) (c : Fin k → γ) (t : ℝ) :
    (∏ i, (μ (c i) + t * v (c i)))
      = ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
          (∏ i ∈ T, μ (c i))
            * (t ^ (Finset.univ \ T).card * ∏ i ∈ Finset.univ \ T, v (c i)) := by
  classical
  rw [Finset.prod_add (fun i : Fin k => μ (c i)) (fun i : Fin k => t * v (c i))
    (Finset.univ : Finset (Fin k))]
  apply Finset.sum_congr rfl
  intro T _
  congr 1
  rw [Finset.prod_mul_distrib, Finset.prod_const]

end ProdExpansion

section WeightedExpansion

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The perturbed weighted density, expanded in powers of `t`. -/
lemma weightedDensity_perturb_eq (μ v : γ → ℝ) (R : PairRelations k γ) (t : ℝ) :
    weightedDensity (fun x => μ x + t * v x) (closurePalette R)
      = ∑ T ∈ (Finset.univ : Finset (Fin k)).powerset,
          t ^ (Finset.univ \ T).card *
            (∑ c ∈ (closurePalette R).allowed,
              (∏ i ∈ T, μ (c i)) * ∏ i ∈ Finset.univ \ T, v (c i)) := by
  classical
  unfold weightedDensity wordWeight
  simp_rw [prod_perturb_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The coefficient of `t^0` is the unperturbed density. -/
lemma coeff_zero_eq (μ v : γ → ℝ) (R : PairRelations k γ) :
    (∑ c ∈ (closurePalette R).allowed,
        (∏ i ∈ (Finset.univ : Finset (Fin k)), μ (c i))
          * ∏ i ∈ Finset.univ \ (Finset.univ : Finset (Fin k)), v (c i))
      = weightedDensity μ (closurePalette R) := by
  classical
  unfold weightedDensity wordWeight
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sdiff_self, Finset.prod_empty, mul_one]

end WeightedExpansion

section FirstCoefficient

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- A sum over an allowed set with an indicator of `c i = x` is the
conditional weight of `c ∈ A` at `i` and `x`. -/
lemma sum_allowed_indicator_eq_condWeight (μ : γ → ℝ)
    (A : Finset (Fin k → γ)) (i : Fin k) (x : γ) :
    (∑ c ∈ A, (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, μ (c j))
        * (if c i = x then (1 : ℝ) else 0))
      = condWeight μ (fun c => c ∈ A) i x := by
  classical
  unfold condWeight
  rw [Finset.sum_filter]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_filter]
  have hfilter : (Finset.univ.filter (fun c : Fin k → γ => c i = x)).filter
      (fun c => c ∈ A) = A.filter (fun c => c i = x) := by
    ext c
    simp [Finset.mem_filter, and_comm]
  rw [hfilter]

/-- If `v` takes values `1` at `b` and `-1` at `a` (and is zero elsewhere),
then the sum of the coefficients of `t^1` is `∂_b d - ∂_a d`. -/
lemma sum_coeff_one_eq {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (R : PairRelations k γ) {a b : γ} (hab : a ≠ b)
    (v : γ → ℝ) (hv : ∀ x, v x = (if x = b then 1 else if x = a then -1 else 0)) :
    (∑ i : Fin k, ∑ c ∈ (closurePalette R).allowed,
        (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, μ (c j))
          * (∏ j ∈ Finset.univ \ ((Finset.univ : Finset (Fin k)).erase i), v (c j)))
      = partialD μ R b - partialD μ R a := by
  classical
  have hstep : ∀ i : Fin k,
      (∑ c ∈ (closurePalette R).allowed,
          (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, μ (c j))
            * (∏ j ∈ Finset.univ \ ((Finset.univ : Finset (Fin k)).erase i), v (c j)))
        = condWeight μ (fun c => c ∈ (closurePalette R).allowed) i b
          - condWeight μ (fun c => c ∈ (closurePalette R).allowed) i a := by
    intro i
    have hsdiff : (Finset.univ : Finset (Fin k)) \ (Finset.univ.erase i) = {i} := by
      ext j
      simp [Finset.mem_erase]
    have hpt : ∀ c : Fin k → γ,
        (∏ j ∈ Finset.univ \ ((Finset.univ : Finset (Fin k)).erase i), v (c j))
          = (if c i = b then (1 : ℝ) else if c i = a then -1 else 0) := by
      intro c
      rw [hsdiff, Finset.prod_singleton, hv]
    have hind : ∀ c : Fin k → γ,
        (if c i = b then (1 : ℝ) else if c i = a then -1 else 0)
          = (if c i = b then (1 : ℝ) else 0)
            - (if c i = a then (1 : ℝ) else 0) := by
      intro c
      by_cases hb : c i = b
      · have ha : ¬ c i = a := fun h => hab (hb.symm.trans h).symm
        simp only [if_pos hb, if_neg ha]
        norm_num
      · by_cases ha : c i = a
        · simp only [if_neg hb, if_pos ha]
          norm_num
        · simp only [if_neg hb, if_neg ha]
          norm_num
    simp_rw [hpt, hind]
    have hsub : ∀ c : Fin k → γ,
        (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, μ (c j))
          * ((if c i = b then (1 : ℝ) else 0) - (if c i = a then (1 : ℝ) else 0))
        = (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, μ (c j))
            * (if c i = b then (1 : ℝ) else 0)
          - (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, μ (c j))
            * (if c i = a then (1 : ℝ) else 0) := by
      intro c
      ring
    simp_rw [hsub, Finset.sum_sub_distrib]
    rw [sum_allowed_indicator_eq_condWeight μ (closurePalette R).allowed i b,
      sum_allowed_indicator_eq_condWeight μ (closurePalette R).allowed i a]
  calc
    (∑ i : Fin k, ∑ c ∈ (closurePalette R).allowed,
        (∏ j ∈ (Finset.univ : Finset (Fin k)).erase i, μ (c j))
          * (∏ j ∈ Finset.univ \ ((Finset.univ : Finset (Fin k)).erase i), v (c j)))
        = ∑ i : Fin k, (condWeight μ (fun c => c ∈ (closurePalette R).allowed) i b
            - condWeight μ (fun c => c ∈ (closurePalette R).allowed) i a) :=
          Finset.sum_congr rfl (fun i _ => hstep i)
    _ = partialD μ R b - partialD μ R a := by
          unfold partialD
          rw [Finset.sum_sub_distrib]
          congr 1
          · apply Finset.sum_congr rfl
            intro i _
            exact condWeight_congr (fun c => mem_pairClosure_iff_good R c) i b
          · apply Finset.sum_congr rfl
            intro i _
            exact condWeight_congr (fun c => mem_pairClosure_iff_good R c) i a

end FirstCoefficient

end UniformTuran
