import MathPaper.UniformTuran.Weighted
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import MathPaper.UniformTuran.Palette

/-!
# Probability on finite colour sets

This file sets up the finite probability language used in Section 3 of
"Uniform Turán densities of graph suspensions": probability laws on a finite
type, product weights on `k`-tuples, event probabilities and conditional
probabilities.
-/

namespace UniformTuran

open Finset

section Prob

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- A probability law on a finite type. -/
def IsProbability (μ : γ → ℝ) : Prop :=
  (∀ a, 0 ≤ μ a) ∧ ∑ a : γ, μ a = 1

lemma wordWeight_nonneg {k : ℕ} {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a) (c : Fin k → γ) :
    0 ≤ wordWeight μ c := by
  unfold wordWeight
  exact Finset.prod_nonneg (fun i _ => hμ (c i))

/-- The total mass of the product law on `Fin k → γ` is one. -/
lemma sum_wordWeight_eq_one {k : ℕ} {μ : γ → ℝ} (hμ : ∑ a : γ, μ a = 1) :
    ∑ c : Fin k → γ, wordWeight μ c = 1 := by
  classical
  have h := Finset.sum_prod_piFinset (s := (Finset.univ : Finset γ))
    (g := fun (_ : Fin k) (a : γ) => μ a)
  rw [Fintype.piFinset_univ] at h
  simp only [hμ, Finset.prod_const_one] at h
  simpa [wordWeight] using h
/-- Expectation of a function of one colour under the law `μ`. -/
noncomputable def expectColor (μ : γ → ℝ) (f : γ → ℝ) : ℝ :=
  ∑ a : γ, μ a * f a

/-- The probability of an event `P` on `k` independent colours with law `μ`. -/
noncomputable def eventProb (μ : γ → ℝ) {k : ℕ} (P : (Fin k → γ) → Prop) [DecidablePred P] : ℝ :=
  ∑ c : Fin k → γ, if P c then wordWeight μ c else 0

lemma eventProb_nonneg {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a) {k : ℕ}
    (P : (Fin k → γ) → Prop) [DecidablePred P] : 0 ≤ eventProb μ P := by
  unfold eventProb
  apply Finset.sum_nonneg
  intro c _
  split_ifs
  · exact wordWeight_nonneg hμ c
  · exact le_refl 0

/-- Probability of an event together with the constraint `C_v = a`, in the
un-normalised form which is a polynomial in the weights. -/
noncomputable def condWeight (μ : γ → ℝ) {k : ℕ}
    (P : (Fin k → γ) → Prop) [DecidablePred P] (v : Fin k) (a : γ) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin k → γ => c v = a),
    (∏ i ∈ Finset.univ.erase v, μ (c i)) * (if P c then (1 : ℝ) else 0)

/-- The conditional probability `Prb(P | C_v = a)`.

For the product law, the conditional probability equals the sum over all
coordinates except `v` of the product weights of those coordinates (the
`μ a` factors cancel).  On the zero-weight colours, where conditioning is
undefined, we set the value to `0`. -/
noncomputable def condProb (μ : γ → ℝ) {k : ℕ}
    (P : (Fin k → γ) → Prop) [DecidablePred P] (v : Fin k) (a : γ) : ℝ :=
  if μ a = 0 then 0 else condWeight μ P v a

/-- The law of total probability in the polynomial form:
`Prb(P) = ∑ₐ μ a · Prb(P | C_v = a)`. -/
lemma eventProb_eq_sum_mul_condProb {μ : γ → ℝ} {k : ℕ}
    (P : (Fin k → γ) → Prop) [DecidablePred P] (v : Fin k) :
    eventProb μ P = ∑ a : γ, μ a * condProb μ P v a := by
  classical
  have hstep : ∀ a : γ, (∑ c ∈ (Finset.univ : Finset (Fin k → γ)).filter (fun c => c v = a),
        (if P c then wordWeight μ c else (0 : ℝ))) = μ a * condWeight μ P v a := by
    intro a
    unfold condWeight
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mem_filter] at hc
    obtain ⟨-, hcv⟩ := hc
    rw [← hcv]
    rw [wordWeight]
    rw [← Finset.mul_prod_erase Finset.univ (fun i => μ (c i)) (Finset.mem_univ v)]
    by_cases hp : P c <;> simp [hp]
  have hpart : eventProb μ P
      = ∑ a : γ, ∑ c ∈ (Finset.univ : Finset (Fin k → γ)).filter (fun c => c v = a),
          (if P c then wordWeight μ c else (0 : ℝ)) := by
    unfold eventProb
    rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin k → γ)) (fun c => c v)
      (fun c => if P c then wordWeight μ c else 0)]
  rw [hpart]
  apply Finset.sum_congr rfl
  intro a _
  rw [hstep a]
  by_cases ha : μ a = 0
  · simp [condProb, ha]
  · simp [condProb, ha]

lemma condWeight_nonneg {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a) {k : ℕ}
    (P : (Fin k → γ) → Prop) [DecidablePred P] (v : Fin k) (a : γ) :
    0 ≤ condWeight μ P v a := by
  unfold condWeight
  apply Finset.sum_nonneg
  intro c _
  apply mul_nonneg
  · exact Finset.prod_nonneg (fun i _ => hμ (c i))
  · split_ifs <;> norm_num

end Prob


section OneVariance

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma expectColor_nonneg {ν : V → ℝ} (hν : ∀ v, 0 ≤ ν v) (f : V → ℝ)
    (hf : ∀ v, 0 ≤ f v) : 0 ≤ expectColor ν f := by
  unfold expectColor
  exact Finset.sum_nonneg (fun v _ => mul_nonneg (hν v) (hf v))

lemma expectColor_mono {ν : V → ℝ} (hν : ∀ v, 0 ≤ ν v) {f g : V → ℝ}
    (hfg : ∀ v, f v ≤ g v) : expectColor ν f ≤ expectColor ν g := by
  unfold expectColor
  apply Finset.sum_le_sum
  intro v _
  exact mul_le_mul_of_nonneg_left (hfg v) (hν v)

lemma expectColor_sub {ν : V → ℝ} (f g : V → ℝ) :
    expectColor ν (fun v => f v - g v) = expectColor ν f - expectColor ν g := by
  unfold expectColor
  simp only [mul_sub, Finset.sum_sub_distrib]

lemma expectColor_add {ν : V → ℝ} (f g : V → ℝ) :
    expectColor ν (fun v => f v + g v) = expectColor ν f + expectColor ν g := by
  unfold expectColor
  simp only [mul_add, Finset.sum_add_distrib]

lemma expectColor_const {ν : V → ℝ} (c : ℝ) (hν : ∑ v : V, ν v = 1) :
    expectColor ν (fun _ => c) = c := by
  unfold expectColor
  rw [← Finset.sum_mul, hν, one_mul]

lemma expectColor_smul {ν : V → ℝ} (c : ℝ) (f : V → ℝ) :
    expectColor ν (fun v => c * f v) = c * expectColor ν f := by
  unfold expectColor
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- **Lemma 3.2 (`lem:one-variance`)**: variance from arc-defect excess. -/
theorem one_variance {ν : V → ℝ} (hν : IsProbability ν)
    {gplus gminus x : V → ℝ} {M h η : ℝ}
    (hxdef : ∀ v, x v = min (gplus v) (gminus v))
    (hxpos : ∀ v, 0 < x v)
    (hplus_bound : ∀ v, gplus v ≤ M)
    (hminus_bound : ∀ v, gminus v ≤ M)
    (hM : 0 ≤ M) (hh : 0 ≤ h)
    (hEx : h ≤ expectColor ν x)
    (hInv : expectColor ν (fun v => (x v)⁻¹) * h ≤ 1)
    (hEplus : expectColor ν gplus = h + η)
    (hEminus : expectColor ν gminus = h + η) :
    η ≥ 0 ∧ expectColor ν (fun v => (gplus v - h) ^ 2) +
      expectColor ν (fun v => (gminus v - h) ^ 2) ≤ 4 * M * η := by
  have hνnonneg : ∀ v, 0 ≤ ν v := hν.1
  have hνsum : ∑ v : V, ν v = 1 := hν.2
  have hx_le_plus : ∀ v, x v ≤ gplus v := by
    intro v; rw [hxdef v]; exact min_le_left _ _
  have hx_le_minus : ∀ v, x v ≤ gminus v := by
    intro v; rw [hxdef v]; exact min_le_right _ _
  have hx_le_M : ∀ v, x v ≤ M := fun v => (hx_le_plus v).trans (hplus_bound v)
  -- Step 1: η ≥ 0
  have hEx_le_plus : expectColor ν x ≤ expectColor ν gplus :=
    expectColor_mono hνnonneg hx_le_plus
  have hη_nonneg : η ≥ 0 := by linarith
  -- Step 2: the inverse bound gives `E[(x-h)^2/x] ≤ X0`
  set X0 : ℝ := expectColor ν x - h with hX0
  have hX0_nonneg : 0 ≤ X0 := by rw [hX0]; linarith
  have hterm : ∀ v : V, ν v * ((x v - h) ^ 2 / x v)
      = ν v * x v + h ^ 2 * (ν v * (x v)⁻¹) - 2 * h * ν v := by
    intro v
    have hx0 : x v ≠ 0 := ne_of_gt (hxpos v)
    field_simp [hx0]
    ring
  have hcalc : expectColor ν (fun v => (x v - h) ^ 2 / x v)
      = expectColor ν x + h ^ 2 * expectColor ν (fun v => (x v)⁻¹) - 2 * h := by
    unfold expectColor
    calc
      (∑ v : V, ν v * ((x v - h) ^ 2 / x v))
          = ∑ v : V, (ν v * x v + h ^ 2 * (ν v * (x v)⁻¹) - 2 * h * ν v) := by
              apply Finset.sum_congr rfl
              intro v _
              exact hterm v
      _ = (∑ v : V, ν v * x v) + ∑ v : V, h ^ 2 * (ν v * (x v)⁻¹)
            - ∑ v : V, 2 * h * ν v := by
              rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ v : V, ν v * x v)
            + h ^ 2 * (∑ v : V, ν v * (x v)⁻¹) - 2 * h * (∑ v : V, ν v) := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ v : V, ν v * x v)
            + h ^ 2 * (∑ v : V, ν v * (x v)⁻¹) - 2 * h := by
              rw [hνsum]
              ring
  have h_inv_bound : h ^ 2 * expectColor ν (fun v => (x v)⁻¹) ≤ h := by
    have := mul_le_mul_of_nonneg_left hInv hh
    nlinarith
  have h_sq_inv : expectColor ν (fun v => (x v - h) ^ 2 / x v) ≤ X0 := by
    rw [hcalc, hX0]
    linarith
  -- Step 3: since x ≤ M, E[(x-h)^2] ≤ M X0
  have hpoint1 : ∀ v : V, (x v - h) ^ 2 ≤ M * ((x v - h) ^ 2 / x v) := by
    intro v
    have hx0 := hxpos v
    have hsq : 0 ≤ (x v - h) ^ 2 := sq_nonneg _
    have hxM := hx_le_M v
    have hmul : (x v - h) ^ 2 * x v ≤ M * (x v - h) ^ 2 := by nlinarith
    have hrew : M * ((x v - h) ^ 2 / x v) = (M * (x v - h) ^ 2) / x v := by ring
    rw [hrew, le_div_iff₀ hx0]
    exact hmul
  have h_sq_x : expectColor ν (fun v => (x v - h) ^ 2) ≤ M * X0 := by
    have hmono : expectColor ν (fun v => (x v - h) ^ 2)
        ≤ expectColor ν (fun v => M * ((x v - h) ^ 2 / x v)) := by
      apply expectColor_mono hνnonneg
      intro v
      exact hpoint1 v
    rw [expectColor_smul] at hmono
    calc expectColor ν (fun v => (x v - h) ^ 2)
        ≤ M * expectColor ν (fun v => (x v - h) ^ 2 / x v) := hmono
      _ ≤ M * X0 := mul_le_mul_of_nonneg_left h_sq_inv hM
  -- Step 4: compare g± with x
  have hdelta_plus : expectColor ν (fun v => (gplus v - h) ^ 2)
      ≤ 2 * M * η := by
    have hpoint : ∀ v : V, (gplus v - h) ^ 2 - (x v - h) ^ 2
        ≤ 2 * M * (gplus v - x v) := by
      intro v
      have hgx : x v ≤ gplus v := hx_le_plus v
      have hgM := hplus_bound v
      have hxM := hx_le_M v
      have hdiff : (gplus v - h) ^ 2 - (x v - h) ^ 2
          = (gplus v - x v) * (gplus v + x v - 2 * h) := by ring
      rw [hdiff]
      have hnonneg : 0 ≤ gplus v - x v := by linarith
      have hfac : gplus v + x v - 2 * h ≤ 2 * M := by nlinarith
      nlinarith
    have hsum : expectColor ν (fun v => (gplus v - h) ^ 2)
        ≤ expectColor ν (fun v => (x v - h) ^ 2)
          + 2 * M * (expectColor ν gplus - expectColor ν x) := by
      have h1 : expectColor ν (fun v => (gplus v - h) ^ 2)
          ≤ expectColor ν (fun v => (x v - h) ^ 2 + 2 * M * (gplus v - x v)) := by
        apply expectColor_mono hνnonneg
        intro v
        have := hpoint v
        linarith
      have h2 : expectColor ν (fun v => (x v - h) ^ 2 + 2 * M * (gplus v - x v))
          = expectColor ν (fun v => (x v - h) ^ 2) + 2 * M * (expectColor ν gplus - expectColor ν x) := by
        rw [expectColor_add, expectColor_smul]
        congr 1
        rw [← expectColor_sub]
      linarith
    have hx_exp : expectColor ν x = h + X0 := by linarith
    rw [hEplus, hx_exp] at hsum
    nlinarith [hsum, hM, hX0_nonneg]
  have hdelta_minus : expectColor ν (fun v => (gminus v - h) ^ 2)
      ≤ 2 * M * η := by
    have hpoint : ∀ v : V, (gminus v - h) ^ 2 - (x v - h) ^ 2
        ≤ 2 * M * (gminus v - x v) := by
      intro v
      have hgx : x v ≤ gminus v := hx_le_minus v
      have hgM := hminus_bound v
      have hxM := hx_le_M v
      have hdiff : (gminus v - h) ^ 2 - (x v - h) ^ 2
          = (gminus v - x v) * (gminus v + x v - 2 * h) := by ring
      rw [hdiff]
      have hnonneg : 0 ≤ gminus v - x v := by linarith
      have hfac : gminus v + x v - 2 * h ≤ 2 * M := by nlinarith
      nlinarith
    have hsum : expectColor ν (fun v => (gminus v - h) ^ 2)
        ≤ expectColor ν (fun v => (x v - h) ^ 2)
          + 2 * M * (expectColor ν gminus - expectColor ν x) := by
      have h1 : expectColor ν (fun v => (gminus v - h) ^ 2)
          ≤ expectColor ν (fun v => (x v - h) ^ 2 + 2 * M * (gminus v - x v)) := by
        apply expectColor_mono hνnonneg
        intro v
        have := hpoint v
        linarith
      have h2 : expectColor ν (fun v => (x v - h) ^ 2 + 2 * M * (gminus v - x v))
          = expectColor ν (fun v => (x v - h) ^ 2) + 2 * M * (expectColor ν gminus - expectColor ν x) := by
        rw [expectColor_add, expectColor_smul]
        congr 1
        rw [← expectColor_sub]
      linarith
    have hx_exp : expectColor ν x = h + X0 := by linarith
    rw [hEminus, hx_exp] at hsum
    nlinarith [hsum, hM, hX0_nonneg]
  constructor
  · exact hη_nonneg
  · linarith

/-- The one-variance lemma when positivity and upper bounds are only known on
the positive support of `ν`.  At zero-weight vertices we replace the two
defect functions by the constant `M`; this changes no expectation. -/
theorem one_variance_on_support {ν : V → ℝ} (hν : IsProbability ν)
    {gplus gminus x : V → ℝ} {M h η : ℝ}
    (hxdef : ∀ v, x v = min (gplus v) (gminus v))
    (hxpos : ∀ v, ν v ≠ 0 → 0 < x v)
    (hplus_bound : ∀ v, ν v ≠ 0 → gplus v ≤ M)
    (hminus_bound : ∀ v, ν v ≠ 0 → gminus v ≤ M)
    (hM : 0 ≤ M) (hh : 0 ≤ h)
    (hEx : h ≤ expectColor ν x)
    (hInv : expectColor ν (fun v => (x v)⁻¹) * h ≤ 1)
    (hEplus : expectColor ν gplus = h + η)
    (hEminus : expectColor ν gminus = h + η) :
    η ≥ 0 ∧ expectColor ν (fun v => (gplus v - h) ^ 2) +
      expectColor ν (fun v => (gminus v - h) ^ 2) ≤ 4 * M * η := by
  have hMpos : 0 < M := by
    rcases lt_or_eq_of_le hM with hlt | hzero
    · exact hlt
    · exfalso
      have hex : ∃ v, ν v ≠ 0 := by
        by_contra h
        push_neg at h
        have hs := hν.2
        simp [h] at hs
      obtain ⟨v, hv⟩ := hex
      have hxv := hxpos v hv
      have hx_le : x v ≤ gplus v := by
        rw [hxdef v]
        exact min_le_left _ _
      have hbound := hplus_bound v hv
      linarith
  let gp : V → ℝ := fun v => if ν v = 0 then M else gplus v
  let gm : V → ℝ := fun v => if ν v = 0 then M else gminus v
  let xx : V → ℝ := fun v => min (gp v) (gm v)
  have hxdef' : ∀ v, xx v = min (gp v) (gm v) := fun _ => rfl
  have hxpos' : ∀ v, 0 < xx v := by
    intro v
    by_cases hv : ν v = 0
    · have hxx : xx v = M := by simp [xx, gp, gm, hv]
      rw [hxx]
      exact hMpos
    · have hxx : xx v = x v := by simp [xx, gp, gm, hv, hxdef v]
      rw [hxx]
      exact hxpos v hv
  have hplus_bound' : ∀ v, gp v ≤ M := by
    intro v
    by_cases hv : ν v = 0
    · simp [gp, hv]
    · have hg : gp v = gplus v := by simp [gp, hv]
      rw [hg]
      exact hplus_bound v hv
  have hminus_bound' : ∀ v, gm v ≤ M := by
    intro v
    by_cases hv : ν v = 0
    · simp [gm, hv]
    · have hg : gm v = gminus v := by simp [gm, hv]
      rw [hg]
      exact hminus_bound v hv
  have hgp_exp : expectColor ν gp = expectColor ν gplus := by
    unfold expectColor
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : ν v = 0 <;> simp [gp, hv]
  have hgm_exp : expectColor ν gm = expectColor ν gminus := by
    unfold expectColor
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : ν v = 0 <;> simp [gm, hv]
  have hxx_exp : expectColor ν xx = expectColor ν x := by
    unfold expectColor
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : ν v = 0
    · simp [xx, gp, gm, hv]
    · simp [xx, gp, gm, hv, hxdef v]
  have hxx_inv_exp : expectColor ν (fun v => (xx v)⁻¹)
      = expectColor ν (fun v => (x v)⁻¹) := by
    unfold expectColor
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : ν v = 0
    · simp [xx, gp, gm, hv]
    · simp [xx, gp, gm, hv, hxdef v]
  have hEx' : h ≤ expectColor ν xx := by rw [hxx_exp]; exact hEx
  have hInv' : expectColor ν (fun v => (xx v)⁻¹) * h ≤ 1 := by
    rw [hxx_inv_exp]
    exact hInv
  have hEplus' : expectColor ν gp = h + η := by rw [hgp_exp]; exact hEplus
  have hEminus' : expectColor ν gm = h + η := by rw [hgm_exp]; exact hEminus
  have hmain := one_variance hν hxdef' hxpos' hplus_bound' hminus_bound' hM hh
    hEx' hInv' hEplus' hEminus'
  have hsqp : expectColor ν (fun v => (gp v - h) ^ 2)
      = expectColor ν (fun v => (gplus v - h) ^ 2) := by
    unfold expectColor
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : ν v = 0 <;> simp [gp, hv]
  have hsqm : expectColor ν (fun v => (gm v - h) ^ 2)
      = expectColor ν (fun v => (gminus v - h) ^ 2) := by
    unfold expectColor
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : ν v = 0 <;> simp [gm, hv]
  rw [← hsqp, ← hsqm]
  exact hmain

end OneVariance

end UniformTuran
