import MathPaper.UniformTuran.ForestTaylorExpansion

/-!
# Conditioning a leaf edge on its neighbour

If a function `F` is independent of the leaf coordinate `j`, then the
centered kernel `Z_{ij}` can be integrated over `j`, replacing it by the
conditional residual `f_{ij}^i(C_i) - h`.  The mirrored statement integrates
over `i` and uses `f_{ij}^j`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- A real-valued function on colourings is independent of coordinate `j`. -/
def IndepOfCoordFun (j : Fin k) (F : (Fin k → γ) → ℝ) : Prop :=
  ∀ (r : {t : Fin k // t ≠ j} → γ) (b b' : γ),
    F (splitCoord j (r, b)) = F (splitCoord j (r, b'))

set_option maxHeartbeats 1000000 in
lemma expectWord_centeredBad_mul_indep_right [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {i j : Fin k} (hij : i ≠ j)
    {h : ℝ} {F : (Fin k → γ) → ℝ} (hF : IndepOfCoordFun j F) :
    expectWord μ (fun c => centeredBad R i j h c * F c)
      = expectWord μ (fun c => (fcond μ R i j i (c i) - h) * F c) := by
  classical
  let b0 : γ := Classical.arbitrary γ
  unfold expectWord
  rw [sum_splitCoord j, sum_splitCoord j]
  apply Finset.sum_congr rfl
  intro r _
  let a : γ := r ⟨i, hij⟩
  let q : ℝ := ∏ t : {t : Fin k // t ≠ j}, μ (r t)
  let Fr : ℝ := F (splitCoord j (r, b0))
  have hFr : ∀ b : γ, F (splitCoord j (r, b)) = Fr := fun b => hF r b b0
  have ha : ∀ b : γ, (splitCoord j (r, b)) i = a := by
    intro b
    simp [a, splitCoord, hij]
  have hbj : ∀ b : γ, (splitCoord j (r, b)) j = b := by
    intro b
    simp [splitCoord]
  have hw : ∀ b : γ, wordWeight μ (splitCoord j (r, b)) = μ b * q :=
    fun b => wordWeight_splitCoord μ j r b
  by_cases hqa : μ a = 0
  · have hq0 : q = 0 := by
      dsimp [q]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨i, hij⟩) hqa
    have hlhs : (∑ b : γ, wordWeight μ (splitCoord j (r, b)) *
        (centeredBad R i j h (splitCoord j (r, b)) * F (splitCoord j (r, b)))) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      rw [hw b, hq0]
      ring
    have hrhs : (∑ b : γ, wordWeight μ (splitCoord j (r, b)) *
        ((fcond μ R i j i (splitCoord j (r, b) i) - h) *
          F (splitCoord j (r, b)))) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      rw [hw b, hq0]
      ring
    rw [hlhs, hrhs]
  · have hcond : condWeight μ (BadEdge R i j) i a = fcond μ R i j i a := by
      unfold fcond condProb
      rw [if_neg hqa]
    have hsumZ : (∑ b : γ, μ b * centeredBad R i j h (splitCoord j (r, b)))
        = fcond μ R i j i a - h := by
      have h1 : (∑ b : γ, μ b * centeredBad R i j h (splitCoord j (r, b)))
          = (∑ b : γ, μ b * (if BadEdge R i j (splitCoord j (r, b))
                then (1 : ℝ) else 0)) - h := by
        calc
          (∑ b : γ, μ b * centeredBad R i j h (splitCoord j (r, b)))
              = ∑ b : γ, (μ b * (if BadEdge R i j (splitCoord j (r, b))
                    then (1 : ℝ) else 0) - μ b * h) := by
                  apply Finset.sum_congr rfl
                  intro b _
                  unfold centeredBad
                  ring
          _ = (∑ b : γ, μ b * (if BadEdge R i j (splitCoord j (r, b))
                    then (1 : ℝ) else 0)) - ∑ b : γ, μ b * h := by
                  rw [Finset.sum_sub_distrib]
          _ = (∑ b : γ, μ b * (if BadEdge R i j (splitCoord j (r, b))
                    then (1 : ℝ) else 0)) - h := by
                  rw [← Finset.sum_mul, hμ.2, one_mul]
      have hsumBad : (∑ b : γ, μ b * (if BadEdge R i j (splitCoord j (r, b))
            then (1 : ℝ) else 0)) = condWeight μ (BadEdge R i j) i a := by
        rw [condWeight_bad_left μ hμ.2 R hij a]
        apply Finset.sum_congr rfl
        intro b _
        have hbi := ha b
        by_cases hmem : (a, b) ∈ R i j
        · have hnb : ¬ BadEdge R i j (splitCoord j (r, b)) := by
            unfold BadEdge
            rw [hbi, hbj b]
            exact not_not.mpr hmem
          simp [hmem, hnb]
        · have hnb : BadEdge R i j (splitCoord j (r, b)) := by
            unfold BadEdge
            rw [hbi, hbj b]
            exact hmem
          simp [hmem, hnb]
      rw [h1, hsumBad, hcond]
    calc
      (∑ b : γ, wordWeight μ (splitCoord j (r, b)) *
          (centeredBad R i j h (splitCoord j (r, b)) * F (splitCoord j (r, b))))
          = ∑ b : γ, (μ b * q) * (centeredBad R i j h (splitCoord j (r, b)) * Fr) := by
              apply Finset.sum_congr rfl
              intro b _
              rw [hw b, hFr b]
      _ = q * Fr * (∑ b : γ, μ b * centeredBad R i j h (splitCoord j (r, b))) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
      _ = q * Fr * (fcond μ R i j i a - h) := by rw [hsumZ]
      _ = ∑ b : γ, (μ b * q) *
            ((fcond μ R i j i ((splitCoord j (r, b)) i)) - h) *
            F (splitCoord j (r, b)) := by
              have hR : (∑ b : γ, (μ b * q) *
                  ((fcond μ R i j i ((splitCoord j (r, b)) i)) - h) *
                  F (splitCoord j (r, b)))
                  = q * Fr * (fcond μ R i j i a - h) := by
                calc
                  (∑ b : γ, (μ b * q) *
                      ((fcond μ R i j i ((splitCoord j (r, b)) i)) - h) *
                      F (splitCoord j (r, b)))
                      = ∑ b : γ, μ b * (q * Fr * (fcond μ R i j i a - h)) := by
                          apply Finset.sum_congr rfl
                          intro b _
                          rw [ha b, hFr b]
                          ring
                  _ = (∑ b : γ, μ b) * (q * Fr * (fcond μ R i j i a - h)) := by
                          rw [Finset.sum_mul]
                  _ = q * Fr * (fcond μ R i j i a - h) := by rw [hμ.2, one_mul]
              rw [hR]
      _ = ∑ b : γ, wordWeight μ (splitCoord j (r, b)) *
            (((fcond μ R i j i ((splitCoord j (r, b)) i)) - h) *
              F (splitCoord j (r, b))) := by
              apply Finset.sum_congr rfl
              intro b _
              simp [hw b]
              ring

set_option maxHeartbeats 1000000 in
lemma expectWord_centeredBad_mul_indep_left [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {i j : Fin k} (hij : i ≠ j)
    {h : ℝ} {F : (Fin k → γ) → ℝ} (hF : IndepOfCoordFun i F) :
    expectWord μ (fun c => centeredBad R i j h c * F c)
      = expectWord μ (fun c => (fcond μ R i j j (c j) - h) * F c) := by
  classical
  let b0 : γ := Classical.arbitrary γ
  unfold expectWord
  rw [sum_splitCoord i, sum_splitCoord i]
  apply Finset.sum_congr rfl
  intro r _
  let a : γ := r ⟨j, hij.symm⟩
  let q : ℝ := ∏ t : {t : Fin k // t ≠ i}, μ (r t)
  let Fr : ℝ := F (splitCoord i (r, b0))
  have hFr : ∀ b : γ, F (splitCoord i (r, b)) = Fr := fun b => hF r b b0
  have ha : ∀ b : γ, (splitCoord i (r, b)) j = a := by
    intro b
    simp [a, splitCoord, hij.symm]
  have hbi : ∀ b : γ, (splitCoord i (r, b)) i = b := by
    intro b
    simp [splitCoord]
  have hw : ∀ b : γ, wordWeight μ (splitCoord i (r, b)) = μ b * q :=
    fun b => wordWeight_splitCoord μ i r b
  by_cases hqa : μ a = 0
  · have hq0 : q = 0 := by
      dsimp [q]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨j, hij.symm⟩) hqa
    have hlhs : (∑ b : γ, wordWeight μ (splitCoord i (r, b)) *
        (centeredBad R i j h (splitCoord i (r, b)) * F (splitCoord i (r, b)))) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      rw [hw b, hq0]
      ring
    have hrhs : (∑ b : γ, wordWeight μ (splitCoord i (r, b)) *
        ((fcond μ R i j j (splitCoord i (r, b) j) - h) *
          F (splitCoord i (r, b)))) = 0 := by
      apply Finset.sum_eq_zero
      intro b _
      rw [hw b, hq0]
      ring
    rw [hlhs, hrhs]
  · have hcond : condWeight μ (BadEdge R i j) j a = fcond μ R i j j a := by
      unfold fcond condProb
      rw [if_neg hqa]
    have hsumZ : (∑ b : γ, μ b * centeredBad R i j h (splitCoord i (r, b)))
        = fcond μ R i j j a - h := by
      have h1 : (∑ b : γ, μ b * centeredBad R i j h (splitCoord i (r, b)))
          = (∑ b : γ, μ b * (if BadEdge R i j (splitCoord i (r, b))
                then (1 : ℝ) else 0)) - h := by
        calc
          (∑ b : γ, μ b * centeredBad R i j h (splitCoord i (r, b)))
              = ∑ b : γ, (μ b * (if BadEdge R i j (splitCoord i (r, b))
                    then (1 : ℝ) else 0) - μ b * h) := by
                  apply Finset.sum_congr rfl
                  intro b _
                  unfold centeredBad
                  ring
          _ = (∑ b : γ, μ b * (if BadEdge R i j (splitCoord i (r, b))
                    then (1 : ℝ) else 0)) - ∑ b : γ, μ b * h := by
                  rw [Finset.sum_sub_distrib]
          _ = (∑ b : γ, μ b * (if BadEdge R i j (splitCoord i (r, b))
                    then (1 : ℝ) else 0)) - h := by
                  rw [← Finset.sum_mul, hμ.2, one_mul]
      have hsumBad : (∑ b : γ, μ b * (if BadEdge R i j (splitCoord i (r, b))
            then (1 : ℝ) else 0)) = condWeight μ (BadEdge R i j) j a := by
        rw [condWeight_bad_right μ hμ.2 R hij a]
        apply Finset.sum_congr rfl
        intro b _
        have hbi' := hbi b
        by_cases hmem : (b, a) ∈ R i j
        · have hnb : ¬ BadEdge R i j (splitCoord i (r, b)) := by
            unfold BadEdge
            rw [hbi', ha b]
            exact not_not.mpr hmem
          simp [hmem, hnb]
        · have hnb : BadEdge R i j (splitCoord i (r, b)) := by
            unfold BadEdge
            rw [hbi', ha b]
            exact hmem
          simp [hmem, hnb]
      rw [h1, hsumBad, hcond]
    calc
      (∑ b : γ, wordWeight μ (splitCoord i (r, b)) *
          (centeredBad R i j h (splitCoord i (r, b)) * F (splitCoord i (r, b))))
          = ∑ b : γ, (μ b * q) * (centeredBad R i j h (splitCoord i (r, b)) * Fr) := by
              apply Finset.sum_congr rfl
              intro b _
              rw [hw b, hFr b]
      _ = q * Fr * (∑ b : γ, μ b * centeredBad R i j h (splitCoord i (r, b))) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
      _ = q * Fr * (fcond μ R i j j a - h) := by rw [hsumZ]
      _ = ∑ b : γ, (μ b * q) *
            ((fcond μ R i j j ((splitCoord i (r, b)) j)) - h) *
            F (splitCoord i (r, b)) := by
              have hR : (∑ b : γ, (μ b * q) *
                  ((fcond μ R i j j ((splitCoord i (r, b)) j)) - h) *
                  F (splitCoord i (r, b)))
                  = q * Fr * (fcond μ R i j j a - h) := by
                calc
                  (∑ b : γ, (μ b * q) *
                      ((fcond μ R i j j ((splitCoord i (r, b)) j)) - h) *
                      F (splitCoord i (r, b)))
                      = ∑ b : γ, μ b * (q * Fr * (fcond μ R i j j a - h)) := by
                          apply Finset.sum_congr rfl
                          intro b _
                          rw [ha b, hFr b]
                          ring
                  _ = (∑ b : γ, μ b) * (q * Fr * (fcond μ R i j j a - h)) := by
                          rw [Finset.sum_mul]
                  _ = q * Fr * (fcond μ R i j j a - h) := by rw [hμ.2, one_mul]
              rw [hR]
      _ = ∑ b : γ, wordWeight μ (splitCoord i (r, b)) *
            (((fcond μ R i j j ((splitCoord i (r, b)) j)) - h) *
              F (splitCoord i (r, b))) := by
              apply Finset.sum_congr rfl
              intro b _
              simp [hw b]
              ring

end UniformTuran
