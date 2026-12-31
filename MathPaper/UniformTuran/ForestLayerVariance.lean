import MathPaper.UniformTuran.VarianceBound
import MathPaper.UniformTuran.ForestLayerSum
import MathPaper.UniformTuran.ForestVarianceBridge

/-!
# Identifying the layer variance with the edge residuals

The one-layer defects `layerGOut/layerGIn` are the two conditional bad
probabilities of the adjacent edge `(s,s+1)`, and `layerU` is by definition
the two-endpoint residual for the edge `(s,r+1)`.
-/

namespace UniformTuran

open Finset

lemma layerGOut_eq_fcond_succ {k : ℕ} (hk : 0 < k) {γ : Type*} [Fintype γ]
    [DecidableEq γ] {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (s : Fin (k - 1)) {a : γ} (ha : μ a ≠ 0) :
    layerGOut hk μ R s a
      = fcond μ R (layerPos hk s) (layerSuccPos hk s) (layerSuccPos hk s) a := by
  classical
  rw [layerGOut_eq_sum hk μ hμ.2 R s a]
  unfold fcond condProb
  rw [if_neg ha, condWeight_bad_right μ hμ.2 R (layerPos_ne_layerSucc hk s) a]

lemma layerGIn_eq_fcond_left {k : ℕ} (hk : 0 < k) {γ : Type*} [Fintype γ]
    [DecidableEq γ] {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (s : Fin (k - 1)) {a : γ} (ha : μ a ≠ 0) :
    layerGIn hk μ R s a
      = fcond μ R (layerPos hk s) (layerSuccPos hk s) (layerPos hk s) a := by
  classical
  rw [layerGIn_eq_sum hk μ hμ.2 R s a]
  unfold fcond condProb
  rw [if_neg ha, condWeight_bad_left μ hμ.2 R (layerPos_ne_layerSucc hk s) a]

lemma layerW_eq_Ve {k : ℕ} (hk : 0 < k) {γ : Type*} [Fintype γ] [DecidableEq γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (s : Fin (k - 1)) (h : ℝ) :
    layerW hk μ R s h = Ve μ R h (layerPos hk s) (layerSuccPos hk s) := by
  classical
  unfold layerW Ve
  rw [expectColor_congr_on_support
    (f := fun a => (layerGOut hk μ R s a - h) ^ 2)
    (g := fun a => (fcond μ R (layerPos hk s) (layerSuccPos hk s)
      (layerSuccPos hk s) a - h) ^ 2)]
  · rw [expectColor_congr_on_support
      (f := fun a => (layerGIn hk μ R s a - h) ^ 2)
      (g := fun a => (fcond μ R (layerPos hk s) (layerSuccPos hk s)
        (layerPos hk s) a - h) ^ 2)]
    · rw [add_comm]
    · intro a ha
      rw [layerGIn_eq_fcond_left hk hμ R s ha]
  · intro a ha
    rw [layerGOut_eq_fcond_succ hk hμ R s ha]

lemma layerU_eq_Ve {k : ℕ} (hk : 0 < k) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : γ → ℝ) (R : PairRelations k γ) (s r : Fin (k - 1)) (h : ℝ) :
    layerU hk μ R s r h
      = Ve μ R h (layerPos hk s) (layerSuccPos hk r) := by
  classical
  unfold layerU Ve layerFright layerFleft
  ring

lemma sum_diag_add_offdiag_eq_sum_le {m : ℕ}
    (f : Fin m → Fin m → ℝ) :
    (∑ s : Fin m, f s s) + (∑ s : Fin m, ∑ t : Fin m,
        if s < t then f s t else 0)
      = ∑ s : Fin m, ∑ t : Fin m,
          if s ≤ t then f s t else 0 := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have hpoint : ∀ t : Fin m,
      (if s ≤ t then f s t else 0)
        = (if s = t then f s t else 0) + (if s < t then f s t else 0) := by
    intro t
    by_cases hle : s ≤ t
    · rcases lt_or_eq_of_le hle with hlt | heq
      · have hne : s ≠ t := ne_of_lt hlt
        simp [hle, hlt, hne]
      · subst t
        simp
    · have hlt : ¬ s < t := fun h => hle (le_of_lt h)
      have hne : s ≠ t := fun h => hle (le_of_eq h)
      simp [hle, hlt, hne]
  rw [Finset.sum_congr rfl (fun t _ => hpoint t), Finset.sum_add_distrib]
  have hdiag : (∑ t : Fin m, if s = t then f s t else 0) = f s s := by
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hbs
      simp [hbs.symm]
    · intro hs
      exact absurd (Finset.mem_univ s) hs
  rw [hdiag]
set_option maxHeartbeats 4000000 in
lemma layerV_eq_totalVe {k : ℕ} (hk : 0 < k) {γ : Type*} [Fintype γ] [DecidableEq γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) (h : ℝ) :
    layerV hk μ R h = totalVe μ R h := by
  classical
  calc
    layerV hk μ R h
        = (∑ s : Fin (k - 1),
              Ve μ R h (layerPos hk s) (layerSuccPos hk s)) +
          (∑ s : Fin (k - 1), ∑ r : Fin (k - 1),
            if s < r then Ve μ R h (layerPos hk s) (layerSuccPos hk r) else 0) := by
          unfold layerV
          congr 1
          · apply Finset.sum_congr rfl
            intro s _
            exact layerW_eq_Ve hk hμ R s h
          · apply Finset.sum_congr rfl
            intro s _
            apply Finset.sum_congr rfl
            intro r _
            by_cases hsr : s < r <;> simp [hsr, layerU_eq_Ve hk μ R s r h]
    _ = ∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
          if s ≤ t then Ve μ R h (layerPos hk s) (layerSuccPos hk t) else 0 := by
          exact sum_diag_add_offdiag_eq_sum_le
            (fun s t => Ve μ R h (layerPos hk s) (layerSuccPos hk t))
    _ = ∑ i : Fin k, ∑ j : Fin k,
          if i < j then Ve μ R h i j else 0 := by
          exact sum_layer_le_eq_sum_lt hk (fun i j => Ve μ R h i j)
    _ = totalVe μ R h := by
          exact (totalVe_eq_sum_lt μ R h).symm
theorem variance_bound_totalVe {k : ℕ} (hk3 : 3 ≤ k) {q : ℕ} (hq : 0 < q)
    {γ : Type*} [Fintype γ] [DecidableEq γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ)
    (hloop : AuxLoopless (by omega : 0 < k) R)
    (hTfree : AuxTFree (by omega : 0 < k) R (q + 1)) {M : ℝ} (hM0 : 0 ≤ M)
    (hMbound : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    totalVe μ R ((q : ℝ)⁻¹) ≤ ck k * M * totalDelta μ R ((q : ℝ)⁻¹) := by
  exact variance_bound_of_layer_identities hk3 hq hμ R hloop hTfree hM0 hMbound
    (layerT_eq_totalDelta (by omega : 0 < k) μ R ((q : ℝ)⁻¹))
    (layerV_eq_totalVe (by omega : 0 < k) hμ R ((q : ℝ)⁻¹))
end UniformTuran
