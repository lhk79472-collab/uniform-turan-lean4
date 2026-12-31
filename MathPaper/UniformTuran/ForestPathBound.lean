import MathPaper.UniformTuran.ForestPathKernel

/-!
# Path operator bound by induction on the number of edges

Using the weighted leaf-conditioning identity and the L² bound for
`kernelApply`, we prove
`|pathMoment v a b| ≤ (2M)^n ‖a‖₂‖b‖₂`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

set_option maxHeartbeats 1000000 in
theorem abs_pathMoment_le [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M) :
    ∀ (n : ℕ) (v : Fin (n + 1) → Fin k), Function.Injective v →
      ∀ (a b : γ → ℝ),
        |pathMoment μ R h v a b|
          ≤ (2 * M) ^ n *
              Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
              Real.sqrt (expectColor μ (fun x => (b x) ^ 2)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro v hv a b
    simpa using abs_pathMoment_zero (μ := μ) hμ R h v a b
  | succ n ih =>
    intro v hv a b
    let v' : Fin (n + 1) → Fin k := fun i => v i.succ
    have hv' : Function.Injective v' :=
      fun i j hij => Fin.succ_injective _ (hv hij)
    let e0 : Sym2 (Fin k) := s(v 0, v 1)
    let tailProd : (Fin k → γ) → ℝ := fun c =>
      ∏ i : Fin n, edgeZ R h s(v' i.castSucc, v' i.succ) c
    let F : (Fin k → γ) → ℝ := fun c => tailProd c * b (c (v (Fin.last (n + 1))))
    have hprod : ∀ c : Fin k → γ,
        (∏ i : Fin (n + 1), edgeZ R h s(v i.castSucc, v i.succ) c)
          = edgeZ R h e0 c * tailProd c := by
      intro c
      rw [Fin.prod_univ_succ]
      dsimp [e0, tailProd, v']
    have hF : IndepOfCoordFun (v 0) F := by
      intro r bb bb'
      dsimp [F, tailProd]
      have h_edges : ∀ i : Fin n,
          edgeZ R h s(v' i.castSucc, v' i.succ) (splitCoord (v 0) (r, bb))
            = edgeZ R h s(v' i.castSucc, v' i.succ) (splitCoord (v 0) (r, bb')) := by
        intro i
        apply edgeZ_splitCoord_eq_of_not_mem
        intro hmem
        have hmem' : v 0 = v' i.castSucc ∨ v 0 = v' i.succ := by
          simpa [Sym2.mem_iff] using hmem
        rcases hmem' with h | h
        · exact (Fin.succ_ne_zero i.castSucc) (hv h).symm
        · exact (Fin.succ_ne_zero i.succ) (hv h).symm
      have h_b : b ((splitCoord (v 0) (r, bb)) (v (Fin.last (n + 1))))
          = b ((splitCoord (v 0) (r, bb')) (v (Fin.last (n + 1)))) := by
        have hne : v (Fin.last (n + 1)) ≠ v 0 := by
          intro h
          have hval := congrArg Fin.val (hv h)
          simp [Fin.last] at hval
        simp [splitCoord, hne]
      rw [Finset.prod_congr rfl (fun i _ => h_edges i), h_b]
    have hpath_eq : pathMoment μ R h v a b
        = expectWord μ (fun c => edgeZ R h e0 c * a (c (v 0)) * F c) := by
      unfold pathMoment expectWord
      apply Finset.sum_congr rfl
      intro c _
      change wordWeight μ c *
          ((∏ i : Fin (n + 1),
              edgeZ R h s(v i.castSucc, v i.succ) c) *
            a (c (v 0)) * b (c (v (Fin.last (n + 1)))))
        = wordWeight μ c * (edgeZ R h e0 c * a (c (v 0)) * F c)
      rw [hprod c]
      dsimp [F]
      ring
    by_cases h01 : v 0 < v 1
    · let a' : γ → ℝ := kernelApplyLeft μ R h (v 0) (v 1) a
      have hZ : ∀ c, edgeZ R h e0 c = centeredBad R (v 0) (v 1) h c := by
        intro c
        dsimp [e0]
        exact edgeZ_mk_of_lt h01 c
      have hcond := expectWord_centeredBad_mul_indep_left_weighted
        (hμ := hμ) (R := R) h01 (h := h) (F := F) hF a
      have htail : pathMoment μ R h v a b = pathMoment μ R h v' a' b := by
        rw [hpath_eq]
        have h1 : (fun c : Fin k → γ =>
            edgeZ R h e0 c * a (c (v 0)) * F c)
            = (fun c => centeredBad R (v 0) (v 1) h c * a (c (v 0)) * F c) := by
          funext c
          rw [hZ c]
        rw [h1, hcond]
        unfold pathMoment expectWord
        apply Finset.sum_congr rfl
        intro c _
        have hlast : v' (Fin.last n) = v (Fin.last (n + 1)) := by
          apply Fin.ext
          simp [v', Fin.last]
        dsimp [F, tailProd, a', v']
        ring
      have hnorm := sqrt_expectColor_kernelApplyLeft_le
        (hμ := hμ) (R := R) h01 (h := h) hM0 hh0 hh1 hhM hM a
      calc
        |pathMoment μ R h v a b| = |pathMoment μ R h v' a' b| := by rw [htail]
        _ ≤ (2 * M) ^ n *
              Real.sqrt (expectColor μ (fun x => (a' x) ^ 2)) *
              Real.sqrt (expectColor μ (fun x => (b x) ^ 2)) := ih v' hv' a' b
        _ ≤ (2 * M) ^ n *
              (2 * M * Real.sqrt (expectColor μ (fun x => (a x) ^ 2))) *
              Real.sqrt (expectColor μ (fun x => (b x) ^ 2)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
              exact mul_le_mul_of_nonneg_left hnorm
                (pow_nonneg (mul_nonneg (by norm_num) hM0) n)
        _ = (2 * M) ^ (n + 1) *
              Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
              Real.sqrt (expectColor μ (fun x => (b x) ^ 2)) := by
              rw [pow_succ]
              ring
    · have hne : v 0 ≠ v 1 := by
        intro heq
        have := hv heq
        have hval := congrArg Fin.val this
        simp at hval
      have h10 : v 1 < v 0 := by omega
      let a' : γ → ℝ := kernelApplyRight μ R h (v 1) (v 0) a
      have hZ : ∀ c, edgeZ R h e0 c = centeredBad R (v 1) (v 0) h c := by
        intro c
        dsimp [e0]
        rw [Sym2.eq_swap]
        exact edgeZ_mk_of_lt h10 c
      have hcond := expectWord_centeredBad_mul_indep_right_weighted
        (hμ := hμ) (R := R) h10 (h := h) (F := F) hF a
      have htail : pathMoment μ R h v a b = pathMoment μ R h v' a' b := by
        rw [hpath_eq]
        have h1 : (fun c : Fin k → γ =>
            edgeZ R h e0 c * a (c (v 0)) * F c)
            = (fun c => centeredBad R (v 1) (v 0) h c * a (c (v 0)) * F c) := by
          funext c
          rw [hZ c]
        rw [h1, hcond]
        unfold pathMoment expectWord
        apply Finset.sum_congr rfl
        intro c _
        have hlast : v' (Fin.last n) = v (Fin.last (n + 1)) := by
          apply Fin.ext
          simp [v', Fin.last]
        dsimp [F, tailProd, a', v']
        ring
      have hnorm := sqrt_expectColor_kernelApplyRight_le
        (hμ := hμ) (R := R) h10 (h := h) hM0 hh0 hh1 hhM hM a
      calc
        |pathMoment μ R h v a b| = |pathMoment μ R h v' a' b| := by rw [htail]
        _ ≤ (2 * M) ^ n *
              Real.sqrt (expectColor μ (fun x => (a' x) ^ 2)) *
              Real.sqrt (expectColor μ (fun x => (b x) ^ 2)) := ih v' hv' a' b
        _ ≤ (2 * M) ^ n *
              (2 * M * Real.sqrt (expectColor μ (fun x => (a x) ^ 2))) *
              Real.sqrt (expectColor μ (fun x => (b x) ^ 2)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
              exact mul_le_mul_of_nonneg_left hnorm
                (pow_nonneg (mul_nonneg (by norm_num) hM0) n)
        _ = (2 * M) ^ (n + 1) *
              Real.sqrt (expectColor μ (fun x => (a x) ^ 2)) *
              Real.sqrt (expectColor μ (fun x => (b x) ^ 2)) := by
              rw [pow_succ]
              ring

end UniformTuran
