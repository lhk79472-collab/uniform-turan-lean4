import MathPaper.UniformTuran.Section7LocalExact
import MathPaper.UniformTuran.ForestFunctionalExpansion
import MathPaper.UniformTuran.ClosureNumbers
import MathPaper.UniformTuran.FourCycles

/-!
# Explicit marginal correction to uniform one-dimensional marginals (Bridge 2)

For a label law `μ` on `Fin m → Fin q` with coordinate marginal deviations
`coordinateMarginalDeviationSq μ s ≤ C * (q^4)⁻¹`, we construct an explicit
product transport `marginalCorrect μ` such that:
1. `IsUniformLabelLaw q (marginalCorrect μ)`.
2. `labelLawL1 μ (marginalCorrect μ) ≤ m * √C * q⁻¹ * √(q⁻¹)`.
3. `|pGraph μ R_id H - pGraph (marginalCorrect μ) R_id H| ≤ v * M_marg^(v - 1) * labelLawL1 μ (marginalCorrect μ)`
   for any graph `H` on `v` non-isolated vertices with a spanning tree (in particular
   triangles `K_3`, 3-edge paths `P_4`, and 4-cycles `C_4`), yielding:
   - `abs_tau_marginalCorrect_sub_le` (`O_k(q^(-7/2))`)
   - `abs_omega_marginalCorrect_sub_le` (`O_k(q^(-9/2))`)
4. `sum_coordinateMarginalDeviationSq_le_two_mul_totalDelta`.
-/

namespace UniformTuran

open Finset
open scoped Classical

/-- The identity-gauge pair relations on `Fin (m + 1)`. -/
noncomputable def R_id (m q : ℕ) : PairRelations (m + 1) (Fin m → Fin q) :=
  rowGaugePairRelations (fun _ : Fin m => (1 : Equiv.Perm (Fin q)))

/-! ### Section 1: Elementary `∑ ‖d_s‖² ≤ 2 * totalDelta` bound -/

lemma totalDelta_R_id_eq {m q : ℕ} (hq : 0 < q) (μ : (Fin m → Fin q) → ℝ)
    (hμ : IsLabelLaw μ) :
    totalDelta μ (R_id m q) ((q : ℝ)⁻¹)
      = ∑ s : Fin m, ∑ t : Fin m,
          if s ≤ t then
            ∑ a : Fin q,
              (labelMarginal μ s a - (q : ℝ)⁻¹) * (labelMarginal μ t a - (q : ℝ)⁻¹)
          else 0 := by
  classical
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hinner : ∀ s t : Fin m,
      (∑ a : Fin q, (labelMarginal μ s a - (q : ℝ)⁻¹) * (labelMarginal μ t a - (q : ℝ)⁻¹))
        = (∑ a : Fin q, labelMarginal μ s a * labelMarginal μ t a) - (q : ℝ)⁻¹ := by
    intro s t
    have hs := hμ.marginal_sum s
    have ht := hμ.marginal_sum t
    have hexp : ∀ a : Fin q,
        (labelMarginal μ s a - (q : ℝ)⁻¹) * (labelMarginal μ t a - (q : ℝ)⁻¹)
          = labelMarginal μ s a * labelMarginal μ t a
            - (q : ℝ)⁻¹ * labelMarginal μ s a
            - (q : ℝ)⁻¹ * labelMarginal μ t a
            + (q : ℝ)⁻¹ * (q : ℝ)⁻¹ := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, ht]
    simp [Finset.card_univ, Fintype.card_fin]
    field_simp [hqR]; ring
  have hpair : ∀ (i j : Fin (m + 1)) (hij : i.val < j.val),
      edgeDelta μ (R_id m q) ((q : ℝ)⁻¹) s(i, j)
        = (∑ a : Fin q, labelMarginal μ ⟨i.val, by have := j.isLt; omega⟩ a
            * labelMarginal μ ⟨j.val - 1, by have := j.isLt; omega⟩ a) - (q : ℝ)⁻¹ := by
    intro i j hij
    have hlt : i < j := hij
    have hEdge : edgeDelta μ (R_id m q) ((q : ℝ)⁻¹) s(i, j) = Delta μ (R_id m q) ((q : ℝ)⁻¹) i j := by
      unfold edgeDelta; simp [hlt]
    rw [hEdge]
    change delta μ (R_id m q) i j - (q : ℝ)⁻¹ = _
    have hprob : (∑ c : (Fin m → Fin q) × (Fin m → Fin q),
        if c ∉ R_id m q i j then μ c.1 * μ c.2 else 0)
        = ∑ a : Fin q, labelMarginal μ ⟨i.val, by have := j.isLt; omega⟩ a
            * labelMarginal μ ⟨j.val - 1, by have := j.isLt; omega⟩ a := by
      rw [Fintype.sum_prod_type]
      have hiff : ∀ x y : Fin m → Fin q,
          ((x, y) ∉ R_id m q i j) ↔ y ⟨i.val, by have := j.isLt; omega⟩ = x ⟨j.val - 1, by have := j.isLt; omega⟩ := by
        intro x y
        rw [R_id, mem_rowGaugePairRelations_iff _ i j hij x y]
        simp
      calc (∑ x : Fin m → Fin q, ∑ y : Fin m → Fin q,
              if (x, y) ∉ R_id m q i j then μ x * μ y else 0)
          = ∑ x : Fin m → Fin q, μ x *
              ∑ y : Fin m → Fin q, if y ⟨i.val, by have := j.isLt; omega⟩ = x ⟨j.val - 1, by have := j.isLt; omega⟩ then μ y else 0 := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y _
            by_cases h : y ⟨i.val, by have := j.isLt; omega⟩ = x ⟨j.val - 1, by have := j.isLt; omega⟩
            · simp only [ite_eq_left ((hiff x y).mpr h), ite_eq_left h]
            · simp only [ite_eq_right (mt (hiff x y).mp h), ite_eq_right h, mul_zero]
        _ = ∑ x : Fin m → Fin q, μ x * labelMarginal μ ⟨i.val, by have := j.isLt; omega⟩ (x ⟨j.val - 1, by have := j.isLt; omega⟩) := rfl
        _ = ∑ a : Fin q, ∑ x : Fin m → Fin q,
              if x ⟨j.val - 1, by have := j.isLt; omega⟩ = a then μ x * labelMarginal μ ⟨i.val, by have := j.isLt; omega⟩ a else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.sum_eq_single (x ⟨j.val - 1, by have := j.isLt; omega⟩)]
            · simp
            · intro a _ ha; simp [ha.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ a : Fin q, labelMarginal μ ⟨i.val, by have := j.isLt; omega⟩ a
              * labelMarginal μ ⟨j.val - 1, by have := j.isLt; omega⟩ a := by
            apply Finset.sum_congr rfl; intro a _
            unfold labelMarginal; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
    change delta μ (R_id m q) i j - (q : ℝ)⁻¹ = _
    congr 1
    have hdelta_eq : delta μ (R_id m q) i j =
        ∑ c : (Fin m → Fin q) × (Fin m → Fin q),
          if c ∉ R_id m q i j then μ c.1 * μ c.2 else 0 := by
      have hne : i ≠ j := Fin.ne_of_lt hij
      let e := (Equiv.piEquivPiSubtypeProd (fun t : Fin (m + 1) => t = i ∨ t = j)
        (fun _ => Fin m → Fin q))
      let pairEquiv : ({t : Fin (m + 1) // t = i ∨ t = j} → (Fin m → Fin q))
          ≃ (Fin m → Fin q) × (Fin m → Fin q) :=
        { toFun := fun p => (p ⟨i, Or.inl rfl⟩, p ⟨j, Or.inr rfl⟩)
          invFun := fun ⟨x, y⟩ t => if t.1 = i then x else y
          left_inv := fun p => funext fun ⟨t, ht⟩ => by
            rcases ht with rfl | rfl <;> simp [hne.symm]
          right_inv := fun ⟨x, y⟩ => by simp [hne.symm] }
      have htail : (∑ r : {t : Fin (m + 1) // ¬(t = i ∨ t = j)} → (Fin m → Fin q),
          ∏ t : {t : Fin (m + 1) // ¬(t = i ∨ t = j)}, μ (r t)) = 1 := by
        have := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin m → Fin q)))
          (g := fun (_ : {t : Fin (m + 1) // ¬(t = i ∨ t = j)}) (x : Fin m → Fin q) => μ x)
        rw [Fintype.piFinset_univ] at this
        rw [this, Finset.prod_const, hμ.2, one_pow]
      have hprod2 : ∀ x y : Fin m → Fin q,
          ∏ t : {t : Fin (m + 1) // t = i ∨ t = j}, μ (pairEquiv.symm (x, y) t) = μ x * μ y := by
        intro x y
        let S2 : Finset {t : Fin (m + 1) // t = i ∨ t = j} := {⟨i, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩}
        have hS2 : S2 = Finset.univ := by
          ext ⟨t, ht⟩; simp only [S2, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
          rcases ht with rfl | rfl <;> simp
        rw [← hS2, Finset.prod_pair (by intro h; exact hne (congrArg Subtype.val h))]
        simp [pairEquiv, hne.symm]
      have hsplit : ∀ p r, ∏ t : Fin (m + 1), μ (e.symm (p, r) t)
          = (∏ t : {t : Fin (m + 1) // t = i ∨ t = j}, μ (p t))
            * (∏ t : {t : Fin (m + 1) // ¬(t = i ∨ t = j)}, μ (r t)) := fun p r => by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin (m + 1) => t = i ∨ t = j)]
        congr 1
        · symm; refine Finset.prod_nbij (fun t => t.1) ?_ ?_ ?_ ?_
          · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro t ht; exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
          · intro t _; dsimp [e, Equiv.piEquivPiSubtypeProd]; rw [dif_pos t.2]
        · symm; refine Finset.prod_nbij (fun t => t.1) ?_ ?_ ?_ ?_
          · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
          · intro a _ b _ h; exact Subtype.ext h
          · intro t ht; exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
          · intro t _; dsimp [e, Equiv.piEquivPiSubtypeProd]; rw [dif_neg t.2]
      unfold delta eventProb BadEdge wordWeight
      rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
      calc (∑ p : {t : Fin (m + 1) // t = i ∨ t = j} → (Fin m → Fin q),
              ∑ r : {t : Fin (m + 1) // ¬(t = i ∨ t = j)} → (Fin m → Fin q),
                if (e.symm (p, r) i, e.symm (p, r) j) ∉ R_id m q i j
                then ∏ t : Fin (m + 1), μ (e.symm (p, r) t) else 0)
          = (∑ p : {t : Fin (m + 1) // t = i ∨ t = j} → (Fin m → Fin q),
                if (p ⟨i, Or.inl rfl⟩, p ⟨j, Or.inr rfl⟩) ∉ R_id m q i j
                then ∏ t : {t : Fin (m + 1) // t = i ∨ t = j}, μ (p t) else 0)
              * (∑ r : {t : Fin (m + 1) // ¬(t = i ∨ t = j)} → (Fin m → Fin q),
                  ∏ t : {t : Fin (m + 1) // ¬(t = i ∨ t = j)}, μ (r t)) := by
            rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
            have hi_eq : e.symm (p, r) i = p ⟨i, Or.inl rfl⟩ := by simp [e]
            have hj_eq : e.symm (p, r) j = p ⟨j, Or.inr rfl⟩ := by simp [e]
            rw [hi_eq, hj_eq, hsplit]; split_ifs <;> ring
        _ = ∑ p : {t : Fin (m + 1) // t = i ∨ t = j} → (Fin m → Fin q),
              if (p ⟨i, Or.inl rfl⟩, p ⟨j, Or.inr rfl⟩) ∉ R_id m q i j
              then ∏ t : {t : Fin (m + 1) // t = i ∨ t = j}, μ (p t) else 0 := by
            rw [htail, mul_one]
        _ = ∑ c : (Fin m → Fin q) × (Fin m → Fin q),
              if c ∉ R_id m q i j then μ c.1 * μ c.2 else 0 := by
            rw [← Fintype.sum_equiv pairEquiv.symm _ _ fun _ => rfl]
            apply Finset.sum_congr rfl; intro ⟨x, y⟩ _
            rw [hprod2]; simp [pairEquiv, hne.symm]
    rw [hdelta_eq, hprob]
  unfold totalDelta
  have hbij : (∑ e ∈ allEdges (m + 1), edgeDelta μ (R_id m q) ((q : ℝ)⁻¹) e)
      = ∑ st ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun st => st.1 ≤ st.2),
          edgeDelta μ (R_id m q) ((q : ℝ)⁻¹) s(⟨st.1.val, by omega⟩, ⟨st.2.val + 1, by omega⟩) := by
    symm
    refine Finset.sum_bij
      (fun st _ => s(⟨st.1.val, by omega⟩, ⟨st.2.val + 1, by omega⟩)) ?_ ?_ ?_ ?_
    · intro ⟨s, t⟩ hst
      have hle : s ≤ t := (Finset.mem_filter.mp hst).2
      rw [mem_allEdges]; simp; omega
    · intro ⟨s1, t1⟩ h1 ⟨s2, t2⟩ h2 heq
      have hle1 : s1 ≤ t1 := (Finset.mem_filter.mp h1).2
      have hle2 : s2 ≤ t2 := (Finset.mem_filter.mp h2).2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h1' := congrArg Fin.val ha; have h2' := congrArg Fin.val hb
        ext <;> simp at h1' h2' <;> omega
      · have h1' := congrArg Fin.val ha; have h2' := congrArg Fin.val hb
        simp at h1' h2'; omega
    · intro e he
      induction e using Sym2.ind with
      | mk i j =>
        have hne : i ≠ j := by simpa [allEdges] using he
        rcases lt_or_gt_of_ne hne with hij | hji
        · refine ⟨(⟨i.val, by omega⟩, ⟨j.val - 1, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.le_def]; omega⟩, ?_⟩
          congr 1; apply Fin.ext; simp; omega
        · refine ⟨(⟨j.val, by omega⟩, ⟨i.val - 1, by omega⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.le_def]; omega⟩, ?_⟩
          rw [Sym2.eq_swap]; congr 1; apply Fin.ext; simp; omega
    · intro _ _; rfl
  rw [hbij]
  have hrew : ∀ st ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun st => st.1 ≤ st.2),
      edgeDelta μ (R_id m q) ((q : ℝ)⁻¹) s(⟨st.1.val, by omega⟩, ⟨st.2.val + 1, by omega⟩)
        = ∑ a : Fin q, (labelMarginal μ st.1 a - (q : ℝ)⁻¹) * (labelMarginal μ st.2 a - (q : ℝ)⁻¹) := by
    intro ⟨s, t⟩ hst
    have hle : s ≤ t := (Finset.mem_filter.mp hst).2
    have hlt : (⟨s.val, by omega⟩ : Fin (m + 1)).val < (⟨t.val + 1, by omega⟩ : Fin (m + 1)).val := by
      simp; omega
    rw [hpair ⟨s.val, by omega⟩ ⟨t.val + 1, by omega⟩ hlt, hinner s t]
    simp
  rw [Finset.sum_congr rfl hrew, Finset.sum_filter, Fintype.sum_prod_type]

theorem sum_coordinateMarginalDeviationSq_le_two_mul_totalDelta
    {m q : ℕ} (hq : 0 < q) (μ : (Fin m → Fin q) → ℝ) (hμ : IsLabelLaw μ) :
    (∑ s : Fin m, coordinateMarginalDeviationSq μ s)
      ≤ 2 * totalDelta μ (R_id m q) ((q : ℝ)⁻¹) := by
  classical
  rw [totalDelta_R_id_eq hq μ hμ]
  let d : Fin m → Fin q → ℝ := fun s a => labelMarginal μ s a - (q : ℝ)⁻¹
  have hsq_eq : ∀ s : Fin m, coordinateMarginalDeviationSq μ s = ∑ a : Fin q, (d s a) ^ 2 := by
    intro s; unfold coordinateMarginalDeviationSq labelVectorL2DistSq uniformLabelVector
    apply Finset.sum_congr rfl; intro a _; simp [d]
  simp_rw [hsq_eq]
  have hid : 2 * (∑ s : Fin m, ∑ t : Fin m, if s ≤ t then ∑ a : Fin q, d s a * d t a else 0)
      = (∑ a : Fin q, (∑ s : Fin m, d s a) ^ 2) + ∑ s : Fin m, ∑ a : Fin q, (d s a) ^ 2 := by
    have hsym : ∀ a : Fin q,
        2 * (∑ s : Fin m, ∑ t : Fin m, if s ≤ t then d s a * d t a else 0)
          = (∑ s : Fin m, d s a) ^ 2 + ∑ s : Fin m, (d s a) ^ 2 := by
      intro a
      have h1 : (∑ s : Fin m, ∑ t : Fin m, if s ≤ t then d s a * d t a else 0)
          + (∑ s : Fin m, ∑ t : Fin m, if t ≤ s then d s a * d t a else 0)
          = (∑ s : Fin m, d s a) ^ 2 + ∑ s : Fin m, (d s a) ^ 2 := by
        have hdiag : ∀ s t : Fin m,
            (if s ≤ t then d s a * d t a else 0) + (if t ≤ s then d s a * d t a else 0)
              = d s a * d t a + if s = t then (d s a) ^ 2 else 0 := by
          intro s t
          rcases lt_trichotomy s t with h | h | h
          · simp [h.le, not_le.mpr h, h.ne]
          · subst h; simp [sq]
          · simp [h.le, not_le.mpr h, h.ne']
        simp_rw [← Finset.sum_add_distrib, hdiag, Finset.sum_add_distrib]
        congr 1
        · rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro s _; rw [Finset.mul_sum]
        · apply Finset.sum_congr rfl; intro s _
          rw [Finset.sum_eq_single s]
          · simp
          · intro t _ ht; simp [ht.symm]
          · intro h; exact absurd (Finset.mem_univ s) h
      have h2 : (∑ s : Fin m, ∑ t : Fin m, if t ≤ s then d s a * d t a else 0)
          = ∑ s : Fin m, ∑ t : Fin m, if s ≤ t then d s a * d t a else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro t _
        simp [mul_comm]
      linarith
    calc 2 * (∑ s : Fin m, ∑ t : Fin m, if s ≤ t then ∑ a : Fin q, d s a * d t a else 0)
        = 2 * ∑ a : Fin q, ∑ s : Fin m, ∑ t : Fin m, if s ≤ t then d s a * d t a else 0 := by
            congr 1
            calc (∑ s : Fin m, ∑ t : Fin m, if s ≤ t then ∑ a : Fin q, d s a * d t a else 0)
                = ∑ s : Fin m, ∑ a : Fin q, ∑ t : Fin m, if s ≤ t then d s a * d t a else 0 := by
                  apply Finset.sum_congr rfl; intro s _
                  calc (∑ t : Fin m, if s ≤ t then ∑ a : Fin q, d s a * d t a else 0)
                      = ∑ t : Fin m, ∑ a : Fin q, if s ≤ t then d s a * d t a else 0 :=
                        Finset.sum_congr rfl fun t _ => by split_ifs <;> simp
                    _ = ∑ a : Fin q, ∑ t : Fin m, if s ≤ t then d s a * d t a else 0 := Finset.sum_comm
              _ = ∑ a : Fin q, ∑ s : Fin m, ∑ t : Fin m, if s ≤ t then d s a * d t a else 0 := Finset.sum_comm
      _ = ∑ a : Fin q, 2 * (∑ s : Fin m, ∑ t : Fin m, if s ≤ t then d s a * d t a else 0) :=
            Finset.mul_sum _ _ _
      _ = ∑ a : Fin q, ((∑ s : Fin m, d s a) ^ 2 + ∑ s : Fin m, (d s a) ^ 2) :=
          Finset.sum_congr rfl fun a _ => hsym a
      _ = (∑ a : Fin q, (∑ s : Fin m, d s a) ^ 2) + ∑ s : Fin m, ∑ a : Fin q, (d s a) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_comm]
  have hnn : 0 ≤ ∑ a : Fin q, (∑ s : Fin m, d s a) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith [hid, hnn]

/-! ### Section 2: Explicit 1D transport kernel to uniform distribution -/

/-- Excess mass above `q⁻¹`. -/
noncomputable def excessAt {q : ℕ} (w : Fin q → ℝ) (a : Fin q) : ℝ :=
  max (w a - (q : ℝ)⁻¹) 0

/-- Deficit mass below `q⁻¹`. -/
noncomputable def deficitAt {q : ℕ} (w : Fin q → ℝ) (b : Fin q) : ℝ :=
  max ((q : ℝ)⁻¹ - w b) 0

/-- Total deficit mass `∑ b, max (q⁻¹ - w b) 0`. -/
noncomputable def totalDeficit {q : ℕ} (w : Fin q → ℝ) : ℝ :=
  ∑ b : Fin q, deficitAt w b

private lemma totalExcess_eq_totalDeficit {q : ℕ} (hq : 0 < q) (w : Fin q → ℝ)
    (hw1 : ∑ a : Fin q, w a = 1) :
    (∑ a : Fin q, excessAt w a) = totalDeficit w := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdiff : ∀ a : Fin q, excessAt w a - deficitAt w a = w a - (q : ℝ)⁻¹ := by
    intro a; unfold excessAt deficitAt
    by_cases h : (q : ℝ)⁻¹ ≤ w a
    · simp [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    · push Not at h
      simp [max_eq_right (sub_nonpos.mpr h.le), max_eq_left (sub_nonneg.mpr h.le)]
  have hsum0 : ∑ a : Fin q, (excessAt w a - deficitAt w a) = 0 := by
    simp_rw [hdiff, Finset.sum_sub_distrib, hw1]
    simp [Finset.card_univ, Fintype.card_fin, mul_inv_cancel₀ hqR]
  rw [Finset.sum_sub_distrib] at hsum0
  unfold totalDeficit; linarith

private lemma totalDeficit_eq_half_l1 {q : ℕ} (hq : 0 < q) (w : Fin q → ℝ)
    (hw1 : ∑ a : Fin q, w a = 1) :
    totalDeficit w = (1 / 2 : ℝ) * ∑ a : Fin q, |w a - (q : ℝ)⁻¹| := by
  have hadd : ∀ a : Fin q, excessAt w a + deficitAt w a = |w a - (q : ℝ)⁻¹| := by
    intro a; unfold excessAt deficitAt
    by_cases h : (q : ℝ)⁻¹ ≤ w a
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
        abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · push Not at h
      rw [max_eq_right (sub_nonpos.mpr h.le), max_eq_left (sub_nonneg.mpr h.le),
        abs_of_neg (sub_neg.mpr h)]; ring
  have hsum : (∑ a : Fin q, excessAt w a) + totalDeficit w = ∑ a : Fin q, |w a - (q : ℝ)⁻¹| := by
    unfold totalDeficit; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => hadd a
  rw [totalExcess_eq_totalDeficit hq w hw1] at hsum
  linarith

/-- Explicit Markov kernel transporting `w` to the uniform distribution on `Fin q`. -/
noncomputable def unifTransportKernel {q : ℕ} (w : Fin q → ℝ) (a b : Fin q) : ℝ :=
  if w a = 0 ∨ totalDeficit w = 0 then (if a = b then 1 else 0)
  else (if a = b then min (w a) (q : ℝ)⁻¹ / w a else 0)
    + (excessAt w a / w a) * (deficitAt w b / totalDeficit w)

private lemma unifTransportKernel_nonneg {q : ℕ} (w : Fin q → ℝ) (hw0 : ∀ a, 0 ≤ w a)
    (a b : Fin q) : 0 ≤ unifTransportKernel w a b := by
  unfold unifTransportKernel
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · have hD : 0 ≤ totalDeficit w := Finset.sum_nonneg fun x _ => le_max_right _ _
    exact add_nonneg (div_nonneg (le_min (hw0 a) (by positivity)) (hw0 a))
      (mul_nonneg (div_nonneg (le_max_right _ _) (hw0 a)) (div_nonneg (le_max_right _ _) hD))
  · have hD : 0 ≤ totalDeficit w := Finset.sum_nonneg fun x _ => le_max_right _ _
    exact add_nonneg le_rfl
      (mul_nonneg (div_nonneg (le_max_right _ _) (hw0 a)) (div_nonneg (le_max_right _ _) hD))

private lemma unifTransportKernel_sum_right {q : ℕ} (w : Fin q → ℝ) (a : Fin q) :
    ∑ b : Fin q, unifTransportKernel w a b = 1 := by
  unfold unifTransportKernel
  by_cases h : w a = 0 ∨ totalDeficit w = 0
  · simp [h]
  · simp only [if_neg h]
    push Not at h
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
    have hD : ∑ b : Fin q, deficitAt w b = totalDeficit w := rfl
    rw [hD, div_self h.2, mul_one]
    have hdiag : (∑ b : Fin q, if a = b then min (w a) (q : ℝ)⁻¹ / w a else 0)
        = min (w a) (q : ℝ)⁻¹ / w a := by simp
    rw [hdiag]
    have hsplit : min (w a) (q : ℝ)⁻¹ + excessAt w a = w a := by
      unfold excessAt
      by_cases hle : w a ≤ (q : ℝ)⁻¹
      · rw [min_eq_left hle, max_eq_right (sub_nonpos.mpr hle), add_zero]
      · push Not at hle
        rw [min_eq_right hle.le, max_eq_left (sub_nonneg.mpr hle.le)]; ring
    rw [← add_div, hsplit, div_self h.1]

private lemma unifTransportKernel_pushforward {q : ℕ} (hq : 0 < q) (w : Fin q → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : Fin q, w a = 1) (b : Fin q) :
    ∑ a : Fin q, w a * unifTransportKernel w a b = (q : ℝ)⁻¹ := by
  have hD_nn : 0 ≤ totalDeficit w := Finset.sum_nonneg fun x _ => le_max_right _ _
  by_cases hD0 : totalDeficit w = 0
  · have hdef0 : ∀ x : Fin q, deficitAt w x = 0 := fun x =>
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => le_max_right _ _).mp hD0 x (Finset.mem_univ x)
    have hge : ∀ x : Fin q, (q : ℝ)⁻¹ ≤ w x := fun x => by
      have := hdef0 x; unfold deficitAt at this
      have := le_of_max_le_left (this.le); linarith
    have hexc0 := totalExcess_eq_totalDeficit hq w hw1
    rw [hD0] at hexc0
    have he0 : excessAt w b = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y _ => le_max_right _ _).mp hexc0 b (Finset.mem_univ b)
    have hle : w b ≤ (q : ℝ)⁻¹ := by
      have := le_of_max_le_left he0.le; linarith
    have hwb : w b = (q : ℝ)⁻¹ := le_antisymm hle (hge b)
    calc ∑ a : Fin q, w a * unifTransportKernel w a b
        = ∑ a : Fin q, w a * (if a = b then 1 else 0) :=
          Finset.sum_congr rfl fun a _ => by simp [unifTransportKernel, hD0]
      _ = w b := by simp
      _ = (q : ℝ)⁻¹ := hwb
  · have hterm : ∀ a : Fin q,
        w a * unifTransportKernel w a b
          = (if a = b then min (w a) (q : ℝ)⁻¹ else 0)
            + excessAt w a * (deficitAt w b / totalDeficit w) := by
      intro a; unfold unifTransportKernel
      by_cases hwa : w a = 0
      · have hneg : -(q : ℝ)⁻¹ ≤ 0 := by linarith [inv_nonneg.mpr (Nat.cast_nonneg q : (0 : ℝ) ≤ (q : ℝ))]
        have hex0 : excessAt w a = 0 := by
          unfold excessAt; rw [hwa]; simp [max_eq_right hneg]
        simp [hwa, hex0]
      · have hnot : ¬ (w a = 0 ∨ totalDeficit w = 0) := by push Not; exact ⟨hwa, hD0⟩
        simp only [if_neg hnot]
        by_cases hab : a = b
        · simp only [if_pos hab]
          field_simp [hwa]
        · simp only [if_neg hab, zero_add]
          field_simp [hwa]
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [totalExcess_eq_totalDeficit hq w hw1]
    have hdiag : (∑ a : Fin q, if a = b then min (w a) (q : ℝ)⁻¹ else 0)
        = min (w b) (q : ℝ)⁻¹ := by simp
    rw [hdiag, mul_div_cancel₀ _ hD0]
    unfold deficitAt
    by_cases hle : w b ≤ (q : ℝ)⁻¹
    · rw [min_eq_left hle, max_eq_left (sub_nonneg.mpr hle)]; ring
    · push Not at hle
      rw [min_eq_right hle.le, max_eq_right (sub_nonpos.mpr hle.le)]; ring

private lemma unifTransportKernel_diag_loss {q : ℕ} (hq : 0 < q) (w : Fin q → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∑ a : Fin q, w a = 1) :
    ∑ a : Fin q, w a * (1 - unifTransportKernel w a a)
      ≤ (1 / 2 : ℝ) * ∑ a : Fin q, |w a - (q : ℝ)⁻¹| := by
  rw [← totalDeficit_eq_half_l1 hq w hw1]
  have hle : ∀ a : Fin q, w a * (1 - unifTransportKernel w a a) ≤ excessAt w a := by
    intro a; unfold unifTransportKernel
    by_cases h : w a = 0 ∨ totalDeficit w = 0
    · simp [h, excessAt, le_max_right]
    · simp only [if_neg h, ite_true]
      push Not at h
      have hD_nn : 0 ≤ totalDeficit w := Finset.sum_nonneg fun x _ => le_max_right _ _
      have h2_nn : 0 ≤ (excessAt w a / w a) * (deficitAt w a / totalDeficit w) :=
        mul_nonneg (div_nonneg (le_max_right _ _) (hw0 a)) (div_nonneg (le_max_right _ _) hD_nn)
      have h1 : w a * (1 - min (w a) (q : ℝ)⁻¹ / w a) = excessAt w a := by
        have hsplit : min (w a) (q : ℝ)⁻¹ + excessAt w a = w a := by
          unfold excessAt
          by_cases hle : w a ≤ (q : ℝ)⁻¹
          · rw [min_eq_left hle, max_eq_right (sub_nonpos.mpr hle), add_zero]
          · push Not at hle
            rw [min_eq_right hle.le, max_eq_left (sub_nonneg.mpr hle.le)]; ring
        rw [mul_sub, mul_one, mul_div_cancel₀ _ h.1]; linarith
      have : w a * (1 - (min (w a) (q : ℝ)⁻¹ / w a
          + (excessAt w a / w a) * (deficitAt w a / totalDeficit w)))
          ≤ w a * (1 - min (w a) (q : ℝ)⁻¹ / w a) :=
        mul_le_mul_of_nonneg_left (by linarith) (hw0 a)
      linarith
  exact (Finset.sum_le_sum fun a _ => hle a).trans_eq (totalExcess_eq_totalDeficit hq w hw1)

/-! ### Section 3: Product correction `marginalCorrect μ` -/

/-- The product-transport corrected law on `Fin m → Fin q` with exact uniform
one-dimensional marginals. -/
noncomputable def marginalCorrect {m q : ℕ} (μ : (Fin m → Fin q) → ℝ) :
    (Fin m → Fin q) → ℝ :=
  fun y => ∑ x : Fin m → Fin q, μ x * ∏ s : Fin m, unifTransportKernel (labelMarginal μ s) (x s) (y s)

private lemma prod_kernel_sum {m q : ℕ} (K : Fin m → Fin q → Fin q → ℝ)
    (hK : ∀ s a, ∑ b : Fin q, K s a b = 1) (x : Fin m → Fin q) :
    ∑ y : Fin m → Fin q, ∏ s : Fin m, K s (x s) (y s) = 1 := by
  have := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin q)))
    (g := fun (s : Fin m) (b : Fin q) => K s (x s) b)
  rw [Fintype.piFinset_univ] at this
  rw [this]
  exact Finset.prod_eq_one fun s _ => hK s (x s)

theorem marginalCorrect_isUniformLabelLaw {m q : ℕ} (hq : 0 < q)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    IsUniformLabelLaw q (marginalCorrect μ) := by
  let K : Fin m → Fin q → Fin q → ℝ := fun s => unifTransportKernel (labelMarginal μ s)
  have hw0 : ∀ s a, 0 ≤ labelMarginal μ s a := fun s a =>
    Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hμ.1 x; exact le_rfl]
  have hK0 : ∀ s a b, 0 ≤ K s a b := fun s a b => unifTransportKernel_nonneg _ (hw0 s) a b
  have hK1 : ∀ s a, ∑ b : Fin q, K s a b = 1 := fun s a => unifTransportKernel_sum_right _ a
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro y
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (hμ.1 x) (Finset.prod_nonneg fun s _ => hK0 s _ _)
  · unfold marginalCorrect
    rw [Finset.sum_comm]
    calc ∑ x : Fin m → Fin q, ∑ y : Fin m → Fin q, μ x * ∏ s : Fin m, K s (x s) (y s)
        = ∑ x : Fin m → Fin q, μ x * ∑ y : Fin m → Fin q, ∏ s : Fin m, K s (x s) (y s) :=
          Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x : Fin m → Fin q, μ x := by
          simp_rw [prod_kernel_sum K hK1, mul_one]
      _ = 1 := hμ.2
  · intro s b
    unfold labelMarginal
    rw [show (∑ y : Fin m → Fin q, if y s = b then marginalCorrect μ y else 0)
        = ∑ y : Fin m → Fin q, ∑ x : Fin m → Fin q,
            if y s = b then μ x * ∏ t : Fin m, K t (x t) (y t) else 0 by
      apply Finset.sum_congr rfl; intro y _; unfold marginalCorrect
      by_cases hy : y s = b
      · rw [if_pos hy]; exact Finset.sum_congr rfl fun x _ => (if_pos hy).symm
      · rw [if_neg hy]; symm; exact Finset.sum_eq_zero fun x _ => if_neg hy]
    rw [Finset.sum_comm]
    have hinner : ∀ x : Fin m → Fin q,
        (∑ y : Fin m → Fin q, if y s = b then μ x * ∏ t : Fin m, K t (x t) (y t) else 0)
          = μ x * K s (x s) b := by
      intro x
      have hfactor : (∑ y : Fin m → Fin q, if y s = b then ∏ t : Fin m, K t (x t) (y t) else 0)
          = K s (x s) b := by
        let g : (t : Fin m) → Fin q → ℝ := fun t c =>
          if t = s then (if c = b then K s (x s) b else 0) else K t (x t) c
        have hg : ∀ y : Fin m → Fin q,
            (if y s = b then ∏ t : Fin m, K t (x t) (y t) else 0) = ∏ t : Fin m, g t (y t) := by
          intro y
          by_cases hy : y s = b
          · rw [if_pos hy]; apply Finset.prod_congr rfl; intro t _
            by_cases ht : t = s
            · subst ht; simp [g, hy]
            · simp [g, ht]
          · rw [if_neg hy]; symm
            exact Finset.prod_eq_zero (Finset.mem_univ s) (by simp [g, hy])
        simp_rw [hg]
        have := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin q))) (g := g)
        rw [Fintype.piFinset_univ] at this; rw [this]
        rw [Fintype.prod_eq_single s]
        · simp [g]
        · intro t ht; simp [g, ht, hK1 t (x t)]
      calc (∑ y : Fin m → Fin q, if y s = b then μ x * ∏ t : Fin m, K t (x t) (y t) else 0)
          = μ x * ∑ y : Fin m → Fin q, if y s = b then ∏ t : Fin m, K t (x t) (y t) else 0 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro y _; by_cases hy : y s = b <;> simp [hy]
        _ = μ x * K s (x s) b := by rw [hfactor]
    simp_rw [hinner]
    calc (∑ x : Fin m → Fin q, μ x * K s (x s) b)
        = ∑ a : Fin q, ∑ x : Fin m → Fin q, if x s = a then μ x * K s a b else 0 := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _
          rw [Finset.sum_eq_single (x s)]
          · simp
          · intro a _ ha; simp [ha.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
      _ = ∑ a : Fin q, labelMarginal μ s a * K s a b := by
          apply Finset.sum_congr rfl; intro a _
          unfold labelMarginal; rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
      _ = (q : ℝ)⁻¹ := unifTransportKernel_pushforward hq _ (hw0 s) (hμ.marginal_sum s) b
      _ = 1 / (q : ℝ) := by rw [one_div]

/-- `ℓ¹` distance between `μ` and `marginalCorrect μ`. -/
theorem labelLawL1_marginalCorrect_le {m q : ℕ} (hq : 0 < q)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hdev : ∀ s : Fin m, coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹) :
    labelLawL1 μ (marginalCorrect μ)
      ≤ (m : ℝ) * Real.sqrt C * (q : ℝ)⁻¹ * Real.sqrt ((q : ℝ)⁻¹) := by
  classical
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  let K : Fin m → Fin q → Fin q → ℝ := fun s => unifTransportKernel (labelMarginal μ s)
  have hw0 : ∀ s a, 0 ≤ labelMarginal μ s a := fun s a =>
    Finset.sum_nonneg fun x _ => by split_ifs <;> [exact hμ.1 x; exact le_rfl]
  have hK0 : ∀ s a b, 0 ≤ K s a b := fun s a b => unifTransportKernel_nonneg _ (hw0 s) a b
  have hK1 : ∀ s a, ∑ b : Fin q, K s a b = 1 := fun s a => unifTransportKernel_sum_right _ a
  -- Coupling bound: `labelLawL1 μ (marginalCorrect μ) ≤ 2 * Pr[X ≠ Y]`.
  have hl1_le_prob : labelLawL1 μ (marginalCorrect μ)
      ≤ 2 * ∑ x : Fin m → Fin q, μ x * (1 - ∏ s : Fin m, K s (x s) (x s)) := by
    let P : (Fin m → Fin q) → (Fin m → Fin q) → ℝ :=
      fun x y => μ x * ∏ s : Fin m, K s (x s) (y s)
    have hdiag : ∀ y : Fin m → Fin q, |μ y - marginalCorrect μ y|
        ≤ (μ y - P y y) + ∑ x ∈ Finset.univ.erase y, P x y := by
      intro y
      have hrow : μ y = ∑ x : Fin m → Fin q, P y x := by
        dsimp [P]; rw [← Finset.mul_sum, prod_kernel_sum K hK1, mul_one]
      have hcol : marginalCorrect μ y = ∑ x : Fin m → Fin q, P x y := rfl
      have h1 : μ y - marginalCorrect μ y
          = (∑ x ∈ Finset.univ.erase y, P y x) - (∑ x ∈ Finset.univ.erase y, P x y) := by
        rw [hrow, hcol,
          ← Finset.add_sum_erase Finset.univ (fun x => P y x) (Finset.mem_univ y),
          ← Finset.add_sum_erase Finset.univ (fun x => P x y) (Finset.mem_univ y)]
        ring
      have hA : 0 ≤ ∑ x ∈ Finset.univ.erase y, P y x :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 y) (Finset.prod_nonneg fun s _ => hK0 s _ _)
      have hB : 0 ≤ ∑ x ∈ Finset.univ.erase y, P x y :=
        Finset.sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (Finset.prod_nonneg fun s _ => hK0 s _ _)
      have hA_eq : ∑ x ∈ Finset.univ.erase y, P y x = μ y - P y y := by
        have := Finset.add_sum_erase Finset.univ (fun x => P y x) (Finset.mem_univ y)
        linarith
      rw [h1, ← hA_eq]
      exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg hA, abs_of_nonneg hB])
    have hsum_eq : ∑ y : Fin m → Fin q, (∑ x ∈ Finset.univ.erase y, P x y)
        = ∑ x : Fin m → Fin q, (μ x - P x x) := by
      calc (∑ y : Fin m → Fin q, ∑ x ∈ Finset.univ.erase y, P x y)
          = ∑ y : Fin m → Fin q, ∑ x : Fin m → Fin q, if x = y then 0 else P x y := by
              apply Finset.sum_congr rfl; intro y _
              have hset : Finset.univ.erase y = Finset.univ.filter (fun x => x ≠ y) := by
                ext x; simp
              rw [hset, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro x _; by_cases hx : x = y <;> simp [hx]
        _ = ∑ x : Fin m → Fin q, ∑ y : Fin m → Fin q, if x = y then 0 else P x y := Finset.sum_comm
        _ = ∑ x : Fin m → Fin q, ∑ y ∈ Finset.univ.erase x, P x y := by
              apply Finset.sum_congr rfl; intro x _
              have hset : Finset.univ.erase x = Finset.univ.filter (fun y => x ≠ y) := by
                ext y; simp [ne_comm]
              rw [hset, Finset.sum_filter]
              apply Finset.sum_congr rfl; intro y _; by_cases hy : x = y <;> simp [hy]
        _ = ∑ x : Fin m → Fin q, (μ x - P x x) := by
              apply Finset.sum_congr rfl; intro x _
              have hrow : μ x = ∑ y : Fin m → Fin q, P x y := by
                dsimp [P]; rw [← Finset.mul_sum, prod_kernel_sum K hK1, mul_one]
              have := Finset.add_sum_erase Finset.univ (fun y => P x y) (Finset.mem_univ x)
              linarith
    unfold labelLawL1
    calc (∑ y : Fin m → Fin q, |μ y - marginalCorrect μ y|)
        ≤ ∑ y : Fin m → Fin q, ((μ y - P y y) + ∑ x ∈ Finset.univ.erase y, P x y) :=
          Finset.sum_le_sum fun y _ => hdiag y
      _ = 2 * ∑ x : Fin m → Fin q, (μ x - P x x) := by
          rw [Finset.sum_add_distrib, hsum_eq]; ring
      _ = 2 * ∑ x : Fin m → Fin q, μ x * (1 - ∏ s : Fin m, K s (x s) (x s)) := by
          congr 1; apply Finset.sum_congr rfl; intro x _; dsimp [P]; ring
  -- Union bound: `1 - ∏ s, p_s ≤ ∑ s, (1 - p_s)`.
  have hunion : ∀ p : Fin m → ℝ, (∀ s, 0 ≤ p s ∧ p s ≤ 1) →
      1 - ∏ s : Fin m, p s ≤ ∑ s : Fin m, (1 - p s) := by
    intro p hp
    have haux : ∀ S : Finset (Fin m), 1 - ∏ s ∈ S, p s ≤ ∑ s ∈ S, (1 - p s) := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        have hpa := hp a
        have hps : 0 ≤ ∏ s ∈ S, p s := Finset.prod_nonneg fun s _ => (hp s).1
        have hps1 : ∏ s ∈ S, p s ≤ 1 := by
          clear hpa hps ih ha
          induction S using Finset.induction_on with
          | empty => simp
          | insert b T hb ihT =>
            rw [Finset.prod_insert hb]
            have hpb := hp b
            have hpt : 0 ≤ ∏ s ∈ T, p s := Finset.prod_nonneg fun s _ => (hp s).1
            nlinarith
        nlinarith [ih, hpa.1, hpa.2, hps, hps1]
    exact haux Finset.univ
  -- Bound each coordinate's L1 error via Cauchy–Schwarz.
  have hcs : ∀ s : Fin m, ∑ a : Fin q, |labelMarginal μ s a - (q : ℝ)⁻¹|
      ≤ Real.sqrt C * (q : ℝ)⁻¹ * Real.sqrt ((q : ℝ)⁻¹) := by
    intro s
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin q))
      (fun _ => (1 : ℝ)) (fun a => |labelMarginal μ s a - (q : ℝ)⁻¹|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at h1
    have h2 : ∑ a : Fin q, (labelMarginal μ s a - (q : ℝ)⁻¹) ^ 2 ≤ C * ((q : ℝ) ^ 4)⁻¹ := by
      have := hdev s
      unfold coordinateMarginalDeviationSq labelVectorL2DistSq uniformLabelVector at this
      simpa [one_div] using this
    have hsq : (∑ a : Fin q, |labelMarginal μ s a - (q : ℝ)⁻¹|) ^ 2
        ≤ (Real.sqrt C * (q : ℝ)⁻¹ * Real.sqrt ((q : ℝ)⁻¹)) ^ 2 := by
      have hprod := h1.trans (mul_le_mul_of_nonneg_left h2 hqpos.le)
      have hrhs : (Real.sqrt C * (q : ℝ)⁻¹ * Real.sqrt ((q : ℝ)⁻¹)) ^ 2
          = (q : ℝ) * (C * ((q : ℝ) ^ 4)⁻¹) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hC0, Real.sq_sqrt (inv_nonneg.mpr hqpos.le)]
        field_simp [hqpos.ne']
      rw [hrhs]; exact hprod
    have hsum_nn : 0 ≤ ∑ a : Fin q, |labelMarginal μ s a - (q : ℝ)⁻¹| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hrhs_nn : 0 ≤ Real.sqrt C * (q : ℝ)⁻¹ * Real.sqrt ((q : ℝ)⁻¹) := by positivity
    nlinarith [hsq, hsum_nn, hrhs_nn]
  calc labelLawL1 μ (marginalCorrect μ)
      ≤ 2 * ∑ x : Fin m → Fin q, μ x * (1 - ∏ s : Fin m, K s (x s) (x s)) := hl1_le_prob
    _ ≤ 2 * ∑ x : Fin m → Fin q, μ x * ∑ s : Fin m, (1 - K s (x s) (x s)) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum; intro x _
        apply mul_le_mul_of_nonneg_left _ (hμ.1 x)
        exact hunion _ fun s => ⟨hK0 s _ _,
          (Finset.single_le_sum (fun b _ => hK0 s (x s) b) (Finset.mem_univ (x s))).trans_eq (hK1 s (x s))⟩
    _ = 2 * ∑ s : Fin m, ∑ a : Fin q, labelMarginal μ s a * (1 - K s a a) := by
        congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro s _
        calc (∑ x : Fin m → Fin q, μ x * (1 - K s (x s) (x s)))
            = ∑ a : Fin q, ∑ x : Fin m → Fin q, if x s = a then μ x * (1 - K s a a) else 0 := by
              rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _
              rw [Finset.sum_eq_single (x s)]
              · simp
              · intro a _ ha; simp [ha.symm]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = ∑ a : Fin q, labelMarginal μ s a * (1 - K s a a) := by
              apply Finset.sum_congr rfl; intro a _
              unfold labelMarginal; rw [Finset.sum_mul]
              apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
    _ ≤ 2 * ∑ s : Fin m, (1 / 2 : ℝ) * ∑ a : Fin q, |labelMarginal μ s a - (q : ℝ)⁻¹| := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Finset.sum_le_sum fun s _ => unifTransportKernel_diag_loss hq _ (hw0 s) (hμ.marginal_sum s)
    _ = ∑ s : Fin m, ∑ a : Fin q, |labelMarginal μ s a - (q : ℝ)⁻¹| := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _; ring
    _ ≤ ∑ _s : Fin m, (Real.sqrt C * (q : ℝ)⁻¹ * Real.sqrt ((q : ℝ)⁻¹)) :=
        Finset.sum_le_sum fun s _ => hcs s
    _ = (m : ℝ) * Real.sqrt C * (q : ℝ)⁻¹ * Real.sqrt ((q : ℝ)⁻¹) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring

/-! ### Section 4: Leaf-integration bound for `pGraph` under `R_id` -/

private lemma labelMarginal_le_of_dev {m q : ℕ} (hq : 0 < q)
    {μ : (Fin m → Fin q) → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hdev : ∀ s : Fin m, coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (s : Fin m) (a : Fin q) :
    labelMarginal μ s a ≤ (1 + Real.sqrt C * (q : ℝ)⁻¹) * (q : ℝ)⁻¹ := by
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsq : (labelMarginal μ s a - (q : ℝ)⁻¹) ^ 2 ≤ C * ((q : ℝ) ^ 4)⁻¹ := by
    have hsingle := Finset.single_le_sum
      (f := fun b : Fin q => (labelMarginal μ s b - (q : ℝ)⁻¹) ^ 2)
      (fun b _ => sq_nonneg _) (Finset.mem_univ a)
    have hd := hdev s
    unfold coordinateMarginalDeviationSq labelVectorL2DistSq uniformLabelVector at hd
    exact hsingle.trans (by simpa [one_div] using hd)
  have hbound : (Real.sqrt C * ((q : ℝ) ^ 2)⁻¹) ^ 2 = C * ((q : ℝ) ^ 4)⁻¹ := by
    rw [mul_pow, Real.sq_sqrt hC0]; field_simp [hqpos.ne']
  have habs : labelMarginal μ s a - (q : ℝ)⁻¹ ≤ Real.sqrt C * ((q : ℝ) ^ 2)⁻¹ := by
    have hnn : 0 ≤ Real.sqrt C * ((q : ℝ) ^ 2)⁻¹ := by positivity
    nlinarith [hsq, hbound, hnn]
  calc labelMarginal μ s a
      ≤ (q : ℝ)⁻¹ + Real.sqrt C * ((q : ℝ) ^ 2)⁻¹ := by linarith
    _ = (1 + Real.sqrt C * (q : ℝ)⁻¹) * (q : ℝ)⁻¹ := by field_simp [hqpos.ne']

/-- Stronger version taking reachability inside `H.induce S`, which is preserved when peeling a leaf. -/
private lemma sum_rooted_induce_R_id_le {m q : ℕ}
    (H : SimpleGraph (Fin (m + 1)))
    (L : Fin (m + 1) → (Fin m → Fin q) → ℝ)
    (hL0 : ∀ i x, 0 ≤ L i x)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hLM : ∀ i s a, labelMarginal (L i) s a ≤ M)
    (n : ℕ) :
    ∀ (S : Finset (Fin (m + 1))), S.card = n →
      ∀ (r : Fin (m + 1)) (hr : r ∈ S) (x0 : Fin m → Fin q),
        (∀ v : S, (H.induce (S : Set (Fin (m + 1)))).Reachable ⟨r, hr⟩ v) →
        (∑ C : S → (Fin m → Fin q),
          if C ⟨r, hr⟩ = x0 ∧ (∀ u v : S, ∀ hlt : u.1.val < v.1.val, H.Adj u.1 v.1 →
            C v ⟨u.1.val, by have := v.1.isLt; omega⟩ = C u ⟨v.1.val - 1, by have := v.1.isLt; omega⟩)
          then ∏ u ∈ S.attach.erase ⟨r, hr⟩, L u.1 (C u) else 0)
        ≤ M ^ (n - 1) := by
  classical
  induction n with
  | zero =>
    intro S hcard r hr _ _
    have := Finset.card_pos.mpr ⟨r, hr⟩; omega
  | succ n ih =>
    intro S hcard r hr x0 hconn
    by_cases hn0 : n = 0
    · subst hn0
      have hS1 : S = {r} := Finset.card_eq_one.mp hcard |>.elim fun a ha => by
        have : r = a := by simpa [ha] using hr
        rwa [this]
      simp only [Nat.add_sub_cancel, pow_zero]
      have her : S.attach.erase ⟨r, hr⟩ = ∅ := by
        ext ⟨u, hu⟩; simp only [Finset.mem_erase, Finset.mem_attach, and_true, Finset.notMem_empty, iff_false, not_not]
        apply Subtype.ext; have : u ∈ ({r} : Finset _) := by rwa [← hS1]
        simpa using this
      rw [her]
      let c0 : S → (Fin m → Fin q) := fun _ => x0
      calc (∑ C : S → (Fin m → Fin q), if C ⟨r, hr⟩ = x0 ∧
              (∀ u v : S, ∀ hlt : u.1.val < v.1.val, H.Adj u.1 v.1 →
                C v ⟨u.1.val, by have := v.1.isLt; omega⟩ = C u ⟨v.1.val - 1, by have := v.1.isLt; omega⟩)
              then (1 : ℝ) else 0)
          ≤ ∑ C : S → (Fin m → Fin q), if C = c0 then (1 : ℝ) else 0 := by
            apply Finset.sum_le_sum; intro C _
            by_cases hc : C = c0
            · rw [if_pos hc]; split_ifs <;> norm_num
            · rw [if_neg hc]
              have hne : C ⟨r, hr⟩ ≠ x0 := fun h => hc (funext fun ⟨u, hu⟩ => by
                have hur : u = r := by
                  have hmem : u ∈ ({r} : Finset (Fin (m + 1))) := by rwa [← hS1]
                  exact Finset.mem_singleton.mp hmem
                subst hur; exact h)
              have hfalse : ¬ (C ⟨r, hr⟩ = x0 ∧
                (∀ u v : S, ∀ hlt : u.1.val < v.1.val, H.Adj u.1 v.1 →
                  C v ⟨u.1.val, by have := v.1.isLt; omega⟩ = C u ⟨v.1.val - 1, by have := v.1.isLt; omega⟩)) :=
                fun hh => hne hh.1
              rw [if_neg hfalse]
        _ = 1 := by simp
    · let GS := H.induce (S : Set (Fin (m + 1)))
      haveI : Nonempty S := ⟨⟨r, hr⟩⟩
      have hGSconn : GS.Connected :=
        ⟨fun a b => (hconn a).symm.trans (hconn b)⟩
      obtain ⟨T, hTle, hTtree⟩ := hGSconn.exists_isTree_le
      let dist : S → ℕ := fun v => (rootPathOn hTtree ⟨r, hr⟩ v).length
      have hSatt_ne : S.attach.Nonempty := ⟨⟨r, hr⟩, Finset.mem_attach _ _⟩
      obtain ⟨v, _, hv_max⟩ := Finset.exists_max_image S.attach dist hSatt_ne
      have hv_ne_r : v ≠ ⟨r, hr⟩ := by
        intro hvr
        have hge2 : 1 < S.card := by omega
        obtain ⟨w, hw, hwr⟩ := Finset.exists_mem_ne hge2 r
        have hw_pos : 1 ≤ dist ⟨w, hw⟩ := by
          dsimp [dist]; by_contra h0; push Not at h0
          have hl0 : (rootPathOn hTtree ⟨r, hr⟩ ⟨w, hw⟩).length = 0 := by omega
          have := SimpleGraph.Walk.eq_of_length_eq_zero hl0
          exact hwr (congrArg Subtype.val this).symm
        have := hv_max ⟨w, hw⟩ (Finset.mem_attach _ _)
        rw [hvr] at this
        have h0 : dist ⟨r, hr⟩ = 0 := by
          dsimp [dist]
          have := (hTtree.existsUnique_path ⟨r, hr⟩ ⟨r, hr⟩).unique
            (rootPathOn_isPath hTtree _ _) SimpleGraph.Walk.IsPath.nil
          rw [this]; rfl
        omega
      let pv := rootPathOn hTtree ⟨r, hr⟩ v
      have hpv_pos : 0 < pv.length := by
        by_contra h0; push Not at h0
        have := SimpleGraph.Walk.eq_of_length_eq_zero (by omega : pv.length = 0)
        exact hv_ne_r (congrArg id this).symm
      let par : S := pv.getVert (pv.length - 1)
      have hpar_adj_T : T.Adj par v := by
        have := pv.adj_getVert_succ (i := pv.length - 1) (by omega)
        rwa [show pv.length - 1 + 1 = pv.length by omega, pv.getVert_length] at this
      have hpar_adj_H : H.Adj par.1 v.1 := hTle hpar_adj_T
      have hpar_ne_v : par ≠ v := hpar_adj_T.ne
      let S' : Finset (Fin (m + 1)) := S.erase v.1
      have hS'_card : S'.card = n := by rw [Finset.card_erase_of_mem v.2, hcard]; omega
      have hr' : r ∈ S' := Finset.mem_erase.mpr ⟨fun h => hv_ne_r (Subtype.ext h.symm), hr⟩
      have hpar' : par.1 ∈ S' := Finset.mem_erase.mpr ⟨fun h => hpar_ne_v (Subtype.ext h), par.2⟩
      -- Removing the max-distance vertex `v` leaves `S'` connected to `r`.
      have hconn' : ∀ w : S', (H.induce (S' : Set (Fin (m + 1)))).Reachable ⟨r, hr'⟩ w := by
        intro ⟨w, hw⟩
        have hwS : w ∈ S := Finset.mem_of_mem_erase hw
        have hw_ne : w ≠ v.1 := (Finset.mem_erase.mp hw).1
        let pw := rootPathOn hTtree ⟨r, hr⟩ ⟨w, hwS⟩
        have hv_notin : v ∉ pw.support := by
          intro hmem
          have h1 : (pw.takeUntil v hmem).IsPath := (rootPathOn_isPath hTtree _ _).takeUntil hmem
          have heq : pw.takeUntil v hmem = pv :=
            (hTtree.existsUnique_path ⟨r, hr⟩ v).unique h1 (rootPathOn_isPath hTtree _ _)
          have hdrop := pw.take_spec hmem
          have hlen_sum := congrArg SimpleGraph.Walk.length hdrop
          rw [SimpleGraph.Walk.length_append, heq] at hlen_sum
          have hd_pos : 0 < (pw.dropUntil v hmem).length := by
            by_contra h0; push Not at h0
            have hlen_ne := SimpleGraph.Walk.eq_of_length_eq_zero (by omega : (pw.dropUntil v hmem).length = 0)
            exact hw_ne (congrArg Subtype.val hlen_ne).symm
          have hle := hv_max ⟨w, hwS⟩ (Finset.mem_attach _ _)
          change pw.length ≤ pv.length at hle
          omega
        have hlift : ∀ {a b : S} (wk : T.Walk a b) (ha : a ≠ v) (hb : b ≠ v), v ∉ wk.support →
            (H.induce (S' : Set (Fin (m + 1)))).Reachable
              ⟨a.1, Finset.mem_erase.mpr ⟨fun h => ha (Subtype.ext h), a.2⟩⟩
              ⟨b.1, Finset.mem_erase.mpr ⟨fun h => hb (Subtype.ext h), b.2⟩⟩ := by
          intro a b wk ha hb; induction wk with
          | nil => intro _; exact SimpleGraph.Reachable.refl _
          | @cons a c b hadj rest ihw =>
            intro hn
            have hc_ne : c ≠ v := fun h => hn (by subst h; simp [SimpleGraph.Walk.start_mem_support])
            have hrest_n : v ∉ rest.support := fun h => hn (List.mem_cons_of_mem _ h)
            have hstep : (H.induce (S' : Set (Fin (m + 1)))).Adj
                ⟨a.1, Finset.mem_erase.mpr ⟨fun h => ha (Subtype.ext h), a.2⟩⟩
                ⟨c.1, Finset.mem_erase.mpr ⟨fun h => hc_ne (Subtype.ext h), c.2⟩⟩ := hTle hadj
            exact hstep.reachable.trans (ihw hc_ne hb hrest_n)
        exact hlift pw hv_ne_r.symm (fun h => hw_ne (congrArg Subtype.val h)) hv_notin
      -- Split `S → (Fin m → Fin q)` into `(S' → (Fin m → Fin q)) × (Fin m → Fin q)`.
      let spl : (S → (Fin m → Fin q)) ≃ (S' → (Fin m → Fin q)) × (Fin m → Fin q) :=
        { toFun := fun C => (fun u => C ⟨u.1, Finset.mem_of_mem_erase u.2⟩, C v)
          invFun := fun ⟨C', y⟩ u =>
            if hu : u = v then y else C' ⟨u.1, Finset.mem_erase.mpr ⟨fun h => hu (Subtype.ext h), u.2⟩⟩
          left_inv := fun C => funext fun u => by by_cases hu : u = v <;> simp [hu]
          right_inv := fun ⟨C', y⟩ => by
            ext u
            · have : (⟨u.1, Finset.mem_of_mem_erase u.2⟩ : S) ≠ v :=
                fun h => (Finset.mem_erase.mp u.2).1 (congrArg Subtype.val h)
              simp [this]
            · simp }
      -- Edge condition between `v` and `par` constrains one coordinate of `y := C v`!
      let layerV : Fin m :=
        if h : par.1.val < v.1.val then ⟨par.1.val, by have := v.1.isLt; omega⟩
        else ⟨par.1.val - 1, by
          have := par.1.isLt; have := v.1.isLt
          have hgt : v.1.val < par.1.val :=
            (lt_or_gt_of_ne (fun heq => H.ne_of_adj hpar_adj_H (Fin.ext heq))).resolve_left h
          omega⟩
      let targetVal : (S' → (Fin m → Fin q)) → Fin q := fun C' =>
        if h : par.1.val < v.1.val then C' ⟨par.1, hpar'⟩ ⟨v.1.val - 1, by have := v.1.isLt; omega⟩
        else C' ⟨par.1, hpar'⟩ ⟨v.1.val, by
          have := par.1.isLt; have := v.1.isLt
          have hgt : v.1.val < par.1.val :=
            (lt_or_gt_of_ne (fun heq => H.ne_of_adj hpar_adj_H (Fin.ext heq))).resolve_left h
          omega⟩
      let goodFull : (S → (Fin m → Fin q)) → Prop := fun C =>
        C ⟨r, hr⟩ = x0 ∧ ∀ u1 u2 : S, ∀ hlt : u1.1.val < u2.1.val, H.Adj u1.1 u2.1 →
          C u2 ⟨u1.1.val, by have := u2.1.isLt; omega⟩ = C u1 ⟨u2.1.val - 1, by have := u2.1.isLt; omega⟩
      let goodSub : (S' → (Fin m → Fin q)) → Prop := fun C' =>
        C' ⟨r, hr'⟩ = x0 ∧ ∀ u1 u2 : S', ∀ hlt : u1.1.val < u2.1.val, H.Adj u1.1 u2.1 →
          C' u2 ⟨u1.1.val, by have := u2.1.isLt; omega⟩ = C' u1 ⟨u2.1.val - 1, by have := u2.1.isLt; omega⟩
      have hdrop : ∀ C' y, goodFull (spl.symm (C', y)) → goodSub C' ∧ y layerV = targetVal C' := by
        intro C' y ⟨hrx, hall⟩
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have hne : (⟨r, hr⟩ : S) ≠ v := hv_ne_r.symm
          simpa [spl, hne] using hrx
        · intro u1 u2 hlt hadj
          have h1 : (⟨u1.1, Finset.mem_of_mem_erase u1.2⟩ : S) ≠ v :=
            fun h => (Finset.mem_erase.mp u1.2).1 (congrArg Subtype.val h)
          have h2 : (⟨u2.1, Finset.mem_of_mem_erase u2.2⟩ : S) ≠ v :=
            fun h => (Finset.mem_erase.mp u2.2).1 (congrArg Subtype.val h)
          simpa [spl, h1, h2] using hall ⟨u1.1, Finset.mem_of_mem_erase u1.2⟩
            ⟨u2.1, Finset.mem_of_mem_erase u2.2⟩ hlt hadj
        · dsimp [layerV, targetVal]
          rcases lt_or_gt_of_ne (H.ne_of_adj hpar_adj_H) with hlt | hgt
          · have hlt' : par.1.val < v.1.val := hlt
            simp only [dif_pos hlt']
            have := hall par v hlt hpar_adj_H
            simpa [spl, hpar_ne_v] using this
          · have hnot : ¬ par.1.val < v.1.val := not_lt.mpr hgt.le
            simp only [dif_neg hnot]
            have := hall v par hgt hpar_adj_H.symm
            simpa [spl, hpar_ne_v] using this.symm
      have hprod_split : ∀ C' y,
          (∏ u ∈ S.attach.erase ⟨r, hr⟩, L u.1 (spl.symm (C', y) u))
            = L v.1 y * ∏ u ∈ S'.attach.erase ⟨r, hr'⟩, L u.1 (C' u) := fun C' y => by
        have hv_mem : v ∈ S.attach.erase ⟨r, hr⟩ := Finset.mem_erase.mpr ⟨hv_ne_r, Finset.mem_attach _ _⟩
        have h1 : (∏ u ∈ S.attach.erase ⟨r, hr⟩, L u.1 (spl.symm (C', y) u))
            = L v.1 (spl.symm (C', y) v)
              * ∏ u ∈ (S.attach.erase ⟨r, hr⟩).erase v, L u.1 (spl.symm (C', y) u) :=
          (Finset.mul_prod_erase _ _ hv_mem).symm
        rw [h1]
        congr 1
        · simp [spl]
        · symm; refine Finset.prod_nbij (fun u => ⟨u.1, Finset.mem_of_mem_erase u.2⟩) ?_ ?_ ?_ ?_
          · intro u hu
            have hne_r : u.1 ≠ r := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
            have hne_v : u.1 ≠ v.1 := (Finset.mem_erase.mp u.2).1
            exact Finset.mem_erase.mpr ⟨fun h => hne_v (congrArg Subtype.val h),
              Finset.mem_erase.mpr ⟨fun h => hne_r (congrArg Subtype.val h), Finset.mem_attach _ _⟩⟩
          · intro a _ b _ h; exact Subtype.ext (congrArg (fun x : S => x.1) h)
          · intro u hu
            have hne_v : u.1 ≠ v.1 := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
            have hne_r : u.1 ≠ r := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1 (Subtype.ext h)
            exact ⟨⟨u.1, Finset.mem_erase.mpr ⟨hne_v, u.2⟩⟩,
              Finset.mem_erase.mpr ⟨fun h => hne_r (congrArg Subtype.val h), Finset.mem_attach _ _⟩, rfl⟩
          · intro u _
            have hne_v : (⟨u.1, Finset.mem_of_mem_erase u.2⟩ : S) ≠ v :=
              fun h => (Finset.mem_erase.mp u.2).1 (congrArg Subtype.val h)
            simp [spl, hne_v]
      rw [← Fintype.sum_equiv spl.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
      change (∑ C' : S' → (Fin m → Fin q), ∑ y : Fin m → Fin q,
              if goodFull (spl.symm (C', y)) then ∏ u ∈ S.attach.erase ⟨r, hr⟩, L u.1 (spl.symm (C', y) u) else 0) ≤ _
      calc (∑ C' : S' → (Fin m → Fin q), ∑ y : Fin m → Fin q,
              if goodFull (spl.symm (C', y)) then ∏ u ∈ S.attach.erase ⟨r, hr⟩, L u.1 (spl.symm (C', y) u) else 0)
          ≤ ∑ C' : S' → (Fin m → Fin q), ∑ y : Fin m → Fin q,
              if goodSub C' ∧ y layerV = targetVal C'
              then L v.1 y * ∏ u ∈ S'.attach.erase ⟨r, hr'⟩, L u.1 (C' u) else 0 := by
            apply Finset.sum_le_sum; intro C' _
            apply Finset.sum_le_sum; intro y _
            rw [hprod_split C' y]
            by_cases h1 : goodFull (spl.symm (C', y))
            · rw [if_pos h1, if_pos (hdrop C' y h1)]
            · rw [if_neg h1]; split_ifs
              · exact mul_nonneg (hL0 _ _) (Finset.prod_nonneg fun _ _ => hL0 _ _)
              · exact le_rfl
        _ = ∑ C' : S' → (Fin m → Fin q),
              (if goodSub C' then ∏ u ∈ S'.attach.erase ⟨r, hr'⟩, L u.1 (C' u) else 0)
              * labelMarginal (L v.1) layerV (targetVal C') := by
            apply Finset.sum_congr rfl; intro C' _
            by_cases hC' : goodSub C'
            · simp only [hC', true_and, ite_true]
              unfold labelMarginal; rw [Finset.mul_sum]
              apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
            · simp [hC']
        _ ≤ ∑ C' : S' → (Fin m → Fin q),
              (if goodSub C' then ∏ u ∈ S'.attach.erase ⟨r, hr'⟩, L u.1 (C' u) else 0) * M := by
            apply Finset.sum_le_sum; intro C' _
            apply mul_le_mul_of_nonneg_left (hLM v.1 layerV (targetVal C'))
            split_ifs <;> [exact Finset.prod_nonneg fun _ _ => hL0 _ _; exact le_rfl]
        _ = (∑ C' : S' → (Fin m → Fin q),
              if goodSub C' then ∏ u ∈ S'.attach.erase ⟨r, hr'⟩, L u.1 (C' u) else 0) * M :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ M ^ (n - 1) * M := mul_le_mul_of_nonneg_right (ih S' hS'_card r hr' x0 hconn') hM0
        _ = M ^ n := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]

/-- Telescoping bound on `pGraph μ (R_id m q) H` vs `pGraph ν (R_id m q) H`
using a spanning tree of the active vertex set `S`. -/
lemma abs_pGraph_R_id_sub_le_of_tree {m q : ℕ}
    {μ ν : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hν : IsLabelLaw ν)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hMμ : ∀ s a, labelMarginal μ s a ≤ M)
    (hMν : ∀ s a, labelMarginal ν s a ≤ M)
    (H : SimpleGraph (Fin (m + 1))) (S : Finset (Fin (m + 1)))
    (hS : ∀ u v : Fin (m + 1), H.Adj u v → u ∈ S ∧ v ∈ S)
    (hconn : ∀ r v : S, (H.induce (S : Set (Fin (m + 1)))).Reachable r v) :
    |pGraph μ (R_id m q) H - pGraph ν (R_id m q) H|
      ≤ (S.card : ℝ) * M ^ (S.card - 1) * labelLawL1 μ ν := by
  classical
  let eS := S.orderIsoOfFin rfl
  let laws : ℕ → Fin (m + 1) → (Fin m → Fin q) → ℝ := fun t i =>
    if hi : i ∈ S then
      if (eS.symm ⟨i, hi⟩).val < t then ν else μ
    else μ
  let goodS : (S → (Fin m → Fin q)) → Prop := fun C =>
    ∀ u v : S, ∀ hlt : u.1.val < v.1.val, H.Adj u.1 v.1 →
      C v ⟨u.1.val, by have := v.1.isLt; omega⟩ = C u ⟨v.1.val - 1, by have := v.1.isLt; omega⟩
  let evalS : (Fin (m + 1) → (Fin m → Fin q) → ℝ) → ℝ := fun L =>
    ∑ C : S → (Fin m → Fin q), if goodS C then ∏ u : S, L u.1 (C u) else 0
  have hfactor : ∀ (L : (Fin m → Fin q) → ℝ), (∑ x, L x = 1) →
      pGraph L (R_id m q) H = evalS (fun _ => L) := by
    intro L hL1
    unfold pGraph eventProb wordWeight evalS
    let e := Equiv.piEquivPiSubtypeProd (fun i : Fin (m + 1) => i ∈ S) (fun _ => Fin m → Fin q)
    rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
    have hge_iff : ∀ C1 C2,
        GraphEvent (R_id m q) H (e.symm (C1, C2)) ↔ goodS C1 := fun C1 C2 => by
      unfold GraphEvent goodS
      constructor
      · intro h u v hlt hadj
        have hnot := h u.1 v.1 hlt hadj
        rw [R_id, mem_rowGaugePairRelations_iff _ u.1 v.1 hlt] at hnot
        simpa [e, u.2, v.2] using not_not.mp hnot
      · intro h i j hlt hadj
        have ⟨hi, hj⟩ := hS i j hadj
        rw [R_id, mem_rowGaugePairRelations_iff _ i j hlt]
        have := h ⟨i, hi⟩ ⟨j, hj⟩ hlt hadj
        simpa [e, hi, hj] using this
    have hpsplit : ∀ C1 C2, ∏ i : Fin (m + 1), L (e.symm (C1, C2) i)
        = (∏ u : S, L (C1 u)) * (∏ u : {i : Fin (m + 1) // i ∉ S}, L (C2 u)) := fun C1 C2 => by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (m + 1) => i ∈ S)]
      congr 1
      · symm; refine Finset.prod_nbij (fun u => u.1) ?_ ?_ ?_ ?_
        · intro u _; simp [u.2]
        · intro a _ b _ h; exact Subtype.ext h
        · intro i hi; exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
        · intro u _; simp [e, u.2]
      · symm; refine Finset.prod_nbij (fun u => u.1) ?_ ?_ ?_ ?_
        · intro u _; simp [u.2]
        · intro a _ b _ h; exact Subtype.ext h
        · intro i hi; exact ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩
        · intro u _; simp [e, u.2]
    have htail : (∑ C2 : {i : Fin (m + 1) // i ∉ S} → (Fin m → Fin q),
        ∏ u : {i : Fin (m + 1) // i ∉ S}, L (C2 u)) = 1 := by
      have := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin m → Fin q)))
        (g := fun (_ : {i : Fin (m + 1) // i ∉ S}) (x : Fin m → Fin q) => L x)
      rw [Fintype.piFinset_univ] at this
      rw [this, Finset.prod_const, hL1, one_pow]
    calc _ = (∑ C1 : S → (Fin m → Fin q), if goodS C1 then ∏ u : S, L (C1 u) else 0)
            * (∑ C2 : {i : Fin (m + 1) // i ∉ S} → (Fin m → Fin q),
                ∏ u : {i : Fin (m + 1) // i ∉ S}, L (C2 u)) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro C1 _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro C2 _
          rw [hpsplit]
          by_cases h : goodS C1
          · rw [ite_eq_left ((hge_iff C1 C2).mpr h), ite_eq_left h]
          · rw [ite_eq_right (mt (hge_iff C1 C2).mp h), ite_eq_right h, zero_mul]
      _ = _ := by rw [htail, mul_one]
  have h0 : evalS (laws 0) = pGraph μ (R_id m q) H := by
    rw [hfactor μ hμ.2]; apply Finset.sum_congr rfl; intro C _
    split_ifs <;> [apply Finset.prod_congr rfl; rfl]
    intro u _; simp [laws, u.2]
  have hend : evalS (laws S.card) = pGraph ν (R_id m q) H := by
    rw [hfactor ν hν.2]; apply Finset.sum_congr rfl; intro C _
    split_ifs <;> [apply Finset.prod_congr rfl; rfl]
    intro u _; simp [laws, u.2, (eS.symm u).isLt]
  have htele : ∀ k : ℕ, evalS (laws 0) - evalS (laws k)
      = ∑ t ∈ Finset.range k, (evalS (laws t) - evalS (laws (t + 1))) := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ]; linarith
  have hstep : ∀ t ∈ Finset.range S.card,
      |evalS (laws t) - evalS (laws (t + 1))| ≤ M ^ (S.card - 1) * labelLawL1 μ ν := by
    intro t ht
    have htlt : t < S.card := Finset.mem_range.mp ht
    let r : Fin (m + 1) := (eS ⟨t, htlt⟩).1
    have hr : r ∈ S := (eS ⟨t, htlt⟩).2
    have hdiff_eq : ∀ C : S → (Fin m → Fin q),
        (∏ u : S, laws t u.1 (C u)) - (∏ u : S, laws (t + 1) u.1 (C u))
          = (μ (C ⟨r, hr⟩) - ν (C ⟨r, hr⟩)) * ∏ u ∈ S.attach.erase ⟨r, hr⟩, laws t u.1 (C u) := by
      intro C
      have hr_att : (⟨r, hr⟩ : S) ∈ S.attach := Finset.mem_attach _ _
      have h1 : ∏ u : S, laws t u.1 (C u)
          = laws t r (C ⟨r, hr⟩) * ∏ u ∈ S.attach.erase ⟨r, hr⟩, laws t u.1 (C u) := by
        rw [← Finset.attach_eq_univ]
        exact (Finset.mul_prod_erase S.attach (fun u => laws t u.1 (C u)) hr_att).symm
      have h2 : ∏ u : S, laws (t + 1) u.1 (C u)
          = laws (t + 1) r (C ⟨r, hr⟩) * ∏ u ∈ S.attach.erase ⟨r, hr⟩, laws (t + 1) u.1 (C u) := by
        rw [← Finset.attach_eq_univ]
        exact (Finset.mul_prod_erase S.attach (fun u => laws (t + 1) u.1 (C u)) hr_att).symm
      have heq_rest : ∏ u ∈ S.attach.erase ⟨r, hr⟩, laws (t + 1) u.1 (C u)
          = ∏ u ∈ S.attach.erase ⟨r, hr⟩, laws t u.1 (C u) :=
        Finset.prod_congr rfl fun u hu => by
          have hne : u ≠ ⟨r, hr⟩ := (Finset.mem_erase.mp hu).1
          have hidx_ne : (eS.symm u).val ≠ t := fun h => hne (by
            have := eS.apply_symm_apply u
            rw [show eS.symm u = ⟨t, htlt⟩ from Fin.ext h] at this
            exact this.symm)
          simp only [laws, dif_pos u.2]
          by_cases hlt : (eS.symm u).val < t
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · have hnot : ¬ (eS.symm u).val < t + 1 := by omega
            simp [hlt, hnot]
      have hrt : laws t r = μ := by
        simp [laws, hr, show eS.symm ⟨r, hr⟩ = ⟨t, htlt⟩ from eS.symm_apply_apply ⟨t, htlt⟩]
      have hrt1 : laws (t + 1) r = ν := by
        simp [laws, hr, show eS.symm ⟨r, hr⟩ = ⟨t, htlt⟩ from eS.symm_apply_apply ⟨t, htlt⟩]
      rw [h1, h2, heq_rest, hrt, hrt1]; ring
    have hL0 : ∀ i x, 0 ≤ laws t i x := fun i x => by
      dsimp [laws]; split_ifs <;> [exact hν.1 x; exact hμ.1 x; exact hμ.1 x]
    have hLM : ∀ i s a, labelMarginal (laws t i) s a ≤ M := fun i s a => by
      dsimp [laws]; split_ifs <;> [exact hMν s a; exact hMμ s a; exact hMμ s a]
    calc |evalS (laws t) - evalS (laws (t + 1))|
        = |∑ x0 : Fin m → Fin q, (μ x0 - ν x0) *
            ∑ C : S → (Fin m → Fin q),
              if C ⟨r, hr⟩ = x0 ∧ goodS C
              then ∏ u ∈ S.attach.erase ⟨r, hr⟩, laws t u.1 (C u) else 0| := by
          congr 1; unfold evalS; rw [← Finset.sum_sub_distrib]
          calc _ = ∑ C : S → (Fin m → Fin q),
                    (μ (C ⟨r, hr⟩) - ν (C ⟨r, hr⟩)) *
                    (if goodS C then ∏ u ∈ S.attach.erase ⟨r, hr⟩, laws t u.1 (C u) else 0) := by
                  apply Finset.sum_congr rfl; intro C _
                  by_cases hg : goodS C
                  · rw [if_pos hg, if_pos hg, if_pos hg, hdiff_eq C]
                  · simp [hg]
            _ = ∑ x0 : Fin m → Fin q, ∑ C : S → (Fin m → Fin q),
                    if C ⟨r, hr⟩ = x0 then
                      (μ x0 - ν x0) * (if goodS C then ∏ u ∈ S.attach.erase ⟨r, hr⟩, laws t u.1 (C u) else 0)
                    else 0 := by
                  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro C _
                  rw [Finset.sum_eq_single (C ⟨r, hr⟩)]
                  · simp
                  · intro x0 _ hx0; simp [hx0.symm]
                  · intro h; exact absurd (Finset.mem_univ _) h
            _ = _ := by
                  apply Finset.sum_congr rfl; intro x0 _; rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro C _
                  by_cases hx : C ⟨r, hr⟩ = x0 <;> by_cases hg : goodS C <;> simp [hx, hg]
      _ ≤ ∑ x0 : Fin m → Fin q, |μ x0 - ν x0| *
            |∑ C : S → (Fin m → Fin q),
              if C ⟨r, hr⟩ = x0 ∧ goodS C
              then ∏ u ∈ S.attach.erase ⟨r, hr⟩, laws t u.1 (C u) else 0| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun _ _ => abs_mul _ _
      _ ≤ ∑ x0 : Fin m → Fin q, |μ x0 - ν x0| * M ^ (S.card - 1) := by
          apply Finset.sum_le_sum; intro x0 _
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by
            split_ifs <;> [exact Finset.prod_nonneg fun _ _ => hL0 _ _; exact le_rfl])]
          exact sum_rooted_induce_R_id_le H (laws t) hL0 hM0 hLM S.card S rfl r hr x0 (fun v => hconn ⟨r, hr⟩ v)
      _ = M ^ (S.card - 1) * labelLawL1 μ ν := by
          rw [← Finset.sum_mul]; unfold labelLawL1; ring
  rw [← h0, ← hend, htele S.card]
  calc |∑ t ∈ Finset.range S.card, (evalS (laws t) - evalS (laws (t + 1)))|
      ≤ ∑ t ∈ Finset.range S.card, |evalS (laws t) - evalS (laws (t + 1))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t ∈ Finset.range S.card, (M ^ (S.card - 1) * labelLawL1 μ ν) :=
        Finset.sum_le_sum hstep
    _ = (S.card : ℝ) * M ^ (S.card - 1) * labelLawL1 μ ν := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring

/-- Perturbation bound on `τ` under marginal correction (`O_k(q^(-7/2))`). -/
theorem abs_tau_marginalCorrect_sub_le {m q : ℕ} (hq : 0 < q)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hdev : ∀ s : Fin m, coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹) :
    let M : ℝ := (1 + Real.sqrt C * (q : ℝ)⁻¹) * (q : ℝ)⁻¹
    |tau μ (R_id m q) - tau (marginalCorrect μ) (R_id m q)|
      ≤ (3 * (Nat.choose (m + 1) 3 : ℝ) * (m : ℝ) * Real.sqrt C)
          * (1 + Real.sqrt C * (q : ℝ)⁻¹) ^ 2
          * ((q : ℝ)⁻¹) ^ 3 * Real.sqrt ((q : ℝ)⁻¹) := by
  classical
  intro M
  have hν := marginalCorrect_isUniformLabelLaw hq hμ
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hMμ : ∀ s a, labelMarginal μ s a ≤ M := labelMarginal_le_of_dev hq hC0 hdev
  have hMν : ∀ s a, labelMarginal (marginalCorrect μ) s a ≤ M := fun s a => by
    rw [hν.2 s a, one_div]
    have : 0 ≤ Real.sqrt C * (q : ℝ)⁻¹ * (q : ℝ)⁻¹ := by positivity
    dsimp [M]; linarith
  have hL1 := labelLawL1_marginalCorrect_le hq hμ hC0 hdev
  unfold tau
  rw [← Finset.sum_sub_distrib]
  calc |∑ S ∈ triangles (m + 1), (pGraph μ (R_id m q) (cliqueOn S) - pGraph (marginalCorrect μ) (R_id m q) (cliqueOn S))|
      ≤ ∑ S ∈ triangles (m + 1), |pGraph μ (R_id m q) (cliqueOn S) - pGraph (marginalCorrect μ) (R_id m q) (cliqueOn S)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _S ∈ triangles (m + 1), (3 * M ^ 2 * labelLawL1 μ (marginalCorrect μ)) := by
        apply Finset.sum_le_sum; intro S hS
        have hS3 : S.card = 3 := (Finset.mem_filter.mp hS).2
        have hbound := abs_pGraph_R_id_sub_le_of_tree hμ hν.1 hM0 hMμ hMν (cliqueOn S) S
          (fun u v huv => by simp only [cliqueOn_adj] at huv; exact ⟨huv.2.1, huv.2.2⟩)
          (fun r v => by
            by_cases hrv : r = v
            · subst hrv; exact SimpleGraph.Reachable.refl _
            · exact SimpleGraph.Adj.reachable (by
                show (cliqueOn S).Adj r.1 v.1
                simp only [cliqueOn_adj]
                exact ⟨fun h => hrv (Subtype.ext h), r.2, v.2⟩))
        simpa [hS3] using hbound
    _ = (Nat.choose (m + 1) 3 : ℝ) * (3 * M ^ 2 * labelLawL1 μ (marginalCorrect μ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, triangles_card]
    _ ≤ (Nat.choose (m + 1) 3 : ℝ) * (3 * M ^ 2 * ((m : ℝ) * Real.sqrt C * (q : ℝ)⁻¹ * Real.sqrt ((q : ℝ)⁻¹))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hL1 (by positivity)
    _ = _ := by dsimp [M]; ring

/-- Perturbation bound on `ω` under marginal correction (`O_k(q^(-9/2))`). -/
theorem abs_omega_marginalCorrect_sub_le {m q : ℕ} (hq : 0 < q)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hdev : ∀ s : Fin m, coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹) :
    let M : ℝ := (1 + Real.sqrt C * (q : ℝ)⁻¹) * (q : ℝ)⁻¹
    |omega μ (R_id m q) - omega (marginalCorrect μ) (R_id m q)|
      ≤ (8 * ((fourCycles (m + 1)).card : ℝ) * (m : ℝ) * Real.sqrt C)
          * (1 + Real.sqrt C * (q : ℝ)⁻¹) ^ 3
          * ((q : ℝ)⁻¹) ^ 4 * Real.sqrt ((q : ℝ)⁻¹) := by
  classical
  intro M
  have hν := marginalCorrect_isUniformLabelLaw hq hμ
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hMμ : ∀ s a, labelMarginal μ s a ≤ M := labelMarginal_le_of_dev hq hC0 hdev
  have hMν : ∀ s a, labelMarginal (marginalCorrect μ) s a ≤ M := fun s a => by
    rw [hν.2 s a, one_div]
    have : 0 ≤ Real.sqrt C * (q : ℝ)⁻¹ * (q : ℝ)⁻¹ := by positivity
    dsimp [M]; linarith
  have hL1 := labelLawL1_marginalCorrect_le hq hμ hC0 hdev
  unfold omega
  rw [← Finset.sum_sub_distrib]
  calc |∑ H ∈ fourCycles (m + 1), (omegaComponent μ (R_id m q) H - omegaComponent (marginalCorrect μ) (R_id m q) H)|
      ≤ ∑ H ∈ fourCycles (m + 1), |omegaComponent μ (R_id m q) H - omegaComponent (marginalCorrect μ) (R_id m q) H| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _H ∈ fourCycles (m + 1), (8 * M ^ 3 * labelLawL1 μ (marginalCorrect μ)) := by
        apply Finset.sum_le_sum; intro H hH
        obtain ⟨emb, hemb_inj, hemb_iff, hemb_surj⟩ := mem_fourCycles.mp hH
        let a := emb 0; let b := emb 1; let c := emb 2; let d := emb 3
        have hab : a ≠ b := fun h => by have := hemb_inj h; omega
        have hac : a ≠ c := fun h => by have := hemb_inj h; omega
        have had : a ≠ d := fun h => by have := hemb_inj h; omega
        have hbc : b ≠ c := fun h => by have := hemb_inj h; omega
        have hbd : b ≠ d := fun h => by have := hemb_inj h; omega
        have hcd : c ≠ d := fun h => by have := hemb_inj h; omega
        have hHeq : ∀ u v : Fin (m + 1), H.Adj u v ↔
            (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ (u = b ∧ v = c) ∨ (u = c ∧ v = b) ∨
            (u = c ∧ v = d) ∨ (u = d ∧ v = c) ∨ (u = d ∧ v = a) ∨ (u = a ∧ v = d) := by
          intro u v; constructor
          · intro huv; obtain ⟨i, j, rfl, rfl⟩ := hemb_surj u v huv
            have := (hemb_iff i j).mp huv
            fin_cases i <;> fin_cases j <;> simp_all [cycle4Adj, a, b, c, d]
          · intro h; rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
              ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact (hemb_iff 0 1).mpr (Or.inl rfl)
            · exact (hemb_iff 1 0).mpr (Or.inr rfl)
            · exact (hemb_iff 1 2).mpr (Or.inl rfl)
            · exact (hemb_iff 2 1).mpr (Or.inr rfl)
            · exact (hemb_iff 2 3).mpr (Or.inl rfl)
            · exact (hemb_iff 3 2).mpr (Or.inr rfl)
            · exact (hemb_iff 3 0).mpr (Or.inl rfl)
            · exact (hemb_iff 0 3).mpr (Or.inr rfl)
        let S : Finset (Fin (m + 1)) := {a, b, c, d}
        have hS4 : S.card = 4 := by
          have : [a, b, c, d].Nodup := by simp [hab, hac, had, hbc, hbd, hcd]
          simpa [S] using List.toFinset_card_of_nodup this
        have hS_adj : ∀ u v : Fin (m + 1), H.Adj u v → u ∈ S ∧ v ∈ S := fun u v huv => by
          have := (hHeq u v).mp huv
          rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [S]
        have hconn_H : ∀ r v : S, (H.induce (S : Set (Fin (m + 1)))).Reachable r v := by
          have e1 : (H.induce (S : Set (Fin (m + 1)))).Adj ⟨a, by simp [S]⟩ ⟨b, by simp [S]⟩ := by
            show H.Adj a b; exact (hHeq a b).mpr (Or.inl ⟨rfl, rfl⟩)
          have e2 : (H.induce (S : Set (Fin (m + 1)))).Adj ⟨b, by simp [S]⟩ ⟨c, by simp [S]⟩ := by
            show H.Adj b c; exact (hHeq b c).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          have e3 : (H.induce (S : Set (Fin (m + 1)))).Adj ⟨c, by simp [S]⟩ ⟨d, by simp [S]⟩ := by
            show H.Adj c d; exact (hHeq c d).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
          have hreach_a : ∀ v : S, (H.induce (S : Set (Fin (m + 1)))).Reachable ⟨a, by simp [S]⟩ v := by
            intro ⟨v, hv⟩; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
            rcases hv with rfl | rfl | rfl | rfl
            · exact SimpleGraph.Reachable.refl _
            · exact e1.reachable
            · exact e1.reachable.trans e2.reachable
            · exact (e1.reachable.trans e2.reachable).trans e3.reachable
          intro r v; exact (hreach_a r).symm.trans (hreach_a v)
        have hbd_H : |pGraph μ (R_id m q) H - pGraph (marginalCorrect μ) (R_id m q) H|
            ≤ 4 * M ^ 3 * labelLawL1 μ (marginalCorrect μ) := by
          simpa [hS4] using abs_pGraph_R_id_sub_le_of_tree hμ hν.1 hM0 hMμ hMν H S hS_adj hconn_H
        let ES : Finset (Sym2 (Fin (m + 1))) := Finset.univ.filter (fun e => e ∈ H.edgeSet)
        have hES_eq : ES = {s(a, b), s(b, c), s(c, d), s(d, a)} := by
          ext x; induction x using Sym2.ind with
          | mk u v =>
            simp only [ES, Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.mem_edgeSet,
              hHeq u v, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
            constructor
            · rintro (h | h | h | h | h | h | h | h)
              · exact Or.inl (Or.inl h)
              · exact Or.inl (Or.inr h)
              · exact Or.inr (Or.inl (Or.inl h))
              · exact Or.inr (Or.inl (Or.inr h))
              · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inl (Or.inr h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
            · rintro ((h | h) | (h | h) | (h | h) | (h | h))
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inl h))
              · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
        have hES_card : ES.card = 4 := by
          rw [hES_eq]
          have h1 : s(a, b) ∉ ({s(b, c), s(c, d), s(d, a)} : Finset (Sym2 (Fin (m + 1)))) := by
            simp [Sym2.eq_iff, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
          have h2 : s(b, c) ∉ ({s(c, d), s(d, a)} : Finset (Sym2 (Fin (m + 1)))) := by
            simp [Sym2.eq_iff, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
          have h3 : s(c, d) ∉ ({s(d, a)} : Finset (Sym2 (Fin (m + 1)))) := by
            simp [Sym2.eq_iff, hab, hac, had, hbc, hbd, hcd, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm]
          rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
            Finset.card_insert_of_notMem h3, Finset.card_singleton]
        have hbd_e : ∀ e ∈ ES,
            |pGraph μ (R_id m q) (H.deleteEdges {e}) - pGraph (marginalCorrect μ) (R_id m q) (H.deleteEdges {e})|
              ≤ 4 * M ^ 3 * labelLawL1 μ (marginalCorrect μ) := fun e he => by
          have hSe : ∀ u v : Fin (m + 1), (H.deleteEdges {e}).Adj u v → u ∈ S ∧ v ∈ S :=
            fun u v huv => hS_adj u v (SimpleGraph.deleteEdges_le _ huv)
          have hconn_e : ∀ r v : S, ((H.deleteEdges {e}).induce (S : Set (Fin (m + 1)))).Reachable r v := by
            let G := (H.deleteEdges {e}).induce (S : Set (Fin (m + 1)))
            have hreach_a : ∀ v : S, G.Reachable ⟨a, by simp [S]⟩ v := by
              rw [hES_eq] at he; simp only [Finset.mem_insert, Finset.mem_singleton] at he
              have hadj_of : ∀ x y (hx : x ∈ S) (hy : y ∈ S), H.Adj x y → s(x, y) ≠ e →
                  G.Adj ⟨x, hx⟩ ⟨y, hy⟩ := fun x y _ _ hxy hne => by
                show (H.deleteEdges {e}).Adj x y; simp [SimpleGraph.deleteEdges_adj, hxy, hne]
              have e1 : H.Adj a b := (hHeq a b).mpr (Or.inl ⟨rfl, rfl⟩)
              have e2 : H.Adj b c := (hHeq b c).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
              have e3 : H.Adj c d := (hHeq c d).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))
              have e4 : H.Adj d a := (hHeq d a).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))))
              have hne_pair : ∀ x1 y1 x2 y2 : Fin (m + 1),
                  (x1 ≠ x2 ∨ y1 ≠ y2) → (x1 ≠ y2 ∨ y1 ≠ x2) → s(x1, y1) ≠ s(x2, y2) := by
                intro x1 y1 x2 y2 h1 h2 heq
                rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact h1.elim (· rfl) (· rfl)
                · exact h2.elim (· rfl) (· rfl)
              rcases he with rfl | rfl | rfl | rfl
              · have g2 := hadj_of b c (by simp [S]) (by simp [S]) e2 (hne_pair _ _ _ _ (Or.inl hab.symm) (Or.inr hac.symm))
                have g3 := hadj_of c d (by simp [S]) (by simp [S]) e3 (hne_pair _ _ _ _ (Or.inl hac.symm) (Or.inl hbc.symm))
                have g4 := hadj_of d a (by simp [S]) (by simp [S]) e4 (hne_pair _ _ _ _ (Or.inl had.symm) (Or.inl hbd.symm))
                intro ⟨v, hv⟩; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact SimpleGraph.Reachable.refl _
                · exact (g4.symm.reachable.trans g3.symm.reachable).trans g2.symm.reachable
                · exact g4.symm.reachable.trans g3.symm.reachable
                · exact g4.symm.reachable
              · have g1 := hadj_of a b (by simp [S]) (by simp [S]) e1 (hne_pair _ _ _ _ (Or.inl hab) (Or.inl hac))
                have g3 := hadj_of c d (by simp [S]) (by simp [S]) e3 (hne_pair _ _ _ _ (Or.inl hbc.symm) (Or.inr hbd.symm))
                have g4 := hadj_of d a (by simp [S]) (by simp [S]) e4 (hne_pair _ _ _ _ (Or.inl hbd.symm) (Or.inl hcd.symm))
                intro ⟨v, hv⟩; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact SimpleGraph.Reachable.refl _
                · exact g1.reachable
                · exact g4.symm.reachable.trans g3.symm.reachable
                · exact g4.symm.reachable
              · have g1 := hadj_of a b (by simp [S]) (by simp [S]) e1 (hne_pair _ _ _ _ (Or.inl hac) (Or.inl had))
                have g2 := hadj_of b c (by simp [S]) (by simp [S]) e2 (hne_pair _ _ _ _ (Or.inl hbc) (Or.inl hbd))
                have g4 := hadj_of d a (by simp [S]) (by simp [S]) e4 (hne_pair _ _ _ _ (Or.inl hcd.symm) (Or.inr hac))
                intro ⟨v, hv⟩; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact SimpleGraph.Reachable.refl _
                · exact g1.reachable
                · exact g1.reachable.trans g2.reachable
                · exact g4.symm.reachable
              · have g1 := hadj_of a b (by simp [S]) (by simp [S]) e1 (hne_pair _ _ _ _ (Or.inl had) (Or.inr hbd))
                have g2 := hadj_of b c (by simp [S]) (by simp [S]) e2 (hne_pair _ _ _ _ (Or.inl hbd) (Or.inl hab.symm))
                have g3 := hadj_of c d (by simp [S]) (by simp [S]) e3 (hne_pair _ _ _ _ (Or.inl hcd) (Or.inl hac.symm))
                intro ⟨v, hv⟩; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with rfl | rfl | rfl | rfl
                · exact SimpleGraph.Reachable.refl _
                · exact g1.reachable
                · exact g1.reachable.trans g2.reachable
                · exact (g1.reachable.trans g2.reachable).trans g3.reachable
            intro r v; exact (hreach_a r).symm.trans (hreach_a v)
          simpa [hS4] using abs_pGraph_R_id_sub_le_of_tree hμ hν.1 hM0 hMμ hMν (H.deleteEdges {e}) S hSe hconn_e
        unfold omegaComponent
        have hrew : ((1 / 4 : ℝ) * ∑ e ∈ ES, pGraph μ (R_id m q) (H.deleteEdges {e}) - pGraph μ (R_id m q) H)
              - ((1 / 4 : ℝ) * ∑ e ∈ ES, pGraph (marginalCorrect μ) (R_id m q) (H.deleteEdges {e}) - pGraph (marginalCorrect μ) (R_id m q) H)
            = (1 / 4 : ℝ) * (∑ e ∈ ES, (pGraph μ (R_id m q) (H.deleteEdges {e}) - pGraph (marginalCorrect μ) (R_id m q) (H.deleteEdges {e})))
              - (pGraph μ (R_id m q) H - pGraph (marginalCorrect μ) (R_id m q) H) := by
          rw [Finset.sum_sub_distrib]; ring
        rw [show Finset.univ.filter (fun e : Sym2 (Fin (m + 1)) => e ∈ H.edgeSet) = ES from rfl, hrew]
        have ht1 := abs_sub
          ((1 / 4 : ℝ) * ∑ e ∈ ES, (pGraph μ (R_id m q) (H.deleteEdges {e}) - pGraph (marginalCorrect μ) (R_id m q) (H.deleteEdges {e})))
          (pGraph μ (R_id m q) H - pGraph (marginalCorrect μ) (R_id m q) H)
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at ht1
        have hsum_bd : |∑ e ∈ ES, (pGraph μ (R_id m q) (H.deleteEdges {e}) - pGraph (marginalCorrect μ) (R_id m q) (H.deleteEdges {e}))|
            ≤ 4 * (4 * M ^ 3 * labelLawL1 μ (marginalCorrect μ)) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact (Finset.sum_le_sum hbd_e).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, hES_card]; norm_num)
        linarith
    _ = ((fourCycles (m + 1)).card : ℝ) * (8 * M ^ 3 * labelLawL1 μ (marginalCorrect μ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((fourCycles (m + 1)).card : ℝ) * (8 * M ^ 3 * ((m : ℝ) * Real.sqrt C * (q : ℝ)⁻¹ * Real.sqrt ((q : ℝ)⁻¹))) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul_of_nonneg_left hL1 (by positivity)
    _ = _ := by dsimp [M]; ring

/-- For a law with uniform marginals, a single-edge bad event has probability `q⁻¹`. -/
lemma pGraph_singleEdge_uniform {m q : ℕ} (hq : 0 < q)
    {ν : (Fin m → Fin q) → ℝ} (hν : IsUniformLabelLaw q ν)
    {i j : Fin (m + 1)} (hij : i.val < j.val) :
    pGraph ν (R_id m q) (singleEdgeGraph i j hij) = (q : ℝ)⁻¹ := by
  classical
  rw [show R_id m q = rowGaugePairRelations (fun _ : Fin m => (1 : Equiv.Perm (Fin q))) from rfl,
    ← rowGaugeBadProb_eq_pGraph]
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  unfold rowGaugeBadProb eventProb wordWeight
  have hiff : ∀ C : Fin (m + 1) → (Fin m → Fin q),
      rowGaugeBadEvent (fun _ : Fin m => (1 : Equiv.Perm (Fin q))) (singleEdgeGraph i j hij) C
        ↔ C j ⟨i.val, by omega⟩ = C i ⟨j.val - 1, by omega⟩ := by
    intro C; unfold rowGaugeBadEvent singleEdgeGraph
    constructor
    · intro h; simpa using h i j hij (Or.inl ⟨rfl, rfl⟩)
    · intro h u v huv hsg
      rcases hsg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa using h
      · exact absurd (lt_trans hij huv) (lt_irrefl _)
  simp_rw [hiff]
  -- Marginalize out all coordinates other than `i` and `j`.
  have hsum : (∑ C : Fin (m + 1) → (Fin m → Fin q),
      if C j ⟨i.val, by omega⟩ = C i ⟨j.val - 1, by omega⟩ then ∏ t, ν (C t) else 0)
      = ∑ a : Fin q, labelMarginal ν ⟨j.val - 1, by omega⟩ a * labelMarginal ν ⟨i.val, by omega⟩ a := by
    let e := (Equiv.piEquivPiSubtypeProd (fun t : Fin (m + 1) => t = i ∨ t = j)
      (fun _ => Fin m → Fin q))
    rw [← Fintype.sum_equiv e.symm _ _ fun _ => rfl]
    rw [Fintype.sum_prod_type]
    have hne : i ≠ j := Fin.ne_of_lt hij
    have htail : (∑ r : {t : Fin (m + 1) // ¬(t = i ∨ t = j)} → (Fin m → Fin q),
        ∏ t : {t : Fin (m + 1) // ¬(t = i ∨ t = j)}, ν (r t)) = 1 := by
      have := Finset.sum_prod_piFinset (s := (Finset.univ : Finset (Fin m → Fin q)))
        (g := fun (_ : {t : Fin (m + 1) // ¬(t = i ∨ t = j)}) (x : Fin m → Fin q) => ν x)
      rw [Fintype.piFinset_univ] at this
      rw [this, Finset.prod_const, hν.1.2, one_pow]
    have hhead : (∑ p : {t : Fin (m + 1) // t = i ∨ t = j} → (Fin m → Fin q),
        if p ⟨j, Or.inr rfl⟩ ⟨i.val, by omega⟩ = p ⟨i, Or.inl rfl⟩ ⟨j.val - 1, by omega⟩
        then ∏ t : {t : Fin (m + 1) // t = i ∨ t = j}, ν (p t) else 0)
        = ∑ a : Fin q, labelMarginal ν ⟨j.val - 1, by omega⟩ a * labelMarginal ν ⟨i.val, by omega⟩ a := by
      let pairEquiv : ({t : Fin (m + 1) // t = i ∨ t = j} → (Fin m → Fin q))
          ≃ (Fin m → Fin q) × (Fin m → Fin q) :=
        { toFun := fun p => (p ⟨i, Or.inl rfl⟩, p ⟨j, Or.inr rfl⟩)
          invFun := fun ⟨x, y⟩ t => if h : t.1 = i then x else y
          left_inv := fun p => funext fun ⟨t, ht⟩ => by
            rcases ht with rfl | rfl <;> simp [hne.symm]
          right_inv := fun ⟨x, y⟩ => by simp [hne.symm] }
      rw [← Fintype.sum_equiv pairEquiv.symm _ _ fun _ => rfl, Fintype.sum_prod_type]
      have hprod2 : ∀ x y : Fin m → Fin q,
          ∏ t : {t : Fin (m + 1) // t = i ∨ t = j}, ν (pairEquiv.symm (x, y) t) = ν x * ν y := by
        intro x y
        let S2 : Finset {t : Fin (m + 1) // t = i ∨ t = j} := {⟨i, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩}
        have hS2 : S2 = Finset.univ := by
          ext ⟨t, ht⟩; simp only [S2, Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
          rcases ht with rfl | rfl <;> simp
        rw [← hS2, Finset.prod_pair (by intro h; exact hne (congrArg Subtype.val h))]
        simp [pairEquiv, hne.symm]
      calc (∑ x, ∑ y, if pairEquiv.symm (x, y) ⟨j, Or.inr rfl⟩ ⟨i.val, by omega⟩
              = pairEquiv.symm (x, y) ⟨i, Or.inl rfl⟩ ⟨j.val - 1, by omega⟩
              then ∏ t, ν (pairEquiv.symm (x, y) t) else 0)
          = ∑ x, ∑ y, if y ⟨i.val, by omega⟩ = x ⟨j.val - 1, by omega⟩ then ν x * ν y else 0 := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro y _
            rw [hprod2]; simp [pairEquiv, hne.symm]
        _ = ∑ a : Fin q, labelMarginal ν ⟨j.val - 1, by omega⟩ a * labelMarginal ν ⟨i.val, by omega⟩ a := by
            calc _ = ∑ x, ν x * labelMarginal ν ⟨i.val, by omega⟩ (x ⟨j.val - 1, by omega⟩) := by
                  apply Finset.sum_congr rfl; intro x _
                  unfold labelMarginal; rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl; intro y _; split_ifs <;> ring
              _ = ∑ a : Fin q, ∑ x, if x ⟨j.val - 1, by omega⟩ = a
                    then ν x * labelMarginal ν ⟨i.val, by omega⟩ a else 0 := by
                  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro x _
                  rw [Finset.sum_eq_single (x ⟨j.val - 1, by omega⟩)]
                  · simp
                  · intro a _ ha; simp [ha.symm]
                  · intro h; exact absurd (Finset.mem_univ _) h
              _ = _ := by
                  apply Finset.sum_congr rfl; intro a _
                  unfold labelMarginal; rw [Finset.sum_mul]
                  apply Finset.sum_congr rfl; intro x _; split_ifs <;> ring
    have hsplit : ∀ p r, ∏ t : Fin (m + 1), ν (e.symm (p, r) t)
        = (∏ t : {t : Fin (m + 1) // t = i ∨ t = j}, ν (p t))
          * (∏ t : {t : Fin (m + 1) // ¬(t = i ∨ t = j)}, ν (r t)) := fun p r => by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : Fin (m + 1) => t = i ∨ t = j)]
      congr 1
      · symm; refine Finset.prod_nbij (fun t => t.1) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro t ht; exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
        · intro t _; dsimp [e, Equiv.piEquivPiSubtypeProd]; rw [dif_pos t.2]
      · symm; refine Finset.prod_nbij (fun t => t.1) ?_ ?_ ?_ ?_
        · intro t _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.2⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro t ht; exact ⟨⟨t, (Finset.mem_filter.mp ht).2⟩, Finset.mem_univ _, rfl⟩
        · intro t _; dsimp [e, Equiv.piEquivPiSubtypeProd]; rw [dif_neg t.2]
    calc (∑ p : {t : Fin (m + 1) // t = i ∨ t = j} → (Fin m → Fin q),
            ∑ r : {t : Fin (m + 1) // ¬(t = i ∨ t = j)} → (Fin m → Fin q),
              if e.symm (p, r) j ⟨i.val, by have := j.isLt; omega⟩ = e.symm (p, r) i ⟨j.val - 1, by have := j.isLt; omega⟩
              then ∏ t : Fin (m + 1), ν (e.symm (p, r) t) else 0)
        = (∑ p : {t : Fin (m + 1) // t = i ∨ t = j} → (Fin m → Fin q),
              if p ⟨j, Or.inr rfl⟩ ⟨i.val, by have := j.isLt; omega⟩ = p ⟨i, Or.inl rfl⟩ ⟨j.val - 1, by have := j.isLt; omega⟩
              then ∏ t : {t : Fin (m + 1) // t = i ∨ t = j}, ν (p t) else 0)
            * (∑ r : {t : Fin (m + 1) // ¬(t = i ∨ t = j)} → (Fin m → Fin q),
                ∏ t : {t : Fin (m + 1) // ¬(t = i ∨ t = j)}, ν (r t)) := by
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p _
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _
          have hi_eq : e.symm (p, r) i = p ⟨i, Or.inl rfl⟩ := by simp [e]
          have hj_eq : e.symm (p, r) j = p ⟨j, Or.inr rfl⟩ := by simp [e]
          rw [hi_eq, hj_eq, hsplit]; split_ifs <;> ring
      _ = _ := by rw [htail, mul_one, hhead]
  rw [hsum]
  simp_rw [hν.2 _ _]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hqR]

end UniformTuran
