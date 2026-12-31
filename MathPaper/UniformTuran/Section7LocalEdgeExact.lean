import MathPaper.UniformTuran.Section7LocalEdge

/-!
# Section 7 (`lem:local`): the exact edge identity `eq:edge-exact` for `μ`

For an arbitrary label law `μ` on `[q]^m`, with `v` the group-constant vector
with the same group totals as `w = m⁻¹ ∑ ρ_s`, `d_s = ρ_s - v` and
`a_s = P_s d_s`, we prove

`S(μ) - S(ν₀) = ½ ‖∑_s a_s‖² + ½ ∑_s ‖d_s‖²`,

where `S` is the sum of the single-edge bad probabilities.  This is the
identity in the middle of `eq:edge-exact`; its right-hand side lies between
`½ X₀` and `(m+1)/2 · X₀`.
-/

namespace UniformTuran

open Finset

lemma sum_singleEdge_pairSum_gen {m : ℕ} (f : Fin m → Fin m → ℝ) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if hij : i.val < j.val then
        f ⟨i.val, by omega⟩ ⟨j.val - 1, by omega⟩
      else 0)
      = ∑ i : Fin m, ∑ k : Fin m, if i.val ≤ k.val then f i k else 0 := by
  classical
  have houter := Fin.sum_univ_castSucc
    (fun i : Fin (m + 1) => ∑ j : Fin (m + 1),
      if hij : i.val < j.val then
        f ⟨i.val, by omega⟩ ⟨j.val - 1, by omega⟩
      else 0)
  rw [houter]
  have hlast : (∑ j : Fin (m + 1),
      if hij : (Fin.last m).val < j.val then
        f ⟨(Fin.last m).val, by omega⟩ ⟨j.val - 1, by omega⟩
      else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hnot : ¬ (Fin.last m).val < j.val := by
      dsimp [Fin.last]
      omega
    rw [dif_neg hnot]
  rw [hlast, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  let f0 : Fin (m + 1) → ℝ := fun j =>
      if hij : (i.castSucc).val < j.val then
        f ⟨(i.castSucc).val, by omega⟩ ⟨j.val - 1, by omega⟩
      else 0
  have hinner2 := Fin.sum_univ_succ f0
  have h0 : f0 0 = 0 := by
    dsimp [f0]
  rw [hinner2, h0, zero_add]
  apply Finset.sum_congr rfl
  intro k _
  dsimp [f0]
  by_cases hik : i.val ≤ k.val
  · have hlt : i.val < k.val + 1 := by omega
    rw [if_pos hlt, if_pos hik]
  · have hlt : ¬ i.val < k.val + 1 := by omega
    rw [if_neg hlt, if_neg hik]

lemma rowGaugeBadProb_singleEdgeGraph_eq_labelInner {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (i j : Fin (m + 1)) (hij : i.val < j.val) :
    rowGaugeBadProb P μ (singleEdgeGraph i j hij)
      = labelInner
          (permuteLabelVector (P ⟨i.val, by omega⟩)
            (fun a => labelMarginal μ ⟨i.val, by omega⟩ a))
          (permuteLabelVector (P ⟨j.val - 1, by omega⟩)
            (fun a => labelMarginal μ ⟨j.val - 1, by omega⟩ a)) := by
  classical
  rw [rowGaugeBadProb_singleEdgeGraph_eq P hμ i j hij]
  unfold labelInner permuteLabelVector gaugePerm
  rw [← Equiv.sum_comp (P ⟨j.val - 1, by omega⟩)
    (fun z => labelMarginal μ ⟨i.val, by omega⟩ ((P ⟨i.val, by omega⟩).symm z)
      * labelMarginal μ ⟨j.val - 1, by omega⟩ ((P ⟨j.val - 1, by omega⟩).symm z))]
  apply Finset.sum_congr rfl
  intro a _
  simp [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, mul_comm]

lemma rowGaugeBadProb_singleEdgeGraph_constantRowLaw_groupAverage {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q)) (E : Finset (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    (v : Fin q → ℝ) (hconst : GroupConstantOn v E)
    (hv : (∑ z : Fin q, v z) = 1)
    (i j : Fin (m + 1)) (hij : i.val < j.val) :
    rowGaugeBadProb P (constantRowLaw (m := m) v) (singleEdgeGraph i j hij)
      = labelInner v v := by
  classical
  rw [rowGaugeBadProb_singleEdgeGraph_constantRowLaw_eq_singleEdgeBadProb
    P i j hij v hv]
  unfold singleEdgeBadProb labelInner
  have hg := gaugePerm_preserves P E hP i j hij
  have hgs : ∀ z : Fin q, z ∈ E ↔ (gaugePerm P i j hij).symm z ∈ E := by
    intro z
    have := hg ((gaugePerm P i j hij).symm z)
    simpa using this.symm
  have hfix := permuteLabelVector_eq_self_of_groupConstant
    (gaugePerm P i j hij).symm v E hconst hgs
  apply Finset.sum_congr rfl
  intro z _
  have := congrFun hfix z
  simp [permuteLabelVector] at this
  rw [this]


lemma labelInner_smul_sum_const {q m : ℕ} (v : Fin q → ℝ) (X : Fin q → ℝ) :
    labelInner (∑ _s : Fin m, v) X = (m : ℝ) * labelInner v X := by
  rw [labelInner_sum_left]
  simp

lemma labelInner_sum_const_right {q m : ℕ} (X : Fin q → ℝ) (v : Fin q → ℝ) :
    labelInner X (∑ _s : Fin m, v) = (m : ℝ) * labelInner X v := by
  rw [labelInner_comm, labelInner_smul_sum_const, labelInner_comm]

/-- The exact edge identity `eq:edge-exact` for an arbitrary label law. -/
theorem sum_singleEdge_mu_sub_nu0_eq {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E) :
    let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
    let d : Fin m → Fin q → ℝ := fun s a => labelMarginal μ s a - v a
    let a : Fin m → Fin q → ℝ := fun s => permuteLabelVector (P s) (d s)
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if hij : i.val < j.val then
        rowGaugeBadProb P μ (singleEdgeGraph i j hij)
          - rowGaugeBadProb P (constantRowLaw (m := m) v)
              (singleEdgeGraph i j hij)
      else 0)
      = (1 / 2 : ℝ) *
          (labelInner (∑ s : Fin m, a s) (∑ s : Fin m, a s)
            + ∑ s : Fin m, labelInner (d s) (d s)) := by
  classical
  intro v d a
  have hconst : GroupConstantOn v E :=
    groupAverageVector_groupConstant (averageLabelMarginal μ) E hE hEc
  have hv1 : (∑ z : Fin q, v z) = 1 :=
    sum_groupAverageVector_eq_one (hμ.averageLabelMarginal_sum hm) hE hEc
  have hPv : ∀ s, permuteLabelVector (P s) v = v := fun s =>
    permuteLabelVector_eq_self_of_groupConstant (P s) v E hconst (hP s)
  let b : Fin m → Fin q → ℝ := fun s =>
    permuteLabelVector (P s) (fun x => labelMarginal μ s x)
  have hb : ∀ s, b s = v + a s := by
    intro s
    funext x
    have h1 := congrFun (hPv s) x
    simp only [permuteLabelVector] at h1
    simp only [b, a, d, permuteLabelVector, Pi.add_apply]
    linarith
  -- the sums over edges
  have hsplit :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if hij : i.val < j.val then
          rowGaugeBadProb P μ (singleEdgeGraph i j hij)
            - rowGaugeBadProb P (constantRowLaw (m := m) v)
                (singleEdgeGraph i j hij)
        else 0)
      = (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if hij : i.val < j.val then
            rowGaugeBadProb P μ (singleEdgeGraph i j hij) else 0)
        - (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if hij : i.val < j.val then
            rowGaugeBadProb P (constantRowLaw (m := m) v)
              (singleEdgeGraph i j hij) else 0) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp
  have hSA :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if hij : i.val < j.val then
            rowGaugeBadProb P μ (singleEdgeGraph i j hij) else 0)
        = ∑ i : Fin m, ∑ k : Fin m,
            if i.val ≤ k.val then labelInner (b i) (b k) else 0 := by
    rw [← sum_singleEdge_pairSum_gen (fun i k => labelInner (b i) (b k))]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i.val < j.val
    · rw [dif_pos hij, dif_pos hij]
      exact rowGaugeBadProb_singleEdgeGraph_eq_labelInner P hμ i j hij
    · rw [dif_neg hij, dif_neg hij]
  have hv : ∀ s : Fin m, labelInner v v = labelInner v v := fun _ => rfl
  have hSB :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if hij : i.val < j.val then
            rowGaugeBadProb P (constantRowLaw (m := m) v)
              (singleEdgeGraph i j hij) else 0)
        = ∑ i : Fin m, ∑ k : Fin m,
            if i.val ≤ k.val then labelInner v v else 0 := by
    rw [← sum_singleEdge_pairSum_gen (fun _ _ => labelInner v v)]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i.val < j.val
    · rw [dif_pos hij, dif_pos hij]
      exact rowGaugeBadProb_singleEdgeGraph_constantRowLaw_groupAverage
        P E hP v hconst hv1 i j hij
    · rw [dif_neg hij, dif_neg hij]
  have h2b := two_mul_sum_le_labelInner (a := b)
  have h2v := two_mul_sum_le_labelInner (a := fun _ : Fin m => v)
  -- the cross term
  have hcross : (∑ t : Fin m, labelInner v (d t)) = 0 := by
    have hdev := congrFun (sum_labelMarginalDeviationVector_eq_mul_sub μ v hm)
    have hort := labelInner_average_sub_groupAverage_eq_zero hμ hm E hE hEc
    calc
      (∑ t : Fin m, labelInner v (d t))
          = ∑ t : Fin m, ∑ x : Fin q, d t x * v x := by
            apply Finset.sum_congr rfl
            intro t _
            unfold labelInner
            apply Finset.sum_congr rfl
            intro x _
            ring
      _ = ∑ x : Fin q, (∑ t : Fin m, d t x) * v x := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro x _
            rw [Finset.sum_mul]
      _ = ∑ x : Fin q, (m : ℝ) *
            ((averageLabelMarginal μ x - v x) * v x) := by
            apply Finset.sum_congr rfl
            intro x _
            have := hdev x
            simp only [labelMarginalDeviationVector] at this
            have hd : (∑ t : Fin m, d t x) = (m : ℝ) * (averageLabelMarginal μ x - v x) := this
            rw [hd]
            ring
      _ = (m : ℝ) * labelInner
            (fun x => averageLabelMarginal μ x - v x) v := by
            unfold labelInner
            rw [Finset.mul_sum]
      _ = 0 := by rw [hort]; ring
  have hva : ∀ t, labelInner v (a t) = labelInner v (d t) := by
    intro t
    have h := labelInner_permuteLabelVector (P t) v (d t)
    rw [hPv t] at h
    exact h
  have haa : ∀ t, labelInner (a t) (a t) = labelInner (d t) (d t) := fun t =>
    labelInner_permuteLabelVector (P t) (d t) (d t)
  have hc : (∑ t : Fin m, labelInner v (a t)) = 0 := by
    rw [Finset.sum_congr rfl (fun t _ => hva t)]
    exact hcross
  have hvA : labelInner v (∑ t : Fin m, a t) = 0 := by
    rw [labelInner_sum_right]; exact hc
  have hsumb : (∑ s : Fin m, b s) = (∑ _s : Fin m, v) + ∑ s : Fin m, a s := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun s _ => hb s)
  have hbb : ∀ s, labelInner (b s) (b s)
      = labelInner v v + 2 * labelInner v (a s) + labelInner (d s) (d s) := by
    intro s
    rw [hb s, labelInner_add_left, labelInner_add_right, labelInner_add_right,
      labelInner_comm (a s) v, haa s]
    ring
  have hsumbb : (∑ s : Fin m, labelInner (b s) (b s))
      = (m : ℝ) * labelInner v v + 2 * (∑ s : Fin m, labelInner v (a s))
        + ∑ s : Fin m, labelInner (d s) (d s) := by
    rw [Finset.sum_congr rfl (fun s _ => hbb s)]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hSbb : labelInner (∑ s : Fin m, b s) (∑ s : Fin m, b s)
      = labelInner (∑ _s : Fin m, v) (∑ _s : Fin m, v)
        + labelInner (∑ s : Fin m, a s) (∑ s : Fin m, a s) := by
    have hvA' : labelInner (∑ _s : Fin m, v) (∑ s : Fin m, a s) = 0 := by
      rw [labelInner_smul_sum_const, hvA, mul_zero]
    have hAv : labelInner (∑ s : Fin m, a s) (∑ _s : Fin m, v) = 0 := by
      rw [labelInner_sum_const_right, labelInner_comm, hvA, mul_zero]
    rw [hsumb, labelInner_add_left, labelInner_add_right, labelInner_add_right,
      hvA', hAv]
    ring
  have hsumv : (∑ s : Fin m, labelInner v v) = (m : ℝ) * labelInner v v := by
    simp
  rw [hsplit, hSA, hSB]
  have h2b' := h2b
  have h2v' := h2v
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    at h2v'
  rw [hSbb, hsumbb, hc] at *
  nlinarith [h2b', h2v', hsumv]

/-- The `allEdges` form of `eq:edge-exact`:
`S(μ) - S(ν₀) = ½ X₀ + ½ ‖∑_s P_s d_s‖²`. -/
theorem sum_allEdges_singleEdge_mu_sub_nu0_eq {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E) :
    let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
    (∑ e ∈ allEdges (m + 1),
      (rowGaugeBadProb P μ
          (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))
        - rowGaugeBadProb P (constantRowLaw (m := m) v)
            (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))))
      = (1 / 2 : ℝ) * paperX0 μ E
        + (1 / 2 : ℝ) * labelVectorL2Sq
            (fun x => ∑ s : Fin m,
              permuteLabelVector (P s) (labelMarginalDeviationVector μ v s) x) := by
  classical
  intro v
  let d : Fin m → Fin q → ℝ := fun s => labelMarginalDeviationVector μ v s
  let a : Fin m → Fin q → ℝ := fun s => permuteLabelVector (P s) (d s)
  have hord := sum_allEdges_eq_sum_orderedPairs (m := m)
    (fun e =>
      rowGaugeBadProb P μ
          (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))
        - rowGaugeBadProb P (constantRowLaw (m := m) v)
            (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1))))))
  rw [hord]
  have hcongr :
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if hij : i.val < j.val then
          rowGaugeBadProb P μ
              (SimpleGraph.fromEdgeSet ({s(i, j)} : Set (Sym2 (Fin (m + 1)))))
            - rowGaugeBadProb P (constantRowLaw (m := m) v)
                (SimpleGraph.fromEdgeSet ({s(i, j)} : Set (Sym2 (Fin (m + 1)))))
        else 0)
      = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if hij : i.val < j.val then
          rowGaugeBadProb P μ (singleEdgeGraph i j hij)
            - rowGaugeBadProb P (constantRowLaw (m := m) v)
                (singleEdgeGraph i j hij)
        else 0 := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i.val < j.val
    · rw [dif_pos hij, dif_pos hij, fromEdgeSet_singleton_eq_singleEdgeGraph i j hij]
    · rw [dif_neg hij, dif_neg hij]
  rw [hcongr]
  have hmain := sum_singleEdge_mu_sub_nu0_eq hμ hm E hE hEc P hP
  dsimp only at hmain
  rw [hmain]
  have hX0 : (∑ s : Fin m, labelInner (fun x => labelMarginal μ s x - v x)
      (fun x => labelMarginal μ s x - v x)) = paperX0 μ E := by
    rw [paperX0_eq_sum_labelVectorL2Sq]
    apply Finset.sum_congr rfl
    intro s _
    exact (labelVectorL2Sq_eq_labelInner (d s)).symm
  have hsumfun : (∑ s : Fin m, a s) = fun x : Fin q => ∑ s : Fin m, a s x := by
    funext x
    simp
  have hnorm : labelInner (∑ s : Fin m, a s) (∑ s : Fin m, a s)
      = labelVectorL2Sq (fun x : Fin q => ∑ s : Fin m, a s x) := by
    rw [hsumfun]
    exact (labelVectorL2Sq_eq_labelInner _).symm
  rw [hX0]
  have hnorm' : labelInner
        (∑ s : Fin m, permuteLabelVector (P s) (fun x => labelMarginal μ s x - v x))
        (∑ s : Fin m, permuteLabelVector (P s) (fun x => labelMarginal μ s x - v x))
      = labelVectorL2Sq (fun x => ∑ s : Fin m, a s x) := hnorm
  rw [hnorm']
  dsimp [a, d]
  ring

lemma half_paperX0_le_sum_allEdges_singleEdge_mu_sub_nu0 {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E) :
    let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
    (1 / 2 : ℝ) * paperX0 μ E
      ≤ ∑ e ∈ allEdges (m + 1),
          (rowGaugeBadProb P μ
              (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))
            - rowGaugeBadProb P (constantRowLaw (m := m) v)
                (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))) := by
  intro v
  have heq := sum_allEdges_singleEdge_mu_sub_nu0_eq hμ hm E hE hEc P hP
  dsimp only at heq
  rw [heq]
  have hnn : 0 ≤ labelVectorL2Sq
      (fun x => ∑ s : Fin m,
        permuteLabelVector (P s) (labelMarginalDeviationVector μ v s) x) :=
    labelVectorL2Sq_nonneg _
  linarith

lemma sum_allEdges_singleEdge_mu_sub_nu0_le {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E) :
    let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
    (∑ e ∈ allEdges (m + 1),
      (rowGaugeBadProb P μ
          (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))
        - rowGaugeBadProb P (constantRowLaw (m := m) v)
            (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))))
      ≤ ((m + 1 : ℕ) : ℝ) / 2 * paperX0 μ E := by
  intro v
  let d : Fin m → Fin q → ℝ := fun s => labelMarginalDeviationVector μ v s
  let a : Fin m → Fin q → ℝ := fun s => permuteLabelVector (P s) (d s)
  have heq := sum_allEdges_singleEdge_mu_sub_nu0_eq hμ hm E hE hEc P hP
  dsimp only at heq
  rw [heq]
  have hle : labelVectorL2Sq (fun x => ∑ s : Fin m, a s x)
      ≤ (m : ℝ) * ∑ s : Fin m, labelVectorL2Sq (a s) :=
    labelVectorL2Sq_sum_family_le a
  have hsum : (∑ s : Fin m, labelVectorL2Sq (a s)) = paperX0 μ E := by
    rw [paperX0_eq_sum_labelVectorL2Sq]
    apply Finset.sum_congr rfl
    intro s _
    exact labelVectorL2Sq_permuteLabelVector (P s) (d s)
  rw [hsum] at hle
  have hle' : labelVectorL2Sq (fun x => ∑ s : Fin m, a s x) ≤ (m : ℝ) * paperX0 μ E := hle
  dsimp [a, d] at hle'
  push_cast
  linarith

end UniformTuran
