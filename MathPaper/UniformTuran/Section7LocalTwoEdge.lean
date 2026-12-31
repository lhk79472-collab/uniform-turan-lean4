import MathPaper.UniformTuran.Section7LocalForest

/-!
# Section 7 (`lem:local`): two-edge forests (disjoint pairs and wedges)

We first provide a reusable `Finset`-subset coordinate splitting equivalence
`splitFinsetEquiv` and `eventProb_indep_outside_finset`, then bound the total
change `∑_{|T|=2} (p_μ(H_T) - p_{ν₀}(H_T))` over:
1. Disjoint two-edge pairs (`O_k(q⁻¹ X₀)`), using `eq:edge-exact` from
   `Section7LocalEdgeExact.lean`;
2. Adjacent two-edge pairs (wedges, `O_k(q⁻¹ X₀ + q⁻⁴ R)`), using the exact
   conditioning formula, `∑_s Z_s = 0` cancellation, and Cauchy–Schwarz.
-/

namespace UniformTuran

open Finset

/-! ### Reusable Finset coordinate splitting -/

/-- Split a tuple `Fin k → γ` into its coordinates on `S` and its coordinates outside `S`. -/
noncomputable def splitFinsetEquiv {k : ℕ} {γ : Type*} (S : Finset (Fin k)) :
    (Fin k → γ) ≃ (S → γ) × ({i : Fin k // i ∉ S} → γ) := by
  classical
  exact
    { toFun := fun c => (fun i => c i.1, fun i => c i.1)
      invFun := fun x i => if h : i ∈ S then x.1 ⟨i, h⟩ else x.2 ⟨i, h⟩
      left_inv := fun c => by funext i; by_cases h : i ∈ S <;> simp [h]
      right_inv := fun ⟨f, g⟩ => by
        apply Prod.ext <;> funext i <;> simp [i.2] }

lemma prod_eq_splitFinset {k : ℕ} {γ : Type*} (S : Finset (Fin k))
    (μ : γ → ℝ) (c : Fin k → γ) :
    (∏ i : Fin k, μ (c i))
      = (∏ i : S, μ (c i.1)) * (∏ i : {i : Fin k // i ∉ S}, μ (c i.1)) := by
  classical
  have h1 := (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => i ∈ S)
    (fun i => μ (c i))).symm
  rw [h1]
  congr 1
  · rw [Finset.prod_subtype (Finset.univ.filter (fun i : Fin k => i ∈ S))
      (p := fun i => i ∈ S) (fun i => by simp)]
  · rw [Finset.prod_subtype (Finset.univ.filter (fun i : Fin k => i ∉ S))
      (p := fun i => i ∉ S) (fun i => by simp)]

/-- Marginalization over coordinates outside a vertex subset `S`. -/
lemma eventProb_indep_outside_finset {k : ℕ} {γ : Type*} [Fintype γ]
    (S : Finset (Fin k)) (μ : γ → ℝ) (hμ : (∑ x : γ, μ x) = 1)
    (E : (Fin k → γ) → Prop) [DecidablePred E]
    (E' : (S → γ) → Prop) [DecidablePred E']
    (hiff : ∀ c : Fin k → γ, E c ↔ E' (fun i => c i.1)) :
    eventProb μ E = ∑ f : S → γ, if E' f then ∏ i : S, μ (f i) else 0 := by
  classical
  let e := splitFinsetEquiv (γ := γ) S
  have hprod : (∑ g : {i : Fin k // i ∉ S} → γ, ∏ i : {i : Fin k // i ∉ S}, μ (g i)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hμ]
  unfold eventProb wordWeight
  rw [Fintype.sum_equiv e _ (fun x =>
    if E' x.1 then (∏ i : S, μ (x.1 i)) * (∏ i : {i : Fin k // i ∉ S}, μ (x.2 i)) else 0)]
  · rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : E' f
    · simp only [if_pos hf]
      rw [← Finset.mul_sum, hprod, mul_one]
    · simp [hf]
  · intro c
    have heq : (e c).1 = fun i => c i.1 := rfl
    have heq2 : (e c).2 = fun i => c i.1 := rfl
    by_cases hc : E c
    · have hc' : E' (e c).1 := by rw [heq]; exact (hiff c).mp hc
      rw [if_pos hc, if_pos hc', heq, heq2]
      exact prod_eq_splitFinset S μ c
    · have hc' : ¬ E' (e c).1 := by rw [heq]; exact fun h => hc ((hiff c).mpr h)
      rw [if_neg hc, if_neg hc']

lemma rowGaugeBadEvent_pair_fromEdgeSet {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {e1 e2 : Sym2 (Fin (m + 1))}
    (C : Fin (m + 1) → (Fin m → Fin q)) :
    rowGaugeBadEvent P (SimpleGraph.fromEdgeSet ({e1, e2} : Set (Sym2 (Fin (m + 1))))) C
      ↔ rowGaugeBadEvent P (SimpleGraph.fromEdgeSet ({e1} : Set (Sym2 (Fin (m + 1))))) C
        ∧ rowGaugeBadEvent P (SimpleGraph.fromEdgeSet ({e2} : Set (Sym2 (Fin (m + 1))))) C := by
  unfold rowGaugeBadEvent
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j hij hadj
      rw [SimpleGraph.fromEdgeSet_adj] at hadj
      exact h i j hij (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Or.inl hadj.1, hadj.2⟩)
    · intro i j hij hadj
      rw [SimpleGraph.fromEdgeSet_adj] at hadj
      exact h i j hij (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Or.inr hadj.1, hadj.2⟩)
  · rintro ⟨h1, h2⟩ i j hij hadj
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    rcases hadj.1 with he | he
    · exact h1 i j hij (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he, hadj.2⟩)
    · exact h2 i j hij (by rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨he, hadj.2⟩)

/-! ### Disjoint two-edge pairs -/

lemma rowGaugeBadProb_disjoint_pair_eq_mul {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    {i1 j1 i2 j2 : Fin (m + 1)} (h1 : i1.val < j1.val) (h2 : i2.val < j2.val)
    (hd1 : i1 ≠ i2) (hd2 : i1 ≠ j2) (hd3 : j1 ≠ i2) (hd4 : j1 ≠ j2) :
    rowGaugeBadProb P μ
        (SimpleGraph.fromEdgeSet ({s(i1, j1), s(i2, j2)} : Set (Sym2 (Fin (m + 1)))))
      = rowGaugeBadProb P μ (singleEdgeGraph i1 j1 h1)
        * rowGaugeBadProb P μ (singleEdgeGraph i2 j2 h2) := by
  classical
  let S : Finset (Fin (m + 1)) := {i1, j1, i2, j2}
  have hi1S : i1 ∈ S := by simp [S]
  have hj1S : j1 ∈ S := by simp [S]
  have hi2S : i2 ∈ S := by simp [S]
  have hj2S : j2 ∈ S := by simp [S]
  have hij1 : i1 ≠ j1 := fun h => (ne_of_lt h1) (congrArg Fin.val h)
  have hij2 : i2 ≠ j2 := fun h => (ne_of_lt h2) (congrArg Fin.val h)
  let s1 : Fin m := ⟨j1.val - 1, by have := j1.isLt; omega⟩
  let t1 : Fin m := ⟨i1.val, by have := j1.isLt; omega⟩
  let s2 : Fin m := ⟨j2.val - 1, by have := j2.isLt; omega⟩
  let t2 : Fin m := ⟨i2.val, by have := j2.isLt; omega⟩
  let g1 := gaugePerm P i1 j1 h1
  let g2 := gaugePerm P i2 j2 h2
  let φ1 : (Fin m → Fin q) → (Fin m → Fin q) → Prop := fun x y => y t1 = g1 (x s1)
  let φ2 : (Fin m → Fin q) → (Fin m → Fin q) → Prop := fun x y => y t2 = g2 (x s2)
  have hbad : ∀ C : Fin (m + 1) → (Fin m → Fin q),
      rowGaugeBadEvent P
          (SimpleGraph.fromEdgeSet ({s(i1, j1), s(i2, j2)} : Set (Sym2 (Fin (m + 1))))) C
        ↔ φ1 (C i1) (C j1) ∧ φ2 (C i2) (C j2) := by
    intro C
    rw [rowGaugeBadEvent_pair_fromEdgeSet,
      fromEdgeSet_singleton_eq_singleEdgeGraph i1 j1 h1,
      fromEdgeSet_singleton_eq_singleEdgeGraph i2 j2 h2,
      rowGaugeBadEvent_singleEdgeGraph_iff,
      rowGaugeBadEvent_singleEdgeGraph_iff]
  let E4 : (Fin 4 → (Fin m → Fin q)) → Prop := fun x => φ1 (x 0) (x 1) ∧ φ2 (x 2) (x 3)
  let idx : Fin 4 → S := fun a =>
    match a with
    | 0 => ⟨i1, hi1S⟩
    | 1 => ⟨j1, hj1S⟩
    | 2 => ⟨i2, hi2S⟩
    | 3 => ⟨j2, hj2S⟩
  have hbij : Function.Bijective idx := by
    constructor
    · intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp [idx, hij1, hij1.symm, hij2, hij2.symm, hd1, hd1.symm, hd2, hd2.symm,
          hd3, hd3.symm, hd4, hd4.symm] at hab ⊢
    · rintro ⟨x, hx⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
  let eidx : Fin 4 ≃ S := Equiv.ofBijective idx hbij
  let efun : (Fin 4 → (Fin m → Fin q)) ≃ (S → (Fin m → Fin q)) :=
    Equiv.arrowCongr eidx (Equiv.refl _)
  have hleft : rowGaugeBadProb P μ
      (SimpleGraph.fromEdgeSet ({s(i1, j1), s(i2, j2)} : Set (Sym2 (Fin (m + 1)))))
      = ∑ x : Fin 4 → (Fin m → Fin q),
          if φ1 (x 0) (x 1) ∧ φ2 (x 2) (x 3) then ∏ a : Fin 4, μ (x a) else 0 := by
    unfold rowGaugeBadProb
    rw [eventProb_indep_outside_finset S μ hμ.2 _
      (fun f => φ1 (f ⟨i1, hi1S⟩) (f ⟨j1, hj1S⟩) ∧ φ2 (f ⟨i2, hi2S⟩) (f ⟨j2, hj2S⟩))
      (fun C => hbad C)]
    rw [← Fintype.sum_equiv efun]
    intro x
    have h0 : efun x ⟨i1, hi1S⟩ = x 0 := by
      have : eidx.symm ⟨i1, hi1S⟩ = 0 := eidx.symm_apply_eq.mpr rfl
      simp [efun, this]
    have h1' : efun x ⟨j1, hj1S⟩ = x 1 := by
      have : eidx.symm ⟨j1, hj1S⟩ = 1 := eidx.symm_apply_eq.mpr rfl
      simp [efun, this]
    have h2' : efun x ⟨i2, hi2S⟩ = x 2 := by
      have : eidx.symm ⟨i2, hi2S⟩ = 2 := eidx.symm_apply_eq.mpr rfl
      simp [efun, this]
    have h3 : efun x ⟨j2, hj2S⟩ = x 3 := by
      have : eidx.symm ⟨j2, hj2S⟩ = 3 := eidx.symm_apply_eq.mpr rfl
      simp [efun, this]
    rw [h0, h1', h2', h3]
    split_ifs
    · exact Fintype.prod_equiv eidx (fun a => μ (x a)) (fun s => μ (efun x s))
        (fun a => by simp [efun])
    · rfl
  rw [hleft]
  have hp1 : rowGaugeBadProb P μ (singleEdgeGraph i1 j1 h1)
      = ∑ x0 : Fin m → Fin q, ∑ x1 : Fin m → Fin q,
          if φ1 x0 x1 then μ x0 * μ x1 else 0 := by
    unfold rowGaugeBadProb
    rw [eventProb_congr (fun C => rowGaugeBadEvent_singleEdgeGraph_iff P i1 j1 h1 C)]
    exact eventProb_pair_eq_sum i1 j1 h1 μ hμ.2 φ1
  have hp2 : rowGaugeBadProb P μ (singleEdgeGraph i2 j2 h2)
      = ∑ x2 : Fin m → Fin q, ∑ x3 : Fin m → Fin q,
          if φ2 x2 x3 then μ x2 * μ x3 else 0 := by
    unfold rowGaugeBadProb
    rw [eventProb_congr (fun C => rowGaugeBadEvent_singleEdgeGraph_iff P i2 j2 h2 C)]
    exact eventProb_pair_eq_sum i2 j2 h2 μ hμ.2 φ2
  rw [hp1, hp2]
  let e4 : (Fin 4 → (Fin m → Fin q))
      ≃ ((Fin m → Fin q) × (Fin m → Fin q)) × ((Fin m → Fin q) × (Fin m → Fin q)) :=
    { toFun := fun x => ((x 0, x 1), (x 2, x 3))
      invFun := fun p a =>
        match a with
        | 0 => p.1.1
        | 1 => p.1.2
        | 2 => p.2.1
        | 3 => p.2.2
      left_inv := fun x => by funext a; fin_cases a <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.sum_equiv e4 _ (fun p =>
    (if φ1 p.1.1 p.1.2 then μ p.1.1 * μ p.1.2 else 0)
      * (if φ2 p.2.1 p.2.2 then μ p.2.1 * μ p.2.2 else 0))]
  · simp_rw [Fintype.sum_prod_type]
    symm
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x0 _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x2 _
    rw [Finset.mul_sum]
  · intro x
    have hprod : (∏ a : Fin 4, μ (x a)) = (μ (x 0) * μ (x 1)) * (μ (x 2) * μ (x 3)) := by
      rw [Fin.prod_univ_four]; ring
    simp only [e4, Equiv.coe_fn_mk]
    rw [hprod]
    by_cases hp1' : φ1 (x 0) (x 1) <;> by_cases hp2' : φ2 (x 2) (x 3) <;> simp [hp1', hp2']

lemma singleEdge_mu_sub_nu0_sq_le {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty) (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m, coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    (i j : Fin (m + 1)) (hij : i.val < j.val) :
    let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
    (rowGaugeBadProb P μ (singleEdgeGraph i j hij)
        - rowGaugeBadProb P (constantRowLaw (m := m) v) (singleEdgeGraph i j hij)) ^ 2
      ≤ (32 * (E.card : ℝ) * C + 2 * (m : ℝ) * C)
          * ((q : ℝ)⁻¹) ^ 4 * paperX0 μ E := by
  classical
  intro v
  let s : Fin m := ⟨i.val, by omega⟩
  let t : Fin m := ⟨j.val - 1, by omega⟩
  let d : Fin m → Fin q → ℝ := fun u => labelMarginalDeviationVector μ v u
  let a : Fin m → Fin q → ℝ := fun u => permuteLabelVector (P u) (d u)
  let β : ℝ := groupAverageGap (averageLabelMarginal μ) E
  have hconst : GroupConstantOn v E :=
    groupAverageVector_groupConstant (averageLabelMarginal μ) E hE hEc
  have hv1 : (∑ z : Fin q, v z) = 1 :=
    sum_groupAverageVector_eq_one (hμ.averageLabelMarginal_sum hm) hE hEc
  have hPv : ∀ u, permuteLabelVector (P u) v = v := fun u =>
    permuteLabelVector_eq_self_of_groupConstant (P u) v E hconst (hP u)
  have hΔ : rowGaugeBadProb P μ (singleEdgeGraph i j hij)
        - rowGaugeBadProb P (constantRowLaw (m := m) v) (singleEdgeGraph i j hij)
      = β * (labelMarginalGroupDeviation μ v s E + labelMarginalGroupDeviation μ v t E)
        + labelInner (a s) (a t) := by
    rw [rowGaugeBadProb_singleEdgeGraph_eq_labelInner P hμ i j hij,
      rowGaugeBadProb_singleEdgeGraph_constantRowLaw_groupAverage P E hP v hconst hv1 i j hij]
    have hbs : permuteLabelVector (P s) (fun x => labelMarginal μ s x) = v + a s := by
      funext x
      have h1 := congrFun (hPv s) x
      simp only [permuteLabelVector] at h1
      simp only [a, d, labelMarginalDeviationVector, permuteLabelVector, Pi.add_apply]
      linarith
    have hbt : permuteLabelVector (P t) (fun x => labelMarginal μ t x) = v + a t := by
      funext x
      have h1 := congrFun (hPv t) x
      simp only [permuteLabelVector] at h1
      simp only [a, d, labelMarginalDeviationVector, permuteLabelVector, Pi.add_apply]
      linarith
    have hvs : labelInner v (a s) = β * labelMarginalGroupDeviation μ v s E := by
      have h := labelInner_permuteLabelVector (P s) v (d s)
      rw [hPv s] at h
      rw [h, labelInner_comm]
      exact labelInner_deviationVector_groupAverageVector_eq_gap_mul_Z hμ hm E hE hEc s
    have hvt : labelInner v (a t) = β * labelMarginalGroupDeviation μ v t E := by
      have h := labelInner_permuteLabelVector (P t) v (d t)
      rw [hPv t] at h
      rw [h, labelInner_comm]
      exact labelInner_deviationVector_groupAverageVector_eq_gap_mul_Z hμ hm E hE hEc t
    change labelInner (permuteLabelVector (P s) (fun x => labelMarginal μ s x))
        (permuteLabelVector (P t) (fun x => labelMarginal μ t x)) - labelInner v v = _
    rw [hbs, hbt, labelInner_add_left, labelInner_add_right, labelInner_add_right,
      labelInner_comm (a s) v, hvs, hvt]
    ring
  rw [hΔ]
  have hprelim := local_preliminary_bounds hμ hm (by omega : 0 < q) E hE hEc hdev
  have hXle : paperX0 μ E ≤ (m : ℝ) * C * ((q : ℝ) ^ 4)⁻¹ := hprelim.1
  have hβ2 : β ^ 2 ≤ 4 * (C * ((q : ℝ) ^ 4)⁻¹) := hprelim.2.2.1
  have hZs : (labelMarginalGroupDeviation μ v s E) ^ 2 ≤ (E.card : ℝ) * paperX0 μ E :=
    labelMarginalGroupDeviation_sq_le_labelMarginalX0 μ v s E
  have hZt : (labelMarginalGroupDeviation μ v t E) ^ 2 ≤ (E.card : ℝ) * paperX0 μ E :=
    labelMarginalGroupDeviation_sq_le_labelMarginalX0 μ v t E
  have hds_le : labelVectorL2Sq (d s) ≤ paperX0 μ E := by
    rw [paperX0_eq_sum_labelVectorL2Sq]
    exact Finset.single_le_sum (fun u _ => labelVectorL2Sq_nonneg _) (Finset.mem_univ s)
  have hdt_le : labelVectorL2Sq (d t) ≤ paperX0 μ E := by
    rw [paperX0_eq_sum_labelVectorL2Sq]
    exact Finset.single_le_sum (fun u _ => labelVectorL2Sq_nonneg _) (Finset.mem_univ t)
  have hinn : (labelInner (a s) (a t)) ^ 2 ≤ (paperX0 μ E) ^ 2 := by
    calc
      (labelInner (a s) (a t)) ^ 2
          ≤ labelVectorL2Sq (a s) * labelVectorL2Sq (a t) := labelInner_sq_le _ _
      _ = labelVectorL2Sq (d s) * labelVectorL2Sq (d t) := by
            rw [labelVectorL2Sq_permuteLabelVector, labelVectorL2Sq_permuteLabelVector]
      _ ≤ paperX0 μ E * paperX0 μ E :=
            mul_le_mul hds_le hdt_le (labelVectorL2Sq_nonneg _) (paperX0_nonneg μ E)
      _ = (paperX0 μ E) ^ 2 := by ring
  have hq4 : ((q : ℝ) ^ 4)⁻¹ = ((q : ℝ)⁻¹) ^ 4 := by rw [inv_pow]
  have hX0 : 0 ≤ paperX0 μ E := paperX0_nonneg μ E
  have hterm1 : (β * (labelMarginalGroupDeviation μ v s E
        + labelMarginalGroupDeviation μ v t E)) ^ 2
      ≤ 16 * (E.card : ℝ) * C * ((q : ℝ)⁻¹) ^ 4 * paperX0 μ E := by
    have hsum_sq : (labelMarginalGroupDeviation μ v s E
          + labelMarginalGroupDeviation μ v t E) ^ 2
        ≤ 4 * (E.card : ℝ) * paperX0 μ E := by
      have : (labelMarginalGroupDeviation μ v s E
            + labelMarginalGroupDeviation μ v t E) ^ 2
          ≤ 2 * (labelMarginalGroupDeviation μ v s E) ^ 2
            + 2 * (labelMarginalGroupDeviation μ v t E) ^ 2 := by
        nlinarith [sq_nonneg (labelMarginalGroupDeviation μ v s E
          - labelMarginalGroupDeviation μ v t E)]
      linarith
    calc
      (β * (labelMarginalGroupDeviation μ v s E
            + labelMarginalGroupDeviation μ v t E)) ^ 2
          = β ^ 2 * (labelMarginalGroupDeviation μ v s E
              + labelMarginalGroupDeviation μ v t E) ^ 2 := by ring
      _ ≤ (4 * (C * ((q : ℝ) ^ 4)⁻¹)) * (4 * (E.card : ℝ) * paperX0 μ E) :=
            mul_le_mul hβ2 hsum_sq (sq_nonneg _) (by positivity)
      _ = 16 * (E.card : ℝ) * C * ((q : ℝ)⁻¹) ^ 4 * paperX0 μ E := by rw [hq4]; ring
  have hterm2 : (labelInner (a s) (a t)) ^ 2
      ≤ (m : ℝ) * C * ((q : ℝ)⁻¹) ^ 4 * paperX0 μ E := by
    calc
      (labelInner (a s) (a t)) ^ 2
          ≤ paperX0 μ E * paperX0 μ E := by simpa [sq] using hinn
      _ ≤ ((m : ℝ) * C * ((q : ℝ) ^ 4)⁻¹) * paperX0 μ E :=
            mul_le_mul_of_nonneg_right hXle hX0
      _ = (m : ℝ) * C * ((q : ℝ)⁻¹) ^ 4 * paperX0 μ E := by rw [hq4]
  nlinarith [sq_nonneg (β * (labelMarginalGroupDeviation μ v s E
    + labelMarginalGroupDeviation μ v t E) - labelInner (a s) (a t)), hterm1, hterm2]

lemma groupAverageVector_abs_le {m q : ℕ} (hm : 0 < m)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) {C : ℝ} (hC0 : 0 ≤ C) (hq1 : 1 ≤ q)
    (hdev : ∀ s : Fin m, coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (E : Finset (Fin q)) (z : Fin q) :
    0 ≤ groupAverageVector (averageLabelMarginal μ) E z
      ∧ groupAverageVector (averageLabelMarginal μ) E z
          ≤ (1 + Real.sqrt C) * (q : ℝ)⁻¹ := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hinv : ((q : ℝ) ^ 2)⁻¹ ≤ (q : ℝ)⁻¹ :=
    inv_anti₀ hqpos (by nlinarith [hq1r])
  have hbound : ∀ a : Fin q,
      averageLabelMarginal μ a ≤ (1 + Real.sqrt C) * (q : ℝ)⁻¹ := by
    intro a
    have h := (abs_le.mp (abs_averageLabelMarginal_sub_uniform_le_of_dev hm hC0 hq1 hdev a)).2
    nlinarith [Real.sqrt_nonneg C, hinv]
  refine ⟨groupAverageVector_nonneg hμ.averageLabelMarginal_nonneg E z, ?_⟩
  by_cases hz : z ∈ E
  · rw [groupAverageVector_eq_of_mem hz]
    have hcard_pos : (0 : ℝ) < E.card := by
      exact_mod_cast Finset.card_pos.mpr ⟨z, hz⟩
    rw [div_le_iff₀ hcard_pos]
    calc
      (∑ a ∈ E, averageLabelMarginal μ a)
          ≤ ∑ _a ∈ E, (1 + Real.sqrt C) * (q : ℝ)⁻¹ :=
            Finset.sum_le_sum (fun a _ => hbound a)
      _ = (1 + Real.sqrt C) * (q : ℝ)⁻¹ * (E.card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
  · rw [groupAverageVector_eq_of_not_mem hz]
    have hcard_pos : (0 : ℝ) < (Finset.univ \ E).card := by
      exact_mod_cast Finset.card_pos.mpr ⟨z, by simp [hz]⟩
    rw [div_le_iff₀ hcard_pos]
    calc
      (∑ a ∈ Finset.univ \ E, averageLabelMarginal μ a)
          ≤ ∑ _a ∈ Finset.univ \ E, (1 + Real.sqrt C) * (q : ℝ)⁻¹ :=
            Finset.sum_le_sum (fun a _ => hbound a)
      _ = (1 + Real.sqrt C) * (q : ℝ)⁻¹ * ((Finset.univ \ E).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring

lemma labelVectorL2Sq_groupAverage_le {m q : ℕ} (hm : 0 < m)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) {C : ℝ} (hC0 : 0 ≤ C) (hq1 : 1 ≤ q)
    (hdev : ∀ s : Fin m, coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (E : Finset (Fin q)) (hE : E.Nonempty) (hEc : (Finset.univ \ E).Nonempty) :
    labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E)
      ≤ (1 + Real.sqrt C) * (q : ℝ)⁻¹ := by
  have hv1 := sum_groupAverageVector_eq_one (hμ.averageLabelMarginal_sum hm) hE hEc
  unfold labelVectorL2Sq
  calc
    (∑ z : Fin q, (groupAverageVector (averageLabelMarginal μ) E z) ^ 2)
        ≤ ∑ z : Fin q, ((1 + Real.sqrt C) * (q : ℝ)⁻¹)
            * groupAverageVector (averageLabelMarginal μ) E z := by
          apply Finset.sum_le_sum
          intro z _
          obtain ⟨h0, h1⟩ := groupAverageVector_abs_le hm hμ hC0 hq1 hdev E z
          nlinarith
    _ = ((1 + Real.sqrt C) * (q : ℝ)⁻¹)
          * ∑ z : Fin q, groupAverageVector (averageLabelMarginal μ) E z := by
          rw [← Finset.mul_sum]
    _ = (1 + Real.sqrt C) * (q : ℝ)⁻¹ := by rw [hv1, mul_one]

/-- Disjoint two-edge pairs bound: `O_k(q⁻¹ X₀)`. -/
theorem abs_sum_disjoint_twoEdge_sub_nu0_le {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty) (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m, coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E) :
    let H : Finset (Sym2 (Fin (m + 1))) → SimpleGraph (Fin (m + 1)) :=
      fun T => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
    let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
    let D : Finset (Finset (Sym2 (Fin (m + 1)))) := by
      classical
      exact (allEdges (m + 1)).powerset.filter (fun T =>
        T.card = 2 ∧ ∀ e1 ∈ T, ∀ e2 ∈ T, e1 ≠ e2 → ∀ u : Fin (m + 1), ¬ (u ∈ e1 ∧ u ∈ e2))
    let K : ℝ := ((allEdges (m + 1)).card : ℝ) * (((m + 1 : ℕ) : ℝ) / 2) * (1 + Real.sqrt C)
      + ((allEdges (m + 1)).card : ℝ) ^ 2 * (32 * (E.card : ℝ) * C + 2 * (m : ℝ) * C)
    |∑ T ∈ D, (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T))|
      ≤ K * (q : ℝ)⁻¹ * paperX0 μ E := by
  classical
  intro H v D K
  let Δ : Sym2 (Fin (m + 1)) → ℝ := fun e =>
    rowGaugeBadProb P μ (H {e}) - rowGaugeBadProb P (constantRowLaw (m := m) v) (H {e})
  let δ0 : ℝ := labelInner v v
  have hconst : GroupConstantOn v E :=
    groupAverageVector_groupConstant (averageLabelMarginal μ) E hE hEc
  have hv1 : (∑ z : Fin q, v z) = 1 :=
    sum_groupAverageVector_eq_one (hμ.averageLabelMarginal_sum hm) hE hEc
  have hv_law : IsLabelLaw (constantRowLaw (m := m) v) :=
    hμ.constantRowLaw_groupAverage hm E hE hEc
  have hδe_v : ∀ e ∈ allEdges (m + 1),
      rowGaugeBadProb P (constantRowLaw (m := m) v) (H {e}) = δ0 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := by
        simpa [allEdges] using he
      by_cases hlt : a.val < b.val
      · dsimp [H]
        rw [Finset.coe_singleton, fromEdgeSet_singleton_eq_singleEdgeGraph a b hlt]
        exact rowGaugeBadProb_singleEdgeGraph_constantRowLaw_groupAverage P E hP v hconst hv1 a b hlt
      · have hgt : b.val < a.val := by
          have : a.val ≠ b.val := fun h => hne (Fin.ext h); omega
        dsimp [H]
        rw [Finset.coe_singleton, Sym2.eq_swap, fromEdgeSet_singleton_eq_singleEdgeGraph b a hgt]
        exact rowGaugeBadProb_singleEdgeGraph_constantRowLaw_groupAverage P E hP v hconst hv1 b a hgt
  have hpair_prod : ∀ e1 ∈ allEdges (m + 1), ∀ e2 ∈ allEdges (m + 1),
      (∀ u : Fin (m + 1), ¬ (u ∈ e1 ∧ u ∈ e2)) →
      rowGaugeBadProb P μ (H {e1, e2}) - rowGaugeBadProb P (constantRowLaw (m := m) v) (H {e1, e2})
        = δ0 * (Δ e1 + Δ e2) + Δ e1 * Δ e2 := by
    intro e1 he1 e2 he2 hdisj
    induction e1 using Sym2.ind with
    | _ a1 b1 =>
      induction e2 using Sym2.ind with
      | _ a2 b2 =>
        have hne1 : a1 ≠ b1 := by simpa [allEdges] using he1
        have hne2 : a2 ≠ b2 := by simpa [allEdges] using he2
        have hd1 : a1 ≠ a2 := fun h => hdisj a1 ⟨by simp, by simp [h]⟩
        have hd2 : a1 ≠ b2 := fun h => hdisj a1 ⟨by simp, by simp [h]⟩
        have hd3 : b1 ≠ a2 := fun h => hdisj b1 ⟨by simp, by simp [h]⟩
        have hd4 : b1 ≠ b2 := fun h => hdisj b1 ⟨by simp, by simp [h]⟩
        have hstep : ∀ {i1 j1 i2 j2 : Fin (m + 1)} (h1 : i1.val < j1.val) (h2 : i2.val < j2.val)
            (k1 : i1 ≠ i2) (k2 : i1 ≠ j2) (k3 : j1 ≠ i2) (k4 : j1 ≠ j2),
            rowGaugeBadProb P μ (H {s(i1, j1), s(i2, j2)})
              - rowGaugeBadProb P (constantRowLaw (m := m) v) (H {s(i1, j1), s(i2, j2)})
            = δ0 * (Δ s(i1, j1) + Δ s(i2, j2)) + Δ s(i1, j1) * Δ s(i2, j2) := by
          intro i1 j1 i2 j2 h1 h2 k1 k2 k3 k4
          have hm_p := rowGaugeBadProb_disjoint_pair_eq_mul P hμ h1 h2 k1 k2 k3 k4
          have hv_p := rowGaugeBadProb_disjoint_pair_eq_mul P hv_law h1 h2 k1 k2 k3 k4
          have hv1' : rowGaugeBadProb P (constantRowLaw (m := m) v) (singleEdgeGraph i1 j1 h1) = δ0 :=
            rowGaugeBadProb_singleEdgeGraph_constantRowLaw_groupAverage P E hP v hconst hv1 i1 j1 h1
          have hv2' : rowGaugeBadProb P (constantRowLaw (m := m) v) (singleEdgeGraph i2 j2 h2) = δ0 :=
            rowGaugeBadProb_singleEdgeGraph_constantRowLaw_groupAverage P E hP v hconst hv1 i2 j2 h2
          dsimp [H, Δ]
          rw [Finset.coe_pair, Finset.coe_singleton, Finset.coe_singleton, hm_p, hv_p, hv1', hv2',
            fromEdgeSet_singleton_eq_singleEdgeGraph i1 j1 h1,
            fromEdgeSet_singleton_eq_singleEdgeGraph i2 j2 h2, hv1', hv2']
          ring
        by_cases h1lt : a1.val < b1.val <;> by_cases h2lt : a2.val < b2.val
        · exact hstep h1lt h2lt hd1 hd2 hd3 hd4
        · have h2gt : b2.val < a2.val := by
            have : a2.val ≠ b2.val := fun h => hne2 (Fin.ext h); omega
          simpa [Sym2.eq_swap (a := a2) (b := b2)] using hstep h1lt h2gt hd2 hd1 hd4 hd3
        · have h1gt : b1.val < a1.val := by
            have : a1.val ≠ b1.val := fun h => hne1 (Fin.ext h); omega
          simpa [Sym2.eq_swap (a := a1) (b := b1)] using hstep h1gt h2lt hd3 hd4 hd1 hd2
        · have h1gt : b1.val < a1.val := by
            have : a1.val ≠ b1.val := fun h => hne1 (Fin.ext h); omega
          have h2gt : b2.val < a2.val := by
            have : a2.val ≠ b2.val := fun h => hne2 (Fin.ext h); omega
          simpa [Sym2.eq_swap (a := a1) (b := b1), Sym2.eq_swap (a := a2) (b := b2)]
            using hstep h1gt h2gt hd4 hd3 hd2 hd1
  -- convert unordered sum over D to half ordered sum over disjoint pairs
  let Pdisj : Finset (Sym2 (Fin (m + 1)) × Sym2 (Fin (m + 1))) :=
    (allEdges (m + 1) ×ˢ allEdges (m + 1)).filter (fun p =>
      ∀ u : Fin (m + 1), ¬ (u ∈ p.1 ∧ u ∈ p.2))
  have hsumD : (∑ T ∈ D, (rowGaugeBadProb P μ (H T)
        - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)))
      = (1 / 2 : ℝ) * ∑ p ∈ Pdisj, (δ0 * (Δ p.1 + Δ p.2) + Δ p.1 * Δ p.2) := by
    let g : Finset (Sym2 (Fin (m + 1))) → ℝ := fun T =>
      rowGaugeBadProb P μ (H T) - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)
    have h2 : (2 : ℝ) * ∑ T ∈ D, g T = ∑ p ∈ Pdisj, g {p.1, p.2} := by
      have hfib : (∑ p ∈ Pdisj, g {p.1, p.2})
          = ∑ T ∈ D, ∑ p ∈ Pdisj.filter (fun p => ({p.1, p.2} : Finset _) = T), g T := by
        have hstep1 : (∑ T ∈ D, ∑ p ∈ Pdisj.filter (fun p => ({p.1, p.2} : Finset _) = T), g T)
            = ∑ T ∈ D, ∑ p ∈ Pdisj.filter (fun p => ({p.1, p.2} : Finset _) = T), g {p.1, p.2} := by
          apply Finset.sum_congr rfl; intro T _
          apply Finset.sum_congr rfl; intro p hp
          rw [(Finset.mem_filter.mp hp).2]
        rw [hstep1, ← Finset.sum_biUnion]
        · apply Finset.sum_congr
          · ext p
            simp only [Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · intro hp
              have ⟨hmem, hdisj⟩ := Finset.mem_filter.mp hp
              have ⟨h1, h2⟩ := Finset.mem_product.mp hmem
              have hne : p.1 ≠ p.2 := by
                rcases p with ⟨e1, e2⟩
                intro heq
                dsimp only at heq hdisj
                subst heq
                induction e1 using Sym2.ind with
                | _ a b => exact hdisj a ⟨by simp, by simp⟩
              refine ⟨{p.1, p.2}, ?_, hp, rfl⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
                Finset.card_pair hne, ?_⟩
              · intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              · intro e1 he1 e2 he2 hne' u
                simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
                rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
                · exact absurd rfl hne'
                · exact hdisj u
                · intro hu; exact hdisj u ⟨hu.2, hu.1⟩
                · exact absurd rfl hne'
            · rintro ⟨_, _, hp, _⟩; exact hp
          · intro p _; rfl
        · intro T1 _ T2 _ hne
          change Disjoint (Pdisj.filter _) (Pdisj.filter _)
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          exact hne ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
      rw [hfib]
      have hcard2 : ∀ T ∈ D, (Pdisj.filter (fun p => ({p.1, p.2} : Finset _) = T)).card = 2 := by
        intro T hT
        obtain ⟨hTsub, hTcard, hTdisj⟩ := Finset.mem_filter.mp hT
        rw [Finset.mem_powerset] at hTsub
        obtain ⟨e1, e2, hne, rfl⟩ := Finset.card_eq_two.mp hTcard
        have hd : ∀ u : Fin (m + 1), ¬ (u ∈ e1 ∧ u ∈ e2) :=
          hTdisj e1 (by simp) e2 (by simp) hne
        have heq : Pdisj.filter (fun p => ({p.1, p.2} : Finset _) = {e1, e2})
            = {(e1, e2), (e2, e1)} := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Pdisj, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, hset⟩
            have hx : x ∈ ({e1, e2} : Finset _) := by rw [← hset]; simp
            have hy : y ∈ ({e1, e2} : Finset _) := by rw [← hset]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with hx1 | hx2 <;> rcases hy with hy1 | hy2
            · exfalso
              have hx' : x = e1 := hx1
              have hy' : y = e1 := hy1
              have hmem : e2 ∈ ({x, y} : Finset (Sym2 (Fin (m + 1)))) := by
                rw [hset]; simp
              rw [hx', hy'] at hmem
              simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hmem
              exact hne hmem.symm
            · exact Or.inl ⟨hx1, hy2⟩
            · exact Or.inr ⟨hx2, hy1⟩
            · exfalso
              have hx' : x = e2 := hx2
              have hy' : y = e2 := hy2
              have hmem : e1 ∈ ({x, y} : Finset (Sym2 (Fin (m + 1)))) := by
                rw [hset]; simp
              rw [hx', hy'] at hmem
              simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hmem
              exact hne hmem
          · rintro (⟨hx1, hy2⟩ | ⟨hx2, hy1⟩)
            · subst hx1; subst hy2
              exact ⟨⟨⟨hTsub (by simp), hTsub (by simp)⟩, hd⟩, rfl⟩
            · subst hx2; subst hy1
              exact ⟨⟨⟨hTsub (by simp), hTsub (by simp)⟩,
                fun u hu => hd u ⟨hu.2, hu.1⟩⟩, Finset.pair_comm x y⟩
        rw [heq, Finset.card_pair]
        intro h
        exact hne (congrArg Prod.fst h)
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro T hT
      rw [Finset.sum_const, hcard2 T hT, nsmul_eq_mul]
      norm_num
    have hcongr : ∑ p ∈ Pdisj, g {p.1, p.2}
        = ∑ p ∈ Pdisj, (δ0 * (Δ p.1 + Δ p.2) + Δ p.1 * Δ p.2) := by
      apply Finset.sum_congr rfl
      intro p hp
      have ⟨hmem, hdisj⟩ := Finset.mem_filter.mp hp
      have ⟨h1, h2⟩ := Finset.mem_product.mp hmem
      exact hpair_prod p.1 h1 p.2 h2 hdisj
    rw [hcongr] at h2
    linarith
  -- count disjoint partners of each edge: (m - 1).choose 2
  have hpartner : ∀ e ∈ allEdges (m + 1),
      ((allEdges (m + 1)).filter (fun f => ∀ u : Fin (m + 1), ¬ (u ∈ e ∧ u ∈ f))).card
        = (m - 1).choose 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := by simpa [allEdges] using he
      let R : Finset (Fin (m + 1)) := (Finset.univ.erase a).erase b
      have hRcard : R.card = m - 1 := by
        have hbmem : b ∈ Finset.univ.erase a := by simp [hne.symm]
        rw [Finset.card_erase_of_mem hbmem, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin]
        omega
      let S2 := R.powersetCard 2
      have hbij : ((allEdges (m + 1)).filter
          (fun f => ∀ u : Fin (m + 1), ¬ (u ∈ s(a, b) ∧ u ∈ f))).card = S2.card := by
        refine Finset.card_bij (fun f _ => f.toFinset) ?_ ?_ ?_
        · intro f hf
          obtain ⟨hfa, hfd⟩ := Finset.mem_filter.mp hf
          induction f using Sym2.ind with
          | _ x y =>
            have hxy : x ≠ y := by simpa [allEdges] using hfa
            rw [Finset.mem_powersetCard]
            refine ⟨?_, ?_⟩
            · intro z hz
              simp only [Sym2.toFinset_mk_eq, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · have ha' : z ≠ a := fun h => hfd z ⟨by simp [h], by simp⟩
                have hb' : z ≠ b := fun h => hfd z ⟨by simp [h], by simp⟩
                simp [R, ha', hb']
              · have ha' : z ≠ a := fun h => hfd z ⟨by simp [h], by simp⟩
                have hb' : z ≠ b := fun h => hfd z ⟨by simp [h], by simp⟩
                simp [R, ha', hb']
            · simp [Sym2.toFinset_mk_eq, Finset.card_pair hxy]
        · intro f1 _ f2 _ h
          ext u
          have := Finset.ext_iff.mp h u
          simpa [Sym2.mem_toFinset] using this
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT.2
          have hxR : x ∈ R := hT.1 (by simp)
          have hyR : y ∈ R := hT.1 (by simp)
          have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).1
          have hxb : x ≠ b := (Finset.mem_erase.mp hxR).1
          have hya : y ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hyR).2).1
          have hyb : y ≠ b := (Finset.mem_erase.mp hyR).1
          refine ⟨s(x, y), Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
          · simp [allEdges, hxy]
          · intro u hu
            simp only [Sym2.mem_iff] at hu
            rcases hu.1 with rfl | rfl <;> rcases hu.2 with h | h
            · exact hxa h.symm
            · exact hya h.symm
            · exact hxb h.symm
            · exact hyb h.symm
          · ext u; simp [Sym2.mem_toFinset]
      rw [hbij, Finset.card_powersetCard, hRcard]
  have hlin : (1 / 2 : ℝ) * ∑ p ∈ Pdisj, δ0 * (Δ p.1 + Δ p.2)
      = ((m - 1).choose 2 : ℝ) * δ0 * ∑ e ∈ allEdges (m + 1), Δ e := by
    have h1 : (∑ p ∈ Pdisj, δ0 * Δ p.1)
        = ((m - 1).choose 2 : ℝ) * δ0 * ∑ e ∈ allEdges (m + 1), Δ e := by
      have hrewrite : (∑ p ∈ Pdisj, δ0 * Δ p.1)
          = ∑ e ∈ allEdges (m + 1),
              ∑ f ∈ (allEdges (m + 1)).filter (fun f => ∀ u, ¬ (u ∈ e ∧ u ∈ f)),
                δ0 * Δ e := by
        calc
          (∑ p ∈ Pdisj, δ0 * Δ p.1)
              = ∑ e ∈ allEdges (m + 1), ∑ f ∈ allEdges (m + 1),
                  if ∀ u, ¬ (u ∈ e ∧ u ∈ f) then δ0 * Δ e else 0 := by
                rw [← Finset.sum_product']
                exact Finset.sum_filter _ _
          _ = ∑ e ∈ allEdges (m + 1),
                ∑ f ∈ (allEdges (m + 1)).filter (fun f => ∀ u, ¬ (u ∈ e ∧ u ∈ f)),
                  δ0 * Δ e := by
                apply Finset.sum_congr rfl; intro e _
                rw [Finset.sum_filter]
      rw [hrewrite, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_const, hpartner e he, nsmul_eq_mul]
      ring
    have h2 : (∑ p ∈ Pdisj, δ0 * Δ p.2) = ∑ p ∈ Pdisj, δ0 * Δ p.1 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        have ⟨hm, hd⟩ := Finset.mem_filter.mp hp
        have ⟨ha, hb⟩ := Finset.mem_product.mp hm
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩,
          fun u hu => hd u ⟨hu.2, hu.1⟩⟩
      · intro p1 _ p2 _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        have ⟨hm, hd⟩ := Finset.mem_filter.mp hp
        have ⟨ha, hb⟩ := Finset.mem_product.mp hm
        exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hb, ha⟩,
          fun u hu => hd u ⟨hu.2, hu.1⟩⟩, rfl⟩
      · intro p _; rfl
    have hsplit : ∑ p ∈ Pdisj, δ0 * (Δ p.1 + Δ p.2)
        = (∑ p ∈ Pdisj, δ0 * Δ p.1) + ∑ p ∈ Pdisj, δ0 * Δ p.2 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro p _; ring
    rw [hsplit, h2, h1]; ring
  have hlin_abs : |((m - 1).choose 2 : ℝ) * δ0 * ∑ e ∈ allEdges (m + 1), Δ e|
      ≤ ((allEdges (m + 1)).card : ℝ) * (((m + 1 : ℕ) : ℝ) / 2)
          * (1 + Real.sqrt C) * (q : ℝ)⁻¹ * paperX0 μ E := by
    have hδ0_nn : 0 ≤ δ0 := by
      change 0 ≤ labelInner v v
      rw [← labelVectorL2Sq_eq_labelInner]; exact labelVectorL2Sq_nonneg v
    have hδ0_le : δ0 ≤ (1 + Real.sqrt C) * (q : ℝ)⁻¹ := by
      change labelInner v v ≤ _
      rw [← labelVectorL2Sq_eq_labelInner]
      exact labelVectorL2Sq_groupAverage_le hm hμ hC0 hq1 hdev E hE hEc
    have hS_lo : 0 ≤ ∑ e ∈ allEdges (m + 1), Δ e := by
      have h := half_paperX0_le_sum_allEdges_singleEdge_mu_sub_nu0 hμ hm E hE hEc P hP
      have h' : (1 / 2 : ℝ) * paperX0 μ E ≤ ∑ e ∈ allEdges (m + 1), Δ e := by
        simpa [Δ, H, Finset.coe_singleton] using h
      linarith [paperX0_nonneg μ E]
    have hS_hi : ∑ e ∈ allEdges (m + 1), Δ e ≤ ((m + 1 : ℕ) : ℝ) / 2 * paperX0 μ E := by
      simpa [Δ, H, Finset.coe_singleton] using
        sum_allEdges_singleEdge_mu_sub_nu0_le hμ hm E hE hEc P hP
    have hchoose_le : ((m - 1).choose 2 : ℝ) ≤ ((allEdges (m + 1)).card : ℝ) := by
      have hcard_e : (allEdges (m + 1)).card = (m + 1).choose 2 := by
        have := Finset.card_powersetCard 2 (Finset.univ : Finset (Fin (m + 1)))
        rw [Finset.card_univ, Fintype.card_fin] at this
        rw [← this]
        refine Finset.card_bij (fun e _ => e.toFinset) ?_ ?_ ?_
        · intro e he
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : x ≠ y := by simpa [allEdges] using he
            rw [Finset.mem_powersetCard]
            exact ⟨Finset.subset_univ _, by simp [Sym2.toFinset_mk_eq, Finset.card_pair hxy]⟩
        · intro e1 _ e2 _ h
          ext u
          have := Finset.ext_iff.mp h u
          simpa [Sym2.mem_toFinset] using this
        · intro T hT
          rw [Finset.mem_powersetCard] at hT
          obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hT.2
          exact ⟨s(x, y), by simp [allEdges, hxy], by ext u; simp [Sym2.mem_toFinset]⟩
      rw [hcard_e]
      exact_mod_cast Nat.choose_le_choose 2 (by omega : m - 1 ≤ m + 1)
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ0_nn) hS_lo)]
    calc
      ((m - 1).choose 2 : ℝ) * δ0 * ∑ e ∈ allEdges (m + 1), Δ e
          ≤ ((allEdges (m + 1)).card : ℝ) * ((1 + Real.sqrt C) * (q : ℝ)⁻¹)
              * (((m + 1 : ℕ) : ℝ) / 2 * paperX0 μ E) := by
            apply mul_le_mul _ hS_hi hS_lo (by positivity)
            exact mul_le_mul hchoose_le hδ0_le hδ0_nn (by positivity)
      _ = ((allEdges (m + 1)).card : ℝ) * (((m + 1 : ℕ) : ℝ) / 2)
              * (1 + Real.sqrt C) * (q : ℝ)⁻¹ * paperX0 μ E := by ring
  -- quadratic part
  have hΔ_sq : ∀ e ∈ allEdges (m + 1),
      (Δ e) ^ 2 ≤ (32 * (E.card : ℝ) * C + 2 * (m : ℝ) * C)
          * ((q : ℝ)⁻¹) ^ 4 * paperX0 μ E := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hne : a ≠ b := by simpa [allEdges] using he
      by_cases hlt : a.val < b.val
      · dsimp [Δ, H]
        rw [Finset.coe_singleton, fromEdgeSet_singleton_eq_singleEdgeGraph a b hlt]
        exact singleEdge_mu_sub_nu0_sq_le hμ hm hq1 hC0 E hE hEc hdev P hP a b hlt
      · have hgt : b.val < a.val := by
          have : a.val ≠ b.val := fun h => hne (Fin.ext h); omega
        dsimp [Δ, H]
        rw [Finset.coe_singleton, Sym2.eq_swap, fromEdgeSet_singleton_eq_singleEdgeGraph b a hgt]
        exact singleEdge_mu_sub_nu0_sq_le hμ hm hq1 hC0 E hE hEc hdev P hP b a hgt
  have hquad_abs : |(1 / 2 : ℝ) * ∑ p ∈ Pdisj, Δ p.1 * Δ p.2|
      ≤ ((allEdges (m + 1)).card : ℝ) ^ 2 * (32 * (E.card : ℝ) * C + 2 * (m : ℝ) * C)
          * (q : ℝ)⁻¹ * paperX0 μ E := by
    let Q := (32 * (E.card : ℝ) * C + 2 * (m : ℝ) * C)
      * ((q : ℝ)⁻¹) ^ 4 * paperX0 μ E
    have hqinv : ((q : ℝ)⁻¹) ^ 4 ≤ (q : ℝ)⁻¹ := by
      have h1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq1)
      simpa using pow_le_pow_of_le_one (by positivity) h1 (by omega : 1 ≤ 4)
    have hQ0 : 0 ≤ Q := by
      dsimp [Q]; have := paperX0_nonneg μ E; positivity
    have hsum_le : |(1 / 2 : ℝ) * ∑ p ∈ Pdisj, Δ p.1 * Δ p.2|
        ≤ (1 / 2 : ℝ) * ((allEdges (m + 1)).card : ℝ) * ∑ e ∈ allEdges (m + 1), (Δ e) ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      calc
        |∑ p ∈ Pdisj, Δ p.1 * Δ p.2|
            ≤ ∑ p ∈ Pdisj, |Δ p.1 * Δ p.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ p ∈ Pdisj, ((Δ p.1) ^ 2 + (Δ p.2) ^ 2) / 2 := by
              apply Finset.sum_le_sum; intro p _
              rw [abs_mul]
              nlinarith [sq_nonneg (|Δ p.1| - |Δ p.2|), sq_abs (Δ p.1), sq_abs (Δ p.2)]
        _ ≤ ∑ p ∈ allEdges (m + 1) ×ˢ allEdges (m + 1), ((Δ p.1) ^ 2 + (Δ p.2) ^ 2) / 2 := by
              apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              intro p _ _; positivity
        _ = ((allEdges (m + 1)).card : ℝ) * ∑ e ∈ allEdges (m + 1), (Δ e) ^ 2 := by
              rw [Finset.sum_product]
              have hinner : ∀ e1 ∈ allEdges (m + 1),
                  (∑ e2 ∈ allEdges (m + 1), ((Δ e1) ^ 2 + (Δ e2) ^ 2) / 2)
                    = (((allEdges (m + 1)).card : ℝ) * (Δ e1) ^ 2
                        + ∑ e2 ∈ allEdges (m + 1), (Δ e2) ^ 2) / 2 := by
                intro e1 _
                rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              rw [Finset.sum_congr rfl hinner, ← Finset.sum_div, Finset.sum_add_distrib,
                ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
              ring
    have hsum_sq : ∑ e ∈ allEdges (m + 1), (Δ e) ^ 2 ≤ ((allEdges (m + 1)).card : ℝ) * Q := by
      calc
        ∑ e ∈ allEdges (m + 1), (Δ e) ^ 2
            ≤ ∑ _e ∈ allEdges (m + 1), Q := Finset.sum_le_sum hΔ_sq
        _ = ((allEdges (m + 1)).card : ℝ) * Q := by rw [Finset.sum_const, nsmul_eq_mul]
    have hX0 : 0 ≤ paperX0 μ E := paperX0_nonneg μ E
    calc
      |(1 / 2 : ℝ) * ∑ p ∈ Pdisj, Δ p.1 * Δ p.2|
          ≤ (1 / 2 : ℝ) * ((allEdges (m + 1)).card : ℝ)
              * (((allEdges (m + 1)).card : ℝ) * Q) :=
            le_trans hsum_le (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
      _ ≤ ((allEdges (m + 1)).card : ℝ) ^ 2 * Q := by
            nlinarith [mul_nonneg (sq_nonneg ((allEdges (m + 1)).card : ℝ)) hQ0]
      _ ≤ ((allEdges (m + 1)).card : ℝ) ^ 2 * (32 * (E.card : ℝ) * C + 2 * (m : ℝ) * C)
            * (q : ℝ)⁻¹ * paperX0 μ E := by
            dsimp [Q]
            have hc : 0 ≤ ((allEdges (m + 1)).card : ℝ) ^ 2
                * (32 * (E.card : ℝ) * C + 2 * (m : ℝ) * C) := by positivity
            have : ((allEdges (m + 1)).card : ℝ) ^ 2 * (32 * (E.card : ℝ) * C + 2 * (m : ℝ) * C)
                  * ((q : ℝ)⁻¹) ^ 4 * paperX0 μ E
                ≤ ((allEdges (m + 1)).card : ℝ) ^ 2 * (32 * (E.card : ℝ) * C + 2 * (m : ℝ) * C)
                  * (q : ℝ)⁻¹ * paperX0 μ E :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqinv hc) hX0
            linarith
  rw [hsumD]
  have hsplit_all : (1 / 2 : ℝ) * ∑ p ∈ Pdisj, (δ0 * (Δ p.1 + Δ p.2) + Δ p.1 * Δ p.2)
      = ((1 / 2 : ℝ) * ∑ p ∈ Pdisj, δ0 * (Δ p.1 + Δ p.2))
        + (1 / 2 : ℝ) * ∑ p ∈ Pdisj, Δ p.1 * Δ p.2 := by
    rw [← mul_add, ← Finset.sum_add_distrib]
  rw [hsplit_all, hlin]
  have := abs_add_le
    (((m - 1).choose 2 : ℝ) * δ0 * ∑ e ∈ allEdges (m + 1), Δ e)
    ((1 / 2 : ℝ) * ∑ p ∈ Pdisj, Δ p.1 * Δ p.2)
  dsimp [K]
  linarith

/-! ### Adjacent two-edge pairs (wedges) -/

/-- Exact conditioning formula for a wedge `(u, v1, v2)` with `u, v1, v2` pairwise distinct. -/
lemma rowGaugeBadProb_wedge_eq {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    {u v1 v2 : Fin (m + 1)} (h1 : u ≠ v1) (h2 : u ≠ v2) (h12 : v1 ≠ v2) :
    rowGaugeBadProb P μ
        (SimpleGraph.fromEdgeSet ({s(u, v1), s(u, v2)} : Set (Sym2 (Fin (m + 1)))))
      = ∑ z : Fin m → Fin q,
          μ z
            * labelMarginal μ (layerAt v1 u h1.symm) (edgeGauge P u v1 (z (layerAt u v1 h1)))
            * labelMarginal μ (layerAt v2 u h2.symm) (edgeGauge P u v2 (z (layerAt u v2 h2))) := by
  classical
  let S : Finset (Fin (m + 1)) := {u, v1, v2}
  have huS : u ∈ S := by simp [S]
  have hv1S : v1 ∈ S := by simp [S]
  have hv2S : v2 ∈ S := by simp [S]
  let s1 := layerAt u v1 h1
  let s2 := layerAt u v2 h2
  let t1 := layerAt v1 u h1.symm
  let t2 := layerAt v2 u h2.symm
  let g1 := edgeGauge P u v1
  let g2 := edgeGauge P u v2
  let idx : Fin 3 → S := fun a =>
    match a with
    | 0 => ⟨u, huS⟩
    | 1 => ⟨v1, hv1S⟩
    | 2 => ⟨v2, hv2S⟩
  have hbij : Function.Bijective idx := by
    constructor
    · intro a b hab
      fin_cases a <;> fin_cases b <;>
        simp [idx, h1, h1.symm, h2, h2.symm, h12, h12.symm] at hab ⊢
    · rintro ⟨x, hx⟩
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  let eidx : Fin 3 ≃ S := Equiv.ofBijective idx hbij
  let efun : (Fin 3 → (Fin m → Fin q)) ≃ (S → (Fin m → Fin q)) :=
    Equiv.arrowCongr eidx (Equiv.refl _)
  have hsingle : ∀ (w : Fin (m + 1)) (hw : u ≠ w) (C : Fin (m + 1) → (Fin m → Fin q)),
      rowGaugeBadEvent P (SimpleGraph.fromEdgeSet ({s(u, w)} : Set (Sym2 (Fin (m + 1))))) C
        ↔ C w (layerAt w u hw.symm) = edgeGauge P u w (C u (layerAt u w hw)) := by
    intro w hw C
    by_cases hlt : u.val < w.val
    · rw [fromEdgeSet_singleton_eq_singleEdgeGraph u w hlt,
        rowGaugeBadEvent_singleEdgeGraph_iff,
        layerAt_of_gt hw.symm hlt, layerAt_of_lt hw hlt, edgeGauge_of_lt P u w hlt]
    · have hgt : w.val < u.val := by
        have : u.val ≠ w.val := fun h => hw (Fin.ext h); omega
      rw [Sym2.eq_swap, fromEdgeSet_singleton_eq_singleEdgeGraph w u hgt,
        rowGaugeBadEvent_singleEdgeGraph_iff,
        layerAt_of_lt hw.symm hgt, layerAt_of_gt hw hgt, edgeGauge_of_gt P u w hgt]
      constructor
      · intro h; rw [h]; simp
      · intro h
        have h' := congrArg (gaugePerm P w u hgt) h
        simpa [Equiv.Perm.inv_def] using h'.symm
  have hbad : ∀ C : Fin (m + 1) → (Fin m → Fin q),
      rowGaugeBadEvent P
          (SimpleGraph.fromEdgeSet ({s(u, v1), s(u, v2)} : Set (Sym2 (Fin (m + 1))))) C
        ↔ C v1 t1 = g1 (C u s1) ∧ C v2 t2 = g2 (C u s2) := by
    intro C
    rw [rowGaugeBadEvent_pair_fromEdgeSet, hsingle v1 h1 C, hsingle v2 h2 C]
  unfold rowGaugeBadProb
  rw [eventProb_indep_outside_finset S μ hμ.2 _
    (fun f => f ⟨v1, hv1S⟩ t1 = g1 (f ⟨u, huS⟩ s1) ∧ f ⟨v2, hv2S⟩ t2 = g2 (f ⟨u, huS⟩ s2))
    hbad]
  let e3 : (Fin 3 → (Fin m → Fin q))
      ≃ (Fin m → Fin q) × ((Fin m → Fin q) × (Fin m → Fin q)) :=
    { toFun := fun x => (x 0, (x 1, x 2))
      invFun := fun p a => match a with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2
      left_inv := fun x => by funext a; fin_cases a <;> rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have hmid : (∑ f : S → (Fin m → Fin q),
        if f ⟨v1, hv1S⟩ t1 = g1 (f ⟨u, huS⟩ s1) ∧ f ⟨v2, hv2S⟩ t2 = g2 (f ⟨u, huS⟩ s2)
        then ∏ i : S, μ (f i) else 0)
      = ∑ x : Fin 3 → (Fin m → Fin q),
        if x 1 t1 = g1 (x 0 s1) ∧ x 2 t2 = g2 (x 0 s2)
        then ∏ a : Fin 3, μ (x a) else 0 := by
    symm
    apply Fintype.sum_equiv efun
    intro x
    have h0 : efun x ⟨u, huS⟩ = x 0 := by
      have : eidx.symm ⟨u, huS⟩ = 0 := eidx.symm_apply_eq.mpr rfl
      simp [efun, this]
    have h1' : efun x ⟨v1, hv1S⟩ = x 1 := by
      have : eidx.symm ⟨v1, hv1S⟩ = 1 := eidx.symm_apply_eq.mpr rfl
      simp [efun, this]
    have h2' : efun x ⟨v2, hv2S⟩ = x 2 := by
      have : eidx.symm ⟨v2, hv2S⟩ = 2 := eidx.symm_apply_eq.mpr rfl
      simp [efun, this]
    rw [h0, h1', h2']
    split_ifs
    · exact Fintype.prod_equiv eidx (fun a => μ (x a)) (fun s => μ (efun x s))
        (fun a => by simp [efun])
    · rfl
  rw [hmid]
  rw [Fintype.sum_equiv e3 _ (fun p =>
    if p.2.1 t1 = g1 (p.1 s1) ∧ p.2.2 t2 = g2 (p.1 s2) then μ p.1 * μ p.2.1 * μ p.2.2 else 0)]
  · simp_rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    unfold labelMarginal
    symm
    calc
      μ z * (∑ x : Fin m → Fin q, if x t1 = g1 (z s1) then μ x else 0)
          * (∑ y : Fin m → Fin q, if y t2 = g2 (z s2) then μ y else 0)
          = ∑ x : Fin m → Fin q,
              (μ z * (if x t1 = g1 (z s1) then μ x else 0))
                * (∑ y : Fin m → Fin q, if y t2 = g2 (z s2) then μ y else 0) := by
            rw [Finset.mul_sum (a := μ z) (s := Finset.univ)
              (f := fun x : Fin m → Fin q => if x t1 = g1 (z s1) then μ x else 0),
              Finset.sum_mul]
      _ = ∑ x : Fin m → Fin q, ∑ y : Fin m → Fin q,
            (μ z * (if x t1 = g1 (z s1) then μ x else 0))
              * (if y t2 = g2 (z s2) then μ y else 0) := by
            apply Finset.sum_congr rfl; intro x _
            rw [Finset.mul_sum]
      _ = ∑ x : Fin m → Fin q, ∑ y : Fin m → Fin q,
            if x t1 = g1 (z s1) ∧ y t2 = g2 (z s2) then μ z * μ x * μ y else 0 := by
            apply Finset.sum_congr rfl; intro x _
            apply Finset.sum_congr rfl; intro y _
            by_cases hx : x t1 = g1 (z s1) <;> by_cases hy : y t2 = g2 (z s2) <;>
              simp [hx, hy]
  · intro x
    have hprod : (∏ a : Fin 3, μ (x a)) = μ (x 0) * μ (x 1) * μ (x 2) := by
      rw [Fin.prod_univ_three]
    simp [e3, hprod]

/-- Constant-row value of a wedge: `∑ a, v a ^ 3`. -/
lemma rowGaugeBadProb_wedge_constantRowLaw {m q : ℕ} (hm : 0 < m)
    (P : Fin m → Equiv.Perm (Fin q)) (E : Finset (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    (v : Fin q → ℝ) (hconst : GroupConstantOn v E)
    (hv0 : ∀ z, 0 ≤ v z) (hv1 : (∑ z : Fin q, v z) = 1)
    {u v1 v2 : Fin (m + 1)} (h1 : u ≠ v1) (h2 : u ≠ v2) (h12 : v1 ≠ v2) :
    rowGaugeBadProb P (constantRowLaw (m := m) v)
        (SimpleGraph.fromEdgeSet ({s(u, v1), s(u, v2)} : Set (Sym2 (Fin (m + 1)))))
      = ∑ a : Fin q, (v a) ^ 3 := by
  classical
  have hlaw : IsLabelLaw (constantRowLaw (m := m) v) := isLabelLaw_constantRowLaw hv0 hv1
  rw [rowGaugeBadProb_wedge_eq P hlaw h1 h2 h12]
  have hfix : ∀ (i j : Fin (m + 1)) (hne : i ≠ j) (z : Fin q), v (edgeGauge P i j z) = v z := by
    intro i j hne z
    have hpres := edgeGauge_preserves P E hP hne
    have hpres_symm : ∀ a : Fin q, a ∈ E ↔ (edgeGauge P i j).symm a ∈ E := by
      intro a; have := hpres ((edgeGauge P i j).symm a); simpa using this.symm
    have h := congrFun (permuteLabelVector_eq_self_of_groupConstant
      (edgeGauge P i j).symm v E hconst hpres_symm) z
    simpa [permuteLabelVector] using h
  have hconst_step : ∀ z : Fin m → Fin q,
      constantRowLaw (m := m) v z
        * labelMarginal (constantRowLaw (m := m) v) (layerAt v1 u h1.symm)
            (edgeGauge P u v1 (z (layerAt u v1 h1)))
        * labelMarginal (constantRowLaw (m := m) v) (layerAt v2 u h2.symm)
            (edgeGauge P u v2 (z (layerAt u v2 h2)))
      = constantRowLaw (m := m) v z
        * v (z (layerAt u v1 h1)) * v (z (layerAt u v2 h2)) := by
    intro z
    rw [labelMarginal_constantRowLaw hm, labelMarginal_constantRowLaw hm,
      hfix u v1 h1, hfix u v2 h2]
  simp_rw [hconst_step]
  have hcw : ∀ z : Fin m → Fin q, constantRowLaw (m := m) v z
      = ∑ a : Fin q, if z = fun _ => a then v a else 0 := by
    intro z; unfold constantRowLaw
    apply Finset.sum_congr rfl; intro a _
    simp [funext_iff]
  simp_rw [hcw]
  calc
    (∑ z : Fin m → Fin q, (∑ a : Fin q, if z = fun _ => a then v a else 0)
        * v (z (layerAt u v1 h1)) * v (z (layerAt u v2 h2)))
        = ∑ a : Fin q, ∑ z : Fin m → Fin q,
            if z = fun _ => a then v a * v (z (layerAt u v1 h1)) * v (z (layerAt u v2 h2)) else 0 := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro z _
          split_ifs <;> simp
    _ = ∑ a : Fin q, (v a) ^ 3 := by
          apply Finset.sum_congr rfl; intro a _
          rw [Finset.sum_eq_single (fun _ : Fin m => a)]
          · simp; ring
          · intro z _ hz; simp [hz]
          · intro h; exact absurd (Finset.mem_univ _) h

/-- Sum of `Z_{layerAt u v}` over `v ≠ u` is `0`. -/
lemma sum_layerAt_groupDeviation_eq_zero {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty) (u : Fin (m + 1)) :
    let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
    (∑ w ∈ Finset.univ.erase u,
      if hw : u ≠ w then labelMarginalGroupDeviation μ v (layerAt u w hw) E else 0) = 0 := by
  classical
  intro v
  calc
    (∑ w ∈ Finset.univ.erase u,
        if hw : u ≠ w then labelMarginalGroupDeviation μ v (layerAt u w hw) E else 0)
        = ∑ s : Fin m, labelMarginalGroupDeviation μ v s E := by
          refine Finset.sum_bij (fun w hw => layerAt u w (Finset.mem_erase.mp hw).1.symm)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro w1 hw1 w2 hw2 heq
            exact layerAt_injective u w1 w2 _ _ heq
          · intro s _
            obtain ⟨w, hne, hs⟩ := layerAt_surjective u s
            exact ⟨w, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, hs⟩
          · intro w hw
            rw [dif_pos (Finset.mem_erase.mp hw).1.symm]
    _ = 0 := hμ.sum_groupDeviation_groupAverageVector_eq_zero hm E hE

/-- Sum of `Z_{layerAt w u}` over `u ≠ w` is `0`. -/
lemma sum_layerAt_rev_groupDeviation_eq_zero {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty) (w : Fin (m + 1)) :
    let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
    (∑ u ∈ Finset.univ.erase w,
      if hu : u ≠ w then labelMarginalGroupDeviation μ v (layerAt w u hu.symm) E else 0) = 0 := by
  classical
  intro v
  have h := sum_layerAt_groupDeviation_eq_zero hμ hm E hE w
  dsimp only at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro u hu
  have hne : w ≠ u := (Finset.mem_erase.mp hu).1.symm
  rw [dif_pos hne.symm, dif_pos hne]

/-- Bound on the sum over all wedges (adjacent two-edge pairs):
`|∑_{T ∈ W} (p_μ(H_T) - p_{ν₀}(H_T))| ≤ K_X · q⁻¹ · X₀ + K_R · q⁻⁴ · R`. -/
theorem abs_sum_wedge_twoEdge_sub_nu0_le {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty) (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m, coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E) :
    let H : Finset (Sym2 (Fin (m + 1))) → SimpleGraph (Fin (m + 1)) :=
      fun T => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
    let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
    let W : Finset (Finset (Sym2 (Fin (m + 1)))) := by
      classical
      exact (allEdges (m + 1)).powerset.filter (fun T =>
        T.card = 2 ∧ ∃ e1 ∈ T, ∃ e2 ∈ T, e1 ≠ e2 ∧ ∃ u : Fin (m + 1), u ∈ e1 ∧ u ∈ e2)
    let N3 : ℝ := ((m + 1 : ℕ) : ℝ) ^ 3
    let KX : ℝ := N3 * (3 * (1 + Real.sqrt C))
    let KR : ℝ := N3 * (2 * C + 4 * Real.sqrt C * Real.sqrt ((m : ℝ) * C))
    |∑ T ∈ W, (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T))|
      ≤ KX * (q : ℝ)⁻¹ * paperX0 μ E + KR * ((q : ℝ)⁻¹) ^ 4 * nonconstantRowMass μ := by
  classical
  intro H v W N3 KX KR
  let w := averageLabelMarginal μ
  let d : Fin m → Fin q → ℝ := fun s => labelMarginalDeviationVector μ v s
  let Z : Fin m → ℝ := fun s => labelMarginalGroupDeviation μ v s E
  let β : ℝ := groupAverageGap w E
  let M : ℝ := (1 + Real.sqrt C) * (q : ℝ)⁻¹
  have hconst : GroupConstantOn v E := groupAverageVector_groupConstant w E hE hEc
  have hv1 : (∑ z : Fin q, v z) = 1 :=
    sum_groupAverageVector_eq_one (hμ.averageLabelMarginal_sum hm) hE hEc
  have hv0 : ∀ z : Fin q, 0 ≤ v z := groupAverageVector_nonneg hμ.averageLabelMarginal_nonneg E
  have hv_le : ∀ z : Fin q, v z ≤ M := fun z => (groupAverageVector_abs_le hm hμ hC0 hq1 hdev E z).2
  have hM0 : 0 ≤ M := by dsimp [M]; positivity
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hinv_le : ((q : ℝ) ^ 2)⁻¹ ≤ (q : ℝ)⁻¹ := inv_anti₀ hqpos (by nlinarith)
  have hρ_le : ∀ (s : Fin m) (a : Fin q), labelMarginal μ s a ≤ M := by
    intro s a
    have h := (abs_le.mp (abs_labelMarginal_sub_uniform_le_of_dev hC0 hq1 hdev s a)).2
    dsimp [M]
    nlinarith [Real.sqrt_nonneg C, hinv_le]
  have hρ_nn : ∀ (s : Fin m) (a : Fin q), 0 ≤ labelMarginal μ s a := by
    intro s a; unfold labelMarginal
    exact Finset.sum_nonneg (fun x _ => by split_ifs; exact hμ.1 x; rfl)
  have ⟨b0, hb0⟩ := hE
  have ⟨a0, ha0⟩ := hEc
  have ha0not : a0 ∉ E := by simpa using ha0
  have hv_ind : ∀ x : Fin q, v x = v a0 + β * (if x ∈ E then 1 else 0) := by
    intro x
    have hgap : v b0 - v a0 = β :=
      groupAverageVector_sub_of_mem_of_not_mem (w := w) hb0 ha0not
    by_cases hx : x ∈ E
    · rw [if_pos hx, mul_one]
      have : v x = v b0 := by
        dsimp [v]; rw [groupAverageVector_eq_of_mem hx, groupAverageVector_eq_of_mem hb0]
      linarith
    · rw [if_neg hx, mul_zero, add_zero]
      dsimp [v]; rw [groupAverageVector_eq_of_not_mem hx, groupAverageVector_eq_of_not_mem ha0not]
  have hβ_eq : β = v b0 - v a0 := (groupAverageVector_sub_of_mem_of_not_mem (w := w) hb0 ha0not).symm
  have hprelim := local_preliminary_bounds hμ hm (by omega : 0 < q) E hE hEc hdev
  have hXle : paperX0 μ E ≤ (m : ℝ) * C * ((q : ℝ) ^ 4)⁻¹ := hprelim.1
  have hβ2 : β ^ 2 ≤ 4 * (C * ((q : ℝ) ^ 4)⁻¹) := hprelim.2.2.1
  have hβ_abs : |β| ≤ 2 * Real.sqrt C * ((q : ℝ) ^ 2)⁻¹ := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hC0]
    have hpow : (((q : ℝ) ^ 2)⁻¹) ^ 2 = ((q : ℝ) ^ 4)⁻¹ := by rw [inv_pow, ← pow_mul]
    rw [hpow]; linarith
  have hd_abs : ∀ (t : Fin m) (x : Fin q), |d t x| ≤ Real.sqrt ((m : ℝ) * C) * ((q : ℝ) ^ 2)⁻¹ := by
    intro t x
    have hsq : (d t x) ^ 2 ≤ labelVectorL2Sq (d t) :=
      Finset.single_le_sum (fun y _ => sq_nonneg (d t y)) (Finset.mem_univ x)
    have hleX : labelVectorL2Sq (d t) ≤ paperX0 μ E := by
      rw [paperX0_eq_sum_labelVectorL2Sq]
      exact Finset.single_le_sum (fun u _ => labelVectorL2Sq_nonneg _) (Finset.mem_univ t)
    apply abs_le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hpow : (((q : ℝ) ^ 2)⁻¹) ^ 2 = ((q : ℝ) ^ 4)⁻¹ := by rw [inv_pow, ← pow_mul]
    rw [hpow]; linarith
  -- wedge expansion for a single ordered triple (u, v1, v2)
  let pE : ℝ := ∑ x ∈ E, v x
  have hsumI : ∀ s : Fin m, (∑ z : Fin m → Fin q, μ z * (if z s ∈ E then (1 : ℝ) else 0)) = pE + Z s := by
    intro s
    have h1 : (∑ z : Fin m → Fin q, μ z * (if z s ∈ E then (1 : ℝ) else 0))
        = ∑ x ∈ E, labelMarginal μ s x := by
      unfold labelMarginal
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro z _
      by_cases hz : z s ∈ E
      · rw [if_pos hz, mul_one]
        symm
        rw [Finset.sum_eq_single (z s)]
        · simp
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd hz h
      · rw [if_neg hz, mul_zero]
        symm
        exact Finset.sum_eq_zero (fun x hx => by simp [show z s ≠ x from fun h => hz (h ▸ hx)])
    rw [h1]
    dsimp [Z, pE, labelMarginalGroupDeviation]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _; ring
  have hsumv3 : (∑ a : Fin q, (v a) ^ 3) = (v a0) ^ 2 + (2 * v a0 + β) * β * pE := by
    have h1 : ∀ a : Fin q, (v a) ^ 3
        = v a * ((v a0) ^ 2 + (2 * v a0 + β) * β * (if a ∈ E then 1 else 0)) := by
      intro a
      by_cases ha : a ∈ E
      · have hval := hv_ind a; rw [if_pos ha, mul_one] at hval
        rw [if_pos ha, mul_one, hval]; ring
      · have hval := hv_ind a; rw [if_neg ha, mul_zero, add_zero] at hval
        rw [if_neg ha, mul_zero, add_zero, hval]; ring
    calc
      (∑ a : Fin q, (v a) ^ 3)
          = ∑ a : Fin q, ((v a0) ^ 2 * v a
              + (2 * v a0 + β) * β * (if a ∈ E then v a else 0)) := by
            apply Finset.sum_congr rfl; intro a _
            rw [h1 a]; split_ifs <;> ring
      _ = (v a0) ^ 2 * (∑ a : Fin q, v a)
              + (2 * v a0 + β) * β * (∑ a ∈ E, v a) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              Finset.sum_ite_mem, Finset.univ_inter]
      _ = (v a0) ^ 2 + (2 * v a0 + β) * β * pE := by rw [hv1, mul_one]
  let gW : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℝ := fun u v1 v2 =>
    if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then
      rowGaugeBadProb P μ (H {s(u, v1), s(u, v2)})
        - rowGaugeBadProb P (constantRowLaw (m := m) v) (H {s(u, v1), s(u, v2)})
    else 0
  let linW : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → ℝ := fun u v1 v2 =>
    if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then
      (v a0 + β / 2) * β * (Z (layerAt u v1 h.1) + Z (layerAt u v2 h.2.1))
        + ((v b0) ^ 2 - (v a0) ^ 2) * (Z (layerAt v1 u h.1.symm) + Z (layerAt v2 u h.2.1.symm))
    else 0
  have hwedge_pt : ∀ (u v1 v2 : Fin (m + 1)),
      |gW u v1 v2 - linW u v1 v2|
        ≤ (3 * M * paperX0 μ E)
          + ((1 / 2 : ℝ) * β ^ 2 + 2 * |β| * (Real.sqrt ((m : ℝ) * C) * ((q : ℝ) ^ 2)⁻¹))
              * nonconstantRowMass μ := by
    intro u v1 v2
    by_cases h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2
    · obtain ⟨h1, h2, h12⟩ := h
      have hcond : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 := ⟨h1, h2, h12⟩
      dsimp only [gW, linW]
      rw [dif_pos hcond, dif_pos hcond]
      dsimp only [H]
      simp only [Finset.coe_pair, Finset.coe_singleton]
      rw [rowGaugeBadProb_wedge_eq P hμ h1 h2 h12,
        rowGaugeBadProb_wedge_constantRowLaw hm P E hP v hconst hv0 hv1 h1 h2 h12]
      let s1 := layerAt u v1 h1
      let s2 := layerAt u v2 h2
      let t1 := layerAt v1 u h1.symm
      let t2 := layerAt v2 u h2.symm
      let g1 := edgeGauge P u v1
      let g2 := edgeGauge P u v2
      have hpres1 : ∀ x : Fin q, x ∈ E ↔ g1 x ∈ E := edgeGauge_preserves P E hP h1
      have hpres2 : ∀ x : Fin q, x ∈ E ↔ g2 x ∈ E := edgeGauge_preserves P E hP h2
      have hvg1 : ∀ x : Fin q, v (g1 x) = v x := by
        intro x
        have hps : ∀ a : Fin q, a ∈ E ↔ g1.symm a ∈ E := by
          intro a; have := hpres1 (g1.symm a); simpa using this.symm
        simpa [permuteLabelVector] using congrFun
          (permuteLabelVector_eq_self_of_groupConstant g1.symm v E hconst hps) x
      have hvg2 : ∀ x : Fin q, v (g2 x) = v x := by
        intro x
        have hps : ∀ a : Fin q, a ∈ E ↔ g2.symm a ∈ E := by
          intro a; have := hpres2 (g2.symm a); simpa using this.symm
        simpa [permuteLabelVector] using congrFun
          (permuteLabelVector_eq_self_of_groupConstant g2.symm v E hconst hps) x
      have hsplit : (∑ z : Fin m → Fin q,
            μ z * labelMarginal μ t1 (g1 (z s1)) * labelMarginal μ t2 (g2 (z s2)))
          = (∑ z : Fin m → Fin q, μ z * v (z s1) * v (z s2))
            + (∑ z : Fin m → Fin q, μ z * v (z s2) * d t1 (g1 (z s1)))
            + (∑ z : Fin m → Fin q, μ z * v (z s1) * d t2 (g2 (z s2)))
            + (∑ z : Fin m → Fin q, μ z * d t1 (g1 (z s1)) * d t2 (g2 (z s2))) := by
        simp_rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro z _
        have e1 : labelMarginal μ t1 (g1 (z s1)) = v (z s1) + d t1 (g1 (z s1)) := by
          dsimp [d, labelMarginalDeviationVector]; rw [hvg1]; ring
        have e2 : labelMarginal μ t2 (g2 (z s2)) = v (z s2) + d t2 (g2 (z s2)) := by
          dsimp [d, labelMarginalDeviationVector]; rw [hvg2]; ring
        rw [e1, e2]; ring
      -- vv term
      let errVV : ℝ := -(1 / 2 : ℝ) * ∑ z : Fin m → Fin q,
        μ z * ((if z s1 ∈ E then (1 : ℝ) else 0) - (if z s2 ∈ E then (1 : ℝ) else 0)) ^ 2
      have hvv_eq : (∑ z : Fin m → Fin q, μ z * v (z s1) * v (z s2))
          - (∑ a : Fin q, (v a) ^ 3)
          = (v a0 + β / 2) * β * (Z s1 + Z s2) + β ^ 2 * errVV := by
        rw [hsumv3]
        have hI12 : (∑ z : Fin m → Fin q,
              μ z * (if z s1 ∈ E then (1 : ℝ) else 0) * (if z s2 ∈ E then (1 : ℝ) else 0))
            = (∑ z : Fin m → Fin q, μ z * (if z s1 ∈ E then (1 : ℝ) else 0)
                + ∑ z : Fin m → Fin q, μ z * (if z s2 ∈ E then (1 : ℝ) else 0)) / 2 + errVV := by
          dsimp [errVV]
          rw [← Finset.sum_add_distrib]
          calc
            (∑ z : Fin m → Fin q, μ z * (if z s1 ∈ E then (1 : ℝ) else 0) * (if z s2 ∈ E then (1 : ℝ) else 0))
                = ∑ z : Fin m → Fin q,
                    ((μ z * (if z s1 ∈ E then (1 : ℝ) else 0) + μ z * (if z s2 ∈ E then (1 : ℝ) else 0)) / 2
                      - (1 / 2 : ℝ) * (μ z * ((if z s1 ∈ E then (1 : ℝ) else 0)
                          - (if z s2 ∈ E then (1 : ℝ) else 0)) ^ 2)) := by
                  apply Finset.sum_congr rfl; intro z _
                  by_cases h1E : z s1 ∈ E <;> by_cases h2E : z s2 ∈ E <;> simp [h1E, h2E] <;> ring
            _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum]; ring
        have hvv_exp : (∑ z : Fin m → Fin q, μ z * v (z s1) * v (z s2))
            = (v a0) ^ 2 * (∑ z : Fin m → Fin q, μ z)
              + v a0 * β * ((∑ z : Fin m → Fin q, μ z * (if z s1 ∈ E then (1 : ℝ) else 0))
                  + (∑ z : Fin m → Fin q, μ z * (if z s2 ∈ E then (1 : ℝ) else 0)))
              + β ^ 2 * (∑ z : Fin m → Fin q,
                  μ z * (if z s1 ∈ E then (1 : ℝ) else 0) * (if z s2 ∈ E then (1 : ℝ) else 0)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro z _
          rw [hv_ind (z s1), hv_ind (z s2)]; ring
        rw [hvv_exp, hμ.2, hI12, hsumI s1, hsumI s2]; ring
      have herrVV_abs : |errVV| ≤ (1 / 2 : ℝ) * nonconstantRowMass μ := by
        dsimp [errVV]
        rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have hnn : 0 ≤ ∑ z : Fin m → Fin q,
            μ z * ((if z s1 ∈ E then (1 : ℝ) else 0) - (if z s2 ∈ E then (1 : ℝ) else 0)) ^ 2 :=
          Finset.sum_nonneg (fun z _ => mul_nonneg (hμ.1 z) (sq_nonneg _))
        rw [abs_of_nonneg hnn]
        unfold nonconstantRowMass
        apply Finset.sum_le_sum; intro z _
        by_cases hc : LabelRowIsConstant z
        · rw [if_pos hc]
          have heq : z s1 = z s2 := by rcases hc with ⟨a, ha⟩; simp [ha]
          rw [heq]; simp
        · rw [if_neg hc]
          by_cases h1E : z s1 ∈ E <;> by_cases h2E : z s2 ∈ E <;> simp [h1E, h2E, hμ.1 z]
      -- vd helper
      have hvd_bound : ∀ (sa sb ta : Fin m) (ga : Equiv.Perm (Fin q)),
          (∀ x : Fin q, x ∈ E ↔ ga x ∈ E) →
          |(∑ z : Fin m → Fin q, μ z * v (z sb) * d ta (ga (z sa)))
              - ((v b0) ^ 2 - (v a0) ^ 2) * Z ta|
            ≤ M * paperX0 μ E
              + |β| * (Real.sqrt ((m : ℝ) * C) * ((q : ℝ) ^ 2)⁻¹) * nonconstantRowMass μ := by
        intro sa sb ta ga hga
        let rep := ∑ z : Fin m → Fin q, μ z * (v (z sb) - v (z sa)) * d ta (ga (z sa))
        let main := ∑ z : Fin m → Fin q, μ z * v (z sa) * d ta (ga (z sa))
        have hdecomp : (∑ z : Fin m → Fin q, μ z * v (z sb) * d ta (ga (z sa))) = rep + main := by
          dsimp [rep, main]; rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro z _; ring
        have hrep : |rep| ≤ |β| * (Real.sqrt ((m : ℝ) * C) * ((q : ℝ) ^ 2)⁻¹) * nonconstantRowMass μ := by
          dsimp [rep]
          calc
            |∑ z : Fin m → Fin q, μ z * (v (z sb) - v (z sa)) * d ta (ga (z sa))|
                ≤ ∑ z : Fin m → Fin q, |μ z * (v (z sb) - v (z sa)) * d ta (ga (z sa))| :=
                  Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ z : Fin m → Fin q,
                  |β| * (Real.sqrt ((m : ℝ) * C) * ((q : ℝ) ^ 2)⁻¹)
                    * (if LabelRowIsConstant z then 0 else μ z) := by
                  apply Finset.sum_le_sum; intro z _
                  by_cases hc : LabelRowIsConstant z
                  · rw [if_pos hc]
                    have heq : z sb = z sa := by rcases hc with ⟨a, ha⟩; simp [ha]
                    rw [heq]; simp
                  · rw [if_neg hc, abs_mul, abs_mul, abs_of_nonneg (hμ.1 z)]
                    have hvs : |v (z sb) - v (z sa)| ≤ |β| := by
                      rw [hv_ind (z sb), hv_ind (z sa)]
                      by_cases h1E : z sb ∈ E <;> by_cases h2E : z sa ∈ E <;> simp [h1E, h2E]
                    have hdt := hd_abs ta (ga (z sa))
                    calc
                      μ z * |v (z sb) - v (z sa)| * |d ta (ga (z sa))|
                          ≤ μ z * |β| * (Real.sqrt ((m : ℝ) * C) * ((q : ℝ) ^ 2)⁻¹) := by
                            apply mul_le_mul _ hdt (abs_nonneg _) (mul_nonneg (hμ.1 z) (abs_nonneg _))
                            exact mul_le_mul_of_nonneg_left hvs (hμ.1 z)
                      _ = |β| * (Real.sqrt ((m : ℝ) * C) * ((q : ℝ) ^ 2)⁻¹) * μ z := by ring
            _ = _ := by rw [← Finset.mul_sum]; rfl
        have hmain_eq : main = labelInner (labelMarginalVector μ sa)
            (fun x => v x * permuteLabelVector ga.symm (d ta) x) := by
          dsimp [main]
          unfold labelInner labelMarginalVector labelMarginal permuteLabelVector
          simp_rw [Equiv.symm_symm, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro z _
          rw [Finset.sum_eq_single (z sa)]
          · simp [mul_assoc]
          · intro x _ hx; simp [hx.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hmain_id := labelInner_marginalVector_mul_permutedDeviation_eq
          hμ hm E hE hEc ga hga hb0 ha0not sa ta
        dsimp only at hmain_id
        rw [hdecomp, hmain_eq, hmain_id]
        have hrem_abs : |labelInner (d sa) (fun x => v x * permuteLabelVector ga.symm (d ta) x)|
            ≤ M * paperX0 μ E := by
          apply abs_le_of_sq_le_sq _ (mul_nonneg hM0 (paperX0_nonneg μ E))
          have h1 := labelInner_sq_le (d sa) (fun x => v x * permuteLabelVector ga.symm (d ta) x)
          have h2 : labelVectorL2Sq (fun x => v x * permuteLabelVector ga.symm (d ta) x)
              ≤ M ^ 2 * labelVectorL2Sq (d ta) := by
            calc
              _ ≤ M ^ 2 * labelVectorL2Sq (permuteLabelVector ga.symm (d ta)) :=
                    labelVectorL2Sq_mul_bound v _ hM0 (fun x => by
                      rw [abs_of_nonneg (hv0 x)]; exact hv_le x)
              _ = M ^ 2 * labelVectorL2Sq (d ta) := by rw [labelVectorL2Sq_permuteLabelVector]
          have hdsa : labelVectorL2Sq (d sa) ≤ paperX0 μ E := by
            rw [paperX0_eq_sum_labelVectorL2Sq]
            exact Finset.single_le_sum (fun i _ => labelVectorL2Sq_nonneg _) (Finset.mem_univ sa)
          have hdta : labelVectorL2Sq (d ta) ≤ paperX0 μ E := by
            rw [paperX0_eq_sum_labelVectorL2Sq]
            exact Finset.single_le_sum (fun i _ => labelVectorL2Sq_nonneg _) (Finset.mem_univ ta)
          calc
            (labelInner (d sa) (fun x => v x * permuteLabelVector ga.symm (d ta) x)) ^ 2
                ≤ labelVectorL2Sq (d sa) * (M ^ 2 * labelVectorL2Sq (d ta)) :=
                  le_trans h1 (mul_le_mul_of_nonneg_left h2 (labelVectorL2Sq_nonneg _))
            _ ≤ paperX0 μ E * (M ^ 2 * paperX0 μ E) :=
                  mul_le_mul hdsa (mul_le_mul_of_nonneg_left hdta (sq_nonneg M))
                    (mul_nonneg (sq_nonneg M) (labelVectorL2Sq_nonneg _)) (paperX0_nonneg μ E)
            _ = (M * paperX0 μ E) ^ 2 := by ring
        have hsub : rep + (((v b0) ^ 2 - (v a0) ^ 2) * Z ta
              + labelInner (d sa) (fun x => v x * permuteLabelVector ga.symm (d ta) x))
              - ((v b0) ^ 2 - (v a0) ^ 2) * Z ta
            = rep + labelInner (d sa) (fun x => v x * permuteLabelVector ga.symm (d ta) x) := by
          ring
        rw [hsub]
        linarith [abs_add_le rep
          (labelInner (d sa) (fun x => v x * permuteLabelVector ga.symm (d ta) x)), hrep, hrem_abs]
      -- dd bound
      have hdd_abs : |∑ z : Fin m → Fin q, μ z * d t1 (g1 (z s1)) * d t2 (g2 (z s2))|
          ≤ M * paperX0 μ E := by
        apply abs_le_of_sq_le_sq _ (mul_nonneg hM0 (paperX0_nonneg μ E))
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
          (fun z : Fin m → Fin q => Real.sqrt (μ z) * d t1 (g1 (z s1)))
          (fun z : Fin m → Fin q => Real.sqrt (μ z) * d t2 (g2 (z s2)))
        have hlhs : (∑ z : Fin m → Fin q,
            (Real.sqrt (μ z) * d t1 (g1 (z s1))) * (Real.sqrt (μ z) * d t2 (g2 (z s2))))
            = ∑ z : Fin m → Fin q, μ z * d t1 (g1 (z s1)) * d t2 (g2 (z s2)) := by
          apply Finset.sum_congr rfl; intro z _
          have hs : Real.sqrt (μ z) * Real.sqrt (μ z) = μ z := Real.mul_self_sqrt (hμ.1 z)
          calc
            Real.sqrt (μ z) * d t1 (g1 (z s1)) * (Real.sqrt (μ z) * d t2 (g2 (z s2)))
                = (Real.sqrt (μ z) * Real.sqrt (μ z)) * d t1 (g1 (z s1)) * d t2 (g2 (z s2)) := by ring
            _ = _ := by rw [hs]
        rw [hlhs] at hcs
        have hfac : ∀ (sa ta : Fin m) (ga : Equiv.Perm (Fin q)),
            (∑ z : Fin m → Fin q, (Real.sqrt (μ z) * d ta (ga (z sa))) ^ 2)
              ≤ M * paperX0 μ E := by
          intro sa ta ga
          calc
            (∑ z : Fin m → Fin q, (Real.sqrt (μ z) * d ta (ga (z sa))) ^ 2)
                = ∑ z : Fin m → Fin q, μ z * (d ta (ga (z sa))) ^ 2 := by
                  apply Finset.sum_congr rfl; intro z _
                  rw [mul_pow, Real.sq_sqrt (hμ.1 z)]
            _ = ∑ x : Fin q, labelMarginal μ sa x * (d ta (ga x)) ^ 2 := by
                  unfold labelMarginal
                  simp_rw [Finset.sum_mul]
                  rw [Finset.sum_comm]
                  apply Finset.sum_congr rfl; intro z _
                  rw [Finset.sum_eq_single (z sa)]
                  · simp
                  · intro x _ hx; simp [hx.symm]
                  · intro h; exact absurd (Finset.mem_univ _) h
            _ ≤ ∑ x : Fin q, M * (d ta (ga x)) ^ 2 :=
                  Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_right (hρ_le sa x) (sq_nonneg _))
            _ = M * ∑ x : Fin q, (d ta (ga x)) ^ 2 := by rw [← Finset.mul_sum]
            _ = M * labelVectorL2Sq (d ta) := by
                  congr 1; exact Equiv.sum_comp ga (fun y => (d ta y) ^ 2)
            _ ≤ M * paperX0 μ E := by
                  apply mul_le_mul_of_nonneg_left _ hM0
                  rw [paperX0_eq_sum_labelVectorL2Sq]
                  exact Finset.single_le_sum (fun i _ => labelVectorL2Sq_nonneg _) (Finset.mem_univ ta)
        have h1f := hfac s1 t1 g1
        have h2f := hfac s2 t2 g2
        have h1nn : 0 ≤ ∑ z : Fin m → Fin q, (Real.sqrt (μ z) * d t1 (g1 (z s1))) ^ 2 :=
          Finset.sum_nonneg (fun _ _ => sq_nonneg _)
        calc
          (∑ z : Fin m → Fin q, μ z * d t1 (g1 (z s1)) * d t2 (g2 (z s2))) ^ 2
              ≤ (M * paperX0 μ E) * (M * paperX0 μ E) :=
                le_trans hcs (mul_le_mul h1f h2f (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
                  (mul_nonneg hM0 (paperX0_nonneg μ E)))
          _ = (M * paperX0 μ E) ^ 2 := by ring
      have hvd1 := hvd_bound s1 s2 t1 g1 hpres1
      have hvd2 := hvd_bound s2 s1 t2 g2 hpres2
      have hvv_abs : |β ^ 2 * errVV| ≤ (1 / 2 : ℝ) * β ^ 2 * nonconstantRowMass μ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg β)]
        nlinarith [herrVV_abs]
      have hcomb :
          (∑ z : Fin m → Fin q, μ z * labelMarginal μ t1 (g1 (z s1)) * labelMarginal μ t2 (g2 (z s2)))
            - (∑ a : Fin q, (v a) ^ 3)
            - ((v a0 + β / 2) * β * (Z s1 + Z s2) + ((v b0) ^ 2 - (v a0) ^ 2) * (Z t1 + Z t2))
          = (β ^ 2 * errVV)
            + (((∑ z : Fin m → Fin q, μ z * v (z s2) * d t1 (g1 (z s1)))
                - ((v b0) ^ 2 - (v a0) ^ 2) * Z t1)
              + ((∑ z : Fin m → Fin q, μ z * v (z s1) * d t2 (g2 (z s2)))
                - ((v b0) ^ 2 - (v a0) ^ 2) * Z t2)
              + (∑ z : Fin m → Fin q, μ z * d t1 (g1 (z s1)) * d t2 (g2 (z s2)))) := by
        rw [hsplit]; linarith [hvv_eq]
      rw [hcomb]
      have h1a := abs_add_le (β ^ 2 * errVV)
        (((∑ z, μ z * v (z s2) * d t1 (g1 (z s1))) - ((v b0) ^ 2 - (v a0) ^ 2) * Z t1)
          + ((∑ z, μ z * v (z s1) * d t2 (g2 (z s2))) - ((v b0) ^ 2 - (v a0) ^ 2) * Z t2)
          + ∑ z, μ z * d t1 (g1 (z s1)) * d t2 (g2 (z s2)))
      have h2a := abs_add_le
        (((∑ z, μ z * v (z s2) * d t1 (g1 (z s1))) - ((v b0) ^ 2 - (v a0) ^ 2) * Z t1)
          + ((∑ z, μ z * v (z s1) * d t2 (g2 (z s2))) - ((v b0) ^ 2 - (v a0) ^ 2) * Z t2))
        (∑ z, μ z * d t1 (g1 (z s1)) * d t2 (g2 (z s2)))
      have h3a := abs_add_le
        ((∑ z, μ z * v (z s2) * d t1 (g1 (z s1))) - ((v b0) ^ 2 - (v a0) ^ 2) * Z t1)
        ((∑ z, μ z * v (z s1) * d t2 (g2 (z s2))) - ((v b0) ^ 2 - (v a0) ^ 2) * Z t2)
      -- note we have 3 * M * X₀ here; adjust KX? Check below!
      linarith
    · dsimp only [gW, linW]
      rw [dif_neg h, dif_neg h, sub_self, abs_zero]
      have := paperX0_nonneg μ E
      have := hμ.nonconstantRowMass_nonneg
      positivity
  -- Actually the wedge sum has 3*M*X₀ from vd1, vd2, dd; we can tighten 3 ≤ 3 inside KX (already 2+1=3!).
  -- Now prove ∑ linW = 0 identically!
  have hsum_linW : (∑ u : Fin (m + 1), ∑ v1 : Fin (m + 1), ∑ v2 : Fin (m + 1), linW u v1 v2) = 0 := by
    have hZ_s1 : (∑ u : Fin (m + 1), ∑ v1 : Fin (m + 1), ∑ v2 : Fin (m + 1),
        if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then Z (layerAt u v1 h.1) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro u _
      have hinner : ∀ v1 : Fin (m + 1),
          (∑ v2 : Fin (m + 1), if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then Z (layerAt u v1 h.1) else 0)
            = ((m - 1 : ℕ) : ℝ) * (if h1 : u ≠ v1 then Z (layerAt u v1 h1) else 0) := by
        intro v1
        by_cases h1 : u ≠ v1
        · rw [dif_pos h1]
          have hcard : ((Finset.univ.erase u).erase v1).card = m - 1 := by
            have hv1m : v1 ∈ Finset.univ.erase u := by simp [h1.symm]
            rw [Finset.card_erase_of_mem hv1m, Finset.card_erase_of_mem (Finset.mem_univ u),
              Finset.card_univ, Fintype.card_fin]
            omega
          calc
            (∑ v2 : Fin (m + 1), if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then Z (layerAt u v1 h.1) else 0)
                = ∑ v2 ∈ (Finset.univ.erase u).erase v1, Z (layerAt u v1 h1) := by
                  have heq : Finset.univ.filter (fun v2 => u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2)
                      = (Finset.univ.erase u).erase v1 := by
                    ext v2
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
                    constructor
                    · rintro ⟨_, h2, h12⟩; exact ⟨h12.symm, h2.symm⟩
                    · rintro ⟨h12, h2⟩; exact ⟨h1, h2.symm, h12.symm⟩
                  rw [← heq, Finset.sum_filter]
                  apply Finset.sum_congr rfl; intro v2 _
                  by_cases hh : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2
                  · rw [dif_pos hh, if_pos hh]
                  · rw [dif_neg hh, if_neg hh]
            _ = ((m - 1 : ℕ) : ℝ) * Z (layerAt u v1 h1) := by
                  rw [Finset.sum_const, hcard, nsmul_eq_mul]
        · rw [dif_neg h1, mul_zero]
          apply Finset.sum_eq_zero; intro v2 _; simp [h1]
      simp_rw [hinner, ← Finset.mul_sum]
      have hzero := sum_layerAt_groupDeviation_eq_zero hμ hm E hE u
      have hswap : (∑ v1 : Fin (m + 1), if h1 : u ≠ v1 then Z (layerAt u v1 h1) else 0) = 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)]
        simp only [ne_eq, not_true_eq_false, ↓reduceDIte, zero_add]
        exact hzero
      rw [hswap, mul_zero]
    have hZ_s2 : (∑ u : Fin (m + 1), ∑ v1 : Fin (m + 1), ∑ v2 : Fin (m + 1),
        if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then Z (layerAt u v2 h.2.1) else 0) = 0 := by
      trans (∑ u : Fin (m + 1), ∑ v1 : Fin (m + 1), ∑ v2 : Fin (m + 1),
        if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then Z (layerAt u v1 h.1) else 0)
      · apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v1 _
        apply Finset.sum_congr rfl; intro v2 _
        by_cases h : u ≠ v2 ∧ u ≠ v1 ∧ v2 ≠ v1
        · have h' : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 := ⟨h.2.1, h.1, h.2.2.symm⟩
          rw [dif_pos h, dif_pos h']
        · have h' : ¬ (u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2) := fun hh => h ⟨hh.2.1, hh.1, hh.2.2.symm⟩
          rw [dif_neg h, dif_neg h']
      · exact hZ_s1
    have hZ_t1 : (∑ u : Fin (m + 1), ∑ v1 : Fin (m + 1), ∑ v2 : Fin (m + 1),
        if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then Z (layerAt v1 u h.1.symm) else 0) = 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro v1 _
      have hinner : ∀ u : Fin (m + 1),
          (∑ v2 : Fin (m + 1), if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then Z (layerAt v1 u h.1.symm) else 0)
            = ((m - 1 : ℕ) : ℝ) * (if h1 : u ≠ v1 then Z (layerAt v1 u h1.symm) else 0) := by
        intro u
        by_cases h1 : u ≠ v1
        · rw [dif_pos h1]
          have hcard : ((Finset.univ.erase u).erase v1).card = m - 1 := by
            have hv1m : v1 ∈ Finset.univ.erase u := by simp [h1.symm]
            rw [Finset.card_erase_of_mem hv1m, Finset.card_erase_of_mem (Finset.mem_univ u),
              Finset.card_univ, Fintype.card_fin]
            omega
          calc
            (∑ v2 : Fin (m + 1), if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then Z (layerAt v1 u h.1.symm) else 0)
                = ∑ v2 ∈ (Finset.univ.erase u).erase v1, Z (layerAt v1 u h1.symm) := by
                  have heq : Finset.univ.filter (fun v2 => u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2)
                      = (Finset.univ.erase u).erase v1 := by
                    ext v2
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
                    constructor
                    · rintro ⟨_, h2, h12⟩; exact ⟨h12.symm, h2.symm⟩
                    · rintro ⟨h12, h2⟩; exact ⟨h1, h2.symm, h12.symm⟩
                  rw [← heq, Finset.sum_filter]
                  apply Finset.sum_congr rfl; intro v2 _
                  by_cases h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 <;> simp [h]
            _ = ((m - 1 : ℕ) : ℝ) * Z (layerAt v1 u h1.symm) := by
                  rw [Finset.sum_const, hcard, nsmul_eq_mul]
        · rw [dif_neg h1, mul_zero]
          apply Finset.sum_eq_zero; intro v2 _; simp [h1]
      simp_rw [hinner, ← Finset.mul_sum]
      have hzero := sum_layerAt_rev_groupDeviation_eq_zero hμ hm E hE v1
      have hswap : (∑ u : Fin (m + 1), if h1 : u ≠ v1 then Z (layerAt v1 u h1.symm) else 0) = 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v1)]
        simp only [ne_eq, not_true_eq_false, ↓reduceDIte, zero_add]
        exact hzero
      rw [hswap, mul_zero]
    have hZ_t2 : (∑ u : Fin (m + 1), ∑ v1 : Fin (m + 1), ∑ v2 : Fin (m + 1),
        if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then Z (layerAt v2 u h.2.1.symm) else 0) = 0 := by
      trans (∑ u : Fin (m + 1), ∑ v1 : Fin (m + 1), ∑ v2 : Fin (m + 1),
        if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then Z (layerAt v1 u h.1.symm) else 0)
      · apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro v1 _
        apply Finset.sum_congr rfl; intro v2 _
        by_cases h : u ≠ v2 ∧ u ≠ v1 ∧ v2 ≠ v1
        · have h' : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 := ⟨h.2.1, h.1, h.2.2.symm⟩
          rw [dif_pos h, dif_pos h']
        · have h' : ¬ (u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2) := fun hh => h ⟨hh.2.1, hh.1, hh.2.2.symm⟩
          rw [dif_neg h, dif_neg h']
      · exact hZ_t1
    have hlin_split : (∑ u : Fin (m + 1), ∑ v1 : Fin (m + 1), ∑ v2 : Fin (m + 1), linW u v1 v2)
        = (v a0 + β / 2) * β *
            ((∑ u, ∑ v1, ∑ v2, if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then Z (layerAt u v1 h.1) else 0)
              + (∑ u, ∑ v1, ∑ v2, if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then Z (layerAt u v2 h.2.1) else 0))
          + ((v b0) ^ 2 - (v a0) ^ 2) *
            ((∑ u, ∑ v1, ∑ v2, if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then Z (layerAt v1 u h.1.symm) else 0)
              + (∑ u, ∑ v1, ∑ v2, if h : u ≠ v1 ∧ u ≠ v2 ∧ v1 ≠ v2 then Z (layerAt v2 u h.2.1.symm) else 0)) := by
      simp_rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v1 _
      apply Finset.sum_congr rfl; intro v2 _
      dsimp only [linW]
      split_ifs <;> ring
    rw [hlin_split, hZ_s1, hZ_s2, hZ_t1, hZ_t2]; ring
  -- Convert unordered wedge sum to half ordered triple sum
  have hsumW : (∑ T ∈ W, (rowGaugeBadProb P μ (H T)
        - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)))
      = (1 / 2 : ℝ) * ∑ u : Fin (m + 1), ∑ v1 : Fin (m + 1), ∑ v2 : Fin (m + 1), gW u v1 v2 := by
    let g : Finset (Sym2 (Fin (m + 1))) → ℝ := fun T =>
      rowGaugeBadProb P μ (H T) - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)
    let Tr : Finset (Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) :=
      Finset.univ.filter (fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
    have hRHS : (∑ u : Fin (m + 1), ∑ v1 : Fin (m + 1), ∑ v2 : Fin (m + 1), gW u v1 v2)
        = ∑ t ∈ Tr, g {s(t.1, t.2.1), s(t.1, t.2.2)} := by
      rw [Finset.sum_filter]
      simp_rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v1 _
      apply Finset.sum_congr rfl; intro v2 _
      dsimp [gW]
    have hfib : (∑ t ∈ Tr, g {s(t.1, t.2.1), s(t.1, t.2.2)})
        = ∑ T ∈ W, ∑ t ∈ Tr.filter (fun t => ({s(t.1, t.2.1), s(t.1, t.2.2)} : Finset _) = T), g T := by
      have h1 : (∑ T ∈ W, ∑ t ∈ Tr.filter (fun t => ({s(t.1, t.2.1), s(t.1, t.2.2)} : Finset _) = T), g T)
          = ∑ T ∈ W, ∑ t ∈ Tr.filter (fun t => ({s(t.1, t.2.1), s(t.1, t.2.2)} : Finset _) = T),
              g {s(t.1, t.2.1), s(t.1, t.2.2)} := by
        apply Finset.sum_congr rfl; intro T _
        apply Finset.sum_congr rfl; intro t ht
        rw [(Finset.mem_filter.mp ht).2]
      rw [h1, ← Finset.sum_biUnion]
      · apply Finset.sum_congr
        · ext ⟨u, v1, v2⟩
          simp only [Finset.mem_biUnion, Finset.mem_filter, Tr, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2, h12⟩
            have hne : s(u, v1) ≠ s(u, v2) := by
              intro heq; rw [Sym2.eq_iff] at heq
              rcases heq with ⟨_, h⟩ | ⟨h, _⟩
              · exact h12 h
              · exact h2 h
            refine ⟨{s(u, v1), s(u, v2)}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
              Finset.card_pair hne, s(u, v1), by simp, s(u, v2), by simp, hne, u, by simp, by simp⟩,
              ⟨h1, h2, h12⟩, rfl⟩
            intro e he
            simp only [Finset.mem_insert, Finset.mem_singleton] at he
            rcases he with rfl | rfl <;> simp [allEdges, h1, h2]
          · rintro ⟨_, _, h, _⟩; exact h
        · intro _ _; rfl
      · intro T1 _ T2 _ hne
        change Disjoint (Tr.filter _) (Tr.filter _)
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        exact hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)
    have hcard2 : ∀ T ∈ W,
        (Tr.filter (fun t => ({s(t.1, t.2.1), s(t.1, t.2.2)} : Finset _) = T)).card = 2 := by
      intro T hT
      obtain ⟨hTsub, hTcard, e1, he1, e2, he2, hne, u0, hu1, hu2⟩ := Finset.mem_filter.mp hT
      obtain ⟨w1, hw1⟩ : ∃ w1, e1 = s(u0, w1) := by
        induction e1 using Sym2.ind with
        | _ x y =>
          simp only [Sym2.mem_iff] at hu1
          rcases hu1 with rfl | rfl
          · exact ⟨y, rfl⟩
          · exact ⟨x, Sym2.eq_swap⟩
      obtain ⟨w2, hw2⟩ : ∃ w2, e2 = s(u0, w2) := by
        induction e2 using Sym2.ind with
        | _ x y =>
          simp only [Sym2.mem_iff] at hu2
          rcases hu2 with rfl | rfl
          · exact ⟨y, rfl⟩
          · exact ⟨x, Sym2.eq_swap⟩
      have hTeq : T = {s(u0, w1), s(u0, w2)} := by
        obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hTcard
        simp only [Finset.mem_insert, Finset.mem_singleton] at he1 he2
        rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
        · exact absurd rfl hne
        · rw [hw1, hw2]
        · rw [hw1, hw2, Finset.pair_comm]
        · exact absurd rfl hne
      have h1 : u0 ≠ w1 := by
        have := (Finset.mem_powerset.mp hTsub) he1; rw [hw1] at this; simpa [allEdges] using this
      have h2 : u0 ≠ w2 := by
        have := (Finset.mem_powerset.mp hTsub) he2; rw [hw2] at this; simpa [allEdges] using this
      have h12 : w1 ≠ w2 := by intro h; apply hne; rw [hw1, hw2, h]
      have hset : Tr.filter (fun t => ({s(t.1, t.2.1), s(t.1, t.2.2)} : Finset _) = T)
          = {(u0, w1, w2), (u0, w2, w1)} := by
        ext ⟨a, b, c⟩
        simp only [Finset.mem_filter, Tr, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, hTeq]
        constructor
        · rintro ⟨⟨hab, hac, hbc⟩, hpair⟩
          have hmem1 : s(a, b) ∈ ({s(u0, w1), s(u0, w2)} : Finset _) := by rw [← hpair]; simp
          have hmem2 : s(a, c) ∈ ({s(u0, w1), s(u0, w2)} : Finset _) := by rw [← hpair]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
          rcases hmem1 with hm1 | hm1 <;> rcases hmem2 with hm2 | hm2
          · exfalso
            have hmemw : s(u0, w2) ∈ ({s(a, b), s(a, c)} : Finset _) := by rw [hpair]; simp
            rw [hm1, hm2] at hmemw
            simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hmemw
            rw [Sym2.eq_iff] at hmemw
            rcases hmemw with ⟨_, h⟩ | ⟨h, _⟩
            · exact h12 h.symm
            · exact h1 h
          · rw [Sym2.eq_iff] at hm1 hm2
            rcases hm1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hm2 with ⟨ha', hc'⟩ | ⟨ha', hc'⟩
            · exact Or.inl ⟨rfl, rfl, hc'⟩
            · exact absurd ha' h2
            · exact absurd ha' h1.symm
            · exact absurd ha' h12
          · rw [Sym2.eq_iff] at hm1 hm2
            rcases hm1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hm2 with ⟨ha', hc'⟩ | ⟨ha', hc'⟩
            · exact Or.inr ⟨rfl, rfl, hc'⟩
            · exact absurd ha' h1
            · exact absurd ha' h2.symm
            · exact absurd ha' h12.symm
          · exfalso
            have hmemw : s(u0, w1) ∈ ({s(a, b), s(a, c)} : Finset _) := by rw [hpair]; simp
            rw [hm1, hm2] at hmemw
            simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hmemw
            rw [Sym2.eq_iff] at hmemw
            rcases hmemw with ⟨_, h⟩ | ⟨h, _⟩
            · exact h12 h
            · exact h2 h
        · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
          · exact ⟨⟨h1, h2, h12⟩, rfl⟩
          · exact ⟨⟨h2, h1, h12.symm⟩, Finset.pair_comm _ _⟩
      rw [hset, Finset.card_pair]
      intro h; exact h12 (congrArg (fun x => x.2.1) h)
    rw [hRHS, hfib]
    have h2sum : ∑ T ∈ W, ∑ t ∈ Tr.filter (fun t => ({s(t.1, t.2.1), s(t.1, t.2.2)} : Finset _) = T), g T
        = (2 : ℝ) * ∑ T ∈ W, g T := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro T hT
      rw [Finset.sum_const, hcard2 T hT, nsmul_eq_mul]; norm_num
    rw [h2sum]; ring
  rw [hsumW, show (∑ u, ∑ v1, ∑ v2, gW u v1 v2)
      = ∑ u, ∑ v1, ∑ v2, (gW u v1 v2 - linW u v1 v2) by
    simp_rw [Finset.sum_sub_distrib]; rw [hsum_linW, sub_zero]]
  have hbound_pt : (1 / 2 : ℝ) * |∑ u, ∑ v1, ∑ v2, (gW u v1 v2 - linW u v1 v2)|
      ≤ (1 / 2 : ℝ) * N3 * ((3 * M * paperX0 μ E)
          + ((1 / 2 : ℝ) * β ^ 2 + 2 * |β| * (Real.sqrt ((m : ℝ) * C) * ((q : ℝ) ^ 2)⁻¹))
              * nonconstantRowMass μ) := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      |∑ u, ∑ v1, ∑ v2, (gW u v1 v2 - linW u v1 v2)|
          ≤ ∑ u, ∑ v1, ∑ v2, |gW u v1 v2 - linW u v1 v2| := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun u _ => ?_)
            exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun v1 _ =>
              Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _u : Fin (m + 1), ∑ _v1 : Fin (m + 1), ∑ _v2 : Fin (m + 1),
            ((3 * M * paperX0 μ E)
              + ((1 / 2 : ℝ) * β ^ 2 + 2 * |β| * (Real.sqrt ((m : ℝ) * C) * ((q : ℝ) ^ 2)⁻¹))
                  * nonconstantRowMass μ) := by
            exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v1 _ =>
              Finset.sum_le_sum fun v2 _ => hwedge_pt u v1 v2
      _ = N3 * _ := by simp [N3]; ring
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hβ_term : (1 / 2 : ℝ) * β ^ 2 + 2 * |β| * (Real.sqrt ((m : ℝ) * C) * ((q : ℝ) ^ 2)⁻¹)
      ≤ (2 * C + 4 * Real.sqrt C * Real.sqrt ((m : ℝ) * C)) * ((q : ℝ)⁻¹) ^ 4 := by
    have hq4 : ((q : ℝ) ^ 4)⁻¹ = ((q : ℝ)⁻¹) ^ 4 := by rw [inv_pow]
    have hq22 : ((q : ℝ) ^ 2)⁻¹ * ((q : ℝ) ^ 2)⁻¹ = ((q : ℝ)⁻¹) ^ 4 := by
      rw [← mul_inv, ← pow_add, inv_pow]
    have ht1 : (1 / 2 : ℝ) * β ^ 2 ≤ 2 * C * ((q : ℝ)⁻¹) ^ 4 := by
      rw [← hq4]; linarith [hβ2]
    have ht2 : 2 * |β| * (Real.sqrt ((m : ℝ) * C) * ((q : ℝ) ^ 2)⁻¹)
        ≤ 4 * Real.sqrt C * Real.sqrt ((m : ℝ) * C) * ((q : ℝ)⁻¹) ^ 4 := by
      calc
        2 * |β| * (Real.sqrt ((m : ℝ) * C) * ((q : ℝ) ^ 2)⁻¹)
            ≤ 2 * (2 * Real.sqrt C * ((q : ℝ) ^ 2)⁻¹)
                * (Real.sqrt ((m : ℝ) * C) * ((q : ℝ) ^ 2)⁻¹) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              linarith [hβ_abs]
        _ = 4 * Real.sqrt C * Real.sqrt ((m : ℝ) * C)
                * (((q : ℝ) ^ 2)⁻¹ * ((q : ℝ) ^ 2)⁻¹) := by ring
        _ = _ := by rw [hq22]
    linarith
  have hR0 : 0 ≤ nonconstantRowMass μ := hμ.nonconstantRowMass_nonneg
  have hX0 : 0 ≤ paperX0 μ E := paperX0_nonneg μ E
  have hN3_0 : 0 ≤ N3 := by dsimp [N3]; positivity
  calc
    (1 / 2 : ℝ) * |∑ u, ∑ v1, ∑ v2, (gW u v1 v2 - linW u v1 v2)|
        ≤ (1 / 2 : ℝ) * N3 * ((3 * M * paperX0 μ E)
            + (2 * C + 4 * Real.sqrt C * Real.sqrt ((m : ℝ) * C)) * ((q : ℝ)⁻¹) ^ 4
                * nonconstantRowMass μ) := by
          refine le_trans hbound_pt (mul_le_mul_of_nonneg_left ?_ (by positivity))
          linarith [mul_le_mul_of_nonneg_right hβ_term hR0]
    _ ≤ KX * (q : ℝ)⁻¹ * paperX0 μ E + KR * ((q : ℝ)⁻¹) ^ 4 * nonconstantRowMass μ := by
          dsimp [KX, KR, M]
          have h1 : 0 ≤ N3 * ((1 + Real.sqrt C) * (q : ℝ)⁻¹) * paperX0 μ E := by positivity
          have h2 : 0 ≤ N3 * (2 * C + 4 * Real.sqrt C * Real.sqrt ((m : ℝ) * C))
              * ((q : ℝ)⁻¹) ^ 4 * nonconstantRowMass μ := by positivity
          nlinarith [h1, h2]

/-- Combined bound over all two-edge subsets `T ⊆ allEdges (m + 1)` with `T.card = 2`. -/
theorem abs_sum_twoEdge_sub_nu0_le {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty) (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m, coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E) :
    let H : Finset (Sym2 (Fin (m + 1))) → SimpleGraph (Fin (m + 1)) :=
      fun T => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
    let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
    let T2 : Finset (Finset (Sym2 (Fin (m + 1)))) :=
      (allEdges (m + 1)).powerset.filter (fun T => T.card = 2)
    let KD : ℝ := ((allEdges (m + 1)).card : ℝ) * (((m + 1 : ℕ) : ℝ) / 2) * (1 + Real.sqrt C)
      + ((allEdges (m + 1)).card : ℝ) ^ 2 * (32 * (E.card : ℝ) * C + 2 * (m : ℝ) * C)
    let N3 : ℝ := ((m + 1 : ℕ) : ℝ) ^ 3
    let KX : ℝ := KD + N3 * (3 * (1 + Real.sqrt C))
    let KR : ℝ := N3 * (2 * C + 4 * Real.sqrt C * Real.sqrt ((m : ℝ) * C))
    |∑ T ∈ T2, (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T))|
      ≤ KX * (q : ℝ)⁻¹ * paperX0 μ E + KR * ((q : ℝ)⁻¹) ^ 4 * nonconstantRowMass μ := by
  classical
  intro H v T2 KD N3 KX KR
  let pDisj : Finset (Sym2 (Fin (m + 1))) → Prop := fun T =>
    ∀ e1 ∈ T, ∀ e2 ∈ T, e1 ≠ e2 → ∀ u : Fin (m + 1), ¬ (u ∈ e1 ∧ u ∈ e2)
  have hsplit := Finset.sum_filter_add_sum_filter_not T2 pDisj
    (fun T => rowGaugeBadProb P μ (H T) - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T))
  have hD_eq : T2.filter pDisj = (allEdges (m + 1)).powerset.filter (fun T =>
      T.card = 2 ∧ ∀ e1 ∈ T, ∀ e2 ∈ T, e1 ≠ e2 → ∀ u : Fin (m + 1), ¬ (u ∈ e1 ∧ u ∈ e2)) := by
    ext T; simp only [T2, pDisj, Finset.mem_filter, and_assoc]
  have hW_eq : T2.filter (fun T => ¬ pDisj T) = (allEdges (m + 1)).powerset.filter (fun T =>
      T.card = 2 ∧ ∃ e1 ∈ T, ∃ e2 ∈ T, e1 ≠ e2 ∧ ∃ u : Fin (m + 1), u ∈ e1 ∧ u ∈ e2) := by
    ext T
    simp only [T2, pDisj, Finset.mem_filter, and_assoc]
    push_neg
    rfl
  rw [← hsplit, hD_eq, hW_eq]
  have hD := abs_sum_disjoint_twoEdge_sub_nu0_le hμ hm hq1 hC0 E hE hEc hdev P hP
  have hW := abs_sum_wedge_twoEdge_sub_nu0_le hμ hm hq1 hC0 E hE hEc hdev P hP
  dsimp only at hD hW
  have htri := abs_add_le
    (∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T =>
      T.card = 2 ∧ ∀ e1 ∈ T, ∀ e2 ∈ T, e1 ≠ e2 → ∀ u : Fin (m + 1), ¬ (u ∈ e1 ∧ u ∈ e2)),
      (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)))
    (∑ T ∈ (allEdges (m + 1)).powerset.filter (fun T =>
      T.card = 2 ∧ ∃ e1 ∈ T, ∃ e2 ∈ T, e1 ≠ e2 ∧ ∃ u : Fin (m + 1), u ∈ e1 ∧ u ∈ e2),
      (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)))
  dsimp [KX, KD, KR, N3] at htri hD hW ⊢
  linarith

end UniformTuran
