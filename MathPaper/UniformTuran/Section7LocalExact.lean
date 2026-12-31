import MathPaper.UniformTuran.Section7Window
import MathPaper.UniformTuran.Forest
import MathPaper.UniformTuran.InclusionExclusion
import MathPaper.UniformTuran.ForestKernel
import MathPaper.UniformTuran.BipRankBound

/-!
# Conditional continuation after the window-rigidity step

This file begins the conditional treatment of the paper after
`WindowRigidityStatement`: subsequent results may use
`hW : WindowRigidityStatement` as an explicit hypothesis.

We start by introducing finite label laws on `[q]^m` and their one-dimensional
marginals, which are the basic objects in Section 7.2 of the paper.

Among the basic algebraic identities proved here are
* `⟨d_s,v⟩ = β Z_s` and `⟨ρ_s,ρ_t⟩ = ‖v‖² + β(Z_s+Z_t) + ⟨d_s,d_t⟩`;
* the vanishing of the total cross term with `v-u`, including under
  group-preserving relabellings of the coordinate deviations `d_s`;
* the variance decomposition
  `∑_s ‖ρ_s-u‖² = X₀ + m‖v-u‖²`;
* the wedge identities for `v² d_t(g·)` and their deviation-term bounds;
* conditional applications of `hW : WindowRigidityStatement` to
  counting-normalised three-coordinate marginals of uniform label laws.

The last part begins the finite-probability layer for Section 7.2:
`successProb`, `labelMapRelation`, `labelMapSuccessProb`, relation palettes
and the identification of `Palette.density` with the uniform-word success
probability.

It also defines the arbitrary-law graph-event probability `graphLawProb`,
identifies it with `lawEventProb` on `BadAll` of `graphEdgeFinset`, and
proves the arbitrary-law inclusion-exclusion identity
`inclusion_exclusion_law` / `inclusion_exclusion_successProb`.

`LocalComparisonTarget` records the resulting `lem:local` statement (with the
`O_k(h)` terms absorbed into every positive `ε`); its zero-deviation,
zero-nonconstant-mass equality case is checked in
`localComparisonTarget_conclusion_of_X0_R_zero`.
-/

namespace UniformTuran

variable {q m : ℕ}

/-- A (finite) label law on `[q]^m`: a nonnegative mass function of total mass one. -/
def IsLabelLaw (μ : (Fin m → Fin q) → ℝ) : Prop :=
  (∀ x, 0 ≤ μ x) ∧ (∑ x : Fin m → Fin q, μ x) = 1

/-- The one-dimensional marginal of a label law at coordinate `s` and label `a`. -/
noncomputable def labelMarginal (μ : (Fin m → Fin q) → ℝ) (s : Fin m) (a : Fin q) : ℝ :=
  ∑ x : Fin m → Fin q, if x s = a then μ x else 0

/-- All one-dimensional marginals are uniform with value `1/q`. -/
def HasUniformLabelMarginals (q : ℕ) (μ : (Fin m → Fin q) → ℝ) : Prop :=
  ∀ (s : Fin m) (a : Fin q), labelMarginal μ s a = 1 / (q : ℝ)

lemma IsLabelLaw.marginal_sum {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (s : Fin m) : (∑ a : Fin q, labelMarginal μ s a) = 1 := by
  classical
  unfold labelMarginal
  calc
    (∑ a : Fin q, ∑ x : Fin m → Fin q, if x s = a then μ x else 0)
        = ∑ x : Fin m → Fin q, ∑ a : Fin q, if x s = a then μ x else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ x : Fin m → Fin q, μ x := by
          apply Finset.sum_congr rfl
          intro x _
          simp
    _ = 1 := hμ.2

/-! Two-coordinate marginals, needed for the comparisons of triples and pairs
along edges in Section 7.2. -/

noncomputable def labelMarginal2 (μ : (Fin m → Fin q) → ℝ)
    (s t : Fin m) (a b : Fin q) : ℝ :=
  ∑ x : Fin m → Fin q, if x s = a ∧ x t = b then μ x else 0

lemma IsLabelLaw.marginal2_sum_right {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (s t : Fin m) (a : Fin q) :
    (∑ b : Fin q, labelMarginal2 μ s t a b) = labelMarginal μ s a := by
  classical
  unfold labelMarginal2 labelMarginal
  calc
    (∑ b : Fin q, ∑ x : Fin m → Fin q,
        if x s = a ∧ x t = b then μ x else 0)
        = ∑ x : Fin m → Fin q, ∑ b : Fin q,
            if x s = a ∧ x t = b then μ x else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ x : Fin m → Fin q, if x s = a then μ x else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x s = a
          · simp [hx]
          · simp [hx]

lemma labelMarginal2_comm (μ : (Fin m → Fin q) → ℝ)
    (s t : Fin m) (a b : Fin q) :
    labelMarginal2 μ s t a b = labelMarginal2 μ t s b a := by
  unfold labelMarginal2
  apply Finset.sum_congr rfl
  intro x _
  simp [and_comm]

lemma IsLabelLaw.marginal2_sum_left {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (s t : Fin m) (b : Fin q) :
    (∑ a : Fin q, labelMarginal2 μ s t a b) = labelMarginal μ t b := by
  calc
    (∑ a : Fin q, labelMarginal2 μ s t a b)
        = ∑ a : Fin q, labelMarginal2 μ t s b a := by
          apply Finset.sum_congr rfl
          intro a _
          exact labelMarginal2_comm μ s t a b
    _ = labelMarginal μ t b := hμ.marginal2_sum_right t s b

lemma IsLabelLaw.marginal2_sum_total {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (s t : Fin m) :
    (∑ a : Fin q, ∑ b : Fin q, labelMarginal2 μ s t a b) = 1 := by
  calc
    (∑ a : Fin q, ∑ b : Fin q, labelMarginal2 μ s t a b)
        = ∑ a : Fin q, labelMarginal μ s a := by
          apply Finset.sum_congr rfl
          intro a _
          exact hμ.marginal2_sum_right s t a
    _ = 1 := hμ.marginal_sum s

/-- A label law whose one-dimensional marginals are all uniform. -/
def IsUniformLabelLaw (q : ℕ) (μ : (Fin m → Fin q) → ℝ) : Prop :=
  IsLabelLaw μ ∧ HasUniformLabelMarginals q μ

/-- A row on which all coordinates carry the same label. -/
def LabelRowIsConstant (x : Fin m → Fin q) : Prop :=
  ∃ a : Fin q, ∀ s : Fin m, x s = a

noncomputable def constantRowMass (μ : (Fin m → Fin q) → ℝ) : ℝ := by
  classical
  exact ∑ x : Fin m → Fin q, if LabelRowIsConstant x then μ x else 0

noncomputable def nonconstantRowMass (μ : (Fin m → Fin q) → ℝ) : ℝ := by
  classical
  exact ∑ x : Fin m → Fin q, if LabelRowIsConstant x then 0 else μ x

lemma IsLabelLaw.constantRowMass_add_nonconstantRowMass
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    constantRowMass μ + nonconstantRowMass μ = 1 := by
  classical
  unfold constantRowMass nonconstantRowMass
  rw [← Finset.sum_add_distrib]
  calc
    (∑ x : Fin m → Fin q,
        ((if LabelRowIsConstant x then μ x else 0)
          + if LabelRowIsConstant x then 0 else μ x))
        = ∑ x : Fin m → Fin q, μ x := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : LabelRowIsConstant x <;> simp [hx]
    _ = 1 := hμ.2

lemma IsLabelLaw.constantRowMass_nonneg
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) : 0 ≤ constantRowMass μ := by
  classical
  unfold constantRowMass
  apply Finset.sum_nonneg
  intro x _
  by_cases hx : LabelRowIsConstant x <;> simp [hx, hμ.1 x]

lemma IsLabelLaw.nonconstantRowMass_nonneg
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) : 0 ≤ nonconstantRowMass μ := by
  classical
  unfold nonconstantRowMass
  apply Finset.sum_nonneg
  intro x _
  by_cases hx : LabelRowIsConstant x <;> simp [hx, hμ.1 x]

lemma IsLabelLaw.constantRowMass_le_one
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) : constantRowMass μ ≤ 1 := by
  have h := hμ.constantRowMass_add_nonconstantRowMass
  have h0 := hμ.nonconstantRowMass_nonneg
  linarith

lemma IsLabelLaw.nonconstantRowMass_le_one
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) : nonconstantRowMass μ ≤ 1 := by
  have h := hμ.constantRowMass_add_nonconstantRowMass
  have h0 := hμ.constantRowMass_nonneg
  linarith

/-- The average of the coordinate marginals, `w = m^{-1} ∑_s ρ_s` in Section 7.2. -/
noncomputable def averageLabelMarginal (μ : (Fin m → Fin q) → ℝ) (a : Fin q) : ℝ :=
  (m : ℝ)⁻¹ * ∑ s : Fin m, labelMarginal μ s a

lemma IsLabelLaw.averageLabelMarginal_sum {μ : (Fin m → Fin q) → ℝ}
    (hμ : IsLabelLaw μ) (hm : 0 < m) :
    (∑ a : Fin q, averageLabelMarginal μ a) = 1 := by
  classical
  unfold averageLabelMarginal
  rw [← Finset.mul_sum]
  calc
    (m : ℝ)⁻¹ * ∑ a : Fin q, ∑ s : Fin m, labelMarginal μ s a
        = (m : ℝ)⁻¹ * ∑ s : Fin m, ∑ a : Fin q, labelMarginal μ s a := by
          rw [Finset.sum_comm]
    _ = (m : ℝ)⁻¹ * ∑ s : Fin m, (1 : ℝ) := by
          congr 1
          apply Finset.sum_congr rfl
          intro s _
          exact hμ.marginal_sum s
    _ = 1 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
          field_simp [hm0]

/-- The uniform one-coordinate vector `u`, with entries `1/q`. -/
noncomputable def uniformLabelVector (q : ℕ) : Fin q → ℝ :=
  fun _ => (q : ℝ)⁻¹

lemma sum_uniformLabelVector {q : ℕ} (hq : 0 < q) :
    (∑ a : Fin q, uniformLabelVector q a) = 1 := by
  classical
  simp only [uniformLabelVector]
  simp
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp [hq0]

lemma hasUniformLabelMarginals_iff_uniformLabelVector
    (μ : (Fin m → Fin q) → ℝ) :
    HasUniformLabelMarginals q μ ↔
      ∀ s : Fin m, (fun a : Fin q => labelMarginal μ s a) = uniformLabelVector q := by
  constructor
  · intro h s
    funext a
    simp [h s a, uniformLabelVector]
  · intro h s a
    have := congrFun (h s) a
    simpa [uniformLabelVector] using this

/-- The three-coordinate marginal of a label law. -/
noncomputable def labelMarginal3 (μ : (Fin m → Fin q) → ℝ)
    (s t u : Fin m) (a b c : Fin q) : ℝ :=
  ∑ x : Fin m → Fin q,
    if x s = a ∧ x t = b ∧ x u = c then μ x else 0

lemma IsLabelLaw.marginal3_sum_right {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (s t u : Fin m) (a b : Fin q) :
    (∑ c : Fin q, labelMarginal3 μ s t u a b c) =
      labelMarginal2 μ s t a b := by
  classical
  unfold labelMarginal3 labelMarginal2
  calc
    (∑ c : Fin q, ∑ x : Fin m → Fin q,
        if x s = a ∧ x t = b ∧ x u = c then μ x else 0)
        = ∑ x : Fin m → Fin q, ∑ c : Fin q,
            if x s = a ∧ x t = b ∧ x u = c then μ x else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ x : Fin m → Fin q,
          if x s = a ∧ x t = b then μ x else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x s = a ∧ x t = b
          · rw [if_pos hx]
            rw [Finset.sum_eq_single (x u)]
            · simp [hx]
            · intro c _ hc
              have hne : x u ≠ c := Ne.symm hc
              simp [hx, hne]
            · intro hnot
              exact absurd (Finset.mem_univ (x u)) hnot
          · rw [if_neg hx]
            apply Finset.sum_eq_zero
            intro c _
            have hnot : ¬ (x s = a ∧ x t = b ∧ x u = c) :=
              fun hh => hx ⟨hh.1, hh.2.1⟩
            simp [hnot]

lemma IsLabelLaw.marginal3_sum_total {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (s t u : Fin m) :
    (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
      labelMarginal3 μ s t u a b c) = 1 := by
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q,
        labelMarginal3 μ s t u a b c)
        = ∑ a : Fin q, ∑ b : Fin q, labelMarginal2 μ s t a b := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          exact hμ.marginal3_sum_right s t u a b
    _ = 1 := hμ.marginal2_sum_total s t

lemma labelMarginal3_swap12 (μ : (Fin m → Fin q) → ℝ)
    (s t u : Fin m) (a b c : Fin q) :
    labelMarginal3 μ s t u a b c = labelMarginal3 μ t s u b a c := by
  unfold labelMarginal3
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x s = a ∧ x t = b ∧ x u = c <;>
    simp [h, and_comm, and_left_comm, and_assoc]

lemma labelMarginal3_swap13 (μ : (Fin m → Fin q) → ℝ)
    (s t u : Fin m) (a b c : Fin q) :
    labelMarginal3 μ s t u a b c = labelMarginal3 μ u t s c b a := by
  unfold labelMarginal3
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x s = a ∧ x t = b ∧ x u = c <;>
    simp [h, and_comm, and_left_comm, and_assoc]

lemma labelMarginal3_swap23 (μ : (Fin m → Fin q) → ℝ)
    (s t u : Fin m) (a b c : Fin q) :
    labelMarginal3 μ s t u a b c = labelMarginal3 μ s u t a c b := by
  unfold labelMarginal3
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x s = a ∧ x t = b ∧ x u = c <;>
    simp [h, and_comm, and_left_comm, and_assoc]

lemma IsLabelLaw.marginal3_sum_middle {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (s t u : Fin m) (b : Fin q) :
    (∑ a : Fin q, ∑ c : Fin q,
      labelMarginal3 μ s t u a b c) = labelMarginal μ t b := by
  calc
    (∑ a : Fin q, ∑ c : Fin q, labelMarginal3 μ s t u a b c)
        = ∑ a : Fin q, ∑ c : Fin q,
            labelMarginal3 μ t s u b a c := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro c _
          exact labelMarginal3_swap12 μ s t u a b c
    _ = ∑ a : Fin q, labelMarginal2 μ t s b a := by
          apply Finset.sum_congr rfl
          intro a _
          exact hμ.marginal3_sum_right t s u b a
    _ = labelMarginal μ t b := hμ.marginal2_sum_right t s b

lemma IsLabelLaw.marginal3_sum_left {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (s t u : Fin m) (a : Fin q) :
    (∑ b : Fin q, ∑ c : Fin q,
      labelMarginal3 μ s t u a b c) = labelMarginal μ s a := by
  calc
    (∑ b : Fin q, ∑ c : Fin q, labelMarginal3 μ s t u a b c)
        = ∑ b : Fin q, labelMarginal2 μ s t a b := by
          apply Finset.sum_congr rfl
          intro b _
          exact hμ.marginal3_sum_right s t u a b
    _ = labelMarginal μ s a := hμ.marginal2_sum_right s t a

lemma IsLabelLaw.marginal3_sum_last {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (s t u : Fin m) (c : Fin q) :
    (∑ a : Fin q, ∑ b : Fin q,
      labelMarginal3 μ s t u a b c) = labelMarginal μ u c := by
  calc
    (∑ a : Fin q, ∑ b : Fin q, labelMarginal3 μ s t u a b c)
        = ∑ a : Fin q, ∑ b : Fin q,
            labelMarginal3 μ u t s c b a := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          exact labelMarginal3_swap13 μ s t u a b c
    _ = ∑ b : Fin q, ∑ a : Fin q,
            labelMarginal3 μ u t s c b a := by
          rw [Finset.sum_comm]
    _ = ∑ b : Fin q, labelMarginal2 μ u t c b := by
          apply Finset.sum_congr rfl
          intro b _
          exact hμ.marginal3_sum_right u t s c b
    _ = labelMarginal μ u c := hμ.marginal2_sum_right u t c
lemma IsLabelLaw.labelMarginal3_nonneg {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (s t u : Fin m) (a b c : Fin q) :
    0 ≤ labelMarginal3 μ s t u a b c := by
  classical
  unfold labelMarginal3
  apply Finset.sum_nonneg
  intro x _
  by_cases h : x s = a ∧ x t = b ∧ x u = c <;> simp [h, hμ.1 x]

lemma IsUniformLabelLaw.countingTriple_isCoupling
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsUniformLabelLaw q μ) (hq : 0 < q)
    (s t u : Fin m) :
    IsCoupling (fun a b c : Fin q =>
      (q : ℝ) * labelMarginal3 μ s t u a b c) := by
  classical
  rcases hμ with ⟨hlaw, hunif⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c
    exact mul_nonneg (Nat.cast_nonneg q) (hlaw.labelMarginal3_nonneg s t u a b c)
  · intro a
    have hmarg : (∑ b : Fin q, ∑ c : Fin q, labelMarginal3 μ s t u a b c)
        = labelMarginal μ s a := by
      calc
        (∑ b : Fin q, ∑ c : Fin q, labelMarginal3 μ s t u a b c)
            = ∑ b : Fin q, labelMarginal2 μ s t a b := by
              apply Finset.sum_congr rfl
              intro b _
              exact hlaw.marginal3_sum_right s t u a b
        _ = labelMarginal μ s a := hlaw.marginal2_sum_right s t a
    rw [show (∑ b : Fin q, ∑ c : Fin q,
          (q : ℝ) * labelMarginal3 μ s t u a b c)
        = (q : ℝ) * (∑ b : Fin q, ∑ c : Fin q,
            labelMarginal3 μ s t u a b c) by
          simp_rw [Finset.mul_sum]]
    rw [hmarg, hunif s a]
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp [hq0]
  · intro b
    have hmarg : (∑ a : Fin q, ∑ c : Fin q, labelMarginal3 μ s t u a b c)
        = labelMarginal μ t b := by
      calc
        (∑ a : Fin q, ∑ c : Fin q, labelMarginal3 μ s t u a b c)
            = ∑ a : Fin q, ∑ c : Fin q,
                labelMarginal3 μ t s u b a c := by
              apply Finset.sum_congr rfl
              intro a _
              apply Finset.sum_congr rfl
              intro c _
              exact labelMarginal3_swap12 μ s t u a b c
        _ = ∑ a : Fin q, labelMarginal2 μ t s b a := by
              apply Finset.sum_congr rfl
              intro a _
              exact hlaw.marginal3_sum_right t s u b a
        _ = labelMarginal μ t b := hlaw.marginal2_sum_right t s b
    rw [show (∑ a : Fin q, ∑ c : Fin q,
          (q : ℝ) * labelMarginal3 μ s t u a b c)
        = (q : ℝ) * (∑ a : Fin q, ∑ c : Fin q,
            labelMarginal3 μ s t u a b c) by
          simp_rw [Finset.mul_sum]]
    rw [hmarg, hunif t b]
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp [hq0]
  · intro c
    have hmarg : (∑ a : Fin q, ∑ b : Fin q, labelMarginal3 μ s t u a b c)
        = labelMarginal μ u c := by
      calc
        (∑ a : Fin q, ∑ b : Fin q, labelMarginal3 μ s t u a b c)
            = ∑ a : Fin q, ∑ b : Fin q,
                labelMarginal3 μ u t s c b a := by
              apply Finset.sum_congr rfl
              intro a _
              apply Finset.sum_congr rfl
              intro b _
              exact labelMarginal3_swap13 μ s t u a b c
        _ = ∑ b : Fin q, ∑ a : Fin q,
                labelMarginal3 μ u t s c b a := by
              rw [Finset.sum_comm]
        _ = ∑ b : Fin q, labelMarginal2 μ u t c b := by
              apply Finset.sum_congr rfl
              intro b _
              exact hlaw.marginal3_sum_right u t s c b
        _ = labelMarginal μ u c := hlaw.marginal2_sum_right u t c
    rw [show (∑ a : Fin q, ∑ b : Fin q,
          (q : ℝ) * labelMarginal3 μ s t u a b c)
        = (q : ℝ) * (∑ a : Fin q, ∑ b : Fin q,
            labelMarginal3 μ s t u a b c) by
          simp_rw [Finset.mul_sum]]
    rw [hmarg, hunif u c]
    have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp [hq0]

/-- Conditional use of window rigidity for a sequence of uniform label laws:
the counting-normalised three-coordinate marginals at any three positions are
eventually close to a good matching array. -/
theorem windowRigidity_apply_labelMarginal3
    (hW : WindowRigidityStatement)
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n))
    (hqbound : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ qseq n)
    (m : ℕ) (μseq : (n : ℕ) → (Fin m → Fin (qseq n)) → ℝ)
    (hμ : ∀ n, IsUniformLabelLaw (qseq n) (μseq n))
    (s t u : Fin m)
    (hF : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowFunctional (fourTuple
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)) - 3| < ε)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowT (fourTuple
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c))| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∃ p r : Equiv.Perm (Fin (qseq n)),
        GoodMatchingLaw p r ∧
          l1Dist (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)
            (paperMatchingArray p r) < ε := by
  classical
  have hqpos : ∀ n, 0 < qseq n := by
    intro n
    rcases hqodd n with ⟨k, hk⟩
    omega
  let Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ :=
    fun n a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c
  have hC : ∀ n, IsCoupling (Cseq n) := by
    intro n
    exact (hμ n).countingTriple_isCoupling (hqpos n) s t u
  exact windowRigidity_of_windowFunctional hW qseq hqodd hqbound Cseq hC hF hT

/-- Squared Euclidean norm of a vector indexed by the labels. -/
noncomputable def labelVectorL2Sq (v : Fin q → ℝ) : ℝ :=
  ∑ a : Fin q, (v a) ^ 2

noncomputable def labelVectorL2DistSq (v w : Fin q → ℝ) : ℝ :=
  ∑ a : Fin q, (v a - w a) ^ 2

lemma labelVectorL2Sq_nonneg (v : Fin q → ℝ) : 0 ≤ labelVectorL2Sq v := by
  unfold labelVectorL2Sq
  exact Finset.sum_nonneg (fun a _ => sq_nonneg (v a))

lemma labelVectorL2DistSq_nonneg (v w : Fin q → ℝ) : 0 ≤ labelVectorL2DistSq v w := by
  unfold labelVectorL2DistSq
  exact Finset.sum_nonneg (fun a _ => sq_nonneg (v a - w a))

lemma labelVectorL2Sq_uniformLabelVector {q : ℕ} (hq : 0 < q) :
    labelVectorL2Sq (uniformLabelVector q) = (q : ℝ)⁻¹ := by
  classical
  unfold labelVectorL2Sq uniformLabelVector
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  field_simp [hq0]

/-- Squared distance of the marginal at coordinate `s` from the uniform vector. -/
noncomputable def coordinateMarginalDeviationSq
    (μ : (Fin m → Fin q) → ℝ) (s : Fin m) : ℝ :=
  labelVectorL2DistSq (fun a : Fin q => labelMarginal μ s a) (uniformLabelVector q)

lemma HasUniformLabelMarginals.coordinateMarginalDeviationSq_eq_zero
    {μ : (Fin m → Fin q) → ℝ} (h : HasUniformLabelMarginals q μ)
    (s : Fin m) :
    coordinateMarginalDeviationSq μ s = 0 := by
  unfold coordinateMarginalDeviationSq labelVectorL2DistSq uniformLabelVector
  apply Finset.sum_eq_zero
  intro a _
  change (labelMarginal μ s a - (q : ℝ)⁻¹) ^ 2 = 0
  rw [h s a]
  ring

/-- The total squared deviation `X₀ = ∑_s ‖ρ_s - v‖²` from a reference vector `v`
on the label alphabet. -/
noncomputable def labelMarginalX0 (μ : (Fin m → Fin q) → ℝ)
    (v : Fin q → ℝ) : ℝ :=
  ∑ s : Fin m,
    labelVectorL2DistSq (fun a : Fin q => labelMarginal μ s a) v

lemma labelMarginalX0_nonneg (μ : (Fin m → Fin q) → ℝ) (v : Fin q → ℝ) :
    0 ≤ labelMarginalX0 μ v := by
  unfold labelMarginalX0
  exact Finset.sum_nonneg (fun s _ => labelVectorL2DistSq_nonneg _ _)

/-- Coordinate marginal centered at the average marginal `w`. -/
noncomputable def averageCenteredMarginal (μ : (Fin m → Fin q) → ℝ)
    (s : Fin m) (a : Fin q) : ℝ :=
  labelMarginal μ s a - averageLabelMarginal μ a

lemma IsLabelLaw.averageCenteredMarginal_sum {μ : (Fin m → Fin q) → ℝ}
    (hμ : IsLabelLaw μ) (hm : 0 < m) (s : Fin m) :
    (∑ a : Fin q, averageCenteredMarginal μ s a) = 0 := by
  unfold averageCenteredMarginal
  rw [Finset.sum_sub_distrib]
  rw [hμ.marginal_sum s, hμ.averageLabelMarginal_sum hm]
  ring

/-- Signed marginal deviation summed over a label group `E`, the basic
quantity `Z_s` of Section 7.2. -/
noncomputable def labelMarginalGroupDeviation (μ : (Fin m → Fin q) → ℝ)
    (v : Fin q → ℝ) (s : Fin m) (E : Finset (Fin q)) : ℝ :=
  ∑ a ∈ E, (labelMarginal μ s a - v a)

lemma IsLabelLaw.sum_labelMarginalGroupDeviation_eq_zero
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (v : Fin q → ℝ) (E : Finset (Fin q))
    (hv : (∑ a ∈ E, v a) = ∑ a ∈ E, averageLabelMarginal μ a) :
    (∑ s : Fin m, labelMarginalGroupDeviation μ v s E) = 0 := by
  classical
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsum_s : ∀ a : Fin q,
      (∑ s : Fin m, labelMarginal μ s a) =
        (m : ℝ) * averageLabelMarginal μ a := by
    intro a
    unfold averageLabelMarginal
    field_simp [hm0]
  calc
    (∑ s : Fin m, labelMarginalGroupDeviation μ v s E)
        = ∑ s : Fin m, ((∑ a ∈ E, labelMarginal μ s a) - ∑ a ∈ E, v a) := by
          apply Finset.sum_congr rfl
          intro s _
          unfold labelMarginalGroupDeviation
          rw [Finset.sum_sub_distrib]
    _ = (∑ s : Fin m, ∑ a ∈ E, labelMarginal μ s a)
          - ∑ s : Fin m, ∑ a ∈ E, v a := by
          rw [Finset.sum_sub_distrib]
    _ = (∑ a ∈ E, ∑ s : Fin m, labelMarginal μ s a)
          - ∑ s : Fin m, ∑ a ∈ E, v a := by
          congr 1
          exact Finset.sum_comm
    _ = (∑ a ∈ E, (m : ℝ) * averageLabelMarginal μ a)
          - (m : ℝ) * ∑ a ∈ E, v a := by
          congr 1
          · apply Finset.sum_congr rfl
            intro a _
            exact hsum_s a
          · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    _ = (m : ℝ) * ∑ a ∈ E, averageLabelMarginal μ a
          - (m : ℝ) * ∑ a ∈ E, v a := by
          simp_rw [Finset.mul_sum]
    _ = 0 := by rw [hv]; ring

/-- The vector `v` which is constant on a label group `E` and on its
complement, with the same total mass as `w` on each group. -/
noncomputable def groupAverageVector (w : Fin q → ℝ) (E : Finset (Fin q)) :
    Fin q → ℝ := by
  classical
  exact fun a =>
    if a ∈ E then (∑ z ∈ E, w z) / (E.card : ℝ)
    else (∑ z ∈ Finset.univ \ E, w z) / ((Finset.univ \ E).card : ℝ)

lemma groupAverageVector_eq_of_mem {w : Fin q → ℝ} {E : Finset (Fin q)}
    {a : Fin q} (ha : a ∈ E) :
    groupAverageVector w E a = (∑ z ∈ E, w z) / (E.card : ℝ) := by
  classical
  unfold groupAverageVector
  simp [ha]

lemma groupAverageVector_eq_of_not_mem {w : Fin q → ℝ} {E : Finset (Fin q)}
    {a : Fin q} (ha : a ∉ E) :
    groupAverageVector w E a =
      (∑ z ∈ Finset.univ \ E, w z) / ((Finset.univ \ E).card : ℝ) := by
  classical
  unfold groupAverageVector
  simp [ha]

lemma sum_groupAverageVector_eq_of_nonempty {w : Fin q → ℝ} {E : Finset (Fin q)}
    (hE : E.Nonempty) :
    (∑ a ∈ E, groupAverageVector w E a) = ∑ a ∈ E, w a := by
  classical
  have hEpos : 0 < E.card := Finset.card_pos.mpr hE
  have hc : (E.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hEpos)
  calc
    (∑ a ∈ E, groupAverageVector w E a)
        = ∑ a ∈ E, (∑ z ∈ E, w z) / (E.card : ℝ) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact groupAverageVector_eq_of_mem ha
    _ = (E.card : ℝ) * ((∑ z ∈ E, w z) / (E.card : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ z ∈ E, w z := by
          field_simp [hc]

lemma sum_groupAverageVector_compl_eq_of_nonempty {w : Fin q → ℝ}
    {E : Finset (Fin q)} (hEc : (Finset.univ \ E).Nonempty) :
    (∑ a ∈ Finset.univ \ E, groupAverageVector w E a)
      = ∑ a ∈ Finset.univ \ E, w a := by
  classical
  have hcpos : 0 < (Finset.univ \ E).card := Finset.card_pos.mpr hEc
  have hc : ((Finset.univ \ E).card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcpos)
  calc
    (∑ a ∈ Finset.univ \ E, groupAverageVector w E a)
        = ∑ a ∈ Finset.univ \ E,
            (∑ z ∈ Finset.univ \ E, w z) / ((Finset.univ \ E).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro a ha
          exact groupAverageVector_eq_of_not_mem (by simpa using ha)
    _ = ((Finset.univ \ E).card : ℝ)
          * ((∑ z ∈ Finset.univ \ E, w z) / ((Finset.univ \ E).card : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ z ∈ Finset.univ \ E, w z := by
          field_simp [hc]

lemma sum_groupAverageVector_eq_one {w : Fin q → ℝ} {E : Finset (Fin q)}
    (hw : (∑ a : Fin q, w a) = 1) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    (∑ a : Fin q, groupAverageVector w E a) = 1 := by
  calc
    (∑ a : Fin q, groupAverageVector w E a)
        = (∑ a ∈ E, groupAverageVector w E a)
            + ∑ a ∈ Finset.univ \ E, groupAverageVector w E a :=
          (Finset.sum_add_sum_compl E (fun a => groupAverageVector w E a)).symm
    _ = (∑ a ∈ E, w a) + ∑ a ∈ Finset.univ \ E, w a := by
          rw [sum_groupAverageVector_eq_of_nonempty hE,
            sum_groupAverageVector_compl_eq_of_nonempty hEc]
    _ = ∑ a : Fin q, w a :=
          Finset.sum_add_sum_compl E w
    _ = 1 := hw

/-- The push-forward of a label vector `w` to the constant row `(z,…,z)`:
`ν` in Section 7.2. -/
noncomputable def constantRowLaw (w : Fin q → ℝ) : (Fin m → Fin q) → ℝ :=
  fun x => ∑ a : Fin q,
    if (∀ s : Fin m, x s = a) then w a else 0

lemma constantRowLaw_nonneg {w : Fin q → ℝ} (hw0 : ∀ a, 0 ≤ w a)
    (x : Fin m → Fin q) : 0 ≤ constantRowLaw w x := by
  classical
  unfold constantRowLaw
  apply Finset.sum_nonneg
  intro a _
  by_cases h : ∀ s : Fin m, x s = a <;> simp [h, hw0 a]

lemma sum_constantRowLaw {w : Fin q → ℝ} :
    (∑ x : Fin m → Fin q, constantRowLaw w x) = ∑ a : Fin q, w a := by
  classical
  unfold constantRowLaw
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (fun _ : Fin m => a)]
  · simp
  · intro x _ hx
    have hnot : ¬ (∀ s : Fin m, x s = a) := by
      intro h
      apply hx
      funext s
      exact h s
    simp [hnot]
  · intro hnot
    exact absurd (Finset.mem_univ (fun _ : Fin m => a)) hnot

lemma isLabelLaw_constantRowLaw {w : Fin q → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : (∑ a : Fin q, w a) = 1) :
    IsLabelLaw (constantRowLaw (m := m) w) := by
  refine ⟨?_, ?_⟩
  · intro x
    exact constantRowLaw_nonneg hw0 x
  · rw [sum_constantRowLaw]
    exact hw1

lemma IsLabelLaw.sum_groupDeviation_groupAverageVector_eq_zero
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty) :
    (∑ s : Fin m,
      labelMarginalGroupDeviation μ
        (groupAverageVector (averageLabelMarginal μ) E) s E) = 0 := by
  apply hμ.sum_labelMarginalGroupDeviation_eq_zero hm
  exact sum_groupAverageVector_eq_of_nonempty (w := averageLabelMarginal μ) hE

/-- `X₀ = ∑_s ‖ρ_s - v‖₂²` for the group-average vector `v` built from `w`. -/
noncomputable def paperX0 (μ : (Fin m → Fin q) → ℝ)
    (E : Finset (Fin q)) : ℝ :=
  labelMarginalX0 μ (groupAverageVector (averageLabelMarginal μ) E)

lemma paperX0_nonneg (μ : (Fin m → Fin q) → ℝ) (E : Finset (Fin q)) :
    0 ≤ paperX0 μ E := labelMarginalX0_nonneg μ _

lemma labelMarginalX0_eq_zero_iff (μ : (Fin m → Fin q) → ℝ)
    (v : Fin q → ℝ) :
    labelMarginalX0 μ v = 0 ↔
      ∀ (s : Fin m) (a : Fin q), labelMarginal μ s a = v a := by
  classical
  constructor
  · intro h s a
    unfold labelMarginalX0 labelVectorL2DistSq at h
    have hinner : (∑ b : Fin q, (labelMarginal μ s b - v b) ^ 2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun t _ => Finset.sum_nonneg (fun b _ => sq_nonneg
          (labelMarginal μ t b - v b)))).mp h s (Finset.mem_univ s)
    have ha : (labelMarginal μ s a - v a) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun b _ => sq_nonneg (labelMarginal μ s b - v b))).mp hinner a
        (Finset.mem_univ a)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ha)
  · intro h
    unfold labelMarginalX0 labelVectorL2DistSq
    apply Finset.sum_eq_zero
    intro s _
    apply Finset.sum_eq_zero
    intro a _
    simp [h s a]

lemma paperX0_eq_zero_iff (μ : (Fin m → Fin q) → ℝ) (E : Finset (Fin q)) :
    paperX0 μ E = 0 ↔
      ∀ (s : Fin m) (a : Fin q),
        labelMarginal μ s a =
          groupAverageVector (averageLabelMarginal μ) E a := by
  unfold paperX0
  exact labelMarginalX0_eq_zero_iff μ _

/-- The gap `β=b-a` between the two values of the group-average vector. -/
noncomputable def groupAverageGap (w : Fin q → ℝ) (E : Finset (Fin q)) : ℝ :=
  (∑ z ∈ E, w z) / (E.card : ℝ)
    - (∑ z ∈ Finset.univ \ E, w z) / ((Finset.univ \ E).card : ℝ)

lemma groupAverageVector_sub_of_mem_of_not_mem {w : Fin q → ℝ}
    {E : Finset (Fin q)} {a b : Fin q} (ha : a ∈ E) (hb : b ∉ E) :
    groupAverageVector w E a - groupAverageVector w E b = groupAverageGap w E := by
  classical
  rw [groupAverageVector_eq_of_mem ha, groupAverageVector_eq_of_not_mem hb]
  rfl

lemma IsLabelLaw.labelMarginal_nonneg {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (s : Fin m) (a : Fin q) : 0 ≤ labelMarginal μ s a := by
  classical
  unfold labelMarginal
  apply Finset.sum_nonneg
  intro x _
  by_cases hx : x s = a <;> simp [hx, hμ.1 x]

lemma IsLabelLaw.averageLabelMarginal_nonneg {μ : (Fin m → Fin q) → ℝ}
    (hμ : IsLabelLaw μ) (a : Fin q) : 0 ≤ averageLabelMarginal μ a := by
  unfold averageLabelMarginal
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun s _ => hμ.labelMarginal_nonneg s a)

lemma groupAverageVector_nonneg {w : Fin q → ℝ} (hw : ∀ a, 0 ≤ w a)
    (E : Finset (Fin q)) : ∀ a, 0 ≤ groupAverageVector w E a := by
  classical
  intro a
  unfold groupAverageVector
  split_ifs
  · apply div_nonneg
    · exact Finset.sum_nonneg (fun z _ => hw z)
    · positivity
  · apply div_nonneg
    · exact Finset.sum_nonneg (fun z _ => hw z)
    · positivity

lemma IsLabelLaw.constantRowLaw_averageLabelMarginal
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m) :
    IsLabelLaw (constantRowLaw (m := m) (averageLabelMarginal μ)) := by
  exact isLabelLaw_constantRowLaw (w := averageLabelMarginal μ) (m := m)
    hμ.averageLabelMarginal_nonneg (hμ.averageLabelMarginal_sum hm)

lemma IsLabelLaw.constantRowLaw_groupAverage
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    IsLabelLaw (constantRowLaw (m := m)
      (groupAverageVector (averageLabelMarginal μ) E)) := by
  exact isLabelLaw_constantRowLaw (w := groupAverageVector (averageLabelMarginal μ) E) (m := m)
    (groupAverageVector_nonneg hμ.averageLabelMarginal_nonneg E)
    (sum_groupAverageVector_eq_one
      (hμ.averageLabelMarginal_sum hm) hE hEc)

lemma constantRowLaw_apply_of_constant {w : Fin q → ℝ} {x : Fin m → Fin q}
    {a : Fin q} (hm : 0 < m) (hx : ∀ s : Fin m, x s = a) :
    constantRowLaw w x = w a := by
  classical
  unfold constantRowLaw
  rw [Finset.sum_eq_single a]
  · simp [hx]
  · intro b _ hb
    have hnot : ¬ (∀ s : Fin m, x s = b) := by
      intro hb' 
      let s0 : Fin m := ⟨0, hm⟩
      have h0 := hb' s0
      have h1 := hx s0
      exact hb (h1.symm.trans h0).symm
    simp [hnot]
  · intro hnot
    exact absurd (Finset.mem_univ a) hnot

lemma constantRowLaw_apply_of_not_constant {w : Fin q → ℝ} {x : Fin m → Fin q}
    (hx : ¬ LabelRowIsConstant x) :
    constantRowLaw w x = 0 := by
  classical
  unfold constantRowLaw
  apply Finset.sum_eq_zero
  intro a _
  have hnot : ¬ (∀ s : Fin m, x s = a) := by
    intro h
    exact hx ⟨a, h⟩
  simp [hnot]

lemma nonconstantRowMass_constantRowLaw (hm : 0 < m) (w : Fin q → ℝ) :
    nonconstantRowMass (constantRowLaw (m := m) w) = 0 := by
  classical
  unfold nonconstantRowMass
  apply Finset.sum_eq_zero
  intro x _
  by_cases hx : LabelRowIsConstant x
  · simp [hx]
  · simp [hx, constantRowLaw_apply_of_not_constant hx]

lemma labelMarginal_constantRowLaw (hm : 0 < m) (w : Fin q → ℝ)
    (s : Fin m) (a : Fin q) :
    labelMarginal (constantRowLaw (m := m) w) s a = w a := by
  classical
  unfold labelMarginal
  let c : Fin m → Fin q := fun _ => a
  rw [Finset.sum_eq_single c]
  · simp [c]
    unfold constantRowLaw
    rw [Finset.sum_eq_single a]
    · simp [c]
    · intro b _ hb
      have hnot : ¬ (∀ s' : Fin m, c s' = b) := by
        intro h
        exact hb (h s).symm
      simp [hnot]
      intro h
      exact absurd h hnot
    · intro hnot
      exact absurd (Finset.mem_univ a) hnot
  · intro x _ hx
    by_cases hxs : x s = a
    · have hnotc : ¬ LabelRowIsConstant x := by
        intro hrow
        rcases hrow with ⟨b, hb⟩
        apply hx
        funext t
        have hsa := hb s
        exact (hb t).trans (hsa.symm.trans hxs)
      have hzero := constantRowLaw_apply_of_not_constant (w := w) hnotc
      unfold constantRowLaw at hzero ⊢
      rw [if_pos hxs]
      exact hzero
    · simp [hxs]
  · intro hnot
    exact absurd (Finset.mem_univ c) hnot

lemma labelMarginal_constantRowLaw_groupAverage (hm : 0 < m)
    (μ : (Fin m → Fin q) → ℝ) (E : Finset (Fin q))
    (s : Fin m) (a : Fin q) :
    labelMarginal
      (constantRowLaw (m := m)
        (groupAverageVector (averageLabelMarginal μ) E)) s a
      = groupAverageVector (averageLabelMarginal μ) E a := by
  exact labelMarginal_constantRowLaw hm _ s a

/-- The deviation vector `d_s = ρ_s - v` in Section 7.2. -/
noncomputable def labelMarginalDeviationVector
    (μ : (Fin m → Fin q) → ℝ) (v : Fin q → ℝ) (s : Fin m) :
    Fin q → ℝ :=
  fun a => labelMarginal μ s a - v a

lemma labelMarginalX0_eq_sum_vectorSq (μ : (Fin m → Fin q) → ℝ)
    (v : Fin q → ℝ) :
    labelMarginalX0 μ v =
      ∑ s : Fin m, labelVectorL2Sq (labelMarginalDeviationVector μ v s) := by
  rfl

lemma HasUniformLabelMarginals.averageLabelMarginal_eq_uniform
    {μ : (Fin m → Fin q) → ℝ} (h : HasUniformLabelMarginals q μ) (hm : 0 < m)
    (a : Fin q) :
    averageLabelMarginal μ a = uniformLabelVector q a := by
  unfold averageLabelMarginal uniformLabelVector
  have hμ1 : (∑ s : Fin m, labelMarginal μ s a) = (m : ℝ) * (q : ℝ)⁻¹ := by
    calc
      (∑ s : Fin m, labelMarginal μ s a) = ∑ s : Fin m, (q : ℝ)⁻¹ := by
        apply Finset.sum_congr rfl
        intro s _
        simpa [one_div] using h s a
      _ = (m : ℝ) * (q : ℝ)⁻¹ := by simp
  rw [hμ1]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hm0]

lemma groupAverageVector_uniformLabelVector {q : ℕ} (hq : 0 < q)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    groupAverageVector (uniformLabelVector q) E = uniformLabelVector q := by
  classical
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hEcpos : 0 < (Finset.univ \ E).card := Finset.card_pos.mpr hEc
  have hEc0 : ((Finset.univ \ E).card : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hEcpos)
  have hEpos : 0 < E.card := Finset.card_pos.mpr hE
  have hE0 : (E.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hEpos)
  funext a
  unfold groupAverageVector uniformLabelVector
  split_ifs
  · congr 1
    simp only [Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    field_simp [hE0, hq0]
  · congr 1
    simp only [Finset.sum_const, nsmul_eq_mul]
    field_simp [hEc0, hq0]

lemma HasUniformLabelMarginals.paperX0_eq_zero {μ : (Fin m → Fin q) → ℝ}
    (h : HasUniformLabelMarginals q μ) (hm : 0 < m) (hq : 0 < q)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    paperX0 μ E = 0 := by
  rw [paperX0_eq_zero_iff]
  have havg : averageLabelMarginal μ = uniformLabelVector q := by
    funext a
    exact h.averageLabelMarginal_eq_uniform hm a
  have hv : groupAverageVector (averageLabelMarginal μ) E = uniformLabelVector q := by
    rw [havg]
    exact groupAverageVector_uniformLabelVector hq E hE hEc
  intro s a
  rw [hv]
  simpa [uniformLabelVector, one_div] using h s a

lemma groupAverageGap_uniformLabelVector {q : ℕ} (hq : 0 < q)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    groupAverageGap (uniformLabelVector q) E = 0 := by
  classical
  have hEne := hE
  have hEcne := hEc
  obtain ⟨a, ha⟩ := hE
  obtain ⟨b, hb⟩ := hEc
  have hbE : b ∉ E := by
    simpa using hb
  have hv := groupAverageVector_uniformLabelVector (q := q) hq E hEne hEcne
  have hsub := groupAverageVector_sub_of_mem_of_not_mem
    (w := uniformLabelVector q) (E := E) (a := a) (b := b) ha hbE
  rw [hv] at hsub
  simpa [uniformLabelVector] using hsub.symm

noncomputable def labelInner (u v : Fin q → ℝ) : ℝ :=
  ∑ a : Fin q, u a * v a

lemma labelInner_comm (u v : Fin q → ℝ) : labelInner u v = labelInner v u := by
  unfold labelInner
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma labelVectorL2Sq_eq_labelInner (v : Fin q → ℝ) :
    labelVectorL2Sq v = labelInner v v := by
  unfold labelVectorL2Sq labelInner
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma labelInner_sub_left (u v w : Fin q → ℝ) :
    labelInner (u - v) w = labelInner u w - labelInner v w := by
  unfold labelInner
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma labelInner_sub_right (u v w : Fin q → ℝ) :
    labelInner u (v - w) = labelInner u v - labelInner u w := by
  unfold labelInner
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma labelInner_add_left (u v w : Fin q → ℝ) :
    labelInner (u + v) w = labelInner u w + labelInner v w := by
  unfold labelInner
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma labelInner_add_right (u v w : Fin q → ℝ) :
    labelInner u (v + w) = labelInner u v + labelInner u w := by
  unfold labelInner
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma sum_inner_deviation_sub_uniform_eq_zero
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    (∑ s : Fin m,
      labelInner
        (labelMarginalDeviationVector μ
          (groupAverageVector (averageLabelMarginal μ) E) s)
        (fun a => groupAverageVector (averageLabelMarginal μ) E a
          - uniformLabelVector q a)) = 0 := by
  classical
  let w : Fin q → ℝ := averageLabelMarginal μ
  let v : Fin q → ℝ := groupAverageVector w E
  let u : Fin q → ℝ := uniformLabelVector q
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hsum_s : ∀ a : Fin q,
      (∑ s : Fin m, labelMarginal μ s a) = (m : ℝ) * w a := by
    intro a
    dsimp [w]
    unfold averageLabelMarginal
    field_simp [hm0]
  have hzeroE : (∑ a ∈ E, (w a - v a)) = 0 := by
    have hvE := sum_groupAverageVector_eq_of_nonempty (w := w) hE
    have hsub : (∑ a ∈ E, w a) - ∑ a ∈ E, v a = 0 := by linarith
    rw [← Finset.sum_sub_distrib] at hsub
    exact hsub
  have hzeroEc : (∑ a ∈ Finset.univ \ E, (w a - v a)) = 0 := by
    have hvE := sum_groupAverageVector_compl_eq_of_nonempty (w := w) hEc
    have hsub : (∑ a ∈ Finset.univ \ E, w a)
        - ∑ a ∈ Finset.univ \ E, v a = 0 := by linarith
    rw [← Finset.sum_sub_distrib] at hsub
    exact hsub
  have hzero : (∑ a : Fin q, (w a - v a) * (v a - u a)) = 0 := by
    rw [← Finset.sum_add_sum_compl E
      (fun a : Fin q => (w a - v a) * (v a - u a))]
    have hE0 : (∑ a ∈ E, (w a - v a) * (v a - u a)) = 0 := by
      obtain ⟨a0, ha0⟩ := hE
      have hconst : ∀ a ∈ E, v a - u a = v a0 - u a0 := by
        intro a ha
        have hva : v a = v a0 := by
          change groupAverageVector w E a = groupAverageVector w E a0
          rw [groupAverageVector_eq_of_mem (w := w) ha,
            groupAverageVector_eq_of_mem (w := w) ha0]
        have hua : u a = u a0 := rfl
        rw [hva, hua]
      calc
        (∑ a ∈ E, (w a - v a) * (v a - u a))
            = ∑ a ∈ E, (w a - v a) * (v a0 - u a0) := by
              apply Finset.sum_congr rfl
              intro a ha
              rw [hconst a ha]
        _ = (∑ a ∈ E, (w a - v a)) * (v a0 - u a0) := by
              rw [Finset.sum_mul]
        _ = 0 := by rw [hzeroE]; ring
    have hEc0 : (∑ a ∈ Finset.univ \ E, (w a - v a) * (v a - u a)) = 0 := by
      obtain ⟨b0, hb0⟩ := hEc
      have hb0not : b0 ∉ E := by simpa using hb0
      have hconst : ∀ a ∈ Finset.univ \ E, v a - u a = v b0 - u b0 := by
        intro a ha
        have han : a ∉ E := by simpa using ha
        have hva : v a = v b0 := by
          change groupAverageVector w E a = groupAverageVector w E b0
          rw [groupAverageVector_eq_of_not_mem (w := w) han,
            groupAverageVector_eq_of_not_mem (w := w) hb0not]
        have hua : u a = u b0 := rfl
        rw [hva, hua]
      calc
        (∑ a ∈ Finset.univ \ E, (w a - v a) * (v a - u a))
            = ∑ a ∈ Finset.univ \ E, (w a - v a) * (v b0 - u b0) := by
              apply Finset.sum_congr rfl
              intro a ha
              rw [hconst a ha]
        _ = (∑ a ∈ Finset.univ \ E, (w a - v a)) * (v b0 - u b0) := by
              rw [Finset.sum_mul]
        _ = 0 := by rw [hzeroEc]; ring
    rw [hE0, zero_add]
    exact hEc0
  calc
    (∑ s : Fin m,
      labelInner
        (labelMarginalDeviationVector μ
          (groupAverageVector (averageLabelMarginal μ) E) s)
        (fun a => groupAverageVector (averageLabelMarginal μ) E a
          - uniformLabelVector q a))
        = ∑ s : Fin m, ∑ a : Fin q,
            (labelMarginal μ s a - v a) * (v a - u a) := by
          apply Finset.sum_congr rfl
          intro s _
          rfl
    _ = ∑ a : Fin q, ∑ s : Fin m,
            (labelMarginal μ s a - v a) * (v a - u a) := Finset.sum_comm
    _ = ∑ a : Fin q,
          ((∑ s : Fin m, labelMarginal μ s a) - (m : ℝ) * v a)
            * (v a - u a) := by
          apply Finset.sum_congr rfl
          intro a _
          have hcalc : (∑ s : Fin m,
                (labelMarginal μ s a - v a) * (v a - u a))
              = (∑ s : Fin m, (labelMarginal μ s a - v a))
                * (v a - u a) := by
            rw [Finset.sum_mul]
          rw [hcalc, Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
    _ = ∑ a : Fin q, (w a - v a) * (v a - u a) * (m : ℝ) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [hsum_s a]
          dsimp [w]
          ring
    _ = (m : ℝ) * ∑ a : Fin q, (w a - v a) * (v a - u a) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          ring
    _ = 0 := by rw [hzero, mul_zero]

noncomputable def labelRelabel (μ : (Fin m → Fin q) → ℝ)
    (σ : Equiv.Perm (Fin q)) : (Fin m → Fin q) → ℝ :=
  fun x => μ (fun s => σ.symm (x s))

noncomputable abbrev labelRelabelEquiv (σ : Equiv.Perm (Fin q)) :
    (Fin m → Fin q) ≃ (Fin m → Fin q) where
  toFun x := fun s => σ.symm (x s)
  invFun y := fun s => σ (y s)
  left_inv x := by
    funext s
    simp
  right_inv y := by
    funext s
    simp

lemma labelRelabel_apply (μ : (Fin m → Fin q) → ℝ) (σ : Equiv.Perm (Fin q))
    (x : Fin m → Fin q) :
    labelRelabel μ σ x = μ (labelRelabelEquiv σ x) := rfl

lemma isLabelLaw_labelRelabel {μ : (Fin m → Fin q) → ℝ}
    (hμ : IsLabelLaw μ) (σ : Equiv.Perm (Fin q)) :
    IsLabelLaw (labelRelabel μ σ) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x
    exact hμ.1 _
  · unfold labelRelabel
    exact Equiv.sum_comp (labelRelabelEquiv σ) μ |>.trans hμ.2

lemma labelMarginal_labelRelabel (μ : (Fin m → Fin q) → ℝ)
    (σ : Equiv.Perm (Fin q)) (s : Fin m) (a : Fin q) :
    labelMarginal (labelRelabel μ σ) s a =
      labelMarginal μ s (σ.symm a) := by
  classical
  unfold labelMarginal
  calc
    (∑ x : Fin m → Fin q,
        if x s = a then μ (fun t => σ.symm (x t)) else 0)
        = ∑ x : Fin m → Fin q,
            if (labelRelabelEquiv σ x) s = σ.symm a
              then μ (labelRelabelEquiv σ x) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x s = a
          · have hx' : σ.symm (x s) = σ.symm a := by rw [hx]
            simp [labelRelabelEquiv, hx, hx']
          · have hx' : σ.symm (x s) ≠ σ.symm a := by
              intro hh
              exact hx (σ.symm.injective hh)
            simp [labelRelabelEquiv, hx, hx']
    _ = ∑ y : Fin m → Fin q,
            if y s = σ.symm a then μ y else 0 := by
          exact Equiv.sum_comp (labelRelabelEquiv σ)
            (fun y : Fin m → Fin q => if y s = σ.symm a then μ y else 0)

lemma labelRelabel_id (μ : (Fin m → Fin q) → ℝ) :
    labelRelabel μ 1 = μ := by
  funext x
  unfold labelRelabel
  have h1 : (1 : Equiv.Perm (Fin q)).symm = 1 := by
    rw [← Equiv.Perm.inv_def]
    exact inv_one
  rw [h1]
  rfl

lemma labelRelabel_comp (μ : (Fin m → Fin q) → ℝ)
    (σ τ : Equiv.Perm (Fin q)) :
    labelRelabel (labelRelabel μ σ) τ = labelRelabel μ (τ * σ) := by
  funext x
  unfold labelRelabel
  have h1 : (τ * σ).symm = σ.symm * τ.symm := by
    simpa only [Equiv.Perm.inv_def] using (mul_inv_rev τ σ)
  rw [h1]
  simp [Equiv.Perm.mul_apply]

noncomputable def permuteLabelVector (σ : Equiv.Perm (Fin q))
    (v : Fin q → ℝ) : Fin q → ℝ :=
  fun a => v (σ.symm a)

lemma labelMarginalDeviationVector_labelRelabel
    (μ : (Fin m → Fin q) → ℝ) (σ : Equiv.Perm (Fin q))
    (v : Fin q → ℝ) (s : Fin m) :
    labelMarginalDeviationVector (labelRelabel μ σ)
        (permuteLabelVector σ v) s
      = permuteLabelVector σ (labelMarginalDeviationVector μ v s) := by
  funext a
  simp [labelMarginalDeviationVector, permuteLabelVector,
    labelMarginal_labelRelabel]

lemma labelInner_permuteLabelVector (σ : Equiv.Perm (Fin q))
    (u v : Fin q → ℝ) :
    labelInner (permuteLabelVector σ u) (permuteLabelVector σ v)
      = labelInner u v := by
  classical
  unfold labelInner permuteLabelVector
  simpa using (Equiv.sum_comp σ.symm (fun a : Fin q => u a * v a))

lemma labelVectorL2Sq_permuteLabelVector (σ : Equiv.Perm (Fin q))
    (v : Fin q → ℝ) :
    labelVectorL2Sq (permuteLabelVector σ v) = labelVectorL2Sq v := by
  rw [labelVectorL2Sq_eq_labelInner, labelVectorL2Sq_eq_labelInner]
  exact labelInner_permuteLabelVector σ v v

lemma labelMarginalX0_relabel (μ : (Fin m → Fin q) → ℝ)
    (σ : Equiv.Perm (Fin q)) (v : Fin q → ℝ) :
    labelMarginalX0 (labelRelabel μ σ) (permuteLabelVector σ v)
      = labelMarginalX0 μ v := by
  rw [labelMarginalX0_eq_sum_vectorSq, labelMarginalX0_eq_sum_vectorSq]
  apply Finset.sum_congr rfl
  intro s _
  rw [labelMarginalDeviationVector_labelRelabel, labelVectorL2Sq_permuteLabelVector]

lemma labelInner_sq_le (u v : Fin q → ℝ) :
    (labelInner u v) ^ 2 ≤ labelVectorL2Sq u * labelVectorL2Sq v := by
  unfold labelInner labelVectorL2Sq
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v

lemma labelVectorL2DistSq_eq_vectorL2Sq (u v : Fin q → ℝ) :
    labelVectorL2DistSq u v = labelVectorL2Sq (fun a => u a - v a) := rfl

lemma labelVectorL2Sq_sub_expand (u v : Fin q → ℝ) :
    labelVectorL2Sq (fun a => u a - v a)
  = labelVectorL2Sq u + labelVectorL2Sq v - 2 * labelInner u v := by
  unfold labelVectorL2Sq labelInner
  simp_rw [show ∀ a : Fin q,
      (u a - v a) ^ 2 = (u a) ^ 2 + (v a) ^ 2 - 2 * (u a * v a) by
      intro a; ring]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma labelVectorL2Sq_add_expand (u v : Fin q → ℝ) :
    labelVectorL2Sq (fun a => u a + v a)
      = labelVectorL2Sq u + labelVectorL2Sq v + 2 * labelInner u v := by
  unfold labelVectorL2Sq labelInner
  simp_rw [show ∀ a : Fin q,
      (u a + v a) ^ 2 = (u a) ^ 2 + (v a) ^ 2 + 2 * (u a * v a) by
      intro a; ring]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

lemma sum_distSq_uniform_eq_labelMarginalX0_add
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    (∑ s : Fin m,
      labelVectorL2DistSq (fun a => labelMarginal μ s a)
        (uniformLabelVector q))
      = labelMarginalX0 μ
          (groupAverageVector (averageLabelMarginal μ) E)
        + (m : ℝ) * labelVectorL2Sq
            (fun a => groupAverageVector (averageLabelMarginal μ) E a
              - uniformLabelVector q a) := by
  classical
  let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
  let u : Fin q → ℝ := uniformLabelVector q
  have hpoint : ∀ s : Fin m,
      labelVectorL2DistSq (fun a => labelMarginal μ s a) u
        = labelVectorL2Sq (labelMarginalDeviationVector μ v s)
            + labelVectorL2Sq (fun a => v a - u a)
            + 2 * labelInner (labelMarginalDeviationVector μ v s)
                (fun a => v a - u a) := by
    intro s
    rw [labelVectorL2DistSq_eq_vectorL2Sq]
    have hfun : (fun a => labelMarginal μ s a - u a)
        = (fun a => labelMarginalDeviationVector μ v s a + (v a - u a)) := by
      funext a
      simp only [labelMarginalDeviationVector]
      dsimp [v, u]
      ring
    rw [hfun, labelVectorL2Sq_add_expand]
  calc
    (∑ s : Fin m,
      labelVectorL2DistSq (fun a => labelMarginal μ s a)
        (uniformLabelVector q))
        = ∑ s : Fin m,
            (labelVectorL2Sq (labelMarginalDeviationVector μ v s)
              + labelVectorL2Sq (fun a => v a - u a)
              + 2 * labelInner (labelMarginalDeviationVector μ v s)
                  (fun a => v a - u a)) := by
          apply Finset.sum_congr rfl
          intro s _
          exact hpoint s
    _ = (∑ s : Fin m, labelVectorL2Sq (labelMarginalDeviationVector μ v s))
          + ∑ s : Fin m, labelVectorL2Sq (fun a => v a - u a)
          + ∑ s : Fin m, 2 * labelInner (labelMarginalDeviationVector μ v s)
              (fun a => v a - u a) := by
          simp only [Finset.sum_add_distrib]
    _ = labelMarginalX0 μ v
          + (m : ℝ) * labelVectorL2Sq (fun a => v a - u a)
          + 2 * ∑ s : Fin m, labelInner (labelMarginalDeviationVector μ v s)
              (fun a => v a - u a) := by
          rw [show (∑ s : Fin m,
                labelVectorL2Sq (labelMarginalDeviationVector μ v s))
              = labelMarginalX0 μ v by
            rw [labelMarginalX0_eq_sum_vectorSq]]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum]
    _ = labelMarginalX0 μ v
          + (m : ℝ) * labelVectorL2Sq (fun a => v a - u a) := by
          have hcross := sum_inner_deviation_sub_uniform_eq_zero
            (μ := μ) hμ hm hq E hE hEc
          rw [show (∑ s : Fin m,
                labelInner (labelMarginalDeviationVector μ v s)
                  (fun a => v a - u a)) = 0 by
            simpa [v, u] using hcross]
          ring

lemma sum_labelMarginal_eq_mul_averageLabelMarginal
    (μ : (Fin m → Fin q) → ℝ) (hm : 0 < m) (a : Fin q) :
    (∑ s : Fin m, labelMarginal μ s a)
      = (m : ℝ) * averageLabelMarginal μ a := by
  unfold averageLabelMarginal
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hm0]

/-- A vector is constant on a label set `E` and on its complement. -/
def GroupConstantOn (h : Fin q → ℝ) (E : Finset (Fin q)) : Prop :=
  ∃ a b : ℝ, (∀ z ∈ E, h z = a) ∧ (∀ z ∉ E, h z = b)

lemma permuteLabelVector_eq_self_of_groupConstant
    (σ : Equiv.Perm (Fin q)) (h : Fin q → ℝ) (E : Finset (Fin q))
    (hconst : GroupConstantOn h E)
    (hσ : ∀ z : Fin q, z ∈ E ↔ σ z ∈ E) :
    permuteLabelVector σ h = h := by
  classical
  funext z
  unfold permuteLabelVector
  have hmem : σ.symm z ∈ E ↔ z ∈ E := by
    have := hσ (σ.symm z)
    simpa using this
  rcases hconst with ⟨a, b, ha, hb⟩
  by_cases hz : z ∈ E
  · have hz' : σ.symm z ∈ E := hmem.mpr hz
    rw [ha _ hz', ha _ hz]
  · have hz' : σ.symm z ∉ E := by
      intro hh
      exact hz (hmem.mp hh)
    rw [hb _ hz', hb _ hz]

lemma labelInner_permute_left_of_groupConstant
    (σ : Equiv.Perm (Fin q)) (d h : Fin q → ℝ) (E : Finset (Fin q))
    (hconst : GroupConstantOn h E)
    (hσ : ∀ z : Fin q, z ∈ E ↔ σ z ∈ E) :
    labelInner (permuteLabelVector σ d) h = labelInner d h := by
  have hh : permuteLabelVector σ h = h :=
    permuteLabelVector_eq_self_of_groupConstant σ h E hconst hσ
  calc
    labelInner (permuteLabelVector σ d) h
        = labelInner (permuteLabelVector σ d) (permuteLabelVector σ h) := by
          rw [hh]
    _ = labelInner d h := labelInner_permuteLabelVector σ d h

lemma groupAverageVector_sub_uniformLabelVector_groupConstant
    (w : Fin q → ℝ) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    GroupConstantOn
      (fun a => groupAverageVector w E a - uniformLabelVector q a) E := by
  classical
  obtain ⟨a0, ha0⟩ := hE
  obtain ⟨b0, hb0⟩ := hEc
  have hb0not : b0 ∉ E := by simpa using hb0
  refine ⟨groupAverageVector w E a0 - uniformLabelVector q a0,
    groupAverageVector w E b0 - uniformLabelVector q b0, ?_, ?_⟩
  · intro z hz
    have hvz : groupAverageVector w E z = groupAverageVector w E a0 := by
      rw [groupAverageVector_eq_of_mem (w := w) hz,
        groupAverageVector_eq_of_mem (w := w) ha0]
    have huz : uniformLabelVector q z = uniformLabelVector q a0 := rfl
    change groupAverageVector w E z - uniformLabelVector q z
      = groupAverageVector w E a0 - uniformLabelVector q a0
    rw [hvz, huz]
  · intro z hz
    have hvz : groupAverageVector w E z = groupAverageVector w E b0 := by
      rw [groupAverageVector_eq_of_not_mem (w := w) hz,
        groupAverageVector_eq_of_not_mem (w := w) hb0not]
    have huz : uniformLabelVector q z = uniformLabelVector q b0 := rfl
    change groupAverageVector w E z - uniformLabelVector q z
      = groupAverageVector w E b0 - uniformLabelVector q b0
    rw [hvz, huz]

lemma sum_inner_permutedDeviation_sub_uniform_eq_zero
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (σseq : Fin m → Equiv.Perm (Fin q))
    (hσ : ∀ (s : Fin m) (z : Fin q), z ∈ E ↔ σseq s z ∈ E) :
    (∑ s : Fin m,
      labelInner
        (permuteLabelVector (σseq s)
          (labelMarginalDeviationVector μ
            (groupAverageVector (averageLabelMarginal μ) E) s))
        (fun a => groupAverageVector (averageLabelMarginal μ) E a
          - uniformLabelVector q a)) = 0 := by
  classical
  have hconst := groupAverageVector_sub_uniformLabelVector_groupConstant
    (w := averageLabelMarginal μ) E hE hEc
  have hsum := sum_inner_deviation_sub_uniform_eq_zero (μ := μ) hμ hm hq E hE hEc
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro s _
  exact labelInner_permute_left_of_groupConstant
    (σseq s) (labelMarginalDeviationVector μ
      (groupAverageVector (averageLabelMarginal μ) E) s)
    (fun a => groupAverageVector (averageLabelMarginal μ) E a
      - uniformLabelVector q a)
    E hconst (hσ s)

lemma sum_labelMarginalDeviationVector_eq_mul_sub
    (μ : (Fin m → Fin q) → ℝ) (v : Fin q → ℝ) (hm : 0 < m) :
    (fun a : Fin q =>
      ∑ s : Fin m, labelMarginalDeviationVector μ v s a)
      = fun a : Fin q => (m : ℝ) * (averageLabelMarginal μ a - v a) := by
  funext a
  unfold labelMarginalDeviationVector
  calc
    (∑ s : Fin m, (labelMarginal μ s a - v a))
        = (∑ s : Fin m, labelMarginal μ s a) - ∑ s : Fin m, v a := by
          rw [Finset.sum_sub_distrib]
    _ = (m : ℝ) * averageLabelMarginal μ a - (m : ℝ) * v a := by
          rw [sum_labelMarginal_eq_mul_averageLabelMarginal μ hm a]
          simp
    _ = (m : ℝ) * (averageLabelMarginal μ a - v a) := by ring

lemma labelVectorL2Sq_sum_labelMarginalDeviationVector
    (μ : (Fin m → Fin q) → ℝ) (v : Fin q → ℝ) (hm : 0 < m) :
    labelVectorL2Sq (fun a : Fin q =>
        ∑ s : Fin m, labelMarginalDeviationVector μ v s a)
      = (m : ℝ) ^ 2 *
          labelVectorL2Sq (fun a => averageLabelMarginal μ a - v a) := by
  rw [sum_labelMarginalDeviationVector_eq_mul_sub μ v hm]
  unfold labelVectorL2Sq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma mul_labelVectorL2Sq_sub_uniform_le_sum_distSq
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    (m : ℝ) * labelVectorL2Sq
        (fun a => groupAverageVector (averageLabelMarginal μ) E a
          - uniformLabelVector q a)
      ≤ ∑ s : Fin m,
          labelVectorL2DistSq (fun a => labelMarginal μ s a)
            (uniformLabelVector q) := by
  rw [sum_distSq_uniform_eq_labelMarginalX0_add hμ hm hq E hE hEc]
  have h0 := labelMarginalX0_nonneg μ
    (groupAverageVector (averageLabelMarginal μ) E)
  linarith

lemma labelMarginalX0_le_sum_distSq_uniform
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    labelMarginalX0 μ (groupAverageVector (averageLabelMarginal μ) E)
      ≤ ∑ s : Fin m,
          labelVectorL2DistSq (fun a => labelMarginal μ s a)
            (uniformLabelVector q) := by
  rw [sum_distSq_uniform_eq_labelMarginalX0_add hμ hm hq E hE hEc]
  have h0 := labelVectorL2Sq_nonneg
    (fun a => groupAverageVector (averageLabelMarginal μ) E a
      - uniformLabelVector q a)
  have hm0 : 0 ≤ (m : ℝ) := by positivity
  nlinarith [mul_nonneg hm0 h0]

lemma averageLabelMarginal_eq_of_paperX0_eq_zero
    {μ : (Fin m → Fin q) → ℝ} (hm : 0 < m) (E : Finset (Fin q))
    (hpx : paperX0 μ E = 0) :
    averageLabelMarginal μ =
      groupAverageVector (averageLabelMarginal μ) E := by
  funext a
  have hmarg := (paperX0_eq_zero_iff μ E).mp hpx
  have hsum : (∑ s : Fin m, labelMarginal μ s a)
      = (m : ℝ) * groupAverageVector (averageLabelMarginal μ) E a := by
    simp only [hmarg, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hma : averageLabelMarginal μ a
      = (m : ℝ)⁻¹ * ∑ s : Fin m, labelMarginal μ s a := rfl
  rw [hma, hsum]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hm0]

lemma groupAverageVector_groupConstant (w : Fin q → ℝ) (E : Finset (Fin q))
    (hE : E.Nonempty) (hEc : (Finset.univ \ E).Nonempty) :
    GroupConstantOn (groupAverageVector w E) E := by
  classical
  obtain ⟨a0, ha0⟩ := hE
  obtain ⟨b0, hb0⟩ := hEc
  have hb0not : b0 ∉ E := by simpa using hb0
  refine ⟨groupAverageVector w E a0, groupAverageVector w E b0, ?_, ?_⟩
  · intro z hz
    rw [groupAverageVector_eq_of_mem (w := w) hz,
      groupAverageVector_eq_of_mem (w := w) ha0]
  · intro z hz
    rw [groupAverageVector_eq_of_not_mem (w := w) hz,
      groupAverageVector_eq_of_not_mem (w := w) hb0not]

lemma paperX0_eq_zero_imp_groupConstantOn_labelMarginal
    {μ : (Fin m → Fin q) → ℝ} (E : Finset (Fin q))
    (hE : E.Nonempty) (hEc : (Finset.univ \ E).Nonempty)
    (hpx : paperX0 μ E = 0) :
    ∀ s : Fin m, GroupConstantOn (fun a => labelMarginal μ s a) E := by
  intro s
  have hconst := groupAverageVector_groupConstant
    (averageLabelMarginal μ) E hE hEc
  have hfun : (fun a => labelMarginal μ s a)
      = groupAverageVector (averageLabelMarginal μ) E := by
    funext a
    exact (paperX0_eq_zero_iff μ E).mp hpx s a
  rw [hfun]
  exact hconst

theorem windowRigidity_apply_labelMarginal3_positions_seq
    (hW : WindowRigidityStatement)
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n))
    (hqbound : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ qseq n)
    (m : ℕ) (μseq : (n : ℕ) → (Fin m → Fin (qseq n)) → ℝ)
    (hμ : ∀ n, IsUniformLabelLaw (qseq n) (μseq n))
    (sseq tseq useq : ∀ n : ℕ, Fin m)
    (hF : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowFunctional (fourTuple
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)) - 3| < ε)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowT (fourTuple
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c))| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∃ p r : Equiv.Perm (Fin (qseq n)),
        GoodMatchingLaw p r ∧
          l1Dist (fun a b c => (qseq n : ℝ) *
            labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)
            (paperMatchingArray p r) < ε := by
  classical
  have hqpos : ∀ n, 0 < qseq n := by
    intro n
    rcases hqodd n with ⟨k, hk⟩
    omega
  let Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ :=
    fun n a b c => (qseq n : ℝ) *
      labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c
  have hC : ∀ n, IsCoupling (Cseq n) := by
    intro n
    exact (hμ n).countingTriple_isCoupling (hqpos n) (sseq n) (tseq n) (useq n)
  exact windowRigidity_of_windowFunctional hW qseq hqodd hqbound Cseq hC hF hT

lemma paperX0_eq_sum_labelVectorL2Sq
    (μ : (Fin m → Fin q) → ℝ) (E : Finset (Fin q)) :
    paperX0 μ E
      = ∑ s : Fin m,
          labelVectorL2Sq
            (labelMarginalDeviationVector μ
              (groupAverageVector (averageLabelMarginal μ) E) s) := by
  unfold paperX0
  exact labelMarginalX0_eq_sum_vectorSq _ _

lemma sum_coordinateMarginalDeviationSq_eq_paperX0_add
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    (∑ s : Fin m, coordinateMarginalDeviationSq μ s)
      = paperX0 μ E
        + (m : ℝ) * labelVectorL2Sq
            (fun a => groupAverageVector (averageLabelMarginal μ) E a
              - uniformLabelVector q a) := by
  simpa [coordinateMarginalDeviationSq, paperX0]
    using sum_distSq_uniform_eq_labelMarginalX0_add (μ := μ) hμ hm hq E hE hEc

lemma labelVectorL2Sq_sum_deviation_le
    (μ : (Fin m → Fin q) → ℝ) (v : Fin q → ℝ) :
    labelVectorL2Sq (fun a : Fin q =>
        ∑ s : Fin m, labelMarginalDeviationVector μ v s a)
      ≤ (m : ℝ) * ∑ s : Fin m,
          labelVectorL2Sq (labelMarginalDeviationVector μ v s) := by
  classical
  unfold labelVectorL2Sq
  calc
    (∑ a : Fin q, (∑ s : Fin m,
        labelMarginalDeviationVector μ v s a) ^ 2)
        ≤ ∑ a : Fin q, ((∑ s : Fin m,
            (labelMarginalDeviationVector μ v s a) ^ 2) * (m : ℝ)) := by
          apply Finset.sum_le_sum
          intro a _
          have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
            (f := fun s : Fin m => labelMarginalDeviationVector μ v s a)
            (g := fun _ : Fin m => (1 : ℝ))
          simpa using h
    _ = (m : ℝ) * ∑ s : Fin m,
          ∑ a : Fin q, (labelMarginalDeviationVector μ v s a) ^ 2 := by
          rw [← Finset.sum_mul, Finset.sum_comm]
          ring

lemma labelVectorL2Sq_sum_deviation_le_labelMarginalX0
    (μ : (Fin m → Fin q) → ℝ) (v : Fin q → ℝ) :
    labelVectorL2Sq (fun a : Fin q =>
        ∑ s : Fin m, labelMarginalDeviationVector μ v s a)
  ≤ (m : ℝ) * labelMarginalX0 μ v := by
  rw [labelMarginalX0_eq_sum_vectorSq μ v]
  exact labelVectorL2Sq_sum_deviation_le μ v

lemma labelVectorL2Sq_sum_family_le (x : Fin m → Fin q → ℝ) :
    labelVectorL2Sq (fun a : Fin q => ∑ s : Fin m, x s a)
      ≤ (m : ℝ) * ∑ s : Fin m, labelVectorL2Sq (x s) := by
  classical
  unfold labelVectorL2Sq
  calc
    (∑ a : Fin q, (∑ s : Fin m, x s a) ^ 2)
        ≤ ∑ a : Fin q, ((∑ s : Fin m, (x s a) ^ 2) * (m : ℝ)) := by
          apply Finset.sum_le_sum
          intro a _
          have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
            (f := fun s : Fin m => x s a)
            (g := fun _ : Fin m => (1 : ℝ))
          simpa using h
    _ = (m : ℝ) * ∑ s : Fin m, ∑ a : Fin q, (x s a) ^ 2 := by
          rw [← Finset.sum_mul, Finset.sum_comm]
          ring

lemma labelVectorL2Sq_sum_permutedDeviation_le_labelMarginalX0
    (μ : (Fin m → Fin q) → ℝ) (v : Fin q → ℝ)
    (σseq : Fin m → Equiv.Perm (Fin q)) :
    labelVectorL2Sq (fun a : Fin q =>
        ∑ s : Fin m,
          permuteLabelVector (σseq s)
            (labelMarginalDeviationVector μ v s) a)
      ≤ (m : ℝ) * labelMarginalX0 μ v := by
  calc
    labelVectorL2Sq (fun a : Fin q =>
        ∑ s : Fin m,
          permuteLabelVector (σseq s)
            (labelMarginalDeviationVector μ v s) a)
        ≤ (m : ℝ) * ∑ s : Fin m,
            labelVectorL2Sq
              (permuteLabelVector (σseq s)
                (labelMarginalDeviationVector μ v s)) :=
          labelVectorL2Sq_sum_family_le _
    _ = (m : ℝ) * ∑ s : Fin m,
            labelVectorL2Sq (labelMarginalDeviationVector μ v s) := by
          congr 1
          apply Finset.sum_congr rfl
          intro s _
          exact labelVectorL2Sq_permuteLabelVector (σseq s) _
    _ = (m : ℝ) * labelMarginalX0 μ v := by
          rw [labelMarginalX0_eq_sum_vectorSq]

lemma labelVectorL2DistSq_eq_zero_iff (u v : Fin q → ℝ) :
    labelVectorL2DistSq u v = 0 ↔ u = v := by
  classical
  constructor
  · intro h
    funext a
    unfold labelVectorL2DistSq at h
    have ha : (u a - v a) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun b _ => sq_nonneg (u b - v b))).mp h a (Finset.mem_univ a)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ha)
  · intro h
    subst v
    unfold labelVectorL2DistSq
    apply Finset.sum_eq_zero
    intro a _
    simp

lemma IsLabelLaw.sum_labelMarginalDeviationVector_eq_zero
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) (s : Fin m) :
    (∑ a : Fin q,
      labelMarginalDeviationVector μ
        (groupAverageVector (averageLabelMarginal μ) E) s a) = 0 := by
  classical
  unfold labelMarginalDeviationVector
  rw [Finset.sum_sub_distrib, hμ.marginal_sum s]
  have hv1 := sum_groupAverageVector_eq_one
    (hμ.averageLabelMarginal_sum hm) hE hEc
  rw [hv1, sub_self]

lemma labelInner_deviationVector_groupAverageVector_eq_gap_mul_Z
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) (s : Fin m) :
    labelInner
        (labelMarginalDeviationVector μ
          (groupAverageVector (averageLabelMarginal μ) E) s)
        (groupAverageVector (averageLabelMarginal μ) E)
      = groupAverageGap (averageLabelMarginal μ) E *
          labelMarginalGroupDeviation μ
            (groupAverageVector (averageLabelMarginal μ) E) s E := by
  classical
  let w : Fin q → ℝ := averageLabelMarginal μ
  let v : Fin q → ℝ := groupAverageVector w E
  let d : Fin q → ℝ :=
    labelMarginalDeviationVector μ v s
  have hEne := hE
  have hEcne := hEc
  obtain ⟨b0, hb0⟩ := hE
  obtain ⟨a0, ha0⟩ := hEc
  have ha0not : a0 ∉ E := by simpa using ha0
  have htotal : (∑ a : Fin q, d a) = 0 := by
    simpa [d, v, w] using
      (hμ.sum_labelMarginalDeviationVector_eq_zero hm E hEne hEcne s)
  have hcomp : (∑ a ∈ Eᶜ, d a) = -(∑ a ∈ E, d a) := by
    have h := (Finset.sum_add_sum_compl E d).trans htotal
    linarith
  have hEterm : (∑ a ∈ E, d a * v a)
      = v b0 * ∑ a ∈ E, d a := by
    calc
      (∑ a ∈ E, d a * v a)
          = ∑ a ∈ E, v b0 * d a := by
            apply Finset.sum_congr rfl
            intro a ha
            have hv : v a = v b0 := by
              change groupAverageVector w E a = groupAverageVector w E b0
              rw [groupAverageVector_eq_of_mem (w := w) ha,
                groupAverageVector_eq_of_mem (w := w) hb0]
            rw [hv]
            ring
      _ = v b0 * ∑ a ∈ E, d a := by
            rw [Finset.mul_sum]
  have hCterm : (∑ a ∈ Eᶜ, d a * v a)
      = v a0 * ∑ a ∈ Eᶜ, d a := by
    calc
      (∑ a ∈ Eᶜ, d a * v a)
          = ∑ a ∈ Eᶜ, v a0 * d a := by
            apply Finset.sum_congr rfl
            intro a ha
            have han : a ∉ E := by simpa using ha
            have hv : v a = v a0 := by
              change groupAverageVector w E a = groupAverageVector w E a0
              rw [groupAverageVector_eq_of_not_mem (w := w) han,
                groupAverageVector_eq_of_not_mem (w := w) ha0not]
            rw [hv]
            ring
      _ = v a0 * ∑ a ∈ Eᶜ, d a := by
            rw [Finset.mul_sum]
  have hgap : v b0 - v a0 = groupAverageGap w E := by
    simpa [v, w] using
      groupAverageVector_sub_of_mem_of_not_mem
        (w := w) (E := E) (a := b0) (b := a0) hb0 ha0not
  have hinner :
      labelInner d v
        = (∑ a ∈ E, d a * v a) + ∑ a ∈ Eᶜ, d a * v a := by
    unfold labelInner
    exact (Finset.sum_add_sum_compl E (fun a => d a * v a)).symm
  calc
    labelInner
        (labelMarginalDeviationVector μ
          (groupAverageVector (averageLabelMarginal μ) E) s)
        (groupAverageVector (averageLabelMarginal μ) E)
        = (∑ a ∈ E, d a * v a) + ∑ a ∈ Eᶜ, d a * v a := by
          simpa [d, v, w] using hinner
    _ = v b0 * (∑ a ∈ E, d a) + v a0 * (∑ a ∈ Eᶜ, d a) := by
          rw [hEterm, hCterm]
    _ = groupAverageGap w E * (∑ a ∈ E, d a) := by
          rw [hcomp]
          have : v b0 * (∑ a ∈ E, d a) + v a0 * -(∑ a ∈ E, d a)
              = (v b0 - v a0) * (∑ a ∈ E, d a) := by ring
          rw [this, hgap]
    _ = groupAverageGap (averageLabelMarginal μ) E *
          labelMarginalGroupDeviation μ
            (groupAverageVector (averageLabelMarginal μ) E) s E := by
          change groupAverageGap w E * (∑ a ∈ E, d a)
            = groupAverageGap w E * ∑ a ∈ E,
              (labelMarginal μ s a
                - groupAverageVector (averageLabelMarginal μ) E a)
          congr 1

noncomputable def labelMarginalVector (μ : (Fin m → Fin q) → ℝ)
    (s : Fin m) : Fin q → ℝ :=
  fun a => labelMarginal μ s a

lemma labelMarginalVector_eq_groupAverage_add_deviation
    (μ : (Fin m → Fin q) → ℝ) (E : Finset (Fin q)) (s : Fin m) :
    labelMarginalVector μ s
      = fun a => groupAverageVector (averageLabelMarginal μ) E a
          + labelMarginalDeviationVector μ
              (groupAverageVector (averageLabelMarginal μ) E) s a := by
  funext a
  simp [labelMarginalVector, labelMarginalDeviationVector]

lemma labelInner_marginals_expand
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) (s t : Fin m) :
    labelInner (labelMarginalVector μ s) (labelMarginalVector μ t)
      = labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E)
        + groupAverageGap (averageLabelMarginal μ) E *
            (labelMarginalGroupDeviation μ
                (groupAverageVector (averageLabelMarginal μ) E) s E
              + labelMarginalGroupDeviation μ
                (groupAverageVector (averageLabelMarginal μ) E) t E)
        + labelInner
            (labelMarginalDeviationVector μ
              (groupAverageVector (averageLabelMarginal μ) E) s)
            (labelMarginalDeviationVector μ
              (groupAverageVector (averageLabelMarginal μ) E) t) := by
  classical
  let w : Fin q → ℝ := averageLabelMarginal μ
  let v : Fin q → ℝ := groupAverageVector w E
  let ds : Fin q → ℝ := labelMarginalDeviationVector μ v s
  let dt : Fin q → ℝ := labelMarginalDeviationVector μ v t
  have hsv : labelMarginalVector μ s = v + ds := by
    funext a
    simp [labelMarginalVector, ds, v, w, labelMarginalDeviationVector]
  have htv : labelMarginalVector μ t = v + dt := by
    funext a
    simp [labelMarginalVector, dt, v, w, labelMarginalDeviationVector]
  have hinner_s := labelInner_deviationVector_groupAverageVector_eq_gap_mul_Z
    (μ := μ) hμ hm E hE hEc s
  have hinner_t := labelInner_deviationVector_groupAverageVector_eq_gap_mul_Z
    (μ := μ) hμ hm E hE hEc t
  calc
    labelInner (labelMarginalVector μ s) (labelMarginalVector μ t)
        = labelInner (v + ds) (v + dt) := by
          rw [hsv, htv]
    _ = labelInner v v + labelInner v dt
          + (labelInner ds v + labelInner ds dt) := by
          simp only [labelInner_add_left, labelInner_add_right]
          ring
    _ = labelInner v v + labelInner dt v
          + (labelInner ds v + labelInner ds dt) := by
          rw [labelInner_comm v dt]
    _ = labelInner v v
          + groupAverageGap w E *
              labelMarginalGroupDeviation μ v t E
          + (groupAverageGap w E *
                labelMarginalGroupDeviation μ v s E
              + labelInner ds dt) := by
          rw [hinner_s, hinner_t]
    _ = labelInner v v
          + groupAverageGap w E *
              (labelMarginalGroupDeviation μ v s E
                + labelMarginalGroupDeviation μ v t E)
          + labelInner ds dt := by ring
    _ = labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E)
          + groupAverageGap (averageLabelMarginal μ) E *
              (labelMarginalGroupDeviation μ
                  (groupAverageVector (averageLabelMarginal μ) E) s E
                + labelMarginalGroupDeviation μ
                  (groupAverageVector (averageLabelMarginal μ) E) t E)
          + labelInner
              (labelMarginalDeviationVector μ
                (groupAverageVector (averageLabelMarginal μ) E) s)
              (labelMarginalDeviationVector μ
                (groupAverageVector (averageLabelMarginal μ) E) t) := by
          rw [labelVectorL2Sq_eq_labelInner]

lemma labelMarginalGroupDeviation_sq_le
    (μ : (Fin m → Fin q) → ℝ) (v : Fin q → ℝ) (s : Fin m)
    (E : Finset (Fin q)) :
    (labelMarginalGroupDeviation μ v s E) ^ 2
      ≤ (E.card : ℝ) *
          labelVectorL2Sq (labelMarginalDeviationVector μ v s) := by
  classical
  unfold labelMarginalGroupDeviation labelVectorL2Sq
  have h := Finset.sum_mul_sq_le_sq_mul_sq (s := E)
    (f := fun a : Fin q => labelMarginalDeviationVector μ v s a)
    (g := fun _ : Fin q => (1 : ℝ))
  have hsubset : (∑ a ∈ E, (labelMarginalDeviationVector μ v s a) ^ 2)
      ≤ ∑ a : Fin q, (labelMarginalDeviationVector μ v s a) ^ 2 := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
    intro a _ _
    exact sq_nonneg _
  calc
    (∑ a ∈ E, (labelMarginal μ s a - v a)) ^ 2
        ≤ (∑ a ∈ E, (labelMarginal μ s a - v a) ^ 2) * (E.card : ℝ) := by
          simpa [labelMarginalDeviationVector] using h
    _ ≤ (∑ a : Fin q,
          (labelMarginalDeviationVector μ v s a) ^ 2) * (E.card : ℝ) := by
          simpa [labelMarginalDeviationVector] using
            mul_le_mul_of_nonneg_right hsubset (Nat.cast_nonneg E.card)
    _ = (E.card : ℝ) * ∑ a : Fin q,
          (labelMarginalDeviationVector μ v s a) ^ 2 := by ring

lemma labelMarginalGroupDeviation_sq_le_labelMarginalX0
    (μ : (Fin m → Fin q) → ℝ) (v : Fin q → ℝ) (s : Fin m)
    (E : Finset (Fin q)) :
    (labelMarginalGroupDeviation μ v s E) ^ 2
      ≤ (E.card : ℝ) * labelMarginalX0 μ v := by
  have h1 := labelMarginalGroupDeviation_sq_le μ v s E
  have hsingle : labelVectorL2Sq (labelMarginalDeviationVector μ v s)
      ≤ labelMarginalX0 μ v := by
    rw [labelMarginalX0_eq_sum_vectorSq]
    exact Finset.single_le_sum
      (fun t _ => labelVectorL2Sq_nonneg _) (Finset.mem_univ s)
  exact h1.trans (mul_le_mul_of_nonneg_left hsingle (Nat.cast_nonneg E.card))

lemma labelInner_deviation_sq_le_labelMarginalX0_sq
    (μ : (Fin m → Fin q) → ℝ) (v : Fin q → ℝ) (s t : Fin m) :
    (labelInner
      (labelMarginalDeviationVector μ v s)
      (labelMarginalDeviationVector μ v t)) ^ 2
      ≤ (labelMarginalX0 μ v) ^ 2 := by
  have h := labelInner_sq_le
    (labelMarginalDeviationVector μ v s)
    (labelMarginalDeviationVector μ v t)
  have hs : labelVectorL2Sq (labelMarginalDeviationVector μ v s)
      ≤ labelMarginalX0 μ v := by
    rw [labelMarginalX0_eq_sum_vectorSq]
    exact Finset.single_le_sum
      (fun i _ => labelVectorL2Sq_nonneg _) (Finset.mem_univ s)
  have ht : labelVectorL2Sq (labelMarginalDeviationVector μ v t)
      ≤ labelMarginalX0 μ v := by
    rw [labelMarginalX0_eq_sum_vectorSq]
    exact Finset.single_le_sum
      (fun i _ => labelVectorL2Sq_nonneg _) (Finset.mem_univ t)
  have hs0 : 0 ≤ labelVectorL2Sq (labelMarginalDeviationVector μ v s) :=
    labelVectorL2Sq_nonneg _
  have ht0 : 0 ≤ labelVectorL2Sq (labelMarginalDeviationVector μ v t) :=
    labelVectorL2Sq_nonneg _
  have hX0 := labelMarginalX0_nonneg μ v
  nlinarith [h, hs, ht, hs0, ht0, hX0]

lemma abs_labelInner_deviation_le_labelMarginalX0
    (μ : (Fin m → Fin q) → ℝ) (v : Fin q → ℝ) (s t : Fin m) :
    |labelInner
      (labelMarginalDeviationVector μ v s)
      (labelMarginalDeviationVector μ v t)|
      ≤ labelMarginalX0 μ v := by
  apply abs_le_of_sq_le_sq _ (labelMarginalX0_nonneg μ v)
  exact labelInner_deviation_sq_le_labelMarginalX0_sq μ v s t

lemma abs_labelInner_marginals_expand_error_le_X0
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) (s t : Fin m) :
    |labelInner (labelMarginalVector μ s) (labelMarginalVector μ t)
      - labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E)
      - groupAverageGap (averageLabelMarginal μ) E *
          (labelMarginalGroupDeviation μ
              (groupAverageVector (averageLabelMarginal μ) E) s E
            + labelMarginalGroupDeviation μ
              (groupAverageVector (averageLabelMarginal μ) E) t E)|
      ≤ labelMarginalX0 μ
          (groupAverageVector (averageLabelMarginal μ) E) := by
  rw [labelInner_marginals_expand (μ := μ) hμ hm E hE hEc s t]
  have hred :
      ((labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E)
        + groupAverageGap (averageLabelMarginal μ) E *
            (labelMarginalGroupDeviation μ
                (groupAverageVector (averageLabelMarginal μ) E) s E
              + labelMarginalGroupDeviation μ
                (groupAverageVector (averageLabelMarginal μ) E) t E)
        + labelInner
            (labelMarginalDeviationVector μ
              (groupAverageVector (averageLabelMarginal μ) E) s)
            (labelMarginalDeviationVector μ
              (groupAverageVector (averageLabelMarginal μ) E) t))
        - labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E)
        - groupAverageGap (averageLabelMarginal μ) E *
            (labelMarginalGroupDeviation μ
                (groupAverageVector (averageLabelMarginal μ) E) s E
              + labelMarginalGroupDeviation μ
                (groupAverageVector (averageLabelMarginal μ) E) t E))
      = labelInner
          (labelMarginalDeviationVector μ
            (groupAverageVector (averageLabelMarginal μ) E) s)
          (labelMarginalDeviationVector μ
            (groupAverageVector (averageLabelMarginal μ) E) t) := by
    ring
  rw [hred]
  exact abs_labelInner_deviation_le_labelMarginalX0 _ _ s t

lemma sum_pair_groupDeviation_add_eq_zero
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    (∑ s : Fin m, ∑ t : Fin m,
      (labelMarginalGroupDeviation μ
          (groupAverageVector (averageLabelMarginal μ) E) s E
        + labelMarginalGroupDeviation μ
          (groupAverageVector (averageLabelMarginal μ) E) t E)) = 0 := by
  classical
  let Z : Fin m → ℝ := fun s =>
    labelMarginalGroupDeviation μ
      (groupAverageVector (averageLabelMarginal μ) E) s E
  have hZ : (∑ s : Fin m, Z s) = 0 := by
    simpa [Z] using
      (hμ.sum_groupDeviation_groupAverageVector_eq_zero hm E hE)
  calc
    (∑ s : Fin m, ∑ t : Fin m, (Z s + Z t))
        = ∑ s : Fin m, ((∑ t : Fin m, Z s) + ∑ t : Fin m, Z t) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.sum_add_distrib]
    _ = ∑ s : Fin m, ((m : ℝ) * Z s + ∑ t : Fin m, Z t) := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (m : ℝ) * (∑ s : Fin m, Z s)
          + ∑ s : Fin m, ∑ t : Fin m, Z t := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = ∑ s : Fin m, ∑ t : Fin m, Z t := by
          rw [hZ]; ring
    _ = (m : ℝ) * ∑ t : Fin m, Z t := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          rw [Finset.mul_sum]
    _ = 0 := by rw [hZ]; ring

lemma labelMarginalGroupDeviation_relabel
    (μ : (Fin m → Fin q) → ℝ) (σ : Equiv.Perm (Fin q))
    (v : Fin q → ℝ) (s : Fin m) (E : Finset (Fin q))
    (hσ : ∀ z : Fin q, z ∈ E ↔ σ z ∈ E) :
    labelMarginalGroupDeviation (labelRelabel μ σ)
        (permuteLabelVector σ v) s E
      = labelMarginalGroupDeviation μ v s E := by
  classical
  unfold labelMarginalGroupDeviation
  refine Finset.sum_bij (fun a _ => σ.symm a) ?_ ?_ ?_ ?_
  · intro a ha
    have hiff := hσ (σ.symm a)
    simp at hiff
    exact hiff.mpr ha
  · intro a1 _ a2 _ h
    exact σ.symm.injective h
  · intro b hb
    refine ⟨σ b, ?_, ?_⟩
    · simpa using (hσ b).mp hb
    · simp
  · intro a _
    simp [labelMarginal_labelRelabel, permuteLabelVector]

noncomputable def labelOnes (q : ℕ) : Fin q → ℝ := fun _ => 1

lemma labelInner_labelOnes_right (v : Fin q → ℝ) :
    labelInner v (labelOnes q) = ∑ a : Fin q, v a := by
  unfold labelInner labelOnes
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma labelInner_labelOnes_left (v : Fin q → ℝ) :
    labelInner (labelOnes q) v = ∑ a : Fin q, v a := by
  rw [labelInner_comm, labelInner_labelOnes_right]

lemma labelInner_labelOnes_deviationVector_eq_zero
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) (s : Fin m) :
    labelInner (labelOnes q)
      (labelMarginalDeviationVector μ
        (groupAverageVector (averageLabelMarginal μ) E) s) = 0 := by
  rw [labelInner_labelOnes_left]
  exact hμ.sum_labelMarginalDeviationVector_eq_zero hm E hE hEc s

lemma labelInner_labelOnes_permutedDeviationVector_eq_zero
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) (s : Fin m)
    (σ : Equiv.Perm (Fin q)) :
    labelInner (labelOnes q)
      (permuteLabelVector σ
        (labelMarginalDeviationVector μ
          (groupAverageVector (averageLabelMarginal μ) E) s)) = 0 := by
  rw [labelInner_labelOnes_left]
  have hsum := hμ.sum_labelMarginalDeviationVector_eq_zero hm E hE hEc s
  calc
    (∑ a : Fin q,
        permuteLabelVector σ
          (labelMarginalDeviationVector μ
            (groupAverageVector (averageLabelMarginal μ) E) s) a)
        = ∑ a : Fin q,
            labelMarginalDeviationVector μ
              (groupAverageVector (averageLabelMarginal μ) E) s a :=
          Equiv.sum_comp σ.symm
            (labelMarginalDeviationVector μ
            (groupAverageVector (averageLabelMarginal μ) E) s)
    _ = 0 := hsum

lemma labelInner_sq_groupAverageVector_permuteDeviation
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (g : Equiv.Perm (Fin q)) (hg : ∀ z : Fin q, z ∈ E ↔ g z ∈ E)
    {b a : Fin q} (hb : b ∈ E) (ha : a ∉ E) (t : Fin m) :
    labelInner
      (fun z => groupAverageVector (averageLabelMarginal μ) E z ^ 2)
      (permuteLabelVector g.symm
        (labelMarginalDeviationVector μ
          (groupAverageVector (averageLabelMarginal μ) E) t))
      = ((groupAverageVector (averageLabelMarginal μ) E b) ^ 2
          - (groupAverageVector (averageLabelMarginal μ) E a) ^ 2)
        * labelMarginalGroupDeviation μ
            (groupAverageVector (averageLabelMarginal μ) E) t E := by
  classical
  let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
  let dt : Fin q → ℝ := labelMarginalDeviationVector μ v t
  let wσ : Fin q → ℝ := permuteLabelVector g.symm dt
  have hσsym : ∀ z : Fin q, z ∈ E ↔ g.symm z ∈ E := by
    intro z
    simpa using (hg (g.symm z)).symm
  have hvGC : GroupConstantOn v E :=
    groupAverageVector_groupConstant (averageLabelMarginal μ) E hE hEc
  have hinner_perm : labelInner v wσ = labelInner dt v := by
    calc
      labelInner v wσ = labelInner wσ v := labelInner_comm v wσ
      _ = labelInner dt v :=
        labelInner_permute_left_of_groupConstant g.symm dt v E hvGC hσsym
  have hinner_gap : labelInner dt v
      = groupAverageGap (averageLabelMarginal μ) E *
          labelMarginalGroupDeviation μ v t E :=
    labelInner_deviationVector_groupAverageVector_eq_gap_mul_Z
      (μ := μ) hμ hm E hE hEc t
  have hones : labelInner (labelOnes q) wσ = 0 := by
    simpa [wσ, dt, v] using
      (labelInner_labelOnes_permutedDeviationVector_eq_zero
        (μ := μ) hμ hm E hE hEc t g.symm)
  have honesSum : (∑ z : Fin q, wσ z) = 0 := by
    rw [← labelInner_labelOnes_left]
    exact hones
  have vEq : ∀ z : Fin q, v z ^ 2 = (v b + v a) * v z - v a * v b := by
    intro z
    by_cases hz : z ∈ E
    · have hvb : v z = v b := by
        change groupAverageVector (averageLabelMarginal μ) E z
          = groupAverageVector (averageLabelMarginal μ) E b
        rw [groupAverageVector_eq_of_mem (w := averageLabelMarginal μ) hz,
          groupAverageVector_eq_of_mem (w := averageLabelMarginal μ) hb]
      rw [hvb]; ring
    · have hva : v z = v a := by
        change groupAverageVector (averageLabelMarginal μ) E z
          = groupAverageVector (averageLabelMarginal μ) E a
        rw [groupAverageVector_eq_of_not_mem (w := averageLabelMarginal μ) hz,
          groupAverageVector_eq_of_not_mem (w := averageLabelMarginal μ) ha]
      rw [hva]; ring
  have hsum_alg : (∑ z : Fin q, v z ^ 2 * wσ z)
      = (v b + v a) * labelInner v wσ - v a * v b * (∑ z : Fin q, wσ z) := by
    unfold labelInner
    calc
      (∑ z : Fin q, v z ^ 2 * wσ z)
          = ∑ z : Fin q, ((v b + v a) * v z - v a * v b) * wσ z := by
            apply Finset.sum_congr rfl
            intro z _
            rw [vEq z]
      _ = (∑ z : Fin q, (v b + v a) * (v z * wσ z))
            - ∑ z : Fin q, (v a * v b) * wσ z := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl
            intro z _
            ring
          _ = (v b + v a) * (∑ z : Fin q, v z * wσ z)
            - (v a * v b) * ∑ z : Fin q, wσ z := by
            rw [Finset.mul_sum, Finset.mul_sum]
  have hgap_value : v b - v a =
      groupAverageGap (averageLabelMarginal μ) E := by
    simpa [v] using
      groupAverageVector_sub_of_mem_of_not_mem
        (w := averageLabelMarginal μ) (E := E) (a := b) (b := a) hb ha
  calc
    labelInner (fun z => v z ^ 2) wσ
        = ∑ z : Fin q, v z ^ 2 * wσ z := rfl
    _ = (v b + v a) * labelInner v wσ
          - v a * v b * ∑ z : Fin q, wσ z := hsum_alg
    _ = (v b + v a) *
          (groupAverageGap (averageLabelMarginal μ) E *
            labelMarginalGroupDeviation μ v t E) := by
          rw [hinner_perm, hinner_gap, honesSum]
          ring
    _ = (v b ^ 2 - v a ^ 2) *
          labelMarginalGroupDeviation μ v t E := by
          have hvsub : v b - v a = groupAverageGap (averageLabelMarginal μ) E :=
            hgap_value
          rw [← hvsub]
          ring

lemma labelInner_marginalVector_mul_permutedDeviation_eq
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (g : Equiv.Perm (Fin q)) (hg : ∀ z : Fin q, z ∈ E ↔ g z ∈ E)
    {b a : Fin q} (hb : b ∈ E) (ha : a ∉ E) (s t : Fin m) :
    let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
    let wσ : Fin q → ℝ :=
      permuteLabelVector g.symm (labelMarginalDeviationVector μ v t)
    labelInner (labelMarginalVector μ s) (fun z => v z * wσ z)
      = (v b ^ 2 - v a ^ 2) *
          labelMarginalGroupDeviation μ v t E
        + labelInner
            (labelMarginalDeviationVector μ v s)
            (fun z => v z * wσ z) := by
  classical
  intro v wσ
  let ds : Fin q → ℝ := labelMarginalDeviationVector μ v s
  let p : Fin q → ℝ := fun z => v z * wσ z
  have hvec : labelMarginalVector μ s = v + ds := by
    funext z
    simp [labelMarginalVector, ds, labelMarginalDeviationVector]
  have hfirst : labelInner v p
      = (v b ^ 2 - v a ^ 2) *
          labelMarginalGroupDeviation μ v t E := by
    calc
      labelInner v p = ∑ z : Fin q, v z ^ 2 * wσ z := by
        unfold labelInner p
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = (v b ^ 2 - v a ^ 2) *
            labelMarginalGroupDeviation μ v t E :=
          labelInner_sq_groupAverageVector_permuteDeviation
            (μ := μ) hμ hm E hE hEc g hg hb ha t
  calc
    labelInner (labelMarginalVector μ s) p
        = labelInner (v + ds) p := by rw [hvec]
    _ = labelInner v p + labelInner ds p :=
          labelInner_add_left v ds p
    _ = (v b ^ 2 - v a ^ 2) *
          labelMarginalGroupDeviation μ v t E + labelInner ds p := by
          rw [hfirst]

lemma labelVectorL2Sq_mul_bound (v w : Fin q → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ z : Fin q, |v z| ≤ B) :
    labelVectorL2Sq (fun z => v z * w z)
      ≤ B ^ 2 * labelVectorL2Sq w := by
  unfold labelVectorL2Sq
  calc
    (∑ z : Fin q, (v z * w z) ^ 2)
        ≤ ∑ z : Fin q, B ^ 2 * (w z) ^ 2 := by
          apply Finset.sum_le_sum
          intro z _
          have hvz2 : (v z) ^ 2 ≤ B ^ 2 := by
            have hb := abs_le.mp (hv z)
            nlinarith [hb.1, hb.2, hB]
          calc
            (v z * w z) ^ 2 = (v z) ^ 2 * (w z) ^ 2 := by ring
            _ ≤ B ^ 2 * (w z) ^ 2 :=
              mul_le_mul_of_nonneg_right hvz2 (sq_nonneg _)
    _ = B ^ 2 * ∑ z : Fin q, (w z) ^ 2 :=
          (Finset.mul_sum _ _ _).symm

lemma sq_labelInner_mul_permutation_le (d e v : Fin q → ℝ)
    (σ : Equiv.Perm (Fin q)) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ z : Fin q, |v z| ≤ B) :
    (labelInner d
      (fun z => v z * permuteLabelVector σ e z)) ^ 2
      ≤ B ^ 2 * labelVectorL2Sq d * labelVectorL2Sq e := by
  have hcs := labelInner_sq_le d
    (fun z => v z * permuteLabelVector σ e z)
  have hp := labelVectorL2Sq_mul_bound v (permuteLabelVector σ e) hB hv
  rw [labelVectorL2Sq_permuteLabelVector] at hp
  have hdn := labelVectorL2Sq_nonneg d
  calc
    (labelInner d
      (fun z => v z * permuteLabelVector σ e z)) ^ 2
        ≤ labelVectorL2Sq d *
            labelVectorL2Sq (fun z => v z * permuteLabelVector σ e z) := hcs
    _ ≤ labelVectorL2Sq d *
          (B ^ 2 * labelVectorL2Sq e) :=
          mul_le_mul_of_nonneg_left hp hdn
    _ = B ^ 2 * labelVectorL2Sq d * labelVectorL2Sq e := by ring

lemma sq_labelInner_deviation_mul_permutedDeviation_le_labelMarginalX0
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (g : Equiv.Perm (Fin q)) (s t : Fin m)
    {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ z : Fin q,
      |groupAverageVector (averageLabelMarginal μ) E z| ≤ B) :
    (labelInner
      (labelMarginalDeviationVector μ
        (groupAverageVector (averageLabelMarginal μ) E) s)
      (fun z => groupAverageVector (averageLabelMarginal μ) E z *
        permuteLabelVector g.symm
          (labelMarginalDeviationVector μ
            (groupAverageVector (averageLabelMarginal μ) E) t) z)) ^ 2
      ≤ B ^ 2 *
          (labelMarginalX0 μ
            (groupAverageVector (averageLabelMarginal μ) E)) ^ 2 := by
  let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
  have hgen := sq_labelInner_mul_permutation_le
    (labelMarginalDeviationVector μ v s)
    (labelMarginalDeviationVector μ v t) v g.symm hB
    (by simpa [v] using hv)
  have hs : labelVectorL2Sq (labelMarginalDeviationVector μ v s)
      ≤ labelMarginalX0 μ v := by
    rw [labelMarginalX0_eq_sum_vectorSq]
    exact Finset.single_le_sum
      (fun i _ => labelVectorL2Sq_nonneg _) (Finset.mem_univ s)
  have ht : labelVectorL2Sq (labelMarginalDeviationVector μ v t)
      ≤ labelMarginalX0 μ v := by
    rw [labelMarginalX0_eq_sum_vectorSq]
    exact Finset.single_le_sum
      (fun i _ => labelVectorL2Sq_nonneg _) (Finset.mem_univ t)
  have hs0 := labelVectorL2Sq_nonneg
    (labelMarginalDeviationVector μ v s)
  have ht0 := labelVectorL2Sq_nonneg
    (labelMarginalDeviationVector μ v t)
  have hX0 := labelMarginalX0_nonneg μ v
  have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
  calc
    (labelInner
      (labelMarginalDeviationVector μ v s)
      (fun z => v z * permuteLabelVector g.symm
        (labelMarginalDeviationVector μ v t) z)) ^ 2
        ≤ B ^ 2 * labelVectorL2Sq (labelMarginalDeviationVector μ v s)
          * labelVectorL2Sq (labelMarginalDeviationVector μ v t) := hgen
    _ ≤ B ^ 2 * labelMarginalX0 μ v * labelMarginalX0 μ v := by
          gcongr
    _ = B ^ 2 * (labelMarginalX0 μ v) ^ 2 := by ring

lemma abs_labelInner_deviation_mul_permutedDeviation_le_labelMarginalX0
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (g : Equiv.Perm (Fin q)) (s t : Fin m)
    {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ z : Fin q,
      |groupAverageVector (averageLabelMarginal μ) E z| ≤ B) :
    |labelInner
      (labelMarginalDeviationVector μ
        (groupAverageVector (averageLabelMarginal μ) E) s)
      (fun z => groupAverageVector (averageLabelMarginal μ) E z *
        permuteLabelVector g.symm
          (labelMarginalDeviationVector μ
            (groupAverageVector (averageLabelMarginal μ) E) t) z)|
      ≤ B * labelMarginalX0 μ
          (groupAverageVector (averageLabelMarginal μ) E) := by
  have hsq := sq_labelInner_deviation_mul_permutedDeviation_le_labelMarginalX0
    (μ := μ) hμ hm E hE hEc g s t hB hv
  have hX0 := labelMarginalX0_nonneg μ
    (groupAverageVector (averageLabelMarginal μ) E)
  apply abs_le_of_sq_le_sq _ (mul_nonneg hB hX0)
  simpa [mul_pow] using hsq

lemma abs_wedge_crossTerm_sub_le_labelMarginalX0
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (g : Equiv.Perm (Fin q)) (hg : ∀ z : Fin q, z ∈ E ↔ g z ∈ E)
    {b a : Fin q} (hb : b ∈ E) (ha : a ∉ E) (s t : Fin m)
    {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ z : Fin q,
      |groupAverageVector (averageLabelMarginal μ) E z| ≤ B) :
    |labelInner (labelMarginalVector μ s)
      (fun z => groupAverageVector (averageLabelMarginal μ) E z *
        permuteLabelVector g.symm
          (labelMarginalDeviationVector μ
            (groupAverageVector (averageLabelMarginal μ) E) t) z)
      - ((groupAverageVector (averageLabelMarginal μ) E b) ^ 2
          - (groupAverageVector (averageLabelMarginal μ) E a) ^ 2)
        * labelMarginalGroupDeviation μ
            (groupAverageVector (averageLabelMarginal μ) E) t E|
      ≤ B * labelMarginalX0 μ
          (groupAverageVector (averageLabelMarginal μ) E) := by
  have hdecomp := labelInner_marginalVector_mul_permutedDeviation_eq
    (μ := μ) hμ hm E hE hEc g hg hb ha s t
  have hbound := abs_labelInner_deviation_mul_permutedDeviation_le_labelMarginalX0
    (μ := μ) hμ hm E hE hEc g s t hB hv
  dsimp only at hdecomp
  rw [hdecomp]
  have hred :
      (((groupAverageVector (averageLabelMarginal μ) E b) ^ 2
          - (groupAverageVector (averageLabelMarginal μ) E a) ^ 2)
        * labelMarginalGroupDeviation μ
            (groupAverageVector (averageLabelMarginal μ) E) t E
        + labelInner
            (labelMarginalDeviationVector μ
              (groupAverageVector (averageLabelMarginal μ) E) s)
            (fun z => groupAverageVector (averageLabelMarginal μ) E z *
              permuteLabelVector g.symm
                (labelMarginalDeviationVector μ
                  (groupAverageVector (averageLabelMarginal μ) E) t) z))
      - ((groupAverageVector (averageLabelMarginal μ) E b) ^ 2
          - (groupAverageVector (averageLabelMarginal μ) E a) ^ 2)
        * labelMarginalGroupDeviation μ
            (groupAverageVector (averageLabelMarginal μ) E) t E
      = labelInner
          (labelMarginalDeviationVector μ
            (groupAverageVector (averageLabelMarginal μ) E) s)
          (fun z => groupAverageVector (averageLabelMarginal μ) E z *
            permuteLabelVector g.symm
              (labelMarginalDeviationVector μ
                (groupAverageVector (averageLabelMarginal μ) E) t) z) := by
    ring
  rw [hred]
  exact hbound

lemma groupAverageVector_sq_sub_of_mem_of_not_mem {w : Fin q → ℝ}
    {E : Finset (Fin q)} {b a : Fin q} (hb : b ∈ E) (ha : a ∉ E) :
    (groupAverageVector w E b) ^ 2 - (groupAverageVector w E a) ^ 2
      = groupAverageGap w E *
          (groupAverageVector w E b + groupAverageVector w E a) := by
  have h := groupAverageVector_sub_of_mem_of_not_mem
    (w := w) (E := E) (a := b) (b := a) hb ha
  rw [← h]
  ring

lemma sum_pair_mul_groupDeviation_eq_zero
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) (C : ℝ) :
    (∑ s : Fin m, ∑ t : Fin m,
      C * labelMarginalGroupDeviation μ
        (groupAverageVector (averageLabelMarginal μ) E) t E) = 0 := by
  have hZ := hμ.sum_groupDeviation_groupAverageVector_eq_zero hm E hE
  calc
    (∑ s : Fin m, ∑ t : Fin m,
      C * labelMarginalGroupDeviation μ
        (groupAverageVector (averageLabelMarginal μ) E) t E)
        = ∑ s : Fin m,
            C * ∑ t : Fin m,
              labelMarginalGroupDeviation μ
                (groupAverageVector (averageLabelMarginal μ) E) t E := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.mul_sum]
    _ = ∑ s : Fin m, C * 0 := by rw [hZ]
    _ = 0 := by simp

lemma paperX0_eq_zero_imp_groupDeviation_eq_zero
    {μ : (Fin m → Fin q) → ℝ} (E : Finset (Fin q))
    (hpx : paperX0 μ E = 0) (s : Fin m) :
    labelMarginalGroupDeviation μ
      (groupAverageVector (averageLabelMarginal μ) E) s E = 0 := by
  have hmarg := (paperX0_eq_zero_iff μ E).mp hpx
  unfold labelMarginalGroupDeviation
  apply Finset.sum_eq_zero
  intro a _
  rw [hmarg s a]
  ring

lemma abs_labelMarginalGroupDeviation_le_sqrt
    (μ : (Fin m → Fin q) → ℝ) (v : Fin q → ℝ) (s : Fin m)
    (E : Finset (Fin q)) :
    |labelMarginalGroupDeviation μ v s E|
      ≤ Real.sqrt ((E.card : ℝ) * labelMarginalX0 μ v) := by
  have hsq := labelMarginalGroupDeviation_sq_le_labelMarginalX0 μ v s E
  have hroot := Real.sqrt_le_sqrt hsq
  simpa [Real.sqrt_sq_eq_abs] using hroot

lemma HasUniformLabelMarginals.groupAverageGap_eq_zero
    {μ : (Fin m → Fin q) → ℝ} (h : HasUniformLabelMarginals q μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    groupAverageGap (averageLabelMarginal μ) E = 0 := by
  have havg : averageLabelMarginal μ = uniformLabelVector q := by
    funext a
    exact h.averageLabelMarginal_eq_uniform hm a
  rw [havg]
  exact groupAverageGap_uniformLabelVector hq E hE hEc

noncomputable def labelMarginalInner (μ : (Fin m → Fin q) → ℝ)
    (s t : Fin m) : ℝ :=
  labelInner (labelMarginalVector μ s) (labelMarginalVector μ t)

lemma labelMarginalInner_comm (μ : (Fin m → Fin q) → ℝ) (s t : Fin m) :
    labelMarginalInner μ s t = labelMarginalInner μ t s := by
  unfold labelMarginalInner
  exact labelInner_comm _ _

lemma sum_labelMarginalInner_eq_labelVectorL2Sq
    (μ : (Fin m → Fin q) → ℝ) :
    (∑ s : Fin m, ∑ t : Fin m, labelMarginalInner μ s t)
      = labelVectorL2Sq (fun a : Fin q =>
          ∑ s : Fin m, labelMarginal μ s a) := by
  classical
  unfold labelMarginalInner labelInner labelMarginalVector labelVectorL2Sq
  calc
    (∑ s : Fin m, ∑ t : Fin m, ∑ a : Fin q,
      labelMarginal μ s a * labelMarginal μ t a)
        = ∑ s : Fin m, ∑ a : Fin q, ∑ t : Fin m,
          labelMarginal μ s a * labelMarginal μ t a := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.sum_comm]
    _ = ∑ a : Fin q, ∑ s : Fin m, ∑ t : Fin m,
          labelMarginal μ s a * labelMarginal μ t a := Finset.sum_comm
    _ = ∑ a : Fin q, (∑ s : Fin m, labelMarginal μ s a)
          * (∑ t : Fin m, labelMarginal μ t a) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_mul_sum]
    _ = ∑ a : Fin q, (∑ s : Fin m, labelMarginal μ s a) ^ 2 := by
          apply Finset.sum_congr rfl
          intro a _
          ring

lemma sum_labelMarginalInner_eq_mul_labelVectorL2Sq_average
    (μ : (Fin m → Fin q) → ℝ) (hm : 0 < m) :
    (∑ s : Fin m, ∑ t : Fin m, labelMarginalInner μ s t)
      = (m : ℝ) ^ 2 *
          labelVectorL2Sq (fun a : Fin q => averageLabelMarginal μ a) := by
  rw [sum_labelMarginalInner_eq_labelVectorL2Sq]
  have hf : (fun a : Fin q => ∑ s : Fin m, labelMarginal μ s a)
      = fun a : Fin q => (m : ℝ) * averageLabelMarginal μ a := by
    funext a
    exact sum_labelMarginal_eq_mul_averageLabelMarginal μ hm a
  rw [hf]
  unfold labelVectorL2Sq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma labelMarginalInner_expand
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) (s t : Fin m) :
    labelMarginalInner μ s t
      = labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E)
        + groupAverageGap (averageLabelMarginal μ) E *
            (labelMarginalGroupDeviation μ
                (groupAverageVector (averageLabelMarginal μ) E) s E
              + labelMarginalGroupDeviation μ
                (groupAverageVector (averageLabelMarginal μ) E) t E)
        + labelInner
            (labelMarginalDeviationVector μ
              (groupAverageVector (averageLabelMarginal μ) E) s)
            (labelMarginalDeviationVector μ
              (groupAverageVector (averageLabelMarginal μ) E) t) := by
  simpa [labelMarginalInner] using
    labelInner_marginals_expand (μ := μ) hμ hm E hE hEc s t

lemma sum_labelMarginalInner_expand_eq
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    (∑ s : Fin m, ∑ t : Fin m, labelMarginalInner μ s t)
      = (m : ℝ) ^ 2 *
          labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E)
        + ∑ s : Fin m, ∑ t : Fin m,
            labelInner
              (labelMarginalDeviationVector μ
                (groupAverageVector (averageLabelMarginal μ) E) s)
              (labelMarginalDeviationVector μ
                (groupAverageVector (averageLabelMarginal μ) E) t) := by
  classical
  let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
  let Z : Fin m → ℝ := fun s =>
    labelMarginalGroupDeviation μ v s E
  let β : ℝ := groupAverageGap (averageLabelMarginal μ) E
  have hlin : (∑ s : Fin m, ∑ t : Fin m, β * (Z s + Z t)) = 0 := by
    have hpair : (∑ s : Fin m, ∑ t : Fin m, (Z s + Z t)) = 0 := by
      simpa [Z, v] using
        sum_pair_groupDeviation_add_eq_zero (μ := μ) hμ hm E hE hEc
    calc
      (∑ s : Fin m, ∑ t : Fin m, β * (Z s + Z t))
          = β * ∑ s : Fin m, ∑ t : Fin m, (Z s + Z t) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro s _
            rw [Finset.mul_sum]
      _ = 0 := by rw [hpair]; ring
  have hconst :
      (∑ s : Fin m, ∑ t : Fin m,
        labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E))
        = (m : ℝ) ^ 2 *
          labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hconstv :
      (∑ s : Fin m, ∑ t : Fin m, labelVectorL2Sq v)
        = (m : ℝ) ^ 2 * labelVectorL2Sq v := by
    simpa [v] using hconst
  calc
    (∑ s : Fin m, ∑ t : Fin m, labelMarginalInner μ s t)
        = ∑ s : Fin m, ∑ t : Fin m,
            (labelVectorL2Sq v + β * (Z s + Z t)
              + labelInner
                  (labelMarginalDeviationVector μ
                    (groupAverageVector (averageLabelMarginal μ) E) s)
                  (labelMarginalDeviationVector μ
                    (groupAverageVector (averageLabelMarginal μ) E) t)) := by
          apply Finset.sum_congr rfl
          intro s _
          apply Finset.sum_congr rfl
          intro t _
          simpa [Z, β] using
            labelMarginalInner_expand (μ := μ) hμ hm E hE hEc s t
    _ = (∑ s : Fin m, ∑ t : Fin m,
          labelVectorL2Sq v)
        + (∑ s : Fin m, ∑ t : Fin m, β * (Z s + Z t))
        + (∑ s : Fin m, ∑ t : Fin m,
            labelInner
              (labelMarginalDeviationVector μ
                (groupAverageVector (averageLabelMarginal μ) E) s)
              (labelMarginalDeviationVector μ
                (groupAverageVector (averageLabelMarginal μ) E) t)) := by
          simp only [Finset.sum_add_distrib]
    _ = (m : ℝ) ^ 2 *
          labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E)
        + ∑ s : Fin m, ∑ t : Fin m,
            labelInner
              (labelMarginalDeviationVector μ
                (groupAverageVector (averageLabelMarginal μ) E) s)
              (labelMarginalDeviationVector μ
                (groupAverageVector (averageLabelMarginal μ) E) t) := by
          rw [hconstv, hlin]; ring

lemma sum_deviationInner_eq_mul_sub_labelVectorL2Sq
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    (∑ s : Fin m, ∑ t : Fin m,
      labelInner
        (labelMarginalDeviationVector μ
          (groupAverageVector (averageLabelMarginal μ) E) s)
        (labelMarginalDeviationVector μ
          (groupAverageVector (averageLabelMarginal μ) E) t))
      = (m : ℝ) ^ 2 *
          labelVectorL2Sq (fun a : Fin q => averageLabelMarginal μ a)
        - (m : ℝ) ^ 2 *
          labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E) := by
  have h1 := sum_labelMarginalInner_expand_eq (μ := μ) hμ hm E hE hEc
  have h2 := sum_labelMarginalInner_eq_mul_labelVectorL2Sq_average μ hm
  linarith

lemma sum_labelInner_family_eq_labelVectorL2Sq_sum
    (d : Fin m → Fin q → ℝ) :
    (∑ s : Fin m, ∑ t : Fin m, labelInner (d s) (d t))
      = labelVectorL2Sq (fun a : Fin q => ∑ s : Fin m, d s a) := by
  classical
  unfold labelInner labelVectorL2Sq
  calc
    (∑ s : Fin m, ∑ t : Fin m, ∑ a : Fin q, d s a * d t a)
        = ∑ s : Fin m, ∑ a : Fin q, ∑ t : Fin m, d s a * d t a := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.sum_comm]
    _ = ∑ a : Fin q, ∑ s : Fin m, ∑ t : Fin m, d s a * d t a :=
          Finset.sum_comm
    _ = ∑ a : Fin q, (∑ s : Fin m, d s a)
          * (∑ t : Fin m, d t a) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.sum_mul_sum]
    _ = ∑ a : Fin q, (∑ s : Fin m, d s a) ^ 2 := by
          apply Finset.sum_congr rfl
          intro a _
          ring

lemma sum_deviationInner_eq_mul_labelVectorL2Sq_sub
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    (∑ s : Fin m, ∑ t : Fin m,
      labelInner
        (labelMarginalDeviationVector μ
          (groupAverageVector (averageLabelMarginal μ) E) s)
        (labelMarginalDeviationVector μ
          (groupAverageVector (averageLabelMarginal μ) E) t))
      = (m : ℝ) ^ 2 *
          labelVectorL2Sq (fun a : Fin q =>
            averageLabelMarginal μ a
              - groupAverageVector (averageLabelMarginal μ) E a) := by
  rw [show (∑ s : Fin m, ∑ t : Fin m,
      labelInner
        (labelMarginalDeviationVector μ
          (groupAverageVector (averageLabelMarginal μ) E) s)
        (labelMarginalDeviationVector μ
          (groupAverageVector (averageLabelMarginal μ) E) t))
      = labelVectorL2Sq (fun a : Fin q =>
          ∑ s : Fin m,
            labelMarginalDeviationVector μ
              (groupAverageVector (averageLabelMarginal μ) E) s a) from
        sum_labelInner_family_eq_labelVectorL2Sq_sum _]
  have hf : (fun a : Fin q =>
      ∑ s : Fin m,
        labelMarginalDeviationVector μ
          (groupAverageVector (averageLabelMarginal μ) E) s a)
      = fun a : Fin q => (m : ℝ) *
          (averageLabelMarginal μ a
            - groupAverageVector (averageLabelMarginal μ) E a) := by
    funext a
    exact congrFun
      (sum_labelMarginalDeviationVector_eq_mul_sub μ
        (groupAverageVector (averageLabelMarginal μ) E) hm) a
  rw [hf]
  unfold labelVectorL2Sq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma labelVectorL2Sq_average_eq_groupAverage_add_diff
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    labelVectorL2Sq (fun a : Fin q => averageLabelMarginal μ a)
      = labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E)
        + labelVectorL2Sq (fun a : Fin q =>
            averageLabelMarginal μ a
              - groupAverageVector (averageLabelMarginal μ) E a) := by
  have h1 := sum_deviationInner_eq_mul_sub_labelVectorL2Sq
    (μ := μ) hμ hm E hE hEc
  have h2 := sum_deviationInner_eq_mul_labelVectorL2Sq_sub
    (μ := μ) hμ hm E hE hEc
  have heq : (m : ℝ) ^ 2 *
      (labelVectorL2Sq (fun a : Fin q => averageLabelMarginal μ a)
        - labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E))
      = (m : ℝ) ^ 2 *
        labelVectorL2Sq (fun a : Fin q =>
          averageLabelMarginal μ a
            - groupAverageVector (averageLabelMarginal μ) E a) := by
    linarith
  have hm2 : (m : ℝ) ^ 2 ≠ 0 := by
    exact pow_ne_zero 2 (by exact_mod_cast hm.ne')
  have hdiff := mul_left_cancel₀ hm2 heq
  linarith

lemma labelInner_average_sub_groupAverage_eq_zero
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    labelInner
      (fun a : Fin q =>
        averageLabelMarginal μ a
          - groupAverageVector (averageLabelMarginal μ) E a)
      (groupAverageVector (averageLabelMarginal μ) E) = 0 := by
  let w : Fin q → ℝ := fun a => averageLabelMarginal μ a
  let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
  let d : Fin q → ℝ := fun a => w a - v a
  have hdecomp : labelVectorL2Sq w = labelVectorL2Sq v + labelVectorL2Sq d := by
    simpa [w, v, d] using
      labelVectorL2Sq_average_eq_groupAverage_add_diff
        (μ := μ) hμ hm E hE hEc
  have hadd := labelVectorL2Sq_add_expand d v
  have hfun : (fun a : Fin q => d a + v a) = w := by
    funext a
    simp [d, w, v]
  rw [hfun] at hadd
  have hinner : labelInner d v = 0 := by linarith
  simpa [d, w, v] using hinner

lemma labelInner_average_groupAverage_eq_labelVectorL2Sq
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    labelInner (fun a : Fin q => averageLabelMarginal μ a)
      (groupAverageVector (averageLabelMarginal μ) E)
      = labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E) := by
  let w : Fin q → ℝ := fun a => averageLabelMarginal μ a
  let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
  let d : Fin q → ℝ := fun a => w a - v a
  have horth : labelInner d v = 0 := by
    simpa [d, w, v] using
      labelInner_average_sub_groupAverage_eq_zero (μ := μ) hμ hm E hE hEc
  have hsum : w = d + v := by
    funext a
    simp [d, w, v]
  calc
    labelInner w v = labelInner (d + v) v := by rw [hsum]
    _ = labelInner d v + labelInner v v := labelInner_add_left d v v
    _ = labelVectorL2Sq v := by
          rw [horth, zero_add, labelVectorL2Sq_eq_labelInner]

lemma sum_labelInner_marginalVector_groupAverage_eq
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    (∑ s : Fin m,
      labelInner (labelMarginalVector μ s)
        (groupAverageVector (averageLabelMarginal μ) E))
      = (m : ℝ) *
          labelVectorL2Sq (groupAverageVector (averageLabelMarginal μ) E) := by
  classical
  let w : Fin q → ℝ := fun a => averageLabelMarginal μ a
  let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
  have hsum : (∑ s : Fin m, labelInner (labelMarginalVector μ s) v)
      = labelInner (fun a : Fin q => ∑ s : Fin m, labelMarginal μ s a) v := by
    unfold labelInner labelMarginalVector
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_mul]
  have hfun : (fun a : Fin q => ∑ s : Fin m, labelMarginal μ s a)
      = fun a : Fin q => (m : ℝ) * w a := by
    funext a
    exact sum_labelMarginal_eq_mul_averageLabelMarginal μ hm a
  rw [hsum, hfun]
  have hscale : labelInner (fun a : Fin q => (m : ℝ) * w a) v
      = (m : ℝ) * labelInner w v := by
    unfold labelInner
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hscale]
  have hwv : labelInner w v = labelVectorL2Sq v := by
    simpa [w, v] using
      labelInner_average_groupAverage_eq_labelVectorL2Sq
        (μ := μ) hμ hm E hE hEc
  rw [hwv]

lemma labelInner_marginalVector_uniformLabelVector
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (s : Fin m) :
    labelInner (labelMarginalVector μ s) (uniformLabelVector q)
      = (q : ℝ)⁻¹ := by
  unfold labelInner labelMarginalVector uniformLabelVector
  calc
    (∑ a : Fin q, labelMarginal μ s a * (q : ℝ)⁻¹)
        = (∑ a : Fin q, labelMarginal μ s a) * (q : ℝ)⁻¹ :=
          (Finset.sum_mul _ _ _).symm
    _ = 1 * (q : ℝ)⁻¹ := by rw [hμ.marginal_sum s]
    _ = (q : ℝ)⁻¹ := one_mul _

lemma sum_labelInner_marginalVector_uniformLabelVector
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    (∑ s : Fin m,
      labelInner (labelMarginalVector μ s) (uniformLabelVector q))
      = (m : ℝ) * (q : ℝ)⁻¹ := by
  calc
    (∑ s : Fin m,
      labelInner (labelMarginalVector μ s) (uniformLabelVector q))
        = ∑ s : Fin m, (q : ℝ)⁻¹ := by
          apply Finset.sum_congr rfl
          intro s _
          exact labelInner_marginalVector_uniformLabelVector hμ s
    _ = (m : ℝ) * (q : ℝ)⁻¹ := by simp

lemma coordinateMarginalDeviationSq_eq_labelVectorL2Sq_sub_inv
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hq : 0 < q) (s : Fin m) :
    coordinateMarginalDeviationSq μ s
      = labelVectorL2Sq (labelMarginalVector μ s) - (q : ℝ)⁻¹ := by
  unfold coordinateMarginalDeviationSq
  rw [labelVectorL2DistSq_eq_vectorL2Sq, labelVectorL2Sq_sub_expand]
  change labelVectorL2Sq (labelMarginalVector μ s)
      + labelVectorL2Sq (uniformLabelVector q)
      - 2 * labelInner (labelMarginalVector μ s) (uniformLabelVector q)
    = labelVectorL2Sq (labelMarginalVector μ s) - (q : ℝ)⁻¹
  have hu : labelVectorL2Sq (uniformLabelVector q) = (q : ℝ)⁻¹ :=
    labelVectorL2Sq_uniformLabelVector hq
  have hinner : labelInner (labelMarginalVector μ s) (uniformLabelVector q)
      = (q : ℝ)⁻¹ :=
    labelInner_marginalVector_uniformLabelVector hμ s
  rw [hu, hinner]
  ring

lemma sum_coordinateMarginalDeviationSq_eq_sum_labelVectorL2Sq_sub
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hq : 0 < q) :
    (∑ s : Fin m, coordinateMarginalDeviationSq μ s)
      = (∑ s : Fin m, labelVectorL2Sq (labelMarginalVector μ s))
        - (m : ℝ) * (q : ℝ)⁻¹ := by
  calc
    (∑ s : Fin m, coordinateMarginalDeviationSq μ s)
        = ∑ s : Fin m,
            (labelVectorL2Sq (labelMarginalVector μ s) - (q : ℝ)⁻¹) := by
          apply Finset.sum_congr rfl
          intro s _
          exact coordinateMarginalDeviationSq_eq_labelVectorL2Sq_sub_inv hμ hq s
    _ = (∑ s : Fin m, labelVectorL2Sq (labelMarginalVector μ s))
          - ∑ s : Fin m, (q : ℝ)⁻¹ := by
          rw [Finset.sum_sub_distrib]
    _ = (∑ s : Fin m, labelVectorL2Sq (labelMarginalVector μ s))
          - (m : ℝ) * (q : ℝ)⁻¹ := by
          congr 1
          simp

lemma sum_labelVectorL2Sq_marginalVector_eq
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    (∑ s : Fin m, labelVectorL2Sq (labelMarginalVector μ s))
      = (m : ℝ) * (q : ℝ)⁻¹ + paperX0 μ E
        + (m : ℝ) * labelVectorL2Sq
            (fun a => groupAverageVector (averageLabelMarginal μ) E a
              - uniformLabelVector q a) := by
  have h1 := sum_coordinateMarginalDeviationSq_eq_sum_labelVectorL2Sq_sub
    (μ := μ) hμ hq
  have h2 := sum_coordinateMarginalDeviationSq_eq_paperX0_add
    (μ := μ) hμ hm hq E hE hEc
  linarith

lemma sum_marginal_normSq_ge
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    (m : ℝ) * (q : ℝ)⁻¹
      ≤ ∑ s : Fin m, labelVectorL2Sq (labelMarginalVector μ s) := by
  rw [sum_labelVectorL2Sq_marginalVector_eq hμ hm hq E hE hEc]
  have h0 := paperX0_nonneg μ E
  have h1 := labelVectorL2Sq_nonneg
    (fun a => groupAverageVector (averageLabelMarginal μ) E a
      - uniformLabelVector q a)
  have hm0 : 0 ≤ (m : ℝ) := by positivity
  nlinarith [mul_nonneg hm0 h1]

lemma labelVectorL2Sq_eq_zero_iff (v : Fin q → ℝ) :
    labelVectorL2Sq v = 0 ↔ v = 0 := by
  classical
  constructor
  · intro h
    funext a
    unfold labelVectorL2Sq at h
    have ha : (v a) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun b _ => sq_nonneg (v b))).mp h a (Finset.mem_univ a)
    exact sq_eq_zero_iff.mp ha
  · intro h
    subst v
    unfold labelVectorL2Sq
    simp

lemma sum_marginal_normSq_eq_iff
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    (∑ s : Fin m, labelVectorL2Sq (labelMarginalVector μ s))
        = (m : ℝ) * (q : ℝ)⁻¹
      ↔ paperX0 μ E = 0
        ∧ groupAverageVector (averageLabelMarginal μ) E
            = uniformLabelVector q := by
  have hid := sum_labelVectorL2Sq_marginalVector_eq
    (μ := μ) hμ hm hq E hE hEc
  have hx := paperX0_nonneg μ E
  have hnu := labelVectorL2Sq_nonneg
    (fun a => groupAverageVector (averageLabelMarginal μ) E a
      - uniformLabelVector q a)
  have hm0 : 0 ≤ (m : ℝ) := by positivity
  constructor
  · intro h
    rw [hid] at h
    have hx0 : paperX0 μ E = 0 := by nlinarith [hnu, mul_nonneg hm0 hnu]
    have hmnu : (m : ℝ) * labelVectorL2Sq
        (fun a => groupAverageVector (averageLabelMarginal μ) E a
          - uniformLabelVector q a) = 0 := by
      nlinarith [hx, hnu]
    have hnu0 : labelVectorL2Sq
        (fun a => groupAverageVector (averageLabelMarginal μ) E a
          - uniformLabelVector q a) = 0 := by
      exact (mul_eq_zero.mp hmnu).resolve_left (by exact_mod_cast hm.ne')
    have hfun := (labelVectorL2Sq_eq_zero_iff _).mp hnu0
    have hvu : groupAverageVector (averageLabelMarginal μ) E
        = uniformLabelVector q := by
      funext a
      have ha := congrFun hfun a
      exact sub_eq_zero.mp ha
    exact ⟨hx0, hvu⟩
  · rintro ⟨hx0, hvu⟩
    rw [hid, hx0, hvu]
    have hzero : labelVectorL2Sq
        (fun a => uniformLabelVector q a - uniformLabelVector q a) = 0 := by
      simp [labelVectorL2Sq]
    rw [hzero]
    ring

lemma HasUniformLabelMarginals.sum_marginal_normSq_eq
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (h : HasUniformLabelMarginals q μ) (hm : 0 < m) (hq : 0 < q)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    (∑ s : Fin m, labelVectorL2Sq (labelMarginalVector μ s))
      = (m : ℝ) * (q : ℝ)⁻¹ := by
  rw [sum_marginal_normSq_eq_iff hμ hm hq E hE hEc]
  refine ⟨h.paperX0_eq_zero hm hq E hE hEc, ?_⟩
  have havg : averageLabelMarginal μ = uniformLabelVector q := by
    funext a
    exact h.averageLabelMarginal_eq_uniform hm a
  rw [havg]
  exact groupAverageVector_uniformLabelVector hq E hE hEc

lemma labelMarginalInner_self (μ : (Fin m → Fin q) → ℝ) (s : Fin m) :
    labelMarginalInner μ s s
      = labelVectorL2Sq (labelMarginalVector μ s) := by
  unfold labelMarginalInner
  exact (labelVectorL2Sq_eq_labelInner _).symm

lemma labelMarginalInner_sq_le (μ : (Fin m → Fin q) → ℝ) (s t : Fin m) :
    (labelMarginalInner μ s t) ^ 2
      ≤ labelVectorL2Sq (labelMarginalVector μ s)
        * labelVectorL2Sq (labelMarginalVector μ t) := by
  unfold labelMarginalInner
  exact labelInner_sq_le _ _

lemma labelVectorL2Sq_marginalVector_le_sum
    (μ : (Fin m → Fin q) → ℝ) (s : Fin m) :
    labelVectorL2Sq (labelMarginalVector μ s)
      ≤ ∑ t : Fin m, labelVectorL2Sq (labelMarginalVector μ t) := by
  exact Finset.single_le_sum
    (fun t _ => labelVectorL2Sq_nonneg (labelMarginalVector μ t))
    (Finset.mem_univ s)

lemma HasUniformLabelMarginals.all_deviations_zero
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (h : HasUniformLabelMarginals q μ) (hm : 0 < m) (hq : 0 < q)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    paperX0 μ E = 0
      ∧ groupAverageGap (averageLabelMarginal μ) E = 0
      ∧ (∀ s : Fin m,
          labelMarginalGroupDeviation μ
            (groupAverageVector (averageLabelMarginal μ) E) s E = 0)
      ∧ groupAverageVector (averageLabelMarginal μ) E
          = uniformLabelVector q := by
  have hx0 : paperX0 μ E = 0 := h.paperX0_eq_zero hm hq E hE hEc
  refine ⟨hx0, h.groupAverageGap_eq_zero hm hq E hE hEc, ?_, ?_⟩
  · intro s
    exact paperX0_eq_zero_imp_groupDeviation_eq_zero E hx0 s
  · have havg : averageLabelMarginal μ = uniformLabelVector q := by
      funext a
      exact h.averageLabelMarginal_eq_uniform hm a
    rw [havg]
    exact groupAverageVector_uniformLabelVector hq E hE hEc

/-! ### Finite success probability for an arbitrary pair-relation family -/

def RelationFamilyGood (R : Fin m → Fin m → Fin q → Fin q → Prop)
    (c : Fin m → Fin q) : Prop :=
  ∀ i j : Fin m, i.val < j.val → R i j (c i) (c j)

noncomputable def successProb (R : Fin m → Fin m → Fin q → Fin q → Prop)
    (μ : (Fin m → Fin q) → ℝ) : ℝ := by
  classical
  exact ∑ c : Fin m → Fin q,
    if RelationFamilyGood R c then μ c else 0

lemma successProb_nonneg (R : Fin m → Fin m → Fin q → Fin q → Prop)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    0 ≤ successProb R μ := by
  classical
  unfold successProb
  apply Finset.sum_nonneg
  intro c _
  by_cases h : RelationFamilyGood R c <;> simp [h, hμ.1 c]

lemma successProb_le_one (R : Fin m → Fin m → Fin q → Fin q → Prop)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    successProb R μ ≤ 1 := by
  classical
  unfold successProb
  calc
    (∑ c : Fin m → Fin q,
        if RelationFamilyGood R c then μ c else 0)
        ≤ ∑ c : Fin m → Fin q, μ c := by
          apply Finset.sum_le_sum
          intro c _
          by_cases h : RelationFamilyGood R c <;> simp [h, hμ.1 c]
    _ = 1 := hμ.2

noncomputable def labelMapRelation {m : ℕ}
    (lam : Fin m → Fin q → Fin q) :
    Fin (m + 1) → Fin (m + 1) → Fin q → Fin q → Prop :=
  fun i j a b =>
    if h : i.val < j.val then
      lam ⟨j.val - 1, by omega⟩ a ≠ lam ⟨i.val, by omega⟩ b
    else True

noncomputable def labelMapSuccessProb {m : ℕ}
    (lam : Fin m → Fin q → Fin q)
    (μ : (Fin (m + 1) → Fin q) → ℝ) : ℝ :=
  successProb (labelMapRelation lam) μ

lemma labelMapSuccessProb_nonneg {m : ℕ}
    (lam : Fin m → Fin q → Fin q)
    {μ : (Fin (m + 1) → Fin q) → ℝ}
    (hμ : IsLabelLaw μ) :
    0 ≤ labelMapSuccessProb lam μ :=
  successProb_nonneg (labelMapRelation lam) hμ

lemma labelMapSuccessProb_le_one {m : ℕ}
    (lam : Fin m → Fin q → Fin q)
    {μ : (Fin (m + 1) → Fin q) → ℝ}
    (hμ : IsLabelLaw μ) :
    labelMapSuccessProb lam μ ≤ 1 :=
  successProb_le_one (labelMapRelation lam) hμ

lemma successProb_mono
    {R S : Fin m → Fin m → Fin q → Fin q → Prop}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (hRS : ∀ i j a b, R i j a b → S i j a b) :
    successProb R μ ≤ successProb S μ := by
  classical
  unfold successProb
  apply Finset.sum_le_sum
  intro c _
  by_cases hR : RelationFamilyGood R c
  · have hS : RelationFamilyGood S c := by
      intro i j hij
      exact hRS i j (c i) (c j) (hR i j hij)
    simp [hR, hS]
  · by_cases hS : RelationFamilyGood S c <;> simp [hR, hS, hμ.1 c]

lemma successProb_universal
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    successProb (fun _ _ _ _ => True) μ = 1 := by
  classical
  unfold successProb
  simp [RelationFamilyGood]
  exact hμ.2

noncomputable def uniformWordLaw (q m : ℕ) :
    (Fin m → Fin q) → ℝ :=
  fun _ => ((q : ℝ) ^ m)⁻¹

lemma isLabelLaw_uniformWordLaw {q m : ℕ} (hq : 0 < q) :
    IsLabelLaw (uniformWordLaw q m) := by
  classical
  constructor
  · intro x
    unfold uniformWordLaw
    positivity
  · unfold uniformWordLaw
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun]
    simp only [Fintype.card_fin, nsmul_eq_mul]
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hqm : (q : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hqm]
    exact Nat.cast_pow q m

noncomputable def relationAllowedCount
    (R : Fin m → Fin m → Fin q → Fin q → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter (fun c : Fin m → Fin q => RelationFamilyGood R c)).card

lemma successProb_uniformWordLaw (R : Fin m → Fin m → Fin q → Fin q → Prop)
    (hq : 0 < q) :
    successProb R (uniformWordLaw q m)
      = (relationAllowedCount R : ℝ) * ((q : ℝ) ^ m)⁻¹ := by
  classical
  unfold successProb uniformWordLaw relationAllowedCount
  rw [← Finset.sum_filter]
  rw [Finset.sum_const, nsmul_eq_mul]

lemma successProb_eq_sum_filter
    (R : Fin m → Fin m → Fin q → Fin q → Prop)
    (μ : (Fin m → Fin q) → ℝ) :
    successProb R μ
      = ∑ c ∈ (by
          classical
          exact Finset.univ.filter
            (fun c : Fin m → Fin q => RelationFamilyGood R c)), μ c := by
  classical
  unfold successProb
  rw [← Finset.sum_filter]

lemma successProb_eq_one_iff
    (R : Fin m → Fin m → Fin q → Fin q → Prop)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    successProb R μ = 1
      ↔ ∀ c : Fin m → Fin q, μ c ≠ 0 → RelationFamilyGood R c := by
  classical
  let S : Finset (Fin m → Fin q) :=
    Finset.univ.filter (fun c => RelationFamilyGood R c)
  have hsum : successProb R μ = ∑ c ∈ S, μ c := by
    dsimp [S]
    exact successProb_eq_sum_filter R μ
  constructor
  · intro h c hc
    by_contra hbad
    have hsumS : (∑ c ∈ S, μ c) = 1 := by rw [← hsum, h]
    have hsplit := Finset.sum_sdiff (Finset.subset_univ S)
      (f := fun c : Fin m → Fin q => μ c)
    have hcomp0 : (∑ x ∈ Finset.univ \ S, μ x) = 0 := by
      linarith [hsplit, hsumS, hμ.2]
    have hc_diff : c ∈ Finset.univ \ S := by
      simp [S, hbad]
    have hzero : μ c = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun x _ => hμ.1 x)).mp hcomp0 c hc_diff
    exact hc hzero
  · intro hgood
    have hcomp0 : (∑ x ∈ Finset.univ \ S, μ x) = 0 := by
      apply Finset.sum_eq_zero
      intro c hc
      have hcS : c ∉ S := by
        simpa [S] using hc
      by_contra hc0
      apply hcS
      dsimp [S]
      simp [hgood c hc0]
    have hsplit := Finset.sum_sdiff (Finset.subset_univ S)
      (f := fun c : Fin m → Fin q => μ c)
    rw [hsum]
    linarith [hsplit, hcomp0, hμ.2]

lemma labelMapSuccessProb_eq_one_iff {m : ℕ}
    (lam : Fin m → Fin q → Fin q)
    {μ : (Fin (m + 1) → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    labelMapSuccessProb lam μ = 1
      ↔ ∀ c : Fin (m + 1) → Fin q, μ c ≠ 0 →
          RelationFamilyGood (labelMapRelation lam) c :=
  successProb_eq_one_iff (labelMapRelation lam) hμ

lemma successProb_eq_zero_iff
    (R : Fin m → Fin m → Fin q → Fin q → Prop)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    successProb R μ = 0
      ↔ ∀ c : Fin m → Fin q, RelationFamilyGood R c → μ c = 0 := by
  classical
  let S : Finset (Fin m → Fin q) :=
    Finset.univ.filter (fun c => RelationFamilyGood R c)
  have hsum : successProb R μ = ∑ c ∈ S, μ c := by
    dsimp [S]
    exact successProb_eq_sum_filter R μ
  constructor
  · intro h c hc
    have hsum0 : (∑ c ∈ S, μ c) = 0 := by rw [← hsum, h]
    have hcS : c ∈ S := by
      dsimp [S]
      simp [hc]
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun x _ => hμ.1 x)).mp hsum0 c hcS
  · intro h
    rw [hsum]
    apply Finset.sum_eq_zero
    intro c hc
    have hgood : RelationFamilyGood R c := by
      dsimp [S] at hc
      simpa using hc
    exact h c hgood

lemma labelMapSuccessProb_eq_zero_iff {m : ℕ}
    (lam : Fin m → Fin q → Fin q)
    {μ : (Fin (m + 1) → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    labelMapSuccessProb lam μ = 0
      ↔ ∀ c : Fin (m + 1) → Fin q,
          RelationFamilyGood (labelMapRelation lam) c → μ c = 0 :=
  successProb_eq_zero_iff (labelMapRelation lam) hμ

lemma successProb_add
    (R : Fin m → Fin m → Fin q → Fin q → Prop)
    (μ ν : (Fin m → Fin q) → ℝ) :
    successProb R (μ + ν) = successProb R μ + successProb R ν := by
  classical
  unfold successProb
  simp only [Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : RelationFamilyGood R c <;> simp [h]

lemma successProb_smul
    (R : Fin m → Fin m → Fin q → Fin q → Prop)
    (a : ℝ) (μ : (Fin m → Fin q) → ℝ) :
    successProb R (fun c => a * μ c) = a * successProb R μ := by
  classical
  unfold successProb
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : RelationFamilyGood R c <;> simp [h]

lemma successProb_zero (R : Fin m → Fin m → Fin q → Fin q → Prop) :
    successProb R (fun _ => (0 : ℝ)) = 0 := by
  unfold successProb
  simp

noncomputable def graphLawProb
    (μ : (Fin m → Fin q) → ℝ)
    (R : PairRelations m (Fin q)) (H : SimpleGraph (Fin m)) : ℝ := by
  classical
  exact ∑ c : Fin m → Fin q,
    if GraphEvent R H c then μ c else 0

lemma graphLawProb_nonneg
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (R : PairRelations m (Fin q)) (H : SimpleGraph (Fin m)) :
    0 ≤ graphLawProb μ R H := by
  classical
  unfold graphLawProb
  apply Finset.sum_nonneg
  intro c _
  by_cases hc : GraphEvent R H c <;> simp [hc, hμ.1 c]

lemma graphLawProb_le_one
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (R : PairRelations m (Fin q)) (H : SimpleGraph (Fin m)) :
    graphLawProb μ R H ≤ 1 := by
  classical
  unfold graphLawProb
  calc
    (∑ c : Fin m → Fin q, if GraphEvent R H c then μ c else 0)
        ≤ ∑ c : Fin m → Fin q, μ c := by
          apply Finset.sum_le_sum
          intro c _
          by_cases hc : GraphEvent R H c <;> simp [hc, hμ.1 c]
    _ = 1 := hμ.2

lemma graphLawProb_top_eq_successProb
    (μ : (Fin m → Fin q) → ℝ) (R : PairRelations m (Fin q)) :
    graphLawProb μ R (⊤ : SimpleGraph (Fin m))
      = successProb (fun i j a b => (a, b) ∉ R i j) μ := by
  classical
  unfold graphLawProb successProb
  apply Finset.sum_congr rfl
  intro c _
  have hiff : GraphEvent R (⊤ : SimpleGraph (Fin m)) c
      ↔ RelationFamilyGood (fun i j a b => (a, b) ∉ R i j) c := by
    unfold GraphEvent RelationFamilyGood
    constructor
    · intro h i j hij
      have hne : i ≠ j := by
        intro hEq
        rw [hEq] at hij
        exact lt_irrefl _ hij
      exact h i j hij (by simpa using hne)
    · intro h i j hij hAdj
      exact h i j hij
  by_cases h : RelationFamilyGood (fun i j a b => (a, b) ∉ R i j) c
  · have hG := hiff.mpr h
    simp [h, hG]
  · have hG : ¬ GraphEvent R (⊤ : SimpleGraph (Fin m)) c :=
      fun hG => h (hiff.mp hG)
    simp [h, hG]

lemma graphLawProb_wordWeight
    (w : Fin q → ℝ) (R : PairRelations m (Fin q))
    (H : SimpleGraph (Fin m)) :
    graphLawProb (wordWeight w) R H = pGraph w R H := rfl

lemma graphLawProb_mono
    {μ : (Fin m → Fin q) → ℝ} (hμ : ∀ c, 0 ≤ μ c)
    {R : PairRelations m (Fin q)} {H H' : SimpleGraph (Fin m)}
    (hHH' : H ≤ H') :
    graphLawProb μ R H' ≤ graphLawProb μ R H := by
  classical
  unfold graphLawProb
  apply Finset.sum_le_sum
  intro c _
  by_cases hc : GraphEvent R H' c
  · have hcH : GraphEvent R H c := graphEvent_mono hHH' hc
    simp [hc, hcH]
  · by_cases hH : GraphEvent R H c <;> simp [hc, hH, hμ c]

lemma graphLawProb_bot
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (R : PairRelations m (Fin q)) :
    graphLawProb μ R (⊥ : SimpleGraph (Fin m)) = 1 := by
  classical
  unfold graphLawProb
  have hbot : ∀ c : Fin m → Fin q, GraphEvent R (⊥ : SimpleGraph (Fin m)) c :=
    fun c => graphEvent_bot R c
  simp [hbot, hμ.2]

lemma graphLawProb_add
    (R : PairRelations m (Fin q)) (H : SimpleGraph (Fin m))
    (μ ν : (Fin m → Fin q) → ℝ) :
    graphLawProb (μ + ν) R H
      = graphLawProb μ R H + graphLawProb ν R H := by
  classical
  unfold graphLawProb
  simp only [Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : GraphEvent R H c <;> simp [hc]

lemma graphLawProb_smul
    (R : PairRelations m (Fin q)) (H : SimpleGraph (Fin m))
    (a : ℝ) (μ : (Fin m → Fin q) → ℝ) :
    graphLawProb (fun c => a * μ c) R H = a * graphLawProb μ R H := by
  classical
  unfold graphLawProb
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : GraphEvent R H c <;> simp [hc]

lemma graphLawProb_sub
    (R : PairRelations m (Fin q)) (H : SimpleGraph (Fin m))
    (μ ν : (Fin m → Fin q) → ℝ) :
    graphLawProb (μ - ν) R H
      = graphLawProb μ R H - graphLawProb ν R H := by
  classical
  unfold graphLawProb
  simp only [Pi.sub_apply]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hc : GraphEvent R H c <;> simp [hc]

noncomputable def labelLawL1 (μ ν : (Fin m → Fin q) → ℝ) : ℝ :=
  ∑ c : Fin m → Fin q, |μ c - ν c|

lemma labelLawL1_nonneg (μ ν : (Fin m → Fin q) → ℝ) :
    0 ≤ labelLawL1 μ ν := by
  unfold labelLawL1
  exact Finset.sum_nonneg (fun c _ => abs_nonneg _)

lemma labelLawL1_self (μ : (Fin m → Fin q) → ℝ) :
    labelLawL1 μ μ = 0 := by
  simp [labelLawL1]

lemma labelLawL1_comm (μ ν : (Fin m → Fin q) → ℝ) :
    labelLawL1 μ ν = labelLawL1 ν μ := by
  unfold labelLawL1
  apply Finset.sum_congr rfl
  intro c _
  exact abs_sub_comm _ _

lemma labelLawL1_eq_zero_iff (μ ν : (Fin m → Fin q) → ℝ) :
    labelLawL1 μ ν = 0 ↔ μ = ν := by
  classical
  constructor
  · intro h
    funext c
    have hc : |μ c - ν c| = 0 := by
      unfold labelLawL1 at h
      exact (Finset.sum_eq_zero_iff_of_nonneg
        (fun c _ => abs_nonneg _)).mp h c (Finset.mem_univ c)
    exact sub_eq_zero.mp (abs_eq_zero.mp hc)
  · intro h
    subst ν
    exact labelLawL1_self μ

lemma labelLawL1_triangle (μ ν ξ : (Fin m → Fin q) → ℝ) :
    labelLawL1 μ ν ≤ labelLawL1 μ ξ + labelLawL1 ξ ν := by
  classical
  unfold labelLawL1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro c _
  calc
    |μ c - ν c| = |(μ c - ξ c) + (ξ c - ν c)| := by ring_nf
    _ ≤ |μ c - ξ c| + |ξ c - ν c| := abs_add_le _ _

lemma abs_graphLawProb_sub_le_labelLawL1
    (R : PairRelations m (Fin q)) (H : SimpleGraph (Fin m))
    (μ ν : (Fin m → Fin q) → ℝ) :
    |graphLawProb μ R H - graphLawProb ν R H| ≤ labelLawL1 μ ν := by
  classical
  rw [← graphLawProb_sub]
  unfold graphLawProb labelLawL1
  calc
    |∑ c : Fin m → Fin q,
        if GraphEvent R H c then (μ - ν) c else 0|
        ≤ ∑ c : Fin m → Fin q,
            |if GraphEvent R H c then (μ - ν) c else 0| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Fin m → Fin q, |μ c - ν c| := by
          apply Finset.sum_le_sum
          intro c _
          by_cases hc : GraphEvent R H c <;> simp [hc, Pi.sub_apply]

noncomputable def lawEventProb
    (μ : (Fin m → Fin q) → ℝ)
    (P : (Fin m → Fin q) → Prop) [DecidablePred P] : ℝ :=
  ∑ c : Fin m → Fin q, if P c then μ c else 0

lemma lawEventProb_nonneg (μ : (Fin m → Fin q) → ℝ)
    (P : (Fin m → Fin q) → Prop) [DecidablePred P]
    (hμ : ∀ c, 0 ≤ μ c) :
    0 ≤ lawEventProb μ P := by
  unfold lawEventProb
  apply Finset.sum_nonneg
  intro c _
  by_cases h : P c <;> simp [h, hμ c]

lemma lawEventProb_le_one (μ : (Fin m → Fin q) → ℝ)
    (P : (Fin m → Fin q) → Prop) [DecidablePred P]
    (hμ : IsLabelLaw μ) :
    lawEventProb μ P ≤ 1 := by
  unfold lawEventProb
  calc
    (∑ c : Fin m → Fin q, if P c then μ c else 0)
        ≤ ∑ c : Fin m → Fin q, μ c := by
          apply Finset.sum_le_sum
          intro c _
          by_cases h : P c <;> simp [h, hμ.1 c]
    _ = 1 := hμ.2

lemma lawEventProb_add (μ ν : (Fin m → Fin q) → ℝ)
    (P : (Fin m → Fin q) → Prop) [DecidablePred P] :
    lawEventProb (μ + ν) P
      = lawEventProb μ P + lawEventProb ν P := by
  unfold lawEventProb
  simp only [Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : P c <;> simp [h]

lemma lawEventProb_smul (a : ℝ) (μ : (Fin m → Fin q) → ℝ)
    (P : (Fin m → Fin q) → Prop) [DecidablePred P] :
    lawEventProb (fun c => a * μ c) P = a * lawEventProb μ P := by
  unfold lawEventProb
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : P c <;> simp [h]

lemma abs_lawEventProb_sub_le_labelLawL1
    (P : (Fin m → Fin q) → Prop) [DecidablePred P]
    (μ ν : (Fin m → Fin q) → ℝ) :
    |lawEventProb μ P - lawEventProb ν P| ≤ labelLawL1 μ ν := by
  classical
  unfold lawEventProb labelLawL1
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ c : Fin m → Fin q,
        ((if P c then μ c else 0) - (if P c then ν c else 0))|
        ≤ ∑ c : Fin m → Fin q,
            |(if P c then μ c else 0) - (if P c then ν c else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Fin m → Fin q, |μ c - ν c| := by
          apply Finset.sum_le_sum
          intro c _
          by_cases hc : P c <;> simp [hc]

lemma abs_labelMarginal_sub_le_labelLawL1
    (μ ν : (Fin m → Fin q) → ℝ) (s : Fin m) (a : Fin q) :
    |labelMarginal μ s a - labelMarginal ν s a| ≤ labelLawL1 μ ν := by
  classical
  unfold labelMarginal labelLawL1
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ c : Fin m → Fin q,
        ((if c s = a then μ c else 0) - (if c s = a then ν c else 0))|
        ≤ ∑ c : Fin m → Fin q,
            |(if c s = a then μ c else 0) - (if c s = a then ν c else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Fin m → Fin q, |μ c - ν c| := by
          apply Finset.sum_le_sum
          intro c _
          by_cases hc : c s = a <;> simp [hc]

lemma abs_labelMarginal2_sub_le_labelLawL1
    (μ ν : (Fin m → Fin q) → ℝ) (s t : Fin m) (a b : Fin q) :
    |labelMarginal2 μ s t a b - labelMarginal2 ν s t a b|
      ≤ labelLawL1 μ ν := by
  classical
  unfold labelMarginal2 labelLawL1
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ c : Fin m → Fin q,
        ((if c s = a ∧ c t = b then μ c else 0)
          - (if c s = a ∧ c t = b then ν c else 0))|
        ≤ ∑ c : Fin m → Fin q,
            |(if c s = a ∧ c t = b then μ c else 0)
              - (if c s = a ∧ c t = b then ν c else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Fin m → Fin q, |μ c - ν c| := by
          apply Finset.sum_le_sum
          intro c _
          by_cases hc : c s = a ∧ c t = b <;> simp [hc]
lemma abs_labelMarginal3_sub_le_labelLawL1
    (μ ν : (Fin m → Fin q) → ℝ) (s t u : Fin m) (a b c : Fin q) :
    |labelMarginal3 μ s t u a b c - labelMarginal3 ν s t u a b c|
      ≤ labelLawL1 μ ν := by
  classical
  unfold labelMarginal3 labelLawL1
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ x : Fin m → Fin q,
        ((if x s = a ∧ x t = b ∧ x u = c then μ x else 0)
          - (if x s = a ∧ x t = b ∧ x u = c then ν x else 0))|
        ≤ ∑ x : Fin m → Fin q,
            |(if x s = a ∧ x t = b ∧ x u = c then μ x else 0)
              - (if x s = a ∧ x t = b ∧ x u = c then ν x else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : Fin m → Fin q, |μ x - ν x| := by
          apply Finset.sum_le_sum
          intro x _
          by_cases hx : x s = a ∧ x t = b ∧ x u = c <;> simp [hx]
theorem inclusion_exclusion_law (μ : (Fin m → Fin q) → ℝ)
    (R : PairRelations m (Fin q)) :
    lawEventProb μ (GoodWord R)
      = ∑ T ∈ (allEdges m).powerset,
          (-1 : ℝ) ^ T.card * lawEventProb μ (BadAll R T) := by
  classical
  let E : Finset (Sym2 (Fin m)) := allEdges m
  let b : (Fin m → Fin q) → Sym2 (Fin m) → ℝ :=
    fun c e => if symBad R c e then (1 : ℝ) else 0
  have hind : ∀ c : Fin m → Fin q,
      (if GoodWord R c then (1 : ℝ) else 0)
        = ∏ e ∈ E, (1 - b c e) := by
    intro c
    by_cases hg : GoodWord R c
    · rw [if_pos hg]
      symm
      apply Finset.prod_eq_one
      intro e he
      have hnot := (goodWord_iff_no_symBad R c).mp hg e he
      simp [b, hnot]
    · rw [if_neg hg]
      have hnotall : ¬ ∀ e ∈ E, ¬ symBad R c e := by
        intro h
        exact hg ((goodWord_iff_no_symBad R c).mpr h)
      push_neg at hnotall
      obtain ⟨e, he, hbad⟩ := hnotall
      exact (Finset.prod_eq_zero he (by simp [b, hbad])).symm
  have hsum : lawEventProb μ (GoodWord R)
      = ∑ c : Fin m → Fin q, μ c *
          ∑ T ∈ E.powerset, (-1 : ℝ) ^ T.card * ∏ e ∈ T, b c e := by
    unfold lawEventProb
    apply Finset.sum_congr rfl
    intro c _
    calc
      (if GoodWord R c then μ c else 0)
          = μ c * (if GoodWord R c then (1 : ℝ) else 0) := by
            by_cases hg : GoodWord R c <;> simp [hg]
      _ = μ c * ∏ e ∈ E, (1 - b c e) := by rw [hind c]
      _ = μ c * ∑ T ∈ E.powerset,
            (-1 : ℝ) ^ T.card * ∏ e ∈ T, b c e := by
            rw [prod_one_sub_eq_sum_powerset]
  rw [hsum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  unfold lawEventProb
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hT : BadAll R T c
  · have hT' : ∀ e ∈ T, symBad R c e := hT
    have hprod : (∏ e ∈ T, b c e) = 1 :=
      Finset.prod_eq_one (fun e he => by
        have hs : symBad R c e := hT' e he
        simp [b, hs])
    rw [hprod, if_pos hT]
    ring
  · have hneg : ∃ e ∈ T, ¬ symBad R c e := by
      by_contra h
      apply hT
      intro e he
      by_contra hs
      exact h ⟨e, he, hs⟩
    obtain ⟨e, he, hbad⟩ := hneg
    have hb0 : b c e = 0 := by
      dsimp [b]
      rw [if_neg hbad]
    have hprod : (∏ e ∈ T, b c e) = 0 :=
      Finset.prod_eq_zero he hb0
    rw [hprod, if_neg hT]
    simp

lemma lawEventProb_constantRowLaw {m : ℕ} (hm : 0 < m) (w : Fin q → ℝ)
    (P : (Fin m → Fin q) → Prop) [DecidablePred P] :
    lawEventProb (constantRowLaw (m := m) w) P
      = ∑ a : Fin q,
          if P (fun _ : Fin m => a) then w a else 0 := by
  classical
  unfold lawEventProb
  calc
    (∑ x : Fin m → Fin q,
        if P x then constantRowLaw (m := m) w x else 0)
        = ∑ x : Fin m → Fin q, ∑ a : Fin q,
            if x = (fun _ : Fin m => a)
              then (if P (fun _ : Fin m => a) then w a else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hc : LabelRowIsConstant x
          · rcases hc with ⟨a, ha⟩
            have hx : x = (fun _ : Fin m => a) := by
              funext s
              exact ha s
            subst x
            rw [constantRowLaw_apply_of_constant (m := m) hm
              (w := w) (a := a) (x := fun _ : Fin m => a)
              (by intro s; rfl)]
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hb
              have hne : (fun _ : Fin m => a) ≠ (fun _ : Fin m => b) := by
                intro h
                exact hb (congrFun h ⟨0, hm⟩).symm
              simp [hne]
            · intro hnot
              exact absurd (Finset.mem_univ a) hnot
          · have h0 := constantRowLaw_apply_of_not_constant (m := m)
              (w := w) hc
            rw [h0]
            have hall : ∀ a : Fin q,
                x ≠ (fun _ : Fin m => a) := by
              intro a hxa
              apply hc
              refine ⟨a, ?_⟩
              intro s
              exact congrFun hxa s
            simp [hc, hall]
    _ = ∑ a : Fin q, ∑ x : Fin m → Fin q,
            if x = (fun _ : Fin m => a)
              then (if P (fun _ : Fin m => a) then w a else 0) else 0 :=
          Finset.sum_comm
    _ = ∑ a : Fin q,
          if P (fun _ : Fin m => a) then w a else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          simp

lemma successProb_eq_lawEventProb
    (R : Fin m → Fin m → Fin q → Fin q → Prop)
    (μ : (Fin m → Fin q) → ℝ) [DecidablePred (RelationFamilyGood R)] :
    successProb R μ = lawEventProb μ (RelationFamilyGood R) := by
  classical
  unfold successProb lawEventProb
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : RelationFamilyGood R c <;> simp [h]

lemma successProb_constantRowLaw {m : ℕ} (hm : 0 < m) (w : Fin q → ℝ)
    (R : Fin m → Fin m → Fin q → Fin q → Prop)
    [DecidablePred (RelationFamilyGood R)] :
    successProb R (constantRowLaw (m := m) w)
      = ∑ a : Fin q,
          if RelationFamilyGood R (fun _ : Fin m => a)
            then w a else 0 := by
  rw [successProb_eq_lawEventProb]
  exact lawEventProb_constantRowLaw hm w (RelationFamilyGood R)

lemma labelMapSuccessProb_constantRowLaw {m : ℕ} (hm : 0 < m)
    (w : Fin q → ℝ) (lam : Fin m → Fin q → Fin q)
    [DecidablePred (RelationFamilyGood (labelMapRelation lam))] :
    labelMapSuccessProb lam (constantRowLaw (m := m + 1) w)
      = ∑ a : Fin q,
          if RelationFamilyGood (labelMapRelation lam)
              (fun _ : Fin (m + 1) => a)
            then w a else 0 := by
  classical
  unfold labelMapSuccessProb
  exact successProb_constantRowLaw (Nat.succ_pos m) w (labelMapRelation lam)

lemma lawEventProb_GoodWord_eq_successProb
    (μ : (Fin m → Fin q) → ℝ) (R : PairRelations m (Fin q)) :
    lawEventProb μ (GoodWord R)
      = successProb (fun i j (a b : Fin q) => (a, b) ∈ R i j) μ := by
  classical
  unfold lawEventProb successProb
  apply Finset.sum_congr rfl
  intro c _
  have hiff : GoodWord R c
      ↔ RelationFamilyGood (fun i j (a b : Fin q) => (a, b) ∈ R i j) c := by
    unfold GoodWord RelationFamilyGood
    rfl
  by_cases hc : GoodWord R c
  · have hG := hiff.mp hc
    simp [hc, hG]
  · have hG : ¬ RelationFamilyGood
        (fun i j (a b : Fin q) => (a, b) ∈ R i j) c :=
      fun hG => hc (hiff.mpr hG)
    simp [hc, hG]

theorem inclusion_exclusion_successProb (μ : (Fin m → Fin q) → ℝ)
    (R : PairRelations m (Fin q)) :
    successProb (fun i j (a b : Fin q) => (a, b) ∈ R i j) μ
      = ∑ T ∈ (allEdges m).powerset,
          (-1 : ℝ) ^ T.card * lawEventProb μ (BadAll R T) := by
  rw [← lawEventProb_GoodWord_eq_successProb μ R]
  exact inclusion_exclusion_law μ R
lemma graphLawProb_eq_lawEventProb_edgeSet
    (μ : (Fin m → Fin q) → ℝ) (R : PairRelations m (Fin q))
    (H : SimpleGraph (Fin m)) :
    graphLawProb μ R H
      = lawEventProb μ (BadAll R (graphEdgeFinset H)) := by
  classical
  unfold graphLawProb lawEventProb
  apply Finset.sum_congr rfl
  intro c _
  have hiff : GraphEvent R H c ↔ BadAll R (graphEdgeFinset H) c := by
    rw [graphEvent_iff_symBad]
    constructor
    · intro h e he
      exact h e ((mem_graphEdgeFinset).mp he)
    · intro h e he
      exact h e ((mem_graphEdgeFinset).mpr he)
  by_cases hc : GraphEvent R H c
  · have hB := hiff.mp hc
    simp [hc, hB]
  · have hB : ¬ BadAll R (graphEdgeFinset H) c := fun hB => hc (hiff.mpr hB)
    simp [hc, hB]

lemma graphEvent_iff_badAll_graphEdgeFinset
    (R : PairRelations m (Fin q)) (H : SimpleGraph (Fin m))
    (c : Fin m → Fin q) :
    GraphEvent R H c ↔ BadAll R (graphEdgeFinset H) c := by
  rw [graphEvent_iff_symBad]
  constructor
  · intro h e he
    exact h e ((mem_graphEdgeFinset).mp he)
  · intro h e he
    exact h e ((mem_graphEdgeFinset).mpr he)

lemma graphLawProb_constantRowLaw {m : ℕ} (hm : 0 < m)
    (w : Fin q → ℝ) (R : PairRelations m (Fin q))
    (H : SimpleGraph (Fin m))
    [DecidablePred (fun c : Fin m → Fin q => GraphEvent R H c)] :
    graphLawProb (constantRowLaw (m := m) w) R H
      = ∑ a : Fin q,
          if GraphEvent R H (fun _ : Fin m => a) then w a else 0 := by
  classical
  rw [graphLawProb_eq_lawEventProb_edgeSet]
  rw [lawEventProb_constantRowLaw hm w (BadAll R (graphEdgeFinset H))]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : GraphEvent R H (fun _ : Fin m => a)
  · have hB := (graphEvent_iff_badAll_graphEdgeFinset R H _).mp h
    simp [h, hB]
  · have hB : ¬ BadAll R (graphEdgeFinset H) (fun _ : Fin m => a) :=
      fun hB => h ((graphEvent_iff_badAll_graphEdgeFinset R H _).mpr hB)
    simp [h, hB]

lemma graphEdgeFinset_top_eq_allEdges :
    graphEdgeFinset (⊤ : SimpleGraph (Fin m)) = allEdges m := by
  classical
  ext e
  rw [mem_graphEdgeFinset, mem_allEdges]
  simp [SimpleGraph.mem_edgeSet]

lemma graphLawProb_top_eq_lawEventProb_BadAll_allEdges
    (μ : (Fin m → Fin q) → ℝ) (R : PairRelations m (Fin q)) :
    graphLawProb μ R (⊤ : SimpleGraph (Fin m))
      = lawEventProb μ (BadAll R (allEdges m)) := by
  rw [graphLawProb_eq_lawEventProb_edgeSet, graphEdgeFinset_top_eq_allEdges]

noncomputable def graphOfEdgeFinset (T : Finset (Sym2 (Fin m))) :
    SimpleGraph (Fin m) :=
  SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin m)))

lemma graphEdgeFinset_graphOfEdgeFinset (T : Finset (Sym2 (Fin m)))
    (hT : T ⊆ allEdges m) :
    graphEdgeFinset (graphOfEdgeFinset T) = T := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_graphEdgeFinset, graphOfEdgeFinset, SimpleGraph.mem_edgeSet,
      SimpleGraph.fromEdgeSet_adj]
    constructor
    · intro h
      simpa using h.1
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h
      · have hmem := hT h
        rw [mem_allEdges, Sym2.mk_isDiag_iff] at hmem
        exact hmem

lemma inclusion_exclusion_successProb_graph
    (μ : (Fin m → Fin q) → ℝ) (R : PairRelations m (Fin q)) :
    successProb (fun i j (a b : Fin q) => (a, b) ∈ R i j) μ
      = ∑ T ∈ (allEdges m).powerset,
          (-1 : ℝ) ^ T.card *
            graphLawProb μ R (graphOfEdgeFinset T) := by
  rw [inclusion_exclusion_successProb]
  apply Finset.sum_congr rfl
  intro T hT
  have hsub : T ⊆ allEdges m := by
    simpa using (Finset.mem_powerset.mp hT)
  rw [show lawEventProb μ (BadAll R T)
      = graphLawProb μ R (graphOfEdgeFinset T) by
    rw [graphLawProb_eq_lawEventProb_edgeSet,
      graphEdgeFinset_graphOfEdgeFinset T hsub]]

lemma graphLawProb_anti_relation
    {μ : (Fin m → Fin q) → ℝ} (hμ : ∀ c, 0 ≤ μ c)
    {R S : PairRelations m (Fin q)}
    (hRS : ∀ i j, R i j ⊆ S i j) (H : SimpleGraph (Fin m)) :
    graphLawProb μ S H ≤ graphLawProb μ R H := by
  classical
  unfold graphLawProb
  apply Finset.sum_le_sum
  intro c _
  by_cases hS : GraphEvent S H c
  · have hR : GraphEvent R H c := by
      intro i j hij hadj
      have hnot := hS i j hij hadj
      intro hmem
      exact hnot (hRS i j hmem)
    simp [hS, hR]
  · by_cases hR : GraphEvent R H c <;> simp [hS, hR, hμ c]

noncomputable def relationPalette
    (R : Fin m → Fin m → Fin q → Fin q → Prop) : Palette m (Fin q) := by
  classical
  exact { allowed := Finset.univ.filter (fun c : Fin m → Fin q =>
      RelationFamilyGood R c) }

lemma relationPalette_density_eq_successProb
    (R : Fin m → Fin m → Fin q → Fin q → Prop) (hq : 0 < q) :
    (relationPalette R).density
      = successProb R (uniformWordLaw q m) := by
  rw [successProb_uniformWordLaw R hq]
  unfold Palette.density relationAllowedCount
  simp [relationPalette, div_eq_mul_inv]

noncomputable def labelMapPalette {m : ℕ}
    (lam : Fin m → Fin q → Fin q) : Palette (m + 1) (Fin q) :=
  relationPalette (labelMapRelation lam)

noncomputable def powerLabelMap
    (p : Equiv.Perm (Fin q)) (m : ℕ) :
    Fin m → Fin q → Fin q :=
  fun s z => p^[s.val] z

lemma labelMapPalette_density_eq_successProb {m : ℕ}
    (lam : Fin m → Fin q → Fin q)
    (hq : 0 < q) :
    (labelMapPalette lam).density
      = labelMapSuccessProb lam (uniformWordLaw q (m + 1)) := by
  exact relationPalette_density_eq_successProb (labelMapRelation lam) hq

lemma relationFamilyGood_labelMapRelation_iff {m : ℕ} (hm : 0 < m)
    (lam : Fin m → Fin q → Fin q) (c : Fin (m + 1) → Fin q) :
    RelationFamilyGood (labelMapRelation lam) c
      ↔ ∀ i j : Fin (m + 1), i.val < j.val →
          (fun s z => if h : s < m then lam ⟨s, h⟩ z else lam ⟨0, hm⟩ z)
              (j.val - 1) (c i)
            ≠ (fun s z => if h : s < m then lam ⟨s, h⟩ z else lam ⟨0, hm⟩ z)
              i.val (c j) := by
  unfold RelationFamilyGood labelMapRelation
  constructor
  · intro h i j hij
    have hi : i.val < m := by
      have := j.isLt
      omega
    have hj : j.val - 1 < m := by
      have := j.isLt
      omega
    have := h i j hij
    simpa [hij, hi, hj] using this
  · intro h i j hij
    have hi : i.val < m := by
      have := j.isLt
      omega
    have hj : j.val - 1 < m := by
      have := j.isLt
      omega
    have := h i j hij
    simpa [hij, hi, hj] using this

lemma labelMapPalette_eq_labelPalette {m : ℕ} (hm : 0 < m)
    (lam : Fin m → Fin q → Fin q) :
    labelMapPalette lam
      = labelPalette (m + 1) q
          (fun s z => if h : s < m then lam ⟨s, h⟩ z else lam ⟨0, hm⟩ z) := by
  classical
  unfold labelMapPalette labelPalette relationPalette labelAllowed
  congr 1
  apply Finset.ext
  intro c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact relationFamilyGood_labelMapRelation_iff hm lam c

theorem labelMapPalette_density_le_uniformTuránDensity {m q : ℕ} (hm : 0 < m)
    (hq : 1 ≤ q) (hk : 4 ≤ m + 1)
    (lam : Fin m → Fin q → Fin q)
    {β : Type*} [Fintype β] [DecidableEq β]
    (F : SimpleGraph β) (hcolor : ¬ F.Colorable q) :
    (labelMapPalette lam).density
      ≤ uniformTuránDensity (m + 1) (suspension F (m + 1)) := by
  rw [labelMapPalette_eq_labelPalette hm lam]
  exact labelPalette_density_le_uniformTuránDensity hk hq
    (fun s z => if h : s < m then lam ⟨s, h⟩ z else lam ⟨0, hm⟩ z)
    F hcolor

theorem labelMapSuccessProb_uniform_le_uniformTuránDensity {m q : ℕ} (hm : 0 < m)
    (hq : 1 ≤ q) (hk : 4 ≤ m + 1)
    (lam : Fin m → Fin q → Fin q)
    {β : Type*} [Fintype β] [DecidableEq β]
    (F : SimpleGraph β) (hcolor : ¬ F.Colorable q) :
    labelMapSuccessProb lam (uniformWordLaw q (m + 1))
      ≤ uniformTuránDensity (m + 1) (suspension F (m + 1)) := by
  have hq0 : 0 < q := by omega
  rw [← labelMapPalette_density_eq_successProb lam hq0]
  exact labelMapPalette_density_le_uniformTuránDensity hm hq hk lam F hcolor

lemma labelMapPalette_density_nonneg {m : ℕ}
    (lam : Fin m → Fin q → Fin q) (hq : 0 < q) :
    0 ≤ (labelMapPalette lam).density := by
  rw [labelMapPalette_density_eq_successProb lam hq]
  exact labelMapSuccessProb_nonneg lam (isLabelLaw_uniformWordLaw hq)

lemma labelMapPalette_density_le_one {m : ℕ}
    (lam : Fin m → Fin q → Fin q) (hq : 0 < q) :
    (labelMapPalette lam).density ≤ 1 := by
  rw [labelMapPalette_density_eq_successProb lam hq]
  exact labelMapSuccessProb_le_one lam (isLabelLaw_uniformWordLaw hq)

/-- Success probability for an arbitrary joint law on words of length `m+1`
under a fixed family of label maps.  This agrees with the palette density
when `μ` is the uniform word law, but it is not the i.i.d.-row density
`rowGaugeDensity` of `lem:local`; that density is defined below. -/
noncomputable def labelLawDensity {m : ℕ}
    (lam : Fin m → Fin q → Fin q)
    (μ : (Fin (m + 1) → Fin q) → ℝ) : ℝ :=
  labelMapSuccessProb lam μ

lemma labelLawDensity_nonneg {m : ℕ}
    (lam : Fin m → Fin q → Fin q)
    {μ : (Fin (m + 1) → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    0 ≤ labelLawDensity lam μ :=
  labelMapSuccessProb_nonneg lam hμ

lemma labelLawDensity_le_one {m : ℕ}
    (lam : Fin m → Fin q → Fin q)
    {μ : (Fin (m + 1) → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    labelLawDensity lam μ ≤ 1 :=
  labelMapSuccessProb_le_one lam hμ

lemma IsLabelLaw.eq_constantRowLaw_of_nonconstantRowMass_eq_zero
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hR : nonconstantRowMass μ = 0) :
    μ = constantRowLaw (m := m) (averageLabelMarginal μ) := by
  classical
  have hzero_nonconst : ∀ y : Fin m → Fin q,
      ¬ LabelRowIsConstant y → μ y = 0 := by
    intro y hy
    unfold nonconstantRowMass at hR
    have hterm : ∀ t : Fin m → Fin q,
        0 ≤ (if LabelRowIsConstant t then (0 : ℝ) else μ t) := by
      intro t
      by_cases ht : LabelRowIsConstant t <;> simp [ht, hμ.1 t]
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hterm t)).mp hR y (Finset.mem_univ y)
    simpa [hy] using h0
  funext x
  by_cases hx : LabelRowIsConstant x
  · rcases hx with ⟨a, ha⟩
    have hxa : x = fun _ => a := by
      funext s
      exact ha s
    subst x
    have hmarg : ∀ s : Fin m,
        labelMarginal μ s a = μ (fun _ : Fin m => a) := by
      intro s
      unfold labelMarginal
      rw [Finset.sum_eq_single (fun _ : Fin m => a)]
      · simp
      · intro y _ hy
        by_cases hys : y s = a
        · have hync : ¬ LabelRowIsConstant y := by
            intro hyc
            rcases hyc with ⟨b, hb⟩
            apply hy
            funext t
            have hbs := hb s
            have hbt := hb t
            exact hbt.trans (hbs.symm.trans hys)
          simp [hys, hzero_nonconst y hync]
        · simp [hys]
      · intro hnot
        exact absurd (Finset.mem_univ (fun _ : Fin m => a)) hnot
    rw [constantRowLaw_apply_of_constant (w := averageLabelMarginal μ) hm
      (a := a) (x := fun _ : Fin m => a) (by intro s; rfl)]
    unfold averageLabelMarginal
    rw [show (∑ s : Fin m, labelMarginal μ s a)
        = ∑ s : Fin m, μ (fun _ : Fin m => a) by
      apply Finset.sum_congr rfl
      intro s _
      exact hmarg s]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp [hm0]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · have hμx := hzero_nonconst x hx
    rw [hμx]
    have hconst := constantRowLaw_apply_of_not_constant (m := m)
      (w := averageLabelMarginal μ) hx
    exact hconst.symm

lemma IsLabelLaw.nonconstantRowMass_eq_zero_iff
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m) :
    nonconstantRowMass μ = 0
      ↔ μ = constantRowLaw (m := m) (averageLabelMarginal μ) := by
  constructor
  · exact hμ.eq_constantRowLaw_of_nonconstantRowMass_eq_zero hm
  · intro h
    rw [h]
    exact nonconstantRowMass_constantRowLaw hm (averageLabelMarginal μ)

/-- The conclusion of `lem:local` in the form used after the window argument,
with `O_k(h)` absorbed into every positive `ε`. -/
noncomputable def rowGaugeGood {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (C : Fin (m + 1) → (Fin m → Fin q)) : Prop :=
  ∀ i j : Fin (m + 1), ∀ _hij : i.val < j.val,
    C j ⟨i.val, by omega⟩
      ≠ ((P ⟨i.val, by omega⟩)⁻¹ * P ⟨j.val - 1, by omega⟩)
          (C i ⟨j.val - 1, by omega⟩)

noncomputable def rowGaugeConstGood {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (a : Fin (m + 1) → Fin q) : Prop :=
  ∀ i j : Fin (m + 1), ∀ _hij : i.val < j.val,
    a j ≠ ((P ⟨i.val, by omega⟩)⁻¹ * P ⟨j.val - 1, by omega⟩) (a i)

lemma rowGaugeGood_constWord {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q)) (a : Fin (m + 1) → Fin q) :
    rowGaugeGood P (fun j : Fin (m + 1) => fun _ : Fin m => a j)
      ↔ rowGaugeConstGood P a := by
  unfold rowGaugeGood rowGaugeConstGood
  rfl

noncomputable def rowGaugeDensity {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ) : ℝ := by
  classical
  exact eventProb μ (rowGaugeGood P)

lemma rowGaugeDensity_nonneg {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    0 ≤ rowGaugeDensity P μ := by
  classical
  unfold rowGaugeDensity
  exact eventProb_nonneg hμ.1 _

lemma rowGaugeDensity_le_one {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    rowGaugeDensity P μ ≤ 1 := by
  classical
  unfold rowGaugeDensity
  exact eventProb_le_one hμ _

/-- The good-edge event: every edge of `H` satisfies the strict inequality
`eq:gauge`.  This is the complement of the all-bad event only for a single
edge, so it is not the paper's `p_μ(H)` in general. -/
noncomputable def rowGaugeGraphGood {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (H : SimpleGraph (Fin (m + 1)))
    (C : Fin (m + 1) → (Fin m → Fin q)) : Prop :=
  ∀ i j : Fin (m + 1), ∀ _hij : i.val < j.val,
    H.Adj i j →
      C j ⟨i.val, by omega⟩
        ≠ ((P ⟨i.val, by omega⟩)⁻¹ * P ⟨j.val - 1, by omega⟩)
            (C i ⟨j.val - 1, by omega⟩)

noncomputable def rowGaugeGraphProb {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ)
    (H : SimpleGraph (Fin (m + 1))) : ℝ := by
  classical
  exact eventProb μ (rowGaugeGraphGood P H)

lemma rowGaugeGraphProb_top {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ) :
    rowGaugeGraphProb P μ ⊤ = rowGaugeDensity P μ := by
  classical
  unfold rowGaugeGraphProb rowGaugeDensity
  congr 1
  funext C
  apply propext
  unfold rowGaugeGraphGood rowGaugeGood
  constructor
  · intro h i j hij
    have hne : i ≠ j := by
      intro hEq
      rw [hEq] at hij
      exact lt_irrefl _ hij
    exact h i j hij (by simpa [SimpleGraph.top_adj] using hne)
  · intro h i j hij _
    exact h i j hij

lemma rowGaugeGraphProb_nonneg {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (H : SimpleGraph (Fin (m + 1))) :
    0 ≤ rowGaugeGraphProb P μ H := by
  classical
  unfold rowGaugeGraphProb
  exact eventProb_nonneg hμ.1 _

lemma rowGaugeGraphProb_le_one {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (H : SimpleGraph (Fin (m + 1))) :
    rowGaugeGraphProb P μ H ≤ 1 := by
  classical
  unfold rowGaugeGraphProb
  exact eventProb_le_one hμ _

lemma rowGaugeGraphProb_anti {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    {H H' : SimpleGraph (Fin (m + 1))} (hHH' : H ≤ H') :
    rowGaugeGraphProb P μ H' ≤ rowGaugeGraphProb P μ H := by
  classical
  unfold rowGaugeGraphProb
  apply eventProb_mono hμ.1
  intro C hC i j hij hAdj
  exact hC i j hij (hHH' hAdj)

lemma rowGaugeGraphProb_bot {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    rowGaugeGraphProb P μ (⊥ : SimpleGraph (Fin (m + 1))) = 1 := by
  classical
  unfold rowGaugeGraphProb
  have hcongr : eventProb μ (rowGaugeGraphGood P (⊥ : SimpleGraph (Fin (m + 1))))
      = eventProb μ (fun _ : Fin (m + 1) → (Fin m → Fin q) => True) := by
    apply eventProb_congr
    intro C
    constructor
    · intro _
      trivial
    · intro _ i j hij hAdj
      exact absurd hAdj (by simp)
  rw [hcongr]
  have hcompl := eventProb_compl (μ := μ) hμ
    (fun _ : Fin (m + 1) → (Fin m → Fin q) => False)
  simpa [eventProb] using hcompl

/-- The all-bad-edge event, i.e. the paper's `p_μ(H)`: every edge of `H`
instead satisfies the forbidden equality of `eq:gauge`. -/
noncomputable def rowGaugeBadEvent {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (H : SimpleGraph (Fin (m + 1)))
    (C : Fin (m + 1) → (Fin m → Fin q)) : Prop :=
  ∀ i j : Fin (m + 1), ∀ _hij : i.val < j.val,
    H.Adj i j →
      C j ⟨i.val, by omega⟩
        = ((P ⟨i.val, by omega⟩)⁻¹ * P ⟨j.val - 1, by omega⟩)
            (C i ⟨j.val - 1, by omega⟩)

noncomputable def rowGaugeBadProb {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ)
    (H : SimpleGraph (Fin (m + 1))) : ℝ := by
  classical
  exact eventProb μ (rowGaugeBadEvent P H)

lemma rowGaugeBadProb_nonneg {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (H : SimpleGraph (Fin (m + 1))) :
    0 ≤ rowGaugeBadProb P μ H := by
  classical
  unfold rowGaugeBadProb
  exact eventProb_nonneg hμ.1 _

lemma rowGaugeBadProb_le_one {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (H : SimpleGraph (Fin (m + 1))) :
    rowGaugeBadProb P μ H ≤ 1 := by
  classical
  unfold rowGaugeBadProb
  exact eventProb_le_one hμ _

lemma rowGaugeBadProb_anti {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    {H H' : SimpleGraph (Fin (m + 1))} (hHH' : H ≤ H') :
    rowGaugeBadProb P μ H' ≤ rowGaugeBadProb P μ H := by
  classical
  unfold rowGaugeBadProb
  apply eventProb_mono hμ.1
  intro C hC i j hij hAdj
  exact hC i j hij (hHH' hAdj)

lemma rowGaugeBadProb_bot {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) :
    rowGaugeBadProb P μ (⊥ : SimpleGraph (Fin (m + 1))) = 1 := by
  classical
  unfold rowGaugeBadProb
  have hcongr :
      eventProb μ (rowGaugeBadEvent P (⊥ : SimpleGraph (Fin (m + 1))))
        = eventProb μ (fun _ : Fin (m + 1) → (Fin m → Fin q) => True) := by
    apply eventProb_congr
    intro C
    constructor
    · intro _
      trivial
    · intro _ i j hij hAdj
      exact absurd hAdj (by simp)
  rw [hcongr]
  have hcompl := eventProb_compl (μ := μ) hμ
    (fun _ : Fin (m + 1) → (Fin m → Fin q) => False)
  simpa [eventProb] using hcompl

lemma abs_labelInner_permuted_le_labelVectorL2Sq {q : ℕ}
    (d : Fin q → ℝ) (σ : Equiv.Perm (Fin q)) :
    |labelInner d (permuteLabelVector σ d)| ≤ labelVectorL2Sq d := by
  apply abs_le_of_sq_le_sq _ (labelVectorL2Sq_nonneg d)
  have h := labelInner_sq_le d (permuteLabelVector σ d)
  simpa [labelVectorL2Sq_permuteLabelVector σ d, sq] using h

lemma labelInner_eq_zero_of_groupConstant_zeroGroupSums
    (g d : Fin q → ℝ) (E : Finset (Fin q))
    (hconst : GroupConstantOn g E)
    (hE0 : (∑ a ∈ E, d a) = 0)
    (hEc0 : (∑ a ∈ Finset.univ \ E, d a) = 0) :
    labelInner g d = 0 := by
  classical
  rcases hconst with ⟨cE, cO, hEval, hOval⟩
  have hEc0' : (∑ a ∈ Eᶜ, d a) = 0 := by
    simpa [Finset.compl_eq_univ_sdiff] using hEc0
  unfold labelInner
  calc
    (∑ a : Fin q, g a * d a)
        = (∑ a ∈ E, g a * d a) + ∑ a ∈ Eᶜ, g a * d a := by
          rw [Finset.sum_add_sum_compl]
    _ = (∑ a ∈ E, cE * d a) + ∑ a ∈ Eᶜ, cO * d a := by
          congr 1
          · apply Finset.sum_congr rfl
            intro a ha
            rw [hEval a ha]
          · apply Finset.sum_congr rfl
            intro a ha
            have han : a ∉ E := by simpa using ha
            rw [hOval a han]
    _ = cE * (∑ a ∈ E, d a) + cO * (∑ a ∈ Eᶜ, d a) := by
          rw [Finset.mul_sum, Finset.mul_sum]
    _ = 0 := by rw [hE0, hEc0']; ring

noncomputable def gaugePerm {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (i j : Fin (m + 1)) (hij : i.val < j.val) : Equiv.Perm (Fin q) :=
  (P ⟨i.val, by omega⟩)⁻¹ * P ⟨j.val - 1, by omega⟩

noncomputable def singleEdgeGraph {m : ℕ}
    (i j : Fin (m + 1)) (hij : i.val < j.val) :
    SimpleGraph (Fin (m + 1)) where
  Adj u v := (u = i ∧ v = j) ∨ (u = j ∧ v = i)
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : i = j := h1.symm.trans h2
      exact (ne_of_lt hij) (congrArg Fin.val this)
    · have : j = i := h1.symm.trans h2
      exact (ne_of_lt hij) (congrArg Fin.val this.symm)⟩

noncomputable def splitIJEquiv {m q : ℕ}
    (i j : Fin (m + 1)) (hij : i.val < j.val) :
    (Fin (m + 1) → Fin q)
      ≃ (Fin q × Fin q) ×
          ({t : Fin (m + 1) // t ≠ i ∧ t ≠ j} → Fin q) where
  toFun a := ((a i, a j), fun t => a t.1)
  invFun x := fun t =>
    if h1 : t = i then x.1.1
    else if h2 : t = j then x.1.2
    else x.2 ⟨t, h1, h2⟩
  left_inv a := by
    have hji : j ≠ i :=
      fun h => (ne_of_lt hij) (congrArg Fin.val h).symm
    funext t
    by_cases h1 : t = i
    · simp [h1]
    · by_cases h2 : t = j
      · subst t
        simp [hji]
      · simp [h1, h2]
  right_inv x := by
    rcases x with ⟨⟨x, y⟩, r⟩
    have hne : i ≠ j := fun h => (ne_of_lt hij) (congrArg Fin.val h)
    have hne' : j ≠ i := hne.symm
    apply Prod.ext
    · apply Prod.ext
      · simp
      · simp [hne']
    · funext t
      have ht1 : t.1 ≠ i := t.2.1
      have ht2 : t.1 ≠ j := t.2.2
      simp [ht1, ht2]

lemma prod_eq_splitIJ {m q : ℕ}
    (i j : Fin (m + 1)) (hij : i.val < j.val)
    (w : Fin q → ℝ) (a : Fin (m + 1) → Fin q) :
    (∏ t : Fin (m + 1), w (a t))
      = w (a i) * w (a j) *
          ∏ t : {t : Fin (m + 1) // t ≠ i ∧ t ≠ j}, w (a t.1) := by
  classical
  let f : Fin (m + 1) → ℝ := fun t => w (a t)
  let S := {t : Fin (m + 1) // t ≠ i ∧ t ≠ j}
  have hji : j ≠ i :=
    fun h => (ne_of_lt hij) (congrArg Fin.val h).symm
  have h1 := Finset.mul_prod_erase (s := Finset.univ) (f := f)
    (a := i) (Finset.mem_univ i)
  have h2 := Finset.mul_prod_erase (s := Finset.univ.erase i) (f := f)
    (a := j) (by simp [hji])
  have hsub : (∏ x ∈ (Finset.univ.erase i).erase j, f x)
      = ∏ t : S, f t.1 := by
    apply Finset.prod_subtype
    intro x
    simp [Finset.mem_erase, and_comm, and_left_comm, and_assoc]
  rw [← h1, ← h2, hsub]
  dsimp [f]
  ring

lemma prod_splitIJ_equiv_symm {m q : ℕ}
    (i j : Fin (m + 1)) (hij : i.val < j.val)
    (w : Fin q → ℝ) (u v : Fin q)
    (r : {t : Fin (m + 1) // t ≠ i ∧ t ≠ j} → Fin q) :
    (∏ t : Fin (m + 1),
        w ((splitIJEquiv (q := q) i j hij).symm ((u, v), r) t))
      = w u * w v *
          ∏ t : {t : Fin (m + 1) // t ≠ i ∧ t ≠ j}, w (r t) := by
  classical
  let e := splitIJEquiv (q := q) i j hij
  let x : (Fin q × Fin q) ×
      ({t : Fin (m + 1) // t ≠ i ∧ t ≠ j} → Fin q) := ((u, v), r)
  let a := e.symm x
  have hx : e a = x := e.apply_symm_apply x
  have hi : a i = u := by
    have h := congrArg (fun z : (Fin q × Fin q) ×
      ({t : Fin (m + 1) // t ≠ i ∧ t ≠ j} → Fin q) => z.1.1) hx
    simpa [a, e, splitIJEquiv, x] using h
  have hj : a j = v := by
    have h := congrArg (fun z : (Fin q × Fin q) ×
      ({t : Fin (m + 1) // t ≠ i ∧ t ≠ j} → Fin q) => z.1.2) hx
    simpa [a, e, splitIJEquiv, x] using h
  have hr : ∀ t : {t : Fin (m + 1) // t ≠ i ∧ t ≠ j},
      a t.1 = r t := by
    intro t
    have h := congrFun (congrArg (fun z : (Fin q × Fin q) ×
      ({t : Fin (m + 1) // t ≠ i ∧ t ≠ j} → Fin q) => z.2) hx) t
    simpa [a, e, splitIJEquiv, x] using h
  change (∏ t : Fin (m + 1), w (a t)) = _
  rw [prod_eq_splitIJ i j hij w a, hi, hj]
  congr 1
  exact Finset.prod_congr rfl (fun t _ => by rw [hr t])

lemma eventProb_singleEdge_eq_sum {m q : ℕ}
    (i j : Fin (m + 1)) (hij : i.val < j.val)
    (g : Equiv.Perm (Fin q)) (w : Fin q → ℝ)
    (hw : (∑ z : Fin q, w z) = 1) :
    (by
      classical
      exact eventProb w
        (fun a : Fin (m + 1) → Fin q => a j = g (a i)))
      = ∑ z : Fin q, w z * w (g z) := by
  classical
  let S := {t : Fin (m + 1) // t ≠ i ∧ t ≠ j}
  let e := splitIJEquiv (q := q) i j hij
  have hsum_equiv :
      (∑ a : Fin (m + 1) → Fin q,
          if a j = g (a i) then ∏ t, w (a t) else 0)
        = ∑ x : (Fin q × Fin q) × (S → Fin q),
            (if x.1.2 = g x.1.1
              then ∏ t, w ((e.symm x) t) else 0) := by
    apply Fintype.sum_equiv e
    intro a
    rw [e.symm_apply_apply a]
    rfl
  have hprod : (∑ r : S → Fin q, ∏ t : S, w (r t)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hw]
  unfold eventProb wordWeight
  rw [hsum_equiv]
  simp_rw [Fintype.sum_prod_type]
  trans (∑ u : Fin q, ∑ v : Fin q,
      (if v = g u then w u * w v else 0))
  · apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v = g u
    · rw [if_pos hv]
      calc
        (∑ r : S → Fin q,
            (if v = g u then ∏ t, w (e.symm ((u, v), r) t) else 0))
            = ∑ r : S → Fin q,
                w u * w v * ∏ t : S, w (r t) := by
              apply Finset.sum_congr rfl
              intro r _
              rw [if_pos hv, prod_splitIJ_equiv_symm i j hij w u v r]
        _ = w u * w v * (∑ r : S → Fin q, ∏ t : S, w (r t)) := by
              rw [Finset.mul_sum]
        _ = w u * w v := by
              rw [hprod]
              ring
    · rw [if_neg hv]
      simp [hv]
  · apply Finset.sum_congr rfl
    intro u _
    rw [Finset.sum_eq_single (g u)]
    · simp
    · intro v _ hv
      simp [hv]
    · intro hnot
      exact absurd (Finset.mem_univ (g u)) hnot

noncomputable def singleEdgeBadProb {q : ℕ}
    (w : Fin q → ℝ) (g : Equiv.Perm (Fin q)) : ℝ :=
  ∑ z : Fin q, w z * w (g z)

lemma singleEdgeBadProb_nonneg {q : ℕ} {w : Fin q → ℝ}
    (hw0 : ∀ z, 0 ≤ w z) (g : Equiv.Perm (Fin q)) :
    0 ≤ singleEdgeBadProb w g := by
  unfold singleEdgeBadProb
  exact Finset.sum_nonneg (fun z _ => mul_nonneg (hw0 z) (hw0 (g z)))

lemma singleEdgeBadProb_le_one {q : ℕ} {w : Fin q → ℝ}
    (hw0 : ∀ z, 0 ≤ w z) (hw1 : (∑ z : Fin q, w z) = 1)
    (g : Equiv.Perm (Fin q)) :
    singleEdgeBadProb w g ≤ 1 := by
  unfold singleEdgeBadProb
  calc
    (∑ z : Fin q, w z * w (g z))
        ≤ ∑ z : Fin q, w z * 1 := by
          apply Finset.sum_le_sum
          intro z _
          exact mul_le_mul_of_nonneg_left
            (by
              calc
                w (g z) ≤ ∑ y : Fin q, w y :=
                  Finset.single_le_sum (fun y _ => hw0 y) (Finset.mem_univ (g z))
                _ = 1 := hw1)
            (hw0 z)
    _ = 1 := by simpa using hw1

lemma rowGaugeBadEvent_singleEdgeGraph_constWord {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (i j : Fin (m + 1)) (hij : i.val < j.val)
    (a : Fin (m + 1) → Fin q) :
    rowGaugeBadEvent P (singleEdgeGraph i j hij)
        (fun t : Fin (m + 1) => fun _ : Fin m => a t)
      ↔ a j = gaugePerm P i j hij (a i) := by
  classical
  unfold rowGaugeBadEvent gaugePerm singleEdgeGraph
  constructor
  · intro h
    simpa using h i j hij (Or.inl ⟨rfl, rfl⟩)
  · intro h u v huv hAdj
    rcases hAdj with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
    · simpa using h
    · have hu : u.val = j.val := congrArg Fin.val h1
      have hv : v.val = i.val := congrArg Fin.val h2
      omega

lemma singleEdgeBadProb_sub_groupAverageVector_eq {q : ℕ}
    (w : Fin q → ℝ) (E : Finset (Fin q))
    (hE : E.Nonempty) (hEc : (Finset.univ \ E).Nonempty)
    (g : Equiv.Perm (Fin q))
    (hgE : ∀ z : Fin q, z ∈ E ↔ g z ∈ E) :
    singleEdgeBadProb w g
        - singleEdgeBadProb (groupAverageVector w E) g
      = labelInner (fun z => w z - groupAverageVector w E z)
          (permuteLabelVector g.symm
            (fun z => w z - groupAverageVector w E z)) := by
  classical
  let v : Fin q → ℝ := groupAverageVector w E
  let d : Fin q → ℝ := fun z => w z - v z
  have hd : ∀ z : Fin q, w z = v z + d z := by
    intro z
    dsimp [d]
    ring
  have hsumE : (∑ z ∈ E, d z) = 0 := by
    dsimp [d, v]
    rw [Finset.sum_sub_distrib, sum_groupAverageVector_eq_of_nonempty hE, sub_self]
  have hsumEc : (∑ z ∈ Finset.univ \ E, d z) = 0 := by
    dsimp [d, v]
    rw [Finset.sum_sub_distrib, sum_groupAverageVector_compl_eq_of_nonempty hEc, sub_self]
  have hconst : GroupConstantOn v E := groupAverageVector_groupConstant w E hE hEc
  have hlinv : labelInner v d = 0 :=
    labelInner_eq_zero_of_groupConstant_zeroGroupSums v d E hconst hsumE hsumEc
  have hlin : labelInner d v = 0 := by
    rw [labelInner_comm]
    exact hlinv
  have hσsymm : ∀ z : Fin q, z ∈ E ↔ g.symm z ∈ E := by
    intro z
    have h := hgE (g.symm z)
    simpa using h.symm
  have hpermv : permuteLabelVector g.symm v = v :=
    permuteLabelVector_eq_self_of_groupConstant g.symm v E hconst hσsymm
  have hL1 : (∑ z : Fin q, d z * v (g z)) = 0 := by
    have h1 : (∑ z : Fin q, d z * v (g z))
        = labelInner d (permuteLabelVector g.symm v) := by
      simp [labelInner, permuteLabelVector]
    rw [h1, hpermv, hlin]
  have hL2 : (∑ z : Fin q, v z * d (g z)) = 0 := by
    have h1 : (∑ z : Fin q, v z * d (g z))
        = labelInner v (permuteLabelVector g.symm d) := by
      simp [labelInner, permuteLabelVector]
    rw [h1, labelInner_comm]
    have h2 := labelInner_permute_left_of_groupConstant g.symm d v E hconst hσsymm
    rw [h2, hlin]
  have hinner : labelInner d (permuteLabelVector g.symm d)
      = ∑ z : Fin q, d z * d (g z) := by
    simp [labelInner, permuteLabelVector]
  calc
    singleEdgeBadProb w g - singleEdgeBadProb v g
        = ∑ z : Fin q,
            ((v z + d z) * (v (g z) + d (g z)) - v z * v (g z)) := by
          unfold singleEdgeBadProb
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro z _
          rw [hd z, hd (g z)]
    _ = ∑ z : Fin q,
          (d z * v (g z) + v z * d (g z) + d z * d (g z)) := by
          apply Finset.sum_congr rfl
          intro z _
          ring
    _ = (∑ z : Fin q, d z * v (g z))
          + (∑ z : Fin q, v z * d (g z))
          + ∑ z : Fin q, d z * d (g z) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ = ∑ z : Fin q, d z * d (g z) := by
          rw [hL1, hL2]
          ring
    _ = labelInner d (permuteLabelVector g.symm d) := hinner.symm

lemma abs_singleEdgeBadProb_sub_groupAverageVector_le {q : ℕ}
    (w : Fin q → ℝ) (E : Finset (Fin q))
    (hE : E.Nonempty) (hEc : (Finset.univ \ E).Nonempty)
    (g : Equiv.Perm (Fin q))
    (hgE : ∀ z : Fin q, z ∈ E ↔ g z ∈ E) :
    |singleEdgeBadProb w g
        - singleEdgeBadProb (groupAverageVector w E) g|
      ≤ labelVectorL2Sq
          (fun z => w z - groupAverageVector w E z) := by
  rw [singleEdgeBadProb_sub_groupAverageVector_eq w E hE hEc g hgE]
  exact abs_labelInner_permuted_le_labelVectorL2Sq _ g.symm

lemma mul_labelVectorL2Sq_average_sub_groupAverage_le_paperX0
    {μ : (Fin m → Fin q) → ℝ} (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) :
    (m : ℝ) * labelVectorL2Sq
        (fun a : Fin q =>
          averageLabelMarginal μ a
            - groupAverageVector (averageLabelMarginal μ) E a)
      ≤ paperX0 μ E := by
  classical
  let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
  have hle := labelVectorL2Sq_sum_deviation_le_labelMarginalX0 μ v
  have hsum : (fun a : Fin q =>
      ∑ s : Fin m, labelMarginalDeviationVector μ v s a)
      = fun a : Fin q => (m : ℝ) * (averageLabelMarginal μ a - v a) := by
    funext a
    exact congrFun (sum_labelMarginalDeviationVector_eq_mul_sub μ v hm) a
  rw [hsum] at hle
  have hnorm : labelVectorL2Sq
      (fun a : Fin q => (m : ℝ) * (averageLabelMarginal μ a - v a))
      = (m : ℝ) ^ 2 * labelVectorL2Sq
          (fun a : Fin q => averageLabelMarginal μ a - v a) := by
    unfold labelVectorL2Sq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [hnorm] at hle
  have hpaper : labelMarginalX0 μ v = paperX0 μ E := rfl
  rw [hpaper] at hle
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hle' : (m : ℝ) * ((m : ℝ) * labelVectorL2Sq
      (fun a : Fin q => averageLabelMarginal μ a - v a))
      ≤ (m : ℝ) * paperX0 μ E := by
    nlinarith [hle]
  exact le_of_mul_le_mul_left hle' hmpos

lemma mul_abs_singleEdgeBadProb_average_sub_groupAverage_le_paperX0
    {μ : (Fin m → Fin q) → ℝ} (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (g : Equiv.Perm (Fin q))
    (hgE : ∀ z : Fin q, z ∈ E ↔ g z ∈ E) :
    (m : ℝ) * |singleEdgeBadProb (averageLabelMarginal μ) g
        - singleEdgeBadProb
            (groupAverageVector (averageLabelMarginal μ) E) g|
      ≤ paperX0 μ E := by
  have h1 := abs_singleEdgeBadProb_sub_groupAverageVector_le
    (w := averageLabelMarginal μ) E hE hEc g hgE
  have h2 := mul_labelVectorL2Sq_average_sub_groupAverage_le_paperX0
    (μ := μ) hm E hE hEc
  have hmnon : 0 ≤ (m : ℝ) := by positivity
  have h3 := mul_le_mul_of_nonneg_left h1 hmnon
  linarith

lemma rowGaugeDensity_eq_sum {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ) [DecidablePred (rowGaugeGood P)] :
    rowGaugeDensity P μ
      = ∑ C : Fin (m + 1) → (Fin m → Fin q),
          if rowGaugeGood P C then ∏ j, μ (C j) else 0 := by
  classical
  unfold rowGaugeDensity eventProb wordWeight
  apply Finset.sum_congr rfl
  intro C _
  by_cases h : rowGaugeGood P C <;> simp [h]

lemma rowGaugeDensity_constantRowLaw {m q : ℕ} (hm : 0 < m)
    (P : Fin m → Equiv.Perm (Fin q)) (w : Fin q → ℝ)
    [DecidablePred (rowGaugeConstGood P)] :
    rowGaugeDensity P (constantRowLaw (m := m) w)
      = ∑ a : Fin (m + 1) → Fin q,
          if rowGaugeConstGood P a then ∏ j, w (a j) else 0 := by
  classical
  let s0 : Fin m := ⟨0, hm⟩
  let cw : (Fin (m + 1) → Fin q) → (Fin (m + 1) → (Fin m → Fin q)) :=
    fun a j _ => a j
  have hcw_inj : Function.Injective cw := by
    intro a b h
    funext j
    have h1 := congrFun (congrFun h j) s0
    simpa [cw] using h1
  have hzero : ∀ C : Fin (m + 1) → (Fin m → Fin q),
      C ∈ Finset.univ → C ∉ Finset.univ.image cw →
      (if rowGaugeGood P C
        then ∏ j, constantRowLaw (m := m) w (C j) else 0) = 0 := by
    intro C _ hC
    by_cases hG : rowGaugeGood P C
    · have hnconst : ∃ j : Fin (m + 1), ¬ LabelRowIsConstant (C j) := by
        by_contra hn
        push_neg at hn
        let a : Fin (m + 1) → Fin q := fun j => Classical.choose (hn j)
        have ha : ∀ j s, C j s = a j :=
          fun j => Classical.choose_spec (hn j)
        apply hC
        apply Finset.mem_image.mpr
        refine ⟨a, Finset.mem_univ _, ?_⟩
        funext j s
        exact (ha j s).symm
      obtain ⟨j0, hj0⟩ := hnconst
      rw [if_pos hG]
      exact Finset.prod_eq_zero (Finset.mem_univ j0)
        (constantRowLaw_apply_of_not_constant (w := w) hj0)
    · rw [if_neg hG]
  rw [rowGaugeDensity_eq_sum]
  calc
    (∑ C : Fin (m + 1) → (Fin m → Fin q),
        if rowGaugeGood P C
          then ∏ j, constantRowLaw (m := m) w (C j) else 0)
        = ∑ C ∈ Finset.univ.image cw,
            (if rowGaugeGood P C
              then ∏ j, constantRowLaw (m := m) w (C j) else 0) :=
          (Finset.sum_subset (Finset.subset_univ _) hzero).symm
    _ = ∑ a : Fin (m + 1) → Fin q,
          (if rowGaugeGood P (cw a)
            then ∏ j, constantRowLaw (m := m) w (cw a j) else 0) := by
          rw [Finset.sum_image]
          exact hcw_inj.injOn
    _ = ∑ a : Fin (m + 1) → Fin q,
          if rowGaugeConstGood P a then ∏ j, w (a j) else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          have hgood := rowGaugeGood_constWord P a
          have hrow : ∀ j : Fin (m + 1),
              constantRowLaw (m := m) w (cw a j) = w (a j) := by
            intro j
            exact constantRowLaw_apply_of_constant (m := m) hm
              (w := w) (x := cw a j) (a := a j) (by intro s; rfl)
          by_cases h : rowGaugeConstGood P a
          · have hG := hgood.mpr h
            simp [hG, h, hrow, cw]
          · have hG : ¬ rowGaugeGood P (cw a) :=
              fun hG => h (hgood.mp hG)
            simp [hG, h, cw]

lemma eventProb_constantRowLaw {m q : ℕ} (hm : 0 < m)
    (w : Fin q → ℝ)
    (Q : (Fin (m + 1) → (Fin m → Fin q)) → Prop) [DecidablePred Q] :
    eventProb (constantRowLaw (m := m) w) Q
      = ∑ a : Fin (m + 1) → Fin q,
          if Q (fun j : Fin (m + 1) => fun _ : Fin m => a j)
            then ∏ j, w (a j) else 0 := by
  classical
  let s0 : Fin m := ⟨0, hm⟩
  let cw : (Fin (m + 1) → Fin q) → (Fin (m + 1) → (Fin m → Fin q)) :=
    fun a j _ => a j
  have hcw_inj : Function.Injective cw := by
    intro a b h
    funext j
    have h1 := congrFun (congrFun h j) s0
    simpa [cw] using h1
  have hzero : ∀ C : Fin (m + 1) → (Fin m → Fin q),
      C ∈ Finset.univ → C ∉ Finset.univ.image cw →
      (if Q C then ∏ j, constantRowLaw (m := m) w (C j) else 0) = 0 := by
    intro C _ hC
    by_cases hQ : Q C
    · have hnconst : ∃ j : Fin (m + 1), ¬ LabelRowIsConstant (C j) := by
        by_contra hn
        push_neg at hn
        let a : Fin (m + 1) → Fin q := fun j => Classical.choose (hn j)
        have ha : ∀ j s, C j s = a j :=
          fun j => Classical.choose_spec (hn j)
        apply hC
        apply Finset.mem_image.mpr
        refine ⟨a, Finset.mem_univ _, ?_⟩
        funext j s
        exact (ha j s).symm
      obtain ⟨j0, hj0⟩ := hnconst
      rw [if_pos hQ]
      exact Finset.prod_eq_zero (Finset.mem_univ j0)
        (constantRowLaw_apply_of_not_constant (w := w) hj0)
    · rw [if_neg hQ]
  unfold eventProb wordWeight
  calc
    (∑ C : Fin (m + 1) → (Fin m → Fin q),
        if Q C then ∏ j, constantRowLaw (m := m) w (C j) else 0)
        = ∑ C ∈ Finset.univ.image cw,
            (if Q C then ∏ j, constantRowLaw (m := m) w (C j) else 0) :=
          (Finset.sum_subset (Finset.subset_univ _) hzero).symm
    _ = ∑ a : Fin (m + 1) → Fin q,
          (if Q (cw a)
            then ∏ j, constantRowLaw (m := m) w (cw a j) else 0) := by
          rw [Finset.sum_image]
          exact hcw_inj.injOn
    _ = ∑ a : Fin (m + 1) → Fin q,
          if Q (fun j : Fin (m + 1) => fun _ : Fin m => a j)
            then ∏ j, w (a j) else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          have hrow : ∀ j : Fin (m + 1),
              constantRowLaw (m := m) w (cw a j) = w (a j) := by
            intro j
            exact constantRowLaw_apply_of_constant (m := m) hm
              (w := w) (x := cw a j) (a := a j) (by intro s; rfl)
          by_cases h : Q (fun j : Fin (m + 1) => fun _ : Fin m => a j)
          · have hQ : Q (cw a) := by simpa [cw] using h
            simp [hQ, h, hrow, cw]
          · have hQ : ¬ Q (cw a) := by simpa [cw] using h
            simp [hQ, h, cw]

lemma rowGaugeGraphProb_constantRowLaw {m q : ℕ} (hm : 0 < m)
    (P : Fin m → Equiv.Perm (Fin q)) (w : Fin q → ℝ)
    (H : SimpleGraph (Fin (m + 1))) :
    rowGaugeGraphProb P (constantRowLaw (m := m) w) H
      = (by
          classical
          exact ∑ a : Fin (m + 1) → Fin q,
            if rowGaugeGraphGood P H
                (fun j : Fin (m + 1) => fun _ : Fin m => a j)
              then ∏ j, w (a j) else 0) := by
  classical
  unfold rowGaugeGraphProb
  exact eventProb_constantRowLaw hm w (rowGaugeGraphGood P H)

lemma rowGaugeBadProb_constantRowLaw {m q : ℕ} (hm : 0 < m)
    (P : Fin m → Equiv.Perm (Fin q)) (w : Fin q → ℝ)
    (H : SimpleGraph (Fin (m + 1))) :
    rowGaugeBadProb P (constantRowLaw (m := m) w) H
      = (by
          classical
          exact ∑ a : Fin (m + 1) → Fin q,
            if rowGaugeBadEvent P H
                (fun j : Fin (m + 1) => fun _ : Fin m => a j)
              then ∏ j, w (a j) else 0) := by
  classical
  unfold rowGaugeBadProb
  exact eventProb_constantRowLaw hm w (rowGaugeBadEvent P H)

lemma rowGaugeBadProb_constantRowLaw_eq_eventProb {m q : ℕ} (hm : 0 < m)
    (P : Fin m → Equiv.Perm (Fin q)) (w : Fin q → ℝ)
    (H : SimpleGraph (Fin (m + 1))) :
    rowGaugeBadProb P (constantRowLaw (m := m) w) H
      = (by
          classical
          exact eventProb w
            (fun a : Fin (m + 1) → Fin q =>
              rowGaugeBadEvent P H
                (fun t : Fin (m + 1) => fun _ : Fin m => a t))) := by
  classical
  rw [rowGaugeBadProb_constantRowLaw hm P w H]
  unfold eventProb wordWeight
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : rowGaugeBadEvent P H
      (fun j : Fin (m + 1) => fun _ : Fin m => a j) <;> simp [h]

lemma rowGaugeBadProb_singleEdgeGraph_constantRowLaw_eq_singleEdgeBadProb
    {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (i j : Fin (m + 1)) (hij : i.val < j.val) (w : Fin q → ℝ)
    (hw : (∑ z : Fin q, w z) = 1) :
    rowGaugeBadProb P (constantRowLaw (m := m) w)
        (singleEdgeGraph i j hij)
      = singleEdgeBadProb w (gaugePerm P i j hij) := by
  classical
  have hm : 0 < m := by
    have hj := j.isLt
    omega
  rw [rowGaugeBadProb_constantRowLaw_eq_eventProb hm P w
    (singleEdgeGraph i j hij)]
  have hev :
      eventProb w
          (fun a : Fin (m + 1) → Fin q =>
            rowGaugeBadEvent P (singleEdgeGraph i j hij)
              (fun t : Fin (m + 1) => fun _ : Fin m => a t))
        = eventProb w
          (fun a : Fin (m + 1) → Fin q =>
            a j = gaugePerm P i j hij (a i)) := by
    apply eventProb_congr
    intro a
    exact rowGaugeBadEvent_singleEdgeGraph_constWord P i j hij a
  rw [hev]
  exact eventProb_singleEdge_eq_sum i j hij (gaugePerm P i j hij) w hw

theorem singleEdge_diagonal_comparison_paperX0 {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (P : Fin m → Equiv.Perm (Fin q))
    (i j : Fin (m + 1)) (hij : i.val < j.val)
    (hgE : ∀ z : Fin q,
      z ∈ E ↔ gaugePerm P i j hij z ∈ E) :
    (m : ℝ) *
        |rowGaugeBadProb P
            (constantRowLaw (m := m) (averageLabelMarginal μ))
            (singleEdgeGraph i j hij)
          - rowGaugeBadProb P
            (constantRowLaw (m := m)
              (groupAverageVector (averageLabelMarginal μ) E))
            (singleEdgeGraph i j hij)|
      ≤ paperX0 μ E := by
  classical
  let w : Fin q → ℝ := averageLabelMarginal μ
  let v : Fin q → ℝ := groupAverageVector w E
  let g := gaugePerm P i j hij
  have hw : (∑ z : Fin q, w z) = 1 := hμ.averageLabelMarginal_sum hm
  have hv : (∑ z : Fin q, v z) = 1 :=
    sum_groupAverageVector_eq_one hw hE hEc
  have happly_w := rowGaugeBadProb_singleEdgeGraph_constantRowLaw_eq_singleEdgeBadProb
    P i j hij w hw
  have happly_v := rowGaugeBadProb_singleEdgeGraph_constantRowLaw_eq_singleEdgeBadProb
    P i j hij v hv
  rw [happly_w, happly_v]
  exact mul_abs_singleEdgeBadProb_average_sub_groupAverage_le_paperX0
    hm E hE hEc g hgE

lemma isAcyclic_of_graphRank_eq_one {m : ℕ}
    {H : SimpleGraph (Fin (m + 1))} (hr : graphRank H = 1) :
    H.IsAcyclic := by
  classical
  by_contra hNA
  obtain ⟨v, c, hc⟩ := (SimpleGraph.not_isAcyclic_iff_exists_isCycle).mp hNA
  have h3le : 3 ≤ c.length := hc.isCircuit.three_le_length
  have hle := length_sub_one_le_graphRank_of_isCycle hc
  omega

lemma exists_singleEdgeGraph_of_graphRank_eq_one {m : ℕ}
    {H : SimpleGraph (Fin (m + 1))} (hr : graphRank H = 1) :
    ∃ (i j : Fin (m + 1)) (hij : i.val < j.val),
      H = singleEdgeGraph i j hij := by
  classical
  have hacyc : H.IsAcyclic := isAcyclic_of_graphRank_eq_one hr
  have hcard : H.edgeSet.ncard = 1 := by
    rw [← graphRank_eq_ncard_edgeSet_of_acyclic hacyc]
    exact hr
  obtain ⟨e, heSet⟩ := Set.ncard_eq_one.mp hcard
  have heMem : e ∈ H.edgeSet := by
    rw [heSet]
    simp
  have hnd : ¬ e.IsDiag := H.not_isDiag_of_mem_edgeSet heMem
  induction e using Sym2.ind with
  | _ u v =>
    simp [Sym2.mk_isDiag_iff] at hnd
    rcases lt_or_gt_of_ne hnd with hull | hvu
    · refine ⟨u, v, hull, ?_⟩
      ext x y
      rw [← SimpleGraph.mem_edgeSet, heSet]
      simp [singleEdgeGraph, Sym2.eq_iff]
    · refine ⟨v, u, hvu, ?_⟩
      ext x y
      rw [← SimpleGraph.mem_edgeSet, heSet]
      simp [singleEdgeGraph, Sym2.eq_iff, or_comm,
        and_comm, and_left_comm, and_assoc]

lemma gaugePerm_preserves {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q)) (E : Finset (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    (i j : Fin (m + 1)) (hij : i.val < j.val) :
    ∀ z : Fin q, z ∈ E ↔ gaugePerm P i j hij z ∈ E := by
  classical
  intro z
  let ii : Fin m := ⟨i.val, by omega⟩
  let jj : Fin m := ⟨j.val - 1, by omega⟩
  have hi := hP ii ((P ii)⁻¹ (P jj z))
  have hi' : (P ii)⁻¹ (P jj z) ∈ E ↔ P jj z ∈ E := by
    simpa using hi
  have hk := hP jj z
  have hprod : ((P ii)⁻¹ * P jj) z = (P ii)⁻¹ (P jj z) := by
    simp
  have hg : gaugePerm P i j hij z = ((P ii)⁻¹ * P jj) z := rfl
  rw [hg, hprod]
  exact hk.trans hi'.symm

theorem graphRank_one_diagonal_comparison_paperX0 {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    (H : SimpleGraph (Fin (m + 1))) (hH : graphRank H = 1) :
    (m : ℝ) *
        |rowGaugeBadProb P
            (constantRowLaw (m := m) (averageLabelMarginal μ)) H
          - rowGaugeBadProb P
            (constantRowLaw (m := m)
              (groupAverageVector (averageLabelMarginal μ) E)) H|
      ≤ paperX0 μ E := by
  classical
  obtain ⟨i, j, hij, rfl⟩ := exists_singleEdgeGraph_of_graphRank_eq_one hH
  exact singleEdge_diagonal_comparison_paperX0 hμ hm E hE hEc P i j hij
    (gaugePerm_preserves P E hP i j hij)

noncomputable def permutedProductSum {q : ℕ} (r : ℕ)
    (w : Fin q → ℝ) (σ : Fin r → Equiv.Perm (Fin q)) : ℝ :=
  ∑ z : Fin q, ∏ t : Fin r, w (σ t z)

lemma abs_sum_mul_two_perm_le {q : ℕ} (d : Fin q → ℝ)
    (a b : Equiv.Perm (Fin q)) :
    |∑ z : Fin q, d (a z) * d (b z)|
      ≤ ∑ z : Fin q, (d z) ^ 2 := by
  classical
  calc
    |∑ z : Fin q, d (a z) * d (b z)|
        ≤ ∑ z : Fin q, |d (a z) * d (b z)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z : Fin q, ((d (a z)) ^ 2 + (d (b z)) ^ 2) / 2 := by
          apply Finset.sum_le_sum
          intro z _
          have hsq : (|d (a z)| - |d (b z)|) ^ 2 ≥ 0 := sq_nonneg _
          rw [abs_mul]
          nlinarith [abs_nonneg (d (a z)), abs_nonneg (d (b z)),
            sq_abs (d (a z)), sq_abs (d (b z))]
    _ = ∑ z : Fin q, (d z) ^ 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          have ha : (∑ z : Fin q, (d (a z)) ^ 2)
              = ∑ z : Fin q, (d z) ^ 2 := by
            simpa [labelVectorL2Sq, permuteLabelVector] using
              labelVectorL2Sq_permuteLabelVector a.symm d
          have hb : (∑ z : Fin q, (d (b z)) ^ 2)
              = ∑ z : Fin q, (d z) ^ 2 := by
            simpa [labelVectorL2Sq, permuteLabelVector] using
              labelVectorL2Sq_permuteLabelVector b.symm d
          rw [ha, hb]
          ring

lemma sum_abs_mul_two_perm_le {q : ℕ} (d : Fin q → ℝ)
    (a b : Equiv.Perm (Fin q)) :
    (∑ z : Fin q, |d (a z) * d (b z)|)
      ≤ ∑ z : Fin q, (d z) ^ 2 := by
  classical
  calc
    (∑ z : Fin q, |d (a z) * d (b z)|)
        ≤ ∑ z : Fin q, ((d (a z)) ^ 2 + (d (b z)) ^ 2) / 2 := by
          apply Finset.sum_le_sum
          intro z _
          have hsq : (|d (a z)| - |d (b z)|) ^ 2 ≥ 0 := sq_nonneg _
          rw [abs_mul]
          nlinarith [abs_nonneg (d (a z)), abs_nonneg (d (b z)),
            sq_abs (d (a z)), sq_abs (d (b z))]
    _ = ∑ z : Fin q, (d z) ^ 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib]
          have ha : (∑ z : Fin q, (d (a z)) ^ 2)
              = ∑ z : Fin q, (d z) ^ 2 := by
            simpa [labelVectorL2Sq, permuteLabelVector] using
              labelVectorL2Sq_permuteLabelVector a.symm d
          have hb : (∑ z : Fin q, (d (b z)) ^ 2)
              = ∑ z : Fin q, (d z) ^ 2 := by
            simpa [labelVectorL2Sq, permuteLabelVector] using
              labelVectorL2Sq_permuteLabelVector b.symm d
          rw [ha, hb]
          ring

lemma abs_subsetTerm_le {q r : ℕ} (d v : Fin q → ℝ)
    (σ : Fin r → Equiv.Perm (Fin q)) (S : Finset (Fin r))
    (a b : Fin r) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {B M : ℝ} (hB0 : 0 ≤ B) (hM0 : 0 ≤ M)
    (hB : ∀ z : Fin q, |v z| ≤ B) (hM : ∀ z : Fin q, |d z| ≤ M) :
    |∑ z : Fin q,
        (∏ t ∈ S, d (σ t z)) * ∏ t ∈ Finset.univ \ S, v (σ t z)|
      ≤ (∑ z : Fin q, (d z) ^ 2)
          * M ^ (S.card - 2) * B ^ (r - S.card) := by
  classical
  let R : Finset (Fin r) := (S.erase a).erase b
  have hb' : b ∈ S.erase a := by
    simp [hb, Ne.symm hab]
  have hRcard : R.card = S.card - 2 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
    omega
  have hcompcard : (Finset.univ \ S).card = r - S.card := by
    simp [Finset.card_sdiff]
  have hprodS : ∀ z : Fin q,
      ∏ t ∈ S, d (σ t z)
        = d (σ a z) * d (σ b z) * ∏ t ∈ R, d (σ t z) := by
    intro z
    rw [← Finset.mul_prod_erase S (fun t => d (σ t z)) ha]
    rw [← Finset.mul_prod_erase (S.erase a) (fun t => d (σ t z)) hb']
    dsimp [R]
    ring
  have hpoint : ∀ z : Fin q,
      |(∏ t ∈ S, d (σ t z)) * ∏ t ∈ Finset.univ \ S, v (σ t z)|
        ≤ |d (σ a z)| * |d (σ b z)|
          * (M ^ (S.card - 2) * B ^ (r - S.card)) := by
    intro z
    rw [hprodS z]
    simp only [abs_mul, Finset.abs_prod]
    have hRd : (∏ t ∈ R, |d (σ t z)|) ≤ M ^ (S.card - 2) := by
      calc
        (∏ t ∈ R, |d (σ t z)|) ≤ ∏ _t ∈ R, M := by
          gcongr with t _
          exact hM _
        _ = M ^ (S.card - 2) := by rw [Finset.prod_const, hRcard]
    have hCv : (∏ t ∈ Finset.univ \ S, |v (σ t z)|)
        ≤ B ^ (r - S.card) := by
      calc
        (∏ t ∈ Finset.univ \ S, |v (σ t z)|)
            ≤ ∏ _t ∈ Finset.univ \ S, B := by
              gcongr with t _
              exact hB _
        _ = B ^ (r - S.card) := by rw [Finset.prod_const, hcompcard]
    have hda : 0 ≤ |d (σ a z)| := abs_nonneg _
    have hdb : 0 ≤ |d (σ b z)| := abs_nonneg _
    have hMp : 0 ≤ M ^ (S.card - 2) := pow_nonneg hM0 _
    have hBp : 0 ≤ B ^ (r - S.card) := pow_nonneg hB0 _
    calc
      |d (σ a z)| * |d (σ b z)|
          * (∏ t ∈ R, |d (σ t z)|)
          * ∏ t ∈ Finset.univ \ S, |v (σ t z)|
          ≤ |d (σ a z)| * |d (σ b z)|
              * M ^ (S.card - 2) * B ^ (r - S.card) := by
                gcongr
      _ = |d (σ a z)| * |d (σ b z)|
          * (M ^ (S.card - 2) * B ^ (r - S.card)) := by ring
  calc
    |∑ z : Fin q,
        (∏ t ∈ S, d (σ t z)) * ∏ t ∈ Finset.univ \ S, v (σ t z)|
        ≤ ∑ z : Fin q,
            |(∏ t ∈ S, d (σ t z)) * ∏ t ∈ Finset.univ \ S, v (σ t z)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z : Fin q,
          |d (σ a z)| * |d (σ b z)|
            * (M ^ (S.card - 2) * B ^ (r - S.card)) :=
          Finset.sum_le_sum (fun z _ => hpoint z)
    _ = (∑ z : Fin q, |d (σ a z)| * |d (σ b z)|)
          * (M ^ (S.card - 2) * B ^ (r - S.card)) := by
          rw [← Finset.sum_mul]
    _ ≤ (∑ z : Fin q, (d z) ^ 2)
          * M ^ (S.card - 2) * B ^ (r - S.card) := by
          have hsum := sum_abs_mul_two_perm_le d (σ a) (σ b)
          have hMp : 0 ≤ M ^ (S.card - 2) := pow_nonneg hM0 _
          have hBp : 0 ≤ B ^ (r - S.card) := pow_nonneg hB0 _
          have hsum' : (∑ z : Fin q, |d (σ a z)| * |d (σ b z)|)
              ≤ ∑ z : Fin q, (d z) ^ 2 := by
            simpa [abs_mul] using hsum
          have hsum'' := mul_le_mul_of_nonneg_right hsum'
            (mul_nonneg hMp hBp)
          calc
            (∑ z : Fin q, |d (σ a z)| * |d (σ b z)|)
                * (M ^ (S.card - 2) * B ^ (r - S.card))
                ≤ (∑ z : Fin q, (d z) ^ 2)
                  * (M ^ (S.card - 2) * B ^ (r - S.card)) := hsum''
            _ = (∑ z : Fin q, (d z) ^ 2)
                  * M ^ (S.card - 2) * B ^ (r - S.card) := by ring

lemma sum_mem_perm {q : ℕ} (g : Equiv.Perm (Fin q))
    (A : Finset (Fin q)) (hg : ∀ z : Fin q, z ∈ A ↔ g z ∈ A)
    (f : Fin q → ℝ) :
    (∑ z ∈ A, f (g z)) = ∑ z ∈ A, f z := by
  classical
  apply Finset.sum_bij (fun z _ => g z)
  · intro z hz
    exact (hg z).mp hz
  · intro z1 _ z2 _ h
    exact g.injective h
  · intro y hy
    refine ⟨g.symm y, ?_, ?_⟩
    · exact (hg (g.symm y)).mpr (by simpa using hy)
    · simp
  · intro z _
    rfl

lemma sum_compl_perm {q : ℕ} (g : Equiv.Perm (Fin q))
    (A : Finset (Fin q)) (hg : ∀ z : Fin q, z ∈ A ↔ g z ∈ A)
    (f : Fin q → ℝ) :
    (∑ z ∈ Finset.univ \ A, f (g z)) = ∑ z ∈ Finset.univ \ A, f z := by
  classical
  have hg' : ∀ z : Fin q,
      z ∈ Finset.univ \ A ↔ g z ∈ Finset.univ \ A := by
    intro z
    simp [hg z]
  exact sum_mem_perm g (Finset.univ \ A) hg' f

lemma permutedProductSum_linear_terms_eq_zero {q : ℕ} (r : ℕ)
    (w v : Fin q → ℝ) (σ : Fin r → Equiv.Perm (Fin q))
    (E : Finset (Fin q))
    (hσ : ∀ t : Fin r, ∀ z : Fin q, z ∈ E ↔ σ t z ∈ E)
    (hv : GroupConstantOn v E)
    (hzeroE : (∑ z ∈ E, (w z - v z)) = 0)
    (hzeroEc : (∑ z ∈ Finset.univ \ E, (w z - v z)) = 0) :
    (∑ s : Fin r, ∑ z : Fin q,
        (w (σ s z) - v (σ s z))
          * ∏ t ∈ Finset.univ \ {s}, v (σ t z)) = 0 := by
  classical
  have hterm : ∀ s : Fin r,
      (∑ z : Fin q,
          (w (σ s z) - v (σ s z))
            * ∏ t ∈ Finset.univ \ {s}, v (σ t z))
        = labelInner (fun z : Fin q => (v z) ^ (r - 1))
            (fun z : Fin q => w (σ s z) - v (σ s z)) := by
    intro s
    unfold labelInner
    apply Finset.sum_congr rfl
    intro z _
    have hprod : (∏ t ∈ Finset.univ \ {s}, v (σ t z))
        = (v z) ^ (r - 1) := by
      have hv_eq : ∀ t ∈ Finset.univ \ {s}, v (σ t z) = v z := by
        intro t _
        rcases hv with ⟨a, b, ha, hb⟩
        by_cases hz : z ∈ E
        · have htz : σ t z ∈ E := (hσ t z).mp hz
          rw [ha _ htz, ha _ hz]
        · have htz : σ t z ∉ E := by
            intro hh
            exact hz ((hσ t z).mpr hh)
          rw [hb _ htz, hb _ hz]
      rw [Finset.prod_congr rfl hv_eq, Finset.prod_const]
      congr 1
      simp [Finset.card_sdiff]
    rw [hprod]
    ring
  apply Finset.sum_eq_zero
  intro s _
  rw [hterm s]
  apply labelInner_eq_zero_of_groupConstant_zeroGroupSums
  · rcases hv with ⟨a, b, ha, hb⟩
    refine ⟨a ^ (r - 1), b ^ (r - 1), ?_, ?_⟩
    · intro z hz
      change v z ^ (r - 1) = a ^ (r - 1)
      rw [ha z hz]
    · intro z hz
      change v z ^ (r - 1) = b ^ (r - 1)
      rw [hb z hz]
  · rw [sum_mem_perm (σ s) E (hσ s) (fun z => w z - v z), hzeroE]
  · rw [sum_compl_perm (σ s) E (hσ s) (fun z => w z - v z), hzeroEc]

lemma permutedProductSum_expand {q : ℕ} (r : ℕ)
    (w v : Fin q → ℝ) (σ : Fin r → Equiv.Perm (Fin q)) :
    permutedProductSum r w σ
      = ∑ S ∈ ((Finset.univ : Finset (Fin r)).powerset),
          ∑ z : Fin q,
            (∏ t ∈ S, (w (σ t z) - v (σ t z)))
              * ∏ t ∈ Finset.univ \ S, v (σ t z) := by
  classical
  unfold permutedProductSum
  calc
    (∑ z : Fin q, ∏ t : Fin r, w (σ t z))
        = ∑ z : Fin q,
            ∑ S ∈ ((Finset.univ : Finset (Fin r)).powerset),
              (∏ t ∈ S, (w (σ t z) - v (σ t z)))
                * ∏ t ∈ Finset.univ \ S, v (σ t z) := by
          apply Finset.sum_congr rfl
          intro z _
          have hwz : (fun t : Fin r => w (σ t z))
              = fun t : Fin r =>
                  (w (σ t z) - v (σ t z)) + v (σ t z) := by
            funext t
            ring
          rw [hwz, Finset.prod_add]
    _ = ∑ S ∈ ((Finset.univ : Finset (Fin r)).powerset),
          ∑ z : Fin q,
            (∏ t ∈ S, (w (σ t z) - v (σ t z)))
              * ∏ t ∈ Finset.univ \ S, v (σ t z) := by
          exact Finset.sum_comm

lemma permutedProductSum_singleton_terms_eq_zero {q : ℕ} (r : ℕ)
    (w v : Fin q → ℝ) (σ : Fin r → Equiv.Perm (Fin q))
    (E : Finset (Fin q))
    (hσ : ∀ t : Fin r, ∀ z : Fin q, z ∈ E ↔ σ t z ∈ E)
    (hv : GroupConstantOn v E)
    (hzeroE : (∑ z ∈ E, (w z - v z)) = 0)
    (hzeroEc : (∑ z ∈ Finset.univ \ E, (w z - v z)) = 0) :
    (∑ S ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin r)),
        ∑ z : Fin q,
          (∏ t ∈ S, (w (σ t z) - v (σ t z)))
            * ∏ t ∈ Finset.univ \ S, v (σ t z)) = 0 := by
  classical
  calc
    (∑ S ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin r)),
        ∑ z : Fin q,
          (∏ t ∈ S, (w (σ t z) - v (σ t z)))
            * ∏ t ∈ Finset.univ \ S, v (σ t z))
        = ∑ s : Fin r,
            ∑ z : Fin q,
              (∏ t ∈ ({s} : Finset (Fin r)), (w (σ t z) - v (σ t z)))
                * ∏ t ∈ Finset.univ \ ({s} : Finset (Fin r)), v (σ t z) := by
          symm
          apply Finset.sum_bij (fun s _ => ({s} : Finset (Fin r)))
          · intro s _
            rw [Finset.mem_powersetCard]
            simp
          · intro s1 _ s2 _ h
            simpa using h
          · intro S hS
            have hcard : S.card = 1 := (Finset.mem_powersetCard.mp hS).2
            obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hcard
            exact ⟨s, Finset.mem_univ _, hs.symm⟩
          · intro s _
            rfl
    _ = 0 := by
          simpa only [Finset.prod_singleton] using
            permutedProductSum_linear_terms_eq_zero r w v σ E hσ hv hzeroE hzeroEc

lemma permutedProductSum_eq_base_add_high {q : ℕ} (r : ℕ) (hr : 1 ≤ r)
    (w v : Fin q → ℝ) (σ : Fin r → Equiv.Perm (Fin q))
    (E : Finset (Fin q))
    (hσ : ∀ t : Fin r, ∀ z : Fin q, z ∈ E ↔ σ t z ∈ E)
    (hv : GroupConstantOn v E)
    (hzeroE : (∑ z ∈ E, (w z - v z)) = 0)
    (hzeroEc : (∑ z ∈ Finset.univ \ E, (w z - v z)) = 0) :
    permutedProductSum r w σ
      = permutedProductSum r v σ
        + ∑ j ∈ Finset.range (r - 1),
            ∑ S ∈ Finset.powersetCard (2 + j)
                (Finset.univ : Finset (Fin r)),
              ∑ z : Fin q,
                (∏ t ∈ S, (w (σ t z) - v (σ t z)))
                  * ∏ t ∈ Finset.univ \ S, v (σ t z) := by
  classical
  let F : Finset (Fin r) → ℝ := fun S =>
    ∑ z : Fin q,
      (∏ t ∈ S, (w (σ t z) - v (σ t z)))
        * ∏ t ∈ Finset.univ \ S, v (σ t z)
  let G : ℕ → ℝ := fun j =>
    ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin r)), F S
  have h0 : G 0 = permutedProductSum r v σ := by
    dsimp [G, F]
    have hpc : Finset.powersetCard 0 (Finset.univ : Finset (Fin r)) = {∅} := by
      simp
    rw [hpc]
    simp [permutedProductSum]
  have h1 : G 1 = 0 := by
    simpa [G, F] using
      permutedProductSum_singleton_terms_eq_zero r w v σ E hσ hv hzeroE hzeroEc
  have hexp : permutedProductSum r w σ =
      ∑ j ∈ Finset.range (r + 1), G j := by
    rw [permutedProductSum_expand r w v σ]
    change (∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, F S)
        = ∑ j ∈ Finset.range (r + 1), G j
    rw [Finset.sum_powerset]
    simp only [Finset.card_univ, Fintype.card_fin, G]
  rw [hexp]
  rw [show r + 1 = 2 + (r - 1) by omega, Finset.sum_range_add]
  have hfirst : (∑ x ∈ Finset.range 2, G x) = permutedProductSum r v σ := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, Finset.sum_range_succ,
      Finset.sum_range_succ]
    simp [h0, h1]
  rw [hfirst]

lemma abs_permutedProductSum_sub_le_high {q : ℕ} (r : ℕ) (hr : 1 ≤ r)
    (w v : Fin q → ℝ) (σ : Fin r → Equiv.Perm (Fin q))
    (E : Finset (Fin q))
    (hσ : ∀ t : Fin r, ∀ z : Fin q, z ∈ E ↔ σ t z ∈ E)
    (hv : GroupConstantOn v E)
    (hzeroE : (∑ z ∈ E, (w z - v z)) = 0)
    (hzeroEc : (∑ z ∈ Finset.univ \ E, (w z - v z)) = 0)
    {B M : ℝ} (hB0 : 0 ≤ B) (hM0 : 0 ≤ M)
    (hB : ∀ z : Fin q, |v z| ≤ B)
    (hM : ∀ z : Fin q, |w z - v z| ≤ M) :
    |permutedProductSum r w σ - permutedProductSum r v σ|
      ≤ (∑ z : Fin q, (w z - v z) ^ 2)
          * ∑ j ∈ Finset.range (r - 1),
              (((Finset.powersetCard (2 + j)
                  (Finset.univ : Finset (Fin r))).card : ℝ)
                * M ^ j * B ^ (r - (2 + j))) := by
  classical
  let D : ℝ := ∑ z : Fin q, (w z - v z) ^ 2
  let term : Finset (Fin r) → ℝ := fun S =>
    ∑ z : Fin q,
      (∏ t ∈ S, (w (σ t z) - v (σ t z)))
        * ∏ t ∈ Finset.univ \ S, v (σ t z)
  let H : ℝ := ∑ j ∈ Finset.range (r - 1),
    ∑ S ∈ Finset.powersetCard (2 + j) (Finset.univ : Finset (Fin r)),
      term S
  have hdiff : permutedProductSum r w σ - permutedProductSum r v σ = H := by
    have hbase := permutedProductSum_eq_base_add_high r hr w v σ E
      hσ hv hzeroE hzeroEc
    dsimp [H, term, D]
    linarith
  rw [hdiff]
  calc
    |H|
        ≤ ∑ j ∈ Finset.range (r - 1),
            |∑ S ∈ Finset.powersetCard (2 + j)
                (Finset.univ : Finset (Fin r)), term S| := by
          dsimp [H]
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (r - 1),
          ∑ S ∈ Finset.powersetCard (2 + j)
              (Finset.univ : Finset (Fin r)), |term S| := by
          apply Finset.sum_le_sum
          intro j _
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (r - 1),
          ∑ S ∈ Finset.powersetCard (2 + j)
              (Finset.univ : Finset (Fin r)),
            D * M ^ j * B ^ (r - (2 + j)) := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro S hS
          have hScard : S.card = 2 + j := (Finset.mem_powersetCard.mp hS).2
          have hgt : 1 < S.card := by omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
          have hbnd := abs_subsetTerm_le (q := q) (r := r)
            (fun z => w z - v z) v σ S a b ha hb hab
            hB0 hM0 hB hM
          have hcard2 : S.card - 2 = j := by omega
          have hright : (∑ z : Fin q, (w z - v z) ^ 2)
              * M ^ (S.card - 2) * B ^ (r - S.card)
              = D * M ^ j * B ^ (r - (2 + j)) := by
            rw [hcard2, hScard]
          simpa [term] using hbnd.trans_eq hright
    _ = D * ∑ j ∈ Finset.range (r - 1),
          (((Finset.powersetCard (2 + j)
              (Finset.univ : Finset (Fin r))).card : ℝ)
            * M ^ j * B ^ (r - (2 + j))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
def DiagonalComparisonTarget : Prop :=
  ∀ (m : ℕ) (hm : 0 < m)
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n))
    (hqUnbounded : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ qseq n)
    (Pseq : ∀ n, Fin m → Equiv.Perm (Fin (qseq n)))
    (μseq : ∀ n, (Fin m → Fin (qseq n)) → ℝ)
    (Eseq : ∀ n, Finset (Fin (qseq n))),
    (∀ n, IsLabelLaw (μseq n)) →
    (∀ n, (Eseq n).Nonempty) →
    (∀ n, (Finset.univ \ Eseq n).Nonempty) →
    (∀ n s z, z ∈ Eseq n ↔ Pseq n s z ∈ Eseq n) →
    ∀ H : SimpleGraph (Fin (m + 1)), H.edgeSet.Nonempty →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
        |rowGaugeBadProb (Pseq n)
              (constantRowLaw (m := m)
                (averageLabelMarginal (μseq n))) H
            - rowGaugeBadProb (Pseq n)
              (constantRowLaw (m := m)
                (groupAverageVector (averageLabelMarginal (μseq n))
                  (Eseq n))) H|
          ≤ C * ((qseq n : ℝ) ^ (graphRank H - 1))⁻¹
              * paperX0 (μseq n) (Eseq n)

lemma diagonal_comparison_rank_one_instance {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    (H : SimpleGraph (Fin (m + 1))) (hH : graphRank H = 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      |rowGaugeBadProb P
            (constantRowLaw (m := m) (averageLabelMarginal μ)) H
          - rowGaugeBadProb P
            (constantRowLaw (m := m)
              (groupAverageVector (averageLabelMarginal μ) E)) H|
        ≤ C * ((q : ℝ) ^ (graphRank H - 1))⁻¹ * paperX0 μ E := by
  refine ⟨1, zero_le_one, ?_⟩
  have h := graphRank_one_diagonal_comparison_paperX0
    hμ hm E hE hEc P hP H hH
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpow : ((q : ℝ) ^ (graphRank H - 1))⁻¹ = 1 := by
    rw [hH]
    norm_num
  rw [hpow, mul_one, one_mul]
  have habs : 0 ≤ |rowGaugeBadProb P
      (constantRowLaw (m := m) (averageLabelMarginal μ)) H
    - rowGaugeBadProb P
      (constantRowLaw (m := m)
        (groupAverageVector (averageLabelMarginal μ) E)) H| := abs_nonneg _
  nlinarith

def LocalComparisonTarget : Prop :=
  ∀ (m : ℕ) (hm : 0 < m)
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n))
    (hqUnbounded : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ qseq n)
    (Pseq : ∀ n, Fin m → Equiv.Perm (Fin (qseq n)))
    (μseq : ∀ n, (Fin m → Fin (qseq n)) → ℝ)
    (Eseq : ∀ n, Finset (Fin (qseq n))),
    (∀ n, IsLabelLaw (μseq n)) →
    (∀ n, (Eseq n).Nonempty) →
    (∀ n, (Finset.univ \ Eseq n).Nonempty) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n s,
      coordinateMarginalDeviationSq (μseq n) s
        ≤ C * ((qseq n : ℝ) ^ 4)⁻¹) →
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      nonconstantRowMass (μseq n) ≤ ε * (qseq n : ℝ)⁻¹) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      rowGaugeDensity (Pseq n) (μseq n)
        ≤ rowGaugeDensity (Pseq n)
            (constantRowLaw (m := m)
              (groupAverageVector (averageLabelMarginal (μseq n)) (Eseq n)))
          - (1 / 2 - ε) * paperX0 (μseq n) (Eseq n)
          - (1 - ε) * ((qseq n : ℝ) ^ 3)⁻¹
              * nonconstantRowMass (μseq n)

lemma localComparisonTarget_conclusion_of_X0_R_zero {m q : ℕ}
    (hm : 0 < m)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (E : Finset (Fin q)) (P : Fin m → Equiv.Perm (Fin q))
    (ε : ℝ) (hX0 : paperX0 μ E = 0)
    (hR : nonconstantRowMass μ = 0) :
    rowGaugeDensity P μ
      ≤ rowGaugeDensity P
          (constantRowLaw (m := m)
            (groupAverageVector (averageLabelMarginal μ) E))
        - (1 / 2 - ε) * paperX0 μ E
        - (1 - ε) * ((q : ℝ) ^ 3)⁻¹ * nonconstantRowMass μ := by
  have hμR := (hμ.nonconstantRowMass_eq_zero_iff hm).mp hR
  have hwv := averageLabelMarginal_eq_of_paperX0_eq_zero
    (m := m) hm E hX0
  have hμ0 : μ = constantRowLaw (m := m)
    (groupAverageVector (averageLabelMarginal μ) E) := by
    conv_lhs => rw [hμR]
    exact congrArg (constantRowLaw (m := m)) hwv
  conv_lhs => rw [hμ0]
  rw [hX0, hR]
  simp

lemma localDeviation_bounds_of_marginal_bound
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) {C : ℝ}
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹) :
    paperX0 μ E ≤ (m : ℝ) * C * ((q : ℝ) ^ 4)⁻¹
      ∧ labelVectorL2Sq
          (fun a : Fin q =>
            groupAverageVector (averageLabelMarginal μ) E a
              - uniformLabelVector q a)
        ≤ C * ((q : ℝ) ^ 4)⁻¹ := by
  have hsumle : (∑ s : Fin m, coordinateMarginalDeviationSq μ s)
      ≤ (m : ℝ) * (C * ((q : ℝ) ^ 4)⁻¹) := by
    calc
      (∑ s : Fin m, coordinateMarginalDeviationSq μ s)
          ≤ ∑ s : Fin m, C * ((q : ℝ) ^ 4)⁻¹ :=
            Finset.sum_le_sum (fun s _ => hdev s)
      _ = (m : ℝ) * (C * ((q : ℝ) ^ 4)⁻¹) := by simp
  have hsum := sum_coordinateMarginalDeviationSq_eq_paperX0_add
    (μ := μ) hμ hm hq E hE hEc
  have hmain : paperX0 μ E
      + (m : ℝ) * labelVectorL2Sq
          (fun a : Fin q =>
            groupAverageVector (averageLabelMarginal μ) E a
              - uniformLabelVector q a)
      ≤ (m : ℝ) * (C * ((q : ℝ) ^ 4)⁻¹) := by
    linarith
  have hX0n := paperX0_nonneg μ E
  have hNn := labelVectorL2Sq_nonneg
    (fun a : Fin q =>
      groupAverageVector (averageLabelMarginal μ) E a
        - uniformLabelVector q a)
  have hmnon : (0 : ℝ) ≤ m := by positivity
  have hX : paperX0 μ E ≤ (m : ℝ) * C * ((q : ℝ) ^ 4)⁻¹ := by
    nlinarith
  have hmN : (m : ℝ) * labelVectorL2Sq
      (fun a : Fin q =>
        groupAverageVector (averageLabelMarginal μ) E a
          - uniformLabelVector q a)
      ≤ (m : ℝ) * (C * ((q : ℝ) ^ 4)⁻¹) := by
    nlinarith
  refine ⟨hX, ?_⟩
  exact le_of_mul_le_mul_left hmN (by exact_mod_cast hm)

lemma sq_labelMarginal_sub_uniform_le_coordinateDeviation (μ : (Fin m → Fin q) → ℝ)
    (s : Fin m) (a : Fin q) :
    (labelMarginal μ s a - uniformLabelVector q a) ^ 2
      ≤ coordinateMarginalDeviationSq μ s := by
  unfold coordinateMarginalDeviationSq labelVectorL2DistSq
  exact Finset.single_le_sum
    (fun b _ => sq_nonneg (labelMarginal μ s b - uniformLabelVector q b))
    (Finset.mem_univ a)

lemma abs_averageLabelMarginal_sub_uniform_le
    (μ : (Fin m → Fin q) → ℝ) (hm : 0 < m) (a : Fin q) :
    |averageLabelMarginal μ a - uniformLabelVector q a|
      ≤ (m : ℝ)⁻¹ * ∑ s : Fin m,
          |labelMarginal μ s a - uniformLabelVector q a| := by
  classical
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmul : (m : ℝ)⁻¹ * ∑ _s : Fin m, uniformLabelVector q a
      = uniformLabelVector q a := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm0]
  have hleft :
      (m : ℝ)⁻¹ * ∑ s : Fin m, labelMarginal μ s a
        - uniformLabelVector q a
      = (m : ℝ)⁻¹ * ∑ s : Fin m,
          (labelMarginal μ s a - uniformLabelVector q a) := by
    calc
      (m : ℝ)⁻¹ * ∑ s : Fin m, labelMarginal μ s a
          - uniformLabelVector q a
          = (m : ℝ)⁻¹ * ∑ s : Fin m, labelMarginal μ s a
              - (m : ℝ)⁻¹ * ∑ _s : Fin m, uniformLabelVector q a := by
                conv_lhs => rw [← hmul]
      _ = (m : ℝ)⁻¹ *
            ((∑ s : Fin m, labelMarginal μ s a)
              - ∑ _s : Fin m, uniformLabelVector q a) := by ring
      _ = (m : ℝ)⁻¹ * ∑ s : Fin m,
            (labelMarginal μ s a - uniformLabelVector q a) := by
              rw [Finset.sum_sub_distrib]
  unfold averageLabelMarginal
  rw [hleft]
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m:ℝ)⁻¹)]
  gcongr
  exact Finset.abs_sum_le_sum_abs _ _

lemma abs_groupAverageVector_sub_uniform_of_mem
    (w : Fin q → ℝ) (E : Finset (Fin q)) (hE : E.Nonempty)
    {z : Fin q} (hz : z ∈ E) :
    |groupAverageVector w E z - uniformLabelVector q z|
      ≤ ∑ a : Fin q, |w a - uniformLabelVector q a| := by
  classical
  have hcpos : 0 < E.card := Finset.card_pos.mpr hE
  have hc : (E.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcpos)
  rw [groupAverageVector_eq_of_mem (w := w) hz]
  have hu_sum : (∑ a ∈ E, uniformLabelVector q a)
      = (E.card : ℝ) * uniformLabelVector q z := by
    simp [uniformLabelVector]
  have huz : uniformLabelVector q z
      = (∑ a ∈ E, uniformLabelVector q a) / (E.card : ℝ) := by
    rw [hu_sum]
    field_simp [hc]
  rw [huz, ← sub_div, ← Finset.sum_sub_distrib]
  rw [abs_div]
  rw [show |(E.card : ℝ)| = (E.card : ℝ) from abs_of_nonneg (Nat.cast_nonneg E.card)]
  have hnum : |∑ a ∈ E, (w a - uniformLabelVector q a)|
      ≤ ∑ a ∈ E, |w a - uniformLabelVector q a| :=
    Finset.abs_sum_le_sum_abs _ _
  have hsubset : (∑ a ∈ E, |w a - uniformLabelVector q a|)
      ≤ ∑ a : Fin q, |w a - uniformLabelVector q a| := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      (fun a _ _ => abs_nonneg _)
  calc
    |∑ a ∈ E, (w a - uniformLabelVector q a)| / (E.card : ℝ)
        ≤ (∑ a ∈ E, |w a - uniformLabelVector q a|) / (E.card : ℝ) := by
          exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg E.card)
    _ ≤ (∑ a : Fin q, |w a - uniformLabelVector q a|) / (E.card : ℝ) := by
          exact div_le_div_of_nonneg_right hsubset (Nat.cast_nonneg E.card)
    _ ≤ ∑ a : Fin q, |w a - uniformLabelVector q a| := by
          have hc1 : (1 : ℝ) ≤ E.card := by exact_mod_cast hcpos
          exact div_le_self (Finset.sum_nonneg (fun a _ => abs_nonneg _)) hc1

lemma abs_groupAverageVector_sub_uniform_of_not_mem
    (w : Fin q → ℝ) (E : Finset (Fin q))
    (hEc : (Finset.univ \ E).Nonempty) {z : Fin q} (hz : z ∉ E) :
    |groupAverageVector w E z - uniformLabelVector q z|
      ≤ ∑ a : Fin q, |w a - uniformLabelVector q a| := by
  classical
  have hz' : z ∈ Finset.univ \ E := by simp [hz]
  have hmem := abs_groupAverageVector_sub_uniform_of_mem
    (w := w) (E := Finset.univ \ E) hEc hz'
  have heq : groupAverageVector w (Finset.univ \ E) z
      = groupAverageVector w E z := by
    rw [groupAverageVector_eq_of_mem (w := w) hz',
      groupAverageVector_eq_of_not_mem (w := w) hz]
  simpa [heq] using hmem

lemma abs_groupAverageGap_le_sum_abs
    (w : Fin q → ℝ) (E : Finset (Fin q))
    (hE : E.Nonempty) (hEc : (Finset.univ \ E).Nonempty) :
    |groupAverageGap w E|
      ≤ 2 * ∑ a : Fin q, |w a - uniformLabelVector q a| := by
  classical
  have hEne := hE
  have hEcne := hEc
  have hEne := hE
  have hEcne := hEc
  obtain ⟨b, hb⟩ := hE
  obtain ⟨a, ha⟩ := hEc
  have han : a ∉ E := by simpa using ha
  have hgap : groupAverageVector w E b - groupAverageVector w E a
      = groupAverageGap w E :=
    groupAverageVector_sub_of_mem_of_not_mem (w := w) (E := E) hb han
  have hbdev := abs_groupAverageVector_sub_uniform_of_mem
    (w := w) E hEne hb
  have hadev := abs_groupAverageVector_sub_uniform_of_not_mem
    (w := w) E hEcne han
  have hu_eq : uniformLabelVector q b = uniformLabelVector q a := rfl
  rw [← hgap]
  calc
    |groupAverageVector w E b - groupAverageVector w E a|
        = |(groupAverageVector w E b - uniformLabelVector q b)
            + (uniformLabelVector q a - groupAverageVector w E a)| := by
          rw [hu_eq]
          ring_nf
    _ ≤ |groupAverageVector w E b - uniformLabelVector q b|
          + |uniformLabelVector q a - groupAverageVector w E a| :=
          abs_add_le _ _
    _ = |groupAverageVector w E b - uniformLabelVector q b|
          + |groupAverageVector w E a - uniformLabelVector q a| := by
          rw [abs_sub_comm (uniformLabelVector q a)
            (groupAverageVector w E a)]
    _ ≤ (∑ a : Fin q, |w a - uniformLabelVector q a|)
          + ∑ a : Fin q, |w a - uniformLabelVector q a| :=
          add_le_add hbdev hadev
    _ = 2 * ∑ a : Fin q, |w a - uniformLabelVector q a| := by ring

lemma sq_groupAverageVector_sub_uniform_of_mem_le
    (w : Fin q → ℝ) (E : Finset (Fin q)) (hE : E.Nonempty)
    {z : Fin q} (hz : z ∈ E) :
    (groupAverageVector w E z - uniformLabelVector q z) ^ 2
      ≤ (∑ a : Fin q,
          (w a - uniformLabelVector q a) ^ 2) / (E.card : ℝ) := by
  classical
  let d : Fin q → ℝ := fun a => w a - uniformLabelVector q a
  have hcpos : 0 < E.card := Finset.card_pos.mpr hE
  have hc : (E.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcpos)
  have hu_sum : (∑ a ∈ E, uniformLabelVector q a)
      = (E.card : ℝ) * uniformLabelVector q z := by
    simp [uniformLabelVector]
  have huz : uniformLabelVector q z
      = (∑ a ∈ E, uniformLabelVector q a) / (E.card : ℝ) := by
    rw [hu_sum]
    field_simp [hc]
  rw [groupAverageVector_eq_of_mem (w := w) hz, huz,
    ← sub_div, ← Finset.sum_sub_distrib]
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq (s := E)
    (f := d) (g := fun _ : Fin q => (1 : ℝ))
  have hsub : (∑ a ∈ E, (d a) ^ 2)
      ≤ ∑ a : Fin q, (d a) ^ 2 := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E)
      (fun a _ _ => sq_nonneg (d a))
  rw [show (∑ a ∈ E, (w a - uniformLabelVector q a)) = ∑ a ∈ E, d a from rfl]
  have hsq' : (∑ a ∈ E, d a) ^ 2
      ≤ (E.card : ℝ) * ∑ a : Fin q, (d a) ^ 2 := by
    calc
      (∑ a ∈ E, d a) ^ 2
          ≤ (∑ a ∈ E, (d a) ^ 2) * (E.card : ℝ) := by
            simpa using hsq
      _ = (E.card : ℝ) * ∑ a ∈ E, (d a) ^ 2 := by ring
      _ ≤ (E.card : ℝ) * ∑ a : Fin q, (d a) ^ 2 :=
            mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg E.card)
  have hcardsqpos : (0 : ℝ) ≤ (E.card : ℝ) ^ 2 := sq_nonneg _
  calc
    ((∑ a ∈ E, d a) / (E.card : ℝ)) ^ 2
        = (∑ a ∈ E, d a) ^ 2 / (E.card : ℝ) ^ 2 := by
          rw [div_pow]
    _ ≤ ((E.card : ℝ) * ∑ a : Fin q, (d a) ^ 2) / (E.card : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hsq' hcardsqpos
    _ = (∑ a : Fin q, (d a) ^ 2) / (E.card : ℝ) := by
          field_simp [hc]

lemma sq_groupAverageVector_sub_uniform_of_not_mem_le
    (w : Fin q → ℝ) (E : Finset (Fin q))
    (hEc : (Finset.univ \ E).Nonempty) {z : Fin q} (hz : z ∉ E) :
    (groupAverageVector w E z - uniformLabelVector q z) ^ 2
      ≤ (∑ a : Fin q,
          (w a - uniformLabelVector q a) ^ 2) /
          ((Finset.univ \ E).card : ℝ) := by
  classical
  have hz' : z ∈ Finset.univ \ E := by simp [hz]
  have hmem := sq_groupAverageVector_sub_uniform_of_mem_le
    (w := w) (E := Finset.univ \ E) hEc hz'
  have heq : groupAverageVector w (Finset.univ \ E) z
      = groupAverageVector w E z := by
    rw [groupAverageVector_eq_of_mem (w := w) hz',
      groupAverageVector_eq_of_not_mem (w := w) hz]
  simpa [heq] using hmem

lemma sum_sq_averageLabelMarginal_sub_uniform_le
    (μ : (Fin m → Fin q) → ℝ) (hm : 0 < m) :
    (∑ a : Fin q, (averageLabelMarginal μ a - uniformLabelVector q a) ^ 2)
      ≤ (m : ℝ)⁻¹ * ∑ s : Fin m, coordinateMarginalDeviationSq μ s := by
  classical
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have huavg : ∀ a : Fin q,
      (m : ℝ)⁻¹ * ∑ _s : Fin m, uniformLabelVector q a
        = uniformLabelVector q a := by
    intro a
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm0]
  have hdecomp : ∀ a : Fin q,
      averageLabelMarginal μ a - uniformLabelVector q a
        = (m : ℝ)⁻¹ * ∑ s : Fin m,
            (labelMarginal μ s a - uniformLabelVector q a) := by
    intro a
    unfold averageLabelMarginal
    calc
      (m : ℝ)⁻¹ * ∑ s : Fin m, labelMarginal μ s a
          - uniformLabelVector q a
          = (m : ℝ)⁻¹ * ∑ s : Fin m, labelMarginal μ s a
              - (m : ℝ)⁻¹ * ∑ _s : Fin m, uniformLabelVector q a := by
                conv_lhs => rw [← huavg a]
      _ = (m : ℝ)⁻¹ *
            ((∑ s : Fin m, labelMarginal μ s a)
              - ∑ _s : Fin m, uniformLabelVector q a) := by ring
      _ = (m : ℝ)⁻¹ * ∑ s : Fin m,
            (labelMarginal μ s a - uniformLabelVector q a) := by
              rw [Finset.sum_sub_distrib]
  have hterm : ∀ a : Fin q,
      (averageLabelMarginal μ a - uniformLabelVector q a) ^ 2
        ≤ (m : ℝ)⁻¹ * ∑ s : Fin m,
            (labelMarginal μ s a - uniformLabelVector q a) ^ 2 := by
    intro a
    rw [hdecomp a, mul_pow, inv_pow]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun s : Fin m => labelMarginal μ s a - uniformLabelVector q a)
      (g := fun _ : Fin m => (1 : ℝ))
    have hcs' : (∑ s : Fin m,
        (labelMarginal μ s a - uniformLabelVector q a)) ^ 2
        ≤ (∑ s : Fin m,
          (labelMarginal μ s a - uniformLabelVector q a) ^ 2) * (m : ℝ) := by
      have hsum1 : (∑ x : Fin m, (1 : ℝ) ^ 2) = (m : ℝ) := by simp
      simpa only [mul_one, hsum1] using hcs
    calc
      ((m : ℝ) ^ 2)⁻¹ *
          (∑ s : Fin m,
            (labelMarginal μ s a - uniformLabelVector q a)) ^ 2
          ≤ ((m : ℝ) ^ 2)⁻¹ *
              ((∑ s : Fin m,
                (labelMarginal μ s a - uniformLabelVector q a) ^ 2) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hcs' (by positivity)
      _ = (m : ℝ)⁻¹ * ∑ s : Fin m,
            (labelMarginal μ s a - uniformLabelVector q a) ^ 2 := by
            field_simp [hm0]
  calc
    (∑ a : Fin q,
      (averageLabelMarginal μ a - uniformLabelVector q a) ^ 2)
        ≤ ∑ a : Fin q,
            ((m : ℝ)⁻¹ * ∑ s : Fin m,
              (labelMarginal μ s a - uniformLabelVector q a) ^ 2) :=
          Finset.sum_le_sum (fun a _ => hterm a)
    _ = (m : ℝ)⁻¹ * ∑ s : Fin m,
          coordinateMarginalDeviationSq μ s := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1
lemma groupAverageGap_sq_le_of_coordinate_bound
    (μ : (Fin m → Fin q) → ℝ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) {C : ℝ}
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹) :
    (groupAverageGap (averageLabelMarginal μ) E) ^ 2
      ≤ 2 * (C * ((q : ℝ) ^ 4)⁻¹) *
          ((E.card : ℝ)⁻¹ + ((Finset.univ \ E).card : ℝ)⁻¹) := by
  classical
  let w : Fin q → ℝ := fun a => averageLabelMarginal μ a
  let u : Fin q → ℝ := uniformLabelVector q
  let D : ℝ := ∑ a : Fin q, (w a - u a) ^ 2
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hcoordsum : (∑ s : Fin m, coordinateMarginalDeviationSq μ s)
      ≤ (m : ℝ) * (C * ((q : ℝ) ^ 4)⁻¹) := by
    calc
      (∑ s : Fin m, coordinateMarginalDeviationSq μ s)
          ≤ ∑ s : Fin m, C * ((q : ℝ) ^ 4)⁻¹ :=
            Finset.sum_le_sum (fun s _ => hdev s)
      _ = (m : ℝ) * (C * ((q : ℝ) ^ 4)⁻¹) := by simp
  have hJ := sum_sq_averageLabelMarginal_sub_uniform_le (μ := μ) hm
  have hD : D ≤ C * ((q : ℝ) ^ 4)⁻¹ := by
    calc
      D ≤ (m : ℝ)⁻¹ * ∑ s : Fin m, coordinateMarginalDeviationSq μ s := hJ
      _ ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (C * ((q : ℝ) ^ 4)⁻¹)) :=
            mul_le_mul_of_nonneg_left hcoordsum (by positivity)
      _ = C * ((q : ℝ) ^ 4)⁻¹ := by field_simp [hm0]
  have hEne := hE
  have hEcne := hEc
  obtain ⟨b, hb⟩ := hE
  obtain ⟨a, ha⟩ := hEc
  have han : a ∉ E := by simpa using ha
  have hb2 := sq_groupAverageVector_sub_uniform_of_mem_le
    (w := w) E hEne hb
  have ha2 := sq_groupAverageVector_sub_uniform_of_not_mem_le
    (w := w) E hEcne han
  have hu_eq : u b = u a := rfl
  have hgap : groupAverageVector w E b - groupAverageVector w E a
      = groupAverageGap w E :=
    groupAverageVector_sub_of_mem_of_not_mem (w := w) (E := E) hb han
  have hxy : groupAverageGap w E
      = (groupAverageVector w E b - u b)
        - (groupAverageVector w E a - u a) := by
    rw [← hgap, hu_eq]
    ring
  have hbeta2 : (groupAverageGap w E) ^ 2
      ≤ 2 * ((groupAverageVector w E b - u b) ^ 2
        + (groupAverageVector w E a - u a) ^ 2) := by
    rw [hxy]
    nlinarith [sq_nonneg ((groupAverageVector w E b - u b)
      + (groupAverageVector w E a - u a))]
  have hEcard : 0 < E.card := Finset.card_pos.mpr hEne
  have hOccard : 0 < (Finset.univ \ E).card := Finset.card_pos.mpr hEcne
  have hEcast : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hEcard
  have hOccast : (0 : ℝ) < ((Finset.univ \ E).card : ℝ) := by exact_mod_cast hOccard
  have hpart : (groupAverageVector w E b - u b) ^ 2
        + (groupAverageVector w E a - u a) ^ 2
      ≤ D * ((E.card : ℝ)⁻¹ + ((Finset.univ \ E).card : ℝ)⁻¹) := by
    calc
      (groupAverageVector w E b - u b) ^ 2
          + (groupAverageVector w E a - u a) ^ 2
          ≤ D / (E.card : ℝ) + D / ((Finset.univ \ E).card : ℝ) := by
            exact add_le_add (by simpa [D, w, u] using hb2)
              (by simpa [D, w, u] using ha2)
      _ = D * ((E.card : ℝ)⁻¹ + ((Finset.univ \ E).card : ℝ)⁻¹) := by
            field_simp [ne_of_gt hEcast, ne_of_gt hOccast]
  calc
    (groupAverageGap w E) ^ 2
        ≤ 2 * ((groupAverageVector w E b - u b) ^ 2
          + (groupAverageVector w E a - u a) ^ 2) := hbeta2
    _ ≤ 2 * (D * ((E.card : ℝ)⁻¹
        + ((Finset.univ \ E).card : ℝ)⁻¹)) :=
          mul_le_mul_of_nonneg_left hpart (by positivity)
    _ ≤ 2 * ((C * ((q : ℝ) ^ 4)⁻¹) *
        ((E.card : ℝ)⁻¹ + ((Finset.univ \ E).card : ℝ)⁻¹)) := by
          apply mul_le_mul_of_nonneg_left
          · exact mul_le_mul_of_nonneg_right hD (by positivity)
          · positivity
    _ = 2 * (C * ((q : ℝ) ^ 4)⁻¹) *
        ((E.card : ℝ)⁻¹ + ((Finset.univ \ E).card : ℝ)⁻¹) := by ring
lemma groupAverageGap_sq_le_four_mul
    (μ : (Fin m → Fin q) → ℝ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) {C : ℝ}
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹) :
    (groupAverageGap (averageLabelMarginal μ) E) ^ 2
      ≤ 4 * (C * ((q : ℝ) ^ 4)⁻¹) := by
  classical
  have h := groupAverageGap_sq_le_of_coordinate_bound
    (μ := μ) hm E hE hEc hdev
  have hEpos : 0 < E.card := Finset.card_pos.mpr hE
  have hEcpos : 0 < (Finset.univ \ E).card := Finset.card_pos.mpr hEc
  have hE1 : (1 : ℝ) ≤ (E.card : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hEpos)
  have hEc1 : (1 : ℝ) ≤ ((Finset.univ \ E).card : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hEcpos)
  have hiE : ((E.card : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hE1
  have hiEc : (((Finset.univ \ E).card : ℝ)⁻¹) ≤ 1 :=
    inv_le_one_of_one_le₀ hEc1
  have hcoord_nonneg :
      0 ≤ coordinateMarginalDeviationSq μ ⟨0, hm⟩ := by
    unfold coordinateMarginalDeviationSq
    exact labelVectorL2DistSq_nonneg _ _
  have hCq_nonneg : 0 ≤ C * ((q : ℝ) ^ 4)⁻¹ :=
    le_trans hcoord_nonneg (hdev ⟨0, hm⟩)
  have hnonneg : 0 ≤ 2 * (C * ((q : ℝ) ^ 4)⁻¹) := by positivity
  calc
    (groupAverageGap (averageLabelMarginal μ) E) ^ 2
        ≤ 2 * (C * ((q : ℝ) ^ 4)⁻¹) *
            ((E.card : ℝ)⁻¹ + ((Finset.univ \ E).card : ℝ)⁻¹) := h
    _ ≤ 2 * (C * ((q : ℝ) ^ 4)⁻¹) * (1 + 1) := by
          apply mul_le_mul_of_nonneg_left _ hnonneg
          exact add_le_add hiE hiEc
    _ = 4 * (C * ((q : ℝ) ^ 4)⁻¹) := by ring
theorem local_preliminary_bounds
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty) {C : ℝ}
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹) :
    paperX0 μ E ≤ (m : ℝ) * C * ((q : ℝ) ^ 4)⁻¹
      ∧ labelVectorL2Sq
          (fun a : Fin q =>
            groupAverageVector (averageLabelMarginal μ) E a
              - uniformLabelVector q a)
        ≤ C * ((q : ℝ) ^ 4)⁻¹
      ∧ (groupAverageGap (averageLabelMarginal μ) E) ^ 2
        ≤ 4 * (C * ((q : ℝ) ^ 4)⁻¹)
      ∧ ∀ s : Fin m,
          (labelMarginalGroupDeviation μ
            (groupAverageVector (averageLabelMarginal μ) E) s E) ^ 2
            ≤ (E.card : ℝ) * (m : ℝ) * C * ((q : ℝ) ^ 4)⁻¹ := by
  obtain ⟨hX, hNu⟩ := localDeviation_bounds_of_marginal_bound
    (μ := μ) hμ hm hq E hE hEc hdev
  have hbeta := groupAverageGap_sq_le_four_mul
    (μ := μ) hm E hE hEc hdev
  refine ⟨hX, hNu, hbeta, ?_⟩
  intro s
  have hZ := labelMarginalGroupDeviation_sq_le_labelMarginalX0
    μ (groupAverageVector (averageLabelMarginal μ) E) s E
  calc
    (labelMarginalGroupDeviation μ
      (groupAverageVector (averageLabelMarginal μ) E) s E) ^ 2
        ≤ (E.card : ℝ) * paperX0 μ E := by
          simpa [paperX0] using hZ
    _ ≤ (E.card : ℝ) * ((m : ℝ) * C * ((q : ℝ) ^ 4)⁻¹) :=
          mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg E.card)
    _ = (E.card : ℝ) * (m : ℝ) * C * ((q : ℝ) ^ 4)⁻¹ := by ring
lemma sq_averageLabelMarginal_sub_uniform_le_of_coordinate_bound
    {μ : (Fin m → Fin q) → ℝ} (hm : 0 < m)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (a : Fin q) :
    (averageLabelMarginal μ a - uniformLabelVector q a) ^ 2
      ≤ C * ((q : ℝ) ^ 4)⁻¹ := by
  classical
  have hJ := sum_sq_averageLabelMarginal_sub_uniform_le (μ := μ) hm
  have hcoord : (∑ s : Fin m, coordinateMarginalDeviationSq μ s)
      ≤ (m : ℝ) * (C * ((q : ℝ) ^ 4)⁻¹) := by
    calc
      (∑ s : Fin m, coordinateMarginalDeviationSq μ s)
          ≤ ∑ s : Fin m, C * ((q : ℝ) ^ 4)⁻¹ :=
            Finset.sum_le_sum (fun s _ => hdev s)
      _ = (m : ℝ) * (C * ((q : ℝ) ^ 4)⁻¹) := by simp
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hD : (∑ b : Fin q,
      (averageLabelMarginal μ b - uniformLabelVector q b) ^ 2)
      ≤ C * ((q : ℝ) ^ 4)⁻¹ := by
    calc
      (∑ b : Fin q,
          (averageLabelMarginal μ b - uniformLabelVector q b) ^ 2)
          ≤ (m : ℝ)⁻¹ * ∑ s : Fin m,
              coordinateMarginalDeviationSq μ s := hJ
      _ ≤ (m : ℝ)⁻¹ * ((m : ℝ) * (C * ((q : ℝ) ^ 4)⁻¹)) :=
            mul_le_mul_of_nonneg_left hcoord (by positivity)
      _ = C * ((q : ℝ) ^ 4)⁻¹ := by field_simp [hm0]
  exact (Finset.single_le_sum
    (fun b _ => sq_nonneg
      (averageLabelMarginal μ b - uniformLabelVector q b))
    (Finset.mem_univ a)).trans hD

lemma sum_sq_averageLabelMarginal_sub_groupAverage_le_of_coordinate_bound
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹) :
    (∑ a : Fin q,
        (averageLabelMarginal μ a
          - groupAverageVector (averageLabelMarginal μ) E a) ^ 2)
      ≤ C * ((q : ℝ) ^ 4)⁻¹ := by
  have hmul := mul_labelVectorL2Sq_average_sub_groupAverage_le_paperX0
    (μ := μ) hm E hE hEc
  have hX := (localDeviation_bounds_of_marginal_bound
    (μ := μ) hμ hm hq E hE hEc hdev).1
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmul' : (m : ℝ) *
      (∑ a : Fin q,
        (averageLabelMarginal μ a
          - groupAverageVector (averageLabelMarginal μ) E a) ^ 2)
      ≤ (m : ℝ) * (C * ((q : ℝ) ^ 4)⁻¹) :=
    hmul.trans (by simpa [paperX0, mul_assoc] using hX)
  exact le_of_mul_le_mul_left hmul' hmpos

lemma sq_averageLabelMarginal_sub_groupAverage_le_of_coordinate_bound
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (a : Fin q) :
    (averageLabelMarginal μ a
      - groupAverageVector (averageLabelMarginal μ) E a) ^ 2
      ≤ C * ((q : ℝ) ^ 4)⁻¹ := by
  have hsum := sum_sq_averageLabelMarginal_sub_groupAverage_le_of_coordinate_bound
    (μ := μ) hμ hm hq E hE hEc hdev
  exact (Finset.single_le_sum
    (fun b _ => sq_nonneg
      (averageLabelMarginal μ b
        - groupAverageVector (averageLabelMarginal μ) E b))
    (Finset.mem_univ a)).trans hsum


lemma abs_averageLabelMarginal_sub_uniform_le_sqrt_of_coordinate_bound
    {μ : (Fin m → Fin q) → ℝ} (hm : 0 < m)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (a : Fin q) :
    |averageLabelMarginal μ a - uniformLabelVector q a|
      ≤ Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹) := by
  have hsq := sq_averageLabelMarginal_sub_uniform_le_of_coordinate_bound
    (μ := μ) hm hdev a
  have h := Real.sqrt_le_sqrt hsq
  simpa [Real.sqrt_sq_eq_abs] using h

lemma abs_averageLabelMarginal_sub_groupAverage_le_sqrt_of_coordinate_bound
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (a : Fin q) :
    |averageLabelMarginal μ a
        - groupAverageVector (averageLabelMarginal μ) E a|
      ≤ Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹) := by
  have hsq := sq_averageLabelMarginal_sub_groupAverage_le_of_coordinate_bound
    (μ := μ) hμ hm hq E hE hEc hdev a
  have h := Real.sqrt_le_sqrt hsq
  simpa [Real.sqrt_sq_eq_abs] using h
lemma abs_groupAverageVector_sub_uniform_le_of_abs_bound {q : ℕ}
    (w : Fin q → ℝ) (E : Finset (Fin q))
    (hE : E.Nonempty) (hEc : (Finset.univ \ E).Nonempty)
    {s : ℝ} (hs0 : 0 ≤ s)
    (hδ : ∀ z : Fin q,
      |w z - uniformLabelVector q z| ≤ s) :
    ∀ a : Fin q,
      |groupAverageVector w E a - uniformLabelVector q a| ≤ s := by
  classical
  intro a
  by_cases ha : a ∈ E
  · have hcpos : 0 < E.card := Finset.card_pos.mpr hE
    have hc : (E.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcpos)
    rw [groupAverageVector_eq_of_mem (w := w) ha]
    have hu_sum : (∑ z ∈ E, uniformLabelVector q z)
        = (E.card : ℝ) * uniformLabelVector q a := by
      simp [uniformLabelVector]
    have hua : uniformLabelVector q a
        = (∑ z ∈ E, uniformLabelVector q z) / (E.card : ℝ) := by
      rw [hu_sum]
      field_simp [hc]
    rw [hua, ← sub_div, ← Finset.sum_sub_distrib]
    rw [abs_div]
    rw [show |(E.card : ℝ)| = (E.card : ℝ) from
      abs_of_nonneg (Nat.cast_nonneg _)]
    have hnum : |∑ z ∈ E, (w z - uniformLabelVector q z)|
        ≤ ∑ z ∈ E, |w z - uniformLabelVector q z| :=
      Finset.abs_sum_le_sum_abs _ _
    have hnum' : (∑ z ∈ E, |w z - uniformLabelVector q z|)
        ≤ (E.card : ℝ) * s := by
      calc
        (∑ z ∈ E, |w z - uniformLabelVector q z|)
            ≤ ∑ _z ∈ E, s := by
              apply Finset.sum_le_sum
              intro z _
              exact hδ z
        _ = (E.card : ℝ) * s := by simp
    calc
      |∑ z ∈ E, (w z - uniformLabelVector q z)| / (E.card : ℝ)
          ≤ (∑ z ∈ E, |w z - uniformLabelVector q z|) / (E.card : ℝ) :=
            div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
      _ ≤ ((E.card : ℝ) * s) / (E.card : ℝ) :=
            div_le_div_of_nonneg_right hnum' (Nat.cast_nonneg _)
      _ = s := by field_simp [hc]
  · let C := Finset.univ \ E
    have hCne : C.Nonempty := hEc
    have haC : a ∈ C := by simp [C, ha]
    have hcpos : 0 < C.card := Finset.card_pos.mpr hCne
    have hc : (C.card : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcpos)
    rw [groupAverageVector_eq_of_not_mem (w := w) ha]
    have hu_sum : (∑ z ∈ C, uniformLabelVector q z)
        = (C.card : ℝ) * uniformLabelVector q a := by
      simp [C, uniformLabelVector]
    have hua : uniformLabelVector q a
        = (∑ z ∈ C, uniformLabelVector q z) / (C.card : ℝ) := by
      rw [hu_sum]
      field_simp [hc]
    rw [hua, ← sub_div, ← Finset.sum_sub_distrib]
    rw [abs_div]
    rw [show |(C.card : ℝ)| = (C.card : ℝ) from
      abs_of_nonneg (Nat.cast_nonneg _)]
    have hnum : |∑ z ∈ C, (w z - uniformLabelVector q z)|
        ≤ ∑ z ∈ C, |w z - uniformLabelVector q z| :=
      Finset.abs_sum_le_sum_abs _ _
    have hnum' : (∑ z ∈ C, |w z - uniformLabelVector q z|)
        ≤ (C.card : ℝ) * s := by
      calc
        (∑ z ∈ C, |w z - uniformLabelVector q z|)
            ≤ ∑ _z ∈ C, s := by
              apply Finset.sum_le_sum
              intro z _
              exact hδ z
        _ = (C.card : ℝ) * s := by simp
    calc
      |∑ z ∈ C, (w z - uniformLabelVector q z)| / (C.card : ℝ)
          ≤ (∑ z ∈ C, |w z - uniformLabelVector q z|) / (C.card : ℝ) :=
            div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
      _ ≤ ((C.card : ℝ) * s) / (C.card : ℝ) :=
            div_le_div_of_nonneg_right hnum' (Nat.cast_nonneg _)
      _ = s := by field_simp [hc]

lemma abs_groupAverageVector_le_of_coordinate_bound
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (a : Fin q) :
    |groupAverageVector (averageLabelMarginal μ) E a|
      ≤ Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹) + (q : ℝ)⁻¹ := by
  classical
  have hδ := abs_averageLabelMarginal_sub_uniform_le_sqrt_of_coordinate_bound
    (μ := μ) hm hdev
  have hbase := abs_groupAverageVector_sub_uniform_le_of_abs_bound
    (w := averageLabelMarginal μ) E hE hEc
    (s := Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹)) (Real.sqrt_nonneg _) hδ
  have htri : |groupAverageVector (averageLabelMarginal μ) E a|
      ≤ |groupAverageVector (averageLabelMarginal μ) E a
            - uniformLabelVector q a|
          + |uniformLabelVector q a| := by
    have h := abs_add_le
      (groupAverageVector (averageLabelMarginal μ) E a
        - uniformLabelVector q a) (uniformLabelVector q a)
    have heq : groupAverageVector (averageLabelMarginal μ) E a
        - uniformLabelVector q a + uniformLabelVector q a
        = groupAverageVector (averageLabelMarginal μ) E a := by ring
    simpa [heq] using h
  have hu : |uniformLabelVector q a| = (q : ℝ)⁻¹ := by
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    simp [uniformLabelVector, abs_of_nonneg (le_of_lt (inv_pos.mpr hqpos))]
  calc
    |groupAverageVector (averageLabelMarginal μ) E a|
        ≤ |groupAverageVector (averageLabelMarginal μ) E a
              - uniformLabelVector q a|
            + |uniformLabelVector q a| := htri
    _ ≤ Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹)
            + |uniformLabelVector q a| :=
          by linarith [hbase a]
    _ = Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹) + (q : ℝ)⁻¹ := by
          rw [hu]
lemma abs_permutedProductSum_sub_le_of_coordinate_bound
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq : 0 < q) (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {r : ℕ} (hr : 1 ≤ r)
    (σ : Fin r → Equiv.Perm (Fin q))
    (hσ : ∀ t : Fin r, ∀ z : Fin q,
      z ∈ E ↔ σ t z ∈ E) :
    |permutedProductSum r (averageLabelMarginal μ) σ
        - permutedProductSum r
            (groupAverageVector (averageLabelMarginal μ) E) σ|
      ≤ (∑ z : Fin q,
          (averageLabelMarginal μ z
            - groupAverageVector (averageLabelMarginal μ) E z) ^ 2)
        * ∑ j ∈ Finset.range (r - 1),
            (((Finset.powersetCard (2 + j)
                (Finset.univ : Finset (Fin r))).card : ℝ)
              * (Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹)) ^ j
              * (Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹) + (q : ℝ)⁻¹)
                  ^ (r - (2 + j))) := by
  classical
  let w : Fin q → ℝ := averageLabelMarginal μ
  let v : Fin q → ℝ := groupAverageVector w E
  have hvconst : GroupConstantOn v E :=
    groupAverageVector_groupConstant w E hE hEc
  have hzeroE : (∑ z ∈ E, (w z - v z)) = 0 := by
    dsimp [w, v]
    rw [Finset.sum_sub_distrib,
      sum_groupAverageVector_eq_of_nonempty hE, sub_self]
  have hzeroEc : (∑ z ∈ Finset.univ \ E, (w z - v z)) = 0 := by
    dsimp [w, v]
    rw [Finset.sum_sub_distrib,
      sum_groupAverageVector_compl_eq_of_nonempty hEc, sub_self]
  have hM : ∀ z : Fin q, |w z - v z|
      ≤ Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹) := by
    intro z
    exact abs_averageLabelMarginal_sub_groupAverage_le_sqrt_of_coordinate_bound
      (μ := μ) hμ hm hq E hE hEc hdev z
  have hB : ∀ z : Fin q, |v z|
      ≤ Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹) + (q : ℝ)⁻¹ := by
    intro z
    exact abs_groupAverageVector_le_of_coordinate_bound
      (μ := μ) hμ hm hq E hE hEc hdev z
  have hsqrt0 : 0 ≤ Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹) := Real.sqrt_nonneg _
  have hqinv0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
  have hB0 : 0 ≤ Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹) + (q : ℝ)⁻¹ :=
    add_nonneg hsqrt0 hqinv0
  simpa [w, v] using
    abs_permutedProductSum_sub_le_high r hr w v σ E hσ hvconst
      hzeroE hzeroEc hB0 hsqrt0 hB hM
lemma sqrt_mul_q4inv_le_sqrt {q : ℕ} (hq : 1 ≤ q) {C : ℝ} (hC : 0 ≤ C) :
    Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹) ≤ Real.sqrt C := by
  classical
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hq4pos : (0 : ℝ) < (q : ℝ) ^ 4 := pow_pos hqpos 4
  have hq4ge : (1 : ℝ) ≤ (q : ℝ) ^ 4 := by
    calc
      (1 : ℝ) = (1 : ℝ) ^ 4 := by norm_num
      _ ≤ (q : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hqR 4
  have hq4inv_le : ((q : ℝ) ^ 4)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ hq4ge
  have hCinvle : C * ((q : ℝ) ^ 4)⁻¹ ≤ C := by
    simpa using mul_le_mul_of_nonneg_left hq4inv_le hC
  exact Real.sqrt_le_sqrt hCinvle

lemma sqrt_mul_q4inv_add_inv_le {q : ℕ} (hq : 1 ≤ q) {C : ℝ} (hC : 0 ≤ C) :
    Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹) + (q : ℝ)⁻¹
      ≤ Real.sqrt C + 1 := by
  have h1 := sqrt_mul_q4inv_le_sqrt hq hC
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h2 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hqR
  linarith
lemma abs_permutedProductSum_sub_le_higher_order
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {r : ℕ} (hr : 1 ≤ r)
    (σ : Fin r → Equiv.Perm (Fin q))
    (hσ : ∀ t : Fin r, ∀ z : Fin q,
      z ∈ E ↔ σ t z ∈ E) :
    |permutedProductSum r (averageLabelMarginal μ) σ
        - permutedProductSum r
            (groupAverageVector (averageLabelMarginal μ) E) σ|
      ≤ ((r : ℝ) * (2 : ℝ) ^ r * (Real.sqrt C + 1) ^ (r - 2))
        * ∑ z : Fin q,
            (averageLabelMarginal μ z
              - groupAverageVector (averageLabelMarginal μ) E z) ^ 2 := by
  classical
  let w : Fin q → ℝ := averageLabelMarginal μ
  let v : Fin q → ℝ := groupAverageVector w E
  let M0 : ℝ := Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹)
  let B0 : ℝ := M0 + (q : ℝ)⁻¹
  let K : ℝ := Real.sqrt C + 1
  let D : ℝ := ∑ z : Fin q, (w z - v z) ^ 2
  have hbig := abs_permutedProductSum_sub_le_of_coordinate_bound
    (μ := μ) hμ hm (by omega) E hE hEc hdev hr σ hσ
  have hMle : M0 ≤ K := by
    dsimp [M0, K]
    have h := sqrt_mul_q4inv_le_sqrt hq1 hC0
    linarith [Real.sqrt_nonneg C]
  have hBle : B0 ≤ K := by
    dsimp [B0, M0, K]
    exact sqrt_mul_q4inv_add_inv_le hq1 hC0
  have hM0non : 0 ≤ M0 := Real.sqrt_nonneg _
  have hqinv0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
  have hB0non : 0 ≤ B0 := add_nonneg hM0non hqinv0
  have hK0 : 0 ≤ K := by positivity
  have hterm : ∀ j ∈ Finset.range (r - 1),
      (((Finset.powersetCard (2 + j)
          (Finset.univ : Finset (Fin r))).card : ℝ)
        * M0 ^ j * B0 ^ (r - (2 + j))) ≤ (2 : ℝ) ^ r * K ^ (r - 2) := by
    intro j hj
    have hjlt : j < r - 1 := Finset.mem_range.mp hj
    have hjle : j ≤ r - 2 := by omega
    have hpowsum : j + (r - (2 + j)) = r - 2 := by omega
    have hjp : M0 ^ j ≤ K ^ j := pow_le_pow_left₀ hM0non hMle j
    have hbp : B0 ^ (r - (2 + j)) ≤ K ^ (r - (2 + j)) :=
      pow_le_pow_left₀ hB0non hBle _
    have hprod : M0 ^ j * B0 ^ (r - (2 + j)) ≤ K ^ (r - 2) := by
      calc
        M0 ^ j * B0 ^ (r - (2 + j))
            ≤ K ^ j * K ^ (r - (2 + j)) :=
              mul_le_mul hjp hbp (pow_nonneg hB0non _) (pow_nonneg hK0 _)
        _ = K ^ (r - 2) := by rw [← pow_add, hpowsum]
    have hcardNat : (Finset.powersetCard (2 + j)
        (Finset.univ : Finset (Fin r))).card
        ≤ ((Finset.univ : Finset (Fin r)).powerset).card := by
      apply Finset.card_le_card
      intro S hS
      rw [Finset.mem_powerset]
      exact (Finset.mem_powersetCard.mp hS).1
    have hcard : ((Finset.powersetCard (2 + j)
        (Finset.univ : Finset (Fin r))).card : ℝ) ≤ (2 : ℝ) ^ r := by
      have hc : ((Finset.powersetCard (2 + j)
          (Finset.univ : Finset (Fin r))).card : ℝ)
          ≤ (((Finset.univ : Finset (Fin r)).powerset).card : ℝ) := by
        exact_mod_cast hcardNat
      have hc2 : (((Finset.univ : Finset (Fin r)).powerset).card : ℝ)
          = (2 : ℝ) ^ r := by
        rw [Finset.card_powerset]
        simp
      simpa [hc2] using hc
    have hcard0 : (0 : ℝ) ≤ ((Finset.powersetCard (2 + j)
        (Finset.univ : Finset (Fin r))).card : ℝ) := Nat.cast_nonneg _
    calc
      (((Finset.powersetCard (2 + j)
          (Finset.univ : Finset (Fin r))).card : ℝ)
        * M0 ^ j * B0 ^ (r - (2 + j)))
          ≤ ((Finset.powersetCard (2 + j)
              (Finset.univ : Finset (Fin r))).card : ℝ) * K ^ (r - 2) := by
            calc
              (((Finset.powersetCard (2 + j)
                  (Finset.univ : Finset (Fin r))).card : ℝ)
                * M0 ^ j * B0 ^ (r - (2 + j)))
                  = ((Finset.powersetCard (2 + j)
                      (Finset.univ : Finset (Fin r))).card : ℝ)
                      * (M0 ^ j * B0 ^ (r - (2 + j))) := by ring
              _ ≤ ((Finset.powersetCard (2 + j)
                      (Finset.univ : Finset (Fin r))).card : ℝ)
                      * K ^ (r - 2) :=
                    mul_le_mul_of_nonneg_left hprod hcard0
      _ ≤ (2 : ℝ) ^ r * K ^ (r - 2) :=
            mul_le_mul_of_nonneg_right hcard (pow_nonneg hK0 _)
  have hsum : (∑ j ∈ Finset.range (r - 1),
      (((Finset.powersetCard (2 + j)
          (Finset.univ : Finset (Fin r))).card : ℝ)
        * M0 ^ j * B0 ^ (r - (2 + j))))
      ≤ (r : ℝ) * ((2 : ℝ) ^ r * K ^ (r - 2)) := by
    calc
      (∑ j ∈ Finset.range (r - 1),
          (((Finset.powersetCard (2 + j)
              (Finset.univ : Finset (Fin r))).card : ℝ)
            * M0 ^ j * B0 ^ (r - (2 + j))))
          ≤ (Finset.range (r - 1)).card • ((2 : ℝ) ^ r * K ^ (r - 2)) :=
            Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ((r - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * K ^ (r - 2)) := by simp
      _ ≤ (r : ℝ) * ((2 : ℝ) ^ r * K ^ (r - 2)) := by
            apply mul_le_mul_of_nonneg_right
            · exact_mod_cast Nat.sub_le r 1
            · positivity
  have hD0 : 0 ≤ D := by
    dsimp [D]
    exact Finset.sum_nonneg (fun z _ => sq_nonneg _)
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range (r - 1),
      (((Finset.powersetCard (2 + j)
          (Finset.univ : Finset (Fin r))).card : ℝ)
        * M0 ^ j * B0 ^ (r - (2 + j))) := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM0non _))
      (pow_nonneg hB0non _)
  calc
    |permutedProductSum r w σ - permutedProductSum r v σ|
        ≤ D * ∑ j ∈ Finset.range (r - 1),
            (((Finset.powersetCard (2 + j)
                (Finset.univ : Finset (Fin r))).card : ℝ)
              * M0 ^ j * B0 ^ (r - (2 + j))) := by
          simpa [w, v, D, M0, B0] using hbig
    _ ≤ D * ((r : ℝ) * ((2 : ℝ) ^ r * K ^ (r - 2))) :=
          mul_le_mul_of_nonneg_left hsum hD0
    _ = ((r : ℝ) * (2 : ℝ) ^ r * (Real.sqrt C + 1) ^ (r - 2)) * D := by
          dsimp [K]
          ring
noncomputable def rowGaugePairRelations {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q)) :
    PairRelations (m + 1) (Fin m → Fin q) := by
  classical
  refine fun i j => ?_
  by_cases h : i.val < j.val
  · exact Finset.univ.filter (fun ab : (Fin m → Fin q) × (Fin m → Fin q) =>
      ab.2 ⟨i.val, by omega⟩
        ≠ ((P ⟨i.val, by omega⟩)⁻¹ * P ⟨j.val - 1, by omega⟩)
            (ab.1 ⟨j.val - 1, by omega⟩))
  · exact Finset.univ

lemma mem_rowGaugePairRelations_iff {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (i j : Fin (m + 1)) (hij : i.val < j.val)
    (a b : Fin m → Fin q) :
    (a, b) ∈ rowGaugePairRelations P i j ↔
      b ⟨i.val, by omega⟩
        ≠ ((P ⟨i.val, by omega⟩)⁻¹ * P ⟨j.val - 1, by omega⟩)
            (a ⟨j.val - 1, by omega⟩) := by
  classical
  unfold rowGaugePairRelations
  rw [dif_pos hij]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

lemma graphEvent_rowGaugePairRelations_iff {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (H : SimpleGraph (Fin (m + 1)))
    (C : Fin (m + 1) → (Fin m → Fin q)) :
    GraphEvent (rowGaugePairRelations P) H C ↔
      rowGaugeBadEvent P H C := by
  classical
  unfold GraphEvent rowGaugeBadEvent
  constructor
  · intro h i j hij hadj
    have hnot := h i j hij hadj
    rw [mem_rowGaugePairRelations_iff P i j hij (C i) (C j)] at hnot
    exact not_not.mp hnot
  · intro h i j hij hadj
    intro hmem
    rw [mem_rowGaugePairRelations_iff P i j hij (C i) (C j)] at hmem
    exact hmem (h i j hij hadj)

lemma rowGaugeBadProb_eq_pGraph {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ)
    (H : SimpleGraph (Fin (m + 1))) :
    rowGaugeBadProb P μ H = pGraph μ (rowGaugePairRelations P) H := by
  classical
  unfold rowGaugeBadProb pGraph
  apply eventProb_congr
  intro C
  exact (graphEvent_rowGaugePairRelations_iff P H C).symm
noncomputable def edgeGauge {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (i j : Fin (m + 1)) : Equiv.Perm (Fin q) := by
  classical
  by_cases hij : i.val < j.val
  · exact (P ⟨i.val, by omega⟩)⁻¹ * P ⟨j.val - 1, by omega⟩
  · by_cases hji : j.val < i.val
    · exact (((P ⟨j.val, by omega⟩)⁻¹ * P ⟨i.val - 1, by omega⟩))⁻¹
    · exact 1

lemma edgeGauge_of_lt {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (i j : Fin (m + 1)) (hij : i.val < j.val) :
    edgeGauge P i j = gaugePerm P i j hij := by
  classical
  unfold edgeGauge gaugePerm
  rw [dif_pos hij]

lemma edgeGauge_of_gt {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (i j : Fin (m + 1)) (hji : j.val < i.val) :
    edgeGauge P i j = (gaugePerm P j i hji)⁻¹ := by
  classical
  have hnot : ¬ i.val < j.val := by omega
  unfold edgeGauge gaugePerm
  rw [dif_neg hnot, dif_pos hji]

lemma rowGaugeBadEvent_constWord_edgeGauge {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (H : SimpleGraph (Fin (m + 1)))
    (a : Fin (m + 1) → Fin q)
    (hbad : rowGaugeBadEvent P H
      (fun t : Fin (m + 1) => fun _ : Fin m => a t))
    {i j : Fin (m + 1)} (hne : i ≠ j) (hAdj : H.Adj i j) :
    a j = edgeGauge P i j (a i) := by
  classical
  rcases lt_or_gt_of_ne hne with hij | hji
  · rw [edgeGauge_of_lt P i j hij]
    exact hbad i j hij hAdj
  · rw [edgeGauge_of_gt P i j hji]
    have h := hbad j i hji hAdj.symm
    calc
      a j = (gaugePerm P j i hji).symm
          ((gaugePerm P j i hji) (a j)) :=
            (Equiv.symm_apply_apply (gaugePerm P j i hji) (a j)).symm
      _ = (gaugePerm P j i hji).symm (a i) :=
            congrArg (gaugePerm P j i hji).symm h.symm
noncomputable def walkPerm {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} {u v : Fin (m + 1)}
    (w : H.Walk u v) : Equiv.Perm (Fin q) :=
  SimpleGraph.Walk.rec
    (motive := fun _ _ _ => Equiv.Perm (Fin q))
    1
    (fun {_u _v _w} _h _p ih => ih * edgeGauge P _u _v)
    w

lemma walkPerm_spec {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} {u v : Fin (m + 1)}
    (w : H.Walk u v) (a : Fin (m + 1) → Fin q)
    (hbad : rowGaugeBadEvent P H
      (fun t : Fin (m + 1) => fun _ : Fin m => a t)) :
    a v = walkPerm P w (a u) := by
  classical
  induction w generalizing a with
  | nil =>
      simp [walkPerm]
  | cons h p ih =>
      have hv := rowGaugeBadEvent_constWord_edgeGauge P H a hbad h.ne h
      have hrec := ih a hbad
      simp only [walkPerm, Equiv.Perm.mul_apply] at hrec ⊢
      rw [← hv]
      exact hrec
lemma edgeGauge_mul_edgeGauge {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {i j : Fin (m + 1)} (hne : i ≠ j) :
    edgeGauge P i j * edgeGauge P j i = 1 := by
  classical
  rcases lt_or_gt_of_ne hne with h | h
  · rw [edgeGauge_of_lt P i j h, edgeGauge_of_gt P j i h]
    simp
  · rw [edgeGauge_of_gt P i j h, edgeGauge_of_lt P j i h]
    simp

lemma edgeGauge_inv_eq {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {i j : Fin (m + 1)} (hne : i ≠ j) :
    edgeGauge P j i = (edgeGauge P i j)⁻¹ := by
  have h := edgeGauge_mul_edgeGauge (i := i) (j := j) P hne
  exact eq_inv_of_mul_eq_one_right h
lemma walkPerm_append {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} {u v w : Fin (m + 1)}
    (p : H.Walk u v) (q : H.Walk v w) :
    walkPerm P (p.append q) = walkPerm P q * walkPerm P p := by
  classical
  induction p with
  | nil =>
      simp [walkPerm]
  | cons h p ih =>
      simp only [SimpleGraph.Walk.append, walkPerm, Equiv.Perm.mul_apply,
        Equiv.Perm.one_apply] at ih ⊢
      rw [ih]
      rw [mul_assoc]
lemma walkPerm_reverse {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} {u v : Fin (m + 1)}
    (w : H.Walk u v) :
    walkPerm P w.reverse = (walkPerm P w)⁻¹ := by
  classical
  induction w with
  | nil =>
      simp [walkPerm]
  | cons h p ih =>
      rw [SimpleGraph.Walk.reverse_cons, walkPerm_append]
      simp only [walkPerm, one_mul] at ih ⊢
      rw [ih, edgeGauge_inv_eq P h.ne]
      rw [mul_inv_rev]
lemma walkPerm_backtrack {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} {u v : Fin (m + 1)}
    (h : H.Adj u v) :
    walkPerm P
      (SimpleGraph.Walk.cons h
        (SimpleGraph.Walk.cons h.symm SimpleGraph.Walk.nil)) = 1 := by
  classical
  simp only [walkPerm, one_mul]
  exact edgeGauge_mul_edgeGauge (i := v) (j := u) P h.ne.symm
lemma walkPerm_cons_nil {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} {u v : Fin (m + 1)}
    (h : H.Adj u v) :
    walkPerm P (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
      = edgeGauge P u v := by
  classical
  simp [walkPerm]

lemma walkPerm_concat {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} {u v w : Fin (m + 1)}
    (p : H.Walk u v) (h : H.Adj v w) :
    walkPerm P (p.concat h) = edgeGauge P v w * walkPerm P p := by
  classical
  rw [show p.concat h = p.append (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil)
    from rfl]
  rw [walkPerm_append, walkPerm_cons_nil]
noncomputable def rootPath {m : ℕ} {H : SimpleGraph (Fin (m + 1))}
    (hH : H.IsTree) (r v : Fin (m + 1)) : H.Walk r v :=
  (hH.existsUnique_path r v).choose

lemma rootPath_isPath {m : ℕ} {H : SimpleGraph (Fin (m + 1))}
    (hH : H.IsTree) (r v : Fin (m + 1)) :
    (rootPath hH r v).IsPath :=
  (hH.existsUnique_path r v).choose_spec.1

lemma eq_rootPath_of_isPath {m : ℕ} {H : SimpleGraph (Fin (m + 1))}
    (hH : H.IsTree) (r v : Fin (m + 1)) (p : H.Walk r v) (hp : p.IsPath) :
    p = rootPath hH r v :=
  (hH.existsUnique_path r v).choose_spec.2 p hp

noncomputable def rootPerm {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q)) {H : SimpleGraph (Fin (m + 1))}
    (hH : H.IsTree) (r v : Fin (m + 1)) : Equiv.Perm (Fin q) :=
  walkPerm P (rootPath hH r v)
lemma rootPerm_step {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} (hH : H.IsTree)
    (r u v : Fin (m + 1)) (hAdj : H.Adj u v) :
    rootPerm P hH r v = edgeGauge P u v * rootPerm P hH r u := by
  classical
  let p := rootPath hH r u
  have hp : p.IsPath := rootPath_isPath hH r u
  by_cases hv : v ∈ p.support
  · let q := rootPath hH r v
    have hq : q.IsPath := rootPath_isPath hH r v
    have hqeq : rootPath hH r u = q.concat hAdj.symm := by
      simpa [q, p] using hH.isAcyclic.path_concat
        (p := q) (q := p) hq hp hAdj.symm hv
    have h1 : rootPerm P hH r u
        = edgeGauge P v u * rootPerm P hH r v := by
      simp only [rootPerm]
      rw [hqeq, walkPerm_concat]
    calc
      rootPerm P hH r v
          = (edgeGauge P u v * edgeGauge P v u) * rootPerm P hH r v := by
            rw [edgeGauge_mul_edgeGauge P hAdj.ne]
            simp
      _ = edgeGauge P u v * (edgeGauge P v u * rootPerm P hH r v) :=
            mul_assoc _ _ _
      _ = edgeGauge P u v * rootPerm P hH r u := by rw [← h1]
  · have hpath : (p.concat hAdj).IsPath := hp.concat hv hAdj
    have hq : rootPath hH r v = p.concat hAdj :=
      (eq_rootPath_of_isPath hH r v (p.concat hAdj) hpath).symm
    calc
      rootPerm P hH r v = walkPerm P (p.concat hAdj) := by
        simp only [rootPerm, hq]
      _ = edgeGauge P u v * walkPerm P p := walkPerm_concat P p hAdj
      _ = edgeGauge P u v * rootPerm P hH r u := rfl
lemma rootPerm_root {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} (hH : H.IsTree)
    (r : Fin (m + 1)) :
    rootPerm P hH r r = 1 := by
  classical
  have hp : (rootPath hH r r).IsPath := rootPath_isPath hH r r
  have hnil : rootPath hH r r = SimpleGraph.Walk.nil := by
    simpa using (SimpleGraph.Walk.isPath_iff_nil.mp hp)
  simp [rootPerm, hnil, walkPerm]

lemma rowGaugeBadEvent_constWord_tree_iff {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} (hH : H.IsTree)
    (r : Fin (m + 1)) (a : Fin (m + 1) → Fin q) :
    rowGaugeBadEvent P H
        (fun t : Fin (m + 1) => fun _ : Fin m => a t)
      ↔ ∀ v : Fin (m + 1),
          a v = rootPerm P hH r v (a r) := by
  classical
  constructor
  · intro hbad v
    have hspec := walkPerm_spec P (rootPath hH r v) a hbad
    simpa [rootPerm] using hspec
  · intro h i j hij hAdj
    have hstep := rootPerm_step P hH r i j hAdj
    have hval : rootPerm P hH r j (a r)
        = edgeGauge P i j (rootPerm P hH r i (a r)) := by
      simp only [hstep, Equiv.Perm.mul_apply]
    calc
      a j = rootPerm P hH r j (a r) := h j
      _ = edgeGauge P i j (rootPerm P hH r i (a r)) := hval
      _ = edgeGauge P i j (a i) := by rw [h i]
      _ = gaugePerm P i j hij (a i) := by rw [edgeGauge_of_lt P i j hij]
lemma rowGaugeBadProb_tree_constantRowLaw_eq_rootSum {m q : ℕ} (hm : 0 < m)
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} (hH : H.IsTree)
    (r : Fin (m + 1)) (w : Fin q → ℝ) :
    rowGaugeBadProb P (constantRowLaw (m := m) w) H
      = permutedProductSum (m + 1) w (rootPerm P hH r) := by
  classical
  let S : Finset (Fin (m + 1) → Fin q) :=
    Finset.univ.filter (fun a => rowGaugeBadEvent P H
      (fun t : Fin (m + 1) => fun _ : Fin m => a t))
  let rootAssignment : Fin q → (Fin (m + 1) → Fin q) :=
    fun z v => rootPerm P hH r v z
  have hroot : ∀ z : Fin q, rootAssignment z r = z := by
    intro z
    simp [rootAssignment, rootPerm_root P hH r]
  have hmem : ∀ z : Fin q, rootAssignment z ∈ S := by
    intro z
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rowGaugeBadEvent_constWord_tree_iff P hH r (rootAssignment z)]
    intro v
    simp [rootAssignment, hroot z]
  have hinj : Function.Injective rootAssignment := by
    intro z1 z2 h
    have := congrFun h r
    simpa [hroot z1, hroot z2] using this
  have hsurj : ∀ a ∈ S, ∃ z : Fin q, rootAssignment z = a := by
    intro a ha
    have hbad : rowGaugeBadEvent P H
        (fun t : Fin (m + 1) => fun _ : Fin m => a t) := by
      simpa [S] using ha
    refine ⟨a r, ?_⟩
    funext v
    simpa [rootAssignment] using
      ((rowGaugeBadEvent_constWord_tree_iff P hH r a).mp hbad v).symm
  rw [rowGaugeBadProb_constantRowLaw hm P w H]
  rw [← Finset.sum_filter]
  change (∑ a ∈ S, ∏ v : Fin (m + 1), w (a v)) = _
  symm
  apply Finset.sum_bij (fun z _ => rootAssignment z)
  · intro z _
    exact hmem z
  · intro z1 _ z2 _ h
    exact hinj h
  · intro a ha
    obtain ⟨z, hz⟩ := hsurj a ha
    exact ⟨z, Finset.mem_univ z, hz⟩
  · intro z _
    simp [rootAssignment]
lemma perm_inv_preserves {q : ℕ} (σ : Equiv.Perm (Fin q))
    (E : Finset (Fin q))
    (hσ : ∀ z : Fin q, z ∈ E ↔ σ z ∈ E) :
    ∀ z : Fin q, z ∈ E ↔ σ.symm z ∈ E := by
  intro z
  have h := hσ (σ.symm z)
  simpa using h.symm

lemma edgeGauge_preserves {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (E : Finset (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    {i j : Fin (m + 1)} (hne : i ≠ j) :
    ∀ z : Fin q, z ∈ E ↔ edgeGauge P i j z ∈ E := by
  classical
  rcases lt_or_gt_of_ne hne with h | h
  · rw [edgeGauge_of_lt P i j h]
    exact gaugePerm_preserves P E hP i j h
  · rw [edgeGauge_of_gt P i j h]
    exact perm_inv_preserves (gaugePerm P j i h) E
      (gaugePerm_preserves P E hP j i h)

lemma walkPerm_preserves {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (E : Finset (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    {H : SimpleGraph (Fin (m + 1))} {u v : Fin (m + 1)}
    (w : H.Walk u v) :
    ∀ z : Fin q, z ∈ E ↔ walkPerm P w z ∈ E := by
  classical
  induction w with
  | nil =>
      simp [walkPerm]
  | cons h p ih =>
      intro z
      have hedge := edgeGauge_preserves P E hP h.ne
      simp only [walkPerm, Equiv.Perm.mul_apply]
      exact (hedge z).trans (ih _)

lemma rootPerm_preserves {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (E : Finset (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    {H : SimpleGraph (Fin (m + 1))} (hH : H.IsTree)
    (r v : Fin (m + 1)) :
    ∀ z : Fin q, z ∈ E ↔ rootPerm P hH r v z ∈ E :=
  walkPerm_preserves P E hP (rootPath hH r v)
lemma tree_permutedProductSum_comparison
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    {H : SimpleGraph (Fin (m + 1))} (hH : H.IsTree)
    (r : Fin (m + 1)) :
    |permutedProductSum (m + 1) (averageLabelMarginal μ)
          (rootPerm P hH r)
        - permutedProductSum (m + 1)
            (groupAverageVector (averageLabelMarginal μ) E)
            (rootPerm P hH r)|
      ≤ (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1)
          * (Real.sqrt C + 1) ^ (m - 1))
        * ∑ z : Fin q,
            (averageLabelMarginal μ z
              - groupAverageVector (averageLabelMarginal μ) E z) ^ 2 := by
  classical
  have h := abs_permutedProductSum_sub_le_higher_order
    (μ := μ) hμ hm hq1 hC0 E hE hEc hdev (r := m + 1) (by omega)
    (rootPerm P hH r) (rootPerm_preserves P E hP hH r)
  simpa [Nat.add_sub_cancel] using h

lemma tree_diagonal_comparison_paperX0
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    {H : SimpleGraph (Fin (m + 1))} (hH : H.IsTree)
    (r : Fin (m + 1)) :
    |rowGaugeBadProb P
          (constantRowLaw (m := m) (averageLabelMarginal μ)) H
        - rowGaugeBadProb P
          (constantRowLaw (m := m)
            (groupAverageVector (averageLabelMarginal μ) E)) H|
      ≤ (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1)
          * (Real.sqrt C + 1) ^ (m - 1))
        * ∑ z : Fin q,
            (averageLabelMarginal μ z
              - groupAverageVector (averageLabelMarginal μ) E z) ^ 2 := by
  classical
  have h1 := rowGaugeBadProb_tree_constantRowLaw_eq_rootSum
    (m := m) hm P hH r (averageLabelMarginal μ)
  have h2 := rowGaugeBadProb_tree_constantRowLaw_eq_rootSum
    (m := m) hm P hH r
    (groupAverageVector (averageLabelMarginal μ) E)
  rw [h1, h2]
  exact tree_permutedProductSum_comparison hμ hm hq1 hC0 E hE hEc hdev
    P hP hH r
lemma sqrt_mul_q4inv_eq {q : ℕ} (hq : 0 ≤ q) {C : ℝ} (hC : 0 ≤ C) :
    Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹)
      = Real.sqrt C * ((q : ℝ) ^ 2)⁻¹ := by
  classical
  rw [show C * ((q : ℝ) ^ 4)⁻¹ = C / (q : ℝ) ^ 4 by
    rw [div_eq_mul_inv]]
  rw [Real.sqrt_div hC]
  have hp : Real.sqrt ((q : ℝ) ^ 4) = (q : ℝ) ^ 2 := by
    rw [show (q : ℝ) ^ 4 = ((q : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq_eq_abs, abs_of_nonneg (sq_nonneg _)]
  rw [hp, div_eq_mul_inv]
lemma sqrt_mul_q4inv_le_sqrt_add_one_div_sq {q : ℕ} (hq : 1 ≤ q)
    {C : ℝ} (hC : 0 ≤ C) :
    Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹)
      ≤ (Real.sqrt C + 1) * ((q : ℝ) ^ 2)⁻¹ := by
  rw [sqrt_mul_q4inv_eq (q := q) (Nat.cast_nonneg q) hC]
  have hK : Real.sqrt C ≤ Real.sqrt C + 1 := by linarith [Real.sqrt_nonneg C]
  exact mul_le_mul_of_nonneg_right hK (inv_nonneg.mpr (sq_nonneg _))

lemma sqrt_mul_q4inv_add_inv_le_sqrt_add_one_div {q : ℕ} (hq : 1 ≤ q)
    {C : ℝ} (hC : 0 ≤ C) :
    Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹) + (q : ℝ)⁻¹
      ≤ (Real.sqrt C + 1) * (q : ℝ)⁻¹ := by
  rw [sqrt_mul_q4inv_eq (q := q) (Nat.cast_nonneg q) hC]
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqpos : (0 : ℝ) < (q : ℝ) := by linarith
  have hsqinv : ((q : ℝ) ^ 2)⁻¹ ≤ (q : ℝ)⁻¹ := by
    field_simp [hqpos.ne']
    nlinarith [hqR]
  have hs : Real.sqrt C * ((q : ℝ) ^ 2)⁻¹ ≤ Real.sqrt C * (q : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left hsqinv (Real.sqrt_nonneg C)
  nlinarith [hs, Real.sqrt_nonneg C]
lemma abs_permutedProductSum_sub_le_higher_order_qpow
    {q : ℕ} (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {r : ℕ} (hr : 1 ≤ r)
    (σ : Fin r → Equiv.Perm (Fin q))
    (hσ : ∀ t : Fin r, ∀ z : Fin q,
      z ∈ E ↔ σ t z ∈ E) :
    |permutedProductSum r (averageLabelMarginal μ) σ
        - permutedProductSum r
            (groupAverageVector (averageLabelMarginal μ) E) σ|
      ≤ ((r : ℝ) * (2 : ℝ) ^ r * (Real.sqrt C + 1) ^ (r - 2))
        * ((q : ℝ)⁻¹) ^ (r - 2)
        * ∑ z : Fin q,
            (averageLabelMarginal μ z
              - groupAverageVector (averageLabelMarginal μ) E z) ^ 2 := by
  classical
  let w : Fin q → ℝ := averageLabelMarginal μ
  let v : Fin q → ℝ := groupAverageVector w E
  let M0 : ℝ := Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹)
  let B0 : ℝ := M0 + (q : ℝ)⁻¹
  let K : ℝ := Real.sqrt C + 1
  let qi : ℝ := (q : ℝ)⁻¹
  let D : ℝ := ∑ z : Fin q, (w z - v z) ^ 2
  have hbig := abs_permutedProductSum_sub_le_of_coordinate_bound
    (μ := μ) hμ hm (by omega) E hE hEc hdev hr σ hσ
  have hMle : M0 ≤ K * qi ^ 2 := by
    have h := sqrt_mul_q4inv_le_sqrt_add_one_div_sq hq1 hC0
    simpa [M0, K, qi, inv_pow] using h
  have hBle : B0 ≤ K * qi := by
    have h := sqrt_mul_q4inv_add_inv_le_sqrt_add_one_div hq1 hC0
    simpa [B0, M0, K, qi] using h
  have hM0non : 0 ≤ M0 := Real.sqrt_nonneg _
  have hqi0 : 0 ≤ qi := inv_nonneg.mpr (Nat.cast_nonneg q)
  have hB0non : 0 ≤ B0 := add_nonneg hM0non hqi0
  have hK0 : 0 ≤ K := by positivity
  have hqi1 : qi ≤ 1 := by
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have := inv_le_one_of_one_le₀ hqR
    simpa [qi] using this
  have hterm : ∀ j ∈ Finset.range (r - 1),
      (((Finset.powersetCard (2 + j)
          (Finset.univ : Finset (Fin r))).card : ℝ)
        * M0 ^ j * B0 ^ (r - (2 + j)))
      ≤ (2 : ℝ) ^ r * K ^ (r - 2) * qi ^ (r - 2) := by
    intro j hj
    have hjlt : j < r - 1 := Finset.mem_range.mp hj
    have hjle : j ≤ r - 2 := by omega
    have hpowsum : j + (r - (2 + j)) = r - 2 := by omega
    have hjp : M0 ^ j ≤ (K * qi ^ 2) ^ j :=
      pow_le_pow_left₀ hM0non hMle j
    have hbp : B0 ^ (r - (2 + j)) ≤ (K * qi) ^ (r - (2 + j)) :=
      pow_le_pow_left₀ hB0non hBle _
    rw [mul_pow] at hjp hbp
    rw [← pow_mul] at hjp
    have hprod : M0 ^ j * B0 ^ (r - (2 + j))
        ≤ K ^ j * qi ^ (2 * j) * (K ^ (r - (2 + j)) * qi ^ (r - (2 + j))) := by
      exact mul_le_mul hjp hbp (pow_nonneg hB0non _) (by positivity)
    have hcombine : K ^ j * qi ^ (2 * j)
        * (K ^ (r - (2 + j)) * qi ^ (r - (2 + j)))
        = K ^ (r - 2) * qi ^ (r - 2 + j) := by
      calc
        K ^ j * qi ^ (2 * j)
            * (K ^ (r - (2 + j)) * qi ^ (r - (2 + j)))
            = (K ^ j * K ^ (r - (2 + j)))
              * (qi ^ (2 * j) * qi ^ (r - (2 + j))) := by ring
        _ = K ^ (j + (r - (2 + j)))
              * qi ^ (2 * j + (r - (2 + j))) := by
                rw [pow_add, pow_add]
        _ = K ^ (r - 2) * qi ^ (r - 2 + j) := by
              rw [hpowsum, show 2 * j + (r - (2 + j)) = r - 2 + j by omega]
    have hqle : qi ^ (r - 2 + j) ≤ qi ^ (r - 2) :=
      pow_le_pow_of_le_one hqi0 hqi1 (by omega)
    have hmid : M0 ^ j * B0 ^ (r - (2 + j))
        ≤ K ^ (r - 2) * qi ^ (r - 2) := by
      calc
        M0 ^ j * B0 ^ (r - (2 + j))
            ≤ K ^ j * qi ^ (2 * j)
                * (K ^ (r - (2 + j)) * qi ^ (r - (2 + j))) := hprod
        _ = K ^ (r - 2) * qi ^ (r - 2 + j) := hcombine
        _ ≤ K ^ (r - 2) * qi ^ (r - 2) :=
              mul_le_mul_of_nonneg_left hqle (pow_nonneg hK0 _)
    have hcardNat : (Finset.powersetCard (2 + j)
        (Finset.univ : Finset (Fin r))).card
        ≤ ((Finset.univ : Finset (Fin r)).powerset).card := by
      apply Finset.card_le_card
      intro S hS
      rw [Finset.mem_powerset]
      exact (Finset.mem_powersetCard.mp hS).1
    have hcard : ((Finset.powersetCard (2 + j)
        (Finset.univ : Finset (Fin r))).card : ℝ) ≤ (2 : ℝ) ^ r := by
      have hc : ((Finset.powersetCard (2 + j)
          (Finset.univ : Finset (Fin r))).card : ℝ)
          ≤ (((Finset.univ : Finset (Fin r)).powerset).card : ℝ) := by
        exact_mod_cast hcardNat
      have hc2 : (((Finset.univ : Finset (Fin r)).powerset).card : ℝ)
          = (2 : ℝ) ^ r := by
        rw [Finset.card_powerset]
        simp
      simpa [hc2] using hc
    have hcard0 : (0 : ℝ) ≤ ((Finset.powersetCard (2 + j)
        (Finset.univ : Finset (Fin r))).card : ℝ) := Nat.cast_nonneg _
    have hmono : ((Finset.powersetCard (2 + j)
        (Finset.univ : Finset (Fin r))).card : ℝ)
        * (M0 ^ j * B0 ^ (r - (2 + j)))
        ≤ (2 : ℝ) ^ r * (K ^ (r - 2) * qi ^ (r - 2)) := by
      exact mul_le_mul hcard hmid (by positivity) (by positivity)
    have hleft : (((Finset.powersetCard (2 + j)
        (Finset.univ : Finset (Fin r))).card : ℝ)
        * M0 ^ j * B0 ^ (r - (2 + j)))
        = ((Finset.powersetCard (2 + j)
          (Finset.univ : Finset (Fin r))).card : ℝ)
          * (M0 ^ j * B0 ^ (r - (2 + j))) := by ring
    rw [hleft]
    simpa [mul_assoc] using hmono
  have hsum : (∑ j ∈ Finset.range (r - 1),
      (((Finset.powersetCard (2 + j)
          (Finset.univ : Finset (Fin r))).card : ℝ)
        * M0 ^ j * B0 ^ (r - (2 + j))))
      ≤ (r : ℝ) * ((2 : ℝ) ^ r * K ^ (r - 2) * qi ^ (r - 2)) := by
    calc
      (∑ j ∈ Finset.range (r - 1),
          (((Finset.powersetCard (2 + j)
              (Finset.univ : Finset (Fin r))).card : ℝ)
            * M0 ^ j * B0 ^ (r - (2 + j))))
          ≤ (Finset.range (r - 1)).card • ((2 : ℝ) ^ r * K ^ (r - 2) * qi ^ (r - 2)) :=
            Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ((r - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * K ^ (r - 2) * qi ^ (r - 2)) := by simp
      _ ≤ (r : ℝ) * ((2 : ℝ) ^ r * K ^ (r - 2) * qi ^ (r - 2)) := by
            apply mul_le_mul_of_nonneg_right
            · exact_mod_cast Nat.sub_le r 1
            · positivity
  have hD0 : 0 ≤ D := by
    dsimp [D]
    exact Finset.sum_nonneg (fun z _ => sq_nonneg _)
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range (r - 1),
      (((Finset.powersetCard (2 + j)
          (Finset.univ : Finset (Fin r))).card : ℝ)
        * M0 ^ j * B0 ^ (r - (2 + j))) := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM0non _))
      (pow_nonneg hB0non _)
  calc
    |permutedProductSum r w σ - permutedProductSum r v σ|
        ≤ D * ∑ j ∈ Finset.range (r - 1),
            (((Finset.powersetCard (2 + j)
                (Finset.univ : Finset (Fin r))).card : ℝ)
              * M0 ^ j * B0 ^ (r - (2 + j))) := by
          simpa [w, v, D, M0, B0] using hbig
    _ ≤ D * ((r : ℝ) * ((2 : ℝ) ^ r * K ^ (r - 2) * qi ^ (r - 2))) :=
          mul_le_mul_of_nonneg_left hsum hD0
    _ = ((r : ℝ) * (2 : ℝ) ^ r * (Real.sqrt C + 1) ^ (r - 2))
          * ((q : ℝ)⁻¹) ^ (r - 2) * D := by
          dsimp [K, qi]
          ring
lemma tree_diagonal_comparison_sharp_power
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    {H : SimpleGraph (Fin (m + 1))} (hH : H.IsTree)
    (r : Fin (m + 1)) :
    |rowGaugeBadProb P
          (constantRowLaw (m := m) (averageLabelMarginal μ)) H
        - rowGaugeBadProb P
          (constantRowLaw (m := m)
            (groupAverageVector (averageLabelMarginal μ) E)) H|
      ≤ (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1)
          * (Real.sqrt C + 1) ^ (m - 1))
        * ((q : ℝ)⁻¹) ^ (m - 1)
        * ∑ z : Fin q,
            (averageLabelMarginal μ z
              - groupAverageVector (averageLabelMarginal μ) E z) ^ 2 := by
  classical
  have h1 := rowGaugeBadProb_tree_constantRowLaw_eq_rootSum
    (m := m) hm P hH r (averageLabelMarginal μ)
  have h2 := rowGaugeBadProb_tree_constantRowLaw_eq_rootSum
    (m := m) hm P hH r
    (groupAverageVector (averageLabelMarginal μ) E)
  rw [h1, h2]
  have h := abs_permutedProductSum_sub_le_higher_order_qpow
    (μ := μ) hq1 hC0 hμ hm E hE hEc hdev (r := m + 1) (by omega)
    (rootPerm P hH r) (rootPerm_preserves P E hP hH r)
  simpa [Nat.add_sub_cancel] using h
lemma tree_diagonal_comparison_paperX0_sharp_power
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    {H : SimpleGraph (Fin (m + 1))} (hH : H.IsTree)
    (r : Fin (m + 1)) :
    (m : ℝ) *
        |rowGaugeBadProb P
            (constantRowLaw (m := m) (averageLabelMarginal μ)) H
          - rowGaugeBadProb P
            (constantRowLaw (m := m)
              (groupAverageVector (averageLabelMarginal μ) E)) H|
      ≤ (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1)
          * (Real.sqrt C + 1) ^ (m - 1))
        * ((q : ℝ)⁻¹) ^ (m - 1)
        * paperX0 μ E := by
  classical
  have hsharp := tree_diagonal_comparison_sharp_power
    hμ hm hq1 hC0 E hE hEc hdev P hP hH r
  have hD := mul_labelVectorL2Sq_average_sub_groupAverage_le_paperX0
    (μ := μ) hm E hE hEc
  have hmnon : (0 : ℝ) ≤ (m : ℝ) := by positivity
  have h1 := mul_le_mul_of_nonneg_left hsharp hmnon
  have hconst0 : 0 ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1)
      * (Real.sqrt C + 1) ^ (m - 1) * ((q : ℝ)⁻¹) ^ (m - 1) := by positivity
  have h2 := mul_le_mul_of_nonneg_left hD hconst0
  calc
    (m : ℝ) *
        |rowGaugeBadProb P
            (constantRowLaw (m := m) (averageLabelMarginal μ)) H
          - rowGaugeBadProb P
            (constantRowLaw (m := m)
              (groupAverageVector (averageLabelMarginal μ) E)) H|
        ≤ (m : ℝ) * (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m - 1)
            * ((q : ℝ)⁻¹) ^ (m - 1)
            * ∑ z : Fin q,
              (averageLabelMarginal μ z
                - groupAverageVector (averageLabelMarginal μ) E z) ^ 2) := h1
    _ = (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m - 1)
            * ((q : ℝ)⁻¹) ^ (m - 1))
          * ((m : ℝ) *
            ∑ z : Fin q,
              (averageLabelMarginal μ z
                - groupAverageVector (averageLabelMarginal μ) E z) ^ 2) := by ring
    _ ≤ (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m - 1)
            * ((q : ℝ)⁻¹) ^ (m - 1)) * paperX0 μ E := h2
lemma graphRank_eq_of_isTree {m : ℕ}
    {H : SimpleGraph (Fin (m + 1))} (hH : H.IsTree) :
    graphRank H = m := by
  classical
  have hacyc := hH.isAcyclic
  have hcard := hH.card_edgeFinset
  simp only [Fintype.card_fin] at hcard
  have hc : H.edgeFinset.card = m := by omega
  rw [graphRank_eq_ncard_edgeSet_of_acyclic hacyc]
  have hset : H.edgeSet.ncard = H.edgeFinset.card := by
    simpa [SimpleGraph.coe_edgeFinset] using
      (Set.ncard_coe_finset (s := H.edgeFinset))
  rw [hset, hc]
noncomputable def connectedComponentSigmaEquiv {V : Type}
    (H : SimpleGraph V) :
    (Σ c : H.ConnectedComponent, (c.supp : Type _)) ≃ V :=
  (Equiv.sigmaCongrRight (fun c : H.ConnectedComponent =>
    Equiv.subtypeEquivRight (fun v : V =>
      (SimpleGraph.ConnectedComponent.mem_supp_iff c v)))).trans
  (Equiv.sigmaPreimageEquiv (α := V) (β := H.ConnectedComponent)
    H.connectedComponentMk)

noncomputable def connectedComponentAssignmentEquiv {V : Type}
    (H : SimpleGraph V) (q : ℕ) :
    (V → Fin q) ≃
      (∀ c : H.ConnectedComponent, c.supp → Fin q) where
  toFun a c x := a ((connectedComponentSigmaEquiv H) ⟨c, x⟩)
  invFun f v :=
    let z := (connectedComponentSigmaEquiv H).symm v
    f z.1 z.2
  left_inv := by
    intro a
    funext v
    simp
  right_inv := by
    intro f
    funext c x
    have hz := (connectedComponentSigmaEquiv H).symm_apply_apply ⟨c, x⟩
    dsimp
    rw [hz]
lemma connectedComponentSigmaEquiv_apply {V : Type}
    (H : SimpleGraph V) (c : H.ConnectedComponent)
    (x : c.supp) :
    (connectedComponentSigmaEquiv H ⟨c, x⟩ : V) = (x : V) := by
  rfl

lemma connectedComponentAssignmentEquiv_apply {V : Type}
    (H : SimpleGraph V) {q : ℕ} (a : V → Fin q)
    (c : H.ConnectedComponent) (x : c.supp) :
    connectedComponentAssignmentEquiv H q a c x = a (x : V) := by
  simp [connectedComponentAssignmentEquiv, connectedComponentSigmaEquiv_apply]
noncomputable def componentBadEvent {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (H : SimpleGraph (Fin (m + 1))) (c : H.ConnectedComponent)
    (a : c.supp → Fin q) : Prop :=
  ∀ (i j : c.supp)
    (hij : (i : Fin (m + 1)).val < (j : Fin (m + 1)).val),
      H.Adj (i : Fin (m + 1)) (j : Fin (m + 1)) →
        a j = gaugePerm P (i : Fin (m + 1)) (j : Fin (m + 1))
          hij (a i)

noncomputable def componentBadProb {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q)) (w : Fin q → ℝ)
    (H : SimpleGraph (Fin (m + 1))) (c : H.ConnectedComponent) : ℝ := by
  classical
  exact ∑ a : c.supp → Fin q,
    if componentBadEvent P H c a then ∏ x : c.supp, w (a x) else 0

lemma rowGaugeBadEvent_constWord_iff_components {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (H : SimpleGraph (Fin (m + 1))) (a : Fin (m + 1) → Fin q) :
    rowGaugeBadEvent P H
        (fun t : Fin (m + 1) => fun _ : Fin m => a t)
      ↔ ∀ c : H.ConnectedComponent,
          componentBadEvent P H c
            (connectedComponentAssignmentEquiv H q a c) := by
  classical
  constructor
  · intro hbad c i j hij hadj
    have hAi := connectedComponentAssignmentEquiv_apply H a c i
    have hAj := connectedComponentAssignmentEquiv_apply H a c j
    rw [hAi, hAj]
    exact hbad (i : Fin (m + 1)) (j : Fin (m + 1)) hij hadj
  · intro hcomp i j hij hadj
    let c := H.connectedComponentMk i
    have hi : i ∈ c.supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff c i).mpr rfl
    have hreach : H.Reachable j i := hadj.symm.reachable
    have hsame : H.connectedComponentMk j = c :=
      SimpleGraph.ConnectedComponent.sound hreach
    have hj : j ∈ c.supp :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff c j).mpr hsame
    have hci := hcomp c ⟨i, hi⟩ ⟨j, hj⟩ hij hadj
    rw [connectedComponentAssignmentEquiv_apply H a c ⟨i, hi⟩,
      connectedComponentAssignmentEquiv_apply H a c ⟨j, hj⟩] at hci
    simpa [gaugePerm] using hci
lemma rowGaugeBadProb_constantRowLaw_eq_prod_components {m q : ℕ} (hm : 0 < m)
    (P : Fin m → Equiv.Perm (Fin q)) (w : Fin q → ℝ)
    (H : SimpleGraph (Fin (m + 1))) :
    rowGaugeBadProb P (constantRowLaw (m := m) w) H
      = ∏ c : H.ConnectedComponent, componentBadProb P w H c := by
  classical
  letI : Fintype H.ConnectedComponent := SetLike.instFintype
  let e := connectedComponentAssignmentEquiv H q
  let F : (Fin (m + 1) → Fin q) → ℝ := fun a =>
    if rowGaugeBadEvent P H
        (fun t : Fin (m + 1) => fun _ : Fin m => a t)
      then ∏ t : Fin (m + 1), w (a t) else 0
  let G : (∀ c : H.ConnectedComponent, c.supp → Fin q) → ℝ := fun A =>
    if ∀ c : H.ConnectedComponent, componentBadEvent P H c (A c)
      then ∏ c : H.ConnectedComponent, ∏ x : c.supp, w (A c x)
      else 0
  have hweights : ∀ a : Fin (m + 1) → Fin q,
      (∏ t : Fin (m + 1), w (a t))
        = ∏ c : H.ConnectedComponent, ∏ x : c.supp,
            w (connectedComponentAssignmentEquiv H q a c x) := by
    intro a
    have h1 : (∏ t : Fin (m + 1), w (a t))
        = ∏ z : (Σ c : H.ConnectedComponent, c.supp),
            w (a (z.2 : Fin (m + 1))) := by
      symm
      apply Fintype.prod_equiv (connectedComponentSigmaEquiv H)
      intro z
      rcases z with ⟨c, x⟩
      rw [connectedComponentSigmaEquiv_apply]
    calc
      (∏ t : Fin (m + 1), w (a t))
          = ∏ z : (Σ c : H.ConnectedComponent, c.supp),
              w (a (z.2 : Fin (m + 1))) := h1
      _ = ∏ c : H.ConnectedComponent, ∏ x : c.supp,
              w (a (x : Fin (m + 1))) :=
            Fintype.prod_sigma (fun z : (Σ c : H.ConnectedComponent, c.supp) =>
              w (a (z.2 : Fin (m + 1))))
      _ = ∏ c : H.ConnectedComponent, ∏ x : c.supp,
              w (connectedComponentAssignmentEquiv H q a c x) := by
            apply Finset.prod_congr rfl
            intro c _
            apply Finset.prod_congr rfl
            intro x _
            rw [connectedComponentAssignmentEquiv_apply]
  have hFG : ∀ a : Fin (m + 1) → Fin q, F a = G (e a) := by
    intro a
    dsimp [F, G, e]
    rw [rowGaugeBadEvent_constWord_iff_components P H a]
    by_cases h : ∀ c : H.ConnectedComponent,
        componentBadEvent P H c
          (connectedComponentAssignmentEquiv H q a c)
    · simp [h, hweights a]
    · simp [h]
  have hGprod : ∀ A : (∀ c : H.ConnectedComponent, c.supp → Fin q),
      G A = ∏ c : H.ConnectedComponent,
        if componentBadEvent P H c (A c)
          then ∏ x : c.supp, w (A c x) else 0 := by
    intro A
    dsimp [G]
    by_cases h : ∀ c : H.ConnectedComponent, componentBadEvent P H c (A c)
    · simp [h]
    · have ⟨c, hc⟩ := not_forall.mp h
      have hzero : (∏ c : H.ConnectedComponent,
          if componentBadEvent P H c (A c)
            then ∏ x : c.supp, w (A c x) else 0) = 0 := by
        exact Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc])
      simp [h, hzero]
  rw [rowGaugeBadProb_constantRowLaw hm P w H]
  change (∑ a : Fin (m + 1) → Fin q, F a) = _
  rw [Fintype.sum_equiv e F G hFG]
  calc
    (∑ A : (∀ c : H.ConnectedComponent, c.supp → Fin q), G A)
        = ∑ A : (∀ c : H.ConnectedComponent, c.supp → Fin q),
            ∏ c : H.ConnectedComponent,
            (if componentBadEvent P H c (A c)
              then ∏ x : c.supp, w (A c x) else 0) := by
          apply Finset.sum_congr rfl
          intro A _
          exact hGprod A
    _ = ∏ c : H.ConnectedComponent,
          ∑ a : c.supp → Fin q,
            (if componentBadEvent P H c a
              then ∏ x : c.supp, w (a x) else 0) := by
          rw [Fintype.prod_sum]
    _ = ∏ c : H.ConnectedComponent, componentBadProb P w H c := by
          apply Finset.prod_congr rfl
          intro c _
          unfold componentBadProb
          rfl
def rowGaugeBadEventOn {m q : ℕ} {V : Type}
    (coord : V → Fin (m + 1))
    (P : Fin m → Equiv.Perm (Fin q))
    (H : SimpleGraph V) (a : V → Fin q) : Prop :=
  ∀ (i j : V) (hij : (coord i).val < (coord j).val),
    H.Adj i j → a j = gaugePerm P (coord i) (coord j) hij (a i)

lemma rowGaugeBadEventOn_edgeGauge {m q : ℕ} {V : Type}
    (coord : V → Fin (m + 1)) (hcoord : Function.Injective coord)
    (P : Fin m → Equiv.Perm (Fin q))
    (H : SimpleGraph V) (a : V → Fin q)
    (hbad : rowGaugeBadEventOn coord P H a)
    {i j : V} (hne : i ≠ j) (hadj : H.Adj i j) :
    a j = edgeGauge P (coord i) (coord j) (a i) := by
  classical
  have hne' : coord i ≠ coord j := fun h => hne (hcoord h)
  rcases lt_or_gt_of_ne hne' with hij | hji
  · rw [edgeGauge_of_lt P _ _ hij]
    exact hbad i j hij hadj
  · rw [edgeGauge_of_gt P _ _ hji]
    have h := hbad j i hji hadj.symm
    calc
      a j = (gaugePerm P (coord j) (coord i) hji).symm
          ((gaugePerm P (coord j) (coord i) hji) (a j)) :=
            (Equiv.symm_apply_apply _ _).symm
      _ = (gaugePerm P (coord j) (coord i) hji).symm (a i) :=
            congrArg _ h.symm

noncomputable def walkPermOn {m q : ℕ} {V : Type}
    (coord : V → Fin (m + 1))
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph V} {u v : V} (w : H.Walk u v) : Equiv.Perm (Fin q) :=
  SimpleGraph.Walk.rec
    (motive := fun _ _ _ => Equiv.Perm (Fin q))
    1
    (fun {_u _v _w} _h _p ih =>
      ih * edgeGauge P (coord _u) (coord _v))
    w

lemma walkPermOn_spec {m q : ℕ} {V : Type}
    (coord : V → Fin (m + 1)) (hcoord : Function.Injective coord)
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph V} {u v : V} (w : H.Walk u v) (a : V → Fin q)
    (hbad : rowGaugeBadEventOn coord P H a) :
    a v = walkPermOn coord P w (a u) := by
  classical
  induction w generalizing a with
  | nil => simp [walkPermOn]
  | cons h p ih =>
      have hv := rowGaugeBadEventOn_edgeGauge coord hcoord P H a hbad h.ne h
      have hrec := ih a hbad
      simp only [walkPermOn, Equiv.Perm.mul_apply] at hrec ⊢
      rw [← hv]
      exact hrec
lemma walkPermOn_append {m q : ℕ} {V : Type}
    (coord : V → Fin (m + 1))
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph V} {u v w : V}
    (p : H.Walk u v) (q : H.Walk v w) :
    walkPermOn coord P (p.append q)
      = walkPermOn coord P q * walkPermOn coord P p := by
  classical
  induction p with
  | nil => simp [walkPermOn]
  | cons h p ih =>
      simp only [SimpleGraph.Walk.append, walkPermOn,
        Equiv.Perm.mul_apply, Equiv.Perm.one_apply] at ih ⊢
      rw [ih, mul_assoc]

lemma walkPermOn_concat {m q : ℕ} {V : Type}
    (coord : V → Fin (m + 1))
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph V} {u v w : V}
    (p : H.Walk u v) (h : H.Adj v w) :
    walkPermOn coord P (p.concat h)
      = edgeGauge P (coord v) (coord w) * walkPermOn coord P p := by
  classical
  rw [show p.concat h =
    p.append (SimpleGraph.Walk.cons h SimpleGraph.Walk.nil) from rfl]
  rw [walkPermOn_append]
  simp [walkPermOn]

noncomputable def rootPathOn {V : Type}
    {H : SimpleGraph V} (hH : H.IsTree) (r v : V) : H.Walk r v :=
  (hH.existsUnique_path r v).choose

lemma rootPathOn_isPath {V : Type}
    {H : SimpleGraph V} (hH : H.IsTree) (r v : V) :
    (rootPathOn hH r v).IsPath :=
  (hH.existsUnique_path r v).choose_spec.1

lemma eq_rootPathOn_of_isPath {V : Type}
    {H : SimpleGraph V} (hH : H.IsTree) (r v : V)
    (p : H.Walk r v) (hp : p.IsPath) :
    p = rootPathOn hH r v :=
  (hH.existsUnique_path r v).choose_spec.2 p hp

noncomputable def rootPermOn {m q : ℕ} {V : Type}
    (coord : V → Fin (m + 1))
    (P : Fin m → Equiv.Perm (Fin q)) {H : SimpleGraph V}
    (hH : H.IsTree) (r v : V) : Equiv.Perm (Fin q) :=
  walkPermOn coord P (rootPathOn hH r v)

lemma rootPermOn_step {m q : ℕ} {V : Type}
    (coord : V → Fin (m + 1)) (hcoord : Function.Injective coord)
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph V} (hH : H.IsTree)
    (r u v : V) (hAdj : H.Adj u v) :
    rootPermOn coord P hH r v
      = edgeGauge P (coord u) (coord v) * rootPermOn coord P hH r u := by
  classical
  let p := rootPathOn hH r u
  have hp : p.IsPath := rootPathOn_isPath hH r u
  by_cases hv : v ∈ p.support
  · let q := rootPathOn hH r v
    have hq : q.IsPath := rootPathOn_isPath hH r v
    have hqeq : rootPathOn hH r u = q.concat hAdj.symm := by
      simpa [q, p] using hH.isAcyclic.path_concat
        (p := q) (q := p) hq hp hAdj.symm hv
    have h1 : rootPermOn coord P hH r u
        = edgeGauge P (coord v) (coord u) * rootPermOn coord P hH r v := by
      simp only [rootPermOn]
      rw [hqeq, walkPermOn_concat]
    have hne : coord u ≠ coord v := fun h => hAdj.ne (hcoord h)
    calc
      rootPermOn coord P hH r v
          = (edgeGauge P (coord u) (coord v) *
              edgeGauge P (coord v) (coord u)) * rootPermOn coord P hH r v := by
            rw [edgeGauge_mul_edgeGauge (i := coord u) (j := coord v) P hne]
            simp
      _ = edgeGauge P (coord u) (coord v) *
            (edgeGauge P (coord v) (coord u) * rootPermOn coord P hH r v) :=
          mul_assoc _ _ _
      _ = edgeGauge P (coord u) (coord v) * rootPermOn coord P hH r u := by rw [← h1]
  · have hpath : (p.concat hAdj).IsPath := hp.concat hv hAdj
    have hq : rootPathOn hH r v = p.concat hAdj :=
      (eq_rootPathOn_of_isPath hH r v (p.concat hAdj) hpath).symm
    calc
      rootPermOn coord P hH r v = walkPermOn coord P (p.concat hAdj) := by
        simp only [rootPermOn, hq]
      _ = edgeGauge P (coord u) (coord v) * walkPermOn coord P p :=
            walkPermOn_concat coord P p hAdj
      _ = edgeGauge P (coord u) (coord v) * rootPermOn coord P hH r u := rfl
noncomputable def treeBadSum {m q : ℕ} {V : Type} [Fintype V]
    (coord : V → Fin (m + 1))
    (P : Fin m → Equiv.Perm (Fin q))
    (H : SimpleGraph V) (w : Fin q → ℝ) : ℝ := by
  classical
  exact ∑ a : V → Fin q,
    if rowGaugeBadEventOn coord P H a
      then ∏ v : V, w (a v) else 0

lemma rootPermOn_root {m q : ℕ} {V : Type}
    (coord : V → Fin (m + 1))
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph V} (hH : H.IsTree) (r : V) :
    rootPermOn coord P hH r r = 1 := by
  classical
  have hp : (rootPathOn hH r r).IsPath := rootPathOn_isPath hH r r
  have hnil : rootPathOn hH r r = SimpleGraph.Walk.nil := by
    simpa using (SimpleGraph.Walk.isPath_iff_nil.mp hp)
  simp [rootPermOn, hnil, walkPermOn]

lemma rowGaugeBadEventOn_iff_rootPerm {m q : ℕ} {V : Type}
    (coord : V → Fin (m + 1)) (hcoord : Function.Injective coord)
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph V} (hH : H.IsTree) (r : V) (a : V → Fin q) :
    rowGaugeBadEventOn coord P H a
      ↔ ∀ v : V, a v = rootPermOn coord P hH r v (a r) := by
  classical
  constructor
  · intro hbad v
    have hspec := walkPermOn_spec coord hcoord P (rootPathOn hH r v) a hbad
    simpa [rootPermOn] using hspec
  · intro h i j hij hadj
    have hstep := rootPermOn_step coord hcoord P hH r i j hadj
    have hval : rootPermOn coord P hH r j (a r)
        = edgeGauge P (coord i) (coord j) (rootPermOn coord P hH r i (a r)) := by
      simp only [hstep, Equiv.Perm.mul_apply]
    calc
      a j = rootPermOn coord P hH r j (a r) := h j
      _ = edgeGauge P (coord i) (coord j) (rootPermOn coord P hH r i (a r)) := hval
      _ = edgeGauge P (coord i) (coord j) (a i) := by rw [h i]
      _ = gaugePerm P (coord i) (coord j) hij (a i) := by
            rw [edgeGauge_of_lt P (coord i) (coord j) hij]

lemma treeBadSum_eq_rootSum {m q : ℕ} {V : Type} [Fintype V]
    (coord : V → Fin (m + 1)) (hcoord : Function.Injective coord)
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph V} (hH : H.IsTree) (r : V) (w : Fin q → ℝ) :
    treeBadSum coord P H w
      = ∑ z : Fin q, ∏ v : V, w (rootPermOn coord P hH r v z) := by
  classical
  let S : Finset (V → Fin q) :=
    Finset.univ.filter (fun a => rowGaugeBadEventOn coord P H a)
  let rootAssignment : Fin q → (V → Fin q) :=
    fun z v => rootPermOn coord P hH r v z
  have hroot : ∀ z : Fin q, rootAssignment z r = z := by
    intro z
    simp [rootAssignment, rootPermOn_root coord P hH r]
  have hmem : ∀ z : Fin q, rootAssignment z ∈ S := by
    intro z
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [rowGaugeBadEventOn_iff_rootPerm coord hcoord P hH r (rootAssignment z)]
    intro v
    simp [rootAssignment, hroot z]
  have hinj : Function.Injective rootAssignment := by
    intro z1 z2 h
    have := congrFun h r
    simpa [hroot z1, hroot z2] using this
  have hsurj : ∀ a ∈ S, ∃ z : Fin q, rootAssignment z = a := by
    intro a ha
    have hbad : rowGaugeBadEventOn coord P H a := by
      simpa [S] using ha
    refine ⟨a r, ?_⟩
    funext v
    simpa [rootAssignment] using
      ((rowGaugeBadEventOn_iff_rootPerm coord hcoord P hH r a).mp hbad v).symm
  unfold treeBadSum
  rw [← Finset.sum_filter]
  change (∑ a ∈ S, ∏ v : V, w (a v)) = _
  symm
  apply Finset.sum_bij (fun z _ => rootAssignment z)
  · intro z _
    exact hmem z
  · intro z1 _ z2 _ h
    exact hinj h
  · intro a ha
    obtain ⟨z, hz⟩ := hsurj a ha
    exact ⟨z, Finset.mem_univ z, hz⟩
  · intro z _
    simp [rootAssignment]
lemma componentBadEvent_iff_rowGaugeBadEventOn {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (H : SimpleGraph (Fin (m + 1))) (c : H.ConnectedComponent)
    (a : c.supp → Fin q) :
    componentBadEvent P H c a
      ↔ rowGaugeBadEventOn (fun x : c.supp => (x : Fin (m + 1)))
          P c.toSimpleGraph a := by
  rfl

lemma componentBadProb_eq_treeBadSum {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q)) (w : Fin q → ℝ)
    (H : SimpleGraph (Fin (m + 1))) (c : H.ConnectedComponent) [Fintype c.supp] :
    componentBadProb P w H c
      = treeBadSum (fun x : c.supp => (x : Fin (m + 1)))
          P c.toSimpleGraph w := by
  classical
  unfold componentBadProb treeBadSum
  apply Finset.sum_congr
  · ext a
    simp
  · intro a _
    by_cases h : componentBadEvent P H c a
    · have h' : rowGaugeBadEventOn (fun x : c.supp => (x : Fin (m + 1)))
          P c.toSimpleGraph a :=
        (componentBadEvent_iff_rowGaugeBadEventOn P H c a).mp h
      simp only [h, h', if_true]
      apply Finset.prod_congr
      · ext x
        simp
      · intro x _
        rfl
    · have h' : ¬ rowGaugeBadEventOn (fun x : c.supp => (x : Fin (m + 1)))
          P c.toSimpleGraph a := fun hh =>
            h ((componentBadEvent_iff_rowGaugeBadEventOn P H c a).mpr hh)
      simp only [h, h', if_false]

lemma componentBadProb_eq_rootSum {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q)) (w : Fin q → ℝ)
    {H : SimpleGraph (Fin (m + 1))} (hAcyc : H.IsAcyclic)
    (c : H.ConnectedComponent) [Fintype c.supp]
    (r : c.supp) :
    componentBadProb P w H c
      = ∑ z : Fin q, ∏ v : c.supp,
          w (rootPermOn (fun x : c.supp => (x : Fin (m + 1)))
            P (hAcyc.isTree_connectedComponent c) r v z) := by
  classical
  rw [componentBadProb_eq_treeBadSum]
  apply treeBadSum_eq_rootSum
  intro x y h
  exact Subtype.ext h
lemma walkPermOn_preserves {m q : ℕ} {V : Type}
    (coord : V → Fin (m + 1)) (hcoord : Function.Injective coord)
    (P : Fin m → Equiv.Perm (Fin q))
    (E : Finset (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    {H : SimpleGraph V} {u v : V} (w : H.Walk u v) :
    ∀ z : Fin q, z ∈ E ↔ walkPermOn coord P w z ∈ E := by
  classical
  induction w with
  | nil =>
      simp [walkPermOn]
  | cons h p ih =>
      intro z
      have hne : coord _ ≠ coord _ := fun e => h.ne (hcoord e)
      have hedge := edgeGauge_preserves P E hP hne
      simp only [walkPermOn, Equiv.Perm.mul_apply]
      exact (hedge z).trans (ih _)

lemma rootPermOn_preserves {m q : ℕ} {V : Type}
    (coord : V → Fin (m + 1)) (hcoord : Function.Injective coord)
    (P : Fin m → Equiv.Perm (Fin q))
    (E : Finset (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    {H : SimpleGraph V} (hH : H.IsTree) (r v : V) :
    ∀ z : Fin q, z ∈ E ↔ rootPermOn coord P hH r v z ∈ E :=
  walkPermOn_preserves coord hcoord P E hP (rootPathOn hH r v)
lemma rootSum_eq_permutedProductSum {V : Type} [Fintype V] {q : ℕ}
    (σ : V → Equiv.Perm (Fin q)) (w : Fin q → ℝ) :
    (∑ z : Fin q, ∏ v : V, w (σ v z))
      = permutedProductSum (Fintype.card V) w
          (fun i : Fin (Fintype.card V) =>
            σ ((Fintype.equivFin V).symm i)) := by
  classical
  unfold permutedProductSum
  apply Finset.sum_congr rfl
  intro z _
  apply Fintype.prod_equiv (Fintype.equivFin V)
  intro v
  simp
lemma treeBadSum_comparison_qpow {m q : ℕ} {V : Type} [Fintype V]
    (coord : V → Fin (m + 1)) (hcoord : Function.Injective coord)
    (P : Fin m → Equiv.Perm (Fin q))
    (E : Finset (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    {H : SimpleGraph V} (hH : H.IsTree) (r : V)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹) :
    |treeBadSum coord P H (averageLabelMarginal μ)
        - treeBadSum coord P H
          (groupAverageVector (averageLabelMarginal μ) E)|
      ≤ ((Fintype.card V : ℝ) * (2 : ℝ) ^ (Fintype.card V)
          * (Real.sqrt C + 1) ^ (Fintype.card V - 2))
        * ((q : ℝ)⁻¹) ^ (Fintype.card V - 2)
        * ∑ z : Fin q,
            (averageLabelMarginal μ z
              - groupAverageVector (averageLabelMarginal μ) E z) ^ 2 := by
  classical
  let w : Fin q → ℝ := averageLabelMarginal μ
  let v : Fin q → ℝ := groupAverageVector w E
  let rcard : ℕ := Fintype.card V
  have hVpos : 0 < rcard := by
    dsimp [rcard]
    exact Fintype.card_pos_iff.mpr hH.connected.nonempty
  have hr : 1 ≤ rcard := Nat.succ_le_of_lt hVpos
  let hroot : H.IsTree := hH
  let root : V := r
  let σ : V → Equiv.Perm (Fin q) := rootPermOn coord P hroot root
  let e : V ≃ Fin rcard := Fintype.equivFin V
  let σ' : Fin rcard → Equiv.Perm (Fin q) := fun i => σ (e.symm i)
  have h1 := treeBadSum_eq_rootSum coord hcoord P hH r w
  have h2 := treeBadSum_eq_rootSum coord hcoord P hH r v
  have hr1 := rootSum_eq_permutedProductSum σ w
  have hr2 := rootSum_eq_permutedProductSum σ v
  rw [h1, h2, hr1, hr2]
  have hσ' : ∀ t : Fin rcard, ∀ z : Fin q, z ∈ E ↔ σ' t z ∈ E := by
    intro t
    exact rootPermOn_preserves coord hcoord P E hP hH r (e.symm t)
  have h := abs_permutedProductSum_sub_le_higher_order_qpow
    (q := q) hq1 hC0 (μ := μ) hμ hm E hE hEc hdev (r := rcard) hr σ' hσ'
  simpa [w, v, rcard] using h
lemma componentBadProb_comparison_qpow {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (E : Finset (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    {H : SimpleGraph (Fin (m + 1))} (hAcyc : H.IsAcyclic)
    (c : H.ConnectedComponent) [Fintype c.supp]
    (r : c.supp)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹) :
    |componentBadProb P (averageLabelMarginal μ) H c
        - componentBadProb P
            (groupAverageVector (averageLabelMarginal μ) E) H c|
      ≤ ((Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
          * (Real.sqrt C + 1) ^ (Fintype.card c.supp - 2))
        * ((q : ℝ)⁻¹) ^ (Fintype.card c.supp - 2)
        * ∑ z : Fin q,
            (averageLabelMarginal μ z
              - groupAverageVector (averageLabelMarginal μ) E z) ^ 2 := by
  classical
  rw [componentBadProb_eq_treeBadSum P (averageLabelMarginal μ) H c,
    componentBadProb_eq_treeBadSum P
      (groupAverageVector (averageLabelMarginal μ) E) H c]
  have htr := treeBadSum_comparison_qpow
    (V := c.supp)
    (coord := fun x : c.supp => (x : Fin (m + 1)))
    (by intro x y h; exact Subtype.ext h)
    P E hP (hAcyc.isTree_connectedComponent c) r hμ hm hq1 hC0
    hE hEc hdev
  simpa using htr
lemma abs_componentBadProb_le_of_abs_bound {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} (hAcyc : H.IsAcyclic)
    (c : H.ConnectedComponent) [Fintype c.supp]
    (w : Fin q → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hw : ∀ z : Fin q, |w z| ≤ B) :
    |componentBadProb P w H c|
      ≤ (q : ℝ) * B ^ (Fintype.card c.supp) := by
  classical
  have hnon : Nonempty c.supp :=
    (hAcyc.isTree_connectedComponent c).connected.nonempty
  let r : c.supp := Classical.choice hnon
  rw [componentBadProb_eq_rootSum P w hAcyc c r]
  calc
    |∑ z : Fin q, ∏ v : c.supp,
        w (rootPermOn (fun x : c.supp => (x : Fin (m + 1)))
          P (hAcyc.isTree_connectedComponent c) r v z)|
        ≤ ∑ z : Fin q,
            |∏ v : c.supp,
              w (rootPermOn (fun x : c.supp => (x : Fin (m + 1)))
                P (hAcyc.isTree_connectedComponent c) r v z)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _z : Fin q, B ^ (Fintype.card c.supp) := by
          apply Finset.sum_le_sum
          intro z _
          rw [Finset.abs_prod]
          calc
            (∏ v : c.supp,
                |w (rootPermOn (fun x : c.supp => (x : Fin (m + 1)))
                  P (hAcyc.isTree_connectedComponent c) r v z)|)
                ≤ ∏ _v : c.supp, B := by
                  gcongr with v
                  exact hw _
            _ = B ^ (Fintype.card c.supp) := by simp
    _ = (q : ℝ) * B ^ (Fintype.card c.supp) := by simp
lemma abs_averageLabelMarginal_le_sqrt_add_one_div_q
    {μ : (Fin m → Fin q) → ℝ} (hm : 0 < m) (hq1 : 1 ≤ q)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (a : Fin q) :
    |averageLabelMarginal μ a|
      ≤ (Real.sqrt C + 1) * (q : ℝ)⁻¹ := by
  have hsub := abs_averageLabelMarginal_sub_uniform_le_sqrt_of_coordinate_bound
    (μ := μ) hm hdev a
  have hu : |uniformLabelVector q a| = (q : ℝ)⁻¹ := by
    have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
    simp [uniformLabelVector, abs_of_nonneg (le_of_lt (inv_pos.mpr hqpos))]
  have htri : |averageLabelMarginal μ a|
      ≤ |averageLabelMarginal μ a - uniformLabelVector q a|
          + |uniformLabelVector q a| := by
    have h := abs_add_le
      (averageLabelMarginal μ a - uniformLabelVector q a)
      (uniformLabelVector q a)
    have heq : averageLabelMarginal μ a - uniformLabelVector q a
        + uniformLabelVector q a = averageLabelMarginal μ a := by ring
    simpa [heq] using h
  calc
    |averageLabelMarginal μ a|
        ≤ |averageLabelMarginal μ a - uniformLabelVector q a|
            + |uniformLabelVector q a| := htri
    _ ≤ Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹) + (q : ℝ)⁻¹ := by
          rw [hu]
          linarith [hsub]
    _ ≤ (Real.sqrt C + 1) * (q : ℝ)⁻¹ :=
          sqrt_mul_q4inv_add_inv_le_sqrt_add_one_div hq1 hC0

lemma abs_groupAverageVector_le_sqrt_add_one_div_q
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (a : Fin q) :
    |groupAverageVector (averageLabelMarginal μ) E a|
      ≤ (Real.sqrt C + 1) * (q : ℝ)⁻¹ := by
  exact (abs_groupAverageVector_le_of_coordinate_bound
    hμ hm (by omega) E hE hEc hdev a).trans
    (sqrt_mul_q4inv_add_inv_le_sqrt_add_one_div hq1 hC0)
lemma abs_componentBadProb_average_le
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} (hAcyc : H.IsAcyclic)
    (c : H.ConnectedComponent) [Fintype c.supp] :
    |componentBadProb P (averageLabelMarginal μ) H c|
      ≤ (q : ℝ) * ((Real.sqrt C + 1) * (q : ℝ)⁻¹) ^
          (Fintype.card c.supp) := by
  classical
  have hB0 : 0 ≤ (Real.sqrt C + 1) * (q : ℝ)⁻¹ := by positivity
  exact abs_componentBadProb_le_of_abs_bound P hAcyc c
    (averageLabelMarginal μ) _
    hB0 (abs_averageLabelMarginal_le_sqrt_add_one_div_q hm hq1 hC0 hdev)

lemma abs_componentBadProb_groupAverage_le
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} (hAcyc : H.IsAcyclic)
    (c : H.ConnectedComponent) [Fintype c.supp] :
    |componentBadProb P
        (groupAverageVector (averageLabelMarginal μ) E) H c|
      ≤ (q : ℝ) * ((Real.sqrt C + 1) * (q : ℝ)⁻¹) ^
          (Fintype.card c.supp) := by
  classical
  have hB0 : 0 ≤ (Real.sqrt C + 1) * (q : ℝ)⁻¹ := by positivity
  exact abs_componentBadProb_le_of_abs_bound P hAcyc c
    (groupAverageVector (averageLabelMarginal μ) E) _
    hB0 (abs_groupAverageVector_le_sqrt_add_one_div_q
      hμ hm hq1 hC0 E hE hEc hdev)
lemma abs_prod_sub_prod_le_sum {ι : Type} [DecidableEq ι]
    (s : Finset ι) (a b m d : ι → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ m i)
    (hb : ∀ i ∈ s, |b i| ≤ m i)
    (hd : ∀ i ∈ s, |a i - b i| ≤ d i) :
    |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)|
      ≤ ∑ i ∈ s, d i * (∏ j ∈ s.erase i, m j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      have ha_s : ∀ i ∈ s, |a i| ≤ m i := fun i hi => ha i (by simp [hi])
      have hb_s : ∀ i ∈ s, |b i| ≤ m i := fun i hi => hb i (by simp [hi])
      have hd_s : ∀ i ∈ s, |a i - b i| ≤ d i := fun i hi => hd i (by simp [hi])
      have ha_x : |a x| ≤ m x := ha x (by simp)
      have hb_x : |b x| ≤ m x := hb x (by simp)
      have hd_x : |a x - b x| ≤ d x := hd x (by simp)
      have hA := ih ha_s hb_s hd_s
      let A := ∏ i ∈ s, a i
      let B := ∏ i ∈ s, b i
      let M := ∏ i ∈ s, m i
      have hMnon : 0 ≤ M := by
        dsimp [M]
        apply Finset.prod_nonneg
        intro i hi
        exact (abs_nonneg (a i)).trans (ha_s i hi)
      have hAnon : 0 ≤ |A| := abs_nonneg _
      have hBnon : 0 ≤ |B| := abs_nonneg _
      have hprodA : |A| ≤ M := by
        dsimp [A, M]
        rw [Finset.abs_prod]
        gcongr with i hi
        exact ha_s i hi
      have hstep : |(∏ i ∈ insert x s, a i) - (∏ i ∈ insert x s, b i)|
          ≤ |a x - b x| * |A| + |b x| * |A - B| := by
        rw [Finset.prod_insert hx, Finset.prod_insert hx]
        have hring : a x * A - b x * B
            = (a x - b x) * A + b x * (A - B) := by ring
        rw [hring]
        calc
          |(a x - b x) * A + b x * (A - B)|
              ≤ |(a x - b x) * A| + |b x * (A - B)| := abs_add_le _ _
          _ = |a x - b x| * |A| + |b x| * |A - B| := by rw [abs_mul, abs_mul]
      have h1 : |a x - b x| * |A| ≤ d x * M := by
        exact mul_le_mul hd_x hprodA (abs_nonneg _)
          (le_trans (abs_nonneg _) hd_x)
      have h2 : |b x| * |A - B| ≤ m x *
          ∑ i ∈ s, d i * ∏ j ∈ s.erase i, m j := by
        exact mul_le_mul hb_x hA (abs_nonneg _)
          (le_trans (abs_nonneg _) hb_x)
      have hsum : (∑ i ∈ insert x s,
            d i * ∏ j ∈ (insert x s).erase i, m j)
          = d x * M + m x *
            ∑ i ∈ s, d i * ∏ j ∈ s.erase i, m j := by
        rw [Finset.sum_insert hx, Finset.erase_insert hx]
        have hxs : ∀ i ∈ s, i ≠ x := by
          intro i hi hix
          exact hx (hix ▸ hi)
        have hsum' : (∑ i ∈ s,
              d i * ∏ j ∈ (insert x s).erase i, m j)
            = ∑ i ∈ s, m x * (d i * ∏ j ∈ s.erase i, m j) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.erase_insert_of_ne (hxs i hi).symm]
          rw [Finset.prod_insert]
          · ring
          · exact fun hmem => hx (Finset.mem_of_mem_erase hmem)
        rw [hsum']
        rw [Finset.mul_sum]
      calc
        |(∏ i ∈ insert x s, a i) - (∏ i ∈ insert x s, b i)|
            ≤ |a x - b x| * |A| + |b x| * |A - B| := hstep
        _ ≤ d x * M + m x *
              ∑ i ∈ s, d i * ∏ j ∈ s.erase i, m j := add_le_add h1 h2
        _ = ∑ i ∈ insert x s, d i * ∏ j ∈ (insert x s).erase i, m j := hsum.symm
lemma componentBadProb_eq_one_of_card_eq_one {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} (hAcyc : H.IsAcyclic)
    (c : H.ConnectedComponent) [Fintype c.supp]
    (w : Fin q → ℝ) (hcard : Fintype.card c.supp = 1)
    (hwsum : (∑ z : Fin q, w z) = 1) :
    componentBadProb P w H c = 1 := by
  classical
  obtain ⟨r, hr⟩ := Fintype.card_eq_one_iff.mp hcard
  rw [componentBadProb_eq_rootSum P w hAcyc c r]
  calc
    (∑ z : Fin q, ∏ v : c.supp,
        w (rootPermOn (fun x : c.supp => (x : Fin (m + 1)))
          P (hAcyc.isTree_connectedComponent c) r v z))
        = ∑ z : Fin q, w z := by
          apply Finset.sum_congr rfl
          intro z _
          rw [Fintype.prod_eq_single r]
          · simp [rootPermOn_root]
          · intro x hx
            exact (hx (hr x)).elim
    _ = 1 := hwsum
lemma sum_component_card_supp_eq {m : ℕ}
    {H : SimpleGraph (Fin (m + 1))}
    [Fintype H.ConnectedComponent]
    [∀ c : H.ConnectedComponent, Fintype c.supp] :
    (∑ c : H.ConnectedComponent, Fintype.card c.supp) = m + 1 := by
  classical
  have h := Fintype.card_congr (connectedComponentSigmaEquiv H)
  rw [Fintype.card_sigma] at h
  simpa using h

lemma graphRank_eq_vertexCard_sub_components {m : ℕ}
    {H : SimpleGraph (Fin (m + 1))} (hH : H.IsAcyclic) :
    graphRank H + Fintype.card H.ConnectedComponent = m + 1 := by
  classical
  letI : Fintype H.ConnectedComponent := SetLike.instFintype
  have h := hH.ncard_edgeSet_add_card_connectedComponent
    (V := Fin (m + 1)) (G := H)
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  rw [graphRank_eq_ncard_edgeSet_of_acyclic hH]
  exact h
lemma prod_erase_component_size_bound {m q : ℕ}
    (H : SimpleGraph (Fin (m + 1))) [Fintype H.ConnectedComponent]
    [DecidableEq H.ConnectedComponent]
    [∀ c : H.ConnectedComponent, Fintype c.supp]
    {C : ℝ} (c : H.ConnectedComponent) :
    (∏ j ∈ (Finset.univ : Finset H.ConnectedComponent).erase c,
        ((q : ℝ) * ((Real.sqrt C + 1) * (q : ℝ)⁻¹) ^
          (Fintype.card j.supp)))
      = (q : ℝ) ^ (Fintype.card H.ConnectedComponent - 1)
        * (((Real.sqrt C + 1) * (q : ℝ)⁻¹) ^
          (m + 1 - Fintype.card c.supp)) := by
  classical
  calc
    (∏ j ∈ (Finset.univ : Finset H.ConnectedComponent).erase c,
        ((q : ℝ) * ((Real.sqrt C + 1) * (q : ℝ)⁻¹) ^
          (Fintype.card j.supp)))
        = (∏ _j ∈ (Finset.univ : Finset H.ConnectedComponent).erase c, (q : ℝ))
            * ∏ j ∈ (Finset.univ : Finset H.ConnectedComponent).erase c,
                (((Real.sqrt C + 1) * (q : ℝ)⁻¹) ^
                  (Fintype.card j.supp)) := by
          rw [Finset.prod_mul_distrib]
    _ = (q : ℝ) ^ (Fintype.card H.ConnectedComponent - 1)
            * (((Real.sqrt C + 1) * (q : ℝ)⁻¹) ^
              (∑ j ∈ (Finset.univ : Finset H.ConnectedComponent).erase c,
                Fintype.card j.supp)) := by
          rw [Finset.prod_const, Finset.prod_pow_eq_pow_sum,
            Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
    _ = (q : ℝ) ^ (Fintype.card H.ConnectedComponent - 1)
            * (((Real.sqrt C + 1) * (q : ℝ)⁻¹) ^
              (m + 1 - Fintype.card c.supp)) := by
          have hadd := Finset.sum_erase_add
            (Finset.univ : Finset H.ConnectedComponent)
            (fun j : H.ConnectedComponent => Fintype.card j.supp)
            (Finset.mem_univ c)
          rw [sum_component_card_supp_eq] at hadd
          have hsub : (∑ j ∈ (Finset.univ : Finset H.ConnectedComponent).erase c,
              Fintype.card j.supp) = m + 1 - Fintype.card c.supp := by
            omega
          rw [hsub]
lemma qpow_component_exponent {q Icard r N : ℕ} (hq : 0 < q)
    (hpos : 1 ≤ r) (hI : 1 ≤ Icard) (hrank : r + Icard = N) :
    (q : ℝ) ^ (Icard - 1) * ((q : ℝ)⁻¹) ^ (N - 2)
      = ((q : ℝ)⁻¹) ^ (r - 1) := by
  have hd : N - 2 = (Icard - 1) + (r - 1) := by omega
  rw [hd, pow_add]
  rw [← mul_assoc, ← mul_pow]
  have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [mul_inv_cancel₀ hqne, one_pow, one_mul]
lemma rowGaugeBadProb_acyclic_comparison_paperX0
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    {H : SimpleGraph (Fin (m + 1))} (hAcyc : H.IsAcyclic)
    (hEdge : H.edgeSet.Nonempty) :
    |rowGaugeBadProb P
          (constantRowLaw (m := m) (averageLabelMarginal μ)) H
        - rowGaugeBadProb P
          (constantRowLaw (m := m)
            (groupAverageVector (averageLabelMarginal μ) E)) H|
      ≤ (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
          * (Real.sqrt C + 1) ^ (m + 1 - 2))
        * ((q : ℝ)⁻¹) ^ (graphRank H - 1)
        * ∑ z : Fin q,
            (averageLabelMarginal μ z
              - groupAverageVector (averageLabelMarginal μ) E z) ^ 2 := by
  classical
  letI : Fintype H.ConnectedComponent := SetLike.instFintype
  letI : ∀ c : H.ConnectedComponent, Fintype c.supp :=
    fun c => Fintype.ofFinite c.supp
  let w : Fin q → ℝ := averageLabelMarginal μ
  let v : Fin q → ℝ := groupAverageVector w E
  let D : ℝ := ∑ z : Fin q, (w z - v z) ^ 2
  let K : ℝ := Real.sqrt C + 1
  let Q : ℝ := (q : ℝ)⁻¹
  let N : ℕ := m + 1
  let Icard : ℕ := Fintype.card H.ConnectedComponent
  let a : H.ConnectedComponent → ℝ := fun c => componentBadProb P w H c
  let b : H.ConnectedComponent → ℝ := fun c => componentBadProb P v H c
  let M : H.ConnectedComponent → ℝ := fun c =>
    (q : ℝ) * (K * Q) ^ (Fintype.card c.supp)
  let δ : H.ConnectedComponent → ℝ := fun c =>
    if Fintype.card c.supp = 1 then 0 else
      ((Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
        * K ^ (Fintype.card c.supp - 2)
        * Q ^ (Fintype.card c.supp - 2)) * D
  have hIpos : 1 ≤ Icard := by
    dsimp [Icard]
    exact Fintype.card_pos_iff.mpr
      ⟨H.connectedComponentMk ⟨0, by omega⟩⟩
  have hrankpos : 1 ≤ graphRank H := by
    rw [graphRank_eq_ncard_edgeSet_of_acyclic hAcyc]
    exact Nat.succ_le_of_lt ((Set.ncard_pos (s := H.edgeSet)).mpr hEdge)
  have hrank : graphRank H + Icard = N := by
    simpa [Icard, N] using graphRank_eq_vertexCard_sub_components hAcyc
  have hsumcard : (∑ c : H.ConnectedComponent,
      Fintype.card c.supp) = N := by
    simpa [N] using (sum_component_card_supp_eq (H := H))
  have hD0 : 0 ≤ D := by
    dsimp [D]
    exact Finset.sum_nonneg (fun z _ => sq_nonneg _)
  have hK1 : 1 ≤ K := by
    dsimp [K]
    have := Real.sqrt_nonneg C
    linarith
  have hK0 : 0 ≤ K := le_trans zero_le_one hK1
  have hQ0 : 0 ≤ Q := inv_nonneg.mpr (Nat.cast_nonneg q)
  have hnon : ∀ c : H.ConnectedComponent, Nonempty c.supp :=
    fun c => (hAcyc.isTree_connectedComponent c).connected.nonempty
  let root : (c : H.ConnectedComponent) → c.supp :=
    fun c => Classical.choice (hnon c)
  have hprod := rowGaugeBadProb_constantRowLaw_eq_prod_components
    (m := m) hm P w H
  have hprod2 := rowGaugeBadProb_constantRowLaw_eq_prod_components
    (m := m) hm P v H
  rw [hprod, hprod2]
  have ha : ∀ c ∈ (Finset.univ : Finset H.ConnectedComponent),
      |a c| ≤ M c := by
    intro c _
    dsimp [a, M, K, Q]
    exact abs_componentBadProb_average_le hμ hm hq1 hC0 E hE hEc
      hdev P hAcyc c
  have hb : ∀ c ∈ (Finset.univ : Finset H.ConnectedComponent),
      |b c| ≤ M c := by
    intro c _
    dsimp [b, M, K, Q]
    exact abs_componentBadProb_groupAverage_le hμ hm hq1 hC0 E hE hEc
      hdev P hAcyc c
  have hd : ∀ c ∈ (Finset.univ : Finset H.ConnectedComponent),
      |a c - b c| ≤ δ c := by
    intro c _
    by_cases h1 : Fintype.card c.supp = 1
    · have h1a : componentBadProb P w H c = 1 :=
        componentBadProb_eq_one_of_card_eq_one P hAcyc c w h1
          (by simpa [w] using hμ.averageLabelMarginal_sum hm)
      have h1b : componentBadProb P v H c = 1 := by
        have hwsum : (∑ z : Fin q, w z) = 1 := by
          simpa [w] using hμ.averageLabelMarginal_sum hm
        have hvsum : (∑ z : Fin q, v z) = 1 := by
          dsimp [v]
          exact sum_groupAverageVector_eq_one hwsum hE hEc
        exact componentBadProb_eq_one_of_card_eq_one P hAcyc c v h1 hvsum
      dsimp [a, b, δ]
      simp [h1, h1a, h1b]
    · dsimp [a, b, δ]
      rw [if_neg h1]
      have hcmp := componentBadProb_comparison_qpow (μ := μ) P E hP
        hAcyc c (root c) hμ hm hq1 hC0 hE hEc hdev
      simpa [w, v, D, K, Q] using hcmp
  have htel := abs_prod_sub_prod_le_sum
    (Finset.univ : Finset H.ConnectedComponent) a b M δ ha hb hd
  have hterm : ∀ c ∈ (Finset.univ : Finset H.ConnectedComponent),
      δ c * (∏ j ∈ (Finset.univ : Finset H.ConnectedComponent).erase c,
        M j)
      ≤ (N : ℝ) * (2 : ℝ) ^ N * K ^ (N - 2)
          * Q ^ (graphRank H - 1) * D := by
    intro c _
    by_cases h1 : Fintype.card c.supp = 1
    · dsimp [δ]
      simp [h1]
      positivity
    · let l : ℕ := Fintype.card c.supp
      have hl2 : 2 ≤ l := by
        have hcpos : 1 ≤ l := Fintype.card_pos_iff.mpr (hnon c)
        dsimp [l]
        omega
      have hlN : l ≤ N := by
        dsimp [l, N]
        have hmem := Finset.mem_univ c
        have hle := Finset.single_le_sum
          (s := (Finset.univ : Finset H.ConnectedComponent))
          (f := fun j : H.ConnectedComponent => Fintype.card j.supp)
          (fun j _ => Nat.zero_le _) hmem
        rw [hsumcard] at hle
        simpa [N] using hle
      have hprodident := prod_erase_component_size_bound (H := H) (q := q) (C := C) c
      have hidK : (Real.sqrt C + 1) ^ (l - 2)
            * (Real.sqrt C + 1) ^ (N - l)
          = (Real.sqrt C + 1) ^ (N - 2) := by
        rw [← pow_add]
        congr 1
        omega
      have hidQ : ((q : ℝ)⁻¹) ^ (l - 2)
            * ((q : ℝ)⁻¹) ^ (N - l)
          = ((q : ℝ)⁻¹) ^ (N - 2) := by
        rw [← pow_add]
        congr 1
        omega
      have hqpow := qpow_component_exponent (q := q) (Icard := Icard)
        (r := graphRank H) (N := N) (by omega) hrankpos hIpos hrank
      have hterm_eq : δ c *
          (∏ j ∈ (Finset.univ : Finset H.ConnectedComponent).erase c,
            M j)
          = (Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
              * (Real.sqrt C + 1) ^ (m + 1 - 2)
              * ((q : ℝ)⁻¹) ^ (graphRank H - 1) * D := by
        have hKcombine : (Real.sqrt C + 1) ^ (Fintype.card c.supp - 2)
              * (Real.sqrt C + 1) ^ (m + 1 - Fintype.card c.supp)
            = (Real.sqrt C + 1) ^ (m + 1 - 2) := by
          rw [← pow_add]
          congr 1
          omega
        have hQcombine : ((q : ℝ)⁻¹) ^ (Fintype.card c.supp - 2)
              * ((q : ℝ)⁻¹) ^ (m + 1 - Fintype.card c.supp)
            = ((q : ℝ)⁻¹) ^ (m + 1 - 2) := by
          rw [← pow_add]
          congr 1
          omega
        have hqcombine : (q : ℝ) ^ (Fintype.card H.ConnectedComponent - 1)
              * ((q : ℝ)⁻¹) ^ (m + 1 - 2)
            = ((q : ℝ)⁻¹) ^ (graphRank H - 1) := by
          simpa [N, Icard] using hqpow
        dsimp [δ, K, Q]
        rw [if_neg h1, hprodident, mul_pow]
        calc
          (Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
              * (Real.sqrt C + 1) ^ (Fintype.card c.supp - 2)
              * ((q : ℝ)⁻¹) ^ (Fintype.card c.supp - 2) * D
              * ((q : ℝ) ^ (Fintype.card H.ConnectedComponent - 1)
                * ((Real.sqrt C + 1) ^ (m + 1 - Fintype.card c.supp)
                  * ((q : ℝ)⁻¹) ^ (m + 1 - Fintype.card c.supp)))
              = (Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
                * ((Real.sqrt C + 1) ^ (Fintype.card c.supp - 2)
                  * (Real.sqrt C + 1) ^ (m + 1 - Fintype.card c.supp))
                * (((q : ℝ)⁻¹) ^ (Fintype.card c.supp - 2)
                  * ((q : ℝ)⁻¹) ^ (m + 1 - Fintype.card c.supp))
                * (q : ℝ) ^ (Fintype.card H.ConnectedComponent - 1) * D := by
                  ring
          _ = (Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
                * (Real.sqrt C + 1) ^ (m + 1 - 2)
                * ((q : ℝ)⁻¹) ^ (m + 1 - 2)
                * (q : ℝ) ^ (Fintype.card H.ConnectedComponent - 1) * D := by
                  rw [hKcombine, hQcombine]
          _ = (Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
                * (Real.sqrt C + 1) ^ (m + 1 - 2) * D
                * ((q : ℝ) ^ (Fintype.card H.ConnectedComponent - 1)
                  * ((q : ℝ)⁻¹) ^ (m + 1 - 2)) := by
                  ring
          _ = (Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
                * (Real.sqrt C + 1) ^ (m + 1 - 2)
                * ((q : ℝ)⁻¹) ^ (graphRank H - 1) * D := by
                  rw [hqcombine]
                  ring
      rw [hterm_eq]
      have hlR : (l : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlN
      have h2R : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num) hlN
      have hKpow0 : 0 ≤ K ^ (N - 2) := pow_nonneg hK0 _
      have hQpow0 : 0 ≤ Q ^ (graphRank H - 1) := pow_nonneg hQ0 _
      have hconst0 : 0 ≤ (N : ℝ) * (2 : ℝ) ^ N * K ^ (N - 2)
          * Q ^ (graphRank H - 1) * D := by positivity
      have hmul : (l : ℝ) * (2 : ℝ) ^ l ≤ (N : ℝ) * (2 : ℝ) ^ N := by
        exact mul_le_mul hlR h2R (by positivity) (by positivity)
      have h1' : (l : ℝ) * (2 : ℝ) ^ l
          * (K ^ (N - 2) * Q ^ (graphRank H - 1) * D)
          ≤ (N : ℝ) * (2 : ℝ) ^ N
          * (K ^ (N - 2) * Q ^ (graphRank H - 1) * D) := by
        exact mul_le_mul hmul le_rfl
          (by positivity) (by positivity)
      calc
        (l : ℝ) * (2 : ℝ) ^ l * K ^ (N - 2)
            * Q ^ (graphRank H - 1) * D
            = (l : ℝ) * (2 : ℝ) ^ l
                * (K ^ (N - 2) * Q ^ (graphRank H - 1) * D) := by ring
        _ ≤ (N : ℝ) * (2 : ℝ) ^ N
                * (K ^ (N - 2) * Q ^ (graphRank H - 1) * D) := h1'
        _ = (N : ℝ) * (2 : ℝ) ^ N * K ^ (N - 2)
                * Q ^ (graphRank H - 1) * D := by ring
  have hsumle := Finset.sum_le_sum hterm
  have hIle : (Icard : ℝ) ≤ (N : ℝ) := by
    have : Icard ≤ N := by omega
    exact_mod_cast this
  calc
    |(∏ c : H.ConnectedComponent, a c) - ∏ c : H.ConnectedComponent, b c|
        ≤ ∑ c ∈ (Finset.univ : Finset H.ConnectedComponent),
            δ c * (∏ j ∈ (Finset.univ : Finset H.ConnectedComponent).erase c,
              M j) := htel
    _ ≤ ∑ _c ∈ (Finset.univ : Finset H.ConnectedComponent),
            (N : ℝ) * (2 : ℝ) ^ N * K ^ (N - 2)
              * Q ^ (graphRank H - 1) * D := hsumle
    _ = (Icard : ℝ) * ((N : ℝ) * (2 : ℝ) ^ N * K ^ (N - 2)
              * Q ^ (graphRank H - 1) * D) := by simp [Icard]
    _ ≤ (N : ℝ) * ((N : ℝ) * (2 : ℝ) ^ N * K ^ (N - 2)
              * Q ^ (graphRank H - 1) * D) := by
          exact mul_le_mul_of_nonneg_right hIle
            (by positivity)
    _ = (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
          * (Real.sqrt C + 1) ^ (m + 1 - 2))
        * ((q : ℝ)⁻¹) ^ (graphRank H - 1)
        * ∑ z : Fin q,
            (averageLabelMarginal μ z
              - groupAverageVector (averageLabelMarginal μ) E z) ^ 2 := by
          dsimp [N, K, Q, D, w, v]
          ring
noncomputable def standardExceptional {q : ℕ} (p : Equiv.Perm (Fin q)) :
    Finset (Fin q) :=
  (p ^ 2).supportFinset

noncomputable def standardOrdinary {q : ℕ} (p : Equiv.Perm (Fin q)) :
    Finset (Fin q) :=
  Finset.univ \ standardExceptional p

lemma standardExceptional_card {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) :
    (standardExceptional p).card = 3 := by
  classical
  have h := GoodMatchingLaw_movedCount_sq_eq_three hp
  have hc := movedCount_eq_supportFinset_card (p ^ 2)
  dsimp [standardExceptional]
  rw [← hc]
  exact h

lemma mem_standardExceptional_iff {q : ℕ} (p : Equiv.Perm (Fin q))
    (x : Fin q) :
    x ∈ standardExceptional p ↔ (p ^ 2) x ≠ x := by
  classical
  dsimp [standardExceptional]
  rw [Equiv.Perm.mem_supportFinset_iff]

lemma standardExceptional_preserved {q : ℕ} (p : Equiv.Perm (Fin q))
    (x : Fin q) :
    x ∈ standardExceptional p ↔ p x ∈ standardExceptional p := by
  classical
  rw [mem_standardExceptional_iff p x, mem_standardExceptional_iff p (p x)]
  constructor
  · intro h hfix
    apply h
    apply p.injective
    calc
      p ((p ^ 2) x) = (p ^ 2) (p x) := by
        simp only [pow_two, Equiv.Perm.mul_apply]
      _ = p x := hfix
  · intro h hfix
    apply h
    calc
      (p ^ 2) (p x) = p ((p ^ 2) x) := by
        simp only [pow_two, Equiv.Perm.mul_apply]
      _ = p x := by rw [hfix]
lemma GoodMatchingLaw_p_ne {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) (x : Fin q) :
    p x ≠ x := by
  classical
  intro hx
  have h0 := GoodMatchingLaw_fixedCount_eq_zero hp
  have hmem : x ∈ Finset.univ.filter (fun y : Fin q => p y = y) := by
    simp [hx]
  have hpos : 0 < fixedCount p := by
    dsimp [fixedCount]
    exact Finset.card_pos.mpr ⟨x, hmem⟩
  omega

lemma mem_standardOrdinary_iff {q : ℕ} (p : Equiv.Perm (Fin q)) (x : Fin q) :
    x ∈ standardOrdinary p ↔ (p ^ 2) x = x := by
  classical
  dsimp [standardOrdinary]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  rw [mem_standardExceptional_iff]
  constructor
  · intro h
    by_contra hne
    exact h hne
  · intro h hne
    exact hne h

lemma pow_two_fix_of_mem_standardOrdinary {q : ℕ}
    (p : Equiv.Perm (Fin q)) {x : Fin q} (hx : x ∈ standardOrdinary p) :
    (p ^ 2) x = x :=
  (mem_standardOrdinary_iff p x).mp hx

lemma exists_threeCycleFactor_of_mem_standardExceptional {q : ℕ}
    {p r : Equiv.Perm (Fin q)} (hp : GoodMatchingLaw p r) {x : Fin q}
    (hx : x ∈ standardExceptional p) :
    ∃ c ∈ p.cycleFactorsFinset,
      c.supportFinset.card = 3 ∧ x ∈ c.supportFinset := by
  classical
  have hxne : p x ≠ x := GoodMatchingLaw_p_ne hp x
  have hxsupp : x ∈ p.supportFinset := by
    rw [Equiv.Perm.mem_supportFinset_iff]
    exact hxne
  obtain ⟨c, hcF, hxc⟩ :=
    Equiv.Perm.mem_supportFinset_iff_mem_supportFinset_of_mem_cycleFactorsFinset.mp hxsupp
  have hcard := GoodMatchingLaw_factor_card_two_or_three hp hcF
  rcases hcard with h2 | h3
  · exfalso
    have hfix := cycleFactor_pow_two_apply_of_card_two hcF h2 hxc
    -- hfix: (p ^ 2) x = x, contradicting exceptional membership
    have hne := (mem_standardExceptional_iff p x).mp hx
    exact hne hfix
  · exact ⟨c, hcF, h3, hxc⟩
lemma pow_three_fix_of_mem_standardExceptional {q : ℕ}
    {p r : Equiv.Perm (Fin q)} (hp : GoodMatchingLaw p r) {x : Fin q}
    (hx : x ∈ standardExceptional p) :
    (p ^ 3) x = x := by
  classical
  obtain ⟨c, hcF, hcard, hxc⟩ :=
    exists_threeCycleFactor_of_mem_standardExceptional hp hx
  have hcprop := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcF
  have hpc : ∀ y ∈ c.supportFinset, p y = c y := by
    intro y hy
    exact (hcprop.2 y hy).symm
  have hclosed : ∀ y ∈ c.supportFinset, c y ∈ c.supportFinset := by
    intro y hy
    rw [Equiv.Perm.mem_supportFinset_iff] at hy ⊢
    intro hcy
    exact hy (c.injective hcy)
  have hpx : p x = c x := hpc x hxc
  have hcxmem : c x ∈ c.supportFinset := hclosed x hxc
  have hpcx : p (c x) = c (c x) := hpc (c x) hcxmem
  have hc2xmem : c (c x) ∈ c.supportFinset := hclosed (c x) hcxmem
  have hpc2x : p (c (c x)) = c (c (c x)) := hpc (c (c x)) hc2xmem
  have hc3 : c ^ 3 = 1 := by
    have hord := hcprop.1.orderOf
    rw [hcard] at hord
    have hpow := pow_orderOf_eq_one c
    rw [hord] at hpow
    exact hpow
  calc
    (p ^ 3) x = p (p (p x)) := by simp [pow_succ]
    _ = p (p (c x)) := by rw [hpx]
    _ = p (c (c x)) := by rw [hpcx]
    _ = c (c (c x)) := hpc2x
    _ = (c ^ 3) x := by simp [pow_succ]
    _ = x := by rw [hc3]; simp
lemma pow_mem_standardExceptional_iff {q : ℕ} (p : Equiv.Perm (Fin q))
    (k : ℕ) (x : Fin q) :
    x ∈ standardExceptional p ↔ (p ^ k) x ∈ standardExceptional p := by
  classical
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, Equiv.Perm.mul_apply]
      exact (standardExceptional_preserved p x).trans (ih (p x))

lemma pow_three_mul_fix_standardExceptional {q : ℕ}
    {p r : Equiv.Perm (Fin q)} (hp : GoodMatchingLaw p r)
    {x : Fin q} (hx : x ∈ standardExceptional p) (m : ℕ) :
    (p ^ (3 * m)) x = x := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 3 * (m + 1) = 3 * m + 3 by omega, pow_add,
        Equiv.Perm.mul_apply,
        pow_three_fix_of_mem_standardExceptional hp hx, ih]
lemma pow_mem_standardOrdinary_iff {q : ℕ} (p : Equiv.Perm (Fin q))
    (k : ℕ) (x : Fin q) :
    x ∈ standardOrdinary p ↔ (p ^ k) x ∈ standardOrdinary p := by
  classical
  have hE := pow_mem_standardExceptional_iff p k x
  dsimp [standardOrdinary]
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact not_congr hE

lemma standardExceptional_pow_fix_iff {q : ℕ}
    {p r : Equiv.Perm (Fin q)} (hp : GoodMatchingLaw p r)
    {x : Fin q} (hx : x ∈ standardExceptional p) (k : ℕ) :
    (p ^ k) x = x ↔ 3 ∣ k := by
  classical
  constructor
  · intro hfix
    let m := k / 3
    let rr := k % 3
    have hk : k = 3 * m + rr := by
      dsimp [m, rr]
      exact (Nat.div_add_mod k 3).symm
    have hrlt : rr < 3 := by
      dsimp [rr]
      exact Nat.mod_lt k (by norm_num)
    have h3m : ∀ y ∈ standardExceptional p, (p ^ (3 * m)) y = y :=
      fun y hy => pow_three_mul_fix_standardExceptional hp hy m
    have hrrE : (p ^ rr) x ∈ standardExceptional p :=
      (pow_mem_standardExceptional_iff p rr x).mp hx
    have h3 := h3m ((p ^ rr) x) hrrE
    have hrrfix : (p ^ rr) x = x := by
      have h := hfix
      rw [hk, pow_add, Equiv.Perm.mul_apply] at h
      exact h3.symm.trans h
    have hr : rr = 0 ∨ rr = 1 ∨ rr = 2 := by omega
    rcases hr with h0 | h1 | h2
    · apply Nat.dvd_of_mod_eq_zero
      simpa [rr] using h0
    · exfalso
      have hpx : p x = x := by simpa [h1] using hrrfix
      exact GoodMatchingLaw_p_ne hp x hpx
    · exfalso
      have hp2x : (p ^ 2) x = x := by simpa [h2] using hrrfix
      exact (mem_standardExceptional_iff p x).mp hx hp2x
  · intro hdiv
    obtain ⟨m, rfl⟩ := hdiv
    exact pow_three_mul_fix_standardExceptional hp hx m

lemma pow_two_mul_fix_standardOrdinary {q : ℕ} (p : Equiv.Perm (Fin q))
    {x : Fin q} (hx : x ∈ standardOrdinary p) (m : ℕ) :
    (p ^ (2 * m)) x = x := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add,
        Equiv.Perm.mul_apply, pow_two_fix_of_mem_standardOrdinary p hx, ih]
lemma standardOrdinary_pow_fix_iff {q : ℕ}
    {p r : Equiv.Perm (Fin q)} (hp : GoodMatchingLaw p r)
    {x : Fin q} (hx : x ∈ standardOrdinary p) (k : ℕ) :
    (p ^ k) x = x ↔ 2 ∣ k := by
  classical
  constructor
  · intro hfix
    let m := k / 2
    let rr := k % 2
    have hk : k = 2 * m + rr := by
      dsimp [m, rr]
      exact (Nat.div_add_mod k 2).symm
    have hrlt : rr < 2 := by
      dsimp [rr]
      exact Nat.mod_lt k (by norm_num)
    have h2m : ∀ y ∈ standardOrdinary p, (p ^ (2 * m)) y = y :=
      fun y hy => pow_two_mul_fix_standardOrdinary p hy m
    have hrrO : (p ^ rr) x ∈ standardOrdinary p :=
      (pow_mem_standardOrdinary_iff p rr x).mp hx
    have h2 := h2m ((p ^ rr) x) hrrO
    have hrrfix : (p ^ rr) x = x := by
      have h := hfix
      rw [hk, pow_add, Equiv.Perm.mul_apply] at h
      exact h2.symm.trans h
    have hr : rr = 0 ∨ rr = 1 := by omega
    rcases hr with h0 | h1
    · apply Nat.dvd_of_mod_eq_zero
      simpa [rr] using h0
    · exfalso
      have hpx : p x = x := by simpa [h1] using hrrfix
      exact GoodMatchingLaw_p_ne hp x hpx
  · intro hdiv
    obtain ⟨m, rfl⟩ := hdiv
    exact pow_two_mul_fix_standardOrdinary p hx m
lemma standardPower_fixedFinset_dichotomy {q : ℕ}
    {p r : Equiv.Perm (Fin q)} (hp : GoodMatchingLaw p r) (k : ℕ) :
    let F : Finset (Fin q) :=
      Finset.univ.filter (fun x => (p ^ k) x = x)
    F = Finset.univ ∨ F = standardExceptional p
      ∨ F = standardOrdinary p ∨ F = ∅ := by
  classical
  let F : Finset (Fin q) :=
    Finset.univ.filter (fun x => (p ^ k) x = x)
  by_cases h3 : 3 ∣ k <;> by_cases h2 : 2 ∣ k
  · left
    have hall : ∀ x : Fin q, (p ^ k) x = x := by
      intro x
      by_cases hx : x ∈ standardExceptional p
      · exact (standardExceptional_pow_fix_iff hp hx k).mpr h3
      · have hxO : x ∈ standardOrdinary p := by
          dsimp [standardOrdinary]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact hx
        exact (standardOrdinary_pow_fix_iff hp hxO k).mpr h2
    ext x
    simp [hall x]
  · right
    left
    have hiff : ∀ x : Fin q, (p ^ k) x = x ↔ x ∈ standardExceptional p := by
      intro x
      by_cases hx : x ∈ standardExceptional p
      · exact ⟨fun _ => hx, fun _ =>
          (standardExceptional_pow_fix_iff hp hx k).mpr h3⟩
      · have hxO : x ∈ standardOrdinary p := by
          dsimp [standardOrdinary]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact hx
        have hno : ¬ (p ^ k) x = x := fun hf =>
          h2 ((standardOrdinary_pow_fix_iff hp hxO k).mp hf)
        exact ⟨fun hf => (hno hf).elim, fun hmem => (hx hmem).elim⟩
    ext x
    simp [hiff x]
  · right
    right
    left
    have hiff : ∀ x : Fin q, (p ^ k) x = x ↔ x ∈ standardOrdinary p := by
      intro x
      by_cases hx : x ∈ standardExceptional p
      · have hno : ¬ (p ^ k) x = x := fun hf =>
          h3 ((standardExceptional_pow_fix_iff hp hx k).mp hf)
        have hxO : x ∉ standardOrdinary p := by
          dsimp [standardOrdinary]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact not_not.mpr hx
        exact ⟨fun hf => (hno hf).elim, fun hmem => (hxO hmem).elim⟩
      · have hxO : x ∈ standardOrdinary p := by
          dsimp [standardOrdinary]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact hx
        exact ⟨fun _ => hxO, fun _ =>
          (standardOrdinary_pow_fix_iff hp hxO k).mpr h2⟩
    ext x
    simp [hiff x]
  · right
    right
    right
    have hno : ∀ x : Fin q, (p ^ k) x ≠ x := by
      intro x
      by_cases hx : x ∈ standardExceptional p
      · exact fun hf =>
          h3 ((standardExceptional_pow_fix_iff hp hx k).mp hf)
      · have hxO : x ∈ standardOrdinary p := by
          dsimp [standardOrdinary]
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
          exact hx
        exact fun hf =>
          h2 ((standardOrdinary_pow_fix_iff hp hxO k).mp hf)
    ext x
    simp [hno x]
lemma GoodMatchingLaw_pow_six {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) : p ^ 6 = 1 := by
  classical
  rw [← orderOf_dvd_iff_pow_eq_one]
  rw [← Equiv.Perm.lcm_cycleType p, Multiset.lcm_dvd]
  intro b hb
  rcases hp with ⟨k, hcycle, hk, hr⟩
  rw [hcycle] at hb
  simp only [Multiset.mem_add, Multiset.mem_replicate, Multiset.mem_singleton] at hb
  rcases hb with hb2 | hb3
  · rw [hb2.2]
    norm_num
  · rw [hb3]
    norm_num
def StandardTemplateFamily {m q : ℕ} (p : Equiv.Perm (Fin q))
    (P : Fin m → Equiv.Perm (Fin q)) : Prop :=
  ∃ e : Fin m → ℕ, ∀ s : Fin m, P s = p ^ (e s)

lemma StandardTemplateFamily_preserves_exceptional {m q : ℕ}
    {p : Equiv.Perm (Fin q)} {P : Fin m → Equiv.Perm (Fin q)}
    (hP : StandardTemplateFamily p P) (s : Fin m) (z : Fin q) :
    z ∈ standardExceptional p ↔ P s z ∈ standardExceptional p := by
  rcases hP with ⟨e, he⟩
  rw [he s]
  exact pow_mem_standardExceptional_iff p (e s) z

lemma StandardTemplateFamily_preserves_ordinary {m q : ℕ}
    {p : Equiv.Perm (Fin q)} {P : Fin m → Equiv.Perm (Fin q)}
    (hP : StandardTemplateFamily p P) (s : Fin m) (z : Fin q) :
    z ∈ standardOrdinary p ↔ P s z ∈ standardOrdinary p := by
  rcases hP with ⟨e, he⟩
  rw [he s]
  exact pow_mem_standardOrdinary_iff p (e s) z
lemma StandardTemplateFamily_relative_zpow {m q : ℕ}
    {p : Equiv.Perm (Fin q)} {P : Fin m → Equiv.Perm (Fin q)}
    (hP : StandardTemplateFamily p P) (i j : Fin m) :
    ∃ z : ℤ, (P i)⁻¹ * P j = p ^ z := by
  rcases hP with ⟨e, he⟩
  refine ⟨(e j : ℤ) - (e i : ℤ), ?_⟩
  rw [he i, he j]
  calc
    (p ^ e i)⁻¹ * p ^ e j = (p ^ (e i : ℤ))⁻¹ * p ^ (e j : ℤ) := by
      simp
    _ = p ^ (-(e i : ℤ)) * p ^ (e j : ℤ) := by
      rw [zpow_neg]
    _ = p ^ (-(e i : ℤ) + (e j : ℤ)) := by
      rw [← zpow_add]
    _ = p ^ ((e j : ℤ) - (e i : ℤ)) := by
      congr 1
      ring
lemma standardPower_zpow_fixedFinset_dichotomy {q : ℕ}
    {p r : Equiv.Perm (Fin q)} (hp : GoodMatchingLaw p r) (z : ℤ) :
    let F : Finset (Fin q) :=
      Finset.univ.filter (fun x => (p ^ z) x = x)
    F = Finset.univ ∨ F = standardExceptional p
      ∨ F = standardOrdinary p ∨ F = ∅ := by
  classical
  by_cases hz : 0 ≤ z
  · let k := z.toNat
    have hk : (k : ℤ) = z := Int.toNat_of_nonneg hz
    have hzk : p ^ z = p ^ k := by
      rw [← hk]
      exact zpow_natCast p k
    simpa [hzk] using standardPower_fixedFinset_dichotomy hp k
  · let k := (-z).toNat
    have hk : (k : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    have hz_eq : z = -(k : ℤ) := by omega
    have hzk : p ^ z = (p ^ k)⁻¹ := by
      rw [hz_eq, zpow_neg, zpow_natCast]
    have hfilter : (Finset.univ.filter (fun x : Fin q => (p ^ z) x = x))
        = Finset.univ.filter (fun x : Fin q => (p ^ k) x = x) := by
      apply Finset.filter_congr
      intro x _
      rw [hzk]
      constructor
      · intro h
        have := congrArg (fun y : Fin q => (p ^ k) y) h
        simpa using this.symm
      · intro h
        calc
          ((p ^ k)⁻¹) x = ((p ^ k)⁻¹) ((p ^ k) x) := by rw [h]
          _ = x := by simp
    simpa [hfilter] using standardPower_fixedFinset_dichotomy hp k
def IsStandardFixedSet {q : ℕ} (p : Equiv.Perm (Fin q))
    (S : Finset (Fin q)) : Prop :=
  S = Finset.univ ∨ S = standardExceptional p
    ∨ S = standardOrdinary p ∨ S = ∅

lemma standardPower_fixedFinset_isStandardFixedSet {q : ℕ}
    {p r : Equiv.Perm (Fin q)} (hp : GoodMatchingLaw p r) (k : ℕ) :
    IsStandardFixedSet p
      (Finset.univ.filter (fun x : Fin q => (p ^ k) x = x)) := by
  have h := standardPower_fixedFinset_dichotomy hp k
  simpa [IsStandardFixedSet] using h

lemma IsStandardFixedSet.inter {q : ℕ} {p : Equiv.Perm (Fin q)}
    {S T : Finset (Fin q)}
    (hS : IsStandardFixedSet p S) (hT : IsStandardFixedSet p T) :
    IsStandardFixedSet p (S ∩ T) := by
  classical
  rcases hS with rfl | rfl | rfl | rfl <;>
    rcases hT with rfl | rfl | rfl | rfl <;>
    simp [IsStandardFixedSet, standardOrdinary]

lemma IsStandardFixedSet.biInter {q : ℕ} {p : Equiv.Perm (Fin q)}
    {ι : Type} (s : Finset ι) (f : ι → Finset (Fin q))
    (h : ∀ i ∈ s, IsStandardFixedSet p (f i)) :
    IsStandardFixedSet p (s.inf f) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp [Finset.inf_empty, IsStandardFixedSet]
  | insert a s ha ih =>
      have hfa : IsStandardFixedSet p (f a) := h a (Finset.mem_insert_self _ _)
      have hs : ∀ i ∈ s, IsStandardFixedSet p (f i) :=
        fun i hi => h i (Finset.mem_insert_of_mem hi)
      have his := ih hs
      simpa [Finset.inf_insert] using hfa.inter his
lemma exists_spanningForest_same_graphRank {m : ℕ}
    (H : SimpleGraph (Fin (m + 1))) :
    ∃ F : SimpleGraph (Fin (m + 1)),
      F ≤ H ∧ F.IsAcyclic ∧ graphRank F = graphRank H := by
  classical
  obtain ⟨F, hFle, hFac, hFreach⟩ :=
    SimpleGraph.exists_isAcyclic_reachable_eq_le (G := H)
  exact ⟨F, hFle, hFac, graphRank_eq_of_reachable_eq hFreach⟩
lemma rowGaugeBadProb_acyclic_comparison_X0
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E)
    {H : SimpleGraph (Fin (m + 1))} (hAcyc : H.IsAcyclic)
    (hEdge : H.edgeSet.Nonempty) :
    (m : ℝ) *
        |rowGaugeBadProb P
            (constantRowLaw (m := m) (averageLabelMarginal μ)) H
          - rowGaugeBadProb P
            (constantRowLaw (m := m)
              (groupAverageVector (averageLabelMarginal μ) E)) H|
      ≤ (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
          * (Real.sqrt C + 1) ^ (m + 1 - 2))
        * ((q : ℝ)⁻¹) ^ (graphRank H - 1)
        * paperX0 μ E := by
  classical
  have hplain := rowGaugeBadProb_acyclic_comparison_paperX0
    hμ hm hq1 hC0 E hE hEc hdev P hP hAcyc hEdge
  have hD := mul_labelVectorL2Sq_average_sub_groupAverage_le_paperX0
    (μ := μ) hm E hE hEc
  have hconst0 : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
      * (Real.sqrt C + 1) ^ (m + 1 - 2))
      * ((q : ℝ)⁻¹) ^ (graphRank H - 1) := by positivity
  have hconst0' : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
      * (Real.sqrt C + 1) ^ (m + 1 - 2)) *
      ((q : ℝ)⁻¹) ^ (graphRank H - 1) := hconst0
  have hm0 : 0 ≤ (m : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hplain hm0
  calc
    (m : ℝ) *
        |rowGaugeBadProb P
            (constantRowLaw (m := m) (averageLabelMarginal μ)) H
          - rowGaugeBadProb P
            (constantRowLaw (m := m)
              (groupAverageVector (averageLabelMarginal μ) E)) H|
        ≤ (m : ℝ) * ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m + 1 - 2))
          * ((q : ℝ)⁻¹) ^ (graphRank H - 1)
          * ∑ z : Fin q,
              (averageLabelMarginal μ z
                - groupAverageVector (averageLabelMarginal μ) E z) ^ 2) := hmul
    _ = ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m + 1 - 2))
          * ((q : ℝ)⁻¹) ^ (graphRank H - 1))
        * ((m : ℝ) * ∑ z : Fin q,
              (averageLabelMarginal μ z
                - groupAverageVector (averageLabelMarginal μ) E z) ^ 2) := by ring
    _ ≤ ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m + 1 - 2))
          * ((q : ℝ)⁻¹) ^ (graphRank H - 1)) * paperX0 μ E :=
          mul_le_mul_of_nonneg_left hD hconst0
noncomputable def permutedProductSumOn {q : ℕ} (Z : Finset (Fin q))
    (r : ℕ) (w : Fin q → ℝ) (σ : Fin r → Equiv.Perm (Fin q)) : ℝ :=
  ∑ z ∈ Z, ∏ t : Fin r, w (σ t z)

lemma permutedProductSumOn_expand {q : ℕ} (Z : Finset (Fin q)) (r : ℕ)
    (w v : Fin q → ℝ) (σ : Fin r → Equiv.Perm (Fin q)) :
    permutedProductSumOn Z r w σ
      = ∑ S ∈ ((Finset.univ : Finset (Fin r)).powerset),
          ∑ z ∈ Z,
            (∏ t ∈ S, (w (σ t z) - v (σ t z)))
              * ∏ t ∈ Finset.univ \ S, v (σ t z) := by
  classical
  unfold permutedProductSumOn
  calc
    (∑ z ∈ Z, ∏ t : Fin r, w (σ t z))
        = ∑ z ∈ Z,
            ∑ S ∈ ((Finset.univ : Finset (Fin r)).powerset),
              (∏ t ∈ S, (w (σ t z) - v (σ t z)))
                * ∏ t ∈ Finset.univ \ S, v (σ t z) := by
          apply Finset.sum_congr rfl
          intro z _
          have hwz : (fun t : Fin r => w (σ t z))
              = fun t : Fin r =>
                  (w (σ t z) - v (σ t z)) + v (σ t z) := by
            funext t
            ring
          rw [hwz, Finset.prod_add]
    _ = ∑ S ∈ ((Finset.univ : Finset (Fin r)).powerset),
          ∑ z ∈ Z,
            (∏ t ∈ S, (w (σ t z) - v (σ t z)))
              * ∏ t ∈ Finset.univ \ S, v (σ t z) := by
          exact Finset.sum_comm
lemma sum_perm_invariant {q : ℕ} (Z : Finset (Fin q))
    (g : Equiv.Perm (Fin q))
    (hg : ∀ z : Fin q, z ∈ Z ↔ g z ∈ Z) (f : Fin q → ℝ) :
    (∑ z ∈ Z, f (g z)) = ∑ z ∈ Z, f z := by
  classical
  apply Finset.sum_bij (fun z _ => g z)
  · intro z hz
    exact (hg z).mp hz
  · intro z1 _ z2 _ h
    exact g.injective h
  · intro y hy
    refine ⟨g.symm y, ?_, by simp⟩
    exact (hg (g.symm y)).mpr (by simpa using hy)
  · intro z _
    rfl
lemma permutedProductSumOn_linear_terms_eq_zero {q : ℕ} (Z : Finset (Fin q))
    (r : ℕ) (w v : Fin q → ℝ) (σ : Fin r → Equiv.Perm (Fin q))
    (hσZ : ∀ t : Fin r, ∀ z : Fin q, z ∈ Z ↔ σ t z ∈ Z)
    (hvZ : ∃ c : ℝ, ∀ z ∈ Z, v z = c)
    (hzeroZ : (∑ z ∈ Z, (w z - v z)) = 0) :
    (∑ s : Fin r, ∑ z ∈ Z,
        (w (σ s z) - v (σ s z))
          * ∏ t ∈ Finset.univ \ {s}, v (σ t z)) = 0 := by
  classical
  rcases hvZ with ⟨c, hc⟩
  apply Finset.sum_eq_zero
  intro s _
  have hprod : ∀ z ∈ Z,
      (∏ t ∈ Finset.univ \ {s}, v (σ t z)) = c ^ (r - 1) := by
    intro z hz
    have hvc : ∀ t ∈ Finset.univ \ {s}, v (σ t z) = c := by
      intro t _
      exact hc (σ t z) ((hσZ t z).mp hz)
    rw [Finset.prod_congr rfl hvc, Finset.prod_const]
    congr 1
    simp [Finset.card_sdiff]
  have hz : (∑ z ∈ Z, (w (σ s z) - v (σ s z)))
      = ∑ z ∈ Z, (w z - v z) :=
    sum_perm_invariant Z (σ s) (hσZ s) (fun z => w z - v z)
  have hsum := hz.trans hzeroZ
  calc
    (∑ z ∈ Z, (w (σ s z) - v (σ s z))
        * ∏ t ∈ Finset.univ \ {s}, v (σ t z))
        = ∑ z ∈ Z, (w (σ s z) - v (σ s z)) * c ^ (r - 1) := by
          apply Finset.sum_congr rfl
          intro z hzmem
          rw [hprod z hzmem]
    _ = c ^ (r - 1) * ∑ z ∈ Z, (w (σ s z) - v (σ s z)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro z _
          ring
    _ = 0 := by rw [hsum, mul_zero]
lemma abs_subsetTerm_le_pointwise {q r : ℕ} (d v : Fin q → ℝ)
    (σ : Fin r → Equiv.Perm (Fin q)) (S : Finset (Fin r))
    (a b : Fin r) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {B M : ℝ} (hB0 : 0 ≤ B) (hM0 : 0 ≤ M)
    (hB : ∀ z : Fin q, |v z| ≤ B) (hM : ∀ z : Fin q, |d z| ≤ M)
    (z : Fin q) :
    |(∏ t ∈ S, d (σ t z)) * ∏ t ∈ Finset.univ \ S, v (σ t z)|
      ≤ |d (σ a z)| * |d (σ b z)|
          * (M ^ (S.card - 2) * B ^ (r - S.card)) := by
  classical
  let R : Finset (Fin r) := (S.erase a).erase b
  have hb' : b ∈ S.erase a := by
    simp [hb, Ne.symm hab]
  have hRcard : R.card = S.card - 2 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
    omega
  have hcompcard : (Finset.univ \ S).card = r - S.card := by
    simp [Finset.card_sdiff]
  have hprodS : ∀ z : Fin q,
      ∏ t ∈ S, d (σ t z)
        = d (σ a z) * d (σ b z) * ∏ t ∈ R, d (σ t z) := by
    intro z
    rw [← Finset.mul_prod_erase S (fun t => d (σ t z)) ha]
    rw [← Finset.mul_prod_erase (S.erase a) (fun t => d (σ t z)) hb']
    dsimp [R]
    ring
  rw [hprodS z]
  simp only [abs_mul, Finset.abs_prod]
  have hRd : (∏ t ∈ R, |d (σ t z)|) ≤ M ^ (S.card - 2) := by
    calc
      (∏ t ∈ R, |d (σ t z)|) ≤ ∏ _t ∈ R, M := by
        gcongr with t _
        exact hM _
      _ = M ^ (S.card - 2) := by rw [Finset.prod_const, hRcard]
  have hCv : (∏ t ∈ Finset.univ \ S, |v (σ t z)|)
      ≤ B ^ (r - S.card) := by
    calc
      (∏ t ∈ Finset.univ \ S, |v (σ t z)|)
          ≤ ∏ _t ∈ Finset.univ \ S, B := by
            gcongr with t _
            exact hB _
      _ = B ^ (r - S.card) := by rw [Finset.prod_const, hcompcard]
  have hda : 0 ≤ |d (σ a z)| := abs_nonneg _
  have hdb : 0 ≤ |d (σ b z)| := abs_nonneg _
  have hMp : 0 ≤ M ^ (S.card - 2) := pow_nonneg hM0 _
  have hBp : 0 ≤ B ^ (r - S.card) := pow_nonneg hB0 _
  calc
    |d (σ a z)| * |d (σ b z)|
        * (∏ t ∈ R, |d (σ t z)|)
        * ∏ t ∈ Finset.univ \ S, |v (σ t z)|
        ≤ |d (σ a z)| * |d (σ b z)|
            * M ^ (S.card - 2) * B ^ (r - S.card) := by
              gcongr
    _ = |d (σ a z)| * |d (σ b z)|
        * (M ^ (S.card - 2) * B ^ (r - S.card)) := by ring

lemma sum_abs_subsetTerm_le_on {q r : ℕ} (Z : Finset (Fin q))
    (d v : Fin q → ℝ) (σ : Fin r → Equiv.Perm (Fin q))
    (S : Finset (Fin r)) (a b : Fin r)
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b)
    {B M : ℝ} (hB0 : 0 ≤ B) (hM0 : 0 ≤ M)
    (hB : ∀ z : Fin q, |v z| ≤ B) (hM : ∀ z : Fin q, |d z| ≤ M) :
    (∑ z ∈ Z,
        |(∏ t ∈ S, d (σ t z)) * ∏ t ∈ Finset.univ \ S, v (σ t z)|)
      ≤ (∑ z : Fin q, (d z) ^ 2)
          * M ^ (S.card - 2) * B ^ (r - S.card) := by
  classical
  let C : ℝ := M ^ (S.card - 2) * B ^ (r - S.card)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  calc
    (∑ z ∈ Z,
        |(∏ t ∈ S, d (σ t z)) * ∏ t ∈ Finset.univ \ S, v (σ t z)|)
        ≤ ∑ z : Fin q,
            |(∏ t ∈ S, d (σ t z)) * ∏ t ∈ Finset.univ \ S, v (σ t z)| := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro x hx
            simp
          · intro x _ _
            exact abs_nonneg _
    _ ≤ ∑ z : Fin q, |d (σ a z)| * |d (σ b z)| * C := by
          apply Finset.sum_le_sum
          intro z _
          exact abs_subsetTerm_le_pointwise d v σ S a b ha hb hab
            hB0 hM0 hB hM z
    _ = (∑ z : Fin q, |d (σ a z)| * |d (σ b z)|) * C := by
          rw [← Finset.sum_mul]
    _ ≤ (∑ z : Fin q, (d z) ^ 2) * C := by
          apply mul_le_mul_of_nonneg_right _ hC0
          have hsum := sum_abs_mul_two_perm_le d (σ a) (σ b)
          simpa [abs_mul] using hsum
    _ = (∑ z : Fin q, (d z) ^ 2)
          * M ^ (S.card - 2) * B ^ (r - S.card) := by
          dsimp [C]
          ring
lemma permutedProductSumOn_eq_base_add_high {q : ℕ} (Z : Finset (Fin q))
    (r : ℕ) (hr : 1 ≤ r) (w v : Fin q → ℝ)
    (σ : Fin r → Equiv.Perm (Fin q))
    (hσZ : ∀ t : Fin r, ∀ z : Fin q, z ∈ Z ↔ σ t z ∈ Z)
    (hvZ : ∃ c : ℝ, ∀ z ∈ Z, v z = c)
    (hzeroZ : (∑ z ∈ Z, (w z - v z)) = 0) :
    permutedProductSumOn Z r w σ
      = permutedProductSumOn Z r v σ
        + ∑ j ∈ Finset.range (r - 1),
            ∑ S ∈ Finset.powersetCard (2 + j)
                (Finset.univ : Finset (Fin r)),
              ∑ z ∈ Z,
                (∏ t ∈ S, (w (σ t z) - v (σ t z)))
                  * ∏ t ∈ Finset.univ \ S, v (σ t z) := by
  classical
  let F : Finset (Fin r) → ℝ := fun S =>
    ∑ z ∈ Z,
      (∏ t ∈ S, (w (σ t z) - v (σ t z)))
        * ∏ t ∈ Finset.univ \ S, v (σ t z)
  let G : ℕ → ℝ := fun j =>
    ∑ S ∈ Finset.powersetCard j (Finset.univ : Finset (Fin r)), F S
  have h0 : G 0 = permutedProductSumOn Z r v σ := by
    dsimp [G, F]
    have hpc : Finset.powersetCard 0 (Finset.univ : Finset (Fin r)) = {∅} := by
      simp
    rw [hpc]
    simp [permutedProductSumOn]
  have h1 : G 1 = 0 := by
    have hA : (∑ S ∈ Finset.powersetCard 1
          (Finset.univ : Finset (Fin r)), F S)
        = ∑ s : Fin r,
            ∑ z ∈ Z,
              (∏ t ∈ ({s} : Finset (Fin r)),
                  (w (σ t z) - v (σ t z)))
                * ∏ t ∈ Finset.univ \ ({s} : Finset (Fin r)),
                    v (σ t z) := by
      dsimp [F]
      symm
      apply Finset.sum_bij (fun s _ => ({s} : Finset (Fin r)))
      · intro s _
        rw [Finset.mem_powersetCard]
        simp
      · intro s1 _ s2 _ h
        simpa using h
      · intro S hS
        have hcard : S.card = 1 := (Finset.mem_powersetCard.mp hS).2
        obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hcard
        exact ⟨s, Finset.mem_univ _, hs.symm⟩
      · intro s _
        rfl
    dsimp [G]
    rw [show (1 : ℕ) = 1 from rfl]
    rw [hA]
    simpa only [Finset.prod_singleton] using
      permutedProductSumOn_linear_terms_eq_zero Z r w v σ hσZ hvZ hzeroZ
  have hexp : permutedProductSumOn Z r w σ =
      ∑ j ∈ Finset.range (r + 1), G j := by
    rw [permutedProductSumOn_expand Z r w v σ]
    change (∑ S ∈ (Finset.univ : Finset (Fin r)).powerset, F S)
        = ∑ j ∈ Finset.range (r + 1), G j
    rw [Finset.sum_powerset]
    simp only [Finset.card_univ, Fintype.card_fin, G]
  rw [hexp]
  rw [show r + 1 = 2 + (r - 1) by omega, Finset.sum_range_add]
  have hfirst : (∑ x ∈ Finset.range 2, G x)
      = permutedProductSumOn Z r v σ := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, Finset.sum_range_succ,
      Finset.sum_range_succ]
    simp [h0, h1]
  rw [hfirst]
lemma abs_permutedProductSumOn_sub_le_high {q : ℕ} (Z : Finset (Fin q))
    (r : ℕ) (hr : 1 ≤ r) (w v : Fin q → ℝ)
    (σ : Fin r → Equiv.Perm (Fin q))
    (hσZ : ∀ t : Fin r, ∀ z : Fin q, z ∈ Z ↔ σ t z ∈ Z)
    (hvZ : ∃ c : ℝ, ∀ z ∈ Z, v z = c)
    (hzeroZ : (∑ z ∈ Z, (w z - v z)) = 0)
    {B M : ℝ} (hB0 : 0 ≤ B) (hM0 : 0 ≤ M)
    (hB : ∀ z : Fin q, |v z| ≤ B)
    (hM : ∀ z : Fin q, |w z - v z| ≤ M) :
    |permutedProductSumOn Z r w σ - permutedProductSumOn Z r v σ|
      ≤ (∑ z : Fin q, (w z - v z) ^ 2)
          * ∑ j ∈ Finset.range (r - 1),
              (((Finset.powersetCard (2 + j)
                  (Finset.univ : Finset (Fin r))).card : ℝ)
                * M ^ j * B ^ (r - (2 + j))) := by
  classical
  let D : ℝ := ∑ z : Fin q, (w z - v z) ^ 2
  let term : Finset (Fin r) → ℝ := fun S =>
    ∑ z ∈ Z,
      (∏ t ∈ S, (w (σ t z) - v (σ t z)))
        * ∏ t ∈ Finset.univ \ S, v (σ t z)
  let H : ℝ := ∑ j ∈ Finset.range (r - 1),
    ∑ S ∈ Finset.powersetCard (2 + j) (Finset.univ : Finset (Fin r)),
      term S
  have hdiff : permutedProductSumOn Z r w σ
      - permutedProductSumOn Z r v σ = H := by
    have hbase := permutedProductSumOn_eq_base_add_high Z r hr w v σ
      hσZ hvZ hzeroZ
    dsimp [H, term, D]
    linarith
  rw [hdiff]
  calc
    |H|
        ≤ ∑ j ∈ Finset.range (r - 1),
            |∑ S ∈ Finset.powersetCard (2 + j)
                (Finset.univ : Finset (Fin r)), term S| := by
          dsimp [H]
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (r - 1),
          ∑ S ∈ Finset.powersetCard (2 + j)
              (Finset.univ : Finset (Fin r)), |term S| := by
          apply Finset.sum_le_sum
          intro j _
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (r - 1),
          ∑ S ∈ Finset.powersetCard (2 + j)
              (Finset.univ : Finset (Fin r)),
            D * M ^ j * B ^ (r - (2 + j)) := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro S hS
          have hScard : S.card = 2 + j := (Finset.mem_powersetCard.mp hS).2
          have hgt : 1 < S.card := by omega
          obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
          have hbnd := sum_abs_subsetTerm_le_on Z
            (fun z => w z - v z) v σ S a b ha hb hab
            hB0 hM0 hB hM
          have hcard2 : S.card - 2 = j := by omega
          have hright : (∑ z : Fin q, (w z - v z) ^ 2)
              * M ^ (S.card - 2) * B ^ (r - S.card)
              = D * M ^ j * B ^ (r - (2 + j)) := by
            rw [hcard2, hScard]
          have htri : |term S| ≤ ∑ z ∈ Z,
              |(∏ t ∈ S, (w (σ t z) - v (σ t z)))
                * ∏ t ∈ Finset.univ \ S, v (σ t z)| := by
            dsimp [term]
            exact Finset.abs_sum_le_sum_abs _ _
          exact htri.trans (hbnd.trans_eq hright)
    _ = D * ∑ j ∈ Finset.range (r - 1),
          (((Finset.powersetCard (2 + j)
              (Finset.univ : Finset (Fin r))).card : ℝ)
            * M ^ j * B ^ (r - (2 + j))) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.sum_const]
          simp only [nsmul_eq_mul]
          ring
lemma abs_permutedProductSumOn_sub_le_higher_order_qpow
    {q : ℕ} (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {r : ℕ} (hr : 1 ≤ r)
    (σ : Fin r → Equiv.Perm (Fin q))
    (hσ : ∀ t : Fin r, ∀ z : Fin q,
      z ∈ E ↔ σ t z ∈ E)
    (Z : Finset (Fin q))
    (hZE : Z = E ∨ Z = Finset.univ \ E) :
    |permutedProductSumOn Z r (averageLabelMarginal μ) σ
        - permutedProductSumOn Z r
            (groupAverageVector (averageLabelMarginal μ) E) σ|
      ≤ ((r : ℝ) * (2 : ℝ) ^ r * (Real.sqrt C + 1) ^ (r - 2))
        * ((q : ℝ)⁻¹) ^ (r - 2)
        * ∑ z : Fin q,
            (averageLabelMarginal μ z
              - groupAverageVector (averageLabelMarginal μ) E z) ^ 2 := by
  classical
  let w : Fin q → ℝ := averageLabelMarginal μ
  let v : Fin q → ℝ := groupAverageVector w E
  let M0 : ℝ := Real.sqrt (C * ((q : ℝ) ^ 4)⁻¹)
  let B0 : ℝ := M0 + (q : ℝ)⁻¹
  let K : ℝ := Real.sqrt C + 1
  let qi : ℝ := (q : ℝ)⁻¹
  let D : ℝ := ∑ z : Fin q, (w z - v z) ^ 2
  have hvconst : GroupConstantOn v E :=
    groupAverageVector_groupConstant w E hE hEc
  have hzeroE : (∑ z ∈ E, (w z - v z)) = 0 := by
    dsimp [w, v]
    rw [Finset.sum_sub_distrib,
      sum_groupAverageVector_eq_of_nonempty hE, sub_self]
  have hzeroEc : (∑ z ∈ Finset.univ \ E, (w z - v z)) = 0 := by
    dsimp [w, v]
    rw [Finset.sum_sub_distrib,
      sum_groupAverageVector_compl_eq_of_nonempty hEc, sub_self]
  have hσZ : ∀ t : Fin r, ∀ z : Fin q, z ∈ Z ↔ σ t z ∈ Z := by
    intro t z
    rcases hZE with rfl | hZcomp
    · exact hσ t z
    · subst Z
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact not_congr (hσ t z)
  have hvZ : ∃ c : ℝ, ∀ z ∈ Z, v z = c := by
    rcases hvconst with ⟨a, b, ha, hb⟩
    rcases hZE with rfl | hZcomp
    · exact ⟨a, fun z hz => ha z hz⟩
    · refine ⟨b, ?_⟩
      intro z hz
      rw [hZcomp] at hz
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hz
      exact hb z hz
  have hzeroZ : (∑ z ∈ Z, (w z - v z)) = 0 := by
    rcases hZE with rfl | hZcomp
    · exact hzeroE
    · rw [hZcomp]
      exact hzeroEc
  have hM : ∀ z : Fin q, |w z - v z| ≤ M0 := by
    intro z
    exact abs_averageLabelMarginal_sub_groupAverage_le_sqrt_of_coordinate_bound
      (μ := μ) hμ hm (by omega) E hE hEc hdev z
  have hB : ∀ z : Fin q, |v z| ≤ B0 := by
    intro z
    exact abs_groupAverageVector_le_of_coordinate_bound
      (μ := μ) hμ hm (by omega) E hE hEc hdev z
  have hM0non : 0 ≤ M0 := Real.sqrt_nonneg _
  have hqinv0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
  have hB0non : 0 ≤ B0 := add_nonneg hM0non hqinv0
  have hbig := abs_permutedProductSumOn_sub_le_high Z r hr w v σ
    hσZ hvZ hzeroZ hB0non hM0non hB hM
  have hMle : M0 ≤ K * qi ^ 2 := by
    have h := sqrt_mul_q4inv_le_sqrt_add_one_div_sq hq1 hC0
    simpa [M0, K, qi, inv_pow] using h
  have hBle : B0 ≤ K * qi := by
    have h := sqrt_mul_q4inv_add_inv_le_sqrt_add_one_div hq1 hC0
    simpa [B0, M0, K, qi] using h
  have hK0 : 0 ≤ K := by positivity
  have hqi0 : 0 ≤ qi := inv_nonneg.mpr (Nat.cast_nonneg q)
  have hqi1 : qi ≤ 1 := by
    have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have := inv_le_one_of_one_le₀ hqR
    simpa [qi] using this
  have hterm : ∀ j ∈ Finset.range (r - 1),
      (((Finset.powersetCard (2 + j)
          (Finset.univ : Finset (Fin r))).card : ℝ)
        * M0 ^ j * B0 ^ (r - (2 + j)))
      ≤ (2 : ℝ) ^ r * K ^ (r - 2) * qi ^ (r - 2) := by
    intro j hj
    have hjlt : j < r - 1 := Finset.mem_range.mp hj
    have hjle : j ≤ r - 2 := by omega
    have hpowsum : j + (r - (2 + j)) = r - 2 := by omega
    have hjp : M0 ^ j ≤ (K * qi ^ 2) ^ j :=
      pow_le_pow_left₀ hM0non hMle j
    have hbp : B0 ^ (r - (2 + j)) ≤ (K * qi) ^ (r - (2 + j)) :=
      pow_le_pow_left₀ hB0non hBle _
    rw [mul_pow] at hjp hbp
    rw [← pow_mul] at hjp
    have hprod : M0 ^ j * B0 ^ (r - (2 + j))
        ≤ K ^ j * qi ^ (2 * j) * (K ^ (r - (2 + j)) * qi ^ (r - (2 + j))) := by
      exact mul_le_mul hjp hbp (pow_nonneg hB0non _) (by positivity)
    have hcombine : K ^ j * qi ^ (2 * j)
        * (K ^ (r - (2 + j)) * qi ^ (r - (2 + j)))
        = K ^ (r - 2) * qi ^ (r - 2 + j) := by
      calc
        K ^ j * qi ^ (2 * j)
            * (K ^ (r - (2 + j)) * qi ^ (r - (2 + j)))
            = (K ^ j * K ^ (r - (2 + j)))
              * (qi ^ (2 * j) * qi ^ (r - (2 + j))) := by ring
        _ = K ^ (j + (r - (2 + j)))
              * qi ^ (2 * j + (r - (2 + j))) := by
                rw [pow_add, pow_add]
        _ = K ^ (r - 2) * qi ^ (r - 2 + j) := by
              rw [hpowsum, show 2 * j + (r - (2 + j)) = r - 2 + j by omega]
    have hqle : qi ^ (r - 2 + j) ≤ qi ^ (r - 2) :=
      pow_le_pow_of_le_one hqi0 hqi1 (by omega)
    have hmid : M0 ^ j * B0 ^ (r - (2 + j))
        ≤ K ^ (r - 2) * qi ^ (r - 2) := by
      calc
        M0 ^ j * B0 ^ (r - (2 + j))
            ≤ K ^ j * qi ^ (2 * j)
                * (K ^ (r - (2 + j)) * qi ^ (r - (2 + j))) := hprod
        _ = K ^ (r - 2) * qi ^ (r - 2 + j) := hcombine
        _ ≤ K ^ (r - 2) * qi ^ (r - 2) :=
              mul_le_mul_of_nonneg_left hqle (pow_nonneg hK0 _)
    have hcardNat : (Finset.powersetCard (2 + j)
        (Finset.univ : Finset (Fin r))).card
        ≤ ((Finset.univ : Finset (Fin r)).powerset).card := by
      apply Finset.card_le_card
      intro S hS
      rw [Finset.mem_powerset]
      exact (Finset.mem_powersetCard.mp hS).1
    have hcard : ((Finset.powersetCard (2 + j)
        (Finset.univ : Finset (Fin r))).card : ℝ) ≤ (2 : ℝ) ^ r := by
      have hc : ((Finset.powersetCard (2 + j)
          (Finset.univ : Finset (Fin r))).card : ℝ)
          ≤ (((Finset.univ : Finset (Fin r)).powerset).card : ℝ) := by
        exact_mod_cast hcardNat
      have hc2 : (((Finset.univ : Finset (Fin r)).powerset).card : ℝ)
          = (2 : ℝ) ^ r := by
        rw [Finset.card_powerset]
        simp
      simpa [hc2] using hc
    have hcard0 : (0 : ℝ) ≤ ((Finset.powersetCard (2 + j)
        (Finset.univ : Finset (Fin r))).card : ℝ) := Nat.cast_nonneg _
    have hmono : ((Finset.powersetCard (2 + j)
        (Finset.univ : Finset (Fin r))).card : ℝ)
        * (M0 ^ j * B0 ^ (r - (2 + j)))
        ≤ (2 : ℝ) ^ r * (K ^ (r - 2) * qi ^ (r - 2)) := by
      exact mul_le_mul hcard hmid (by positivity) (by positivity)
    have hleft : (((Finset.powersetCard (2 + j)
        (Finset.univ : Finset (Fin r))).card : ℝ)
        * M0 ^ j * B0 ^ (r - (2 + j)))
        = ((Finset.powersetCard (2 + j)
          (Finset.univ : Finset (Fin r))).card : ℝ)
          * (M0 ^ j * B0 ^ (r - (2 + j))) := by ring
    rw [hleft]
    simpa [mul_assoc] using hmono
  have hsum : (∑ j ∈ Finset.range (r - 1),
      (((Finset.powersetCard (2 + j)
          (Finset.univ : Finset (Fin r))).card : ℝ)
        * M0 ^ j * B0 ^ (r - (2 + j))))
      ≤ (r : ℝ) * ((2 : ℝ) ^ r * K ^ (r - 2) * qi ^ (r - 2)) := by
    calc
      (∑ j ∈ Finset.range (r - 1),
          (((Finset.powersetCard (2 + j)
              (Finset.univ : Finset (Fin r))).card : ℝ)
            * M0 ^ j * B0 ^ (r - (2 + j))))
          ≤ (Finset.range (r - 1)).card • ((2 : ℝ) ^ r * K ^ (r - 2) * qi ^ (r - 2)) :=
            Finset.sum_le_card_nsmul _ _ _ hterm
      _ = ((r - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ r * K ^ (r - 2) * qi ^ (r - 2)) := by simp
      _ ≤ (r : ℝ) * ((2 : ℝ) ^ r * K ^ (r - 2) * qi ^ (r - 2)) := by
            apply mul_le_mul_of_nonneg_right
            · exact_mod_cast Nat.sub_le r 1
            · positivity
  have hD0 : 0 ≤ D := by
    dsimp [D]
    exact Finset.sum_nonneg (fun z _ => sq_nonneg _)
  calc
    |permutedProductSumOn Z r w σ - permutedProductSumOn Z r v σ|
        ≤ D * ∑ j ∈ Finset.range (r - 1),
            (((Finset.powersetCard (2 + j)
                (Finset.univ : Finset (Fin r))).card : ℝ)
              * M0 ^ j * B0 ^ (r - (2 + j))) := by
          simpa [w, v, D, M0, B0] using hbig
    _ ≤ D * ((r : ℝ) * ((2 : ℝ) ^ r * K ^ (r - 2) * qi ^ (r - 2))) :=
          mul_le_mul_of_nonneg_left hsum hD0
    _ = ((r : ℝ) * (2 : ℝ) ^ r * (Real.sqrt C + 1) ^ (r - 2))
          * ((q : ℝ)⁻¹) ^ (r - 2) * D := by
          dsimp [K, qi]
          ring
/-- Explicit standard-template condition: every integer power of `p` has its
fixed-root set among `univ`, the exceptional three-cycle support, its
complement, or the empty set. -/
def StandardTemplatePowerRigidity {q : ℕ} (p : Equiv.Perm (Fin q)) : Prop :=
  ∀ z : ℤ, IsStandardFixedSet p
    (Finset.univ.filter (fun x : Fin q => (p ^ z) x = x))

lemma standardTemplatePowerRigidity_of_goodMatchingLaw {q : ℕ}
    {p r : Equiv.Perm (Fin q)} (hp : GoodMatchingLaw p r) :
    StandardTemplatePowerRigidity p := by
  intro z
  simpa [IsStandardFixedSet] using
    standardPower_zpow_fixedFinset_dichotomy hp z
lemma edgeGauge_zpow_of_standardTemplateFamily {m q : ℕ}
    {p : Equiv.Perm (Fin q)} {P : Fin m → Equiv.Perm (Fin q)}
    (hP : StandardTemplateFamily p P) {i j : Fin (m + 1)} (hne : i ≠ j) :
    ∃ z : ℤ, edgeGauge P i j = p ^ z := by
  classical
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨z, hz⟩ := StandardTemplateFamily_relative_zpow hP
      ⟨i.val, by omega⟩ ⟨j.val - 1, by omega⟩
    refine ⟨z, ?_⟩
    rw [edgeGauge_of_lt P i j h]
    simpa [gaugePerm] using hz
  · obtain ⟨z, hz⟩ := StandardTemplateFamily_relative_zpow hP
      ⟨j.val, by omega⟩ ⟨i.val - 1, by omega⟩
    refine ⟨-z, ?_⟩
    rw [edgeGauge_of_gt P i j h, zpow_neg]
    simpa [gaugePerm] using congrArg Inv.inv hz
lemma walkPermOn_zpow {m q : ℕ} {V : Type}
    {p : Equiv.Perm (Fin q)} {P : Fin m → Equiv.Perm (Fin q)}
    (hP : StandardTemplateFamily p P)
    (coord : V → Fin (m + 1)) (hcoord : Function.Injective coord)
    {H : SimpleGraph V} {u v : V} (w : H.Walk u v) :
    ∃ z : ℤ, walkPermOn coord P w = p ^ z := by
  classical
  induction w with
  | nil => exact ⟨0, by simp [walkPermOn]⟩
  | cons h p' ih =>
      obtain ⟨z, hz⟩ := ih
      have hne : coord _ ≠ coord _ := fun hc => h.ne (hcoord hc)
      obtain ⟨ze, hze⟩ := edgeGauge_zpow_of_standardTemplateFamily hP hne
      refine ⟨z + ze, ?_⟩
      simp only [walkPermOn] at hz ⊢
      rw [hz, hze]
      exact (zpow_add p z ze).symm

lemma rootPermOn_zpow {m q : ℕ} {V : Type}
    {p : Equiv.Perm (Fin q)} {P : Fin m → Equiv.Perm (Fin q)}
    (hP : StandardTemplateFamily p P)
    (coord : V → Fin (m + 1)) (hcoord : Function.Injective coord)
    {H : SimpleGraph V} (hH : H.IsTree) (r v : V) :
    ∃ z : ℤ, rootPermOn coord P hH r v = p ^ z :=
  walkPermOn_zpow hP coord hcoord (rootPathOn hH r v)
lemma zpow_relative_mul {q : ℕ} {p : Equiv.Perm (Fin q)}
    (a b c : ℤ) :
    ∃ z : ℤ, (p ^ a)⁻¹ * p ^ c * p ^ b = p ^ z := by
  refine ⟨-a + c + b, ?_⟩
  rw [← zpow_neg]
  rw [← zpow_add]
  rw [← zpow_add]
lemma rootSumOn_eq_permutedProductSumOn {V : Type} [Fintype V] {q : ℕ}
    (Z : Finset (Fin q))
    (σ : V → Equiv.Perm (Fin q)) (w : Fin q → ℝ) :
    (∑ z ∈ Z, ∏ v : V, w (σ v z))
      = permutedProductSumOn Z (Fintype.card V) w
          (fun i : Fin (Fintype.card V) =>
            σ ((Fintype.equivFin V).symm i)) := by
  classical
  unfold permutedProductSumOn
  apply Finset.sum_congr rfl
  intro z _
  apply Fintype.prod_equiv (Fintype.equivFin V)
  intro v
  simp
lemma zpow_mem_standardExceptional_iff {q : ℕ} (p : Equiv.Perm (Fin q))
    (z : ℤ) (x : Fin q) :
    x ∈ standardExceptional p ↔ (p ^ z) x ∈ standardExceptional p := by
  classical
  by_cases hz : 0 ≤ z
  · let k := z.toNat
    have hk : (k : ℤ) = z := Int.toNat_of_nonneg hz
    have hzk : p ^ z = p ^ k := by
      rw [← hk]
      exact zpow_natCast p k
    rw [hzk]
    exact pow_mem_standardExceptional_iff p k x
  · let k := (-z).toNat
    have hk : (k : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    have hz_eq : z = -(k : ℤ) := by omega
    have hzk : p ^ z = (p ^ k)⁻¹ := by
      rw [hz_eq, zpow_neg, zpow_natCast]
    rw [hzk]
    have hpres := pow_mem_standardExceptional_iff p k ((p ^ k)⁻¹ x)
    simpa [Equiv.symm_apply_apply] using hpres.symm
lemma rootSumOn_comparison_of_standardFixedSet
    {q : ℕ} (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {V : Type} [Fintype V] [Nonempty V]
    {p r : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p r)
    (hEdef : E = standardExceptional p)
    (σ : V → Equiv.Perm (Fin q))
    (hσpow : ∀ v : V, ∃ z : ℤ, σ v = p ^ z)
    (F : Finset (Fin q)) (hF : IsStandardFixedSet p F) :
    |(∑ z ∈ F, ∏ v : V, averageLabelMarginal μ (σ v z))
        - ∑ z ∈ F, ∏ v : V,
            groupAverageVector (averageLabelMarginal μ) E (σ v z)|
      ≤ ((Fintype.card V : ℝ) * (2 : ℝ) ^ (Fintype.card V)
          * (Real.sqrt C + 1) ^ (Fintype.card V - 2))
        * ((q : ℝ)⁻¹) ^ (Fintype.card V - 2)
        * ∑ z : Fin q,
            (averageLabelMarginal μ z
              - groupAverageVector (averageLabelMarginal μ) E z) ^ 2 := by
  classical
  subst hEdef
  let rcard : ℕ := Fintype.card V
  have hr : 1 ≤ rcard := by
    dsimp [rcard]
    exact Fintype.card_pos_iff.mpr inferInstance
  let e : V ≃ Fin rcard := Fintype.equivFin V
  let σ' : Fin rcard → Equiv.Perm (Fin q) := fun i => σ (e.symm i)
  have hσ' : ∀ t : Fin rcard, ∀ z : Fin q,
      z ∈ standardExceptional p ↔ σ' t z ∈ standardExceptional p := by
    intro t z
    rcases hσpow (e.symm t) with ⟨k, hk⟩
    dsimp [σ']
    rw [hk]
    exact zpow_mem_standardExceptional_iff p k z
  have hw := rootSumOn_eq_permutedProductSumOn F σ
    (averageLabelMarginal μ)
  have hv := rootSumOn_eq_permutedProductSumOn F σ
    (groupAverageVector (averageLabelMarginal μ) (standardExceptional p))
  rw [hw, hv]
  rcases hF with rfl | rfl | rfl | rfl
  · have h := abs_permutedProductSum_sub_le_higher_order_qpow
      (q := q) hq1 hC0 (μ := μ) hμ hm
      (standardExceptional p) hE hEc hdev (r := rcard) hr σ' hσ'
    simpa [permutedProductSumOn, permutedProductSum] using h
  · have h := abs_permutedProductSumOn_sub_le_higher_order_qpow
      (q := q) hq1 hC0 (μ := μ) hμ hm
      (standardExceptional p) hE hEc hdev (r := rcard) hr σ' hσ'
      (standardExceptional p) (Or.inl rfl)
    simpa using h
  · have h := abs_permutedProductSumOn_sub_le_higher_order_qpow
      (q := q) hq1 hC0 (μ := μ) hμ hm
      (standardExceptional p) hE hEc hdev (r := rcard) hr σ' hσ'
      (Finset.univ \ standardExceptional p) (Or.inr rfl)
    simpa [standardOrdinary] using h
  · simp [permutedProductSumOn]
    positivity
noncomputable def edgeRootPerm {m q : ℕ} {V : Type}
    (coord : V → Fin (m + 1))
    (P : Fin m → Equiv.Perm (Fin q))
    {T : SimpleGraph V} (hT : T.IsTree) (r i j : V) : Equiv.Perm (Fin q) :=
  (rootPermOn coord P hT r j)⁻¹ * edgeGauge P (coord i) (coord j)
    * rootPermOn coord P hT r i

lemma edgeRootPerm_zpow {m q : ℕ} {V : Type} {p : Equiv.Perm (Fin q)}
    {P : Fin m → Equiv.Perm (Fin q)} (hP : StandardTemplateFamily p P)
    (coord : V → Fin (m + 1)) (hcoord : Function.Injective coord)
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {i j : V} (hij : i ≠ j) :
    ∃ z : ℤ, edgeRootPerm coord P hT r i j = p ^ z := by
  classical
  obtain ⟨a, ha⟩ := rootPermOn_zpow hP coord hcoord hT r j
  obtain ⟨c, hc⟩ := rootPermOn_zpow hP coord hcoord hT r i
  have hne : coord i ≠ coord j := fun h => hij (hcoord h)
  obtain ⟨b, hb⟩ := edgeGauge_zpow_of_standardTemplateFamily hP hne
  rcases zpow_relative_mul a c b with ⟨z, hz⟩
  refine ⟨z, ?_⟩
  dsimp [edgeRootPerm]
  rw [ha, hc, hb]
  exact hz

lemma edgeRootPerm_fixed_isStandardFixedSet {m q : ℕ} {V : Type}
    {p : Equiv.Perm (Fin q)} {P : Fin m → Equiv.Perm (Fin q)}
    (hRig : StandardTemplatePowerRigidity p)
    (hP : StandardTemplateFamily p P)
    (coord : V → Fin (m + 1)) (hcoord : Function.Injective coord)
    {T : SimpleGraph V} (hT : T.IsTree) (r : V) {i j : V} (hij : i ≠ j) :
    IsStandardFixedSet p
      (Finset.univ.filter (fun z : Fin q =>
        edgeRootPerm coord P hT r i j z = z)) := by
  classical
  obtain ⟨k, hk⟩ := edgeRootPerm_zpow hP coord hcoord hT r hij
  have hset : (Finset.univ.filter (fun z : Fin q =>
      edgeRootPerm coord P hT r i j z = z))
      = Finset.univ.filter (fun z : Fin q => (p ^ k) z = z) := by
    apply Finset.filter_congr
    intro z _
    rw [hk]
  rw [hset]
  exact hRig k
noncomputable def extraEdgeRootSet {m q : ℕ} {V : Type} [Fintype V]
    (coord : V → Fin (m + 1)) (P : Fin m → Equiv.Perm (Fin q))
    {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (H : SimpleGraph V) : Finset (Fin q) := by
  classical
  exact (Finset.univ : Finset (V × V)).inf (fun e =>
    if H.Adj e.1 e.2 then
      Finset.univ.filter (fun z : Fin q =>
        edgeRootPerm coord P hT r e.1 e.2 z = z)
    else Finset.univ)

lemma extraEdgeRootSet_isStandardFixedSet {m q : ℕ} {V : Type} [Fintype V]
    {p : Equiv.Perm (Fin q)} {P : Fin m → Equiv.Perm (Fin q)}
    (hRig : StandardTemplatePowerRigidity p)
    (hP : StandardTemplateFamily p P)
    (coord : V → Fin (m + 1)) (hcoord : Function.Injective coord)
    {T : SimpleGraph V} (hT : T.IsTree) (r : V)
    (H : SimpleGraph V) :
    IsStandardFixedSet p (extraEdgeRootSet coord P hT r H) := by
  classical
  unfold extraEdgeRootSet
  apply IsStandardFixedSet.biInter
  intro e he
  by_cases ha : H.Adj e.1 e.2
  · rw [if_pos ha]
    exact edgeRootPerm_fixed_isStandardFixedSet hRig hP coord hcoord hT r ha.ne
  · rw [if_neg ha]
    exact Or.inl rfl
lemma treeBadSum_eq_restrictedRootSum {m q : ℕ} {V : Type} [Fintype V]
    (coord : V → Fin (m + 1)) (hcoord : Function.Injective coord)
    (P : Fin m → Equiv.Perm (Fin q))
    {T H : SimpleGraph V} (hT : T.IsTree) (hTH : T ≤ H) (r : V)
    (w : Fin q → ℝ) :
    treeBadSum coord P H w
      = ∑ z ∈ extraEdgeRootSet coord P hT r H,
          ∏ v : V, w (rootPermOn coord P hT r v z) := by
  classical
  let F := extraEdgeRootSet coord P hT r H
  let rootAssignment : Fin q → V → Fin q :=
    fun z v => rootPermOn coord P hT r v z
  have hzmem : ∀ z : Fin q,
      z ∈ F ↔ rowGaugeBadEventOn coord P H (rootAssignment z) := by
    intro z
    constructor
    · intro hz
      intro i j hij hadj
      have hmem0 := (Finset.mem_inf.mp hz (i, j) (Finset.mem_univ _))
      have hmem : z ∈ Finset.univ.filter (fun y : Fin q =>
          edgeRootPerm coord P hT r i j y = y) := by
        simpa [F, extraEdgeRootSet, hadj] using hmem0
      have hfix := (Finset.mem_filter.mp hmem).2
      let σi := rootPermOn coord P hT r i
      let σj := rootPermOn coord P hT r j
      have hfix' : σj.symm (edgeGauge P (coord i) (coord j) (σi z)) = z := by
        simpa [edgeRootPerm, σi, σj, Equiv.Perm.mul_apply] using hfix
      have hEq : edgeGauge P (coord i) (coord j) (σi z) = σj z := by
        have := congrArg σj hfix'
        simpa using this
      change σj z = gaugePerm P (coord i) (coord j) hij (σi z)
      rw [← hEq, edgeGauge_of_lt P (coord i) (coord j) hij]
    · intro hbad
      apply Finset.mem_inf.mpr
      intro e he
      by_cases hadj : H.Adj e.1 e.2
      · rw [if_pos hadj]
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp [edgeRootPerm, rootAssignment] at ⊢
        have hEg := rowGaugeBadEventOn_edgeGauge coord hcoord P H
          (rootAssignment z) hbad hadj.ne hadj
        have hEq : edgeGauge P (coord e.1) (coord e.2)
            (rootPermOn coord P hT r e.1 z) = rootPermOn coord P hT r e.2 z := by
          simpa [rootAssignment] using hEg.symm
        rw [hEq]
        simp
      · rw [if_neg hadj]
        exact Finset.mem_univ _
  have hmem : ∀ z : Fin q, z ∈ F → rootAssignment z ∈
      Finset.univ.filter (fun a : V → Fin q => rowGaugeBadEventOn coord P H a) := by
    intro z hz
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (hzmem z).mp hz⟩
  have hinj : Function.Injective rootAssignment := by
    intro z1 z2 h
    have := congrFun h r
    simpa [rootAssignment, rootPermOn_root coord P hT r] using this
  have hsurj : ∀ a ∈ Finset.univ.filter
      (fun a : V → Fin q => rowGaugeBadEventOn coord P H a),
      ∃ z : Fin q, z ∈ F ∧ rootAssignment z = a := by
    intro a ha
    have hbad : rowGaugeBadEventOn coord P H a := (Finset.mem_filter.mp ha).2
    have hTbad : rowGaugeBadEventOn coord P T a := by
      intro i j hij hadj
      exact hbad i j hij (hTH hadj)
    have hroot := (rowGaugeBadEventOn_iff_rootPerm coord hcoord P hT r a).mp hTbad
    refine ⟨a r, ?_, ?_⟩
    · rw [hzmem]
      have haeq : rootAssignment (a r) = a := by
        funext v
        simpa [rootAssignment] using (hroot v).symm
      simpa [haeq] using hbad
    · funext v
      simpa [rootAssignment] using (hroot v).symm
  unfold treeBadSum
  rw [← Finset.sum_filter]
  change (∑ a ∈ Finset.univ.filter (fun a : V → Fin q => rowGaugeBadEventOn coord P H a),
      ∏ v : V, w (a v))
    = ∑ z ∈ F, ∏ v : V, w (rootAssignment z v)
  symm
  apply Finset.sum_bij (fun z _ => rootAssignment z)
  · intro z hz
    exact hmem z hz
  · intro z1 _ z2 _ h
    exact hinj h
  · intro a ha
    obtain ⟨z, hzF, hza⟩ := hsurj a ha
    exact ⟨z, hzF, hza⟩
  · intro z _
    rfl
lemma componentBadProb_comparison_qpow_generalTemplate
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {p r : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p r)
    (hEdef : E = standardExceptional p)
    (P : Fin m → Equiv.Perm (Fin q))
    (hPfam : StandardTemplateFamily p P)
    {H : SimpleGraph (Fin (m + 1))}
    (c : H.ConnectedComponent) [Fintype c.supp] :
    |componentBadProb P (averageLabelMarginal μ) H c
        - componentBadProb P
          (groupAverageVector (averageLabelMarginal μ) E) H c|
      ≤ ((Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
          * (Real.sqrt C + 1) ^ (Fintype.card c.supp - 2))
        * ((q : ℝ)⁻¹) ^ (Fintype.card c.supp - 2)
        * ∑ z : Fin q,
            (averageLabelMarginal μ z
              - groupAverageVector (averageLabelMarginal μ) E z) ^ 2 := by
  classical
  haveI : Nonempty c.supp := c.connected_toSimpleGraph.nonempty
  obtain ⟨T, hTle, hTtree⟩ := c.connected_toSimpleGraph.exists_isTree_le
  let coord : c.supp → Fin (m + 1) := fun x => (x : Fin (m + 1))
  have hcoord : Function.Injective coord := Subtype.val_injective
  let root : c.supp := Classical.choice (inferInstance : Nonempty c.supp)
  let w := averageLabelMarginal μ
  let v := groupAverageVector (averageLabelMarginal μ) E
  let σ : c.supp → Equiv.Perm (Fin q) :=
    fun x => rootPermOn coord P hTtree root x
  have hσpow : ∀ x : c.supp, ∃ z : ℤ, σ x = p ^ z :=
    fun x => rootPermOn_zpow hPfam coord hcoord hTtree root x
  let F := extraEdgeRootSet coord P hTtree root c.toSimpleGraph
  have hF : IsStandardFixedSet p F :=
    extraEdgeRootSet_isStandardFixedSet
      (standardTemplatePowerRigidity_of_goodMatchingLaw hgood)
      hPfam coord hcoord hTtree root c.toSimpleGraph
  have hc1 := componentBadProb_eq_treeBadSum P w H c
  have hc2 := componentBadProb_eq_treeBadSum P v H c
  rw [hc1, hc2]
  rw [treeBadSum_eq_restrictedRootSum coord hcoord P hTtree hTle root w,
    treeBadSum_eq_restrictedRootSum coord hcoord P hTtree hTle root v]
  exact rootSumOn_comparison_of_standardFixedSet
    hq1 hC0 hμ hm E hE hEc hdev hgood hEdef σ hσpow F hF
lemma abs_componentBadProb_le_of_abs_bound_general
    {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} (c : H.ConnectedComponent)
    [Fintype c.supp] (w : Fin q → ℝ) (B : ℝ) (hB0 : 0 ≤ B)
    (hw : ∀ z : Fin q, |w z| ≤ B) :
    |componentBadProb P w H c|
      ≤ (q : ℝ) * B ^ (Fintype.card c.supp) := by
  classical
  haveI : Nonempty c.supp := c.connected_toSimpleGraph.nonempty
  obtain ⟨T, hTle, hTtree⟩ := c.connected_toSimpleGraph.exists_isTree_le
  let coord : c.supp → Fin (m + 1) := fun x => (x : Fin (m + 1))
  have hcoord : Function.Injective coord := Subtype.val_injective
  let root : c.supp := Classical.choice (inferInstance : Nonempty c.supp)
  let σ : c.supp → Equiv.Perm (Fin q) :=
    fun x => rootPermOn coord P hTtree root x
  let F := extraEdgeRootSet coord P hTtree root c.toSimpleGraph
  rw [componentBadProb_eq_treeBadSum P w H c]
  rw [treeBadSum_eq_restrictedRootSum coord hcoord P hTtree hTle root w]
  calc
    |∑ z ∈ F, ∏ v : c.supp, w (σ v z)|
        ≤ ∑ z ∈ F, |∏ v : c.supp, w (σ v z)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z ∈ F, B ^ (Fintype.card c.supp) := by
          apply Finset.sum_le_sum
          intro z _
          rw [Finset.abs_prod]
          calc
            (∏ v : c.supp, |w (σ v z)|) ≤ ∏ _v : c.supp, B := by
              gcongr with v
              exact hw _
            _ = B ^ (Fintype.card c.supp) := by simp
    _ ≤ ∑ _z : Fin q, B ^ (Fintype.card c.supp) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
          intro z _ _
          positivity
    _ = (q : ℝ) * B ^ (Fintype.card c.supp) := by
          simp [Finset.sum_const]

lemma abs_componentBadProb_average_le_general
    {μ : (Fin m → Fin q) → ℝ} (hm : 0 < m) (hq1 : 1 ≤ q)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} (c : H.ConnectedComponent) [Fintype c.supp] :
    |componentBadProb P (averageLabelMarginal μ) H c|
      ≤ (q : ℝ) * ((Real.sqrt C + 1) * (q : ℝ)⁻¹) ^
          (Fintype.card c.supp) := by
  have hB0 : 0 ≤ (Real.sqrt C + 1) * (q : ℝ)⁻¹ := by positivity
  exact abs_componentBadProb_le_of_abs_bound_general P c
    (averageLabelMarginal μ) ((Real.sqrt C + 1) * (q : ℝ)⁻¹) hB0
    (fun z => abs_averageLabelMarginal_le_sqrt_add_one_div_q hm hq1 hC0 hdev z)

lemma abs_componentBadProb_groupAverage_le_general
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} (c : H.ConnectedComponent) [Fintype c.supp] :
    |componentBadProb P
        (groupAverageVector (averageLabelMarginal μ) E) H c|
      ≤ (q : ℝ) * ((Real.sqrt C + 1) * (q : ℝ)⁻¹) ^
          (Fintype.card c.supp) := by
  have hB0 : 0 ≤ (Real.sqrt C + 1) * (q : ℝ)⁻¹ := by positivity
  exact abs_componentBadProb_le_of_abs_bound_general P c
    (groupAverageVector (averageLabelMarginal μ) E)
    ((Real.sqrt C + 1) * (q : ℝ)⁻¹) hB0
    (fun z => abs_groupAverageVector_le_sqrt_add_one_div_q hμ hm hq1 hC0 E hE hEc hdev z)
lemma graphRank_eq_vertexCard_sub_components_all {m : ℕ}
    {H : SimpleGraph (Fin (m + 1))} :
    graphRank H + Fintype.card H.ConnectedComponent = m + 1 := by
  classical
  letI : Fintype H.ConnectedComponent := SetLike.instFintype
  unfold graphRank
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hle : Fintype.card H.ConnectedComponent ≤ m + 1 := by
    letI : ∀ c : H.ConnectedComponent, Fintype c.supp :=
      fun c => Fintype.ofFinite c.supp
    calc
      Fintype.card H.ConnectedComponent = ∑ _c : H.ConnectedComponent, (1 : ℕ) := by simp
      _ ≤ ∑ c : H.ConnectedComponent, Fintype.card c.supp := by
        apply Finset.sum_le_sum
        intro c _
        haveI : Nonempty c.supp := c.connected_toSimpleGraph.nonempty
        exact Fintype.card_pos_iff.mpr inferInstance
      _ = m + 1 := sum_component_card_supp_eq (m := m) (H := H)
  omega

lemma componentBadProb_eq_one_of_card_eq_one_general {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))}
    (c : H.ConnectedComponent) [Fintype c.supp]
    (w : Fin q → ℝ) (hcard : Fintype.card c.supp = 1)
    (hwsum : (∑ z : Fin q, w z) = 1) :
    componentBadProb P w H c = 1 := by
  classical
  haveI : Nonempty c.supp := c.connected_toSimpleGraph.nonempty
  obtain ⟨T, hTle, hTtree⟩ := c.connected_toSimpleGraph.exists_isTree_le
  let coord : c.supp → Fin (m + 1) := fun x => (x : Fin (m + 1))
  have hcoord : Function.Injective coord := Subtype.val_injective
  obtain ⟨r, hr⟩ := Fintype.card_eq_one_iff.mp hcard
  let σ : c.supp → Equiv.Perm (Fin q) :=
    fun x => rootPermOn coord P hTtree r x
  let F := extraEdgeRootSet coord P hTtree r c.toSimpleGraph
  have hF : F = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro z
    dsimp [F, extraEdgeRootSet]
    rw [Finset.mem_inf]
    intro e _
    by_cases hadj : c.toSimpleGraph.Adj e.1 e.2
    · exfalso
      have heq : e.1 = e.2 := (hr e.1).trans (hr e.2).symm
      exact hadj.ne heq
    · rw [if_neg hadj]
      exact Finset.mem_univ z
  rw [componentBadProb_eq_treeBadSum P w H c]
  rw [treeBadSum_eq_restrictedRootSum coord hcoord P hTtree hTle r w]
  rw [show extraEdgeRootSet coord P hTtree r c.toSimpleGraph = Finset.univ from hF]
  calc
    (∑ z : Fin q, ∏ v : c.supp, w (σ v z))
        = ∑ z : Fin q, w z := by
          apply Finset.sum_congr rfl
          intro z _
          rw [Fintype.prod_eq_single r]
          · simp [σ, rootPermOn_root]
          · intro x hx
            exact (hx (hr x)).elim
    _ = 1 := hwsum
lemma graphRank_pos_of_edgeSet_nonempty {m : ℕ}
    {H : SimpleGraph (Fin (m + 1))} (hEdge : H.edgeSet.Nonempty) :
    1 ≤ graphRank H := by
  classical
  letI : Fintype H.ConnectedComponent := SetLike.instFintype
  letI : ∀ c : H.ConnectedComponent, Fintype c.supp :=
    fun c => Fintype.ofFinite c.supp
  have hnebot : H ≠ ⊥ := (SimpleGraph.edgeSet_nonempty).mp hEdge
  obtain ⟨u, v, huv⟩ := (SimpleGraph.ne_bot_iff_exists_adj (G := H)).mp hnebot
  let c0 : H.ConnectedComponent := H.connectedComponentMk u
  have hu0 : u ∈ c0.supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff c0 u).mpr rfl
  have hv0 : v ∈ c0.supp :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff c0 v).mpr
      (SimpleGraph.ConnectedComponent.sound huv.symm.reachable)
  have h2 : 2 ≤ Fintype.card c0.supp := by
    let x0 : c0.supp := ⟨u, hu0⟩
    let x1 : c0.supp := ⟨v, hv0⟩
    have hxne : x0 ≠ x1 := by
      intro h
      exact huv.ne (congrArg Subtype.val h)
    let f : Fin 2 → c0.supp := fun i => if i = 0 then x0 else x1
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [f, x0, x1, hxne, hxne.symm] at hij ⊢
    simpa using Fintype.card_le_of_injective f hf
  have hrankid := graphRank_eq_vertexCard_sub_components_all (m := m) (H := H)
  have hleI : Fintype.card H.ConnectedComponent ≤ m + 1 := by
    calc
      Fintype.card H.ConnectedComponent
          = ∑ _c : H.ConnectedComponent, (1 : ℕ) := by simp
      _ ≤ ∑ c : H.ConnectedComponent, Fintype.card c.supp := by
        apply Finset.sum_le_sum
        intro c _
        haveI : Nonempty c.supp := c.connected_toSimpleGraph.nonempty
        exact Fintype.card_pos_iff.mpr inferInstance
      _ = m + 1 := sum_component_card_supp_eq (m := m) (H := H)
  by_contra hlt
  have hIeq : Fintype.card H.ConnectedComponent = m + 1 := by omega
  have hsum := sum_component_card_supp_eq (m := m) (H := H)
  have hle : ∀ c ∈ (Finset.univ : Finset H.ConnectedComponent),
      (1 : ℕ) ≤ Fintype.card c.supp := by
    intro c _
    haveI : Nonempty c.supp := c.connected_toSimpleGraph.nonempty
    exact Fintype.card_pos_iff.mpr inferInstance
  have hlt2 := Finset.sum_lt_sum (s := (Finset.univ : Finset H.ConnectedComponent))
    (f := fun _c : H.ConnectedComponent => (1 : ℕ))
    (g := fun c : H.ConnectedComponent => Fintype.card c.supp)
    hle ⟨c0, Finset.mem_univ c0, by omega⟩
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hlt2
  have hlt3 : Fintype.card H.ConnectedComponent < m + 1 := by
    rw [hsum] at hlt2
    exact hlt2
  omega

lemma rowGaugeBadProb_cyclic_comparison
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {p r : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p r)
    (hEdef : E = standardExceptional p)
    (P : Fin m → Equiv.Perm (Fin q))
    (hPfam : StandardTemplateFamily p P)
    {H : SimpleGraph (Fin (m + 1))} (hEdge : H.edgeSet.Nonempty) :
    |rowGaugeBadProb P
          (constantRowLaw (m := m) (averageLabelMarginal μ)) H
        - rowGaugeBadProb P
          (constantRowLaw (m := m)
            (groupAverageVector (averageLabelMarginal μ) E)) H|
      ≤ (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
          * (Real.sqrt C + 1) ^ (m + 1 - 2))
        * ((q : ℝ)⁻¹) ^ (graphRank H - 1)
        * ∑ z : Fin q,
            (averageLabelMarginal μ z
              - groupAverageVector (averageLabelMarginal μ) E z) ^ 2 := by
  classical
  letI : Fintype H.ConnectedComponent := SetLike.instFintype
  letI : ∀ c : H.ConnectedComponent, Fintype c.supp :=
    fun c => Fintype.ofFinite c.supp
  let w : Fin q → ℝ := averageLabelMarginal μ
  let v : Fin q → ℝ := groupAverageVector w E
  let D : ℝ := ∑ z : Fin q, (w z - v z) ^ 2
  let K : ℝ := Real.sqrt C + 1
  let Q : ℝ := (q : ℝ)⁻¹
  let N : ℕ := m + 1
  let Icard : ℕ := Fintype.card H.ConnectedComponent
  let a : H.ConnectedComponent → ℝ := fun c => componentBadProb P w H c
  let b : H.ConnectedComponent → ℝ := fun c => componentBadProb P v H c
  let M : H.ConnectedComponent → ℝ := fun c =>
    (q : ℝ) * (K * Q) ^ (Fintype.card c.supp)
  let δ : H.ConnectedComponent → ℝ := fun c =>
    if Fintype.card c.supp = 1 then 0 else
      ((Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
        * K ^ (Fintype.card c.supp - 2)
        * Q ^ (Fintype.card c.supp - 2)) * D
  have hIpos : 1 ≤ Icard := by
    dsimp [Icard]
    exact Fintype.card_pos_iff.mpr
      ⟨H.connectedComponentMk ⟨0, by omega⟩⟩
  have hrankpos : 1 ≤ graphRank H := graphRank_pos_of_edgeSet_nonempty hEdge
  have hrank : graphRank H + Icard = N := by
    simpa [Icard, N] using graphRank_eq_vertexCard_sub_components_all (m := m) (H := H)
  have hsumcard : (∑ c : H.ConnectedComponent,
      Fintype.card c.supp) = N := by
    simpa [N] using (sum_component_card_supp_eq (H := H))
  have hD0 : 0 ≤ D := by
    dsimp [D]
    exact Finset.sum_nonneg (fun z _ => sq_nonneg _)
  have hK1 : 1 ≤ K := by
    dsimp [K]
    have := Real.sqrt_nonneg C
    linarith
  have hK0 : 0 ≤ K := le_trans zero_le_one hK1
  have hQ0 : 0 ≤ Q := inv_nonneg.mpr (Nat.cast_nonneg q)
  have hnon : ∀ c : H.ConnectedComponent, Nonempty c.supp :=
    fun c => c.connected_toSimpleGraph.nonempty
  let root : (c : H.ConnectedComponent) → c.supp :=
    fun c => Classical.choice (hnon c)
  have hprod := rowGaugeBadProb_constantRowLaw_eq_prod_components
    (m := m) hm P w H
  have hprod2 := rowGaugeBadProb_constantRowLaw_eq_prod_components
    (m := m) hm P v H
  rw [hprod, hprod2]
  have ha : ∀ c ∈ (Finset.univ : Finset H.ConnectedComponent),
      |a c| ≤ M c := by
    intro c _
    dsimp [a, M, K, Q]
    exact abs_componentBadProb_average_le_general hm hq1 hC0 hdev P c
  have hb : ∀ c ∈ (Finset.univ : Finset H.ConnectedComponent),
      |b c| ≤ M c := by
    intro c _
    dsimp [b, M, K, Q]
    exact abs_componentBadProb_groupAverage_le_general hμ hm hq1 hC0 E hE hEc
      hdev P c
  have hd : ∀ c ∈ (Finset.univ : Finset H.ConnectedComponent),
      |a c - b c| ≤ δ c := by
    intro c _
    by_cases h1 : Fintype.card c.supp = 1
    · have h1a : componentBadProb P w H c = 1 :=
        componentBadProb_eq_one_of_card_eq_one_general P c w h1
          (by simpa [w] using hμ.averageLabelMarginal_sum hm)
      have h1b : componentBadProb P v H c = 1 := by
        have hwsum : (∑ z : Fin q, w z) = 1 := by
          simpa [w] using hμ.averageLabelMarginal_sum hm
        have hvsum : (∑ z : Fin q, v z) = 1 := by
          dsimp [v]
          exact sum_groupAverageVector_eq_one hwsum hE hEc
        exact componentBadProb_eq_one_of_card_eq_one_general P c v h1 hvsum
      dsimp [a, b, δ]
      simp [h1, h1a, h1b]
    · dsimp [a, b, δ]
      rw [if_neg h1]
      have hcmp := componentBadProb_comparison_qpow_generalTemplate
        (μ := μ) hμ hm hq1 hC0 E hE hEc hdev hgood hEdef P hPfam c
      simpa [w, v, D, K, Q] using hcmp
  have htel := abs_prod_sub_prod_le_sum
    (Finset.univ : Finset H.ConnectedComponent) a b M δ ha hb hd
  have hterm : ∀ c ∈ (Finset.univ : Finset H.ConnectedComponent),
      δ c * (∏ j ∈ (Finset.univ : Finset H.ConnectedComponent).erase c,
        M j)
      ≤ (N : ℝ) * (2 : ℝ) ^ N * K ^ (N - 2)
          * Q ^ (graphRank H - 1) * D := by
    intro c _
    by_cases h1 : Fintype.card c.supp = 1
    · dsimp [δ]
      simp [h1]
      positivity
    · let l : ℕ := Fintype.card c.supp
      have hl2 : 2 ≤ l := by
        have hcpos : 1 ≤ l := Fintype.card_pos_iff.mpr (hnon c)
        dsimp [l]
        omega
      have hlN : l ≤ N := by
        dsimp [l, N]
        have hmem := Finset.mem_univ c
        have hle := Finset.single_le_sum
          (s := (Finset.univ : Finset H.ConnectedComponent))
          (f := fun j : H.ConnectedComponent => Fintype.card j.supp)
          (fun j _ => Nat.zero_le _) hmem
        rw [hsumcard] at hle
        simpa [N] using hle
      have hprodident := prod_erase_component_size_bound (H := H) (q := q) (C := C) c
      have hidK : (Real.sqrt C + 1) ^ (l - 2)
            * (Real.sqrt C + 1) ^ (N - l)
          = (Real.sqrt C + 1) ^ (N - 2) := by
        rw [← pow_add]
        congr 1
        omega
      have hidQ : ((q : ℝ)⁻¹) ^ (l - 2)
            * ((q : ℝ)⁻¹) ^ (N - l)
          = ((q : ℝ)⁻¹) ^ (N - 2) := by
        rw [← pow_add]
        congr 1
        omega
      have hqpow := qpow_component_exponent (q := q) (Icard := Icard)
        (r := graphRank H) (N := N) (by omega) hrankpos hIpos hrank
      have hterm_eq : δ c *
          (∏ j ∈ (Finset.univ : Finset H.ConnectedComponent).erase c,
            M j)
          = (Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
              * (Real.sqrt C + 1) ^ (m + 1 - 2)
              * ((q : ℝ)⁻¹) ^ (graphRank H - 1) * D := by
        have hKcombine : (Real.sqrt C + 1) ^ (Fintype.card c.supp - 2)
              * (Real.sqrt C + 1) ^ (m + 1 - Fintype.card c.supp)
            = (Real.sqrt C + 1) ^ (m + 1 - 2) := by
          rw [← pow_add]
          congr 1
          omega
        have hQcombine : ((q : ℝ)⁻¹) ^ (Fintype.card c.supp - 2)
              * ((q : ℝ)⁻¹) ^ (m + 1 - Fintype.card c.supp)
            = ((q : ℝ)⁻¹) ^ (m + 1 - 2) := by
          rw [← pow_add]
          congr 1
          omega
        have hqcombine : (q : ℝ) ^ (Fintype.card H.ConnectedComponent - 1)
              * ((q : ℝ)⁻¹) ^ (m + 1 - 2)
            = ((q : ℝ)⁻¹) ^ (graphRank H - 1) := by
          simpa [N, Icard] using hqpow
        dsimp [δ, K, Q]
        rw [if_neg h1, hprodident, mul_pow]
        calc
          (Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
              * (Real.sqrt C + 1) ^ (Fintype.card c.supp - 2)
              * ((q : ℝ)⁻¹) ^ (Fintype.card c.supp - 2) * D
              * ((q : ℝ) ^ (Fintype.card H.ConnectedComponent - 1)
                * ((Real.sqrt C + 1) ^ (m + 1 - Fintype.card c.supp)
                  * ((q : ℝ)⁻¹) ^ (m + 1 - Fintype.card c.supp)))
              = (Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
                * ((Real.sqrt C + 1) ^ (Fintype.card c.supp - 2)
                  * (Real.sqrt C + 1) ^ (m + 1 - Fintype.card c.supp))
                * (((q : ℝ)⁻¹) ^ (Fintype.card c.supp - 2)
                  * ((q : ℝ)⁻¹) ^ (m + 1 - Fintype.card c.supp))
                * (q : ℝ) ^ (Fintype.card H.ConnectedComponent - 1) * D := by
                  ring
          _ = (Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
                * (Real.sqrt C + 1) ^ (m + 1 - 2)
                * ((q : ℝ)⁻¹) ^ (m + 1 - 2)
                * (q : ℝ) ^ (Fintype.card H.ConnectedComponent - 1) * D := by
                  rw [hKcombine, hQcombine]
          _ = (Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
                * (Real.sqrt C + 1) ^ (m + 1 - 2) * D
                * ((q : ℝ) ^ (Fintype.card H.ConnectedComponent - 1)
                  * ((q : ℝ)⁻¹) ^ (m + 1 - 2)) := by
                  ring
          _ = (Fintype.card c.supp : ℝ) * (2 : ℝ) ^ (Fintype.card c.supp)
                * (Real.sqrt C + 1) ^ (m + 1 - 2)
                * ((q : ℝ)⁻¹) ^ (graphRank H - 1) * D := by
                  rw [hqcombine]
                  ring
      rw [hterm_eq]
      have hlR : (l : ℝ) ≤ (N : ℝ) := by exact_mod_cast hlN
      have h2R : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ N :=
        pow_le_pow_right₀ (by norm_num) hlN
      have hKpow0 : 0 ≤ K ^ (N - 2) := pow_nonneg hK0 _
      have hQpow0 : 0 ≤ Q ^ (graphRank H - 1) := pow_nonneg hQ0 _
      have hconst0 : 0 ≤ (N : ℝ) * (2 : ℝ) ^ N * K ^ (N - 2)
          * Q ^ (graphRank H - 1) * D := by positivity
      have hmul : (l : ℝ) * (2 : ℝ) ^ l ≤ (N : ℝ) * (2 : ℝ) ^ N := by
        exact mul_le_mul hlR h2R (by positivity) (by positivity)
      have h1' : (l : ℝ) * (2 : ℝ) ^ l
          * (K ^ (N - 2) * Q ^ (graphRank H - 1) * D)
          ≤ (N : ℝ) * (2 : ℝ) ^ N
          * (K ^ (N - 2) * Q ^ (graphRank H - 1) * D) := by
        exact mul_le_mul hmul le_rfl
          (by positivity) (by positivity)
      calc
        (l : ℝ) * (2 : ℝ) ^ l * K ^ (N - 2)
            * Q ^ (graphRank H - 1) * D
            = (l : ℝ) * (2 : ℝ) ^ l
                * (K ^ (N - 2) * Q ^ (graphRank H - 1) * D) := by ring
        _ ≤ (N : ℝ) * (2 : ℝ) ^ N
                * (K ^ (N - 2) * Q ^ (graphRank H - 1) * D) := h1'
        _ = (N : ℝ) * (2 : ℝ) ^ N * K ^ (N - 2)
                * Q ^ (graphRank H - 1) * D := by ring
  have hsumle := Finset.sum_le_sum hterm
  have hIle : (Icard : ℝ) ≤ (N : ℝ) := by
    have : Icard ≤ N := by omega
    exact_mod_cast this
  calc
    |(∏ c : H.ConnectedComponent, a c) - ∏ c : H.ConnectedComponent, b c|
        ≤ ∑ c ∈ (Finset.univ : Finset H.ConnectedComponent),
            δ c * (∏ j ∈ (Finset.univ : Finset H.ConnectedComponent).erase c,
              M j) := htel
    _ ≤ ∑ _c ∈ (Finset.univ : Finset H.ConnectedComponent),
            (N : ℝ) * (2 : ℝ) ^ N * K ^ (N - 2)
              * Q ^ (graphRank H - 1) * D := hsumle
    _ = (Icard : ℝ) * ((N : ℝ) * (2 : ℝ) ^ N * K ^ (N - 2)
              * Q ^ (graphRank H - 1) * D) := by simp [Icard]
    _ ≤ (N : ℝ) * ((N : ℝ) * (2 : ℝ) ^ N * K ^ (N - 2)
              * Q ^ (graphRank H - 1) * D) := by
          exact mul_le_mul_of_nonneg_right hIle
            (by positivity)
    _ = (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
          * (Real.sqrt C + 1) ^ (m + 1 - 2))
        * ((q : ℝ)⁻¹) ^ (graphRank H - 1)
        * ∑ z : Fin q,
            (averageLabelMarginal μ z
              - groupAverageVector (averageLabelMarginal μ) E z) ^ 2 := by
          dsimp [N, K, Q, D, w, v]
          ring


lemma rowGaugeBadProb_cyclic_comparison_X0
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {p r : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p r)
    (hEdef : E = standardExceptional p)
    (P : Fin m → Equiv.Perm (Fin q))
    (hPfam : StandardTemplateFamily p P)
    {H : SimpleGraph (Fin (m + 1))} (hEdge : H.edgeSet.Nonempty) :
    (m : ℝ) *
        |rowGaugeBadProb P
            (constantRowLaw (m := m) (averageLabelMarginal μ)) H
          - rowGaugeBadProb P
            (constantRowLaw (m := m)
              (groupAverageVector (averageLabelMarginal μ) E)) H|
      ≤ (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
          * (Real.sqrt C + 1) ^ (m + 1 - 2))
        * ((q : ℝ)⁻¹) ^ (graphRank H - 1)
        * paperX0 μ E := by
  classical
  have hplain := rowGaugeBadProb_cyclic_comparison
    hμ hm hq1 hC0 E hE hEc hdev hgood hEdef P hPfam hEdge
  have hD := mul_labelVectorL2Sq_average_sub_groupAverage_le_paperX0
    (μ := μ) hm E hE hEc
  have hconst0 : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
      * (Real.sqrt C + 1) ^ (m + 1 - 2))
      * ((q : ℝ)⁻¹) ^ (graphRank H - 1) := by positivity
  have hconst0' : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
      * (Real.sqrt C + 1) ^ (m + 1 - 2)) *
      ((q : ℝ)⁻¹) ^ (graphRank H - 1) := hconst0
  have hm0 : 0 ≤ (m : ℝ) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hplain hm0
  calc
    (m : ℝ) *
        |rowGaugeBadProb P
            (constantRowLaw (m := m) (averageLabelMarginal μ)) H
          - rowGaugeBadProb P
            (constantRowLaw (m := m)
              (groupAverageVector (averageLabelMarginal μ) E)) H|
        ≤ (m : ℝ) * ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m + 1 - 2))
          * ((q : ℝ)⁻¹) ^ (graphRank H - 1)
          * ∑ z : Fin q,
              (averageLabelMarginal μ z
                - groupAverageVector (averageLabelMarginal μ) E z) ^ 2) := hmul
    _ = ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m + 1 - 2))
          * ((q : ℝ)⁻¹) ^ (graphRank H - 1))
        * ((m : ℝ) * ∑ z : Fin q,
              (averageLabelMarginal μ z
                - groupAverageVector (averageLabelMarginal μ) E z) ^ 2) := by ring
    _ ≤ ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m + 1 - 2))
          * ((q : ℝ)⁻¹) ^ (graphRank H - 1)) * paperX0 μ E :=
          mul_le_mul_of_nonneg_left hD hconst0

theorem rowGaugeBadProb_cyclic_comparison_X0_sequences
    {m : ℕ} (hm : 0 < m) (qseq : ℕ → ℕ) (hq1 : ∀ n, 1 ≤ qseq n)
    (Pseq : ∀ n, Fin m → Equiv.Perm (Fin (qseq n)))
    (μseq : ∀ n, (Fin m → Fin (qseq n)) → ℝ)
    (Eseq : ∀ n, Finset (Fin (qseq n)))
    (pseq rseq : ∀ n, Equiv.Perm (Fin (qseq n)))
    (hμ : ∀ n, IsLabelLaw (μseq n))
    (hE : ∀ n, (Eseq n).Nonempty)
    (hEc : ∀ n, (Finset.univ \ Eseq n).Nonempty)
    (hdev : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ n (s : Fin m),
      coordinateMarginalDeviationSq (μseq n) s ≤ C0 * ((qseq n : ℝ) ^ 4)⁻¹)
    (hgood : ∀ n, GoodMatchingLaw (pseq n) (rseq n))
    (hEdef : ∀ n, Eseq n = standardExceptional (pseq n))
    (hPfam : ∀ n, StandardTemplateFamily (pseq n) (Pseq n))
    (H : SimpleGraph (Fin (m + 1))) (hEdge : H.edgeSet.Nonempty) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (m : ℝ) *
        |rowGaugeBadProb (Pseq n)
              (constantRowLaw (m := m) (averageLabelMarginal (μseq n))) H
          - rowGaugeBadProb (Pseq n)
              (constantRowLaw (m := m)
                (groupAverageVector (averageLabelMarginal (μseq n)) (Eseq n))) H|
        ≤ C * (((qseq n : ℝ) ^ (graphRank H - 1))⁻¹) * paperX0 (μseq n) (Eseq n) := by
  classical
  rcases hdev with ⟨C0, hC0, hdev⟩
  refine ⟨((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
      * (Real.sqrt C0 + 1) ^ (m + 1 - 2), ?_, ?_⟩
  · positivity
  · intro n
    have h := rowGaugeBadProb_cyclic_comparison_X0
      (μ := μseq n) (hμ := hμ n) hm (hq1 n) hC0 (Eseq n) (hE n) (hEc n)
      (hdev n) (hgood n) (hEdef n) (Pseq n) (hPfam n) (H := H) hEdge
    simpa [inv_pow] using h
/-- The diagonal-comparison target in the actual standard-template regime. -/
def StandardTemplateDiagonalComparisonTarget : Prop :=
  ∀ {m : ℕ} (hm : 0 < m) (qseq : ℕ → ℕ) (hq1 : ∀ n, 1 ≤ qseq n)
    (Pseq : ∀ n, Fin m → Equiv.Perm (Fin (qseq n)))
    (μseq : ∀ n, (Fin m → Fin (qseq n)) → ℝ)
    (Eseq : ∀ n, Finset (Fin (qseq n)))
    (pseq rseq : ∀ n, Equiv.Perm (Fin (qseq n))),
    (∀ n, IsLabelLaw (μseq n)) →
    (∀ n, (Eseq n).Nonempty) →
    (∀ n, (Finset.univ \ Eseq n).Nonempty) →
    (∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ n (s : Fin m),
      coordinateMarginalDeviationSq (μseq n) s ≤ C0 * ((qseq n : ℝ) ^ 4)⁻¹) →
    (∀ n, GoodMatchingLaw (pseq n) (rseq n)) →
    (∀ n, Eseq n = standardExceptional (pseq n)) →
    (∀ n, StandardTemplateFamily (pseq n) (Pseq n)) →
    ∀ H : SimpleGraph (Fin (m + 1)), H.edgeSet.Nonempty →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
        (m : ℝ) *
          |rowGaugeBadProb (Pseq n)
                (constantRowLaw (m := m) (averageLabelMarginal (μseq n))) H
            - rowGaugeBadProb (Pseq n)
                (constantRowLaw (m := m)
                  (groupAverageVector (averageLabelMarginal (μseq n)) (Eseq n))) H|
          ≤ C * (((qseq n : ℝ) ^ (graphRank H - 1))⁻¹) * paperX0 (μseq n) (Eseq n)

theorem standardTemplateDiagonalComparisonTarget_holds :
    StandardTemplateDiagonalComparisonTarget :=
  rowGaugeBadProb_cyclic_comparison_X0_sequences
lemma labelLawL1_constantRowLaw_le_two_mul_nonconstantRowMass
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m) :
    labelLawL1 μ (constantRowLaw (m := m) (averageLabelMarginal μ))
      ≤ 2 * nonconstantRowMass μ := by
  classical
  let w : Fin q → ℝ := averageLabelMarginal μ
  let P : (Fin m → Fin q) → Prop := LabelRowIsConstant
  have hνzero : ∀ x, ¬ P x → constantRowLaw (m := m) w x = 0 := by
    intro x hx
    unfold constantRowLaw
    apply Finset.sum_eq_zero
    intro a _
    have hnot : ¬ (∀ s : Fin m, x s = a) := by
      intro h
      exact hx ⟨a, h⟩
    simp [hnot]
  have hνconst : ∀ x (hx : P x),
      constantRowLaw (m := m) w x = w (Classical.choose hx) := by
    intro x hx
    let a := Classical.choose hx
    have ha : ∀ s : Fin m, x s = a := Classical.choose_spec hx
    unfold constantRowLaw
    rw [Finset.sum_eq_single a]
    · rw [if_pos ha]
    · intro b _ hb
      have hnot : ¬ (∀ s : Fin m, x s = b) := by
        intro h
        have h0 : x ⟨0, hm⟩ = a := ha _
        exact hb ((h ⟨0, hm⟩).symm.trans h0)
      simp [hnot]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hμle : ∀ x (hx : P x), μ x ≤ w (Classical.choose hx) := by
    intro x hx
    let a := Classical.choose hx
    have ha : ∀ s : Fin m, x s = a := Classical.choose_spec hx
    have hsingle : ∀ s : Fin m, μ x ≤ labelMarginal μ s a := by
      intro s
      unfold labelMarginal
      have hnonneg : ∀ y ∈ (Finset.univ : Finset (Fin m → Fin q)),
          0 ≤ (if y s = a then μ y else 0) := by
        intro y _
        by_cases hys : y s = a <;> simp [hys, hμ.1 y]
      have hsum := Finset.single_le_sum (s := (Finset.univ : Finset (Fin m → Fin q)))
        hnonneg (Finset.mem_univ x)
      have hxterm : (if x s = a then μ x else 0) = μ x := by simp [ha s]
      rw [← hxterm]
      exact hsum
    have hsumle : (m : ℝ) * μ x ≤ ∑ s : Fin m, labelMarginal μ s a := by
      calc
        (m : ℝ) * μ x = ∑ _s : Fin m, μ x := by simp
        _ ≤ ∑ s : Fin m, labelMarginal μ s a := Finset.sum_le_sum (fun s _ => hsingle s)
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
    calc
      μ x = (m : ℝ)⁻¹ * ((m : ℝ) * μ x) := by field_simp
      _ ≤ (m : ℝ)⁻¹ * ∑ s : Fin m, labelMarginal μ s a :=
            mul_le_mul_of_nonneg_left hsumle (inv_nonneg.mpr hmpos.le)
      _ = w a := by dsimp [w, averageLabelMarginal]
  have habs : ∀ x, |μ x - constantRowLaw (m := m) w x|
      = (if P x then constantRowLaw (m := m) w x - μ x else μ x) := by
    intro x
    by_cases hx : P x
    · have hle := hμle x hx
      have heq := hνconst x hx
      simp only [hx, if_true]
      rw [heq]
      have hle' : μ x ≤ w (Classical.choose hx) := hle
      rw [abs_of_nonpos (sub_nonpos.mpr hle')]
      ring
    · have hz := hνzero x hx
      simp [hx, hz, abs_of_nonneg (hμ.1 x)]
  have hsumNu : (∑ x : Fin m → Fin q,
      if P x then constantRowLaw (m := m) w x else 0) = 1 := by
    calc
      (∑ x : Fin m → Fin q, if P x then constantRowLaw (m := m) w x else 0)
          = ∑ x : Fin m → Fin q, constantRowLaw (m := m) w x := by
            apply Finset.sum_congr rfl
            intro x _
            by_cases hx : P x
            · simp [hx]
            · simp [hx, hνzero x hx]
      _ = 1 := by
            rw [sum_constantRowLaw]
            simpa [w] using hμ.averageLabelMarginal_sum hm
  have hsumMuConst : (∑ x : Fin m → Fin q, if P x then μ x else 0)
      = constantRowMass μ := by
    unfold constantRowMass; rfl
  have hsumMuNonconst : (∑ x : Fin m → Fin q, if ¬ P x then μ x else 0)
      = nonconstantRowMass μ := by
    unfold nonconstantRowMass
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : P x <;> simp [P, hx]
  calc
    labelLawL1 μ (constantRowLaw (m := m) (averageLabelMarginal μ))
        = ∑ x : Fin m → Fin q, |μ x - constantRowLaw (m := m) w x| := by
            rfl
    _ = ∑ x : Fin m → Fin q,
          (if P x then constantRowLaw (m := m) w x - μ x else μ x) :=
            Finset.sum_congr rfl (fun x _ => habs x)
    _ = (∑ x : Fin m → Fin q, if P x then constantRowLaw (m := m) w x else 0)
          - (∑ x : Fin m → Fin q, if P x then μ x else 0)
          + (∑ x : Fin m → Fin q, if ¬ P x then μ x else 0) := by
          have hfun : (fun x : Fin m → Fin q =>
              (if P x then constantRowLaw (m := m) w x - μ x else μ x))
              = fun x : Fin m → Fin q =>
                (if P x then constantRowLaw (m := m) w x else 0)
                  - (if P x then μ x else 0)
                  + (if ¬ P x then μ x else 0) := by
            funext x
            by_cases hx : P x <;> simp [hx]
          rw [hfun]
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = 2 * nonconstantRowMass μ := by
          rw [hsumNu, hsumMuConst, hsumMuNonconst]
          have htot := hμ.constantRowMass_add_nonconstantRowMass
          rw [← htot]
          ring
  exact le_rfl

lemma abs_eventProb_sub_le_sum_abs_wordWeight_sub {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ ν : γ → ℝ) {k : ℕ} (P : (Fin k → γ) → Prop) [DecidablePred P] :
    |eventProb μ P - eventProb ν P|
      ≤ ∑ c : Fin k → γ, |wordWeight μ c - wordWeight ν c| := by
  classical
  unfold eventProb
  calc
    |(∑ c : Fin k → γ, if P c then wordWeight μ c else 0)
        - (∑ c : Fin k → γ, if P c then wordWeight ν c else 0)|
        = |∑ c : Fin k → γ,
            ((if P c then wordWeight μ c else 0)
              - (if P c then wordWeight ν c else 0))| := by
            rw [Finset.sum_sub_distrib]
    _ ≤ ∑ c : Fin k → γ,
        |(if P c then wordWeight μ c else 0)
          - (if P c then wordWeight ν c else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : Fin k → γ, |wordWeight μ c - wordWeight ν c| := by
        apply Finset.sum_le_sum
        intro c _
        by_cases hc : P c <;> simp [hc, abs_sub_comm]

lemma abs_rowGaugeBadProb_sub_le_sum_abs_wordWeight_sub {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q)) (H : SimpleGraph (Fin (m + 1)))
    (μ ν : (Fin m → Fin q) → ℝ) :
    |rowGaugeBadProb P μ H - rowGaugeBadProb P ν H|
      ≤ ∑ c : Fin (m + 1) → (Fin m → Fin q),
          |wordWeight μ c - wordWeight ν c| := by
  classical
  unfold rowGaugeBadProb
  exact abs_eventProb_sub_le_sum_abs_wordWeight_sub μ ν (rowGaugeBadEvent P H)
lemma abs_rowGaugeBadProb_sub_le_of_wordWeight_sum_le {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q)) (H : SimpleGraph (Fin (m + 1)))
    (μ ν : (Fin m → Fin q) → ℝ) {C : ℝ}
    (hW : (∑ c : Fin (m + 1) → (Fin m → Fin q),
      |wordWeight μ c - wordWeight ν c|) ≤ C) :
    |rowGaugeBadProb P μ H - rowGaugeBadProb P ν H| ≤ C :=
  (abs_rowGaugeBadProb_sub_le_sum_abs_wordWeight_sub P H μ ν).trans hW
lemma abs_prod_sub_prod_le_sum_max {ι : Type*} [DecidableEq ι] (s : Finset ι) (a b : ι → ℝ)
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (hb0 : ∀ i ∈ s, 0 ≤ b i) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i|
      ≤ ∑ i ∈ s, |a i - b i| * ∏ j ∈ s.erase i, max (a j) (b j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      have ha_s : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
      have hb_s : ∀ i ∈ s, 0 ≤ b i := fun i hi => hb0 i (Finset.mem_insert_of_mem hi)
      have hax : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
      have hbx : 0 ≤ b x := hb0 x (Finset.mem_insert_self x s)
      have hA0 : 0 ≤ ∏ i ∈ s, a i := Finset.prod_nonneg ha_s
      have hB0 : 0 ≤ ∏ i ∈ s, b i := Finset.prod_nonneg hb_s
      have hA_le : (∏ i ∈ s, a i) ≤ ∏ i ∈ s, max (a i) (b i) := by
        exact Finset.prod_le_prod₀ ha_s (fun i hi => le_max_left _ _)
      have hsum0 : 0 ≤ ∑ i ∈ s, |a i - b i| * ∏ j ∈ s.erase i, max (a j) (b j) := by
        apply Finset.sum_nonneg
        intro i hi
        exact mul_nonneg (abs_nonneg _)
          (Finset.prod_nonneg (fun j hj => le_max_of_le_left (ha_s j (Finset.mem_of_mem_erase hj))))
      have ih' := ih ha_s hb_s
      calc
        |∏ i ∈ insert x s, a i - ∏ i ∈ insert x s, b i|
            = |a x * (∏ i ∈ s, a i) - b x * (∏ i ∈ s, b i)| := by
                rw [Finset.prod_insert hx, Finset.prod_insert hx]
        _ = |(a x - b x) * (∏ i ∈ s, a i)
              + b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))| := by ring_nf
        _ ≤ |(a x - b x) * (∏ i ∈ s, a i)|
              + |b x * ((∏ i ∈ s, a i) - (∏ i ∈ s, b i))| := abs_add_le _ _
        _ = |a x - b x| * |∏ i ∈ s, a i|
              + |b x| * |(∏ i ∈ s, a i) - (∏ i ∈ s, b i)| := by
                rw [abs_mul, abs_mul]
        _ ≤ |a x - b x| * ∏ i ∈ s, max (a i) (b i)
              + b x * (∑ i ∈ s, |a i - b i| * ∏ j ∈ s.erase i, max (a j) (b j)) := by
                rw [abs_of_nonneg hA0, abs_of_nonneg hbx]
                exact add_le_add
                  (mul_le_mul_of_nonneg_left hA_le (abs_nonneg _))
                  (mul_le_mul_of_nonneg_left ih' hbx)
        _ ≤ |a x - b x| * ∏ i ∈ s, max (a i) (b i)
              + max (a x) (b x) * (∑ i ∈ s, |a i - b i| * ∏ j ∈ s.erase i, max (a j) (b j)) := by
                exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_right _ _) hsum0)
        _ = ∑ i ∈ insert x s, |a i - b i| * ∏ j ∈ (insert x s).erase i, max (a j) (b j) := by
                rw [Finset.sum_insert hx]
                have hsum : (∑ i ∈ s, |a i - b i|
                    * ∏ j ∈ (insert x s).erase i, max (a j) (b j))
                    = max (a x) (b x) *
                      ∑ i ∈ s, |a i - b i| * ∏ j ∈ s.erase i, max (a j) (b j) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro i hi
                  have hxi : x ∉ s.erase i := fun h => hx (Finset.mem_of_mem_erase h)
                  have hix : i ≠ x := fun h => hx (h ▸ hi)
                  have herase : (insert x s).erase i = insert x (s.erase i) := by
                    ext y
                    by_cases hy : y = x
                    · subst hy; simp [Finset.mem_erase, hix.symm]
                    · by_cases hyi : y = i
                      · subst hyi; simp [Finset.mem_erase, hix.symm, hy]
                      · simp [Finset.mem_erase, hy, hyi]
                  rw [herase, Finset.prod_insert hxi]
                  ring
                rw [hsum]
                rw [Finset.erase_insert hx]
                try ring
lemma sum_prod_univ_eq_pow {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    (h : γ → ℝ) :
    (∑ c : ι → γ, ∏ i : ι, h (c i))
      = (∑ a : γ, h a) ^ (Fintype.card ι) := by
  classical
  have hh := Finset.sum_prod_piFinset
    (s := (Finset.univ : Finset γ)) (g := fun (_ : ι) (a : γ) => h a)
  rw [Fintype.piFinset_univ] at hh
  simpa [Finset.prod_const] using hh
lemma sum_fiber_prod_eq_pow {k : ℕ} (i : Fin k) {γ : Type*} [Fintype γ] [DecidableEq γ]
    (h : γ → ℝ) (a : γ) :
    (∑ c ∈ (Finset.univ.filter (fun c : Fin k → γ => c i = a)),
        ∏ j ∈ (Finset.univ.erase i), h (c j))
      = (∑ x : γ, h x) ^ (k - 1) := by
  classical
  let rest := {j : Fin k // j ≠ i}
  let fill : (rest → γ) → Fin k → γ := fun g t =>
    if ht : t = i then a else g ⟨t, ht⟩
  let e : (rest → γ) ≃ {c : Fin k → γ // c i = a} :=
    { toFun := fun g => ⟨fill g, by simp [fill]⟩
      invFun := fun c => fun r => c.1 r.1
      left_inv := by
        intro g
        funext r
        simp [fill, r.property]
      right_inv := by
        intro c
        apply Subtype.ext
        funext t
        by_cases ht : t = i
        · subst ht; simp [fill, c.property]
        · simp [fill, ht] }
  have hsub : (∑ c ∈ (Finset.univ.filter (fun c : Fin k → γ => c i = a)),
        ∏ j ∈ (Finset.univ.erase i), h (c j))
      = ∑ c : {c : Fin k → γ // c i = a},
          ∏ j ∈ (Finset.univ.erase i), h (c.1 j) := by
    rw [Finset.sum_subtype]
    intro c
    simp
  rw [hsub]
  have heq : (∑ c : {c : Fin k → γ // c i = a},
        ∏ j ∈ (Finset.univ.erase i), h (c.1 j))
      = ∑ g : rest → γ, ∏ j ∈ (Finset.univ.erase i), h (fill g j) := by
    have := Fintype.sum_equiv e (fun g => ∏ j ∈ (Finset.univ.erase i), h (fill g j))
      (fun c => ∏ j ∈ (Finset.univ.erase i), h (c.1 j)) (by intro g; rfl)
    exact this.symm
  rw [heq]
  have hprod : ∀ g : rest → γ, (∏ j ∈ (Finset.univ.erase i), h (fill g j))
      = ∏ r : rest, h (g r) := by
    intro g
    symm
    apply Finset.prod_bij (fun r _ => r.val)
    · intro r _
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact r.property
    · intro r1 _ r2 _ hr
      exact Subtype.ext hr
    · intro t ht
      exact ⟨⟨t, (Finset.mem_erase.mp ht).1⟩, Finset.mem_univ _, rfl⟩
    · intro r _
      simp [fill, r.property]
  simp_rw [hprod]
  rw [sum_prod_univ_eq_pow]
  simp [rest, Fintype.card_subtype_compl]
lemma sum_abs_wordWeight_sub_le_card_mul_labelLawL1 {k : ℕ} (hk : 0 < k)
    {γ : Type*} [Fintype γ] [DecidableEq γ] {μ ν : γ → ℝ}
    (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : (∑ a : γ, μ a) = 1)
    (hν0 : ∀ a, 0 ≤ ν a) (hν1 : (∑ a : γ, ν a) = 1) :
    (∑ c : Fin k → γ, |wordWeight μ c - wordWeight ν c|)
      ≤ (k : ℝ) * (2 : ℝ) ^ (k - 1) * ∑ a : γ, |μ a - ν a| := by
  classical
  let L : ℝ := ∑ a : γ, |μ a - ν a|
  let M : γ → ℝ := fun a => max (μ a) (ν a)
  have hMnonneg : ∀ a, 0 ≤ M a := fun a => le_max_of_le_left (hμ0 a)
  have hMsum_nonneg : 0 ≤ ∑ a : γ, M a := Finset.sum_nonneg (fun a _ => hMnonneg a)
  have hMle : (∑ a : γ, M a) ≤ 2 := by
    have hterm : ∀ a : γ, M a ≤ μ a + ν a := by
      intro a
      exact max_le (by linarith [hν0 a]) (by linarith [hμ0 a])
    calc
      (∑ a : γ, M a) ≤ ∑ a : γ, (μ a + ν a) :=
        Finset.sum_le_sum (fun a _ => hterm a)
      _ = (∑ a : γ, μ a) + ∑ a : γ, ν a := by rw [Finset.sum_add_distrib]
      _ = 2 := by rw [hμ1, hν1]; norm_num
  have hMpow : (∑ a : γ, M a) ^ (k - 1) ≤ (2 : ℝ) ^ (k - 1) :=
    pow_le_pow_left₀ hMsum_nonneg hMle _
  have hpoint : ∀ c : Fin k → γ,
      |wordWeight μ c - wordWeight ν c|
        ≤ ∑ i : Fin k, |μ (c i) - ν (c i)|
            * ∏ j ∈ (Finset.univ.erase i), M (c j) := by
    intro c
    have h := abs_prod_sub_prod_le_sum_max
      (s := (Finset.univ : Finset (Fin k)))
      (a := fun i => μ (c i)) (b := fun i => ν (c i))
      (fun i _ => hμ0 (c i)) (fun i _ => hν0 (c i))
    simpa [wordWeight, M] using h
  have hinner : ∀ i : Fin k,
      (∑ c : Fin k → γ, |μ (c i) - ν (c i)|
          * ∏ j ∈ (Finset.univ.erase i), M (c j))
        ≤ (2 : ℝ) ^ (k - 1) * L := by
    intro i
    calc
      (∑ c : Fin k → γ, |μ (c i) - ν (c i)|
          * ∏ j ∈ (Finset.univ.erase i), M (c j))
          = ∑ a : γ, ∑ c ∈ (Finset.univ.filter (fun c : Fin k → γ => c i = a)),
              |μ (c i) - ν (c i)|
                * ∏ j ∈ (Finset.univ.erase i), M (c j) := by
              rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin k → γ))
                (fun c => c i) (fun c => |μ (c i) - ν (c i)|
                  * ∏ j ∈ (Finset.univ.erase i), M (c j))]
      _ = ∑ a : γ, |μ a - ν a| * (∑ x : γ, M x) ^ (k - 1) := by
            apply Finset.sum_congr rfl
            intro a _
            have hf := sum_fiber_prod_eq_pow (k := k) i M a
            have hconst : ∀ c ∈ (Finset.univ.filter
                (fun c : Fin k → γ => c i = a)),
                |μ (c i) - ν (c i)| = |μ a - ν a| := by
              intro c hc
              have hci := (Finset.mem_filter.mp hc).2
              rw [hci]
            calc
              (∑ c ∈ (Finset.univ.filter (fun c : Fin k → γ => c i = a)),
                  |μ (c i) - ν (c i)|
                    * ∏ j ∈ (Finset.univ.erase i), M (c j))
                  = ∑ c ∈ (Finset.univ.filter (fun c : Fin k → γ => c i = a)),
                      |μ a - ν a| * ∏ j ∈ (Finset.univ.erase i), M (c j) := by
                    apply Finset.sum_congr rfl
                    intro c hc
                    rw [hconst c hc]
              _ = |μ a - ν a| * (∑ c ∈ (Finset.univ.filter
                    (fun c : Fin k → γ => c i = a)),
                    ∏ j ∈ (Finset.univ.erase i), M (c j)) := by
                    rw [Finset.mul_sum]
              _ = |μ a - ν a| * (∑ x : γ, M x) ^ (k - 1) := by
                    rw [hf]
      _ ≤ ∑ a : γ, |μ a - ν a| * (2 : ℝ) ^ (k - 1) := by
            apply Finset.sum_le_sum
            intro a _
            exact mul_le_mul_of_nonneg_left hMpow (abs_nonneg _)
      _ = (2 : ℝ) ^ (k - 1) * L := by
            dsimp [L]
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            ring
  calc
    (∑ c : Fin k → γ, |wordWeight μ c - wordWeight ν c|)
        ≤ ∑ c : Fin k → γ, ∑ i : Fin k, |μ (c i) - ν (c i)|
            * ∏ j ∈ (Finset.univ.erase i), M (c j) :=
          Finset.sum_le_sum (fun c _ => hpoint c)
    _ = ∑ i : Fin k, ∑ c : Fin k → γ, |μ (c i) - ν (c i)|
            * ∏ j ∈ (Finset.univ.erase i), M (c j) := by rw [Finset.sum_comm]
    _ ≤ ∑ _i : Fin k, (2 : ℝ) ^ (k - 1) * L :=
          Finset.sum_le_sum (fun i _ => hinner i)
    _ = (k : ℝ) * (2 : ℝ) ^ (k - 1) * ∑ a : γ, |μ a - ν a| := by
          simp [L, Finset.sum_const, nsmul_eq_mul]
          ring
lemma abs_rowGaugeBadProb_sub_constantRowLaw_le {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q)) (H : SimpleGraph (Fin (m + 1)))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m) :
    |rowGaugeBadProb P μ H
        - rowGaugeBadProb P (constantRowLaw (m := m) (averageLabelMarginal μ)) H|
      ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) * nonconstantRowMass μ := by
  classical
  let ν : (Fin m → Fin q) → ℝ := constantRowLaw (m := m) (averageLabelMarginal μ)
  have hν0 : ∀ y : Fin m → Fin q, 0 ≤ ν y :=
    fun y => constantRowLaw_nonneg (fun a => hμ.averageLabelMarginal_nonneg a) y
  have hν1 : (∑ y : Fin m → Fin q, ν y) = 1 := by
    dsimp [ν]
    rw [sum_constantRowLaw]
    exact hμ.averageLabelMarginal_sum hm
  have hW := sum_abs_wordWeight_sub_le_card_mul_labelLawL1 (k := m + 1)
    (by omega) hμ.1 hμ.2 hν0 hν1
  have hL1 := labelLawL1_constantRowLaw_le_two_mul_nonconstantRowMass hμ hm
  have hnonnegR : 0 ≤ nonconstantRowMass μ := hμ.nonconstantRowMass_nonneg
  have hWle : (∑ c : Fin (m + 1) → (Fin m → Fin q),
      |wordWeight μ c - wordWeight ν c|)
      ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) * nonconstantRowMass μ := by
    calc
      (∑ c : Fin (m + 1) → (Fin m → Fin q),
          |wordWeight μ c - wordWeight ν c|)
          ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1 - 1)
              * labelLawL1 μ ν := hW
      _ ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1 - 1)
              * (2 * nonconstantRowMass μ) := by
            exact mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) * nonconstantRowMass μ := by
            rw [show m + 1 - 1 = m by omega, pow_succ]
            ring
  have hbridge := abs_rowGaugeBadProb_sub_le_of_wordWeight_sum_le P H μ ν hWle
  simpa [ν] using hbridge
lemma abs_rowGaugeDensity_sub_constantRowLaw_le {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m) :
    |rowGaugeDensity P μ
        - rowGaugeDensity P (constantRowLaw (m := m) (averageLabelMarginal μ))|
      ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) * nonconstantRowMass μ := by
  classical
  let ν : (Fin m → Fin q) → ℝ := constantRowLaw (m := m) (averageLabelMarginal μ)
  have hν0 : ∀ y : Fin m → Fin q, 0 ≤ ν y :=
    fun y => constantRowLaw_nonneg (fun a => hμ.averageLabelMarginal_nonneg a) y
  have hν1 : (∑ y : Fin m → Fin q, ν y) = 1 := by
    dsimp [ν]
    rw [sum_constantRowLaw]
    exact hμ.averageLabelMarginal_sum hm
  have hW := sum_abs_wordWeight_sub_le_card_mul_labelLawL1 (k := m + 1)
    (by omega) hμ.1 hμ.2 hν0 hν1
  have hL1 := labelLawL1_constantRowLaw_le_two_mul_nonconstantRowMass hμ hm
  have hnonnegR : 0 ≤ nonconstantRowMass μ := hμ.nonconstantRowMass_nonneg
  have hWle : (∑ c : Fin (m + 1) → (Fin m → Fin q),
      |wordWeight μ c - wordWeight ν c|)
      ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) * nonconstantRowMass μ := by
    calc
      (∑ c : Fin (m + 1) → (Fin m → Fin q),
          |wordWeight μ c - wordWeight ν c|)
          ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1 - 1)
              * labelLawL1 μ ν := hW
      _ ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1 - 1)
              * (2 * nonconstantRowMass μ) := by
            exact mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ = ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) * nonconstantRowMass μ := by
            rw [show m + 1 - 1 = m by omega, pow_succ]
            ring
  have hbridge : |rowGaugeDensity P μ - rowGaugeDensity P ν|
      ≤ ∑ c : Fin (m + 1) → (Fin m → Fin q),
          |wordWeight μ c - wordWeight ν c| := by
    unfold rowGaugeDensity eventProb
    exact abs_eventProb_sub_le_sum_abs_wordWeight_sub μ ν (rowGaugeGood P)
  exact hbridge.trans hWle
attribute [local instance] Classical.propDecidable

lemma rowGaugeDensity_eq_sum_mul_condProb {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q)) (μ : (Fin m → Fin q) → ℝ)
    (i : Fin (m + 1)) :
    rowGaugeDensity P μ
      = ∑ a : Fin m → Fin q, μ a * condProb μ (rowGaugeGood P) i a := by
  classical
  unfold rowGaugeDensity
  exact eventProb_eq_sum_mul_condProb (rowGaugeGood P) i


lemma condProb_nonneg_le_one {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    {μ : γ → ℝ} (hμ0 : ∀ a, 0 ≤ μ a) (hμ1 : (∑ a : γ, μ a) = 1)
    (P : (Fin k → γ) → Prop) [DecidablePred P] (i : Fin k) (a : γ) :
    0 ≤ condProb μ P i a ∧ condProb μ P i a ≤ 1 := by
  classical
  unfold condProb
  by_cases ha : μ a = 0
  · simp [ha]
  · simp only [ha, if_false]
    refine ⟨condWeight_nonneg hμ0 P i a, ?_⟩
    unfold condWeight
    calc
      (∑ c ∈ (Finset.univ.filter (fun c : Fin k → γ => c i = a)),
          (∏ j ∈ Finset.univ.erase i, μ (c j)) * (if P c then (1 : ℝ) else 0))
          ≤ ∑ c ∈ (Finset.univ.filter (fun c : Fin k → γ => c i = a)),
              ∏ j ∈ Finset.univ.erase i, μ (c j) := by
            apply Finset.sum_le_sum
            intro c _
            have hprod0 : 0 ≤ ∏ j ∈ Finset.univ.erase i, μ (c j) :=
              Finset.prod_nonneg (fun j _ => hμ0 _)
            by_cases hc : P c <;> simp [hc, hprod0]
      _ = (∑ x : γ, μ x) ^ (k - 1) := sum_fiber_prod_eq_pow i μ a
      _ = 1 := by rw [hμ1]; simp

theorem windowRigidity_apply_labelMarginal3_unconditional
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n))
    (hqbound : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ qseq n)
    (m : ℕ) (μseq : (n : ℕ) → (Fin m → Fin (qseq n)) → ℝ)
    (hμ : ∀ n, IsUniformLabelLaw (qseq n) (μseq n))
    (s t u : Fin m)
    (hF : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowFunctional (fourTuple
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)) - 3| < ε)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowT (fourTuple
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)
        (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c))| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∃ p r : Equiv.Perm (Fin (qseq n)),
        GoodMatchingLaw p r ∧
          l1Dist (fun a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c)
            (paperMatchingArray p r) < ε := by
  classical
  have hqpos : ∀ n, 0 < qseq n := by
    intro n
    rcases hqodd n with ⟨k, hk⟩
    omega
  let Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ :=
    fun n a b c => (qseq n : ℝ) * labelMarginal3 (μseq n) s t u a b c
  have hC : ∀ n, IsCoupling (Cseq n) := by
    intro n
    exact (hμ n).countingTriple_isCoupling (hqpos n) s t u
  exact windowRigidity_of_windowFunctional windowRigidityStatement_holds qseq hqodd hqbound Cseq hC hF hT

theorem windowRigidity_apply_labelMarginal3_positions_seq_unconditional
    (qseq : ℕ → ℕ) (hqodd : ∀ n, Odd (qseq n))
    (hqbound : ∀ B : ℕ, ∃ N : ℕ, ∀ n ≥ N, B ≤ qseq n)
    (m : ℕ) (μseq : (n : ℕ) → (Fin m → Fin (qseq n)) → ℝ)
    (hμ : ∀ n, IsUniformLabelLaw (qseq n) (μseq n))
    (sseq tseq useq : ∀ n : ℕ, Fin m)
    (hF : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowFunctional (fourTuple
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)) - 3| < ε)
    (hT : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      |windowT (fourTuple
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)
        (fun a b c => (qseq n : ℝ) *
          labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c))| < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∃ p r : Equiv.Perm (Fin (qseq n)),
        GoodMatchingLaw p r ∧
          l1Dist (fun a b c => (qseq n : ℝ) *
            labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c)
            (paperMatchingArray p r) < ε := by
  classical
  have hqpos : ∀ n, 0 < qseq n := by
    intro n
    rcases hqodd n with ⟨k, hk⟩
    omega
  let Cseq : (n : ℕ) → Fin (qseq n) → Fin (qseq n) → Fin (qseq n) → ℝ :=
    fun n a b c => (qseq n : ℝ) *
      labelMarginal3 (μseq n) (sseq n) (tseq n) (useq n) a b c
  have hC : ∀ n, IsCoupling (Cseq n) := by
    intro n
    exact (hμ n).countingTriple_isCoupling (hqpos n) (sseq n) (tseq n) (useq n)
  exact windowRigidity_of_windowFunctional windowRigidityStatement_holds qseq hqodd hqbound Cseq hC hF hT
/-- The paper's standard template chain: successive label maps differ by
multiplication by `p` or `p⁻¹`. -/
def StandardTemplateChain {m q : ℕ} (p : Equiv.Perm (Fin q))
    (P : Fin m → Equiv.Perm (Fin q)) : Prop :=
  (∀ s : Fin m, s.val = 0 → P s = 1) ∧
  ∀ s t : Fin m, s.val + 1 = t.val →
    P t = p * P s ∨ P t = p⁻¹ * P s

lemma standardTemplateFamily_of_standardTemplateChain {m q : ℕ} (hm : 0 < m)
    {p : Equiv.Perm (Fin q)} {P : Fin m → Equiv.Perm (Fin q)}
    (hgood : GoodMatchingLaw p (p⁻¹)) (hchain : StandardTemplateChain p P) :
    StandardTemplateFamily p P := by
  classical
  have hp6 : p ^ 6 = 1 := GoodMatchingLaw_pow_six hgood
  have hp5 : p⁻¹ = p ^ 5 := by
    have hmul : p * p ^ 5 = 1 := by
      have h' : p ^ (5 + 1) = 1 := by simpa using hp6
      simpa [pow_succ'] using h'
    exact inv_eq_of_mul_eq_one_right hmul
  have hmain : ∀ n : ℕ, ∀ hn : n < m,
      ∃ e : ℕ, P ⟨n, hn⟩ = p ^ e := by
    intro n
    induction n with
    | zero =>
        intro hn
        refine ⟨0, ?_⟩
        simpa using hchain.1 ⟨0, hn⟩ rfl
    | succ n ih =>
        intro hn
        have hn' : n < m := Nat.lt_of_succ_lt hn
        rcases ih hn' with ⟨e, he⟩
        have hstep := hchain.2 ⟨n, hn'⟩ ⟨n + 1, hn⟩ rfl
        rcases hstep with h | h
        · refine ⟨e + 1, ?_⟩
          rw [h, he, pow_succ']
        · refine ⟨e + 5, ?_⟩
          rw [h, he, hp5]
          rw [← pow_add]
          congr 1
          omega
  choose e he using fun s : Fin m => hmain s.val s.isLt
  exact ⟨e, fun s => he s⟩
lemma goodMatchingLaw_pinv_ne_self {q : ℕ} {p r : Equiv.Perm (Fin q)}
    (hp : GoodMatchingLaw p r) (x : Fin q) : p⁻¹ x ≠ x := by
  intro h
  have h2 : p (p⁻¹ x) = p x := congrArg p h
  have h3 : p (p⁻¹ x) = x := by simp
  rw [h3] at h2
  exact (goodMatchingLaw_p_ne_self hp x) h2.symm
lemma bad_triangle_impossible_standardTemplateChain {m q : ℕ} (hm : 0 < m)
    {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p (p⁻¹))
    {P : Fin m → Equiv.Perm (Fin q)}
    (hchain : StandardTemplateChain p P) {i j k : Fin (m + 1)}
    (hij : i.val < j.val) (hjk : j.val < k.val)
    (a : Fin (m + 1) → Fin q) :
    ¬ (a j = ((P ⟨i.val, by omega⟩)⁻¹ * P ⟨j.val - 1, by omega⟩) (a i)
      ∧ a k = ((P ⟨i.val, by omega⟩)⁻¹ * P ⟨k.val - 1, by omega⟩) (a i)
      ∧ a k = ((P ⟨j.val, by omega⟩)⁻¹ * P ⟨k.val - 1, by omega⟩) (a j)) := by
  classical
  intro hbad
  have hi : i.val < m := by omega
  have hj : j.val < m := by omega
  have hjm : j.val - 1 < m := by omega
  have hkm : k.val - 1 < m := by omega
  let Pi : Equiv.Perm (Fin q) := P ⟨i.val, hi⟩
  let B : Equiv.Perm (Fin q) := P ⟨j.val - 1, hjm⟩
  let J : Equiv.Perm (Fin q) := P ⟨j.val, hj⟩
  let C : Equiv.Perm (Fin q) := P ⟨k.val - 1, hkm⟩
  have hfam := standardTemplateFamily_of_standardTemplateChain hm hgood hchain
  rcases hfam with ⟨e, he⟩
  have hcomm : ∀ s t : Fin m, P s * P t = P t * P s := by
    intro s t
    rw [he s, he t, ← pow_add, ← pow_add]
    simp [Nat.add_comm]
  let y : Fin q := Pi⁻¹ (a i)
  have hay : Pi y = a i := by simp [y]
  have h1 : a j = B y := by
    calc
      a j = (Pi⁻¹ * B) (a i) := hbad.1
      _ = Pi⁻¹ (B (Pi y)) := by rw [← hay]; rfl
      _ = Pi⁻¹ (Pi (B y)) := by
            have hc := congrArg (fun f : Equiv.Perm (Fin q) => f y)
              (hcomm (⟨j.val - 1, hjm⟩ : Fin m) ⟨i.val, hi⟩)
            have hca : B (Pi y) = Pi (B y) := by
              simpa [Pi, B, Equiv.Perm.mul_apply] using hc
            rw [hca]
      _ = B y := by simp
  have h2 : a k = C y := by
    calc
      a k = (Pi⁻¹ * C) (a i) := hbad.2.1
      _ = Pi⁻¹ (C (Pi y)) := by rw [← hay]; rfl
      _ = Pi⁻¹ (Pi (C y)) := by
            have hc := congrArg (fun f : Equiv.Perm (Fin q) => f y)
              (hcomm (⟨k.val - 1, hkm⟩ : Fin m) ⟨i.val, hi⟩)
            have hca : C (Pi y) = Pi (C y) := by
              simpa [Pi, C, Equiv.Perm.mul_apply] using hc
            rw [hca]
      _ = C y := by simp
  have h3 : C y = J⁻¹ (C (B y)) := by
    rw [← h2, hbad.2.2, h1]
    simp [Equiv.Perm.mul_apply, J, C]
  have hcommJinvC : J⁻¹ * C = C * J⁻¹ := by
    have hc : J * C = C * J := by
      have := hcomm (⟨j.val, hj⟩ : Fin m) ⟨k.val - 1, hkm⟩
      simpa [J, C] using this
    calc
      J⁻¹ * C = J⁻¹ * (C * J) * J⁻¹ := by group
      _ = J⁻¹ * (J * C) * J⁻¹ := by rw [hc]
      _ = C * J⁻¹ := by group
  have h3' : C y = C (J⁻¹ (B y)) := by
    calc
      C y = J⁻¹ (C (B y)) := h3
      _ = (J⁻¹ * C) (B y) := by rw [Equiv.Perm.mul_apply]
      _ = (C * J⁻¹) (B y) := by rw [hcommJinvC]
      _ = C (J⁻¹ (B y)) := by rw [Equiv.Perm.mul_apply]
  have hy : y = J⁻¹ (B y) := C.injective h3'
  have hJy : J y = B y := by
    have := congrArg J hy
    simpa using this
  have hrel := hchain.2 (s := ⟨j.val - 1, hjm⟩) (t := ⟨j.val, hj⟩) (by simp; omega)
  rcases hrel with hJp | hJpinv
  · have hpfix : p (B y) = B y := by
      have := congrArg (fun f : Equiv.Perm (Fin q) => f y) hJp
      simpa [Equiv.Perm.mul_apply, J, B, hJy] using this.symm
    exact (goodMatchingLaw_p_ne_self hgood (B y)) hpfix
  · have hpfix : p⁻¹ (B y) = B y := by
      have := congrArg (fun f : Equiv.Perm (Fin q) => f y) hJpinv
      simpa [Equiv.Perm.mul_apply, J, B, hJy] using this.symm
    exact (goodMatchingLaw_pinv_ne_self hgood (B y)) hpfix
lemma rowGaugeBadProb_constantRowLaw_cliqueOn_three_eq_zero {m q : ℕ}
    (hm : 0 < m) {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p (p⁻¹))
    {P : Fin m → Equiv.Perm (Fin q)} (hchain : StandardTemplateChain p P)
    {i j k : Fin (m + 1)} (hij : i.val < j.val) (hjk : j.val < k.val)
    (w : Fin q → ℝ) :
    rowGaugeBadProb P (constantRowLaw (m := m) w)
      (cliqueOn ({i, j, k} : Finset (Fin (m + 1)))) = 0 := by
  classical
  let H : SimpleGraph (Fin (m + 1)) :=
    cliqueOn ({i, j, k} : Finset (Fin (m + 1)))
  have hijne : i ≠ j := Fin.ne_of_lt hij
  have hjkne : j ≠ k := Fin.ne_of_lt hjk
  have hikne : i ≠ k := Fin.ne_of_lt (lt_trans hij hjk)
  have hadj_ij : H.Adj i j := by
    simp [H, cliqueOn_adj, hijne]
  have hadj_ik : H.Adj i k := by
    simp [H, cliqueOn_adj, hikne]
  have hadj_jk : H.Adj j k := by
    simp [H, cliqueOn_adj, hjkne]
  rw [rowGaugeBadProb_constantRowLaw hm P w H]
  apply Finset.sum_eq_zero
  intro a _
  by_cases hb : rowGaugeBadEvent P H
      (fun t : Fin (m + 1) => fun _ : Fin m => a t)
  · exfalso
    refine bad_triangle_impossible_standardTemplateChain hm hgood hchain hij hjk a ?_
    refine ⟨?_, ?_, ?_⟩
    · have h := hb i j hij hadj_ij
      simpa using h
    · have h := hb i k (lt_trans hij hjk) hadj_ik
      simpa using h
    · have h := hb j k hjk hadj_jk
      simpa using h
  · simp [hb]
noncomputable def lawEventProbGeneric {k : ℕ} {γ : Type*} [Fintype γ]
    (μ : (Fin k → γ) → ℝ)
    (P : (Fin k → γ) → Prop) [DecidablePred P] : ℝ :=
  ∑ c : Fin k → γ, if P c then μ c else 0
theorem inclusion_exclusion_law_generic {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]
    (μ : (Fin k → γ) → ℝ) (R : PairRelations k γ) :
    lawEventProbGeneric μ (GoodWord R)
      = ∑ T ∈ (allEdges k).powerset,
          (-1 : ℝ) ^ T.card * lawEventProbGeneric μ (BadAll R T) := by
  classical
  let E : Finset (Sym2 (Fin k)) := allEdges k
  let b : (Fin k → γ) → Sym2 (Fin k) → ℝ :=
    fun c e => if symBad R c e then (1 : ℝ) else 0
  have hind : ∀ c : Fin k → γ,
      (if GoodWord R c then (1 : ℝ) else 0)
        = ∏ e ∈ E, (1 - b c e) := by
    intro c
    by_cases hg : GoodWord R c
    · rw [if_pos hg]
      symm
      apply Finset.prod_eq_one
      intro e he
      have hnot := (goodWord_iff_no_symBad R c).mp hg e he
      simp [b, hnot]
    · rw [if_neg hg]
      have hnotall : ¬ ∀ e ∈ E, ¬ symBad R c e := by
        intro h
        exact hg ((goodWord_iff_no_symBad R c).mpr h)
      push_neg at hnotall
      obtain ⟨e, he, hbad⟩ := hnotall
      exact (Finset.prod_eq_zero he (by simp [b, hbad])).symm
  have hsum : lawEventProbGeneric μ (GoodWord R)
      = ∑ c : Fin k → γ, μ c *
          ∑ T ∈ E.powerset, (-1 : ℝ) ^ T.card * ∏ e ∈ T, b c e := by
    unfold lawEventProbGeneric
    apply Finset.sum_congr rfl
    intro c _
    calc
      (if GoodWord R c then μ c else 0)
          = μ c * (if GoodWord R c then (1 : ℝ) else 0) := by
            by_cases hg : GoodWord R c <;> simp [hg]
      _ = μ c * ∏ e ∈ E, (1 - b c e) := by rw [hind c]
      _ = μ c * ∑ T ∈ E.powerset,
            (-1 : ℝ) ^ T.card * ∏ e ∈ T, b c e := by
            rw [prod_one_sub_eq_sum_powerset]
  rw [hsum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  unfold lawEventProbGeneric
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hT : BadAll R T c
  · have hT' : ∀ e ∈ T, symBad R c e := hT
    have hprod : (∏ e ∈ T, b c e) = 1 :=
      Finset.prod_eq_one (fun e he => by
        have hs : symBad R c e := hT' e he
        simp [b, hs])
    rw [hprod, if_pos hT]
    ring
  · have hneg : ∃ e ∈ T, ¬ symBad R c e := by
      by_contra h
      apply hT
      intro e he
      by_contra hs
      exact h ⟨e, he, hs⟩
    obtain ⟨e, he, hbad⟩ := hneg
    have hb0 : b c e = 0 := by
      dsimp [b]
      rw [if_neg hbad]
    have hprod : (∏ e ∈ T, b c e) = 0 :=
      Finset.prod_eq_zero he hb0
    rw [hprod, if_neg hT]
    simp
theorem rowGaugeDensity_eq_sum_rowGaugeBadProb {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q)) (μ : (Fin m → Fin q) → ℝ) :
    rowGaugeDensity P μ
      = ∑ T ∈ (allEdges (m + 1)).powerset,
          (-1 : ℝ) ^ T.card *
            rowGaugeBadProb P μ
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) := by
  classical
  let R : PairRelations (m + 1) (Fin m → Fin q) := rowGaugePairRelations P
  have hGW : ∀ C, GoodWord R C ↔ rowGaugeGood P C := by
    intro C
    constructor
    · intro h i j hij
      have hmem := h i j hij
      rw [mem_rowGaugePairRelations_iff P i j hij] at hmem
      exact hmem
    · intro h i j hij
      rw [mem_rowGaugePairRelations_iff P i j hij]
      exact h i j hij
  calc
    rowGaugeDensity P μ = eventProb μ (GoodWord R) := by
      unfold rowGaugeDensity
      apply eventProb_congr
      intro C
      exact (hGW C).symm
    _ = ∑ T ∈ (allEdges (m + 1)).powerset,
          (-1 : ℝ) ^ T.card * eventProb μ (BadAll R T) :=
      inclusion_exclusion μ R
    _ = ∑ T ∈ (allEdges (m + 1)).powerset,
          (-1 : ℝ) ^ T.card *
            rowGaugeBadProb P μ
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) := by
      apply Finset.sum_congr rfl
      intro T hT
      have hTsub : T ⊆ allEdges (m + 1) := Finset.mem_powerset.mp hT
      rw [eventProb_BadAll_eq_pGraph (μ := μ) (R := R) hTsub]
      rw [rowGaugeBadProb_eq_pGraph]
noncomputable def rowGaugeTriangleBadSum {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q)) (μ : (Fin m → Fin q) → ℝ) : ℝ :=
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ∑ k : Fin (m + 1),
    if i.val < j.val ∧ j.val < k.val then
      rowGaugeBadProb P μ (cliqueOn ({i, j, k} : Finset (Fin (m + 1))))
    else 0

lemma rowGaugeTriangleBadSum_constantRowLaw_eq_zero {m q : ℕ}
    (hm : 0 < m) {p : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p (p⁻¹))
    {P : Fin m → Equiv.Perm (Fin q)} (hchain : StandardTemplateChain p P)
    (w : Fin q → ℝ) :
    rowGaugeTriangleBadSum P (constantRowLaw (m := m) w) = 0 := by
  classical
  unfold rowGaugeTriangleBadSum
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  apply Finset.sum_eq_zero
  intro k _
  by_cases hijk : i.val < j.val ∧ j.val < k.val
  · rw [if_pos hijk]
    exact rowGaugeBadProb_constantRowLaw_cliqueOn_three_eq_zero hm hgood hchain
      hijk.1 hijk.2 w
  · rw [if_neg hijk]

lemma m_mul_abs_sum_rowGaugeBadProb_rank_ge_two_le {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {p r : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p r)
    (hEdef : E = standardExceptional p)
    (P : Fin m → Equiv.Perm (Fin q))
    (hPfam : StandardTemplateFamily p P) :
    let F : Finset (Finset (Sym2 (Fin (m + 1)))) :=
      (allEdges (m + 1)).powerset.filter
        (fun T => 2 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))))
    (m : ℝ) *
      |∑ T ∈ F,
        (rowGaugeBadProb P
              (constantRowLaw (m := m) (averageLabelMarginal μ))
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) -
          rowGaugeBadProb P
              (constantRowLaw (m := m)
                (groupAverageVector (averageLabelMarginal μ) E))
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))))|
      ≤ ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m + 1 - 2)))
          * (∑ T ∈ F,
              ((q : ℝ)⁻¹) ^
                (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1))
          * paperX0 μ E := by
  classical
  let F : Finset (Finset (Sym2 (Fin (m + 1)))) :=
    (allEdges (m + 1)).powerset.filter
      (fun T => 2 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))))
  let A : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
    * (Real.sqrt C + 1) ^ (m + 1 - 2)
  let term : Finset (Sym2 (Fin (m + 1))) → ℝ := fun T =>
    rowGaugeBadProb P
        (constantRowLaw (m := m) (averageLabelMarginal μ))
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) -
      rowGaugeBadProb P
        (constantRowLaw (m := m)
          (groupAverageVector (averageLabelMarginal μ) E))
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1)))))
  have hmnonneg : (0 : ℝ) ≤ m := by positivity
  calc
    (m : ℝ) * |∑ T ∈ F, term T|
        ≤ (m : ℝ) * ∑ T ∈ F, |term T| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hmnonneg
    _ = ∑ T ∈ F, (m : ℝ) * |term T| := by rw [Finset.mul_sum]
    _ ≤ ∑ T ∈ F, A *
          ((q : ℝ)⁻¹) ^
            (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1)
          * paperX0 μ E := by
        apply Finset.sum_le_sum
        intro T hT
        have hTpow : T ∈ (allEdges (m + 1)).powerset :=
          (Finset.mem_filter.mp hT).1
        have hrank : 2 ≤ graphRank
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) :=
          (Finset.mem_filter.mp hT).2
        have hEdge : (SimpleGraph.fromEdgeSet
            (T : Set (Sym2 (Fin (m + 1))))).edgeSet.Nonempty := by
          by_contra h
          have hempty : (SimpleGraph.fromEdgeSet
              (T : Set (Sym2 (Fin (m + 1))))).edgeSet = ∅ :=
            Set.not_nonempty_iff_eq_empty.mp h
          have h0 : (SimpleGraph.fromEdgeSet
              (T : Set (Sym2 (Fin (m + 1))))).edgeSet.ncard = 0 := by
            simp [hempty]
          have hle := graphRank_le_edgeSet_ncard
            (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1)))))
          omega
        have hX := rowGaugeBadProb_cyclic_comparison_X0
          (μ := μ) hμ hm hq1 hC0 E hE hEc hdev hgood hEdef P hPfam hEdge
        simpa [A, term] using hX
    _ = A * (∑ T ∈ F,
          ((q : ℝ)⁻¹) ^
            (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1))
          * paperX0 μ E := by
        rw [Finset.mul_sum, Finset.sum_mul]
lemma m_mul_abs_sum_rowGaugeBadProb_rank_ge_two_le_pow {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {p r : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p r)
    (hEdef : E = standardExceptional p)
    (P : Fin m → Equiv.Perm (Fin q))
    (hPfam : StandardTemplateFamily p P) :
    let F : Finset (Finset (Sym2 (Fin (m + 1)))) :=
      (allEdges (m + 1)).powerset.filter
        (fun T => 2 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))))
    (m : ℝ) *
      |∑ T ∈ F,
        (rowGaugeBadProb P
              (constantRowLaw (m := m) (averageLabelMarginal μ))
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) -
          rowGaugeBadProb P
              (constantRowLaw (m := m)
                (groupAverageVector (averageLabelMarginal μ) E))
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))))|
      ≤ ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m + 1 - 2)))
          * ((2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹)
          * paperX0 μ E := by
  classical
  let F : Finset (Finset (Sym2 (Fin (m + 1)))) :=
    (allEdges (m + 1)).powerset.filter
      (fun T => 2 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))))
  have hbase := m_mul_abs_sum_rowGaugeBadProb_rank_ge_two_le
    hμ hm hq1 hC0 E hE hEc hdev hgood hEdef P hPfam
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqinv0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
  have hqinv1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hqR
  have hpow : (∑ T ∈ F,
      ((q : ℝ)⁻¹) ^
        (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1))
      ≤ (F.card : ℝ) * (q : ℝ)⁻¹ := by
    calc
      (∑ T ∈ F, ((q : ℝ)⁻¹) ^
          (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1))
          ≤ ∑ T ∈ F, (q : ℝ)⁻¹ := by
            apply Finset.sum_le_sum
            intro T hT
            have hrank : 2 ≤ graphRank
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) :=
              (Finset.mem_filter.mp hT).2
            have hpow_le : ((q : ℝ)⁻¹) ^
                (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1)
                ≤ (q : ℝ)⁻¹ := by
              let n := graphRank
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1
              change ((q : ℝ)⁻¹) ^ n ≤ (q : ℝ)⁻¹
              have hn1 : 1 ≤ n := by dsimp [n]; omega
              obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
              rw [hd, pow_succ]
              have hpow1 : ((q : ℝ)⁻¹) ^ d ≤ 1 :=
                pow_le_one₀ hqinv0 hqinv1
              calc
                ((q : ℝ)⁻¹) ^ d * (q : ℝ)⁻¹
                    ≤ 1 * (q : ℝ)⁻¹ :=
                  mul_le_mul_of_nonneg_right hpow1 hqinv0
                _ = (q : ℝ)⁻¹ := one_mul _
            exact hpow_le
      _ = (F.card : ℝ) * (q : ℝ)⁻¹ := by simp
  have hcard : (F.card : ℝ) ≤ (2 : ℝ) ^ (allEdges (m + 1)).card := by
    have hc : F.card ≤ (2 : ℕ) ^ (allEdges (m + 1)).card := by
      calc
        F.card ≤ ((allEdges (m + 1)).powerset).card := Finset.card_filter_le _ _
        _ = (2 : ℕ) ^ (allEdges (m + 1)).card := by rw [Finset.card_powerset]
    exact_mod_cast hc
  have hpow2 : (∑ T ∈ F,
      ((q : ℝ)⁻¹) ^
        (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1))
      ≤ (2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹ := by
    calc
      (∑ T ∈ F, ((q : ℝ)⁻¹) ^
          (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1))
          ≤ (F.card : ℝ) * (q : ℝ)⁻¹ := hpow
      _ ≤ ((2 : ℝ) ^ (allEdges (m + 1)).card) * (q : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hcard hqinv0
  have hA0 : 0 ≤ (((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
      * (Real.sqrt C + 1) ^ (m + 1 - 2)) := by positivity
  have hX0 : 0 ≤ paperX0 μ E := paperX0_nonneg μ E
  calc
    (m : ℝ) * |∑ T ∈ F, _| ≤ _ := hbase
    _ ≤ ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
          * (Real.sqrt C + 1) ^ (m + 1 - 2)))
        * ((2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹)
        * paperX0 μ E := by
      gcongr
lemma m_mul_sum_abs_rowGaugeBadProb_rank_ge_two_le_pow {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {p r : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p r)
    (hEdef : E = standardExceptional p)
    (P : Fin m → Equiv.Perm (Fin q))
    (hPfam : StandardTemplateFamily p P) :
    let F : Finset (Finset (Sym2 (Fin (m + 1)))) :=
      (allEdges (m + 1)).powerset.filter
        (fun T => 2 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))))
    (m : ℝ) *
      (∑ T ∈ F,
        |rowGaugeBadProb P
              (constantRowLaw (m := m) (averageLabelMarginal μ))
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) -
          rowGaugeBadProb P
              (constantRowLaw (m := m)
                (groupAverageVector (averageLabelMarginal μ) E))
              (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1)))))|)
      ≤ ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m + 1 - 2)))
          * ((2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹)
          * paperX0 μ E := by
  classical
  let F : Finset (Finset (Sym2 (Fin (m + 1)))) :=
    (allEdges (m + 1)).powerset.filter
      (fun T => 2 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))))
  let A : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
    * (Real.sqrt C + 1) ^ (m + 1 - 2)
  let term : Finset (Sym2 (Fin (m + 1))) → ℝ := fun T =>
    rowGaugeBadProb P
        (constantRowLaw (m := m) (averageLabelMarginal μ))
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) -
      rowGaugeBadProb P
        (constantRowLaw (m := m)
          (groupAverageVector (averageLabelMarginal μ) E))
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1)))))
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hqinv0 : 0 ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
  have hqinv1 : (q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hqR
  have hsumterm : (∑ T ∈ F, (m : ℝ) * |term T|)
      ≤ ∑ T ∈ F, A *
          ((q : ℝ)⁻¹) ^
            (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1)
          * paperX0 μ E := by
    apply Finset.sum_le_sum
    intro T hT
    have hrank : 2 ≤ graphRank
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) :=
      (Finset.mem_filter.mp hT).2
    have hEdge : (SimpleGraph.fromEdgeSet
        (T : Set (Sym2 (Fin (m + 1))))).edgeSet.Nonempty := by
      by_contra h
      have hempty : (SimpleGraph.fromEdgeSet
          (T : Set (Sym2 (Fin (m + 1))))).edgeSet = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp h
      have h0 : (SimpleGraph.fromEdgeSet
          (T : Set (Sym2 (Fin (m + 1))))).edgeSet.ncard = 0 := by
        simp [hempty]
      have hle := graphRank_le_edgeSet_ncard
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1)))))
      omega
    have hX := rowGaugeBadProb_cyclic_comparison_X0
      (μ := μ) hμ hm hq1 hC0 E hE hEc hdev hgood hEdef P hPfam hEdge
    simpa [A, term] using hX
  have hpow : (∑ T ∈ F,
      ((q : ℝ)⁻¹) ^
        (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1))
      ≤ (2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹ := by
    have hrankpow : ∀ T ∈ F,
        ((q : ℝ)⁻¹) ^
          (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1)
          ≤ (q : ℝ)⁻¹ := by
      intro T hT
      have hrank : 2 ≤ graphRank
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) :=
        (Finset.mem_filter.mp hT).2
      let n := graphRank
        (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1
      change ((q : ℝ)⁻¹) ^ n ≤ (q : ℝ)⁻¹
      have hn1 : 1 ≤ n := by dsimp [n]; omega
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hd, pow_succ]
      have hpow1 : ((q : ℝ)⁻¹) ^ d ≤ 1 := pow_le_one₀ hqinv0 hqinv1
      calc
        ((q : ℝ)⁻¹) ^ d * (q : ℝ)⁻¹
            ≤ 1 * (q : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hpow1 hqinv0
        _ = (q : ℝ)⁻¹ := one_mul _
    calc
      (∑ T ∈ F, ((q : ℝ)⁻¹) ^
          (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1))
          ≤ ∑ T ∈ F, (q : ℝ)⁻¹ := Finset.sum_le_sum hrankpow
      _ = (F.card : ℝ) * (q : ℝ)⁻¹ := by simp
      _ ≤ ((2 : ℝ) ^ (allEdges (m + 1)).card) * (q : ℝ)⁻¹ := by
        have hc : F.card ≤ (2 : ℕ) ^ (allEdges (m + 1)).card := by
          calc
            F.card ≤ ((allEdges (m + 1)).powerset).card := Finset.card_filter_le _ _
            _ = (2 : ℕ) ^ (allEdges (m + 1)).card := by rw [Finset.card_powerset]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hqinv0
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hX0 : 0 ≤ paperX0 μ E := paperX0_nonneg μ E
  calc
    (m : ℝ) * ∑ T ∈ F, |term T|
        = ∑ T ∈ F, (m : ℝ) * |term T| := by rw [Finset.mul_sum]
    _ ≤ ∑ T ∈ F, A *
          ((q : ℝ)⁻¹) ^
            (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1)
          * paperX0 μ E := hsumterm
    _ = A * (∑ T ∈ F,
          ((q : ℝ)⁻¹) ^
            (graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) - 1))
          * paperX0 μ E := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ A * ((2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹)
          * paperX0 μ E := by
        gcongr
lemma m_mul_abs_rowGaugeDensity_constantRowLaw_sub_le_rank_split {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {p r : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p r)
    (hEdef : E = standardExceptional p)
    (P : Fin m → Equiv.Perm (Fin q))
    (hPfam : StandardTemplateFamily p P) :
    let w := averageLabelMarginal μ
    let v := groupAverageVector w E
    let big : Finset (Sym2 (Fin (m + 1))) → Prop :=
      fun T => 2 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1)))))
    let G : Finset (Finset (Sym2 (Fin (m + 1)))) :=
      (allEdges (m + 1)).powerset.filter (fun T => ¬ big T)
    (m : ℝ) *
      |rowGaugeDensity P (constantRowLaw (m := m) w)
        - rowGaugeDensity P (constantRowLaw (m := m) v)|
      ≤ ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m + 1 - 2)))
          * ((2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹)
          * paperX0 μ E
        + (m : ℝ) * ∑ T ∈ G,
            |rowGaugeBadProb P (constantRowLaw (m := m) w)
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) -
              rowGaugeBadProb P (constantRowLaw (m := m) v)
                (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1)))))| := by
  classical
  let w := averageLabelMarginal μ
  let v := groupAverageVector w E
  let s : Finset (Finset (Sym2 (Fin (m + 1)))) :=
    (allEdges (m + 1)).powerset
  let H : Finset (Sym2 (Fin (m + 1))) → SimpleGraph (Fin (m + 1)) :=
    fun T => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
  let big : Finset (Sym2 (Fin (m + 1))) → Prop :=
    fun T => 2 ≤ graphRank (H T)
  let F : Finset (Finset (Sym2 (Fin (m + 1)))) := s.filter big
  let G : Finset (Finset (Sym2 (Fin (m + 1)))) := s.filter (fun T => ¬ big T)
  let Δ : Finset (Sym2 (Fin (m + 1))) → ℝ := fun T =>
    rowGaugeBadProb P (constantRowLaw (m := m) w) (H T) -
      rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)
  have hdensity : rowGaugeDensity P (constantRowLaw (m := m) w)
        - rowGaugeDensity P (constantRowLaw (m := m) v)
      = ∑ T ∈ s, (-1 : ℝ) ^ T.card * Δ T := by
    rw [rowGaugeDensity_eq_sum_rowGaugeBadProb P (constantRowLaw (m := m) w),
      rowGaugeDensity_eq_sum_rowGaugeBadProb P (constantRowLaw (m := m) v)]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro T _
    ring
  have hsplit : (∑ T ∈ s, (-1 : ℝ) ^ T.card * Δ T)
      = (∑ T ∈ F, (-1 : ℝ) ^ T.card * Δ T)
        + (∑ T ∈ G, (-1 : ℝ) ^ T.card * Δ T) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not s big (fun T => (-1 : ℝ) ^ T.card * Δ T)
  have hbound_abs : ∀ Z : Finset (Finset (Sym2 (Fin (m + 1)))),
      |∑ T ∈ Z, (-1 : ℝ) ^ T.card * Δ T| ≤ ∑ T ∈ Z, |Δ T| := by
    intro Z
    calc
      |∑ T ∈ Z, (-1 : ℝ) ^ T.card * Δ T|
          ≤ ∑ T ∈ Z, |(-1 : ℝ) ^ T.card * Δ T| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ T ∈ Z, |Δ T| := by
        apply Finset.sum_congr rfl
        intro T _
        rw [abs_mul]
        have hsign : |(-1 : ℝ) ^ T.card| = 1 := by
          rw [abs_pow]
          norm_num
        rw [hsign, one_mul]
  have hbig := m_mul_sum_abs_rowGaugeBadProb_rank_ge_two_le_pow
    hμ hm hq1 hC0 E hE hEc hdev hgood hEdef P hPfam
  have hmnonneg : (0 : ℝ) ≤ m := by positivity
  calc
    (m : ℝ) *
      |rowGaugeDensity P (constantRowLaw (m := m) w)
        - rowGaugeDensity P (constantRowLaw (m := m) v)|
        = (m : ℝ) * |(∑ T ∈ F, (-1 : ℝ) ^ T.card * Δ T)
            + (∑ T ∈ G, (-1 : ℝ) ^ T.card * Δ T)| := by
          rw [hdensity, hsplit]
    _ ≤ (m : ℝ) * (|∑ T ∈ F, (-1 : ℝ) ^ T.card * Δ T|
            + |∑ T ∈ G, (-1 : ℝ) ^ T.card * Δ T|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) hmnonneg
    _ = (m : ℝ) * |∑ T ∈ F, (-1 : ℝ) ^ T.card * Δ T|
          + (m : ℝ) * |∑ T ∈ G, (-1 : ℝ) ^ T.card * Δ T| := by ring
    _ ≤ (m : ℝ) * ∑ T ∈ F, |Δ T|
          + (m : ℝ) * ∑ T ∈ G, |Δ T| := by
          gcongr <;> exact hbound_abs _
    _ ≤ _ := by
          have hbig' : (m : ℝ) * ∑ T ∈ F, |Δ T| ≤ _ := hbig
          gcongr
lemma isAcyclic_of_ncard_edgeSet_le_two {k : ℕ} (G : SimpleGraph (Fin k))
    (hG : G.edgeSet.ncard ≤ 2) : G.IsAcyclic := by
  intro v p hp
  have htrail : p.length ≤ G.edgeSet.ncard := hp.isTrail.length_le_ncard_edgeSet
  have h3 : 3 ≤ G.edgeSet.ncard := le_trans hp.three_le_length htrail
  omega
lemma two_le_graphRank_of_two_le_card_of_subset_allEdges {k : ℕ}
    {T : Finset (Sym2 (Fin k))} (hTsub : T ⊆ allEdges k) (hcard : 2 ≤ T.card) :
    2 ≤ graphRank (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k)))) := by
  classical
  have hpos : 0 < T.card := by omega
  obtain ⟨e1, he1⟩ := Finset.card_pos.mp hpos
  obtain ⟨e2, he2, hne⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) e1
  have hpair_sub : ({e1, e2} : Finset (Sym2 (Fin k))) ⊆ allEdges k := by
    intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact hTsub he1
    · rw [Finset.mem_singleton] at he'
      exact hTsub (he' ▸ he2)
  let A : SimpleGraph (Fin k) :=
    SimpleGraph.fromEdgeSet (({e1, e2} : Finset (Sym2 (Fin k))) : Set (Sym2 (Fin k)))
  have hAedge : A.edgeSet.ncard = 2 := by
    dsimp [A]
    rw [edgeSet_fromEdgeSet_of_subset_allEdges hpair_sub]
    have hpaircard : ({e1, e2} : Finset (Sym2 (Fin k))).card = 2 :=
      Finset.card_pair hne.symm
    exact_mod_cast hpaircard
  have hAacyc : A.IsAcyclic :=
    isAcyclic_of_ncard_edgeSet_le_two A (le_of_eq hAedge)
  have hAle : A ≤ SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin k))) := by
    intro u v huv
    dsimp [A] at huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv ⊢
    refine ⟨?_, huv.2⟩
    have hmem := huv.1
    have hmem' : s(u, v) ∈ ({e1, e2} : Finset (Sym2 (Fin k))) := by
      simpa using hmem
    rcases Finset.mem_insert.mp hmem' with h_eq | h_eq
    · rw [h_eq]; exact he1
    · rw [Finset.mem_singleton] at h_eq
      rw [h_eq]; exact he2
  have hlow := ncard_le_graphRank_of_acyclic_subgraph hAacyc hAle
  omega
set_option maxHeartbeats 2000000 in
lemma m_mul_abs_rowGaugeDensity_constantRowLaw_sub_le_singleEdge_split {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {p r : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p r)
    (hEdef : E = standardExceptional p)
    (P : Fin m → Equiv.Perm (Fin q))
    (hPfam : StandardTemplateFamily p P) :
    let w := averageLabelMarginal μ
    let v := groupAverageVector w E
    (m : ℝ) *
      |rowGaugeDensity P (constantRowLaw (m := m) w)
        - rowGaugeDensity P (constantRowLaw (m := m) v)|
      ≤ ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m + 1 - 2)))
          * ((2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹)
          * paperX0 μ E
        + (m : ℝ) * ∑ e ∈ allEdges (m + 1),
            |rowGaugeBadProb P (constantRowLaw (m := m) w)
                (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1))))) -
              rowGaugeBadProb P (constantRowLaw (m := m) v)
                (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))| := by
  classical
  let w := averageLabelMarginal μ
  let v := groupAverageVector w E
  let Ea : Finset (Sym2 (Fin (m + 1))) := allEdges (m + 1)
  let H : Finset (Sym2 (Fin (m + 1))) → SimpleGraph (Fin (m + 1)) :=
    fun T => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
  let Δ : Finset (Sym2 (Fin (m + 1))) → ℝ := fun T =>
    rowGaugeBadProb P (constantRowLaw (m := m) w) (H T) -
      rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)
  let G : Finset (Finset (Sym2 (Fin (m + 1)))) :=
    (allEdges (m + 1)).powerset.filter
      (fun T => ¬ 2 ≤ graphRank (H T))
  have hmain := m_mul_abs_rowGaugeDensity_constantRowLaw_sub_le_rank_split
    hμ hm hq1 hC0 E hE hEc hdev hgood hEdef P hPfam
  have hGsum : ∑ T ∈ G, |Δ T|
      = ∑ e ∈ Ea, |Δ ({e} : Finset (Sym2 (Fin (m + 1))))| := by
    have hΔempty : |Δ ∅| = 0 := by
      have hb : H ∅ = (⊥ : SimpleGraph (Fin (m + 1))) := by
        ext u v
        simp [H, SimpleGraph.fromEdgeSet_adj]
      have hw : IsLabelLaw (constantRowLaw (m := m) w) := by
        dsimp [w]
        exact hμ.constantRowLaw_averageLabelMarginal hm
      have hv : IsLabelLaw (constantRowLaw (m := m) v) := by
        dsimp [v, w]
        exact hμ.constantRowLaw_groupAverage hm E hE hEc
      simp [Δ, hb, rowGaugeBadProb_bot P hw, rowGaugeBadProb_bot P hv]
    let φ : Sym2 (Fin (m + 1)) → Finset (Sym2 (Fin (m + 1))) := fun e => {e}
    have himage : G.filter (fun T => T ≠ ∅) = Ea.image φ := by
      ext T
      constructor
      · intro hT
        rw [Finset.mem_filter] at hT
        obtain ⟨hTG, hTne⟩ := hT
        have hTpow : T ∈ (allEdges (m + 1)).powerset := (Finset.mem_filter.mp hTG).1
        have hTsub : T ⊆ allEdges (m + 1) := Finset.mem_powerset.mp hTpow
        have hTr : ¬ 2 ≤ graphRank (H T) := (Finset.mem_filter.mp hTG).2
        have hcard : ¬ 2 ≤ T.card := fun hc =>
          hTr (two_le_graphRank_of_two_le_card_of_subset_allEdges hTsub hc)
        have hpos : 0 < T.card := by
          by_contra h
          have h0 : T.card = 0 := by omega
          exact hTne (Finset.card_eq_zero.mp h0)
        have hle1 : T.card ≤ 1 := by omega
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
        exact Finset.mem_image.mpr ⟨e, hTsub (by rw [he]; simp), by rw [he]⟩
      · intro hT
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hT
        rw [Finset.mem_filter]
        constructor
        · rw [Finset.mem_filter]
          constructor
          · apply Finset.mem_powerset.mpr
            intro x hx
            rw [Finset.mem_singleton] at hx
            subst hx
            exact he
          · have hedge : (H ({e} : Finset (Sym2 (Fin (m + 1))))).edgeSet.ncard = 1 := by
              dsimp [H]
              have hs : ({e} : Finset (Sym2 (Fin (m + 1)))) ⊆ allEdges (m + 1) := by
                intro x hx
                rw [Finset.mem_singleton] at hx; subst hx; exact he
              rw [edgeSet_fromEdgeSet_of_subset_allEdges hs]
              simp
            change ¬ 2 ≤ graphRank (H ({e} : Finset (Sym2 (Fin (m + 1)))))
            have hle := graphRank_le_edgeSet_ncard (H ({e} : Finset (Sym2 (Fin (m + 1)))))
            omega
        · simp [φ]
    have hsplit := Finset.sum_filter_add_sum_filter_not G (fun T => T = ∅)
      (fun T => |Δ T|)
    have hzeroFilter : (∑ T ∈ G.filter (fun T => T = ∅), |Δ T|) = 0 := by
      have hsub : G.filter (fun T => T = ∅) ⊆ ({∅} : Finset (Finset (Sym2 (Fin (m + 1))))) := by
        intro T hT
        rw [Finset.mem_filter] at hT
        simp [hT.2]
      calc
        (∑ T ∈ G.filter (fun T => T = ∅), |Δ T|)
            = ∑ T ∈ ({∅} : Finset (Finset (Sym2 (Fin (m + 1))))) , |Δ T| := by
              apply Finset.sum_subset hsub
              intro x hx hnot
              have hx0 : x = ∅ := by simpa using hx
              rw [hx0]
              exact hΔempty
        _ = |Δ ∅| := by simp
        _ = 0 := hΔempty
    rw [← Finset.sum_filter_add_sum_filter_not G (fun T => T = ∅) (fun T => |Δ T|)]
    rw [hzeroFilter, zero_add, himage]
    rw [Finset.sum_image]
    intro e1 he1 e2 he2 h
    have hmem : e1 ∈ φ e2 := by
      rw [← h]
      simp [φ]
    simpa [φ] using hmem
  have hfinal := calc
    (m : ℝ) *
      |rowGaugeDensity P (constantRowLaw (m := m) w)
        - rowGaugeDensity P (constantRowLaw (m := m) v)|
        ≤ _ + (m : ℝ) * ∑ T ∈ G, |Δ T| := hmain
    _ = _ + (m : ℝ) * ∑ e ∈ Ea, |Δ ({e} : Finset (Sym2 (Fin (m + 1))))| := by
          rw [hGsum]
  simpa [Ea, Δ, H, w, v] using hfinal
set_option maxHeartbeats 2000000 in
lemma m_mul_abs_rowGaugeDensity_constantRowLaw_sub_le_weak {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {p r : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p r)
    (hEdef : E = standardExceptional p)
    (P : Fin m → Equiv.Perm (Fin q))
    (hPfam : StandardTemplateFamily p P) :
    (m : ℝ) *
      |rowGaugeDensity P
          (constantRowLaw (m := m) (averageLabelMarginal μ))
        - rowGaugeDensity P
          (constantRowLaw (m := m)
            (groupAverageVector (averageLabelMarginal μ) E))|
      ≤ ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m + 1 - 2)))
          * ((2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹)
          * paperX0 μ E
        + ((allEdges (m + 1)).card : ℝ) * paperX0 μ E := by
  classical
  let w := averageLabelMarginal μ
  let v := groupAverageVector w E
  let H : Sym2 (Fin (m + 1)) → SimpleGraph (Fin (m + 1)) :=
    fun e => SimpleGraph.fromEdgeSet (({e} : Finset (Sym2 (Fin (m + 1)))) : Set (Sym2 (Fin (m + 1))))
  have hsplit := m_mul_abs_rowGaugeDensity_constantRowLaw_sub_le_singleEdge_split
    hμ hm hq1 hC0 E hE hEc hdev hgood hEdef P hPfam
  have hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E := by
    intro s z
    rw [hEdef]
    exact StandardTemplateFamily_preserves_exceptional hPfam s z
  have hsingle : (m : ℝ) *
      (∑ e ∈ allEdges (m + 1),
        |rowGaugeBadProb P (constantRowLaw (m := m) w) (H e)
          - rowGaugeBadProb P (constantRowLaw (m := m) v) (H e)|)
      ≤ ((allEdges (m + 1)).card : ℝ) * paperX0 μ E := by
    calc
      (m : ℝ) * (∑ e ∈ allEdges (m + 1),
          |rowGaugeBadProb P (constantRowLaw (m := m) w) (H e)
            - rowGaugeBadProb P (constantRowLaw (m := m) v) (H e)|)
          = ∑ e ∈ allEdges (m + 1),
              (m : ℝ) * |rowGaugeBadProb P (constantRowLaw (m := m) w) (H e)
                - rowGaugeBadProb P (constantRowLaw (m := m) v) (H e)| := by
            rw [Finset.mul_sum]
      _ ≤ ∑ _e ∈ allEdges (m + 1), paperX0 μ E := by
            apply Finset.sum_le_sum
            intro e he
            have hs : ({e} : Finset (Sym2 (Fin (m + 1)))) ⊆ allEdges (m + 1) := by
              intro x hx
              rw [Finset.mem_singleton] at hx
              subst hx
              exact he
            have hedgecard : (H e).edgeSet.ncard = 1 := by
              dsimp [H]
              rw [edgeSet_fromEdgeSet_of_subset_allEdges hs]
              simp
            have hEdge : (H e).edgeSet.Nonempty := by
              refine ⟨e, ?_⟩
              dsimp [H]
              rw [edgeSet_fromEdgeSet_of_subset_allEdges hs]
              simp
            have hrankpos := graphRank_pos_of_edgeSet_nonempty hEdge
            have hrankle := graphRank_le_edgeSet_ncard (H e)
            have hrank1 : graphRank (H e) = 1 := by omega
            have hone := graphRank_one_diagonal_comparison_paperX0
              hμ hm E hE hEc P hP (H e) hrank1
            simpa [w, v, H] using hone
      _ = ((allEdges (m + 1)).card : ℝ) * paperX0 μ E := by simp
  calc
    (m : ℝ) *
      |rowGaugeDensity P
          (constantRowLaw (m := m) (averageLabelMarginal μ))
        - rowGaugeDensity P
          (constantRowLaw (m := m)
            (groupAverageVector (averageLabelMarginal μ) E))|
        ≤ _ + (m : ℝ) * ∑ e ∈ allEdges (m + 1),
            |rowGaugeBadProb P (constantRowLaw (m := m) w) (H e)
              - rowGaugeBadProb P (constantRowLaw (m := m) v) (H e)| := by
          simpa [w, v, H] using hsplit
    _ ≤ _ := by
          have h := add_le_add_right hsingle
            ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
              * (Real.sqrt C + 1) ^ (m + 1 - 2))
              * ((2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹)
              * paperX0 μ E)
          simpa [w, v, H] using h
lemma abs_rowGaugeDensity_constantRowLaw_sub_le_weak {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {p r : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p r)
    (hEdef : E = standardExceptional p)
    (P : Fin m → Equiv.Perm (Fin q))
    (hPfam : StandardTemplateFamily p P) :
    |rowGaugeDensity P
          (constantRowLaw (m := m) (averageLabelMarginal μ))
        - rowGaugeDensity P
          (constantRowLaw (m := m)
            (groupAverageVector (averageLabelMarginal μ) E))|
      ≤
        (((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
              * (Real.sqrt C + 1) ^ (m + 1 - 2))
            * ((2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹))
          + ((allEdges (m + 1)).card : ℝ))
          / (m : ℝ) * paperX0 μ E := by
  have h := m_mul_abs_rowGaugeDensity_constantRowLaw_sub_le_weak
    hμ hm hq1 hC0 E hE hEc hdev hgood hEdef P hPfam
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hmne : (m : ℝ) ≠ 0 := hmpos.ne'
  rw [div_mul_eq_mul_div, le_div_iff₀ hmpos]
  simpa [mul_comm, mul_left_comm, mul_assoc, add_mul] using h

lemma sum_singleEdge_rowGaugeBadProb_sub_eq_labelInner {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E) :
    let w := averageLabelMarginal μ
    let v := groupAverageVector w E
    let d : Fin q → ℝ := fun z => w z - v z
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if hij : i.val < j.val then
        rowGaugeBadProb P (constantRowLaw (m := m) w) (singleEdgeGraph i j hij)
          - rowGaugeBadProb P (constantRowLaw (m := m) v) (singleEdgeGraph i j hij)
      else 0)
      = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if hij : i.val < j.val then
          labelInner d (permuteLabelVector (gaugePerm P i j hij).symm d)
        else 0 := by
  classical
  let w : Fin q → ℝ := averageLabelMarginal μ
  let v : Fin q → ℝ := groupAverageVector w E
  let d : Fin q → ℝ := fun z => w z - v z
  have hw : (∑ z : Fin q, w z) = 1 := hμ.averageLabelMarginal_sum hm
  have hv : (∑ z : Fin q, v z) = 1 := sum_groupAverageVector_eq_one hw hE hEc
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i.val < j.val
  · rw [dif_pos hij, dif_pos hij]
    rw [rowGaugeBadProb_singleEdgeGraph_constantRowLaw_eq_singleEdgeBadProb P i j hij w hw]
    rw [rowGaugeBadProb_singleEdgeGraph_constantRowLaw_eq_singleEdgeBadProb P i j hij v hv]
    exact singleEdgeBadProb_sub_groupAverageVector_eq w E hE hEc
      (gaugePerm P i j hij) (gaugePerm_preserves P E hP i j hij)
  · rw [dif_neg hij, dif_neg hij]
lemma permuteLabelVector_mul {q : ℕ} (σ τ : Equiv.Perm (Fin q))
    (v : Fin q → ℝ) :
    permuteLabelVector (σ * τ) v
      = permuteLabelVector σ (permuteLabelVector τ v) := by
  funext x
  dsimp [permuteLabelVector]
  change v ((σ * τ).symm x) = v (τ.symm (σ.symm x))
  rw [show (σ * τ).symm = τ.symm * σ.symm by
    exact mul_inv_rev σ τ]
  rfl

lemma labelInner_permute_eq_inv {q : ℕ} (g : Equiv.Perm (Fin q))
    (d : Fin q → ℝ) :
    labelInner d (permuteLabelVector g d)
      = labelInner d (permuteLabelVector g.symm d) := by
  classical
  unfold labelInner permuteLabelVector
  calc
    (∑ z : Fin q, d z * d (g.symm z))
        = ∑ u : Fin q, d (g u) * d u := by
          simpa using (Equiv.sum_comp g
            (fun z : Fin q => d z * d (g.symm z))).symm
    _ = ∑ u : Fin q, d u * d (g u) := by
          apply Finset.sum_congr rfl
          intro u _
          ring

lemma labelInner_gaugePerm_eq {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    (i j : Fin (m + 1)) (hij : i.val < j.val) (d : Fin q → ℝ) :
    labelInner d (permuteLabelVector (gaugePerm P i j hij).symm d)
      = labelInner
          (permuteLabelVector (P ⟨i.val, by omega⟩) d)
          (permuteLabelVector (P ⟨j.val - 1, by omega⟩) d) := by
  classical
  let A : Equiv.Perm (Fin q) := P ⟨i.val, by omega⟩
  let B : Equiv.Perm (Fin q) := P ⟨j.val - 1, by omega⟩
  let g : Equiv.Perm (Fin q) := A.symm * B
  have hg : gaugePerm P i j hij = g := rfl
  have hinv : labelInner (permuteLabelVector A d)
        (permuteLabelVector B d) = labelInner d (permuteLabelVector g d) := by
    have hinvA := labelInner_permuteLabelVector A.symm
      (permuteLabelVector A d) (permuteLabelVector B d)
    -- permute the equality backwards
    calc
      labelInner (permuteLabelVector A d) (permuteLabelVector B d)
          = labelInner
              (permuteLabelVector A.symm (permuteLabelVector A d))
              (permuteLabelVector A.symm (permuteLabelVector B d)) := by
              symm
              exact labelInner_permuteLabelVector A.symm _ _
      _ = labelInner d (permuteLabelVector g d) := by
          have h1 : permuteLabelVector A.symm (permuteLabelVector A d) = d := by
            rw [← permuteLabelVector_mul]
            rw [show A.symm * A = 1 by ext x; simp]
            rfl
          have h2 : permuteLabelVector A.symm (permuteLabelVector B d)
              = permuteLabelVector g d := by
            rw [← permuteLabelVector_mul]
          rw [h1, h2]
  rw [hg, ← labelInner_permute_eq_inv g d, ← hinv]
lemma labelInner_sum_left {ι : Type*} (s : Finset ι) (a : ι → Fin q → ℝ) (v : Fin q → ℝ) :
    labelInner (∑ i ∈ s, a i) v = ∑ i ∈ s, labelInner (a i) v := by
  classical
  unfold labelInner
  simp_rw [Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

lemma labelInner_sum_right {ι : Type*} (s : Finset ι) (u : Fin q → ℝ) (a : ι → Fin q → ℝ) :
    labelInner u (∑ i ∈ s, a i) = ∑ i ∈ s, labelInner u (a i) := by
  calc
    labelInner u (∑ i ∈ s, a i)
        = labelInner (∑ i ∈ s, a i) u := labelInner_comm _ _
    _ = ∑ i ∈ s, labelInner (a i) u := labelInner_sum_left s a u
    _ = ∑ i ∈ s, labelInner u (a i) := by
          apply Finset.sum_congr rfl
          intro i _
          exact labelInner_comm _ _

lemma two_mul_sum_le_labelInner {m q : ℕ} (a : Fin m → Fin q → ℝ) :
    (2 : ℝ) * (∑ i : Fin m, ∑ k : Fin m,
      if i.val ≤ k.val then labelInner (a i) (a k) else 0)
      = labelInner (∑ i : Fin m, a i) (∑ i : Fin m, a i)
        + ∑ i : Fin m, labelInner (a i) (a i) := by
  classical
  let S : ℝ := ∑ i : Fin m, ∑ k : Fin m, labelInner (a i) (a k)
  let D : ℝ := ∑ i : Fin m, labelInner (a i) (a i)
  let U : ℝ := ∑ i : Fin m, ∑ k : Fin m,
    if i.val < k.val then labelInner (a i) (a k) else 0
  have hS : S = labelInner (∑ i : Fin m, a i) (∑ i : Fin m, a i) := by
    dsimp [S]
    rw [labelInner_sum_left]
    apply Finset.sum_congr rfl
    intro i _
    rw [labelInner_sum_right]
  have hL : (∑ i : Fin m, ∑ k : Fin m,
      if i.val ≤ k.val then labelInner (a i) (a k) else 0) = D + U := by
    have hle : ∀ i k : Fin m,
        (if i.val ≤ k.val then labelInner (a i) (a k) else 0)
          = (if i = k then labelInner (a i) (a k) else 0)
            + (if i.val < k.val then labelInner (a i) (a k) else 0) := by
      intro i k
      by_cases hik : i = k
      · subst hik; simp
      · have hne : i.val ≠ k.val := fun h => hik (Fin.ext h)
        by_cases hlt : i.val < k.val
        · have hle' : i.val ≤ k.val := le_of_lt hlt
          simp [hik, hlt, hle']
        · have hgt : k.val < i.val := by omega
          have hnotle : ¬ i.val ≤ k.val := by omega
          simp [hik, hlt, hnotle]
    calc
      (∑ i : Fin m, ∑ k : Fin m,
          if i.val ≤ k.val then labelInner (a i) (a k) else 0)
          = ∑ i : Fin m, ∑ k : Fin m,
              ((if i = k then labelInner (a i) (a k) else 0)
                + (if i.val < k.val then labelInner (a i) (a k) else 0)) := by
            apply Finset.sum_congr rfl; intro i _
            apply Finset.sum_congr rfl; intro k _
            exact hle i k
      _ = D + U := by
            simp only [Finset.sum_add_distrib]
            have hdiag : (∑ i : Fin m, ∑ k : Fin m,
                if i = k then labelInner (a i) (a k) else 0) = D := by
              dsimp [D]
              apply Finset.sum_congr rfl
              intro i _
              simp
            rw [hdiag]
  have hR : S - (D + U) = U := by
    dsimp [S]
    have hcompl : (∑ i : Fin m, ∑ k : Fin m, labelInner (a i) (a k))
        = (∑ i : Fin m, ∑ k : Fin m,
            if i.val ≤ k.val then labelInner (a i) (a k) else 0)
          + (∑ i : Fin m, ∑ k : Fin m,
            if ¬ i.val ≤ k.val then labelInner (a i) (a k) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro k _
      by_cases hik : i.val ≤ k.val <;> simp [hik]
    have hswap : (∑ i : Fin m, ∑ k : Fin m,
        if ¬ i.val ≤ k.val then labelInner (a i) (a k) else 0) = U := by
      rw [Finset.sum_comm]
      dsimp [U]
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro k _
      by_cases hlt : i.val < k.val
      · have hnot : ¬ k.val ≤ i.val := by omega
        simp [hlt, hnot, labelInner_comm]
      · have hki : k.val ≤ i.val := by omega
        by_cases hik : i.val ≤ k.val
        · have heq : i.val = k.val := by omega
          have hfin : i = k := Fin.ext heq
          subst hfin
          simp
        · simp [hlt, hki]
    rw [hcompl, hswap, hL]
    ring
  have hdouble : (2 : ℝ) * (D + U) = S + D := by linarith [hR, hS]
  rw [hL, hdouble, hS]
lemma sum_singleEdge_labelInner_eq_pairSum {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q)) (d : Fin q → ℝ) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if hij : i.val < j.val then
        labelInner
          (permuteLabelVector (P ⟨i.val, by omega⟩) d)
          (permuteLabelVector (P ⟨j.val - 1, by omega⟩) d)
      else 0)
      = ∑ i : Fin m, ∑ k : Fin m,
        if i.val ≤ k.val then
          labelInner (permuteLabelVector (P i) d)
            (permuteLabelVector (P k) d)
        else 0 := by
  classical
  let a : Fin m → Fin q → ℝ := fun i => permuteLabelVector (P i) d
  have houter := Fin.sum_univ_castSucc
    (fun i : Fin (m + 1) => ∑ j : Fin (m + 1),
      if hij : i.val < j.val then
        labelInner
          (permuteLabelVector (P ⟨i.val, by omega⟩) d)
          (permuteLabelVector (P ⟨j.val - 1, by omega⟩) d)
      else 0)
  rw [houter]
  have hlast : (∑ j : Fin (m + 1),
      if hij : (Fin.last m).val < j.val then
        labelInner
          (permuteLabelVector (P ⟨(Fin.last m).val, by omega⟩) d)
          (permuteLabelVector (P ⟨j.val - 1, by omega⟩) d)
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
  have hinner := Fin.sum_univ_succ
    (fun j : Fin (m + 1) =>
      if hij : (i.castSucc).val < j.val then
        labelInner
          (permuteLabelVector (P ⟨(i.castSucc).val, by omega⟩) d)
          (permuteLabelVector (P ⟨j.val - 1, by omega⟩) d)
      else 0)
  let f0 : Fin (m + 1) → ℝ := fun j =>
      if hij : (i.castSucc).val < j.val then
        labelInner
          (permuteLabelVector (P ⟨(i.castSucc).val, by omega⟩) d)
          (permuteLabelVector (P ⟨j.val - 1, by omega⟩) d)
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
lemma sum_singleEdge_rowGaugeBadProb_sub_eq_quadratic {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E) :
    let w := averageLabelMarginal μ
    let v := groupAverageVector w E
    let d : Fin q → ℝ := fun z => w z - v z
    let a : Fin m → Fin q → ℝ := fun s => permuteLabelVector (P s) d
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if hij : i.val < j.val then
        rowGaugeBadProb P (constantRowLaw (m := m) w) (singleEdgeGraph i j hij)
          - rowGaugeBadProb P (constantRowLaw (m := m) v) (singleEdgeGraph i j hij)
      else 0)
      = (1 / 2 : ℝ) *
          (labelInner (∑ s : Fin m, a s) (∑ s : Fin m, a s)
            + (m : ℝ) * labelInner d d) := by
  classical
  let w : Fin q → ℝ := averageLabelMarginal μ
  let v : Fin q → ℝ := groupAverageVector w E
  let d : Fin q → ℝ := fun z => w z - v z
  let a : Fin m → Fin q → ℝ := fun s => permuteLabelVector (P s) d
  have h1 := sum_singleEdge_rowGaugeBadProb_sub_eq_labelInner hμ hm E hE hEc P hP
  calc
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if hij : i.val < j.val then
        rowGaugeBadProb P (constantRowLaw (m := m) w) (singleEdgeGraph i j hij)
          - rowGaugeBadProb P (constantRowLaw (m := m) v) (singleEdgeGraph i j hij)
      else 0)
        = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
            if hij : i.val < j.val then
              labelInner d
                (permuteLabelVector (gaugePerm P i j hij).symm d)
            else 0 := h1
    _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if hij : i.val < j.val then
            labelInner
              (permuteLabelVector (P ⟨i.val, by omega⟩) d)
              (permuteLabelVector (P ⟨j.val - 1, by omega⟩) d)
          else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i.val < j.val
        · rw [dif_pos hij, dif_pos hij]
          exact labelInner_gaugePerm_eq P i j hij d
        · rw [dif_neg hij, dif_neg hij]
    _ = ∑ i : Fin m, ∑ k : Fin m,
          if i.val ≤ k.val then labelInner (a i) (a k) else 0 := by
        exact sum_singleEdge_labelInner_eq_pairSum P d
    _ = (1 / 2 : ℝ) *
          (labelInner (∑ s : Fin m, a s) (∑ s : Fin m, a s)
            + ∑ s : Fin m, labelInner (a s) (a s)) := by
        have hsq := two_mul_sum_le_labelInner (a := a)
        linarith
    _ = (1 / 2 : ℝ) *
          (labelInner (∑ s : Fin m, a s) (∑ s : Fin m, a s)
            + (m : ℝ) * labelInner d d) := by
        congr 1
        congr 1
        dsimp [a]
        simp_rw [labelInner_permuteLabelVector]
        simp
lemma sum_singleEdge_rowGaugeBadProb_sub_le_X0 {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E) :
    let w := averageLabelMarginal μ
    let v := groupAverageVector w E
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if hij : i.val < j.val then
        rowGaugeBadProb P (constantRowLaw (m := m) w) (singleEdgeGraph i j hij)
          - rowGaugeBadProb P (constantRowLaw (m := m) v) (singleEdgeGraph i j hij)
      else 0)
      ≤ ((m + 1 : ℕ) : ℝ) / 2 * paperX0 μ E := by
  classical
  let w : Fin q → ℝ := averageLabelMarginal μ
  let v : Fin q → ℝ := groupAverageVector w E
  let d : Fin q → ℝ := fun z => w z - v z
  let a : Fin m → Fin q → ℝ := fun s => permuteLabelVector (P s) d
  have hform := sum_singleEdge_rowGaugeBadProb_sub_eq_quadratic hμ hm E hE hEc P hP
  dsimp only at hform
  dsimp only
  rw [hform]
  have hce : labelVectorL2Sq (∑ s : Fin m, a s) ≤
      (m : ℝ) * ∑ s : Fin m, labelVectorL2Sq (a s) := by
    have hsumfun : (∑ s : Fin m, a s) = fun x : Fin q => ∑ s : Fin m, a s x := by
      funext x
      simp
    rw [hsumfun]
    exact labelVectorL2Sq_sum_family_le a
  have hnorm : ∑ s : Fin m, labelVectorL2Sq (a s)
      = (m : ℝ) * labelVectorL2Sq d := by
    dsimp [a]
    simp_rw [labelVectorL2Sq_permuteLabelVector]
    simp
  have hX := mul_labelVectorL2Sq_average_sub_groupAverage_le_paperX0 (μ := μ)
    hm E hE hEc
  have hX' : (m : ℝ) * labelVectorL2Sq d ≤ paperX0 μ E := by
    dsimp [d, w, v]
    exact hX
  have hsums : labelVectorL2Sq (∑ s : Fin m, a s) ≤ (m : ℝ) ^ 2 * labelVectorL2Sq d := by
    calc
      labelVectorL2Sq (∑ s : Fin m, a s)
          ≤ (m : ℝ) * ∑ s : Fin m, labelVectorL2Sq (a s) := hce
      _ = (m : ℝ) * ((m : ℝ) * labelVectorL2Sq d) := by rw [hnorm]
      _ = (m : ℝ) ^ 2 * labelVectorL2Sq d := by ring
  have hinner : labelInner (∑ s : Fin m, a s) (∑ s : Fin m, a s)
      = labelVectorL2Sq (∑ s : Fin m, a s) :=
    (labelVectorL2Sq_eq_labelInner _).symm
  have hinnerd : labelInner d d = labelVectorL2Sq d :=
    (labelVectorL2Sq_eq_labelInner d).symm
  rw [hinner, hinnerd]
  have hm0 : (0 : ℝ) ≤ m := by positivity
  calc
    (1 / 2 : ℝ) *
        (labelVectorL2Sq (∑ s : Fin m, a s)
          + (m : ℝ) * labelVectorL2Sq d)
        ≤ (1 / 2 : ℝ) *
            ((m : ℝ) ^ 2 * labelVectorL2Sq d
              + (m : ℝ) * labelVectorL2Sq d) := by
          nlinarith [hsums]
    _ = (((m + 1 : ℕ) : ℝ) / 2) * ((m : ℝ) * labelVectorL2Sq d) := by
          push_cast
          ring
    _ ≤ (((m + 1 : ℕ) : ℝ) / 2) * paperX0 μ E := by
          apply mul_le_mul_of_nonneg_left hX'
          positivity
lemma sum_allEdges_eq_sum_orderedPairs {m : ℕ} (f : Sym2 (Fin (m + 1)) → ℝ) :
    (∑ e ∈ allEdges (m + 1), f e)
      = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if hij : i.val < j.val then f s(i, j) else 0 := by
  classical
  let Pset : Finset (Fin (m + 1) × Fin (m + 1)) :=
    Finset.univ.filter (fun p => p.1.val < p.2.val)
  have himage : Pset.image (fun p => s(p.1, p.2)) = allEdges (m + 1) := by
    ext e
    constructor
    · intro he
      rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
      have hlt : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
      rw [mem_allEdges]
      simp [Sym2.IsDiag]
      intro h
      exact (ne_of_lt hlt) (congrArg Fin.val h)
    · intro he
      rw [mem_allEdges] at he
      induction e using Sym2.ind with
      | _ i j =>
        have hne : i ≠ j := by
          intro h
          subst h
          exact he (by simp [Sym2.IsDiag])
        rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => hne (Fin.ext h)) with hlt | hgt
        · refine Finset.mem_image.mpr ⟨(i, j), ?_, rfl⟩
          simp [Pset]
          exact hlt
        · refine Finset.mem_image.mpr ⟨(j, i), ?_, by simp [Sym2.eq_swap]⟩
          simp [Pset]
          exact hgt
  calc
    (∑ e ∈ allEdges (m + 1), f e)
        = ∑ e ∈ Pset.image (fun p => s(p.1, p.2)), f e := by rw [himage]
    _ = ∑ p ∈ Pset, f s(p.1, p.2) := by
          rw [Finset.sum_image]
          intro p1 hp1 p2 hp2 h
          have h1 := (Finset.mem_filter.mp hp1).2
          have h2 := (Finset.mem_filter.mp hp2).2
          rcases Sym2.eq_iff.mp h with ⟨h11,h22⟩ | ⟨h12,h21⟩
          · exact Prod.ext h11 h22
          · have hv : p1.1.val = p2.2.val := congrArg Fin.val h12
            have hv2 : p1.2.val = p2.1.val := congrArg Fin.val h21
            omega
    _ = ∑ p : Fin (m + 1) × Fin (m + 1),
          if hp : p.1.val < p.2.val then f s(p.1, p.2) else 0 := by
          dsimp [Pset]
          rw [Finset.sum_filter]
    _ = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if hij : i.val < j.val then f s(i, j) else 0 := by
          rw [Fintype.sum_prod_type]
lemma fromEdgeSet_singleton_eq_singleEdgeGraph {m : ℕ} (i j : Fin (m + 1))
    (hij : i.val < j.val) :
    SimpleGraph.fromEdgeSet ({s(i, j)} : Set (Sym2 (Fin (m + 1))))
      = singleEdgeGraph i j hij := by
  ext u v
  rw [SimpleGraph.fromEdgeSet_adj]
  simp only [Set.mem_singleton_iff, singleEdgeGraph]
  constructor
  · rintro ⟨h, hne⟩
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · intro h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, fun h => (ne_of_lt hij) (congrArg Fin.val h)⟩
    · exact ⟨by simp [Sym2.eq_swap], fun h => (ne_of_lt hij) (congrArg Fin.val h).symm⟩

lemma sum_allEdges_singleEdge_rowGaugeBadProb_sub_eq_ordered {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E) :
    let w := averageLabelMarginal μ
    let v := groupAverageVector w E
    (∑ e ∈ allEdges (m + 1),
      (rowGaugeBadProb P (constantRowLaw (m := m) w)
          (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))
        - rowGaugeBadProb P (constantRowLaw (m := m) v)
          (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))))
      = ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if hij : i.val < j.val then
            rowGaugeBadProb P (constantRowLaw (m := m) w) (singleEdgeGraph i j hij)
              - rowGaugeBadProb P (constantRowLaw (m := m) v) (singleEdgeGraph i j hij)
          else 0 := by
  classical
  let w : Fin q → ℝ := averageLabelMarginal μ
  let v : Fin q → ℝ := groupAverageVector w E
  let F : Sym2 (Fin (m + 1)) → ℝ := fun e =>
    rowGaugeBadProb P (constantRowLaw (m := m) w)
        (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))
      - rowGaugeBadProb P (constantRowLaw (m := m) v)
        (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))
  have h := sum_allEdges_eq_sum_orderedPairs F
  dsimp [F] at h
  dsimp only
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : i.val < j.val
  · simp [hij, w, v, fromEdgeSet_singleton_eq_singleEdgeGraph i j hij]
  · simp [hij, w, v]
lemma sum_allEdges_singleEdge_rowGaugeBadProb_sub_eq_quadratic {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (P : Fin m → Equiv.Perm (Fin q))
    (hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E) :
    let w := averageLabelMarginal μ
    let v := groupAverageVector w E
    let d : Fin q → ℝ := fun z => w z - v z
    let a : Fin m → Fin q → ℝ := fun s => permuteLabelVector (P s) d
    (∑ e ∈ allEdges (m + 1),
      (rowGaugeBadProb P (constantRowLaw (m := m) w)
          (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))
        - rowGaugeBadProb P (constantRowLaw (m := m) v)
          (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin (m + 1)))))))
      = (1 / 2 : ℝ) *
          (labelInner (∑ s : Fin m, a s) (∑ s : Fin m, a s)
            + (m : ℝ) * labelInner d d) := by
  classical
  have h1 := sum_allEdges_singleEdge_rowGaugeBadProb_sub_eq_ordered hμ hm E hE hEc P hP
  have h2 := sum_singleEdge_rowGaugeBadProb_sub_eq_quadratic hμ hm E hE hEc P hP
  dsimp only at h1 h2
  dsimp only
  rw [h1, h2]
set_option maxHeartbeats 2000000 in
lemma rowGaugeDensity_constantRowLaw_sub_eq_singleEdge_add_high {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (P : Fin m → Equiv.Perm (Fin q)) :
    let w := averageLabelMarginal μ
    let v := groupAverageVector w E
    let Δ : Finset (Sym2 (Fin (m + 1))) → ℝ := fun T =>
      rowGaugeBadProb P (constantRowLaw (m := m) w)
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))) -
        rowGaugeBadProb P (constantRowLaw (m := m) v)
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1)))))
    let F : Finset (Finset (Sym2 (Fin (m + 1)))) :=
      (allEdges (m + 1)).powerset.filter
        (fun T => 2 ≤ graphRank
          (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))))
    (rowGaugeDensity P (constantRowLaw (m := m) w)
        - rowGaugeDensity P (constantRowLaw (m := m) v))
      = - (∑ e ∈ allEdges (m + 1),
            Δ ({e} : Finset (Sym2 (Fin (m + 1)))))
        + ∑ T ∈ F, (-1 : ℝ) ^ T.card * Δ T := by
  classical
  let w := averageLabelMarginal μ
  let v := groupAverageVector w E
  let H : Finset (Sym2 (Fin (m + 1))) → SimpleGraph (Fin (m + 1)) :=
    fun T => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
  let Δ : Finset (Sym2 (Fin (m + 1))) → ℝ := fun T =>
    rowGaugeBadProb P (constantRowLaw (m := m) w) (H T) -
      rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)
  let big : Finset (Sym2 (Fin (m + 1))) → Prop :=
    fun T => 2 ≤ graphRank (H T)
  let F : Finset (Finset (Sym2 (Fin (m + 1)))) :=
    (allEdges (m + 1)).powerset.filter big
  let G : Finset (Finset (Sym2 (Fin (m + 1)))) :=
    (allEdges (m + 1)).powerset.filter (fun T => ¬ big T)
  have hdensity : rowGaugeDensity P (constantRowLaw (m := m) w)
        - rowGaugeDensity P (constantRowLaw (m := m) v)
      = ∑ T ∈ (allEdges (m + 1)).powerset, (-1 : ℝ) ^ T.card * Δ T := by
    rw [rowGaugeDensity_eq_sum_rowGaugeBadProb P (constantRowLaw (m := m) w),
      rowGaugeDensity_eq_sum_rowGaugeBadProb P (constantRowLaw (m := m) v)]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro T _
    ring
  have hsplit : (∑ T ∈ (allEdges (m + 1)).powerset, (-1 : ℝ) ^ T.card * Δ T)
      = (∑ T ∈ F, (-1 : ℝ) ^ T.card * Δ T)
        + (∑ T ∈ G, (-1 : ℝ) ^ T.card * Δ T) := by
    symm
    exact Finset.sum_filter_add_sum_filter_not (allEdges (m + 1)).powerset big
      (fun T => (-1 : ℝ) ^ T.card * Δ T)
  have hΔempty : Δ ∅ = 0 := by
    have hb : H ∅ = (⊥ : SimpleGraph (Fin (m + 1))) := by
      ext u v
      simp [H, SimpleGraph.fromEdgeSet_adj]
    have hw : IsLabelLaw (constantRowLaw (m := m) w) := by
      dsimp [w]
      exact hμ.constantRowLaw_averageLabelMarginal hm
    have hv : IsLabelLaw (constantRowLaw (m := m) v) := by
      dsimp [v, w]
      exact hμ.constantRowLaw_groupAverage hm E hE hEc
    simp [Δ, hb, rowGaugeBadProb_bot P hw, rowGaugeBadProb_bot P hv]
  have hG : (∑ T ∈ G, (-1 : ℝ) ^ T.card * Δ T)
      = - (∑ e ∈ allEdges (m + 1),
            Δ ({e} : Finset (Sym2 (Fin (m + 1))))) := by
    have himage : G.filter (fun T => T ≠ ∅)
        = (allEdges (m + 1)).image (fun e : Sym2 (Fin (m + 1)) => {e}) := by
      ext T
      constructor
      · intro hT
        rw [Finset.mem_filter] at hT
        obtain ⟨hTG, hTne⟩ := hT
        have hTpow : T ∈ (allEdges (m + 1)).powerset := (Finset.mem_filter.mp hTG).1
        have hTsub : T ⊆ allEdges (m + 1) := Finset.mem_powerset.mp hTpow
        have hTr : ¬ big T := (Finset.mem_filter.mp hTG).2
        have hcard : ¬ 2 ≤ T.card := fun hc =>
          hTr (two_le_graphRank_of_two_le_card_of_subset_allEdges hTsub hc)
        have hpos : 0 < T.card := by
          by_contra h
          have h0 : T.card = 0 := by omega
          exact hTne (Finset.card_eq_zero.mp h0)
        have hle1 : T.card ≤ 1 := by omega
        obtain ⟨e, he⟩ := Finset.card_eq_one.mp (by omega : T.card = 1)
        exact Finset.mem_image.mpr ⟨e, hTsub (by rw [he]; simp), by rw [he]⟩
      · intro hT
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hT
        rw [Finset.mem_filter]
        constructor
        · rw [Finset.mem_filter]
          constructor
          · apply Finset.mem_powerset.mpr
            intro x hx
            rw [Finset.mem_singleton] at hx
            subst hx
            exact he
          · have hedge : (H ({e} : Finset (Sym2 (Fin (m + 1))))).edgeSet.ncard = 1 := by
              dsimp [H]
              have hs : ({e} : Finset (Sym2 (Fin (m + 1)))) ⊆ allEdges (m + 1) := by
                intro x hx
                rw [Finset.mem_singleton] at hx; subst hx; exact he
              rw [edgeSet_fromEdgeSet_of_subset_allEdges hs]
              simp
            change ¬ 2 ≤ graphRank (H ({e} : Finset (Sym2 (Fin (m + 1)))))
            have hle := graphRank_le_edgeSet_ncard (H ({e} : Finset (Sym2 (Fin (m + 1)))))
            omega
        · simp
    have hzero : (∑ T ∈ G.filter (fun T => T = ∅), (-1 : ℝ) ^ T.card * Δ T) = 0 := by
      have hsub : G.filter (fun T => T = ∅) ⊆ ({∅} : Finset (Finset (Sym2 (Fin (m + 1))))) := by
        intro T hT
        rw [Finset.mem_filter] at hT
        simp [hT.2]
      calc
        (∑ T ∈ G.filter (fun T => T = ∅), (-1 : ℝ) ^ T.card * Δ T)
            = ∑ T ∈ ({∅} : Finset (Finset (Sym2 (Fin (m + 1))))) ,
                (-1 : ℝ) ^ T.card * Δ T := by
              apply Finset.sum_subset hsub
              intro x hx hnot
              have hx0 : x = ∅ := by simpa using hx
              rw [hx0, hΔempty]
              simp
        _ = 0 := by simp [hΔempty]
    have hsplit2 := Finset.sum_filter_add_sum_filter_not G (fun T => T = ∅)
      (fun T => (-1 : ℝ) ^ T.card * Δ T)
    rw [← Finset.sum_filter_add_sum_filter_not G (fun T => T = ∅)
      (fun T => (-1 : ℝ) ^ T.card * Δ T)]
    rw [hzero, zero_add, himage]
    rw [Finset.sum_image]
    · simp
    · intro e1 he1 e2 he2 h
      have hmem : e1 ∈ ({e2} : Finset (Sym2 (Fin (m + 1)))) := by
        have hh := congrArg (fun S => e1 ∈ S) h
        simpa using hh
      simpa using hmem
  dsimp only at hdensity hsplit hG ⊢
  rw [hdensity, hsplit, hG]
  ring
set_option maxHeartbeats 2000000 in
lemma rowGaugeDensity_constantRowLaw_sub_le_quadratic_add_high {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {p r : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p r)
    (hEdef : E = standardExceptional p)
    (P : Fin m → Equiv.Perm (Fin q))
    (hPfam : StandardTemplateFamily p P) :
    let w := averageLabelMarginal μ
    let v := groupAverageVector w E
    let d : Fin q → ℝ := fun z => w z - v z
    rowGaugeDensity P (constantRowLaw (m := m) w)
        - rowGaugeDensity P (constantRowLaw (m := m) v)
      ≤ - ((m : ℝ) / 2) * labelVectorL2Sq d
        + ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
              * (Real.sqrt C + 1) ^ (m + 1 - 2))
            * ((2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹)
            / (m : ℝ)) * paperX0 μ E := by
  classical
  let w := averageLabelMarginal μ
  let v := groupAverageVector w E
  let d : Fin q → ℝ := fun z => w z - v z
  let H : Finset (Sym2 (Fin (m + 1))) → SimpleGraph (Fin (m + 1)) :=
    fun T => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
  let Δ : Finset (Sym2 (Fin (m + 1))) → ℝ := fun T =>
    rowGaugeBadProb P (constantRowLaw (m := m) w) (H T) -
      rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)
  let F : Finset (Finset (Sym2 (Fin (m + 1)))) :=
    (allEdges (m + 1)).powerset.filter
      (fun T => 2 ≤ graphRank (H T))
  let a : Fin m → Fin q → ℝ := fun s => permuteLabelVector (P s) d
  have hP : ∀ s : Fin m, ∀ z : Fin q, z ∈ E ↔ P s z ∈ E := by
    intro s z
    rw [hEdef]
    exact StandardTemplateFamily_preserves_exceptional hPfam s z
  have hdecomp := rowGaugeDensity_constantRowLaw_sub_eq_singleEdge_add_high
    hμ hm E hE hEc P
  dsimp only at hdecomp
  let S : ℝ := ∑ e ∈ allEdges (m + 1),
    Δ ({e} : Finset (Sym2 (Fin (m + 1))))
  let HI : ℝ := ∑ T ∈ F, (-1 : ℝ) ^ T.card * Δ T
  have hdecomp' : rowGaugeDensity P (constantRowLaw (m := m) w)
        - rowGaugeDensity P (constantRowLaw (m := m) v) = -S + HI := by
    dsimp [S, HI, Δ, H, F]
    simpa [w, v] using hdecomp
  have hquad := sum_allEdges_singleEdge_rowGaugeBadProb_sub_eq_quadratic
    hμ hm E hE hEc P hP
  dsimp only at hquad
  have hquad' : S = (1 / 2 : ℝ) *
      (labelInner (∑ s : Fin m, a s) (∑ s : Fin m, a s)
        + (m : ℝ) * labelInner d d) := by
    dsimp [S, Δ, H, a, w, v, d]
    simpa using hquad
  have hI0 : 0 ≤ labelInner (∑ s : Fin m, a s) (∑ s : Fin m, a s) := by
    rw [← labelVectorL2Sq_eq_labelInner]
    unfold labelVectorL2Sq
    positivity
  have hD : labelInner d d = labelVectorL2Sq d := (labelVectorL2Sq_eq_labelInner d).symm
  have hSlow : ((m : ℝ) / 2) * labelVectorL2Sq d ≤ S := by
    rw [hquad', hD]
    nlinarith [hI0]
  have hHIle : HI ≤ ∑ T ∈ F, |Δ T| := by
    dsimp [HI]
    apply Finset.sum_le_sum
    intro T _
    calc
      (-1 : ℝ) ^ T.card * Δ T
          ≤ |(-1 : ℝ) ^ T.card * Δ T| := le_abs_self _
      _ = |Δ T| := by
        rw [abs_mul, abs_pow]
        norm_num
  have hhi := m_mul_sum_abs_rowGaugeBadProb_rank_ge_two_le_pow
    hμ hm hq1 hC0 E hE hEc hdev hgood hEdef P hPfam
  dsimp only at hhi
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hhi' : (∑ T ∈ F, |Δ T|)
      ≤ ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m + 1 - 2))
          * ((2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹)
          / (m : ℝ)) * paperX0 μ E := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hmpos]
    have h := hhi
    dsimp [Δ, H, F] at h ⊢
    simpa [mul_comm, mul_left_comm, mul_assoc] using h
  calc
    rowGaugeDensity P (constantRowLaw (m := m) w)
        - rowGaugeDensity P (constantRowLaw (m := m) v)
        = -S + HI := hdecomp'
    _ ≤ -((m : ℝ) / 2) * labelVectorL2Sq d
          + ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
                * (Real.sqrt C + 1) ^ (m + 1 - 2))
              * ((2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹)
              / (m : ℝ)) * paperX0 μ E := by
          nlinarith [hSlow, hHIle, hhi']
lemma rowGaugeDensity_sub_constGroupAverage_le_quadratic_add_high {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {p r : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p r)
    (hEdef : E = standardExceptional p)
    (P : Fin m → Equiv.Perm (Fin q))
    (hPfam : StandardTemplateFamily p P) :
    let w := averageLabelMarginal μ
    let v := groupAverageVector w E
    let d : Fin q → ℝ := fun z => w z - v z
    rowGaugeDensity P μ
        - rowGaugeDensity P (constantRowLaw (m := m) v)
      ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) * nonconstantRowMass μ
        - ((m : ℝ) / 2) * labelVectorL2Sq d
        + ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
              * (Real.sqrt C + 1) ^ (m + 1 - 2))
            * ((2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹)
            / (m : ℝ)) * paperX0 μ E := by
  classical
  let w := averageLabelMarginal μ
  let v := groupAverageVector w E
  let d : Fin q → ℝ := fun z => w z - v z
  have hrow := abs_rowGaugeDensity_sub_constantRowLaw_le (P := P) hμ hm
  have hrow' : rowGaugeDensity P μ
      - rowGaugeDensity P (constantRowLaw (m := m) w)
      ≤ ((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m + 1) * nonconstantRowMass μ :=
    le_trans (le_abs_self _) hrow
  have hconst := rowGaugeDensity_constantRowLaw_sub_le_quadratic_add_high
    hμ hm hq1 hC0 E hE hEc hdev hgood hEdef P hPfam
  dsimp only at hconst
  have hconst' : rowGaugeDensity P (constantRowLaw (m := m) w)
      - rowGaugeDensity P (constantRowLaw (m := m) v)
      ≤ - ((m : ℝ) / 2) * labelVectorL2Sq d
        + ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
              * (Real.sqrt C + 1) ^ (m + 1 - 2))
            * ((2 : ℝ) ^ (allEdges (m + 1)).card * (q : ℝ)⁻¹)
            / (m : ℝ)) * paperX0 μ E := by
    dsimp [w, v, d] at hconst ⊢
    exact hconst
  linarith
end UniformTuran
