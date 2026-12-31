import MathPaper.UniformTuran.LayerDefects

/-!
# Mixtures of layers

We lift the colour weight `μ` to a weight on the product
`Fin (k-1) × γ`, mix several layers, and compute the weighted in- and
out-degrees of the auxiliary digraph.  These are the finite-sum identities
behind the two-layer variance estimate of Section 3 of the paper.
-/

namespace UniformTuran

open Finset

section MixtureDefinitions

variable {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- A layer weight `w` and the colour weight `μ` combined into a weight on
the vertices `(s,a)` of the auxiliary digraph. -/
noncomputable def layerMeasure (μ : γ → ℝ) (w : Fin (k - 1) → ℝ) :
    Fin (k - 1) × γ → ℝ :=
  fun x => w x.1 * μ x.2

lemma layerMeasure_nonneg {k : ℕ} {μ : γ → ℝ} {w : Fin (k - 1) → ℝ}
    (hμ : ∀ a, 0 ≤ μ a) (hw : ∀ s, 0 ≤ w s) :
    ∀ x, 0 ≤ layerMeasure μ w x := by
  intro x
  exact mul_nonneg (hw x.1) (hμ x.2)

lemma layerMeasure_sum {k : ℕ} {μ : γ → ℝ} {w : Fin (k - 1) → ℝ}
    (hμ : ∑ a, μ a = 1) (hw : ∑ s, w s = 1) :
    ∑ x : Fin (k - 1) × γ, layerMeasure μ w x = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [layerMeasure]
  calc
    (∑ s : Fin (k - 1), ∑ a : γ, w s * μ a)
        = ∑ s : Fin (k - 1), w s * ∑ a : γ, μ a := by
            apply Finset.sum_congr rfl
            intro s _
            rw [Finset.mul_sum]
    _ = ∑ s : Fin (k - 1), w s := by rw [hμ]; simp
    _ = 1 := hw

lemma layerMeasure_isProbability {k : ℕ} {μ : γ → ℝ} {w : Fin (k - 1) → ℝ}
    (hμ : IsProbability μ) (hw : IsProbability w) :
    IsProbability (layerMeasure μ w) :=
  ⟨layerMeasure_nonneg hμ.1 hw.1, layerMeasure_sum hμ.2 hw.2⟩

/-- The part of the auxiliary out-degree at `(s,a)` contributed by the
layer `t`. -/
noncomputable def crossOut {k : ℕ} (hk : 0 < k) (μ : γ → ℝ)
    (R : PairRelations k γ) (s t : Fin (k - 1)) (a : γ) : ℝ := by
  classical
  exact if s ≤ t then
    ∑ b : γ, μ b * (if (b, a) ∈ R (layerPos hk s) (layerSuccPos hk t)
      then (1 : ℝ) else 0)
  else
    ∑ b : γ, μ b * (if (a, b) ∈ R (layerPos hk t) (layerSuccPos hk s)
      then (1 : ℝ) else 0)

/-- The part of the auxiliary in-degree at `(s,a)` contributed by the
layer `t`. -/
noncomputable def crossIn {k : ℕ} (hk : 0 < k) (μ : γ → ℝ)
    (R : PairRelations k γ) (s t : Fin (k - 1)) (a : γ) : ℝ := by
  classical
  exact if t ≤ s then
    ∑ b : γ, μ b * (if (a, b) ∈ R (layerPos hk t) (layerSuccPos hk s)
      then (1 : ℝ) else 0)
  else
    ∑ b : γ, μ b * (if (b, a) ∈ R (layerPos hk s) (layerSuccPos hk t)
      then (1 : ℝ) else 0)

lemma auxArc_iff {k : ℕ} (hk : 0 < k) (R : PairRelations k γ)
    (s t : Fin (k - 1)) (a b : γ) :
    AuxArc hk R (s, a) (t, b) ↔
      (if s ≤ t then (b, a) ∈ R (layerPos hk s) (layerSuccPos hk t)
        else (a, b) ∈ R (layerPos hk t) (layerSuccPos hk s)) := by
  unfold AuxArc
  rfl

lemma auxArc_iff_rev {k : ℕ} (hk : 0 < k) (R : PairRelations k γ)
    (s t : Fin (k - 1)) (a b : γ) :
    AuxArc hk R (t, b) (s, a) ↔
      (if t ≤ s then (a, b) ∈ R (layerPos hk t) (layerSuccPos hk s)
        else (b, a) ∈ R (layerPos hk s) (layerSuccPos hk t)) := by
  unfold AuxArc
  rfl

lemma wOut_layerMeasure_eq {k : ℕ} (hk : 0 < k) {μ : γ → ℝ}
    (w : Fin (k - 1) → ℝ) (R : PairRelations k γ)
    (s : Fin (k - 1)) (a : γ) :
    wOut (layerMeasure μ w) (AuxArc hk R) (s, a)
      = ∑ t : Fin (k - 1), w t * crossOut hk μ R s t a := by
  classical
  unfold wOut
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  unfold crossOut layerMeasure
  by_cases hst : s ≤ t
  · rw [if_pos hst, Finset.mul_sum]
    have harc' : ∀ b : γ, AuxArc hk R (s, a) (t, b) ↔
        (b, a) ∈ R (layerPos hk s) (layerSuccPos hk t) := by
      intro b
      simpa [hst] using auxArc_iff hk R s t a b
    apply Finset.sum_congr rfl
    intro b _
    have harc := harc' b
    by_cases hb : (b, a) ∈ R (layerPos hk s) (layerSuccPos hk t)
    · have hb' : AuxArc hk R (s, a) (t, b) := harc.mpr (by simp [hst, hb])
      simp [hb, hb', hst]
    · have hb' : ¬ AuxArc hk R (s, a) (t, b) := by
        intro h
        exact hb (harc.mp h)
      simp [hb, hb', hst]
  · rw [if_neg hst, Finset.mul_sum]
    have harc' : ∀ b : γ, AuxArc hk R (s, a) (t, b) ↔
        (a, b) ∈ R (layerPos hk t) (layerSuccPos hk s) := by
      intro b
      simpa [hst] using auxArc_iff hk R s t a b
    apply Finset.sum_congr rfl
    intro b _
    have harc := harc' b
    by_cases hb : (a, b) ∈ R (layerPos hk t) (layerSuccPos hk s)
    · have hb' : AuxArc hk R (s, a) (t, b) := harc.mpr (by simp [hst, hb])
      simp [hb, hb', hst]
    · have hb' : ¬ AuxArc hk R (s, a) (t, b) := by
        intro h
        exact hb (harc.mp h)
      simp [hb, hb', hst]

lemma wIn_layerMeasure_eq {k : ℕ} (hk : 0 < k) {μ : γ → ℝ}
    (w : Fin (k - 1) → ℝ) (R : PairRelations k γ)
    (s : Fin (k - 1)) (a : γ) :
    wIn (layerMeasure μ w) (AuxArc hk R) (s, a)
      = ∑ t : Fin (k - 1), w t * crossIn hk μ R s t a := by
  classical
  unfold wIn
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  unfold crossIn layerMeasure
  by_cases hts : t ≤ s
  · rw [if_pos hts, Finset.mul_sum]
    have harc' : ∀ b : γ, AuxArc hk R (t, b) (s, a) ↔
        (a, b) ∈ R (layerPos hk t) (layerSuccPos hk s) := by
      intro b
      simpa [hts] using auxArc_iff_rev hk R s t a b
    apply Finset.sum_congr rfl
    intro b _
    have harc := harc' b
    by_cases hb : (a, b) ∈ R (layerPos hk t) (layerSuccPos hk s)
    · have hb' : AuxArc hk R (t, b) (s, a) := harc.mpr (by simp [hts, hb])
      simp [hb, hb', hts]
    · have hb' : ¬ AuxArc hk R (t, b) (s, a) := by
        intro h
        exact hb (harc.mp h)
      simp [hb, hb', hts]
  · rw [if_neg hts, Finset.mul_sum]
    have harc' : ∀ b : γ, AuxArc hk R (t, b) (s, a) ↔
        (b, a) ∈ R (layerPos hk s) (layerSuccPos hk t) := by
      intro b
      simpa [hts] using auxArc_iff_rev hk R s t a b
    apply Finset.sum_congr rfl
    intro b _
    have harc := harc' b
    by_cases hb : (b, a) ∈ R (layerPos hk s) (layerSuccPos hk t)
    · have hb' : AuxArc hk R (t, b) (s, a) := harc.mpr (by simp [hts, hb])
      simp [hb, hb', hts]
    · have hb' : ¬ AuxArc hk R (t, b) (s, a) := by
        intro h
        exact hb (harc.mp h)
      simp [hb, hb', hts]

lemma crossOut_self {k : ℕ} (hk : 0 < k) (μ : γ → ℝ)
    (R : PairRelations k γ) (s : Fin (k - 1)) (a : γ) :
    crossOut hk μ R s s a = layerOut hk μ R s a := by
  unfold crossOut layerOut
  simp only [le_refl, if_true]
  apply Finset.sum_congr rfl
  intro b _
  have h := auxArc_same_layer hk R s a b
  by_cases hb : (b, a) ∈ R (layerPos hk s) (layerSuccPos hk s)
  · rw [if_pos hb, if_pos (h.mpr hb)]
  · rw [if_neg hb, if_neg (fun h' => hb (h.mp h'))]

lemma crossIn_self {k : ℕ} (hk : 0 < k) (μ : γ → ℝ)
    (R : PairRelations k γ) (s : Fin (k - 1)) (a : γ) :
    crossIn hk μ R s s a = layerIn hk μ R s a := by
  unfold crossIn layerIn
  simp only [le_refl, if_true]
  apply Finset.sum_congr rfl
  intro b _
  have h := auxArc_same_layer hk R s b a
  by_cases hb : (a, b) ∈ R (layerPos hk s) (layerSuccPos hk s)
  · rw [if_pos hb, if_pos (h.mpr hb)]
  · rw [if_neg hb, if_neg (fun h' => hb (h.mp h'))]

end MixtureDefinitions

section TwoLayers

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma sum_two_ite {ι : Type*} [Fintype ι] [DecidableEq ι] {s r : ι} (hsr : s ≠ r)
    (f g : ι → ℝ) :
    (∑ x : ι, if x = s then f x else if x = r then g x else 0) = f s + g r := by
  classical
  have h : ∀ x : ι, (if x = s then f x else if x = r then g x else 0)
      = (if x = s then f x else 0) + (if x = r then g x else 0) := by
    intro x
    by_cases hxs : x = s
    · subst hxs
      simp [hsr]
    · by_cases hxr : x = r
      · subst hxr
        simp [hxs]
      · simp [hxs, hxr]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- The uniform probability weight on two distinct layers `s` and `r`. -/
noncomputable def twoLayerWeight (s r : Fin (k - 1)) : Fin (k - 1) → ℝ :=
  fun t => if t = s then (1 / 2 : ℝ) else if t = r then (1 / 2 : ℝ) else 0

lemma twoLayerWeight_isProbability {k : ℕ} {s r : Fin (k - 1)} (hsr : s ≠ r) :
    IsProbability (twoLayerWeight s r) := by
  constructor
  · intro t
    unfold twoLayerWeight
    split_ifs <;> norm_num
  · unfold twoLayerWeight
    rw [sum_two_ite hsr (fun _ => (1 / 2 : ℝ)) (fun _ => (1 / 2 : ℝ))]
    norm_num

lemma sum_twoLayerWeight_mul {k : ℕ} {s r : Fin (k - 1)} (hsr : s ≠ r)
    (f : Fin (k - 1) → ℝ) :
    (∑ t : Fin (k - 1), twoLayerWeight s r t * f t) = (f s + f r) / 2 := by
  unfold twoLayerWeight
  have h : ∀ t : Fin (k - 1),
      (if t = s then (1 / 2 : ℝ) else if t = r then (1 / 2 : ℝ) else 0) * f t
        = (if t = s then (1 / 2 : ℝ) * f t
            else if t = r then (1 / 2 : ℝ) * f t else 0) := by
    intro t
    split_ifs <;> ring
  simp_rw [h]
  rw [sum_two_ite hsr]
  ring

lemma wOut_twoLayer_left {k : ℕ} (hk : 0 < k) (μ : γ → ℝ)
    (R : PairRelations k γ) {s r : Fin (k - 1)} (hsr : s ≠ r) (a : γ) :
    wOut (layerMeasure μ (twoLayerWeight s r)) (AuxArc hk R) (s, a)
      = (layerOut hk μ R s a + crossOut hk μ R s r a) / 2 := by
  rw [wOut_layerMeasure_eq hk, sum_twoLayerWeight_mul hsr]
  rw [crossOut_self]

lemma wOut_twoLayer_right {k : ℕ} (hk : 0 < k) (μ : γ → ℝ)
    (R : PairRelations k γ) {s r : Fin (k - 1)} (hsr : s ≠ r) (a : γ) :
    wOut (layerMeasure μ (twoLayerWeight s r)) (AuxArc hk R) (r, a)
      = (crossOut hk μ R r s a + layerOut hk μ R r a) / 2 := by
  rw [wOut_layerMeasure_eq hk, sum_twoLayerWeight_mul hsr]
  rw [crossOut_self]

lemma wIn_twoLayer_left {k : ℕ} (hk : 0 < k) (μ : γ → ℝ)
    (R : PairRelations k γ) {s r : Fin (k - 1)} (hsr : s ≠ r) (a : γ) :
    wIn (layerMeasure μ (twoLayerWeight s r)) (AuxArc hk R) (s, a)
      = (layerIn hk μ R s a + crossIn hk μ R s r a) / 2 := by
  rw [wIn_layerMeasure_eq hk, sum_twoLayerWeight_mul hsr]
  rw [crossIn_self]

lemma wIn_twoLayer_right {k : ℕ} (hk : 0 < k) (μ : γ → ℝ)
    (R : PairRelations k γ) {s r : Fin (k - 1)} (hsr : s ≠ r) (a : γ) :
    wIn (layerMeasure μ (twoLayerWeight s r)) (AuxArc hk R) (r, a)
      = (crossIn hk μ R r s a + layerIn hk μ R r a) / 2 := by
  rw [wIn_layerMeasure_eq hk, sum_twoLayerWeight_mul hsr]
  rw [crossIn_self]

lemma crossIn_eq_crossOut_of_ne {k : ℕ} (hk : 0 < k) (μ : γ → ℝ)
    (R : PairRelations k γ) {s r : Fin (k - 1)} (hsr : s ≠ r) (a : γ) :
    crossIn hk μ R s r a = crossOut hk μ R s r a := by
  unfold crossIn crossOut
  by_cases h : s ≤ r
  · have h' : ¬ r ≤ s := fun h' => hsr (le_antisymm h h')
    simp [h, h']
  · have h' : r ≤ s := le_of_not_ge h
    simp [h, h']

lemma one_sub_sum_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ι → ℝ) (hμ : ∑ b : ι, μ b = 1) (p : ι → Prop) [DecidablePred p] :
    (1 : ℝ) - ∑ b : ι, μ b * (if p b then (1 : ℝ) else 0)
      = ∑ b : ι, μ b * (if p b then (0 : ℝ) else 1) := by
  classical
  nth_rewrite 1 [← hμ]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> ring

lemma layerPos_ne_layerSucc_of_lt {k : ℕ} (hk : 0 < k) {s r : Fin (k - 1)}
    (hsr : s < r) : layerPos hk s ≠ layerSuccPos hk r := by
  intro h
  have hv := congrArg Fin.val h
  simp [layerPos, layerSuccPos] at hv
  have hlt : s.val < r.val := hsr
  omega

lemma fcond_right_eq_one_sub_crossOut {k : ℕ} (hk : 0 < k) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {s r : Fin (k - 1)}
    (hsr : s < r) {a : γ} (ha : μ a ≠ 0) :
    fcond μ R (layerPos hk s) (layerSuccPos hk r) (layerSuccPos hk r) a
      = 1 - crossOut hk μ R s r a := by
  unfold fcond
  rw [condProb, if_neg ha]
  rw [condWeight_bad_right μ hμ.2 R (layerPos_ne_layerSucc_of_lt hk hsr) a]
  unfold crossOut
  rw [if_pos (le_of_lt hsr)]
  rw [one_sub_sum_indicator μ hμ.2]

lemma fcond_left_eq_one_sub_crossOut {k : ℕ} (hk : 0 < k) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {s r : Fin (k - 1)}
    (hsr : s < r) {a : γ} (ha : μ a ≠ 0) :
    fcond μ R (layerPos hk s) (layerSuccPos hk r) (layerPos hk s) a
      = 1 - crossOut hk μ R r s a := by
  unfold fcond
  rw [condProb, if_neg ha]
  rw [condWeight_bad_left μ hμ.2 R (layerPos_ne_layerSucc_of_lt hk hsr) a]
  unfold crossOut
  have hnot : ¬ r ≤ s := fun h => (not_lt_of_ge h) hsr
  rw [if_neg hnot]
  rw [one_sub_sum_indicator μ hμ.2]

lemma gOut_twoLayer_left {k : ℕ} (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {s r : Fin (k - 1)} (hsr : s < r) {a : γ}
    (ha : μ a ≠ 0) :
    gOut (layerMeasure μ (twoLayerWeight s r)) (AuxArc hk R) (s, a)
      = (layerGOut hk μ R s a
          + fcond μ R (layerPos hk s) (layerSuccPos hk r) (layerSuccPos hk r) a) / 2 := by
  unfold gOut
  rw [wOut_twoLayer_left hk μ R (ne_of_lt hsr)]
  rw [fcond_right_eq_one_sub_crossOut hk hμ R hsr ha]
  unfold layerGOut
  ring

lemma gOut_twoLayer_right {k : ℕ} (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {s r : Fin (k - 1)} (hsr : s < r) {a : γ}
    (ha : μ a ≠ 0) :
    gOut (layerMeasure μ (twoLayerWeight s r)) (AuxArc hk R) (r, a)
      = (layerGOut hk μ R r a
          + fcond μ R (layerPos hk s) (layerSuccPos hk r) (layerPos hk s) a) / 2 := by
  unfold gOut
  rw [wOut_twoLayer_right hk μ R (ne_of_lt hsr)]
  rw [fcond_left_eq_one_sub_crossOut hk hμ R hsr ha]
  unfold layerGOut
  ring

lemma gIn_twoLayer_left {k : ℕ} (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {s r : Fin (k - 1)} (hsr : s < r) {a : γ}
    (ha : μ a ≠ 0) :
    gIn (layerMeasure μ (twoLayerWeight s r)) (AuxArc hk R) (s, a)
      = (layerGIn hk μ R s a
          + fcond μ R (layerPos hk s) (layerSuccPos hk r) (layerSuccPos hk r) a) / 2 := by
  unfold gIn
  rw [wIn_twoLayer_left hk μ R (ne_of_lt hsr)]
  rw [crossIn_eq_crossOut_of_ne hk μ R (ne_of_lt hsr)]
  rw [fcond_right_eq_one_sub_crossOut hk hμ R hsr ha]
  unfold layerGIn
  ring

lemma gIn_twoLayer_right {k : ℕ} (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {s r : Fin (k - 1)} (hsr : s < r) {a : γ}
    (ha : μ a ≠ 0) :
    gIn (layerMeasure μ (twoLayerWeight s r)) (AuxArc hk R) (r, a)
      = (layerGIn hk μ R r a
          + fcond μ R (layerPos hk s) (layerSuccPos hk r) (layerPos hk s) a) / 2 := by
  unfold gIn
  rw [wIn_twoLayer_right hk μ R (ne_of_lt hsr)]
  rw [crossIn_eq_crossOut_of_ne hk μ R (ne_of_lt hsr).symm]
  rw [fcond_left_eq_one_sub_crossOut hk hμ R hsr ha]
  unfold layerGIn
  ring

lemma expectColor_congr_on_support {μ : γ → ℝ} {f g : γ → ℝ}
    (h : ∀ a, μ a ≠ 0 → f a = g a) :
    expectColor μ f = expectColor μ g := by
  unfold expectColor
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : μ a = 0
  · simp [ha]
  · rw [h a ha]

lemma expectColor_half_add (μ : γ → ℝ) (f g : γ → ℝ) :
    expectColor μ (fun a => (f a + g a) / 2)
      = (expectColor μ f + expectColor μ g) / 2 := by
  have h : (fun a => (f a + g a) / 2)
      = (fun a => (2 : ℝ)⁻¹ * f a + (2 : ℝ)⁻¹ * g a) := by
    funext a
    ring
  rw [h, expectColor_add, expectColor_smul, expectColor_smul]
  ring

lemma expectColor_layerMeasure {k : ℕ} (μ : γ → ℝ) (w : Fin (k - 1) → ℝ)
    (f : Fin (k - 1) × γ → ℝ) :
    expectColor (layerMeasure μ w) f
      = ∑ s : Fin (k - 1), w s * expectColor μ (fun a => f (s, a)) := by
  unfold expectColor layerMeasure
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  ring

lemma expectColor_twoLayerWeight {k : ℕ} {s r : Fin (k - 1)} (hsr : s ≠ r)
    (μ : γ → ℝ) (f : Fin (k - 1) × γ → ℝ) :
    expectColor (layerMeasure μ (twoLayerWeight s r)) f
      = (expectColor μ (fun a => f (s, a))
          + expectColor μ (fun a => f (r, a))) / 2 := by
  rw [expectColor_layerMeasure, sum_twoLayerWeight_mul hsr]

lemma delta_eq_expect_fcond {k : ℕ} (μ : γ → ℝ) (R : PairRelations k γ)
    (i j v : Fin k) :
    delta μ R i j = expectColor μ (fun a => fcond μ R i j v a) := by
  classical
  unfold delta fcond expectColor
  rw [eventProb_eq_sum_mul_condProb (BadEdge R i j) v]

lemma expect_gOut_twoLayer_at_left {k : ℕ} (hk : 0 < k) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {s r : Fin (k - 1)}
    (hsr : s < r) :
    expectColor μ (fun a => gOut (layerMeasure μ (twoLayerWeight s r))
        (AuxArc hk R) (s, a))
      = (expectColor μ (fun a => layerGOut hk μ R s a)
          + expectColor μ (fun a => fcond μ R (layerPos hk s)
              (layerSuccPos hk r) (layerSuccPos hk r) a)) / 2 := by
  rw [← expectColor_half_add]
  apply expectColor_congr_on_support
  intro a ha
  exact gOut_twoLayer_left hk hμ R hsr ha

lemma expect_gOut_twoLayer_at_right {k : ℕ} (hk : 0 < k) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {s r : Fin (k - 1)}
    (hsr : s < r) :
    expectColor μ (fun a => gOut (layerMeasure μ (twoLayerWeight s r))
        (AuxArc hk R) (r, a))
      = (expectColor μ (fun a => layerGOut hk μ R r a)
          + expectColor μ (fun a => fcond μ R (layerPos hk s)
              (layerSuccPos hk r) (layerPos hk s) a)) / 2 := by
  rw [← expectColor_half_add]
  apply expectColor_congr_on_support
  intro a ha
  exact gOut_twoLayer_right hk hμ R hsr ha

lemma expect_gOut_twoLayer_eq {k : ℕ} (hk : 0 < k) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {s r : Fin (k - 1)}
    (hsr : s < r) :
    expectColor (layerMeasure μ (twoLayerWeight s r))
        (fun x => gOut (layerMeasure μ (twoLayerWeight s r)) (AuxArc hk R) x)
      = (delta μ R (layerPos hk s) (layerSuccPos hk s)
          + delta μ R (layerPos hk r) (layerSuccPos hk r)
          + 2 * delta μ R (layerPos hk s) (layerSuccPos hk r)) / 4 := by
  rw [expectColor_twoLayerWeight (ne_of_lt hsr)]
  rw [expect_gOut_twoLayer_at_left hk hμ R hsr,
      expect_gOut_twoLayer_at_right hk hμ R hsr]
  rw [delta_succ_eq_expect_layerGOut hk hμ R s,
      delta_succ_eq_expect_layerGOut hk hμ R r]
  rw [← delta_eq_expect_fcond μ R (layerPos hk s) (layerSuccPos hk r) (layerSuccPos hk r),
      ← delta_eq_expect_fcond μ R (layerPos hk s) (layerSuccPos hk r) (layerPos hk s)]
  ring

lemma expect_gIn_twoLayer_at_left {k : ℕ} (hk : 0 < k) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {s r : Fin (k - 1)}
    (hsr : s < r) :
    expectColor μ (fun a => gIn (layerMeasure μ (twoLayerWeight s r))
        (AuxArc hk R) (s, a))
      = (expectColor μ (fun a => layerGIn hk μ R s a)
          + expectColor μ (fun a => fcond μ R (layerPos hk s)
              (layerSuccPos hk r) (layerSuccPos hk r) a)) / 2 := by
  rw [← expectColor_half_add]
  apply expectColor_congr_on_support
  intro a ha
  exact gIn_twoLayer_left hk hμ R hsr ha

lemma expect_gIn_twoLayer_at_right {k : ℕ} (hk : 0 < k) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {s r : Fin (k - 1)}
    (hsr : s < r) :
    expectColor μ (fun a => gIn (layerMeasure μ (twoLayerWeight s r))
        (AuxArc hk R) (r, a))
      = (expectColor μ (fun a => layerGIn hk μ R r a)
          + expectColor μ (fun a => fcond μ R (layerPos hk s)
              (layerSuccPos hk r) (layerPos hk s) a)) / 2 := by
  rw [← expectColor_half_add]
  apply expectColor_congr_on_support
  intro a ha
  exact gIn_twoLayer_right hk hμ R hsr ha

lemma expect_gIn_twoLayer_eq {k : ℕ} (hk : 0 < k) {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {s r : Fin (k - 1)}
    (hsr : s < r) :
    expectColor (layerMeasure μ (twoLayerWeight s r))
        (fun x => gIn (layerMeasure μ (twoLayerWeight s r)) (AuxArc hk R) x)
      = (delta μ R (layerPos hk s) (layerSuccPos hk s)
          + delta μ R (layerPos hk r) (layerSuccPos hk r)
          + 2 * delta μ R (layerPos hk s) (layerSuccPos hk r)) / 4 := by
  rw [expectColor_twoLayerWeight (ne_of_lt hsr)]
  rw [expect_gIn_twoLayer_at_left hk hμ R hsr,
      expect_gIn_twoLayer_at_right hk hμ R hsr]
  rw [delta_succ_eq_expect_layerGIn hk hμ R s,
      delta_succ_eq_expect_layerGIn hk hμ R r]
  rw [← delta_eq_expect_fcond μ R (layerPos hk s) (layerSuccPos hk r) (layerSuccPos hk r),
      ← delta_eq_expect_fcond μ R (layerPos hk s) (layerSuccPos hk r) (layerPos hk s)]
  ring

end TwoLayers

end UniformTuran
