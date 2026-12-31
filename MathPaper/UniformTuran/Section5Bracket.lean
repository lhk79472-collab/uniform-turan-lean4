import MathPaper.UniformTuran.LayerPartWeights
import MathPaper.UniformTuran.ForestTaylor

/-!
# Layer cross-defects and the bracket expansion of Section 5

We expand the global outgoing defect as the average of the directional
cross-layer defects, and identify within-layer incoming defects.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- Conditional outgoing defect from the state `(s,c)` to target layer `t`. -/
noncomputable def layerCrossOutDefect {hk : 0 < k} (μ : γ → ℝ) (R : PairRelations k γ)
    (s t : Fin (k - 1)) (c : γ) : ℝ := by
  classical
  exact ∑ d : γ,
    if ¬ AuxArc hk R (s, c) (t, d) then μ d else 0

lemma layerCrossOutDefect_nonneg {hk : 0 < k} {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (R : PairRelations k γ) (s t : Fin (k - 1)) (c : γ) :
    0 ≤ layerCrossOutDefect (hk := hk) μ R s t c := by
  classical
  unfold layerCrossOutDefect
  apply Finset.sum_nonneg
  intro d _
  by_cases h : ¬ AuxArc hk R (s, c) (t, d) <;> simp [h, hμ d]

lemma m_mul_gOut_eq_sum_layerCrossOutDefect {hk : 0 < k} (hk2 : 2 ≤ k)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (s : Fin (k - 1)) (c : γ) :
    ((k - 1 : ℕ) : ℝ) *
        gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c)
      = ∑ t : Fin (k - 1), layerCrossOutDefect (hk := hk) μ R s t c := by
  classical
  let m : ℝ := ((k - 1 : ℕ) : ℝ)
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ (uniformLayerWeight k)
  have hmpos : 0 < m := by
    dsimp [m]
    exact_mod_cast (by omega : 0 < k - 1)
  have hmne : m ≠ 0 := ne_of_gt hmpos
  have hw : m * wOut ν (AuxArc hk R) (s, c)
      = ∑ t : Fin (k - 1), ∑ d : γ,
          μ d * (if AuxArc hk R (s, c) (t, d) then (1 : ℝ) else 0) := by
    unfold wOut
    rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    dsimp [ν, layerMeasure, uniformLayerWeight]
    have hcast : ((k - 1 : ℕ) : ℝ) ≠ 0 := by
      have hpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < k - 1)
      exact ne_of_gt hpos
    calc
      ((k - 1 : ℕ) : ℝ) * ((((k - 1 : ℕ) : ℝ)⁻¹ * μ d)
          * (if AuxArc hk R (s, c) (t, d) then (1 : ℝ) else 0))
          = (((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)⁻¹)
              * (μ d * (if AuxArc hk R (s, c) (t, d) then (1 : ℝ) else 0)) := by ring
      _ = μ d * (if AuxArc hk R (s, c) (t, d) then (1 : ℝ) else 0) := by
          rw [mul_inv_cancel₀ hcast, one_mul]
  have hsplit : ∀ t : Fin (k - 1),
      layerCrossOutDefect (hk := hk) μ R s t c
        = (∑ d : γ, μ d)
          - ∑ d : γ, μ d * (if AuxArc hk R (s, c) (t, d) then (1 : ℝ) else 0) := by
    intro t
    unfold layerCrossOutDefect
    calc
      (∑ d : γ, if ¬ AuxArc hk R (s, c) (t, d) then μ d else 0)
          = ∑ d : γ, (μ d - μ d * (if AuxArc hk R (s, c) (t, d) then (1 : ℝ) else 0)) := by
            apply Finset.sum_congr rfl
            intro d _
            by_cases h : AuxArc hk R (s, c) (t, d) <;> simp [h]
      _ = (∑ d : γ, μ d)
            - ∑ d : γ, μ d * (if AuxArc hk R (s, c) (t, d) then (1 : ℝ) else 0) := by
            rw [Finset.sum_sub_distrib]
  calc
    m * gOut ν (AuxArc hk R) (s, c)
        = m * (1 - wOut ν (AuxArc hk R) (s, c)) := rfl
    _ = m - m * wOut ν (AuxArc hk R) (s, c) := by ring
    _ = m - ∑ t : Fin (k - 1), ∑ d : γ,
          μ d * (if AuxArc hk R (s, c) (t, d) then (1 : ℝ) else 0) := by rw [hw]
    _ = ∑ t : Fin (k - 1),
          ((∑ d : γ, μ d)
            - ∑ d : γ, μ d * (if AuxArc hk R (s, c) (t, d) then (1 : ℝ) else 0)) := by
          rw [Finset.sum_sub_distrib]
          have hsumconst : (∑ t : Fin (k - 1), (∑ d : γ, μ d)) = m := by
            simp only [hμ.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
            rfl
          rw [hsumconst]
    _ = ∑ t : Fin (k - 1), layerCrossOutDefect (hk := hk) μ R s t c := by
          apply Finset.sum_congr rfl
          intro t _
          rw [hsplit t]

lemma layerCrossOutDefect_eq_fcond_right {hk : 0 < k} {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {s t : Fin (k - 1)}
    (hst : s ≤ t) {c : γ} (hc : μ c ≠ 0) :
    layerCrossOutDefect (hk := hk) μ R s t c
      = fcond μ R (layerPos hk s) (layerSuccPos hk t) (layerSuccPos hk t) c := by
  classical
  have hne : layerPos hk s ≠ layerSuccPos hk t := by
    intro h
    have hv := congrArg Fin.val h
    simp [layerPos, layerSuccPos] at hv
    have := s.isLt
    omega
  have hsum : layerCrossOutDefect (hk := hk) μ R s t c
      = ∑ d : γ, μ d * badSlice R (layerPos hk s) (layerSuccPos hk t) d c := by
    unfold layerCrossOutDefect badSlice
    apply Finset.sum_congr rfl
    intro d _
    rw [AuxArc]
    simp only [hst, if_true]
    by_cases h : ((d, c) ∈ R (layerPos hk s) (layerSuccPos hk t))
    · simp [h]
    · simp [h]
  rw [hsum]
  have h := mul_fcond_right_eq_sum_badSlice (k := k) hμ R hne c
  exact (mul_left_cancel₀ hc h).symm

lemma layerCrossOutDefect_eq_fcond_left {hk : 0 < k} {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {s t : Fin (k - 1)}
    (hts : t < s) {c : γ} (hc : μ c ≠ 0) :
    layerCrossOutDefect (hk := hk) μ R s t c
      = fcond μ R (layerPos hk t) (layerSuccPos hk s) (layerPos hk t) c := by
  classical
  have hne : layerPos hk t ≠ layerSuccPos hk s := by
    intro h
    have hv := congrArg Fin.val h
    simp [layerPos, layerSuccPos] at hv
    omega
  have hsum : layerCrossOutDefect (hk := hk) μ R s t c
      = ∑ d : γ, μ d * badSlice R (layerPos hk t) (layerSuccPos hk s) c d := by
    unfold layerCrossOutDefect badSlice
    apply Finset.sum_congr rfl
    intro d _
    have hnot : ¬ (s ≤ t) := by omega
    rw [AuxArc]
    simp only [hnot, if_false]
    by_cases h : ((c, d) ∈ R (layerPos hk t) (layerSuccPos hk s))
    · simp [h]
    · simp [h]
  rw [hsum]
  have h := mul_fcond_left_eq_sum_badSlice (k := k) hμ R hne c
  exact (mul_left_cancel₀ hc h).symm

lemma sum_crossOut_right_eq_fcond_right {hk : 0 < k} {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {c : γ} (hc : μ c ≠ 0) :
    (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if s ≤ t then layerCrossOutDefect (hk := hk) μ R s t c else 0)
      = ∑ i : Fin k, ∑ j : Fin k,
          if i < j then fcond μ R i j j c else 0 := by
  classical
  have hL : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if s ≤ t then layerCrossOutDefect (hk := hk) μ R s t c else 0)
      = ∑ p ∈ (Finset.univ : Finset (Fin (k - 1) × Fin (k - 1))).filter
            (fun p => p.1 ≤ p.2),
          fcond μ R (layerPos hk p.1) (layerSuccPos hk p.2) (layerSuccPos hk p.2) c := by
    have hprod : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if s ≤ t then layerCrossOutDefect (hk := hk) μ R s t c else 0)
        = ∑ p : Fin (k - 1) × Fin (k - 1),
            if p.1 ≤ p.2 then layerCrossOutDefect (hk := hk) μ R p.1 p.2 c else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hprod]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    have hle : p.1 ≤ p.2 := (Finset.mem_filter.mp hp).2
    exact layerCrossOutDefect_eq_fcond_right hμ R hle hc
  have hR : (∑ i : Fin k, ∑ j : Fin k,
          if i < j then fcond μ R i j j c else 0)
      = ∑ q ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun q => q.1 < q.2),
          fcond μ R q.1 q.2 q.2 c := by
    have hprod : (∑ i : Fin k, ∑ j : Fin k,
        if i < j then fcond μ R i j j c else 0)
        = ∑ q : Fin k × Fin k, if q.1 < q.2 then fcond μ R q.1 q.2 q.2 c else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hprod]
    rw [← Finset.sum_filter]
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ => (layerPos hk p.1, layerSuccPos hk p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    unfold layerPos layerSuccPos
    simp only [Fin.lt_def]
    have := p.1.isLt
    omega
  · intro p hp q hq hpq
    have h1 : layerPos hk p.1 = layerPos hk q.1 := congrArg Prod.fst hpq
    have h2 : layerSuccPos hk p.2 = layerSuccPos hk q.2 := congrArg Prod.snd hpq
    apply Prod.ext
    · apply Fin.ext
      have h1v := congrArg Fin.val h1
      simpa [layerPos] using h1v
    · exact Fin.ext (by
        have h2v := congrArg Fin.val h2
        simp [layerSuccPos] at h2v
        omega)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hi : q.1.val < k - 1 := by
      have := q.2.isLt
      have := hq
      simp only [Fin.lt_def] at this
      omega
    have hjv : 1 ≤ q.2.val := by
      have := hq
      simp only [Fin.lt_def] at this
      omega
    have hj : q.2.val - 1 < k - 1 := by
      have := q.2.isLt
      omega
    refine ⟨(⟨q.1.val, hi⟩, ⟨q.2.val - 1, hj⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Fin.mk_le_mk]
      have := hq
      simp only [Fin.lt_def] at this ⊢
      omega
    · apply Prod.ext
      · apply Fin.ext
        rfl
      · apply Fin.ext
        unfold layerSuccPos
        simp
        omega
  · intro p hp
    rfl

lemma sum_crossOut_left_eq_fcond_left_nonsucc {hk : 0 < k} {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {c : γ} (hc : μ c ≠ 0) :
    (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if t < s then layerCrossOutDefect (hk := hk) μ R s t c else 0)
      = ∑ i : Fin k, ∑ j : Fin k,
          if i.val + 1 < j.val then fcond μ R i j i c else 0 := by
  classical
  have hL : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if t < s then layerCrossOutDefect (hk := hk) μ R s t c else 0)
      = ∑ p ∈ (Finset.univ : Finset (Fin (k - 1) × Fin (k - 1))).filter
            (fun p => p.2 < p.1),
          fcond μ R (layerPos hk p.2) (layerSuccPos hk p.1) (layerPos hk p.2) c := by
    have hprod : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if t < s then layerCrossOutDefect (hk := hk) μ R s t c else 0)
        = ∑ p : Fin (k - 1) × Fin (k - 1),
            if p.2 < p.1 then layerCrossOutDefect (hk := hk) μ R p.1 p.2 c else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hprod]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    have hlt : p.2 < p.1 := (Finset.mem_filter.mp hp).2
    exact layerCrossOutDefect_eq_fcond_left hμ R hlt hc
  have hR : (∑ i : Fin k, ∑ j : Fin k,
          if i.val + 1 < j.val then fcond μ R i j i c else 0)
      = ∑ q ∈ (Finset.univ : Finset (Fin k × Fin k)).filter
            (fun q => q.1.val + 1 < q.2.val),
          fcond μ R q.1 q.2 q.1 c := by
    have hprod : (∑ i : Fin k, ∑ j : Fin k,
        if i.val + 1 < j.val then fcond μ R i j i c else 0)
        = ∑ q : Fin k × Fin k,
            if q.1.val + 1 < q.2.val then fcond μ R q.1 q.2 q.1 c else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hprod]
    rw [← Finset.sum_filter]
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ => (layerPos hk p.2, layerSuccPos hk p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hp' := hp
    simp only [Fin.lt_def] at hp ⊢
    unfold layerPos layerSuccPos
    simp only [Fin.val_mk]
    omega
  · intro p hp q hq hpq
    have h1 : layerPos hk p.2 = layerPos hk q.2 := congrArg Prod.fst hpq
    have h2 : layerSuccPos hk p.1 = layerSuccPos hk q.1 := congrArg Prod.snd hpq
    rw [Prod.mk.injEq]
    constructor
    · exact Fin.ext (by
        have h2v := congrArg Fin.val h2
        simp [layerSuccPos] at h2v
        omega)
    · exact Fin.ext (by simpa [layerPos] using congrArg Fin.val h1)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hi : q.1.val < k - 1 := by
      have := q.2.isLt
      have := hq
      omega
    have hj : q.2.val - 1 < k - 1 := by
      have := q.2.isLt
      omega
    refine ⟨(⟨q.2.val - 1, hj⟩, ⟨q.1.val, hi⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.mk_lt_mk]
      have := hq
      omega
    · apply Prod.ext
      · apply Fin.ext
        rfl
      · apply Fin.ext
        unfold layerSuccPos
        simp
        omega
  · intro p hp
    rfl

lemma sum_layerGIn_eq_fcond_adjacent {hk : 0 < k} {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {c : γ} (hc : μ c ≠ 0) :
    (∑ s : Fin (k - 1), layerGIn hk μ R s c)
      = ∑ i : Fin k, ∑ j : Fin k,
          if i.val + 1 = j.val then fcond μ R i j i c else 0 := by
  classical
  have hL : (∑ s : Fin (k - 1), layerGIn hk μ R s c)
      = ∑ s ∈ (Finset.univ : Finset (Fin (k - 1))),
          fcond μ R (layerPos hk s) (layerSuccPos hk s) (layerPos hk s) c := by
    apply Finset.sum_congr rfl
    intro s _
    exact layerGIn_eq_fcond_left hk hμ R s hc
  have hR : (∑ i : Fin k, ∑ j : Fin k,
          if i.val + 1 = j.val then fcond μ R i j i c else 0)
      = ∑ q ∈ (Finset.univ : Finset (Fin k × Fin k)).filter
            (fun q => q.1.val + 1 = q.2.val),
          fcond μ R q.1 q.2 q.1 c := by
    have hprod : (∑ i : Fin k, ∑ j : Fin k,
        if i.val + 1 = j.val then fcond μ R i j i c else 0)
        = ∑ q : Fin k × Fin k,
            if q.1.val + 1 = q.2.val then fcond μ R q.1 q.2 q.1 c else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hprod]
    rw [← Finset.sum_filter]
  rw [hL, hR]
  refine Finset.sum_bij (fun s _ => (layerPos hk s, layerSuccPos hk s)) ?_ ?_ ?_ ?_
  · intro s _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold layerPos layerSuccPos
    simp
  · intro s _ t _ hst
    have h1 : layerPos hk s = layerPos hk t := congrArg Prod.fst hst
    have h1v := congrArg Fin.val h1
    apply Fin.ext
    simpa [layerPos] using h1v
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hi : q.1.val < k - 1 := by
      have := q.1.isLt
      have := q.2.isLt
      have := hq
      -- q.2 = q.1+1 and <k imply q.1<k-1
      omega
    refine ⟨⟨q.1.val, hi⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · apply Prod.ext
      · apply Fin.ext
        rfl
      · apply Fin.ext
        unfold layerSuccPos
        simp
        omega
  · intro s _
    rfl

lemma sum_layerBracket_eq_incidence {hk : 0 < k} (hk2 : 2 ≤ k)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) {c : γ} (hc : μ c ≠ 0) :
    (∑ s : Fin (k - 1),
        (layerGIn hk μ R s c
          + ((k - 1 : ℕ) : ℝ) *
              gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c)))
      = ∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0 := by
  classical
  let m : ℝ := ((k - 1 : ℕ) : ℝ)
  let B : ℝ := ∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
    if s ≤ t then layerCrossOutDefect (hk := hk) μ R s t c else 0
  let C : ℝ := ∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
    if t < s then layerCrossOutDefect (hk := hk) μ R s t c else 0
  let LeftAll : ℝ := ∑ i : Fin k, ∑ j : Fin k,
    if i < j then fcond μ R i j i c else 0
  let RightAll : ℝ := ∑ i : Fin k, ∑ j : Fin k,
    if i < j then fcond μ R i j j c else 0
  let Adj : ℝ := ∑ i : Fin k, ∑ j : Fin k,
    if i.val + 1 = j.val then fcond μ R i j i c else 0
  let Nonsucc : ℝ := ∑ i : Fin k, ∑ j : Fin k,
    if i.val + 1 < j.val then fcond μ R i j i c else 0
  have hcrosssplit : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
      layerCrossOutDefect (hk := hk) μ R s t c) = B + C := by
    calc
      (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
          layerCrossOutDefect (hk := hk) μ R s t c)
          = ∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
              ((if s ≤ t then layerCrossOutDefect (hk := hk) μ R s t c else 0)
                + (if t < s then layerCrossOutDefect (hk := hk) μ R s t c else 0)) := by
            apply Finset.sum_congr rfl
            intro s _
            apply Finset.sum_congr rfl
            intro t _
            by_cases hst : s ≤ t
            · have hts : ¬ t < s := not_lt.mpr hst
              simp [hst, hts]
            · have hts : t < s := lt_of_not_ge hst
              simp [hst, hts]
      _ = B + C := by
            simp only [Finset.sum_add_distrib]
            rfl
  have hleftsplit : LeftAll = Adj + Nonsucc := by
    calc
      LeftAll = ∑ i : Fin k, ∑ j : Fin k,
          ((if i.val + 1 = j.val then fcond μ R i j i c else 0)
            + (if i.val + 1 < j.val then fcond μ R i j i c else 0)) := by
          dsimp [LeftAll]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          by_cases hij : i < j
          · have hle : i.val + 1 ≤ j.val := by
              have := hij
              simp only [Fin.lt_def] at this
              omega
            rcases lt_or_eq_of_le hle with hlt | heq
            · have hne : ¬ i.val + 1 = j.val := by omega
              simp [hij, hne, hlt]
            · have hnot : ¬ i.val + 1 < j.val := by omega
              simp [hij, heq, hnot]
          · have hle : ¬ i.val + 1 ≤ j.val := by
              intro h
              apply hij
              simp only [Fin.lt_def]
              omega
            have hnot1 : i.val + 1 ≠ j.val := by omega
            have hnot2 : ¬ i.val + 1 < j.val := by omega
            simp [hij, hnot1, hnot2]
      _ = Adj + Nonsucc := by
          simp only [Finset.sum_add_distrib]
          rfl
  have hER : (∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
      = LeftAll + RightAll := by
    calc
      (∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
          = ∑ i : Fin k, ∑ j : Fin k,
              ((if i < j then fcond μ R i j i c else 0)
                + (if i < j then fcond μ R i j j c else 0)) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            by_cases h : i < j <;> simp [h]
      _ = LeftAll + RightAll := by
            simp only [Finset.sum_add_distrib]
            rfl
  have hAdj : (∑ s : Fin (k - 1), layerGIn hk μ R s c) = Adj := by
    dsimp [Adj]
    exact sum_layerGIn_eq_fcond_adjacent hμ R hc
  have hB : B = RightAll := by
    dsimp [B, RightAll]
    exact sum_crossOut_right_eq_fcond_right hμ R hc
  have hC : C = Nonsucc := by
    dsimp [C, Nonsucc]
    exact sum_crossOut_left_eq_fcond_left_nonsucc hμ R hc
  calc
    (∑ s : Fin (k - 1),
        (layerGIn hk μ R s c
          + ((k - 1 : ℕ) : ℝ) *
              gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c)))
        = (∑ s : Fin (k - 1), layerGIn hk μ R s c)
          + ∑ s : Fin (k - 1), m *
              gOut (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ s : Fin (k - 1), layerGIn hk μ R s c)
          + ∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
              layerCrossOutDefect (hk := hk) μ R s t c := by
          congr 1
          apply Finset.sum_congr rfl
          intro s _
          exact m_mul_gOut_eq_sum_layerCrossOutDefect hk2 hμ R s c
    _ = Adj + (B + C) := by rw [hAdj, hcrosssplit]
    _ = Adj + (RightAll + Nonsucc) := by rw [hB, hC]
    _ = (Adj + Nonsucc) + RightAll := by ring
    _ = LeftAll + RightAll := by rw [← hleftsplit]
    _ = ∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0 := by rw [← hER]

noncomputable def layerCrossInDefect {hk : 0 < k} (μ : γ → ℝ) (R : PairRelations k γ)
    (s t : Fin (k - 1)) (c : γ) : ℝ := by
  classical
  exact ∑ d : γ,
    if ¬ AuxArc hk R (t, d) (s, c) then μ d else 0

lemma m_mul_gIn_eq_sum_layerCrossInDefect {hk : 0 < k} (hk2 : 2 ≤ k)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    (s : Fin (k - 1)) (c : γ) :
    ((k - 1 : ℕ) : ℝ) *
        gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c)
      = ∑ t : Fin (k - 1), layerCrossInDefect (hk := hk) μ R s t c := by
  classical
  let m : ℝ := ((k - 1 : ℕ) : ℝ)
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ (uniformLayerWeight k)
  have hmpos : 0 < m := by
    dsimp [m]
    exact_mod_cast (by omega : 0 < k - 1)
  have hw : m * wIn ν (AuxArc hk R) (s, c)
      = ∑ t : Fin (k - 1), ∑ d : γ,
          μ d * (if AuxArc hk R (t, d) (s, c) then (1 : ℝ) else 0) := by
    unfold wIn
    rw [Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    dsimp [ν, layerMeasure, uniformLayerWeight]
    have hcast : ((k - 1 : ℕ) : ℝ) ≠ 0 := by
      have hpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < k - 1)
      exact ne_of_gt hpos
    calc
      ((k - 1 : ℕ) : ℝ) * ((((k - 1 : ℕ) : ℝ)⁻¹ * μ d)
          * (if AuxArc hk R (t, d) (s, c) then (1 : ℝ) else 0))
          = (((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)⁻¹)
              * (μ d * (if AuxArc hk R (t, d) (s, c) then (1 : ℝ) else 0)) := by ring
      _ = μ d * (if AuxArc hk R (t, d) (s, c) then (1 : ℝ) else 0) := by
          rw [mul_inv_cancel₀ hcast, one_mul]
  have hsplit : ∀ t : Fin (k - 1),
      layerCrossInDefect (hk := hk) μ R s t c
        = (∑ d : γ, μ d)
          - ∑ d : γ, μ d * (if AuxArc hk R (t, d) (s, c) then (1 : ℝ) else 0) := by
    intro t
    unfold layerCrossInDefect
    calc
      (∑ d : γ, if ¬ AuxArc hk R (t, d) (s, c) then μ d else 0)
          = ∑ d : γ, (μ d - μ d * (if AuxArc hk R (t, d) (s, c) then (1 : ℝ) else 0)) := by
            apply Finset.sum_congr rfl
            intro d _
            by_cases h : AuxArc hk R (t, d) (s, c) <;> simp [h]
      _ = (∑ d : γ, μ d)
            - ∑ d : γ, μ d * (if AuxArc hk R (t, d) (s, c) then (1 : ℝ) else 0) := by
            rw [Finset.sum_sub_distrib]
  calc
    m * gIn ν (AuxArc hk R) (s, c)
        = m * (1 - wIn ν (AuxArc hk R) (s, c)) := rfl
    _ = m - m * wIn ν (AuxArc hk R) (s, c) := by ring
    _ = m - ∑ t : Fin (k - 1), ∑ d : γ,
          μ d * (if AuxArc hk R (t, d) (s, c) then (1 : ℝ) else 0) := by rw [hw]
    _ = ∑ t : Fin (k - 1),
          ((∑ d : γ, μ d)
            - ∑ d : γ, μ d * (if AuxArc hk R (t, d) (s, c) then (1 : ℝ) else 0)) := by
          rw [Finset.sum_sub_distrib]
          have hsumconst : (∑ t : Fin (k - 1), (∑ d : γ, μ d)) = m := by
            simp only [hμ.2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
            rfl
          rw [hsumconst]
    _ = ∑ t : Fin (k - 1), layerCrossInDefect (hk := hk) μ R s t c := by
          apply Finset.sum_congr rfl
          intro t _
          rw [hsplit t]

lemma layerCrossInDefect_eq_fcond_left {hk : 0 < k} {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {s t : Fin (k - 1)}
    (hts : t ≤ s) {c : γ} (hc : μ c ≠ 0) :
    layerCrossInDefect (hk := hk) μ R s t c
      = fcond μ R (layerPos hk t) (layerSuccPos hk s) (layerPos hk t) c := by
  classical
  have hne : layerPos hk t ≠ layerSuccPos hk s := by
    intro h
    have hv := congrArg Fin.val h
    simp [layerPos, layerSuccPos] at hv
    omega
  have hsum : layerCrossInDefect (hk := hk) μ R s t c
      = ∑ d : γ, μ d * badSlice R (layerPos hk t) (layerSuccPos hk s) c d := by
    unfold layerCrossInDefect badSlice
    apply Finset.sum_congr rfl
    intro d _
    rw [AuxArc]
    simp only [hts, if_true]
    by_cases h : ((c, d) ∈ R (layerPos hk t) (layerSuccPos hk s)) <;> simp [h]
  rw [hsum]
  have h := mul_fcond_left_eq_sum_badSlice (k := k) hμ R hne c
  exact (mul_left_cancel₀ hc h).symm

lemma layerCrossInDefect_eq_fcond_right {hk : 0 < k} {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {s t : Fin (k - 1)}
    (hst : s < t) {c : γ} (hc : μ c ≠ 0) :
    layerCrossInDefect (hk := hk) μ R s t c
      = fcond μ R (layerPos hk s) (layerSuccPos hk t) (layerSuccPos hk t) c := by
  classical
  have hne : layerPos hk s ≠ layerSuccPos hk t := by
    intro h
    have hv := congrArg Fin.val h
    simp [layerPos, layerSuccPos] at hv
    omega
  have hsum : layerCrossInDefect (hk := hk) μ R s t c
      = ∑ d : γ, μ d * badSlice R (layerPos hk s) (layerSuccPos hk t) d c := by
    unfold layerCrossInDefect badSlice
    apply Finset.sum_congr rfl
    intro d _
    have hnot : ¬ (t ≤ s) := by omega
    rw [AuxArc]
    simp only [hnot, if_false]
    by_cases h : ((d, c) ∈ R (layerPos hk s) (layerSuccPos hk t)) <;> simp [h]
  rw [hsum]
  have h := mul_fcond_right_eq_sum_badSlice (k := k) hμ R hne c
  exact (mul_left_cancel₀ hc h).symm

lemma sum_crossIn_left_eq_fcond_left_all {hk : 0 < k} {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {c : γ} (hc : μ c ≠ 0) :
    (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if t ≤ s then layerCrossInDefect (hk := hk) μ R s t c else 0)
      = ∑ i : Fin k, ∑ j : Fin k,
          if i < j then fcond μ R i j i c else 0 := by
  classical
  have hL : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if t ≤ s then layerCrossInDefect (hk := hk) μ R s t c else 0)
      = ∑ p ∈ (Finset.univ : Finset (Fin (k - 1) × Fin (k - 1))).filter
            (fun p => p.2 ≤ p.1),
          fcond μ R (layerPos hk p.2) (layerSuccPos hk p.1) (layerPos hk p.2) c := by
    have hprod : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if t ≤ s then layerCrossInDefect (hk := hk) μ R s t c else 0)
        = ∑ p : Fin (k - 1) × Fin (k - 1),
            if p.2 ≤ p.1 then layerCrossInDefect (hk := hk) μ R p.1 p.2 c else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hprod]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    have hle : p.2 ≤ p.1 := (Finset.mem_filter.mp hp).2
    exact layerCrossInDefect_eq_fcond_left hμ R hle hc
  have hR : (∑ i : Fin k, ∑ j : Fin k,
          if i < j then fcond μ R i j i c else 0)
      = ∑ q ∈ (Finset.univ : Finset (Fin k × Fin k)).filter (fun q => q.1 < q.2),
          fcond μ R q.1 q.2 q.1 c := by
    have hprod : (∑ i : Fin k, ∑ j : Fin k,
        if i < j then fcond μ R i j i c else 0)
        = ∑ q : Fin k × Fin k, if q.1 < q.2 then fcond μ R q.1 q.2 q.1 c else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hprod, ← Finset.sum_filter]
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ => (layerPos hk p.2, layerSuccPos hk p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hp' := hp
    simp only [Fin.le_def] at hp ⊢
    unfold layerPos layerSuccPos
    simp only [Fin.lt_def, Fin.val_mk]
    omega
  · intro p hp q hq hpq
    have h1 : layerPos hk p.2 = layerPos hk q.2 := congrArg Prod.fst hpq
    have h2 : layerSuccPos hk p.1 = layerSuccPos hk q.1 := congrArg Prod.snd hpq
    rw [Prod.mk.injEq]
    constructor
    · exact Fin.ext (by
        have h2v := congrArg Fin.val h2
        simp [layerSuccPos] at h2v
        omega)
    · exact Fin.ext (by simpa [layerPos] using congrArg Fin.val h1)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hi : q.1.val < k - 1 := by
      have := q.2.isLt
      have := q.2.isLt
      have := hq
      omega
    have hj : q.2.val - 1 < k - 1 := by
      have := q.2.isLt
      omega
    refine ⟨(⟨q.2.val - 1, hj⟩, ⟨q.1.val, hi⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.mk_le_mk]
      have := hq
      omega
    · apply Prod.ext
      · apply Fin.ext; rfl
      · apply Fin.ext
        unfold layerSuccPos
        simp
        omega
  · intro p _
    rfl

lemma sum_crossIn_right_eq_fcond_right_nonsucc {hk : 0 < k} {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {c : γ} (hc : μ c ≠ 0) :
    (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if s < t then layerCrossInDefect (hk := hk) μ R s t c else 0)
      = ∑ i : Fin k, ∑ j : Fin k,
          if i.val + 1 < j.val then fcond μ R i j j c else 0 := by
  classical
  have hL : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if s < t then layerCrossInDefect (hk := hk) μ R s t c else 0)
      = ∑ p ∈ (Finset.univ : Finset (Fin (k - 1) × Fin (k - 1))).filter
            (fun p => p.1 < p.2),
          fcond μ R (layerPos hk p.1) (layerSuccPos hk p.2) (layerSuccPos hk p.2) c := by
    have hprod : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if s < t then layerCrossInDefect (hk := hk) μ R s t c else 0)
        = ∑ p : Fin (k - 1) × Fin (k - 1),
            if p.1 < p.2 then layerCrossInDefect (hk := hk) μ R p.1 p.2 c else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hprod, ← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact layerCrossInDefect_eq_fcond_right hμ R hlt hc
  have hR : (∑ i : Fin k, ∑ j : Fin k,
          if i.val + 1 < j.val then fcond μ R i j j c else 0)
      = ∑ q ∈ (Finset.univ : Finset (Fin k × Fin k)).filter
            (fun q => q.1.val + 1 < q.2.val),
          fcond μ R q.1 q.2 q.2 c := by
    have hprod : (∑ i : Fin k, ∑ j : Fin k,
        if i.val + 1 < j.val then fcond μ R i j j c else 0)
        = ∑ q : Fin k × Fin k,
            if q.1.val + 1 < q.2.val then fcond μ R q.1 q.2 q.2 c else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hprod, ← Finset.sum_filter]
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ => (layerPos hk p.1, layerSuccPos hk p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    have hp' := hp
    simp only [Fin.lt_def] at hp ⊢
    unfold layerPos layerSuccPos
    simp only [Fin.val_mk]
    omega
  · intro p hp q hq hpq
    have h1 : layerPos hk p.1 = layerPos hk q.1 := congrArg Prod.fst hpq
    have h2 : layerSuccPos hk p.2 = layerSuccPos hk q.2 := congrArg Prod.snd hpq
    rw [Prod.mk.injEq]
    constructor
    · exact Fin.ext (by simpa [layerPos] using congrArg Fin.val h1)
    · exact Fin.ext (by
        have h2v := congrArg Fin.val h2
        simp [layerSuccPos] at h2v
        omega)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hi : q.1.val < k - 1 := by
      have := q.2.isLt
      have := hq
      omega
    have hj : q.2.val - 1 < k - 1 := by
      have := q.2.isLt
      omega
    refine ⟨(⟨q.1.val, hi⟩, ⟨q.2.val - 1, hj⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simp only [Fin.mk_lt_mk]
      have := hq
      omega
    · apply Prod.ext
      · apply Fin.ext; rfl
      · apply Fin.ext
        unfold layerSuccPos
        simp
        omega
  · intro p _
    rfl

lemma sum_layerGOut_eq_fcond_adjacent_right {hk : 0 < k} {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) {c : γ} (hc : μ c ≠ 0) :
    (∑ s : Fin (k - 1), layerGOut hk μ R s c)
      = ∑ i : Fin k, ∑ j : Fin k,
          if i.val + 1 = j.val then fcond μ R i j j c else 0 := by
  classical
  have hL : (∑ s : Fin (k - 1), layerGOut hk μ R s c)
      = ∑ s ∈ (Finset.univ : Finset (Fin (k - 1))),
          fcond μ R (layerPos hk s) (layerSuccPos hk s) (layerSuccPos hk s) c := by
    apply Finset.sum_congr rfl
    intro s _
    exact layerGOut_eq_fcond_succ hk hμ R s hc
  have hR : (∑ i : Fin k, ∑ j : Fin k,
          if i.val + 1 = j.val then fcond μ R i j j c else 0)
      = ∑ q ∈ (Finset.univ : Finset (Fin k × Fin k)).filter
            (fun q => q.1.val + 1 = q.2.val),
          fcond μ R q.1 q.2 q.2 c := by
    have hprod : (∑ i : Fin k, ∑ j : Fin k,
        if i.val + 1 = j.val then fcond μ R i j j c else 0)
        = ∑ q : Fin k × Fin k,
            if q.1.val + 1 = q.2.val then fcond μ R q.1 q.2 q.2 c else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hprod, ← Finset.sum_filter]
  rw [hL, hR]
  refine Finset.sum_bij (fun s _ => (layerPos hk s, layerSuccPos hk s)) ?_ ?_ ?_ ?_
  · intro s _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    unfold layerPos layerSuccPos
    simp
  · intro s _ t _ hst
    have h1 : layerPos hk s = layerPos hk t := congrArg Prod.fst hst
    have h1v := congrArg Fin.val h1
    apply Fin.ext
    simpa [layerPos] using h1v
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hi : q.1.val < k - 1 := by
      have := q.1.isLt
      have := q.2.isLt
      have := hq
      omega
    refine ⟨⟨q.1.val, hi⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · apply Prod.ext
      · apply Fin.ext; rfl
      · apply Fin.ext
        unfold layerSuccPos
        simp
        omega
  · intro s _
    rfl

lemma sum_layerBracketIn_eq_incidence {hk : 0 < k} (hk2 : 2 ≤ k)
    {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ) {c : γ} (hc : μ c ≠ 0) :
    (∑ s : Fin (k - 1),
        (layerGOut hk μ R s c
          + ((k - 1 : ℕ) : ℝ) *
              gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c)))
      = ∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0 := by
  classical
  let m : ℝ := ((k - 1 : ℕ) : ℝ)
  let C : ℝ := ∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
    if t ≤ s then layerCrossInDefect (hk := hk) μ R s t c else 0
  let D : ℝ := ∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
    if s < t then layerCrossInDefect (hk := hk) μ R s t c else 0
  let LeftAll : ℝ := ∑ i : Fin k, ∑ j : Fin k,
    if i < j then fcond μ R i j i c else 0
  let RightAll : ℝ := ∑ i : Fin k, ∑ j : Fin k,
    if i < j then fcond μ R i j j c else 0
  let AdjR : ℝ := ∑ i : Fin k, ∑ j : Fin k,
    if i.val + 1 = j.val then fcond μ R i j j c else 0
  let NonsuccR : ℝ := ∑ i : Fin k, ∑ j : Fin k,
    if i.val + 1 < j.val then fcond μ R i j j c else 0
  have hcrosssplit : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
      layerCrossInDefect (hk := hk) μ R s t c) = C + D := by
    calc
      (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
          layerCrossInDefect (hk := hk) μ R s t c)
          = ∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
              ((if t ≤ s then layerCrossInDefect (hk := hk) μ R s t c else 0)
                + (if s < t then layerCrossInDefect (hk := hk) μ R s t c else 0)) := by
            apply Finset.sum_congr rfl
            intro s _
            apply Finset.sum_congr rfl
            intro t _
            by_cases hts : t ≤ s
            · have hst : ¬ s < t := not_lt.mpr hts
              simp [hts, hst]
            · have hst : s < t := lt_of_not_ge hts
              simp [hts, hst]
      _ = C + D := by
            simp only [Finset.sum_add_distrib]
            rfl
  have hrightsplit : RightAll = AdjR + NonsuccR := by
    calc
      RightAll = ∑ i : Fin k, ∑ j : Fin k,
          ((if i.val + 1 = j.val then fcond μ R i j j c else 0)
            + (if i.val + 1 < j.val then fcond μ R i j j c else 0)) := by
          dsimp [RightAll]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          by_cases hij : i < j
          · have hle : i.val + 1 ≤ j.val := by
              have := hij
              simp only [Fin.lt_def] at this
              omega
            rcases lt_or_eq_of_le hle with hlt | heq
            · have hne : ¬ i.val + 1 = j.val := by omega
              simp [hij, hne, hlt]
            · have hnot : ¬ i.val + 1 < j.val := by omega
              simp [hij, heq, hnot]
          · have hle : ¬ i.val + 1 ≤ j.val := by
              intro h
              apply hij
              simp only [Fin.lt_def]
              omega
            have hnot1 : i.val + 1 ≠ j.val := by omega
            have hnot2 : ¬ i.val + 1 < j.val := by omega
            simp [hij, hnot1, hnot2]
      _ = AdjR + NonsuccR := by
          simp only [Finset.sum_add_distrib]
          rfl
  have hER : (∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
      = LeftAll + RightAll := by
    calc
      (∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
          = ∑ i : Fin k, ∑ j : Fin k,
              ((if i < j then fcond μ R i j i c else 0)
                + (if i < j then fcond μ R i j j c else 0)) := by
            apply Finset.sum_congr rfl
            intro i _
            apply Finset.sum_congr rfl
            intro j _
            by_cases h : i < j <;> simp [h]
      _ = LeftAll + RightAll := by
            simp only [Finset.sum_add_distrib]
            rfl
  have hAdjR : (∑ s : Fin (k - 1), layerGOut hk μ R s c) = AdjR := by
    dsimp [AdjR]
    exact sum_layerGOut_eq_fcond_adjacent_right hμ R hc
  have hC : C = LeftAll := by
    dsimp [C, LeftAll]
    exact sum_crossIn_left_eq_fcond_left_all hμ R hc
  have hD : D = NonsuccR := by
    dsimp [D, NonsuccR]
    exact sum_crossIn_right_eq_fcond_right_nonsucc hμ R hc
  calc
    (∑ s : Fin (k - 1),
        (layerGOut hk μ R s c
          + ((k - 1 : ℕ) : ℝ) *
              gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c)))
        = (∑ s : Fin (k - 1), layerGOut hk μ R s c)
          + ∑ s : Fin (k - 1), m *
              gIn (layerMeasure μ (uniformLayerWeight k)) (AuxArc hk R) (s, c) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ s : Fin (k - 1), layerGOut hk μ R s c)
          + ∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
              layerCrossInDefect (hk := hk) μ R s t c := by
          congr 1
          apply Finset.sum_congr rfl
          intro s _
          exact m_mul_gIn_eq_sum_layerCrossInDefect hk2 hμ R s c
    _ = AdjR + (C + D) := by rw [hAdjR, hcrosssplit]
    _ = AdjR + (LeftAll + NonsuccR) := by rw [hC, hD]
    _ = (AdjR + NonsuccR) + LeftAll := by ring
    _ = RightAll + LeftAll := by rw [← hrightsplit]
    _ = ∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0 := by
          rw [add_comm RightAll LeftAll, ← hER]

end UniformTuran
