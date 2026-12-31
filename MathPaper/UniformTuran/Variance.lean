import MathPaper.UniformTuran.MixedLayers

/-!
# The two-layer variance estimate

We apply the support-aware one-variance lemma to the equal mixture of two
layers.  This gives the `Z_{sr}` estimate of Section 3 of the paper.
-/

namespace UniformTuran

open Finset

section LayerPositions

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma layerPos_lt_layerSucc {k : ℕ} (hk : 0 < k) (s : Fin (k - 1)) :
    layerPos hk s < layerSuccPos hk s := by
  rw [Fin.lt_def]
  simp [layerPos, layerSuccPos]

lemma layerPos_lt_layerSucc_of_lt {k : ℕ} (hk : 0 < k)
    {s r : Fin (k - 1)} (hsr : s < r) :
    layerPos hk s < layerSuccPos hk r := by
  rw [Fin.lt_def]
  simp [layerPos, layerSuccPos]
  have h := hsr
  rw [Fin.lt_def] at h
  omega

lemma eq_left_or_right_of_twoLayerWeight_ne_zero {k : ℕ}
    {s r t : Fin (k - 1)} (ht : twoLayerWeight s r t ≠ 0) : t = s ∨ t = r := by
  unfold twoLayerWeight at ht
  by_cases hts : t = s
  · exact Or.inl hts
  · by_cases htr : t = r
    · exact Or.inr htr
    · simp [hts, htr] at ht

end LayerPositions

section TwoLayerVariance

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma wOut_le_one_sub_of_loopless {V : Type*} [Fintype V] [DecidableEq V]
    {ν : V → ℝ} (hν : IsProbability ν) {arc : V → V → Prop}
    (hloop : ∀ v, ¬ arc v v) (x : V) :
    wOut ν arc x ≤ 1 - ν x := by
  classical
  unfold wOut
  calc
    (∑ y : V, ν y * (if arc x y then (1 : ℝ) else 0))
        ≤ ∑ y : V, (if y = x then (0 : ℝ) else ν y) := by
          apply Finset.sum_le_sum
          intro y _
          by_cases hy : y = x
          · subst y
            simp [hloop x]
          · rw [if_neg hy]
            by_cases ha : arc x y
            · simp [ha]
            · simp [ha, hν.1 y]
    _ = 1 - ν x := by
          have hsub : (∑ y : V, (if y = x then (0 : ℝ) else ν y))
              = ∑ y : V, (ν y - if y = x then ν y else 0) := by
            apply Finset.sum_congr rfl
            intro y _
            by_cases hy : y = x <;> simp [hy]
          rw [hsub, Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp [hν.2]

lemma wIn_le_one_sub_of_loopless {V : Type*} [Fintype V] [DecidableEq V]
    {ν : V → ℝ} (hν : IsProbability ν) {arc : V → V → Prop}
    (hloop : ∀ v, ¬ arc v v) (x : V) :
    wIn ν arc x ≤ 1 - ν x := by
  have h : wIn ν arc x = wOut ν (fun a b => arc b a) x := rfl
  rw [h]
  exact wOut_le_one_sub_of_loopless hν (arc := fun a b => arc b a) hloop x

lemma expectColor_nonneg_of_support {V : Type*} [Fintype V]
    {ν : V → ℝ} (hν : ∀ v, 0 ≤ ν v) {g : V → ℝ}
    (hg : ∀ v, ν v ≠ 0 → 0 ≤ g v) :
    0 ≤ expectColor ν g := by
  unfold expectColor
  apply Finset.sum_nonneg
  intro v _
  by_cases hv : ν v = 0
  · simp [hv]
  · exact mul_nonneg (hν v) (hg v hv)

/-- Cauchy--Schwarz in Titu's form gives
`1 ≤ E[g] * E[g⁻¹]` for a probability law and a positive function on its
support. -/
lemma one_le_expectColor_mul_expectColor_inv {V : Type*} [Fintype V] [DecidableEq V]
    {ν : V → ℝ} (hν : IsProbability ν) {g : V → ℝ}
    (hg : ∀ v, ν v ≠ 0 → 0 < g v) :
    1 ≤ expectColor ν g * expectColor ν (fun v => (g v)⁻¹) := by
  classical
  let S : Finset V := Finset.univ.filter (fun v => ν v ≠ 0)
  have hS_sum : (∑ v ∈ S, ν v) = 1 := by
    rw [Finset.sum_filter]
    have hcong : ∀ v : V, (if ν v ≠ 0 then ν v else 0) = ν v := by
      intro v
      by_cases hv : ν v = 0
      · simp [hv]
      · simp [hv]
    simp_rw [hcong]
    exact hν.2
  have hden : (∑ v ∈ S, ν v * g v) = expectColor ν g := by
    unfold expectColor
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : ν v = 0 <;> simp [hv]
  have hR : (∑ v ∈ S, (ν v) ^ 2 / (ν v * g v))
      = expectColor ν (fun v => (g v)⁻¹) := by
    unfold expectColor
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : ν v = 0
    · simp [hv]
    · have hgv := hg v hv
      rw [if_pos hv]
      field_simp [hv, hgv.ne']
  have hden_pos : 0 < ∑ v ∈ S, ν v * g v := by
    rw [hden]
    have hex : ∃ v, ν v ≠ 0 := by
      by_contra h
      push_neg at h
      have hs := hν.2
      simp [h] at hs
    obtain ⟨v, hv⟩ := hex
    have hνv_pos : 0 < ν v := by
      rcases (hν.1 v).lt_or_eq with hlt | heq
      · exact hlt
      · exact absurd heq.symm hv
    have hgv := hg v hv
    have htermpos : 0 < ν v * g v := mul_pos hνv_pos hgv
    have hnonneg : ∀ u : V, 0 ≤ ν u * g u := by
      intro u
      by_cases hu : ν u = 0
      · simp [hu]
      · exact mul_nonneg (hν.1 u) (hg u hu).le
    have hle := Finset.single_le_sum (s := Finset.univ) (f := fun u => ν u * g u)
      (fun u _ => hnonneg u) (Finset.mem_univ v)
    unfold expectColor at *
    linarith
  have htitu := sq_sum_div_le_sum_sq_div (s := S) (f := fun v => ν v)
    (g := fun v => ν v * g v) (by
      intro v hv
      rw [Finset.mem_filter] at hv
      have hνv : ν v ≠ 0 := hv.2
      have hνv_pos : 0 < ν v := by
        rcases (hν.1 v).lt_or_eq with hlt | heq
        · exact hlt
        · exact absurd heq.symm hνv
      exact mul_pos hνv_pos (hg v hνv))
  have hden' : (∑ v ∈ S, ν v * g v) = expectColor ν g := hden
  have hfrac : (1 : ℝ) / expectColor ν g ≤ expectColor ν (fun v => (g v)⁻¹) := by
    simpa [hS_sum, hden', hR] using htitu
  have hden_pos' : 0 < expectColor ν g := by simpa [← hden] using hden_pos
  have := (div_le_iff₀ hden_pos').mp hfrac
  simpa [mul_comm] using this

lemma min_one_sub_one_sub_eq_one_sub_max (a b : ℝ) :
    min (1 - a) (1 - b) = 1 - max a b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    have h' : 1 - b ≤ 1 - a := by linarith
    rw [min_eq_right h']
  · rw [max_eq_left h]
    have h' : 1 - a ≤ 1 - b := by linarith
    rw [min_eq_left h']

/-- Bound on the two-layer variance `Z_{sr}`.  Positivity of the mixed
defects is kept as a hypothesis here; it is the only part of Section 3 not
yet derived from the weighted Turán inequality in this file. -/
theorem twoLayer_variance
    {k : ℕ} (hk : 0 < k) {γ : Type*} [Fintype γ] [DecidableEq γ]
    {q : ℕ} (hq : 0 < q) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {s r : Fin (k - 1)} (hsr : s < r)
    (hloop : AuxLoopless hk R) (hTfree : AuxTFree hk R (q + 1))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ (i j : Fin k) (v : Fin k), i < j → (v = i ∨ v = j) → ∀ a,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    let h : ℝ := (q : ℝ)⁻¹
    let η : ℝ := (delta μ R (layerPos hk s) (layerSuccPos hk s)
        + delta μ R (layerPos hk r) (layerSuccPos hk r)
        + 2 * delta μ R (layerPos hk s) (layerSuccPos hk r)) / 4 - h
    0 ≤ η ∧
      expectColor (layerMeasure μ (twoLayerWeight s r))
          (fun x => (gOut (layerMeasure μ (twoLayerWeight s r)) (AuxArc hk R) x - h) ^ 2)
        + expectColor (layerMeasure μ (twoLayerWeight s r))
          (fun x => (gIn (layerMeasure μ (twoLayerWeight s r)) (AuxArc hk R) x - h) ^ 2)
        ≤ 4 * M * η := by
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ (twoLayerWeight s r)
  let arc : Fin (k - 1) × γ → Fin (k - 1) × γ → Prop := AuxArc hk R
  let h : ℝ := (q : ℝ)⁻¹
  let η : ℝ := (delta μ R (layerPos hk s) (layerSuccPos hk s)
      + delta μ R (layerPos hk r) (layerSuccPos hk r)
      + 2 * delta μ R (layerPos hk s) (layerSuccPos hk r)) / 4 - h
  have hνprob : IsProbability ν := by
    dsimp [ν]
    exact layerMeasure_isProbability hμ
      (twoLayerWeight_isProbability (ne_of_lt hsr))
  have hh : 0 ≤ h := by
    dsimp [h]
    positivity
  have hEplus : expectColor ν (fun x => gOut ν arc x) = h + η := by
    dsimp [ν, arc, h, η]
    rw [expect_gOut_twoLayer_eq hk hμ R hsr]
    ring
  have hEminus : expectColor ν (fun x => gIn ν arc x) = h + η := by
    dsimp [ν, arc, h, η]
    rw [expect_gIn_twoLayer_eq hk hμ R hsr]
    ring
  have hmin_per : ∀ x, min (gOut ν arc x) (gIn ν arc x)
      = 1 - max (wOut ν arc x) (wIn ν arc x) := by
    intro x
    dsimp [gOut, gIn]
    exact min_one_sub_one_sub_eq_one_sub_max _ _
  have hT : ¬ ∃ f : Fin (q + 1) → Fin (k - 1) × γ, Function.Injective f ∧
      ∀ i j : Fin (q + 1), i < j → arc (f i) (f j) := by
    simpa [arc, AuxTFree, HasTransitiveTournament] using hTfree
  have hturan := directed_turan_weighted hνprob hq hloop hT
  have hEinv_le : expectColor ν
      (fun x => (min (gOut ν arc x) (gIn ν arc x))⁻¹) ≤ (q : ℝ) := by
    calc
      expectColor ν (fun x => (min (gOut ν arc x) (gIn ν arc x))⁻¹)
          = ∑ x, ν x * (1 - max (wOut ν arc x) (wIn ν arc x))⁻¹ := by
            unfold expectColor
            apply Finset.sum_congr rfl
            intro x _
            congr 1
            simpa using hmin_per x
      _ ≤ (q : ℝ) := hturan
  have hInv : expectColor ν
      (fun x => (min (gOut ν arc x) (gIn ν arc x))⁻¹) * h ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hEinv_le hh
    have hqh : (q : ℝ) * h = 1 := by
      dsimp [h]
      field_simp
    linarith
  have hOut_bound : ∀ x, ν x ≠ 0 → gOut ν arc x ≤ M := by
    intro x hx
    rcases x with ⟨t, a⟩
    have hμa : μ a ≠ 0 := by
      intro h0
      apply hx
      simp [ν, layerMeasure, h0]
    have htw : twoLayerWeight s r t ≠ 0 := by
      intro h0
      apply hx
      simp [ν, layerMeasure, h0]
    rcases eq_left_or_right_of_twoLayerWeight_ne_zero htw with hts | htr
    · subst t
      dsimp [ν, arc]
      rw [gOut_twoLayer_left hk hμ R hsr hμa]
      have h1 : layerGOut hk μ R s a ≤ M := by
        rw [← fcond_succ_right_eq hk hμ R s hμa]
        exact hbound (layerPos hk s) (layerSuccPos hk s) (layerSuccPos hk s)
          (layerPos_lt_layerSucc hk s) (Or.inr rfl) a hμa
      have h2 := hbound (layerPos hk s) (layerSuccPos hk r) (layerSuccPos hk r)
        (layerPos_lt_layerSucc_of_lt hk hsr) (Or.inr rfl) a hμa
      linarith
    · subst t
      dsimp [ν, arc]
      rw [gOut_twoLayer_right hk hμ R hsr hμa]
      have h1 : layerGOut hk μ R r a ≤ M := by
        rw [← fcond_succ_right_eq hk hμ R r hμa]
        exact hbound (layerPos hk r) (layerSuccPos hk r) (layerSuccPos hk r)
          (layerPos_lt_layerSucc hk r) (Or.inr rfl) a hμa
      have h2 := hbound (layerPos hk s) (layerSuccPos hk r) (layerPos hk s)
        (layerPos_lt_layerSucc_of_lt hk hsr) (Or.inl rfl) a hμa
      linarith
  have hIn_bound : ∀ x, ν x ≠ 0 → gIn ν arc x ≤ M := by
    intro x hx
    rcases x with ⟨t, a⟩
    have hμa : μ a ≠ 0 := by
      intro h0
      apply hx
      simp [ν, layerMeasure, h0]
    have htw : twoLayerWeight s r t ≠ 0 := by
      intro h0
      apply hx
      simp [ν, layerMeasure, h0]
    rcases eq_left_or_right_of_twoLayerWeight_ne_zero htw with hts | htr
    · subst t
      dsimp [ν, arc]
      rw [gIn_twoLayer_left hk hμ R hsr hμa]
      have h1 : layerGIn hk μ R s a ≤ M := by
        rw [← fcond_succ_left_eq hk hμ R s hμa]
        exact hbound (layerPos hk s) (layerSuccPos hk s) (layerPos hk s)
          (layerPos_lt_layerSucc hk s) (Or.inl rfl) a hμa
      have h2 := hbound (layerPos hk s) (layerSuccPos hk r) (layerSuccPos hk r)
        (layerPos_lt_layerSucc_of_lt hk hsr) (Or.inr rfl) a hμa
      linarith
    · subst t
      dsimp [ν, arc]
      rw [gIn_twoLayer_right hk hμ R hsr hμa]
      have h1 : layerGIn hk μ R r a ≤ M := by
        rw [← fcond_succ_left_eq hk hμ R r hμa]
        exact hbound (layerPos hk r) (layerSuccPos hk r) (layerPos hk r)
          (layerPos_lt_layerSucc hk r) (Or.inl rfl) a hμa
      have h2 := hbound (layerPos hk s) (layerSuccPos hk r) (layerPos hk s)
        (layerPos_lt_layerSucc_of_lt hk hsr) (Or.inl rfl) a hμa
      linarith
  let xfun : Fin (k - 1) × γ → ℝ := fun x =>
    min (gOut ν arc x) (gIn ν arc x)
  have hxdef : ∀ x, xfun x = min (gOut ν arc x) (gIn ν arc x) := fun _ => rfl
  have hxpos' : ∀ x, ν x ≠ 0 → 0 < xfun x := by
    intro x hx
    have hνx_pos : 0 < ν x := by
      rcases (hνprob.1 x).lt_or_eq with hlt | heq
      · exact hlt
      · exact absurd heq.symm hx
    have hloopArc : ∀ y, ¬ arc y y := by
      intro y
      exact hloop y
    have hout := wOut_le_one_sub_of_loopless hνprob hloopArc x
    have hin := wIn_le_one_sub_of_loopless hνprob hloopArc x
    dsimp [xfun, gOut, gIn]
    apply lt_min
    · linarith [hout, hνx_pos]
    · linarith [hin, hνx_pos]
  have hInv' : expectColor ν (fun x => (xfun x)⁻¹) * h ≤ 1 := by
    dsimp [xfun]
    exact hInv
  have hprod := one_le_expectColor_mul_expectColor_inv hνprob hxpos'
  have hEx_nonneg : 0 ≤ expectColor ν xfun :=
    expectColor_nonneg_of_support hνprob.1 (fun x hx => (hxpos' x hx).le)
  have hEx' : h ≤ expectColor ν xfun := by
    calc
      h = 1 * h := by ring
      _ ≤ (expectColor ν xfun * expectColor ν (fun x => (xfun x)⁻¹)) * h :=
        mul_le_mul_of_nonneg_right hprod hh
      _ = expectColor ν xfun *
          (expectColor ν (fun x => (xfun x)⁻¹) * h) := by ring
      _ ≤ expectColor ν xfun * 1 :=
        mul_le_mul_of_nonneg_left hInv' hEx_nonneg
      _ = expectColor ν xfun := by ring
  have hmain := one_variance_on_support hνprob (gplus := fun x => gOut ν arc x)
    (gminus := fun x => gIn ν arc x) (x := xfun) (M := M) (h := h) (η := η)
    hxdef hxpos' hOut_bound hIn_bound hM hh hEx' hInv' hEplus hEminus
  simpa [ν, arc, h, η] using hmain

end TwoLayerVariance

end UniformTuran
