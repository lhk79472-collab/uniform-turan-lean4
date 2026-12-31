import MathPaper.UniformTuran.Variance

/-!
# The one-layer variance estimate

This is the `W_s ≤ 4 M a_s` estimate of Section 3 of the paper, obtained
from the support-aware one-variance lemma applied to a single layer.
-/

namespace UniformTuran

open Finset

section SingleLayer

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

noncomputable def singleLayerWeight (s : Fin (k - 1)) : Fin (k - 1) → ℝ :=
  fun t => if t = s then 1 else 0

lemma singleLayerWeight_isProbability (s : Fin (k - 1)) :
    IsProbability (singleLayerWeight s) := by
  constructor
  · intro t
    unfold singleLayerWeight
    split_ifs <;> norm_num
  · unfold singleLayerWeight
    rw [Finset.sum_ite_eq']
    simp

lemma wOut_singleLayer {k : ℕ} (hk : 0 < k) (μ : γ → ℝ)
    (R : PairRelations k γ) (s : Fin (k - 1)) (a : γ) :
    wOut (layerMeasure μ (singleLayerWeight s)) (AuxArc hk R) (s, a)
      = layerOut hk μ R s a := by
  rw [wOut_layerMeasure_eq hk]
  calc
    (∑ t : Fin (k - 1), singleLayerWeight s t * crossOut hk μ R s t a)
        = ∑ t : Fin (k - 1),
            (if t = s then crossOut hk μ R s t a else 0) := by
          apply Finset.sum_congr rfl
          intro t _
          unfold singleLayerWeight
          split_ifs <;> simp
    _ = crossOut hk μ R s s a := by rw [Finset.sum_ite_eq']; simp
    _ = layerOut hk μ R s a := crossOut_self hk μ R s a

lemma wIn_singleLayer {k : ℕ} (hk : 0 < k) (μ : γ → ℝ)
    (R : PairRelations k γ) (s : Fin (k - 1)) (a : γ) :
    wIn (layerMeasure μ (singleLayerWeight s)) (AuxArc hk R) (s, a)
      = layerIn hk μ R s a := by
  rw [wIn_layerMeasure_eq hk]
  calc
    (∑ t : Fin (k - 1), singleLayerWeight s t * crossIn hk μ R s t a)
        = ∑ t : Fin (k - 1),
            (if t = s then crossIn hk μ R s t a else 0) := by
          apply Finset.sum_congr rfl
          intro t _
          unfold singleLayerWeight
          split_ifs <;> simp
    _ = crossIn hk μ R s s a := by rw [Finset.sum_ite_eq']; simp
    _ = layerIn hk μ R s a := crossIn_self hk μ R s a

lemma expectColor_singleLayerWeight {k : ℕ} (s : Fin (k - 1))
    (μ : γ → ℝ) (f : Fin (k - 1) × γ → ℝ) :
    expectColor (layerMeasure μ (singleLayerWeight s)) f
      = expectColor μ (fun a => f (s, a)) := by
  rw [expectColor_layerMeasure]
  have h : ∀ t : Fin (k - 1),
      singleLayerWeight s t * expectColor μ (fun a => f (t, a))
        = if t = s then expectColor μ (fun a => f (t, a)) else 0 := by
    intro t
    unfold singleLayerWeight
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_ite_eq']
  simp

/-- The one-layer variance estimate `W_s ≤ 4 M a_s`. -/
theorem oneLayer_variance
    {k : ℕ} (hk : 0 < k) {γ : Type*} [Fintype γ] [DecidableEq γ]
    {q : ℕ} (hq : 0 < q) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (s : Fin (k - 1))
    (hloop : AuxLoopless hk R) (hTfree : AuxTFree hk R (q + 1))
    {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ (i j : Fin k) (v : Fin k), i < j → (v = i ∨ v = j) → ∀ a,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    let h : ℝ := (q : ℝ)⁻¹
    let a_s : ℝ := delta μ R (layerPos hk s) (layerSuccPos hk s) - h
    0 ≤ a_s ∧
      expectColor μ (fun a => (layerGOut hk μ R s a - h) ^ 2)
        + expectColor μ (fun a => (layerGIn hk μ R s a - h) ^ 2)
        ≤ 4 * M * a_s := by
  let w : Fin (k - 1) → ℝ := singleLayerWeight s
  let ν : Fin (k - 1) × γ → ℝ := layerMeasure μ w
  let arc : Fin (k - 1) × γ → Fin (k - 1) × γ → Prop := AuxArc hk R
  let h : ℝ := (q : ℝ)⁻¹
  let a_s : ℝ := delta μ R (layerPos hk s) (layerSuccPos hk s) - h
  have hνprob : IsProbability ν := layerMeasure_isProbability hμ
    (singleLayerWeight_isProbability s)
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hgo : expectColor ν (fun x => gOut ν arc x)
      = expectColor μ (fun a => layerGOut hk μ R s a) := by
    dsimp [ν, w, arc]
    rw [expectColor_singleLayerWeight]
    apply expectColor_congr_on_support
    intro a _
    unfold gOut
    rw [wOut_singleLayer hk μ R s a]
    unfold layerGOut
    rfl
  have hgi : expectColor ν (fun x => gIn ν arc x)
      = expectColor μ (fun a => layerGIn hk μ R s a) := by
    dsimp [ν, w, arc]
    rw [expectColor_singleLayerWeight]
    apply expectColor_congr_on_support
    intro a _
    unfold gIn
    rw [wIn_singleLayer hk μ R s a]
    unfold layerGIn
    rfl
  have hEplus : expectColor ν (fun x => gOut ν arc x) = h + a_s := by
    rw [hgo, ← delta_succ_eq_expect_layerGOut hk hμ R s]
    dsimp [h, a_s]
    ring
  have hEminus : expectColor ν (fun x => gIn ν arc x) = h + a_s := by
    rw [hgi, ← delta_succ_eq_expect_layerGIn hk hμ R s]
    dsimp [h, a_s]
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
      simp [ν, w, layerMeasure, h0]
    have hwt : singleLayerWeight s t ≠ 0 := by
      intro h0
      apply hx
      simp [ν, w, layerMeasure, h0]
    have hts : t = s := by
      by_contra hne
      apply hwt
      simp [singleLayerWeight, hne]
    subst t
    dsimp [ν, w, arc]
    rw [show gOut (layerMeasure μ (singleLayerWeight s)) (AuxArc hk R) (s, a)
        = layerGOut hk μ R s a by
      unfold gOut
      rw [wOut_singleLayer hk μ R s a]
      unfold layerGOut
      rfl]
    have h1 : layerGOut hk μ R s a ≤ M := by
      rw [← fcond_succ_right_eq hk hμ R s hμa]
      exact hbound (layerPos hk s) (layerSuccPos hk s) (layerSuccPos hk s)
        (layerPos_lt_layerSucc hk s) (Or.inr rfl) a hμa
    exact h1
  have hIn_bound : ∀ x, ν x ≠ 0 → gIn ν arc x ≤ M := by
    intro x hx
    rcases x with ⟨t, a⟩
    have hμa : μ a ≠ 0 := by
      intro h0
      apply hx
      simp [ν, w, layerMeasure, h0]
    have hwt : singleLayerWeight s t ≠ 0 := by
      intro h0
      apply hx
      simp [ν, w, layerMeasure, h0]
    have hts : t = s := by
      by_contra hne
      apply hwt
      simp [singleLayerWeight, hne]
    subst t
    dsimp [ν, w, arc]
    rw [show gIn (layerMeasure μ (singleLayerWeight s)) (AuxArc hk R) (s, a)
        = layerGIn hk μ R s a by
      unfold gIn
      rw [wIn_singleLayer hk μ R s a]
      unfold layerGIn
      rfl]
    have h1 : layerGIn hk μ R s a ≤ M := by
      rw [← fcond_succ_left_eq hk hμ R s hμa]
      exact hbound (layerPos hk s) (layerSuccPos hk s) (layerPos hk s)
        (layerPos_lt_layerSucc hk s) (Or.inl rfl) a hμa
    exact h1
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
    (gminus := fun x => gIn ν arc x) (x := xfun) (M := M) (h := h) (η := a_s)
    hxdef hxpos' hOut_bound hIn_bound hM hh hEx' hInv' hEplus hEminus
  have hsqout : expectColor ν (fun x => (gOut ν arc x - h) ^ 2)
      = expectColor μ (fun a => (layerGOut hk μ R s a - h) ^ 2) := by
    dsimp [ν, w, arc]
    rw [expectColor_singleLayerWeight]
    apply expectColor_congr_on_support
    intro a _
    unfold gOut
    rw [wOut_singleLayer hk μ R s a]
    unfold layerGOut
    rfl
  have hsqin : expectColor ν (fun x => (gIn ν arc x - h) ^ 2)
      = expectColor μ (fun a => (layerGIn hk μ R s a - h) ^ 2) := by
    dsimp [ν, w, arc]
    rw [expectColor_singleLayerWeight]
    apply expectColor_congr_on_support
    intro a _
    unfold gIn
    rw [wIn_singleLayer hk μ R s a]
    unfold layerGIn
    rfl
  have hmain' := hmain
  rw [hsqout, hsqin] at hmain'
  simpa [h, a_s] using hmain'

end SingleLayer

end UniformTuran
