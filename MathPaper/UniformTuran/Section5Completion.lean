import MathPaper.UniformTuran.LayerPartWeights
import MathPaper.UniformTuran.Construction

/-!
# Completing the crossing arcs of the Section 5 partition

From an arc-free partition `p` of the positive support we complete all arcs
between distinct parts.  The resulting pair relations are the label-map
relations of `labelAllowed`; in particular they preserve admissibility and do
not decrease the weighted density.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- Complete the crossing arcs of a partition `p` of the layers. -/
noncomputable def completedRel (p : Fin (k - 1) × γ → Fin q) : PairRelations k γ :=
  fun i j =>
    if hij : i < j then
      Finset.univ.filter (fun xy : γ × γ =>
        p (⟨j.val - 1, by omega⟩, xy.1) ≠ p (⟨i.val, by omega⟩, xy.2))
    else ∅

lemma mem_completedRel (p : Fin (k - 1) × γ → Fin q) {i j : Fin k} (hij : i < j)
    (x y : γ) :
    (x, y) ∈ completedRel p i j ↔
      p (⟨j.val - 1, by omega⟩, x) ≠ p (⟨i.val, by omega⟩, y) := by
  classical
  simp [completedRel, hij]

lemma auxArc_completedRel {hk : 0 < k} (p : Fin (k - 1) × γ → Fin q)
    (x y : Fin (k - 1) × γ) :
    AuxArc hk (completedRel p) x y ↔ p x ≠ p y := by
  classical
  by_cases hxy : x.1 ≤ y.1
  · rw [AuxArc, if_pos hxy]
    have hlt : layerPos hk x.1 < layerSuccPos hk y.1 := by
      unfold layerPos layerSuccPos
      simp only [Fin.lt_def]
      have := x.2
      omega
    rw [mem_completedRel p hlt (y.2) (x.2)]
    have h1 : (⟨(layerSuccPos hk y.1).val - 1, by omega⟩ : Fin (k - 1)) = y.1 := by
      apply Fin.ext
      unfold layerSuccPos
      simp
    have h2 : (⟨(layerPos hk x.1).val, by omega⟩ : Fin (k - 1)) = x.1 := by
      apply Fin.ext
      rfl
    rw [h1, h2]
    exact ne_comm
  · rw [AuxArc, if_neg hxy]
    have hlt : layerPos hk y.1 < layerSuccPos hk x.1 := by
      unfold layerPos layerSuccPos
      simp only [Fin.lt_def]
      omega
    rw [mem_completedRel p hlt (x.2) (y.2)]
    have h1 : (⟨(layerSuccPos hk x.1).val - 1, by omega⟩ : Fin (k - 1)) = x.1 := by
      apply Fin.ext
      unfold layerSuccPos
      simp
    have h2 : (⟨(layerPos hk y.1).val, by omega⟩ : Fin (k - 1)) = y.1 := by
      apply Fin.ext
      rfl
    rw [h1, h2]

lemma goodWord_completedRel_iff (p : Fin (k - 1) × γ → Fin q)
    (c : Fin k → γ) :
    GoodWord (completedRel p) c ↔
      ∀ (i j : Fin k) (hij : i < j),
        p (⟨j.val - 1, by omega⟩, c i) ≠ p (⟨i.val, by omega⟩, c j) := by
  classical
  constructor
  · intro h i j hij
    simpa [mem_completedRel p hij] using h i j hij
  · intro h i j hij
    simpa [mem_completedRel p hij] using h i j hij

lemma wordWeight_ne_zero_iff (μ : γ → ℝ) (c : Fin k → γ) :
    wordWeight μ c ≠ 0 ↔ ∀ i : Fin k, μ (c i) ≠ 0 := by
  classical
  unfold wordWeight
  rw [Finset.prod_ne_zero_iff]
  constructor
  · intro h i
    exact h i (Finset.mem_univ i)
  · intro h i _
    exact h i

lemma goodWord_completedRel_of_goodWord {hk : 0 < k}
    (R : PairRelations k γ) (p : Fin (k - 1) × γ → Fin q) (μ : γ → ℝ)
    (hfree : AuxArcFreeSupport (hk := hk) R μ q p)
    {c : Fin k → γ} (hc : GoodWord R c) (hpos : wordWeight μ c ≠ 0) :
    GoodWord (completedRel p) c := by
  classical
  intro i j hij
  have hi : i.val < k - 1 := by
    have := j.isLt
    have := hij
    simp only [Fin.lt_def] at this
    omega
  have hj : 1 ≤ j.val := by
    have := i.isLt
    have := hij
    simp only [Fin.lt_def] at this
    omega
  have hjm : j.val - 1 < k - 1 := by
    have := j.isLt
    omega
  let xi : Fin (k - 1) := ⟨i.val, hi⟩
  let xj : Fin (k - 1) := ⟨j.val - 1, hjm⟩
  let x : Fin (k - 1) × γ := (xi, c j)
  let y : Fin (k - 1) × γ := (xj, c i)
  have hle : xi ≤ xj := by
    simp only [xi, xj, Fin.le_def]
    have := hij
    simp only [Fin.lt_def] at this
    omega
  have hLP : layerPos hk xi = i := by
    apply Fin.ext
    rfl
  have hLS : layerSuccPos hk xj = j := by
    apply Fin.ext
    unfold layerSuccPos
    simp [xj]
    omega
  have harc : AuxArc hk R x y := by
    unfold AuxArc
    rw [if_pos hle]
    simp only [x, y]
    rw [hLP, hLS]
    exact hc i j hij
  have hμj : μ (c j) ≠ 0 := (wordWeight_ne_zero_iff μ c).mp hpos j
  have hμi : μ (c i) ≠ 0 := (wordWeight_ne_zero_iff μ c).mp hpos i
  have hne : p x ≠ p y := by
    intro hsame
    exact hfree x y hμj hμi hsame harc
  rw [mem_completedRel p hij]
  exact Ne.symm hne

lemma eventProb_completedRel_ge {hk : 0 < k} {μ : γ → ℝ}
    (hμnonneg : ∀ a, 0 ≤ μ a) (R : PairRelations k γ)
    (p : Fin (k - 1) × γ → Fin q)
    (hfree : AuxArcFreeSupport (hk := hk) R μ q p) :
    eventProb μ (GoodWord R) ≤ eventProb μ (GoodWord (completedRel p)) := by
  classical
  let P : (Fin k → γ) → Prop := GoodWord R
  let Q : (Fin k → γ) → Prop := GoodWord (completedRel p)
  have hsub : ∀ c, (P c ∧ wordWeight μ c ≠ 0) → Q c := by
    intro c hc
    exact goodWord_completedRel_of_goodWord R p μ hfree hc.1 hc.2
  have heq : eventProb μ (fun c => P c ∧ wordWeight μ c ≠ 0)
      = eventProb μ P := by
    unfold eventProb
    apply Finset.sum_congr rfl
    intro c _
    by_cases hp : P c
    · by_cases hw : wordWeight μ c = 0
      · simp [hp, hw]
      · simp [hp, hw]
    · simp [hp]
  have hle := eventProb_mono hμnonneg
    (P := fun c => P c ∧ wordWeight μ c ≠ 0) (Q := Q) hsub
  rwa [heq] at hle

end UniformTuran
