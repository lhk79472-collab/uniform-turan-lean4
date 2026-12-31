import MathPaper.UniformTuran.OperatorBound

/-!
# Fubini for two coordinates of a product law

We identify the word expectation of a function depending only on coordinates
`i,j` with the two-coordinate sum over the product law.  This connects the
`pairIntegral` operator bound to `expectWord` and `centeredBad`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The coordinates other than `i` and `j`. -/
abbrev restSubtype (i j : Fin k) := {t : Fin k // t ≠ i ∧ t ≠ j}

/-- Fill an assignment on the remaining coordinates with values `x` at `i`
and `y` at `j`. -/
noncomputable def fill (i j : Fin k) (x y : γ) (g : restSubtype i j → γ) :
    Fin k → γ :=
  fun t => if h1 : t = i then x
    else if h2 : t = j then y
    else g ⟨t, h1, h2⟩

lemma fill_i (i j : Fin k) (x y : γ) (g : restSubtype i j → γ) :
    fill i j x y g i = x := by
  simp [fill]

lemma fill_j {i j : Fin k} (hij : i ≠ j) (x y : γ) (g : restSubtype i j → γ) :
    fill i j x y g j = y := by
  simp [fill, hij.symm]

lemma fill_other {i j : Fin k} (x y : γ) (g : restSubtype i j → γ)
    {t : Fin k} (hti : t ≠ i) (htj : t ≠ j) :
    fill i j x y g t = g ⟨t, hti, htj⟩ := by
  simp [fill, hti, htj]

/-- Assignments of the remaining coordinates are equivalent to assignments of
all coordinates with prescribed values at `i` and `j`. -/
noncomputable def fillEquiv {i j : Fin k} (hij : i ≠ j) (x y : γ) :
    (restSubtype i j → γ) ≃
      {c : Fin k → γ // c i = x ∧ c j = y} where
  toFun g := ⟨fill i j x y g, ⟨fill_i i j x y g, fill_j hij x y g⟩⟩
  invFun c := fun r => c.1 r.val
  left_inv g := by
    funext r
    exact fill_other x y g r.property.1 r.property.2
  right_inv c := by
    apply Subtype.ext
    funext t
    by_cases hti : t = i
    · subst t
      simp [fill, c.property.1]
    · by_cases htj : t = j
      · subst t
        simp [fill, hij.symm, c.property.2]
      · simp [fill, hti, htj]

set_option maxHeartbeats 1000000 in
lemma sum_wordWeight_fix {μ : γ → ℝ} (hμ : IsProbability μ) {i j : Fin k}
    (hij : i ≠ j) (x y : γ) :
    ∑ c ∈ Finset.univ.filter (fun c : Fin k → γ => c i = x ∧ c j = y),
      wordWeight μ c = μ x * μ y := by
  classical
  let p : (Fin k → γ) → Prop := fun c => c i = x ∧ c j = y
  let s : Finset (Fin k → γ) := Finset.univ.filter p
  have hs : ∀ c : Fin k → γ, c ∈ s ↔ p c := by intro c; simp [s]
  rw [Finset.sum_subtype s hs]
  let e := fillEquiv (k := k) (γ := γ) hij x y
  -- sum over the prescribed-value assignments equals sum over remaining ones
  have hEs : (∑ c : {c : Fin k → γ // p c}, wordWeight μ c.1)
      = ∑ g : restSubtype i j → γ, wordWeight μ (fill i j x y g) := by
    let e' : (restSubtype i j → γ) ≃ {c : Fin k → γ // p c} := e
    have := Fintype.sum_equiv e' (fun g => wordWeight μ (fill i j x y g))
      (fun c => wordWeight μ c.1) (by intro g; rfl)
    exact this.symm
  rw [hEs]
  have hw : ∀ g : restSubtype i j → γ,
      wordWeight μ (fill i j x y g) = μ x * μ y *
        ∏ r : restSubtype i j, μ (g r) := by
    intro g
    unfold wordWeight
    have hsplit : (∏ t : Fin k, μ (fill i j x y g t))
        = μ x * μ y * ∏ t ∈ (Finset.univ.erase i).erase j,
            μ (fill i j x y g t) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun t => μ (fill i j x y g t))
        (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase (Finset.univ.erase i)
        (fun t => μ (fill i j x y g t))
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
      rw [fill_i, fill_j hij]
      ring
    rw [hsplit]
    congr 1
    symm
    apply Finset.prod_bij (fun r _ => r.val)
    · intro r _
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨r.property.2, r.property.1⟩
    · intro r₁ _ r₂ _ h
      exact Subtype.ext h
    · intro t ht
      exact ⟨⟨t, (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1,
        (Finset.mem_erase.mp ht).1⟩, Finset.mem_univ _, rfl⟩
    · intro r _
      exact congrArg μ (fill_other x y g r.property.1 r.property.2).symm
  simp_rw [hw]
  rw [← Finset.mul_sum]
  have hone : ∑ g : restSubtype i j → γ, ∏ r : restSubtype i j, μ (g r) = 1 := by
    have h := Finset.sum_prod_piFinset (s := (Finset.univ : Finset γ))
      (g := fun (_ : restSubtype i j) (a : γ) => μ a)
    rw [Fintype.piFinset_univ] at h
    simpa [hμ.2] using h
  rw [hone]
  ring

set_option maxHeartbeats 1000000 in
lemma expectWord_pair_eq {μ : γ → ℝ} (hμ : IsProbability μ) {i j : Fin k}
    (hij : i ≠ j) (F : γ → γ → ℝ) :
    expectWord μ (fun c => F (c i) (c j))
      = ∑ x, μ x * ∑ y, μ y * F x y := by
  classical
  unfold expectWord
  rw [← Finset.sum_fiberwise Finset.univ (fun c : Fin k → γ => c i)
    (fun c => wordWeight μ c * F (c i) (c j))]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_fiberwise (Finset.univ.filter (fun c : Fin k → γ => c i = x))
    (fun c : Fin k → γ => c j) (fun c => wordWeight μ c * F (c i) (c j))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hfilter : (Finset.univ.filter (fun c : Fin k → γ => c i = x)).filter
      (fun c => c j = y)
      = Finset.univ.filter (fun c : Fin k → γ => c i = x ∧ c j = y) := by
    ext c
    simp [and_assoc]
  rw [hfilter]
  calc
    ∑ c ∈ Finset.univ.filter (fun c : Fin k → γ => c i = x ∧ c j = y),
        wordWeight μ c * F (c i) (c j)
        = ∑ c ∈ Finset.univ.filter (fun c : Fin k → γ => c i = x ∧ c j = y),
            wordWeight μ c * F x y := by
          apply Finset.sum_congr rfl
          intro c hc
          have hci := (Finset.mem_filter.mp hc).2.1
          have hcj := (Finset.mem_filter.mp hc).2.2
          rw [hci, hcj]
    _ = (∑ c ∈ Finset.univ.filter (fun c : Fin k → γ => c i = x ∧ c j = y),
            wordWeight μ c) * F x y := by rw [Finset.sum_mul]
    _ = μ x * μ y * F x y := by rw [sum_wordWeight_fix hμ hij x y]
    _ = μ x * (μ y * F x y) := by ring

/-- Fubini identity for the centered bad-edge kernel. -/
lemma expectWord_centeredBad_pair {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {i j : Fin k} (hij : i ≠ j) (h : ℝ) (a b : γ → ℝ) :
    expectWord μ (fun c => centeredBad R i j h c * a (c i) * b (c j))
      = pairIntegral μ (fun x y => badSlice R i j x y - h) a b := by
  have hfun : (fun c : Fin k → γ =>
      centeredBad R i j h c * a (c i) * b (c j))
      = (fun c => ((badSlice R i j (c i) (c j) - h) * a (c i) * b (c j))) := by
    funext c
    unfold centeredBad badSlice
    by_cases hm : (c i, c j) ∈ R i j <;> simp [hm, BadEdge]
  rw [hfun, expectWord_pair_eq hμ hij
    (fun x y => (badSlice R i j x y - h) * a x * b y)]
  unfold pairIntegral
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  ring

end UniformTuran
