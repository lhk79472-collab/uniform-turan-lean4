import MathPaper.UniformTuran.Section5WeightBounds
import MathPaper.UniformTuran.LeafIntegral

/-!
# Prefix of the union-bound estimate for the incidence sum

We record the anchor-probability identity and the pairwise conditional bound
for two bad edges, starting from the leaf-integration theorem.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma eventProb_anchor_eq_condWeight (μ : γ → ℝ) {P : (Fin k → γ) → Prop}
    [DecidablePred P] (i0 : Fin k) (c : γ) :
    eventProb μ (fun w => w i0 = c ∧ P w) = μ c * condWeight μ P i0 c := by
  have hL : eventProb μ (fun w => w i0 = c ∧ P w)
      = ∑ w ∈ (Finset.univ : Finset (Fin k → γ)).filter (fun w => w i0 = c),
          (if P w then wordWeight μ w else 0) := by
    unfold eventProb
    rw [← Finset.sum_filter]
    conv_rhs => rw [← Finset.sum_filter]
    rw [Finset.filter_filter]
  rw [hL]
  unfold condWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w hw
  have hw' : w i0 = c := (Finset.mem_filter.mp hw).2
  have hword : wordWeight μ w = μ c * ∏ i ∈ Finset.univ.erase i0, μ (w i) := by
    rw [wordWeight, ← Finset.mul_prod_erase Finset.univ (fun i => μ (w i))
      (Finset.mem_univ i0), hw']
  by_cases hP : P w <;> simp [hP, hword, mul_assoc]

lemma eventProb_anchor_mul_of_indep {μ : γ → ℝ} (hμ : IsProbability μ)
    {P : (Fin k → γ) → Prop} [DecidablePred P] (i0 : Fin k) (c : γ)
    (hind : IndepOfCoord i0 P) :
    eventProb μ (fun w => w i0 = c ∧ P w) = μ c * eventProb μ P := by
  have hQ := eventProb_splitCoord (μ := μ) i0
    (fun w => w i0 = c ∧ P w)
  have hP := eventProb_splitCoord (μ := μ) i0 P
  rw [hQ]
  have hinner : ∀ r : ({t : Fin k // t ≠ i0} → γ),
      (∑ b : γ, μ b * (∏ t : {t : Fin k // t ≠ i0}, μ (r t))
          * (if (splitCoord i0 (r, b)) i0 = c
              ∧ P (splitCoord i0 (r, b)) then (1 : ℝ) else 0))
        = μ c * (∑ b : γ, μ b * (∏ t : {t : Fin k // t ≠ i0}, μ (r t))
            * (if P (splitCoord i0 (r, b)) then (1 : ℝ) else 0)) := by
    intro r
    have hval : ∀ b : γ, (splitCoord i0 (r, b)) i0 = b := by
      intro b
      simp [splitCoord]
    have hindall : ∀ b b' : γ,
        P (splitCoord i0 (r, b)) ↔ P (splitCoord i0 (r, b')) :=
      fun b b' => hind r b b'
    have hAt := hindall c c
    calc
      (∑ b : γ, μ b * (∏ t : {t : Fin k // t ≠ i0}, μ (r t))
          * (if (splitCoord i0 (r, b)) i0 = c
              ∧ P (splitCoord i0 (r, b)) then (1 : ℝ) else 0))
          = μ c * (∏ t : {t : Fin k // t ≠ i0}, μ (r t))
              * (if P (splitCoord i0 (r, c)) then (1 : ℝ) else 0) := by
            rw [Finset.sum_eq_single c]
            · simp [hval c]
            · intro b _ hb
              simp [hval b, hb]
            · intro hc
              simp at hc
      _ = μ c * (∑ b : γ, μ b * (∏ t : {t : Fin k // t ≠ i0}, μ (r t))
            * (if P (splitCoord i0 (r, b)) then (1 : ℝ) else 0)) := by
            have hb : ∀ b : γ,
                (if P (splitCoord i0 (r, b)) then (1 : ℝ) else 0)
                  = (if P (splitCoord i0 (r, c)) then (1 : ℝ) else 0) := by
              intro b
              by_cases h : P (splitCoord i0 (r, c))
              · have hb' : P (splitCoord i0 (r, b)) := (hindall b c).mpr h
                simp [h, hb']
              · have hb' : ¬ P (splitCoord i0 (r, b)) := fun hh => h ((hindall b c).mp hh)
                simp [h, hb']
            calc
              (μ c * (∏ t : {t : Fin k // t ≠ i0}, μ (r t))
                  * (if P (splitCoord i0 (r, c)) then (1 : ℝ) else 0))
                  = (μ c * (∏ t : {t : Fin k // t ≠ i0}, μ (r t))
                      * (if P (splitCoord i0 (r, c)) then (1 : ℝ) else 0))
                        * (∑ b : γ, μ b) := by rw [hμ.2, mul_one]
              _ = ∑ b : γ, (μ c * (∏ t : {t : Fin k // t ≠ i0}, μ (r t))
                      * (if P (splitCoord i0 (r, c)) then (1 : ℝ) else 0)) * μ b := by
                    rw [Finset.mul_sum]
              _ = ∑ b : γ, μ c * (μ b * (∏ t : {t : Fin k // t ≠ i0}, μ (r t))
                      * (if P (splitCoord i0 (r, b)) then (1 : ℝ) else 0)) := by
                    apply Finset.sum_congr rfl
                    intro b _
                    rw [hb b]
                    ring
              _ = μ c * ∑ b : γ, μ b * (∏ t : {t : Fin k // t ≠ i0}, μ (r t))
                      * (if P (splitCoord i0 (r, b)) then (1 : ℝ) else 0) := by
                    rw [Finset.mul_sum]
  calc
    (∑ r : ({t : Fin k // t ≠ i0} → γ), ∑ b : γ,
        μ b * (∏ t : {t : Fin k // t ≠ i0}, μ (r t))
          * (if (splitCoord i0 (r, b)) i0 = c
              ∧ P (splitCoord i0 (r, b)) then (1 : ℝ) else 0))
        = ∑ r : ({t : Fin k // t ≠ i0} → γ),
            μ c * (∑ b : γ, μ b * (∏ t : {t : Fin k // t ≠ i0}, μ (r t))
              * (if P (splitCoord i0 (r, b)) then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro r _
          exact hinner r
    _ = μ c * eventProb μ P := by
          conv_rhs => rw [hP]
          rw [Finset.mul_sum]

lemma condWeight_eq_eventProb_of_indep {μ : γ → ℝ} (hμ : IsProbability μ)
    {P : (Fin k → γ) → Prop} [DecidablePred P] (i0 : Fin k) (c : γ)
    (hind : IndepOfCoord i0 P) (hc : μ c ≠ 0) :
    condWeight μ P i0 c = eventProb μ P := by
  have h₁ := eventProb_anchor_eq_condWeight μ (P := P) i0 c
  have h₂ := eventProb_anchor_mul_of_indep hμ i0 c hind
  have hcancel := h₁.symm.trans h₂
  exact mul_left_cancel₀ hc hcancel

lemma delta_le_M {μ : γ → ℝ} (hμ : IsProbability μ) (R : PairRelations k γ)
    {i j : Fin k} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ a : γ, μ a ≠ 0 → fcond μ R i j i a ≤ M) :
    delta μ R i j ≤ M := by
  classical
  rw [delta_eq_expect_fcond μ R i j i]
  unfold expectColor
  calc
    (∑ a : γ, μ a * fcond μ R i j i a)
        ≤ ∑ a : γ, μ a * M := by
          apply Finset.sum_le_sum
          intro a _
          by_cases ha : μ a = 0
          · simp [ha, hM0]
          · exact mul_le_mul_of_nonneg_left (hM a ha) (hμ.1 a)
    _ = (∑ a : γ, μ a) * M := by rw [Finset.sum_mul]
    _ = M := by rw [hμ.2, one_mul]

lemma condWeight_BadEdge_le {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {i j i0 : Fin k} (hij : i < j) (c : γ) (hc : μ c ≠ 0)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hMleft : ∀ a : γ, μ a ≠ 0 → fcond μ R i j i a ≤ M)
    (hMright : ∀ a : γ, μ a ≠ 0 → fcond μ R i j j a ≤ M) :
    condWeight μ (BadEdge R i j) i0 c ≤ M := by
  classical
  by_cases hi : i0 = i
  · subst i0
    have hcond : condWeight μ (BadEdge R i j) i c = fcond μ R i j i c := by
      unfold fcond condProb
      simp [hc]
    rw [hcond]
    exact hMleft c hc
  · by_cases hj : i0 = j
    · subst i0
      have hcond : condWeight μ (BadEdge R i j) j c = fcond μ R i j j c := by
        unfold fcond condProb
        simp [hc]
      rw [hcond]
      exact hMright c hc
    · have hind : IndepOfCoord i0 (BadEdge R i j) := by
        intro r b b'
        unfold BadEdge splitCoord
        have h1 : i ≠ i0 := fun h => hi h.symm
        have h2 : j ≠ i0 := fun h => hj h.symm
        simp [h1, h2]
      rw [condWeight_eq_eventProb_of_indep hμ i0 c hind hc]
      exact delta_le_M hμ R hM0 hMleft

lemma indep_anchor_badEdge {i0 v : Fin k} {c : γ} {R : PairRelations k γ}
    {a b : Fin k} (hvi0 : v ≠ i0) (hva : v ≠ a) (hvb : v ≠ b) :
    IndepOfCoord v (fun w : Fin k → γ => w i0 = c ∧ BadEdge R a b w) := by
  intro r d d'
  unfold BadEdge splitCoord
  have h1 : i0 ≠ v := fun h => hvi0 h.symm
  have h2 : a ≠ v := fun h => hva h.symm
  have h3 : b ≠ v := fun h => hvb h.symm
  simp [h1, h2, h3]

lemma indep_badEdge {v : Fin k} {R : PairRelations k γ} {a b : Fin k}
    (hva : v ≠ a) (hvb : v ≠ b) :
    IndepOfCoord v (BadEdge R a b) := by
  intro r d d'
  unfold BadEdge splitCoord
  have h2 : a ≠ v := fun h => hva h.symm
  have h3 : b ≠ v := fun h => hvb h.symm
  simp [h2, h3]

theorem condWeight_pairBadEdge_le [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {i j p q i0 : Fin k} (hij : i < j) (hpq : p < q)
    (hne : ¬ (i = p ∧ j = q)) {c : γ} (hc : μ c ≠ 0)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) →
      ∀ d : γ, μ d ≠ 0 → fcond μ R a b v d ≤ M) :
    condWeight μ (fun w => BadEdge R i j w ∧ BadEdge R p q w) i0 c ≤ M ^ 2 := by
  classical
  have hμc0 : 0 ≤ μ c := hμ.1 c
  have hμcpos : 0 < μ c := lt_of_le_of_ne hμc0 (Ne.symm hc)
  have hanchorBad : ∀ (a b : Fin k), a < b →
      eventProb μ (fun w => w i0 = c ∧ BadEdge R a b w) ≤ μ c * M := by
    intro a b hab
    rw [eventProb_anchor_eq_condWeight μ (P := BadEdge R a b) i0 c]
    apply mul_le_mul_of_nonneg_left _ hμc0
    exact condWeight_BadEdge_le hμ R hab c hc hM0
      (fun d hd => hM a b a hab (Or.inl rfl) d hd)
      (fun d hd => hM a b b hab (Or.inr rfl) d hd)
  let Eij := fun w : Fin k → γ => w i0 = c ∧ BadEdge R i j w
  let Epq := fun w : Fin k → γ => w i0 = c ∧ BadEdge R p q w
  let Pboth := fun w : Fin k → γ => BadEdge R i j w ∧ BadEdge R p q w
  have htarget_eq : eventProb μ (fun w => w i0 = c ∧ Pboth w)
      = eventProb μ (fun w => BadEdge R i j w ∧ Epq w) := by
    apply eventProb_congr
    intro w
    simp only [Pboth, Epq, and_assoc, and_left_comm, and_comm]
  have htarget_eq2 : eventProb μ (fun w => w i0 = c ∧ Pboth w)
      = eventProb μ (fun w => BadEdge R p q w ∧ Eij w) := by
    apply eventProb_congr
    intro w
    simp only [Pboth, Eij, and_assoc, and_left_comm, and_comm]
  have hbound : eventProb μ (fun w => w i0 = c ∧ Pboth w) ≤ μ c * M ^ 2 := by
    by_cases hcase1 : j ≠ p ∧ j ≠ q ∧ j ≠ i0
    · have hind : IndepOfCoord j (fun w => w i0 = c ∧ BadEdge R p q w) :=
            indep_anchor_badEdge (R := R) (c := c) (i0 := i0) (v := j)
              (a := p) (b := q) hcase1.2.2 hcase1.1 hcase1.2.1
      have hleaf := leaf_bound hμ R hij.ne hind
        (fun d hd => hM i j i hij (Or.inl rfl) d hd)
      have hle : eventProb μ (fun w => BadEdge R i j w ∧ Epq w)
          ≤ M * eventProb μ Epq := hleaf
      have hE := hanchorBad p q hpq
      rw [htarget_eq]
      calc eventProb μ (fun w => BadEdge R i j w ∧ Epq w)
          ≤ M * eventProb μ Epq := hle
        _ ≤ M * (μ c * M) := mul_le_mul_of_nonneg_left hE hM0
        _ = μ c * M ^ 2 := by ring
    · by_cases hcase2 : i ≠ p ∧ i ≠ q ∧ i ≠ i0
      · have hind := indep_anchor_badEdge (R := R) (c := c) (i0 := i0)
          (hcase2.2.2) (hcase2.1) (hcase2.2.1)
        have hleaf := leaf_bound_first hμ R hij.ne hind
          (fun d hd => hM i j j hij (Or.inr rfl) d hd)
        have hle : eventProb μ (fun w => BadEdge R i j w ∧ Epq w)
            ≤ M * eventProb μ Epq := hleaf
        have hE := hanchorBad p q hpq
        rw [htarget_eq]
        calc eventProb μ (fun w => BadEdge R i j w ∧ Epq w)
            ≤ M * eventProb μ Epq := hle
          _ ≤ M * (μ c * M) := mul_le_mul_of_nonneg_left hE hM0
          _ = μ c * M ^ 2 := by ring
      · have hfleaf : ∃ v : Fin k,
            (v = p ∨ v = q) ∧ v ≠ i ∧ v ≠ j ∧ v ≠ i0 := by
          by_contra h
          push_neg at h
          have hp := h p (Or.inl rfl)
          have hq := h q (Or.inr rfl)
          have hp' : p = i ∨ p = j ∨ p = i0 := by
            by_cases hpi : p = i
            · exact Or.inl hpi
            · by_cases hpj : p = j
              · exact Or.inr (Or.inl hpj)
              · exact Or.inr (Or.inr (hp hpi hpj))
          have hq' : q = i ∨ q = j ∨ q = i0 := by
            by_cases hqi : q = i
            · exact Or.inl hqi
            · by_cases hqj : q = j
              · exact Or.inr (Or.inl hqj)
              · exact Or.inr (Or.inr (hq hqi hqj))
          have hlt1 : i.val < j.val := hij
          have hlt2 : p.val < q.val := hpq
          rcases hp' with hp' | hp' | hp' <;> rcases hq' with hq' | hq' | hq' <;>
            simp_all <;> omega
        rcases hfleaf with ⟨v, hvpq, hvi, hvj, hvi0⟩
        rcases hvpq with hvp | hvq
        · subst v
          have hind := indep_anchor_badEdge (R := R) (c := c) (i0 := i0)
            (a := i) (b := j) hvi0 hvi hvj
          have hleaf := leaf_bound_first hμ R hpq.ne hind
            (fun d hd => hM p q q hpq (Or.inr rfl) d hd)
          have hE := hanchorBad i j hij
          rw [htarget_eq2]
          have hle : eventProb μ (fun w => BadEdge R p q w ∧ Eij w)
              ≤ M * eventProb μ Eij := hleaf
          calc eventProb μ (fun w => BadEdge R p q w ∧ Eij w)
              ≤ M * eventProb μ Eij := hle
            _ ≤ M * (μ c * M) := mul_le_mul_of_nonneg_left hE hM0
            _ = μ c * M ^ 2 := by ring
        · subst v
          have hind := indep_anchor_badEdge (R := R) (c := c) (i0 := i0)
            (a := i) (b := j) hvi0 hvi hvj
          have hleaf := leaf_bound hμ R hpq.ne hind
            (fun d hd => hM p q p hpq (Or.inl rfl) d hd)
          have hE := hanchorBad i j hij
          rw [htarget_eq2]
          have hle : eventProb μ (fun w => BadEdge R p q w ∧ Eij w)
              ≤ M * eventProb μ Eij := hleaf
          calc eventProb μ (fun w => BadEdge R p q w ∧ Eij w)
              ≤ M * eventProb μ Eij := hle
            _ ≤ M * (μ c * M) := mul_le_mul_of_nonneg_left hE hM0
            _ = μ c * M ^ 2 := by ring
  rw [eventProb_anchor_eq_condWeight μ (P := Pboth) i0 c] at hbound
  exact (le_of_mul_le_mul_left hbound hμcpos)

end UniformTuran
