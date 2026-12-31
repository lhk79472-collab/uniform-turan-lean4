import MathPaper.UniformTuran.ForestRank

/-!
# The leaf-integration step of `lem:core-extension`

If `E` does not depend on the coordinate `j` and every conditional bad
probability at the other endpoint `i` is at most `M`, then
`Pr(B_{ij} ∩ E) ≤ M * Pr(E)`.
-/

namespace UniformTuran

open Finset

section SplitCoordinate

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- Splitting a function on `Fin k` into its value at `j` and the remaining
coordinates. -/
noncomputable def splitCoord (j : Fin k) :
    (({t : Fin k // t ≠ j} → γ) × γ) ≃ (Fin k → γ) where
  toFun p := fun t => if h : t = j then p.2 else p.1 ⟨t, h⟩
  invFun c := (fun t => c t.1, c j)
  left_inv p := by
    apply Prod.ext
    · funext t
      simp [t.2]
    · simp
  right_inv c := by
    funext t
    by_cases h : t = j
    · subst h
      simp
    · simp [h]

lemma wordWeight_splitCoord (μ : γ → ℝ) (j : Fin k)
    (r : {t : Fin k // t ≠ j} → γ) (b : γ) :
    wordWeight μ (splitCoord j (r, b))
      = μ b * ∏ t : {t : Fin k // t ≠ j}, μ (r t) := by
  classical
  unfold wordWeight
  rw [Fintype.prod_eq_mul_prod_subtype_ne
    (fun t : Fin k => μ ((splitCoord j (r, b)) t)) j]
  congr 1
  · simp [splitCoord]
  · apply Finset.prod_congr rfl
    intro x _
    dsimp [splitCoord]
    rw [dif_neg x.2]

lemma sum_splitCoord (j : Fin k) (f : (Fin k → γ) → ℝ) :
    (∑ c : Fin k → γ, f c)
      = ∑ r : ({t : Fin k // t ≠ j} → γ), ∑ b : γ,
          f (splitCoord j (r, b)) := by
  classical
  rw [← Equiv.sum_comp (splitCoord j) f]
  rw [Fintype.sum_prod_type]

end SplitCoordinate

section Leaf

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- An event is independent of coordinate `j` if it only depends on the word
through the values at the other coordinates. -/
def IndepOfCoord (j : Fin k) (E : (Fin k → γ) → Prop) : Prop :=
  ∀ (r : {t : Fin k // t ≠ j} → γ) (b b' : γ),
    E (splitCoord j (r, b)) ↔ E (splitCoord j (r, b'))

lemma eventProb_splitCoord {μ : γ → ℝ} (j : Fin k)
    (E : (Fin k → γ) → Prop) [DecidablePred E] :
    eventProb μ E
      = ∑ r : ({t : Fin k // t ≠ j} → γ), ∑ b : γ,
          μ b * (∏ t : {t : Fin k // t ≠ j}, μ (r t))
            * (if E (splitCoord j (r, b)) then (1 : ℝ) else 0) := by
  classical
  unfold eventProb
  rw [sum_splitCoord j]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro b _
  rw [wordWeight_splitCoord]
  by_cases hE : E (splitCoord j (r, b)) <;> simp [hE]

/-- **Leaf integration**: an edge `ij` whose `i`-conditional bad probability
is bounded by `M` can be integrated out of any event not depending on `j`. -/
theorem leaf_bound [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {i j : Fin k} (hij : i ≠ j)
    {E : (Fin k → γ) → Prop} [DecidablePred E]
    (hind : IndepOfCoord j E) {M : ℝ}
    (hM : ∀ a : γ, μ a ≠ 0 → fcond μ R i j i a ≤ M) :
    eventProb μ (fun c => BadEdge R i j c ∧ E c)
      ≤ M * eventProb μ E := by
  classical
  let S := {t : Fin k // t ≠ j} → γ
  let prod : S → ℝ := fun r => ∏ t : {t : Fin k // t ≠ j}, μ (r t)
  let ind : S → γ → ℝ := fun r b =>
    if E (splitCoord j (r, b)) then (1 : ℝ) else 0
  let bad : S → γ → ℝ := fun r b =>
    if BadEdge R i j (splitCoord j (r, b)) then (1 : ℝ) else 0
  have hEb : eventProb μ E
      = ∑ r : S, ∑ b : γ, μ b * prod r * ind r b := by
    dsimp [ind, prod, S]
    rw [eventProb_splitCoord]
  have hPB : eventProb μ (fun c => BadEdge R i j c ∧ E c)
      = ∑ r : S, ∑ b : γ, μ b * prod r * (bad r b * ind r b) := by
    dsimp [bad, ind, prod, S]
    rw [eventProb_splitCoord]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : BadEdge R i j (splitCoord j (r, b)) ∧ E (splitCoord j (r, b))
    · rw [if_pos hb, if_pos hb.1, if_pos hb.2]
      ring
    · have hnot : ¬ (BadEdge R i j (splitCoord j (r, b))
          ∧ E (splitCoord j (r, b))) := hb
      rw [if_neg hnot]
      by_cases hbad : BadEdge R i j (splitCoord j (r, b))
      · have hnotE : ¬ E (splitCoord j (r, b)) := fun hE => hnot ⟨hbad, hE⟩
        rw [if_pos hbad, if_neg hnotE]
        ring
      · rw [if_neg hbad]
        ring
  -- pointwise bound for each remainder assignment `r`
  have key : ∀ r : S,
      (∑ b : γ, μ b * prod r * (bad r b * ind r b))
        ≤ M * (∑ b : γ, μ b * prod r * ind r b) := by
    intro r
    let b0 : γ := Classical.choice ‹Nonempty γ›
    let a : γ := r ⟨i, hij⟩
    have hconst : ∀ b : γ, ind r b = ind r b0 := by
      intro b
      dsimp [ind]
      by_cases hE : E (splitCoord j (r, b0))
      · rw [if_pos ((hind r b b0).mpr hE), if_pos hE]
      · rw [if_neg (fun h => hE ((hind r b b0).mp h)), if_neg hE]
    have hprod0 : prod r = 0 → (∑ b : γ, μ b * prod r * (bad r b * ind r b)) ≤
        M * (∑ b : γ, μ b * prod r * ind r b) := by
      intro hp
      simp [hp]
    by_cases ha0 : μ a = 0
    · apply hprod0
      dsimp [prod, a]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨i, hij⟩) ha0
    · -- the bad-weighted sum is the conditional bad probability at `i`
      have hbad_eq : (∑ b : γ, μ b * bad r b)
          = condWeight μ (BadEdge R i j) i a := by
        rw [condWeight_bad_left μ hμ.2 R hij a]
        apply Finset.sum_congr rfl
        intro b _
        have hval : splitCoord j (r, b) i = a := by
          dsimp [a, splitCoord]
          simp [hij]
        have hbadval : BadEdge R i j (splitCoord j (r, b))
            ↔ (a, b) ∉ R i j := by
          dsimp [BadEdge]
          rw [hval]
          dsimp [splitCoord]
          simp
        by_cases hb : (a, b) ∉ R i j
        · dsimp [bad]
          rw [if_pos (hbadval.mpr hb), if_neg hb]
        · have hmem : (a, b) ∈ R i j := not_not.mp hb
          dsimp [bad]
          rw [if_neg (fun h => hb (hbadval.mp h)), if_pos hmem]
      have hind_const : (∑ b : γ, μ b * ind r b) = ind r b0 := by
        calc
          (∑ b : γ, μ b * ind r b) = ∑ b : γ, μ b * ind r b0 := by
            apply Finset.sum_congr rfl
            intro b _
            rw [hconst b]
          _ = (∑ b : γ, μ b) * ind r b0 := by rw [Finset.sum_mul]
          _ = ind r b0 := by rw [hμ.2, one_mul]
      have hsum_bad : (∑ b : γ, μ b * bad r b) = condWeight μ (BadEdge R i j) i a := hbad_eq
      have hsum_bad_ind : (∑ b : γ, μ b * (bad r b * ind r b))
          = ind r b0 * condWeight μ (BadEdge R i j) i a := by
        calc
          (∑ b : γ, μ b * (bad r b * ind r b))
              = ∑ b : γ, μ b * bad r b * ind r b0 := by
                apply Finset.sum_congr rfl
                intro b _
                rw [hconst b]
                ring
          _ = (∑ b : γ, μ b * bad r b) * ind r b0 := by rw [Finset.sum_mul]
          _ = ind r b0 * condWeight μ (BadEdge R i j) i a := by rw [hbad_eq]; ring
      have hsum_ind : (∑ b : γ, μ b * ind r b) = ind r b0 := hind_const
      have hbounded : condWeight μ (BadEdge R i j) i a ≤ M := by
        have hs := hM a ha0
        unfold fcond condProb at hs
        rw [if_neg ha0] at hs
        exact hs
      have hind_nonneg : 0 ≤ ind r b0 := by
        dsimp [ind]; split_ifs <;> norm_num
      have hprod_nonneg : 0 ≤ prod r :=
        Finset.prod_nonneg (fun t _ => hμ.1 (r t))
      have : prod r * (∑ b : γ, μ b * (bad r b * ind r b))
          ≤ prod r * (M * (∑ b : γ, μ b * ind r b)) := by
        rw [hsum_bad_ind, hsum_ind]
        have := mul_le_mul_of_nonneg_left hbounded hind_nonneg
        nlinarith [this]
      calc
        (∑ b : γ, μ b * prod r * (bad r b * ind r b))
            = prod r * (∑ b : γ, μ b * (bad r b * ind r b)) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
        _ ≤ prod r * (M * (∑ b : γ, μ b * ind r b)) := this
        _ = M * (∑ b : γ, μ b * prod r * ind r b) := by
              simp_rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _
              ring
  calc
    eventProb μ (fun c => BadEdge R i j c ∧ E c)
        = ∑ r : S, ∑ b : γ, μ b * prod r * (bad r b * ind r b) := hPB
    _ ≤ ∑ r : S, M * (∑ b : γ, μ b * prod r * ind r b) :=
      Finset.sum_le_sum (fun r _ => key r)
    _ = M * ∑ r : S, ∑ b : γ, μ b * prod r * ind r b := by rw [Finset.mul_sum]
    _ = M * eventProb μ E := by rw [hEb]

end Leaf

section LeafFirst

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The same leaf-integration bound when the independent (leaf) coordinate is
the first endpoint of the ordered edge. -/
theorem leaf_bound_first [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {i j : Fin k} (hij : i ≠ j)
    {E : (Fin k → γ) → Prop} [DecidablePred E]
    (hind : IndepOfCoord i E) {M : ℝ}
    (hM : ∀ a : γ, μ a ≠ 0 → fcond μ R i j j a ≤ M) :
    eventProb μ (fun c => BadEdge R i j c ∧ E c)
      ≤ M * eventProb μ E := by
  classical
  let R' : PairRelations k γ := fun a b =>
    (R b a).image (fun p : γ × γ => (p.2, p.1))
  have hbound' : ∀ a : γ, μ a ≠ 0 → fcond μ R' j i j a ≤ M := by
    intro a ha
    have hEq : fcond μ R' j i j a = fcond μ R i j j a := by
      unfold fcond condProb
      by_cases h0 : μ a = 0
      · simp [h0]
      · simp only [h0, if_false]
        apply condWeight_congr
        intro c
        dsimp [BadEdge, R']
        rw [Finset.mem_image]
        constructor
        · intro h hmem
          exact h ⟨(c i, c j), hmem, by simp⟩
        · intro h hmem
          rcases hmem with ⟨p, hp, hswap⟩
          rcases p with ⟨x, y⟩
          simp at hswap
          rcases hswap with ⟨rfl, rfl⟩
          exact h hp
    rw [hEq]
    exact hM a ha
  have h := leaf_bound hμ R' hij.symm hind hbound'
  -- the event of `R'` at `(j,i)` is the event of `R` at `(i,j)`
  have hEvent : ∀ c : Fin k → γ,
      BadEdge R' j i c ↔ BadEdge R i j c := by
    intro c
    dsimp [BadEdge, R']
    rw [Finset.mem_image]
    constructor
    · intro h hmem
      exact h ⟨(c i, c j), hmem, by simp⟩
    · intro h hmem
      rcases hmem with ⟨p, hp, hswap⟩
      rcases p with ⟨x, y⟩
      simp at hswap
      rcases hswap with ⟨rfl, rfl⟩
      exact h hp
  have hcongr : eventProb μ (fun c => BadEdge R' j i c ∧ E c)
      = eventProb μ (fun c => BadEdge R i j c ∧ E c) := by
    apply eventProb_congr
    intro c
    exact and_congr_left' (hEvent c)
  rw [hcongr] at h
  exact h

end LeafFirst

end UniformTuran
