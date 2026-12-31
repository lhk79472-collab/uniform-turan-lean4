import MathPaper.UniformTuran.Section7LocalExact

/-!
# Section 7 (`lem:local`): exact single-edge probabilities for a general row law

The earlier file only treats single-edge bad probabilities for the
*constant-row* laws `ν`, `ν₀`.  Here we generalise to an arbitrary label law
`μ` on `[q]^m` (rows are i.i.d. with law `μ`):

`rowGaugeBadProb P μ (singleEdgeGraph i j) = ∑ a, ρ_{j-1}(a) ρ_i(g a)`,

which is the ingredient for the exact edge identity `eq:edge-exact`
for `S(μ)` (not only for `S(ν₀)`).
-/

namespace UniformTuran

open Finset

noncomputable def splitGen {γ : Type*} {m : ℕ}
    (i j : Fin (m + 1)) (hij : i.val < j.val) :
    (Fin (m + 1) → γ)
      ≃ (γ × γ) × ({t : Fin (m + 1) // t ≠ i ∧ t ≠ j} → γ) where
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

lemma prod_eq_splitGen {γ : Type*} {m : ℕ}
    (i j : Fin (m + 1)) (hij : i.val < j.val)
    (w : γ → ℝ) (a : Fin (m + 1) → γ) :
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

lemma prod_splitGen_symm {γ : Type*} {m : ℕ}
    (i j : Fin (m + 1)) (hij : i.val < j.val)
    (w : γ → ℝ) (u v : γ)
    (r : {t : Fin (m + 1) // t ≠ i ∧ t ≠ j} → γ) :
    (∏ t : Fin (m + 1),
        w ((splitGen (γ := γ) i j hij).symm ((u, v), r) t))
      = w u * w v *
          ∏ t : {t : Fin (m + 1) // t ≠ i ∧ t ≠ j}, w (r t) := by
  classical
  let e := splitGen (γ := γ) i j hij
  let x : (γ × γ) × ({t : Fin (m + 1) // t ≠ i ∧ t ≠ j} → γ) := ((u, v), r)
  let a := e.symm x
  have hx : e a = x := e.apply_symm_apply x
  have hi : a i = u := by
    have h := congrArg (fun z : (γ × γ) ×
      ({t : Fin (m + 1) // t ≠ i ∧ t ≠ j} → γ) => z.1.1) hx
    simpa [a, e, splitGen, x] using h
  have hj : a j = v := by
    have h := congrArg (fun z : (γ × γ) ×
      ({t : Fin (m + 1) // t ≠ i ∧ t ≠ j} → γ) => z.1.2) hx
    simpa [a, e, splitGen, x] using h
  have hr : ∀ t : {t : Fin (m + 1) // t ≠ i ∧ t ≠ j},
      a t.1 = r t := by
    intro t
    have h := congrFun (congrArg (fun z : (γ × γ) ×
      ({t : Fin (m + 1) // t ≠ i ∧ t ≠ j} → γ) => z.2) hx) t
    simpa [a, e, splitGen, x] using h
  change (∏ t : Fin (m + 1), w (a t)) = _
  rw [prod_eq_splitGen i j hij w a, hi, hj]
  congr 1
  exact Finset.prod_congr rfl (fun t _ => by rw [hr t])

/-- Probability of a two-coordinate event for i.i.d. coordinates with an
arbitrary finite law `μ` on a type `γ`. -/
lemma eventProb_pair_eq_sum {γ : Type*} [Fintype γ] [DecidableEq γ] {m : ℕ}
    (i j : Fin (m + 1)) (hij : i.val < j.val)
    (μ : γ → ℝ) (hμ : (∑ z : γ, μ z) = 1)
    (φ : γ → γ → Prop) [∀ x y, Decidable (φ x y)] :
    eventProb μ (fun a : Fin (m + 1) → γ => φ (a i) (a j))
      = ∑ x : γ, ∑ y : γ, if φ x y then μ x * μ y else 0 := by
  classical
  let S := {t : Fin (m + 1) // t ≠ i ∧ t ≠ j}
  let e := splitGen (γ := γ) i j hij
  have hsum_equiv :
      (∑ a : Fin (m + 1) → γ,
          if φ (a i) (a j) then ∏ t, μ (a t) else 0)
        = ∑ x : (γ × γ) × (S → γ),
            (if φ x.1.1 x.1.2
              then ∏ t, μ ((e.symm x) t) else 0) := by
    apply Fintype.sum_equiv e
    intro a
    rw [e.symm_apply_apply a]
    rfl
  have hprod : (∑ r : S → γ, ∏ t : S, μ (r t)) = 1 := by
    rw [← Fintype.prod_sum]
    simp [hμ]
  unfold eventProb wordWeight
  rw [hsum_equiv]
  simp_rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : φ u v
  · rw [if_pos hv]
    calc
      (∑ r : S → γ,
          (if φ u v then ∏ t, μ (e.symm ((u, v), r) t) else 0))
          = ∑ r : S → γ, μ u * μ v * ∏ t : S, μ (r t) := by
            apply Finset.sum_congr rfl
            intro r _
            rw [if_pos hv, prod_splitGen_symm i j hij μ u v r]
      _ = μ u * μ v * (∑ r : S → γ, ∏ t : S, μ (r t)) := by
            rw [Finset.mul_sum]
      _ = μ u * μ v := by rw [hprod]; ring
  · rw [if_neg hv]
    simp [hv]

lemma rowGaugeBadEvent_singleEdgeGraph_iff {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (i j : Fin (m + 1)) (hij : i.val < j.val)
    (C : Fin (m + 1) → (Fin m → Fin q)) :
    rowGaugeBadEvent P (singleEdgeGraph i j hij) C
      ↔ C j ⟨i.val, by omega⟩
          = gaugePerm P i j hij (C i ⟨j.val - 1, by omega⟩) := by
  constructor
  · intro h
    exact h i j hij (Or.inl ⟨rfl, rfl⟩)
  · intro h i' j' hlt hAdj
    rcases hAdj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1; subst h2
      exact h
    · subst h1; subst h2
      omega

/-- Exact single-edge bad probability for an arbitrary row law `μ`:
`∑_a ρ_{j-1}(a) ρ_i(g a)`. -/
lemma rowGaugeBadProb_singleEdgeGraph_eq {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ)
    (i j : Fin (m + 1)) (hij : i.val < j.val) :
    rowGaugeBadProb P μ (singleEdgeGraph i j hij)
      = ∑ a : Fin q,
          labelMarginal μ ⟨j.val - 1, by omega⟩ a
            * labelMarginal μ ⟨i.val, by omega⟩ (gaugePerm P i j hij a) := by
  classical
  set s : Fin m := ⟨j.val - 1, by omega⟩ with hs
  set t : Fin m := ⟨i.val, by omega⟩ with ht
  set g := gaugePerm P i j hij with hg
  unfold rowGaugeBadProb
  have hcongr : eventProb μ (rowGaugeBadEvent P (singleEdgeGraph i j hij))
      = eventProb μ (fun C : Fin (m + 1) → (Fin m → Fin q) =>
          (fun x y : Fin m → Fin q => y t = g (x s)) (C i) (C j)) := by
    apply eventProb_congr
    intro C
    exact rowGaugeBadEvent_singleEdgeGraph_iff P i j hij C
  rw [hcongr, eventProb_pair_eq_sum i j hij μ hμ.2
    (fun x y : Fin m → Fin q => y t = g (x s))]
  have hterm : ∀ a : Fin q,
      labelMarginal μ s a * labelMarginal μ t (g a)
        = ∑ x : Fin m → Fin q, ∑ y : Fin m → Fin q,
            (if x s = a then (if y t = g a then μ x * μ y else 0) else 0) := by
    intro a
    unfold labelMarginal
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    split_ifs <;> simp
  simp_rw [hterm]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single (x s)]
  · simp
  · intro a _ ha
    have : ¬ x s = a := fun h => ha h.symm
    simp [this]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

end UniformTuran
