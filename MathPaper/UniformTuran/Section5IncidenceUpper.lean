import MathPaper.UniformTuran.Section5UnionAlgebra

/-!
# Incidence upper bound via the finite weighted union bounds

We apply the abstract Bonferroni inequality to the family of all ordered
edges and to the coordinate-conditioned weights of `condWeight`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- All ordered pairs `i < j` of positions. -/
noncomputable def orderedEdges (k : ℕ) : Finset (Fin k × Fin k) := by
  classical
  exact Finset.univ.filter (fun z : Fin k × Fin k => z.1 < z.2)

lemma mem_orderedEdges {k : ℕ} {z : Fin k × Fin k} :
    z ∈ orderedEdges k ↔ z.1 < z.2 := by
  classical
  simp [orderedEdges]

lemma badUnion_iff_exists_orderedEdges (R : PairRelations k γ) (x : Fin k → γ) :
    BadUnion R x ↔ ∃ e ∈ orderedEdges k, BadEdge R e.1 e.2 x := by
  classical
  constructor
  · intro h
    rcases h with ⟨i, j, hij, hbad⟩
    exact ⟨(i, j), by simpa [orderedEdges] using hij, hbad⟩
  · intro h
    rcases h with ⟨e, he, hbad⟩
    have hlt : e.1 < e.2 := (mem_orderedEdges.mp he)
    exact ⟨e.1, e.2, hlt, hbad⟩

lemma wEv_wordWeight_eq_eventProb (μ : γ → ℝ) (P : (Fin k → γ) → Prop) [DecidablePred P] :
    wEv (wordWeight μ) P = eventProb μ P := by
  unfold wEv eventProb
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : P x <;> simp [h]

lemma wordWeight_eq_wEv_eventProb (μ : γ → ℝ) (P : (Fin k → γ) → Prop) [DecidablePred P] :
    eventProb μ P = wEv (wordWeight μ) P :=
  (wEv_wordWeight_eq_eventProb μ P).symm

/-- The unnormalised weight used in the coordinate-conditioned probability. -/
noncomputable def condWordWeight (μ : γ → ℝ) (i0 : Fin k) (c : γ)
    (x : Fin k → γ) : ℝ := by
  classical
  exact if x i0 = c then ∏ t ∈ Finset.univ.erase i0, μ (x t) else 0

lemma condWordWeight_nonneg {μ : γ → ℝ} (hμ : ∀ a, 0 ≤ μ a)
    (i0 : Fin k) (c : γ) : ∀ x, 0 ≤ condWordWeight μ i0 c x := by
  classical
  intro x
  unfold condWordWeight
  by_cases h : x i0 = c
  · simp [h, Finset.prod_nonneg (fun t _ => hμ (x t))]
  · simp [h]

lemma condWeight_eq_wEv (μ : γ → ℝ) (P : (Fin k → γ) → Prop) [DecidablePred P]
    (i0 : Fin k) (c : γ) :
    condWeight μ P i0 c = wEv (condWordWeight μ i0 c) P := by
  unfold condWeight wEv condWordWeight
  calc
    (∑ x ∈ (Finset.univ : Finset (Fin k → γ)).filter (fun x => x i0 = c),
        (∏ t ∈ Finset.univ.erase i0, μ (x t)) * (if P x then (1 : ℝ) else 0))
        = ∑ x : Fin k → γ,
            if x i0 = c then
              (∏ t ∈ Finset.univ.erase i0, μ (x t)) * (if P x then (1 : ℝ) else 0)
            else 0 := by
          rw [Finset.sum_filter]
    _ = ∑ x : Fin k → γ,
          (if x i0 = c then ∏ t ∈ Finset.univ.erase i0, μ (x t) else 0)
            * (if P x then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases h : x i0 = c
          · by_cases hp : P x
            · rw [if_pos h, if_pos h, if_pos hp]
            · rw [if_pos h, if_pos h, if_neg hp]
          · rw [if_neg h, if_neg h]
            ring

set_option maxHeartbeats 4000000 in
lemma condWeight_badUnion_ge [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {i0 : Fin k} {c : γ} (hc : μ c ≠ 0)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) →
      ∀ d : γ, μ d ≠ 0 → fcond μ R a b v d ≤ M) :
    condWeight μ (BadUnion R) i0 c
      ≥ (∑ e ∈ orderedEdges k, condWeight μ (BadEdge R e.1 e.2) i0 c)
        - (1 / 2) * (((orderedEdges k).card : ℝ) ^ 2) * M ^ 2 := by
  classical
  let W : (Fin k → γ) → ℝ := condWordWeight μ i0 c
  let Q : Fin k × Fin k → (Fin k → γ) → Prop := fun e x => BadEdge R e.1 e.2 x
  have hW : ∀ x, 0 ≤ W x := condWordWeight_nonneg hμ.1 i0 c
  have hbon := wEv_union_ge_sum_sub_pairs hW (orderedEdges k) Q
  have hunion : wEv W (fun x => ∃ e ∈ orderedEdges k, Q e x)
      = condWeight μ (BadUnion R) i0 c := by
    calc
      wEv W (fun x => ∃ e ∈ orderedEdges k, Q e x)
          = wEv W (BadUnion R) := by
            apply wEv_congr
            intro x
            exact (badUnion_iff_exists_orderedEdges R x).symm
      _ = condWeight μ (BadUnion R) i0 c := by
            simpa [W] using (condWeight_eq_wEv μ (BadUnion R) i0 c).symm
  have hsingle : (∑ e ∈ orderedEdges k, wEv W (Q e))
      = ∑ e ∈ orderedEdges k, condWeight μ (BadEdge R e.1 e.2) i0 c := by
    apply Finset.sum_congr rfl
    intro e _
    simpa [W] using (condWeight_eq_wEv μ (BadEdge R e.1 e.2) i0 c).symm
  have hpair_le : (∑ e ∈ orderedEdges k, ∑ f ∈ orderedEdges k,
        if e ≠ f then wEv W (fun x => Q e x ∧ Q f x) else 0)
      ≤ (((orderedEdges k).card : ℝ) ^ 2) * M ^ 2 := by
    have hpair_each : ∀ e ∈ orderedEdges k, ∀ f ∈ orderedEdges k,
        (if e ≠ f then wEv W (fun x => Q e x ∧ Q f x) else 0) ≤ M ^ 2 := by
      intro e he f hf
      by_cases hef : e = f
      · simp [hef, sq_nonneg M]
      · have hef' : ¬ (e.1 = f.1 ∧ e.2 = f.2) := by
          intro h; apply hef; exact Prod.ext h.1 h.2
        have hltE : e.1 < e.2 := mem_orderedEdges.mp he
        have hltF : f.1 < f.2 := mem_orderedEdges.mp hf
        have hbound := condWeight_pairBadEdge_le (i0 := i0) hμ R hltE hltF hef'
          hc hM0 hM
        have hEq : wEv W (fun x => Q e x ∧ Q f x)
            = condWeight μ (fun x => BadEdge R e.1 e.2 x ∧ BadEdge R f.1 f.2 x) i0 c := by
          simpa [W] using (condWeight_eq_wEv μ
            (fun x => BadEdge R e.1 e.2 x ∧ BadEdge R f.1 f.2 x) i0 c).symm
        rw [if_pos hef, hEq]
        exact hbound
    calc
      (∑ e ∈ orderedEdges k, ∑ f ∈ orderedEdges k,
          if e ≠ f then wEv W (fun x => Q e x ∧ Q f x) else 0)
          ≤ ∑ e ∈ orderedEdges k, ∑ f ∈ orderedEdges k, M ^ 2 := by
            apply Finset.sum_le_sum
            intro e he
            apply Finset.sum_le_sum
            intro f hf
            exact hpair_each e he f hf
      _ = (((orderedEdges k).card : ℝ) ^ 2) * M ^ 2 := by
            rw [Finset.sum_const]
            simp only [nsmul_eq_mul]
            rw [Finset.sum_const]
            simp only [nsmul_eq_mul]
            ring
  rw [hunion] at hbon
  rw [hsingle] at hbon
  have hhalf : (1 / 2) * (∑ e ∈ orderedEdges k, ∑ f ∈ orderedEdges k,
        if e ≠ f then wEv W (fun x => Q e x ∧ Q f x) else 0)
      ≤ (1 / 2) * ((((orderedEdges k).card : ℝ) ^ 2) * M ^ 2) := by
    apply mul_le_mul_of_nonneg_left hpair_le
    norm_num
  linarith

set_option maxHeartbeats 4000000 in
lemma sum_condWeight_BadEdge_eq {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {a b : Fin k} (hab : a < b) {c : γ} (hc : μ c ≠ 0) :
    (∑ i0 : Fin k, condWeight μ (BadEdge R a b) i0 c)
      = fcond μ R a b a c + fcond μ R a b b c
        + ((k - 2 : ℕ) : ℝ) * delta μ R a b := by
  classical
  let f : Fin k → ℝ := fun i0 => condWeight μ (BadEdge R a b) i0 c
  let S : Finset (Fin k) := {a, b}
  have hsub : S ⊆ (Finset.univ : Finset (Fin k)) := Finset.subset_univ _
  have hsplit := Finset.sum_sdiff (s₁ := S) (s₂ := (Finset.univ : Finset (Fin k)))
    hsub (f := f)
  have hSsum : (∑ i ∈ S, f i) = f a + f b := by
    dsimp [S, f]
    rw [Finset.sum_insert (by simp [hab.ne]), Finset.sum_singleton]
  have hfa : f a = fcond μ R a b a c := by
    dsimp [f]
    unfold fcond condProb
    simp [hc]
  have hfb : f b = fcond μ R a b b c := by
    dsimp [f]
    unfold fcond condProb
    simp [hc]
  have hrest : ∀ i0 ∈ (Finset.univ : Finset (Fin k)) \ S, f i0 = delta μ R a b := by
    intro i0 hi
    have hia : i0 ≠ a := by
      intro h
      subst i0
      exact (Finset.mem_sdiff.mp hi).2 (by simp [S])
    have hib : i0 ≠ b := by
      intro h
      subst i0
      exact (Finset.mem_sdiff.mp hi).2 (by simp [S])
    have hind : IndepOfCoord i0 (BadEdge R a b) := indep_badEdge hia hib
    dsimp [f]
    exact condWeight_eq_eventProb_of_indep hμ i0 c hind hc
  have hrestsum : (∑ i0 ∈ (Finset.univ : Finset (Fin k)) \ S, f i0)
      = ((k - 2 : ℕ) : ℝ) * delta μ R a b := by
    rw [Finset.sum_congr rfl hrest]
    rw [Finset.sum_const, nsmul_eq_mul]
    congr 1
    rw [Finset.card_sdiff_of_subset hsub]
    simp [S, Finset.card_pair hab.ne, Fintype.card_fin]
  have htot : (∑ i0 : Fin k, f i0) = f a + f b + ((k - 2 : ℕ) : ℝ) * delta μ R a b := by
    have := hsplit
    dsimp [f] at this
    rw [hrestsum, hSsum] at this
    linarith
  rw [htot, hfa, hfb]

lemma layerS_eq_sum_orderedEdges_delta (hk : 0 < k) (μ : γ → ℝ)
    (R : PairRelations k γ) :
    layerS hk μ R = ∑ e ∈ orderedEdges k, delta μ R e.1 e.2 := by
  classical
  rw [layerS_eq_sum_le hk μ R]
  have hL : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if s ≤ t then delta μ R (layerPos hk s) (layerSuccPos hk t) else 0)
      = ∑ p ∈ (Finset.univ : Finset (Fin (k - 1) × Fin (k - 1))).filter
            (fun p => p.1 ≤ p.2),
          delta μ R (layerPos hk p.1) (layerSuccPos hk p.2) := by
    have hprod : (∑ s : Fin (k - 1), ∑ t : Fin (k - 1),
        if s ≤ t then delta μ R (layerPos hk s) (layerSuccPos hk t) else 0)
        = ∑ p : Fin (k - 1) × Fin (k - 1),
            if p.1 ≤ p.2 then delta μ R (layerPos hk p.1) (layerSuccPos hk p.2) else 0 := by
      rw [Fintype.sum_prod_type]
    rw [hprod, ← Finset.sum_filter]
  rw [hL]
  refine Finset.sum_bij (fun p _ => (layerPos hk p.1, layerSuccPos hk p.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact mem_orderedEdges.mpr (by
      unfold layerPos layerSuccPos
      simp only [Fin.lt_def]
      have := hp
      simp only [Fin.le_def] at this
      omega)
  · intro p hp q hq hpq
    have h1 : layerPos hk p.1 = layerPos hk q.1 := congrArg Prod.fst hpq
    have h2 : layerSuccPos hk p.2 = layerSuccPos hk q.2 := congrArg Prod.snd hpq
    apply Prod.ext
    · apply Fin.ext
      have h1v := congrArg Fin.val h1
      simpa [layerPos] using h1v
    · apply Fin.ext
      have h2v := congrArg Fin.val h2
      simp [layerSuccPos] at h2v
      omega
  · intro q hq
    have hq' : q.1 < q.2 := mem_orderedEdges.mp hq
    have hi : q.1.val < k - 1 := by
      have := q.2.isLt
      have := hq'
      simp only [Fin.lt_def] at this
      omega
    have hj : q.2.val - 1 < k - 1 := by
      have := q.2.isLt
      omega
    refine ⟨(⟨q.1.val, hi⟩, ⟨q.2.val - 1, hj⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.mk_le_mk]
      have := hq'
      simp only [Fin.lt_def] at this
      omega
    · apply Prod.ext
      · apply Fin.ext
        rfl
      · apply Fin.ext
        unfold layerSuccPos
        simp
        omega
  · intro p _
    rfl

set_option maxHeartbeats 4000000 in
lemma sum_condWeight_orderedEdges_eq {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (hk : 0 < k) {c : γ} (hc : μ c ≠ 0) :
    (∑ i0 : Fin k, ∑ e ∈ orderedEdges k,
        condWeight μ (BadEdge R e.1 e.2) i0 c)
      = (∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
        + ((k - 2 : ℕ) : ℝ) * layerS hk μ R := by
  classical
  rw [Finset.sum_comm]
  have hstep : (∑ e ∈ orderedEdges k, ∑ i0 : Fin k,
        condWeight μ (BadEdge R e.1 e.2) i0 c)
      = ∑ e ∈ orderedEdges k,
          (fcond μ R e.1 e.2 e.1 c + fcond μ R e.1 e.2 e.2 c
            + ((k - 2 : ℕ) : ℝ) * delta μ R e.1 e.2) := by
    apply Finset.sum_congr rfl
    intro e he
    exact sum_condWeight_BadEdge_eq hμ R (mem_orderedEdges.mp he) hc
  have hT : (∑ e ∈ orderedEdges k,
        (fcond μ R e.1 e.2 e.1 c + fcond μ R e.1 e.2 e.2 c))
      = (∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0) := by
    rw [orderedEdges, Finset.sum_filter]
    rw [Fintype.sum_prod_type]
  have hdelta : (∑ e ∈ orderedEdges k, delta μ R e.1 e.2)
      = layerS hk μ R := (layerS_eq_sum_orderedEdges_delta hk μ R).symm
  rw [hstep]
  calc
    (∑ e ∈ orderedEdges k,
        (fcond μ R e.1 e.2 e.1 c + fcond μ R e.1 e.2 e.2 c
          + ((k - 2 : ℕ) : ℝ) * delta μ R e.1 e.2))
        = (∑ e ∈ orderedEdges k,
            (fcond μ R e.1 e.2 e.1 c + fcond μ R e.1 e.2 e.2 c))
          + ((k - 2 : ℕ) : ℝ) * (∑ e ∈ orderedEdges k, delta μ R e.1 e.2) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = (∑ i : Fin k, ∑ j : Fin k,
          if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
        + ((k - 2 : ℕ) : ℝ) * layerS hk μ R := by
        rw [hT, hdelta]

lemma eventProb_badUnion_le_layerS {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (hk : 0 < k) :
    eventProb μ (BadUnion R) ≤ layerS hk μ R := by
  classical
  have hw := wEv_union_le_sum (W := wordWeight μ) (wordWeight_nonneg hμ.1)
    (orderedEdges k) (fun e x => BadEdge R e.1 e.2 x)
  have hleft : wEv (wordWeight μ) (fun x => ∃ e ∈ orderedEdges k, BadEdge R e.1 e.2 x)
      = eventProb μ (BadUnion R) := by
    rw [wEv_wordWeight_eq_eventProb]
    apply eventProb_congr
    intro x
    exact (badUnion_iff_exists_orderedEdges R x).symm
  have hright : (∑ e ∈ orderedEdges k,
        wEv (wordWeight μ) (fun x => BadEdge R e.1 e.2 x))
      = ∑ e ∈ orderedEdges k, delta μ R e.1 e.2 := by
    apply Finset.sum_congr rfl
    intro e _
    rw [wEv_wordWeight_eq_eventProb]
    rfl
  rw [hleft, hright, ← layerS_eq_sum_orderedEdges_delta hk μ R] at hw
  exact hw

set_option maxHeartbeats 4000000 in
theorem incidence_upper_of_isMax [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (hk : 0 < k) (hk2 : 2 ≤ k)
    (hmax : ∀ ν : γ → ℝ, IsProbability ν →
      eventProb ν (GoodWord R) ≤ eventProb μ (GoodWord R))
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) →
      ∀ d : γ, μ d ≠ 0 → fcond μ R a b v d ≤ M)
    {c : γ} (hc : μ c ≠ 0) :
    (∑ i : Fin k, ∑ j : Fin k,
        if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
      ≤ 2 * layerS hk μ R
        + (k : ℝ) * (1 / 2 * (((orderedEdges k).card : ℝ) ^ 2) * M ^ 2) := by
  classical
  let C : ℝ := 1 / 2 * (((orderedEdges k).card : ℝ) ^ 2) * M ^ 2
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k)))
    (fun i0 _ => condWeight_badUnion_ge (i0 := i0) hμ R hc hM0 hM)
  have hsub : (∑ i0 : Fin k, ((∑ e ∈ orderedEdges k,
        condWeight μ (BadEdge R e.1 e.2) i0 c) - C))
      = (∑ i0 : Fin k, ∑ e ∈ orderedEdges k,
          condWeight μ (BadEdge R e.1 e.2) i0 c) - (k : ℝ) * C := by
    have hss := Finset.sum_sub_distrib (s := (Finset.univ : Finset (Fin k)))
      (f := fun i0 : Fin k => ∑ e ∈ orderedEdges k,
        condWeight μ (BadEdge R e.1 e.2) i0 c)
      (g := fun _ : Fin k => C)
    rw [hss]
    simp [C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hopt := sum_condWeight_badUnion_eq_of_isMax (hk := hk) hμ R hmax hc
  have hlow : (∑ i0 : Fin k, ∑ e ∈ orderedEdges k,
      condWeight μ (BadEdge R e.1 e.2) i0 c) - (k : ℝ) * C
      ≤ (k : ℝ) * (1 - eventProb μ (GoodWord R)) := by
    rw [← hsub, ← hopt]
    exact hsum
  have htot := sum_condWeight_orderedEdges_eq hμ R hk hc
  have hle : (∑ i : Fin k, ∑ j : Fin k,
        if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
        + ((k - 2 : ℕ) : ℝ) * layerS hk μ R - (k : ℝ) * C
      ≤ (k : ℝ) * (1 - eventProb μ (GoodWord R)) := by
    rw [← htot]
    exact hlow
  have hcomp : 1 - eventProb μ (GoodWord R) = eventProb μ (BadUnion R) := by
    have hc1 := eventProb_compl hμ (BadUnion R)
    have hEq : eventProb μ (fun x => ¬ BadUnion R x)
        = eventProb μ (GoodWord R) := by
      apply eventProb_congr
      intro x
      constructor
      · intro hx
        by_contra hg
        exact hx ((badUnion_compl R x).mpr hg)
      · intro hg hx
        exact ((badUnion_compl R x).mp hx) hg
    rw [hEq] at hc1
    linarith
  have hunion := eventProb_badUnion_le_layerS hμ R hk
  have hSnonneg : 0 ≤ layerS hk μ R := by
    have := hunion
    have hnonneg : 0 ≤ eventProb μ (BadUnion R) := eventProb_nonneg hμ.1 _
    linarith
  rw [hcomp] at hle
  have hk2cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    rw [Nat.cast_sub hk2]
    norm_num
  rw [hk2cast] at hle
  have hknonneg : 0 ≤ (k : ℝ) := by positivity
  have hkBad : (k : ℝ) * eventProb μ (BadUnion R)
      ≤ (k : ℝ) * layerS hk μ R :=
    mul_le_mul_of_nonneg_left hunion hknonneg
  have hcombine : (∑ i : Fin k, ∑ j : Fin k,
        if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
        + ((k : ℝ) - 2) * layerS hk μ R - (k : ℝ) * C
      ≤ (k : ℝ) * layerS hk μ R := le_trans hle hkBad
  have hpoly : ((k : ℝ) - 2) * layerS hk μ R
      = (k : ℝ) * layerS hk μ R - 2 * layerS hk μ R := by ring
  rw [hpoly] at hcombine
  change (∑ i : Fin k, ∑ j : Fin k,
        if i < j then (fcond μ R i j i c + fcond μ R i j j c) else 0)
      ≤ 2 * layerS hk μ R + (k : ℝ) * C
  linarith [hcombine]
end UniformTuran
