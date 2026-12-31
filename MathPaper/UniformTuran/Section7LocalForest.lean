import MathPaper.UniformTuran.Section7LocalEdgeExact
import MathPaper.UniformTuran.CoreExtension

/-!
# Section 7 (`lem:local`): mixed-law telescoping and forest leaf integration

For a family of row laws `Λ : Fin (m + 1) → (Fin m → Fin q) → ℝ`, we define
the mixed-law bad-edge probability `mixedRowGaugeBadProb P Λ H` and the
single-vertex conditional bad probability `mixedRowGaugeCondProb P Λ H r z`.

We prove:
1. Single-vertex telescoping and centering (`abs_rowGaugeBadProb_sub_le_of_condProb_bound`);
2. Leaf integration bounds (`mixedRowGaugeCondProb_leaf_bounds`) and full
   acyclic induction (`mixedRowGaugeCondProb_acyclic_bounds`);
3. Both paper estimates (`abs_rowGaugeBadProb_sub_constantRowLaw_le_rank` for
   arbitrary `H` and `abs_rowGaugeBadProb_sub_constantRowLaw_le_acyclic` for
   acyclic `H`);
4. The bundled bound `sum_abs_rank_ge_four_and_forest3_sub_nu0_le` covering
   all subgraphs of rank `≥ 4` and all three-edge forests.
-/

namespace UniformTuran

open Finset

/-! ### Layer index helper -/

/-- The layer index used at vertex `u` on the edge `{u, w}` (for `u ≠ w`). -/
def layerAt {m : ℕ} (u w : Fin (m + 1)) (h : u ≠ w) : Fin m :=
  if hlt : u.val < w.val then
    ⟨w.val - 1, by have := w.isLt; omega⟩
  else
    ⟨w.val, by
      have hne : u.val ≠ w.val := fun he => h (Fin.ext he)
      have := u.isLt; omega⟩

lemma layerAt_of_lt {m : ℕ} {u w : Fin (m + 1)} (h : u ≠ w) (hlt : u.val < w.val) :
    layerAt u w h = ⟨w.val - 1, by have := w.isLt; omega⟩ := by
  unfold layerAt; rw [dif_pos hlt]

lemma layerAt_of_gt {m : ℕ} {u w : Fin (m + 1)} (h : u ≠ w) (hgt : w.val < u.val) :
    layerAt u w h = ⟨w.val, by have := u.isLt; omega⟩ := by
  unfold layerAt; rw [dif_neg (by omega)]

lemma layerAt_injective {m : ℕ} (u : Fin (m + 1)) :
    ∀ (w1 w2 : Fin (m + 1)) (h1 : u ≠ w1) (h2 : u ≠ w2),
      layerAt u w1 h1 = layerAt u w2 h2 → w1 = w2 := by
  intro w1 w2 h1 h2 heq
  have hv := congrArg Fin.val heq
  have hne1 : u.val ≠ w1.val := fun h => h1 (Fin.ext h)
  have hne2 : u.val ≠ w2.val := fun h => h2 (Fin.ext h)
  by_cases hl1 : u.val < w1.val <;> by_cases hl2 : u.val < w2.val
  · simp only [layerAt, dif_pos hl1, dif_pos hl2] at hv
    exact Fin.ext (by omega)
  · simp only [layerAt, dif_pos hl1, dif_neg hl2] at hv
    omega
  · simp only [layerAt, dif_neg hl1, dif_pos hl2] at hv
    omega
  · simp only [layerAt, dif_neg hl1, dif_neg hl2] at hv
    exact Fin.ext hv

lemma layerAt_surjective {m : ℕ} (u : Fin (m + 1)) (s : Fin m) :
    ∃ (w : Fin (m + 1)) (h : u ≠ w), layerAt u w h = s := by
  by_cases hs : s.val < u.val
  · refine ⟨⟨s.val, by omega⟩, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · rw [layerAt_of_gt _ (by dsimp; omega)]
  · refine ⟨⟨s.val + 1, by omega⟩, ?_, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · rw [layerAt_of_lt _ (by dsimp; omega)]
      ext; dsimp

/-- Characterization of the single-edge bad condition in terms of `layerAt` and `edgeGauge`. -/
lemma edgeBad_iff_layerAt {m q : ℕ} (P : Fin m → Equiv.Perm (Fin q))
    {u w : Fin (m + 1)} (hne : u ≠ w)
    (cu cw : Fin m → Fin q) :
    (∀ i j : Fin (m + 1), ∀ _hij : i.val < j.val,
      ((i = u ∧ j = w) ∨ (i = w ∧ j = u)) →
      (if i = u then cw else cu) ⟨i.val, by omega⟩
        = gaugePerm P i j _hij ((if i = u then cu else cw) ⟨j.val - 1, by omega⟩))
    ↔ cu (layerAt u w hne) = edgeGauge P w u (cw (layerAt w u hne.symm)) := by
  have hvne : u.val ≠ w.val := fun h => hne (Fin.ext h)
  by_cases hlt : u.val < w.val
  · rw [layerAt_of_lt hne hlt, layerAt_of_gt hne.symm hlt, edgeGauge_of_gt P w u hlt]
    constructor
    · intro h
      have h1 := h u w hlt (Or.inl ⟨rfl, rfl⟩)
      simp only [↓reduceIte] at h1
      rw [h1]
      simp
    · intro h i j hij hor
      rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [↓reduceIte]
        rw [h]
        simp
      · omega
  · have hgt : w.val < u.val := by omega
    rw [layerAt_of_gt hne hgt, layerAt_of_lt hne.symm hgt, edgeGauge_of_lt P w u hgt]
    constructor
    · intro h
      have h1 := h w u hgt (Or.inr ⟨rfl, rfl⟩)
      have hwu : w ≠ u := hne.symm
      simpa [hwu] using h1
    · intro h i j hij hor
      rcases hor with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · subst hi; subst hj; omega
      · subst hi; subst hj
        have hwu : i ≠ j := hne.symm
        simpa [hwu] using h

lemma rowGaugeBadEvent_eq_deleteEdge_and {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} {u w : Fin (m + 1)}
    (hadj : H.Adj u w) (hleaf : ∀ x, H.Adj u x → x = w)
    (C : Fin (m + 1) → (Fin m → Fin q)) :
    rowGaugeBadEvent P H C ↔
      rowGaugeBadEvent P (H.deleteEdges {s(u, w)}) C
        ∧ C u (layerAt u w hadj.ne)
            = edgeGauge P w u (C w (layerAt w u hadj.ne.symm)) := by
  have hne : u ≠ w := hadj.ne
  have hvne : u.val ≠ w.val := fun h => hne (Fin.ext h)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j hij hadj'
      exact h i j hij hadj'.1
    · by_cases hlt : u.val < w.val
      · rw [layerAt_of_lt hne hlt, layerAt_of_gt hne.symm hlt, edgeGauge_of_gt P w u hlt]
        have h1 := h u w hlt hadj
        change C w ⟨u.val, by omega⟩ = gaugePerm P u w hlt (C u ⟨w.val - 1, by omega⟩) at h1
        rw [h1]
        simp
      · have hgt : w.val < u.val := by omega
        rw [layerAt_of_gt hne hgt, layerAt_of_lt hne.symm hgt, edgeGauge_of_lt P w u hgt]
        exact h w u hgt hadj.symm
  · rintro ⟨hrest, hedge⟩ i j hij hadjH
    by_cases hmem : s(i, j) = s(u, w)
    · rw [Sym2.eq_iff] at hmem
      rcases hmem with ⟨hi, hj⟩ | ⟨hi, hj⟩
      · subst hi; subst hj
        rw [layerAt_of_lt hne hij, layerAt_of_gt hne.symm hij,
          edgeGauge_of_gt P j i hij] at hedge
        change C j ⟨i.val, by omega⟩ = gaugePerm P i j hij (C i ⟨j.val - 1, by omega⟩)
        rw [hedge]
        simp
      · subst hi; subst hj
        rw [layerAt_of_gt hne hij, layerAt_of_lt hne.symm hij,
          edgeGauge_of_lt P i j hij] at hedge
        exact hedge
    · exact hrest i j hij (by
        rw [SimpleGraph.deleteEdges_adj]
        exact ⟨hadjH, fun hset => hmem (Set.mem_singleton_iff.mp hset)⟩)

lemma rowGaugeBadEvent_deleteEdges_indep {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} {u w : Fin (m + 1)}
    (hadj : H.Adj u w) (hleaf : ∀ x, H.Adj u x → x = w)
    {C C' : Fin (m + 1) → (Fin m → Fin q)}
    (hagree : ∀ t : Fin (m + 1), t ≠ u → C t = C' t) :
    rowGaugeBadEvent P (H.deleteEdges {s(u, w)}) C ↔
      rowGaugeBadEvent P (H.deleteEdges {s(u, w)}) C' := by
  have hnotu : ∀ i j, (H.deleteEdges {s(u, w)}).Adj i j → i ≠ u ∧ j ≠ u := by
    intro i j hij
    rw [SimpleGraph.deleteEdges_adj] at hij
    refine ⟨?_, ?_⟩
    · intro hi; subst hi
      have heq := hleaf j hij.1
      subst heq
      exact hij.2 (Set.mem_singleton _)
    · intro hj; subst hj
      have heq := hleaf i hij.1.symm
      subst heq
      exact hij.2 (by rw [Sym2.eq_swap]; exact Set.mem_singleton _)
  constructor
  · intro h i j hij hadj'
    obtain ⟨hi, hj⟩ := hnotu i j hadj'
    rw [← hagree j hj, ← hagree i hi]
    exact h i j hij hadj'
  · intro h i j hij hadj'
    obtain ⟨hi, hj⟩ := hnotu i j hadj'
    rw [hagree j hj, hagree i hi]
    exact h i j hij hadj'

/-! ### Mixed product laws and single-vertex telescoping -/

/-- Product weight under vertex-dependent row laws `Λ`. -/
def mixedWordWeight {k : ℕ} {γ : Type*} (Λ : Fin k → γ → ℝ) (c : Fin k → γ) : ℝ :=
  ∏ i : Fin k, Λ i (c i)

/-- Probability of an event under a vertex-dependent product law `Λ`. -/
noncomputable def mixedEventProb {k : ℕ} {γ : Type*} [Fintype γ]
    (Λ : Fin k → γ → ℝ) (E : (Fin k → γ) → Prop) : ℝ := by
  classical
  exact ∑ c : Fin k → γ, if E c then mixedWordWeight Λ c else 0

/-- Bad-edge probability `p_Λ(H)` under a vertex-dependent product law `Λ`. -/
noncomputable def mixedRowGaugeBadProb {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (Λ : Fin (m + 1) → (Fin m → Fin q) → ℝ)
    (H : SimpleGraph (Fin (m + 1))) : ℝ :=
  mixedEventProb Λ (rowGaugeBadEvent P H)

/-- Conditional bad-edge probability given `C r = z`, under `∏_{i ≠ r} Λ i`. -/
noncomputable def mixedRowGaugeCondProb {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (Λ : Fin (m + 1) → (Fin m → Fin q) → ℝ)
    (H : SimpleGraph (Fin (m + 1)))
    (r : Fin (m + 1)) (z : Fin m → Fin q) : ℝ := by
  classical
  exact ∑ c : Fin (m + 1) → (Fin m → Fin q),
    if c r = z ∧ rowGaugeBadEvent P H c then
      ∏ i ∈ Finset.univ.erase r, Λ i (c i)
    else 0

lemma mixedRowGaugeBadProb_const {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (μ : (Fin m → Fin q) → ℝ)
    (H : SimpleGraph (Fin (m + 1))) :
    mixedRowGaugeBadProb P (fun _ => μ) H = rowGaugeBadProb P μ H := by
  classical
  unfold mixedRowGaugeBadProb mixedEventProb mixedWordWeight rowGaugeBadProb eventProb wordWeight
  simp

lemma mixedRowGaugeBadProb_eq_sum_cond {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (Λ : Fin (m + 1) → (Fin m → Fin q) → ℝ)
    (H : SimpleGraph (Fin (m + 1)))
    (r : Fin (m + 1)) :
    mixedRowGaugeBadProb P Λ H
      = ∑ z : Fin m → Fin q, Λ r z * mixedRowGaugeCondProb P Λ H r z := by
  classical
  unfold mixedRowGaugeBadProb mixedEventProb mixedWordWeight mixedRowGaugeCondProb
  have hterm : ∀ z : Fin m → Fin q,
      Λ r z * (∑ c : Fin (m + 1) → (Fin m → Fin q),
        if c r = z ∧ rowGaugeBadEvent P H c then
          ∏ i ∈ Finset.univ.erase r, Λ i (c i)
        else 0)
      = ∑ c : Fin (m + 1) → (Fin m → Fin q),
        if c r = z then
          (if rowGaugeBadEvent P H c then ∏ i : Fin (m + 1), Λ i (c i) else 0)
        else 0 := by
    intro z
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    by_cases hcr : c r = z
    · by_cases hbad : rowGaugeBadEvent P H c
      · simp only [hcr, hbad, and_self, ↓reduceIte]
        rw [← hcr]
        exact Finset.mul_prod_erase Finset.univ (fun i => Λ i (c i)) (Finset.mem_univ r)
      · simp [hcr, hbad]
    · simp [hcr]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp

lemma mixedRowGaugeCondProb_update_eq {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (Λ : Fin (m + 1) → (Fin m → Fin q) → ℝ)
    (H : SimpleGraph (Fin (m + 1)))
    (r : Fin (m + 1)) (ρ : (Fin m → Fin q) → ℝ) (z : Fin m → Fin q) :
    mixedRowGaugeCondProb P (Function.update Λ r ρ) H r z
      = mixedRowGaugeCondProb P Λ H r z := by
  classical
  unfold mixedRowGaugeCondProb
  apply Finset.sum_congr rfl
  intro c _
  split_ifs
  · apply Finset.prod_congr rfl
    intro i hi
    have hne : i ≠ r := (Finset.mem_erase.mp hi).1
    simp [Function.update_of_ne hne]
  · rfl

lemma mixedRowGaugeBadProb_update_sub {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    (Λ : Fin (m + 1) → (Fin m → Fin q) → ℝ)
    (H : SimpleGraph (Fin (m + 1)))
    (r : Fin (m + 1)) (μ ν : (Fin m → Fin q) → ℝ) :
    mixedRowGaugeBadProb P (Function.update Λ r μ) H
      - mixedRowGaugeBadProb P (Function.update Λ r ν) H
      = ∑ z : Fin m → Fin q, (μ z - ν z) * mixedRowGaugeCondProb P Λ H r z := by
  rw [mixedRowGaugeBadProb_eq_sum_cond P (Function.update Λ r μ) H r,
    mixedRowGaugeBadProb_eq_sum_cond P (Function.update Λ r ν) H r]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro z _
  rw [mixedRowGaugeCondProb_update_eq, mixedRowGaugeCondProb_update_eq]
  simp only [Function.update_self]
  ring

lemma abs_sum_sub_mul_le_labelLawL1 {m q : ℕ}
    {μ ν : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hν : IsLabelLaw ν)
    (F : (Fin m → Fin q) → ℝ) (c0 B : ℝ)
    (hB : ∀ z : Fin m → Fin q, |F z - c0| ≤ B) :
    |∑ z : Fin m → Fin q, (μ z - ν z) * F z| ≤ labelLawL1 μ ν * B := by
  have hzero : (∑ z : Fin m → Fin q, (μ z - ν z) * c0) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hμ.2, hν.2, sub_self, zero_mul]
  have hshift : (∑ z : Fin m → Fin q, (μ z - ν z) * F z)
      = ∑ z : Fin m → Fin q, (μ z - ν z) * (F z - c0) := by
    calc
      (∑ z, (μ z - ν z) * F z)
          = (∑ z, (μ z - ν z) * F z) - (∑ z, (μ z - ν z) * c0) := by rw [hzero, sub_zero]
      _ = ∑ z, (μ z - ν z) * (F z - c0) := by
            rw [← Finset.sum_sub_distrib]
            apply Finset.sum_congr rfl; intro z _; ring
  rw [hshift]
  unfold labelLawL1
  calc
    |∑ z, (μ z - ν z) * (F z - c0)|
        ≤ ∑ z, |(μ z - ν z) * (F z - c0)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z, |μ z - ν z| * |F z - c0| := by simp_rw [abs_mul]
    _ ≤ ∑ z, |μ z - ν z| * B := by
          apply Finset.sum_le_sum
          intro z _
          exact mul_le_mul_of_nonneg_left (hB z) (abs_nonneg _)
    _ = (∑ z, |μ z - ν z|) * B := by rw [← Finset.sum_mul]

/-- Interpolation sequence `t ↦ (if i < t then μ else ν)`. -/
def interpLaw {k : ℕ} {γ : Type*} (μ ν : γ → ℝ) (t : ℕ) : Fin k → γ → ℝ :=
  fun i => if i.val < t then μ else ν

lemma interpLaw_zero {k : ℕ} {γ : Type*} (μ ν : γ → ℝ) :
    interpLaw (k := k) μ ν 0 = fun _ => ν := by
  funext i; simp [interpLaw]

lemma interpLaw_full {k : ℕ} {γ : Type*} (μ ν : γ → ℝ) :
    interpLaw (k := k) μ ν k = fun _ => μ := by
  funext i; simp [interpLaw, i.isLt]

lemma interpLaw_succ_eq_update {k : ℕ} {γ : Type*} (μ ν : γ → ℝ) (t : Fin k) :
    interpLaw (k := k) μ ν (t.val + 1)
      = Function.update (interpLaw (k := k) μ ν t.val) t μ := by
  funext i
  by_cases hi : i = t
  · subst hi; simp [interpLaw]
  · rw [Function.update_of_ne hi]
    have hne : i.val ≠ t.val := fun h => hi (Fin.ext h)
    unfold interpLaw
    by_cases hlt : i.val < t.val
    · rw [if_pos (by omega), if_pos hlt]
    · rw [if_neg (by omega), if_neg hlt]

lemma interpLaw_eq_update_self {k : ℕ} {γ : Type*} (μ ν : γ → ℝ) (t : Fin k) :
    interpLaw (k := k) μ ν t.val
      = Function.update (interpLaw (k := k) μ ν t.val) t ν := by
  funext i
  by_cases hi : i = t
  · subst hi; simp [interpLaw]
  · rw [Function.update_of_ne hi]

/-- General telescoping bound: if every intermediate conditional probability
differs from `c0` by at most `B`, then `|p_μ(H) - p_ν(H)| ≤ (m + 1) · ‖μ - ν‖₁ · B`. -/
lemma abs_rowGaugeBadProb_sub_le_of_condProb_bound {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {μ ν : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hν : IsLabelLaw ν)
    (H : SimpleGraph (Fin (m + 1))) (c0 B : ℝ)
    (hcond : ∀ (t : Fin (m + 1)) (z : Fin m → Fin q),
      |mixedRowGaugeCondProb P (interpLaw μ ν t.val) H t z - c0| ≤ B) :
    |rowGaugeBadProb P μ H - rowGaugeBadProb P ν H|
      ≤ ((m + 1 : ℕ) : ℝ) * labelLawL1 μ ν * B := by
  let f : ℕ → ℝ := fun t => mixedRowGaugeBadProb P (interpLaw μ ν t) H
  have htel : f (m + 1) - f 0 = ∑ t : Fin (m + 1), (f (t.val + 1) - f t.val) := by
    rw [Fin.sum_univ_eq_sum_range (fun t => f (t + 1) - f t) (m + 1)]
    exact (Finset.sum_range_sub f (m + 1)).symm
  have hfm : f (m + 1) = rowGaugeBadProb P μ H := by
    dsimp [f]; rw [interpLaw_full, mixedRowGaugeBadProb_const]
  have hf0 : f 0 = rowGaugeBadProb P ν H := by
    dsimp [f]; rw [interpLaw_zero, mixedRowGaugeBadProb_const]
  rw [← hfm, ← hf0, htel]
  calc
    |∑ t : Fin (m + 1), (f (t.val + 1) - f t.val)|
        ≤ ∑ t : Fin (m + 1), |f (t.val + 1) - f t.val| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _t : Fin (m + 1), labelLawL1 μ ν * B := by
          apply Finset.sum_le_sum
          intro t _
          dsimp [f]
          rw [interpLaw_succ_eq_update μ ν t]
          conv_lhs =>
            arg 1; arg 2
            rw [interpLaw_eq_update_self μ ν t]
          rw [mixedRowGaugeBadProb_update_sub]
          exact abs_sum_sub_mul_le_labelLawL1 hμ hν _ c0 B (hcond t)
    _ = ((m + 1 : ℕ) : ℝ) * labelLawL1 μ ν * B := by
          simp [mul_assoc]

/-! ### Conditional probability monotonicity and leaf integration -/

lemma mixedRowGaugeCondProb_nonneg {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {Λ : Fin (m + 1) → (Fin m → Fin q) → ℝ}
    (hΛ : ∀ i z, 0 ≤ Λ i z)
    (H : SimpleGraph (Fin (m + 1))) (r : Fin (m + 1)) (z : Fin m → Fin q) :
    0 ≤ mixedRowGaugeCondProb P Λ H r z := by
  classical
  unfold mixedRowGaugeCondProb
  apply Finset.sum_nonneg
  intro c _
  split_ifs
  · exact Finset.prod_nonneg (fun i _ => hΛ i (c i))
  · rfl

lemma mixedRowGaugeCondProb_anti {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {Λ : Fin (m + 1) → (Fin m → Fin q) → ℝ}
    (hΛ : ∀ i z, 0 ≤ Λ i z)
    {H H' : SimpleGraph (Fin (m + 1))} (hHH' : H' ≤ H)
    (r : Fin (m + 1)) (z : Fin m → Fin q) :
    mixedRowGaugeCondProb P Λ H r z ≤ mixedRowGaugeCondProb P Λ H' r z := by
  classical
  unfold mixedRowGaugeCondProb
  apply Finset.sum_le_sum
  intro c _
  by_cases h1 : c r = z ∧ rowGaugeBadEvent P H c
  · have h2 : c r = z ∧ rowGaugeBadEvent P H' c :=
      ⟨h1.1, fun i j hij hadj => h1.2 i j hij (hHH' hadj)⟩
    rw [if_pos h1, if_pos h2]
  · rw [if_neg h1]
    split_ifs
    · exact Finset.prod_nonneg (fun i _ => hΛ i (c i))
    · rfl

lemma mixedRowGaugeCondProb_bot {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {Λ : Fin (m + 1) → (Fin m → Fin q) → ℝ}
    (hΛ : ∀ i, IsLabelLaw (Λ i))
    (r : Fin (m + 1)) (z : Fin m → Fin q) :
    mixedRowGaugeCondProb P Λ (⊥ : SimpleGraph (Fin (m + 1))) r z = 1 := by
  classical
  let S := {i : Fin (m + 1) // i ≠ r}
  let e : (Fin (m + 1) → (Fin m → Fin q)) ≃ (Fin m → Fin q) × (S → (Fin m → Fin q)) :=
    { toFun := fun c => (c r, fun i => c i.1)
      invFun := fun x i => if h : i = r then x.1 else x.2 ⟨i, h⟩
      left_inv := fun c => by funext i; by_cases h : i = r <;> simp [h]
      right_inv := fun ⟨a, f⟩ => by
        apply Prod.ext
        · simp
        · funext i; simp [i.2] }
  have hbot : ∀ c, rowGaugeBadEvent P (⊥ : SimpleGraph (Fin (m + 1))) c :=
    fun _ _ _ _ h => absurd h (by simp)
  unfold mixedRowGaugeCondProb
  rw [Fintype.sum_equiv e _ (fun x =>
    if x.1 = z then ∏ i : S, Λ i.1 (x.2 i) else 0)]
  · rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single z]
    · simp only [↓reduceIte]
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one (fun i _ => (hΛ i.1).2)
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ z) h
  · intro c
    simp only [hbot, and_true, e, Equiv.coe_fn_mk]
    split_ifs
    · rw [← Finset.prod_subtype (Finset.univ.erase r)
        (fun i => by simp [Finset.mem_erase]) (fun i => Λ i (c i))]
    · rfl

/-- Leaf integration step for `mixedRowGaugeCondProb`: peeling off a leaf `u ≠ r`
multiplies the conditional probability by a factor in `[lo, hi]`. -/
lemma mixedRowGaugeCondProb_leaf_bounds {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {Λ : Fin (m + 1) → (Fin m → Fin q) → ℝ}
    (hΛ : ∀ i, IsLabelLaw (Λ i))
    {H : SimpleGraph (Fin (m + 1))} {r u w : Fin (m + 1)}
    (hur : u ≠ r) (hadj : H.Adj u w) (hleaf : ∀ x, H.Adj u x → x = w)
    (z : Fin m → Fin q) {lo hi : ℝ} (hlo0 : 0 ≤ lo)
    (hmarg : ∀ (s : Fin m) (a : Fin q),
      lo ≤ labelMarginal (Λ u) s a ∧ labelMarginal (Λ u) s a ≤ hi) :
    let H' := H.deleteEdges {s(u, w)}
    lo * mixedRowGaugeCondProb P Λ H' r z ≤ mixedRowGaugeCondProb P Λ H r z
      ∧ mixedRowGaugeCondProb P Λ H r z ≤ hi * mixedRowGaugeCondProb P Λ H' r z := by
  classical
  intro H'
  let S := {i : Fin (m + 1) // i ≠ u}
  let e : (Fin (m + 1) → (Fin m → Fin q)) ≃ (Fin m → Fin q) × (S → (Fin m → Fin q)) :=
    { toFun := fun c => (c u, fun i => c i.1)
      invFun := fun x i => if h : i = u then x.1 else x.2 ⟨i, h⟩
      left_inv := fun c => by funext i; by_cases h : i = u <;> simp [h]
      right_inv := fun ⟨a, f⟩ => by
        apply Prod.ext
        · simp
        · funext i; simp [i.2] }
  let s : Fin m := layerAt u w hadj.ne
  let t : Fin m := layerAt w u hadj.ne.symm
  let g : Equiv.Perm (Fin q) := edgeGauge P w u
  have hwu : w ≠ u := hadj.ne.symm
  have hru : r ≠ u := hur.symm
  let W : (S → (Fin m → Fin q)) → ℝ := fun f =>
    ∏ i ∈ Finset.univ.erase (⟨r, hru⟩ : S), Λ i.1 (f i)
  have hW0 : ∀ f, 0 ≤ W f := fun f =>
    Finset.prod_nonneg (fun i _ => (hΛ i.1).1 (f i))
  let goodRest : (S → (Fin m → Fin q)) → Prop := fun f =>
    f ⟨r, hru⟩ = z ∧ rowGaugeBadEvent P H' (e.symm (f ⟨w, hwu⟩, f))
  have hprod_split : ∀ (cu : Fin m → Fin q) (f : S → (Fin m → Fin q)),
      (∏ i ∈ Finset.univ.erase r, Λ i (e.symm (cu, f) i))
        = Λ u cu * W f := by
    intro cu f
    have hu_mem : u ∈ Finset.univ.erase r := by simp [hur]
    rw [← Finset.mul_prod_erase (Finset.univ.erase r)
      (fun i => Λ i (e.symm (cu, f) i)) hu_mem]
    have hcu : e.symm (cu, f) u = cu := by simp [e]
    rw [hcu]
    congr 1
    dsimp [W]
    refine Finset.prod_bij
      (fun i hi => (⟨i, (Finset.mem_erase.mp hi).1⟩ : S)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_erase, ne_eq, Subtype.mk.injEq, Finset.mem_univ, and_true]
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    · intro i₁ _ i₂ _ h
      exact congrArg Subtype.val h
    · intro j hj
      have hjr : j.1 ≠ r := by
        intro heq
        exact (Finset.mem_erase.mp hj).1 (Subtype.ext heq)
      exact ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_erase.mpr ⟨hjr, Finset.mem_univ _⟩⟩, rfl⟩
    · intro i hi
      have hiu : i ≠ u := (Finset.mem_erase.mp hi).1
      simp [e, hiu]
  have hcondH : mixedRowGaugeCondProb P Λ H r z
      = ∑ f : S → (Fin m → Fin q),
          if goodRest f then labelMarginal (Λ u) s (g (f ⟨w, hwu⟩ t)) * W f else 0 := by
    unfold mixedRowGaugeCondProb
    rw [Fintype.sum_equiv e _ (fun x =>
      if x.2 ⟨r, hru⟩ = z ∧ rowGaugeBadEvent P H (e.symm x) then
        Λ u x.1 * W x.2
      else 0)]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hg : goodRest f
      · rw [if_pos hg]
        unfold labelMarginal
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro cu _
        have hbad : rowGaugeBadEvent P H (e.symm (cu, f))
            ↔ cu s = g (f ⟨w, hwu⟩ t) := by
          rw [rowGaugeBadEvent_eq_deleteEdge_and P hadj hleaf]
          have hindep := rowGaugeBadEvent_deleteEdges_indep P hadj hleaf
            (C := e.symm (cu, f)) (C' := e.symm (f ⟨w, hwu⟩, f))
            (by intro i hi; simp [e, hi])
          rw [hindep]
          have heu : e.symm (cu, f) u = cu := by simp [e]
          have hew : e.symm (cu, f) w = f ⟨w, hwu⟩ := by simp [e, hwu]
          rw [heu, hew]
          exact ⟨fun h => h.2, fun h => ⟨hg.2, h⟩⟩
        rw [hbad]
        have hr : f ⟨r, hru⟩ = z := hg.1
        by_cases hc : cu s = g (f ⟨w, hwu⟩ t)
        · simp [hr, hc]
        · simp [hr, hc]
      · rw [if_neg hg]
        apply Finset.sum_eq_zero
        intro cu _
        have hnot : ¬ (f ⟨r, hru⟩ = z ∧ rowGaugeBadEvent P H (e.symm (cu, f))) := by
          intro h
          apply hg
          refine ⟨h.1, ?_⟩
          have hrest := ((rowGaugeBadEvent_eq_deleteEdge_and P hadj hleaf _).mp h.2).1
          exact (rowGaugeBadEvent_deleteEdges_indep P hadj hleaf
            (C := e.symm (cu, f)) (C' := e.symm (f ⟨w, hwu⟩, f))
            (by intro i hi; simp [e, hi])).mp hrest
        simp [hnot]
    · intro c
      have hcr : (e c).2 ⟨r, hru⟩ = c r := rfl
      have hsymm : e.symm (e c) = c := e.symm_apply_apply c
      rw [hcr, hsymm]
      split_ifs
      · have hs := hprod_split (c u) (fun i => c i.1)
        change (∏ i ∈ Finset.univ.erase r, Λ i (e.symm (e c) i)) = Λ u (c u) * W (fun i => c i.1) at hs
        rw [hsymm] at hs
        exact hs
      · rfl
  have hcondH' : mixedRowGaugeCondProb P Λ H' r z
      = ∑ f : S → (Fin m → Fin q), if goodRest f then W f else 0 := by
    unfold mixedRowGaugeCondProb
    rw [Fintype.sum_equiv e _ (fun x =>
      if x.2 ⟨r, hru⟩ = z ∧ rowGaugeBadEvent P H' (e.symm x) then
        Λ u x.1 * W x.2
      else 0)]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro f _
      by_cases hg : goodRest f
      · rw [if_pos hg]
        calc
          (∑ cu : Fin m → Fin q,
              if f ⟨r, hru⟩ = z ∧ rowGaugeBadEvent P H' (e.symm (cu, f)) then
                Λ u cu * W f
              else 0)
              = ∑ cu : Fin m → Fin q, Λ u cu * W f := by
                apply Finset.sum_congr rfl
                intro cu _
                have hindep := rowGaugeBadEvent_deleteEdges_indep P hadj hleaf
                  (C := e.symm (cu, f)) (C' := e.symm (f ⟨w, hwu⟩, f))
                  (by intro i hi; simp [e, hi])
                rw [if_pos ⟨hg.1, hindep.mpr hg.2⟩]
          _ = (∑ cu : Fin m → Fin q, Λ u cu) * W f := by rw [← Finset.sum_mul]
          _ = W f := by rw [(hΛ u).2, one_mul]
      · rw [if_neg hg]
        apply Finset.sum_eq_zero
        intro cu _
        have hnot : ¬ (f ⟨r, hru⟩ = z ∧ rowGaugeBadEvent P H' (e.symm (cu, f))) := by
          intro h
          apply hg
          refine ⟨h.1, ?_⟩
          exact (rowGaugeBadEvent_deleteEdges_indep P hadj hleaf
            (C := e.symm (cu, f)) (C' := e.symm (f ⟨w, hwu⟩, f))
            (by intro i hi; simp [e, hi])).mp h.2
        simp [hnot]
    · intro c
      have hcr : (e c).2 ⟨r, hru⟩ = c r := rfl
      have hsymm : e.symm (e c) = c := e.symm_apply_apply c
      rw [hcr, hsymm]
      split_ifs
      · have hs := hprod_split (c u) (fun i => c i.1)
        change (∏ i ∈ Finset.univ.erase r, Λ i (e.symm (e c) i)) = Λ u (c u) * W (fun i => c i.1) at hs
        rw [hsymm] at hs
        exact hs
      · rfl
  rw [hcondH, hcondH', Finset.mul_sum, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro f _
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hmarg s (g (f ⟨w, hwu⟩ t))).1 (hW0 f)
    · simp
  · apply Finset.sum_le_sum
    intro f _
    split_ifs
    · exact mul_le_mul_of_nonneg_right (hmarg s (g (f ⟨w, hwu⟩ t))).2 (hW0 f)
    · simp

/-- Full leaf-integration bounds for an acyclic graph `H`:
`lo ^ (graphRank H) ≤ mixedRowGaugeCondProb P Λ H r z ≤ hi ^ (graphRank H)`. -/
lemma mixedRowGaugeCondProb_acyclic_bounds {m q : ℕ}
    (P : Fin m → Equiv.Perm (Fin q))
    {Λ : Fin (m + 1) → (Fin m → Fin q) → ℝ}
    (hΛ : ∀ i, IsLabelLaw (Λ i))
    {lo hi : ℝ} (hlo0 : 0 ≤ lo) (hlo_hi : lo ≤ hi)
    (hmarg : ∀ (i : Fin (m + 1)) (s : Fin m) (a : Fin q),
      lo ≤ labelMarginal (Λ i) s a ∧ labelMarginal (Λ i) s a ≤ hi)
    (r : Fin (m + 1)) (z : Fin m → Fin q)
    {H : SimpleGraph (Fin (m + 1))} (hH : H.IsAcyclic) :
    lo ^ (graphRank H) ≤ mixedRowGaugeCondProb P Λ H r z
      ∧ mixedRowGaugeCondProb P Λ H r z ≤ hi ^ (graphRank H) := by
  have hmain : ∀ (n : ℕ) (G : SimpleGraph (Fin (m + 1))),
      G.edgeSet.ncard = n → G.IsAcyclic →
      lo ^ n ≤ mixedRowGaugeCondProb P Λ G r z
        ∧ mixedRowGaugeCondProb P Λ G r z ≤ hi ^ n := by
    intro n
    induction n with
    | zero =>
        intro G hn _
        have hempty : G.edgeSet = ∅ := (Set.ncard_eq_zero (hs := Set.toFinite _)).mp hn
        have hbot : G = (⊥ : SimpleGraph (Fin (m + 1))) := by
          ext a b
          constructor
          · intro hab
            have : s(a, b) ∈ G.edgeSet := hab
            rw [hempty] at this
            exact absurd this (Set.notMem_empty _)
          · intro h; exact absurd h (by simp)
        subst hbot
        rw [mixedRowGaugeCondProb_bot P hΛ r z]
        simp
    | succ n ih =>
        intro G hn hG
        have hne : G.edgeSet.Nonempty := by
          have hpos : 0 < G.edgeSet.ncard := by omega
          exact Set.nonempty_of_ncard_ne_zero (by omega)
        obtain ⟨x, y, hxy, ⟨wx, hwx, hux⟩, ⟨wy, hwy, huy⟩⟩ :=
          exists_two_leaves_of_isAcyclic hG hne
        obtain ⟨u, w, hur, hadj, hleaf⟩ :
            ∃ u w, u ≠ r ∧ G.Adj u w ∧ ∀ t, G.Adj u t → t = w := by
          by_cases hxr : x = r
          · subst hxr; exact ⟨y, wy, hxy.symm, hwy, huy⟩
          · exact ⟨x, wx, hxr, hwx, hux⟩
        let G' := G.deleteEdges {s(u, w)}
        have hG'ac : G'.IsAcyclic := hG.anti (fun _ _ h => h.1)
        have hset : G'.edgeSet = G.edgeSet \ {s(u, w)} := by
          simp [G', SimpleGraph.edgeSet_deleteEdges]
        have hmem : s(u, w) ∈ G.edgeSet := hadj
        have hcard' : G'.edgeSet.ncard = n := by
          rw [hset, Set.ncard_diff_singleton_of_mem hmem, hn]
          omega
        obtain ⟨ihL, ihU⟩ := ih G' hcard' hG'ac
        obtain ⟨hL, hU⟩ := mixedRowGaugeCondProb_leaf_bounds P hΛ hur hadj hleaf z hlo0 (hmarg u)
        have hhi0 : 0 ≤ hi := le_trans hlo0 hlo_hi
        constructor
        · calc
            lo ^ (n + 1) = lo * lo ^ n := by ring
            _ ≤ lo * mixedRowGaugeCondProb P Λ G' r z := mul_le_mul_of_nonneg_left ihL hlo0
            _ ≤ mixedRowGaugeCondProb P Λ G r z := hL
        · calc
            mixedRowGaugeCondProb P Λ G r z
                ≤ hi * mixedRowGaugeCondProb P Λ G' r z := hU
            _ ≤ hi * hi ^ n := mul_le_mul_of_nonneg_left ihU hhi0
            _ = hi ^ (n + 1) := by ring
  rw [graphRank_eq_edgeSet_ncard_of_acyclic hH]
  exact hmain H.edgeSet.ncard H rfl hH

/-! ### Marginal-deviation corollaries for `μ` and `ν = constantRowLaw w` -/

lemma abs_labelMarginal_sub_uniform_le_of_dev {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hq1 : 1 ≤ q)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (s : Fin m) (a : Fin q) :
    |labelMarginal μ s a - (q : ℝ)⁻¹| ≤ Real.sqrt C * ((q : ℝ) ^ 2)⁻¹ := by
  have hsq : (labelMarginal μ s a - (q : ℝ)⁻¹) ^ 2 ≤ C * ((q : ℝ) ^ 4)⁻¹ :=
    le_trans (sq_labelMarginal_sub_uniform_le_coordinateDeviation μ s a) (hdev s)
  have hsq' : (labelMarginal μ s a - (q : ℝ)⁻¹) ^ 2
      ≤ (Real.sqrt C * ((q : ℝ) ^ 2)⁻¹) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC0]
    have hpow : (((q : ℝ) ^ 2)⁻¹) ^ 2 = ((q : ℝ) ^ 4)⁻¹ := by
      rw [inv_pow, ← pow_mul]
    rw [hpow]
    exact hsq
  exact abs_le_of_sq_le_sq hsq' (by positivity)

lemma abs_averageLabelMarginal_sub_uniform_le_of_dev {m q : ℕ} (hm : 0 < m)
    {μ : (Fin m → Fin q) → ℝ} {C : ℝ} (hC0 : 0 ≤ C) (hq1 : 1 ≤ q)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (a : Fin q) :
    |averageLabelMarginal μ a - (q : ℝ)⁻¹| ≤ Real.sqrt C * ((q : ℝ) ^ 2)⁻¹ := by
  have hsq : (averageLabelMarginal μ a - (q : ℝ)⁻¹) ^ 2 ≤ C * ((q : ℝ) ^ 4)⁻¹ :=
    sq_averageLabelMarginal_sub_uniform_le_of_coordinate_bound hm hdev a
  have hsq' : (averageLabelMarginal μ a - (q : ℝ)⁻¹) ^ 2
      ≤ (Real.sqrt C * ((q : ℝ) ^ 2)⁻¹) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC0]
    have hpow : (((q : ℝ) ^ 2)⁻¹) ^ 2 = ((q : ℝ) ^ 4)⁻¹ := by
      rw [inv_pow, ← pow_mul]
    rw [hpow]
    exact hsq
  exact abs_le_of_sq_le_sq hsq' (by positivity)

lemma abs_pow_sub_pow_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ r : ℕ, |x ^ r - y ^ r| ≤ (r : ℝ) * (max x y) ^ (r - 1) * |x - y| := by
  intro r
  induction r with
  | zero => simp
  | succ n ih =>
      have hm0 : 0 ≤ max x y := le_trans hx (le_max_left x y)
      have hxle : x ≤ max x y := le_max_left x y
      have hyle : y ≤ max x y := le_max_right x y
      have hstep : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by
        ring
      rw [hstep]
      calc
        |x * (x ^ n - y ^ n) + (x - y) * y ^ n|
            ≤ |x * (x ^ n - y ^ n)| + |(x - y) * y ^ n| := abs_add_le _ _
        _ = x * |x ^ n - y ^ n| + |x - y| * y ^ n := by
              rw [abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg (pow_nonneg hy n)]
        _ ≤ max x y * ((n : ℝ) * (max x y) ^ (n - 1) * |x - y|)
              + |x - y| * (max x y) ^ n := by
              apply add_le_add
              · exact mul_le_mul hxle ih (abs_nonneg _) hm0
              · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hyle n) (abs_nonneg _)
        _ = ((n : ℝ) + 1) * (max x y) ^ n * |x - y| := by
              cases n with
              | zero => simp
              | succ k =>
                  simp only [Nat.add_sub_cancel, Nat.cast_succ]
                  ring
        _ = ((n + 1 : ℕ) : ℝ) * (max x y) ^ (n + 1 - 1) * |x - y| := by
              simp [Nat.cast_succ]

lemma interpLaw_isLabelLaw {m q : ℕ}
    {μ ν : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hν : IsLabelLaw ν)
    (t : ℕ) (i : Fin (m + 1)) : IsLabelLaw (interpLaw μ ν t i) := by
  unfold interpLaw
  split_ifs <;> assumption

lemma interpLaw_marginal_bounds {m q : ℕ} (hm : 0 < m)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) {C : ℝ} (hC0 : 0 ≤ C) (hq1 : 1 ≤ q)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (t : ℕ) (i : Fin (m + 1)) (s : Fin m) (a : Fin q) :
    max 0 ((q : ℝ)⁻¹ - Real.sqrt C * ((q : ℝ) ^ 2)⁻¹)
      ≤ labelMarginal (interpLaw μ (constantRowLaw (m := m) (averageLabelMarginal μ)) t i) s a
    ∧ labelMarginal (interpLaw μ (constantRowLaw (m := m) (averageLabelMarginal μ)) t i) s a
      ≤ (q : ℝ)⁻¹ + Real.sqrt C * ((q : ℝ) ^ 2)⁻¹ := by
  have hdev_eq : |labelMarginal
      (interpLaw μ (constantRowLaw (m := m) (averageLabelMarginal μ)) t i) s a - (q : ℝ)⁻¹|
      ≤ Real.sqrt C * ((q : ℝ) ^ 2)⁻¹ := by
    unfold interpLaw
    split_ifs
    · exact abs_labelMarginal_sub_uniform_le_of_dev hC0 hq1 hdev s a
    · rw [labelMarginal_constantRowLaw hm]
      exact abs_averageLabelMarginal_sub_uniform_le_of_dev hm hC0 hq1 hdev a
  have hnn : 0 ≤ labelMarginal
      (interpLaw μ (constantRowLaw (m := m) (averageLabelMarginal μ)) t i) s a := by
    unfold labelMarginal
    apply Finset.sum_nonneg
    intro x _
    split_ifs
    · exact (interpLaw_isLabelLaw hμ (hμ.constantRowLaw_averageLabelMarginal hm) t i).1 x
    · rfl
  have habs := abs_le.mp hdev_eq
  exact ⟨max_le hnn (by linarith), by linarith⟩

/-- General rank bound:
`|p_μ(H) - p_ν(H)| ≤ 2 (m + 1) ((1 + √C) / q)^(graphRank H) · R`. -/
theorem abs_rowGaugeBadProb_sub_constantRowLaw_le_rank {m q : ℕ} (hm : 0 < m)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) {C : ℝ} (hC0 : 0 ≤ C) (hq1 : 1 ≤ q)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    (H : SimpleGraph (Fin (m + 1))) :
    |rowGaugeBadProb P μ H
        - rowGaugeBadProb P (constantRowLaw (m := m) (averageLabelMarginal μ)) H|
      ≤ 2 * ((m + 1 : ℕ) : ℝ)
          * ((1 + Real.sqrt C) * (q : ℝ)⁻¹) ^ (graphRank H)
          * nonconstantRowMass μ := by
  let ν := constantRowLaw (m := m) (averageLabelMarginal μ)
  have hν : IsLabelLaw ν := hμ.constantRowLaw_averageLabelMarginal hm
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  let lo : ℝ := max 0 ((q : ℝ)⁻¹ - Real.sqrt C * ((q : ℝ) ^ 2)⁻¹)
  let hi : ℝ := (q : ℝ)⁻¹ + Real.sqrt C * ((q : ℝ) ^ 2)⁻¹
  have hhi_le : hi ≤ (1 + Real.sqrt C) * (q : ℝ)⁻¹ := by
    dsimp [hi]
    have hinv : ((q : ℝ) ^ 2)⁻¹ ≤ (q : ℝ)⁻¹ := by
      have hqle : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      exact inv_anti₀ hqpos hqle
    nlinarith [Real.sqrt_nonneg C, hinv]
  have hlo0 : 0 ≤ lo := le_max_left _ _
  have hlo_hi : lo ≤ hi := max_le (by dsimp [hi]; positivity) (by
    dsimp [hi]
    have h0 : 0 ≤ Real.sqrt C * ((q : ℝ) ^ 2)⁻¹ := by positivity
    linarith)
  obtain ⟨F, hFle, hFac, hFrank⟩ := exists_spanningForest_same_graphRank H
  have hbound : |rowGaugeBadProb P μ H - rowGaugeBadProb P ν H|
      ≤ ((m + 1 : ℕ) : ℝ) * labelLawL1 μ ν * ((1 + Real.sqrt C) * (q : ℝ)⁻¹) ^ (graphRank H) := by
    apply abs_rowGaugeBadProb_sub_le_of_condProb_bound P hμ hν H 0
    intro t z
    rw [sub_zero]
    have hnn := mixedRowGaugeCondProb_nonneg P
      (fun i x => (interpLaw_isLabelLaw hμ hν t.val i).1 x) H t z
    rw [abs_of_nonneg hnn]
    have hanti := mixedRowGaugeCondProb_anti P
      (fun i x => (interpLaw_isLabelLaw hμ hν t.val i).1 x) hFle t z
    have hup := (mixedRowGaugeCondProb_acyclic_bounds P
      (interpLaw_isLabelLaw hμ hν t.val) hlo0 hlo_hi
      (interpLaw_marginal_bounds hm hμ hC0 hq1 hdev t.val) t z hFac).2
    rw [hFrank] at hup
    exact le_trans (le_trans hanti hup)
      (pow_le_pow_left₀ (by dsimp [hi]; positivity) hhi_le _)
  have hL1 := labelLawL1_constantRowLaw_le_two_mul_nonconstantRowMass hμ hm
  have hpow0 : 0 ≤ ((1 + Real.sqrt C) * (q : ℝ)⁻¹) ^ (graphRank H) := by positivity
  calc
    |rowGaugeBadProb P μ H - rowGaugeBadProb P ν H|
        ≤ ((m + 1 : ℕ) : ℝ) * labelLawL1 μ ν
            * ((1 + Real.sqrt C) * (q : ℝ)⁻¹) ^ (graphRank H) := hbound
    _ ≤ ((m + 1 : ℕ) : ℝ) * (2 * nonconstantRowMass μ)
            * ((1 + Real.sqrt C) * (q : ℝ)⁻¹) ^ (graphRank H) := by
          apply mul_le_mul_of_nonneg_right _ hpow0
          exact mul_le_mul_of_nonneg_left hL1 (by positivity)
    _ = 2 * ((m + 1 : ℕ) : ℝ)
            * ((1 + Real.sqrt C) * (q : ℝ)⁻¹) ^ (graphRank H)
            * nonconstantRowMass μ := by ring

/-- Forest cancellation bound: for acyclic `H` of rank `r`, the marginal
approximation `ρ_s, w = h + O(h²)` gains an extra factor of `h`. -/
theorem abs_rowGaugeBadProb_sub_constantRowLaw_le_acyclic {m q : ℕ} (hm : 0 < m)
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) {C : ℝ} (hC0 : 0 ≤ C) (hq1 : 1 ≤ q)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    (P : Fin m → Equiv.Perm (Fin q))
    {H : SimpleGraph (Fin (m + 1))} (hH : H.IsAcyclic) :
    |rowGaugeBadProb P μ H
        - rowGaugeBadProb P (constantRowLaw (m := m) (averageLabelMarginal μ)) H|
      ≤ 2 * ((m + 1 : ℕ) : ℝ) * (graphRank H : ℝ) * Real.sqrt C
          * (1 + Real.sqrt C) ^ (graphRank H - 1)
          * ((q : ℝ)⁻¹) ^ (graphRank H + 1)
          * nonconstantRowMass μ := by
  let ν := constantRowLaw (m := m) (averageLabelMarginal μ)
  have hν : IsLabelLaw ν := hμ.constantRowLaw_averageLabelMarginal hm
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  let δ : ℝ := Real.sqrt C * ((q : ℝ) ^ 2)⁻¹
  let h : ℝ := (q : ℝ)⁻¹
  let lo : ℝ := max 0 (h - δ)
  let hi : ℝ := h + δ
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have hh0 : 0 ≤ h := by dsimp [h]; positivity
  have hlo0 : 0 ≤ lo := le_max_left _ _
  have hlo_hi : lo ≤ hi := max_le (by dsimp [hi]; positivity) (by dsimp [hi]; linarith)
  have hhi_le : hi ≤ (1 + Real.sqrt C) * h := by
    dsimp [hi, δ, h]
    have hinv : ((q : ℝ) ^ 2)⁻¹ ≤ (q : ℝ)⁻¹ := by
      have hqle : (q : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      exact inv_anti₀ hqpos hqle
    nlinarith [Real.sqrt_nonneg C, hinv]
  have hdiff_hi : |hi - h| ≤ δ := by
    dsimp [hi]; rw [show h + δ - h = δ by ring, abs_of_nonneg hδ0]
  have hdiff_lo : |lo - h| ≤ δ := by
    apply abs_le.mpr
    constructor
    · have : h - δ ≤ lo := le_max_right _ _
      linarith
    · have : lo ≤ h := max_le hh0 (by linarith)
      linarith
  let r := graphRank H
  let B : ℝ := (r : ℝ) * Real.sqrt C * (1 + Real.sqrt C) ^ (r - 1) * h ^ (r + 1)
  have hpow_diff : ∀ {x : ℝ}, 0 ≤ x → x ≤ hi → |x - h| ≤ δ → |x ^ r - h ^ r| ≤ B := by
    intro x hx0 hxhi hxd
    have h1 := abs_pow_sub_pow_le hx0 hh0 r
    have hmax : max x h ≤ hi := max_le hxhi (by dsimp [hi]; linarith)
    have hmax0 : 0 ≤ max x h := le_trans hh0 (le_max_right x h)
    calc
      |x ^ r - h ^ r|
          ≤ (r : ℝ) * (max x h) ^ (r - 1) * |x - h| := h1
      _ ≤ (r : ℝ) * ((1 + Real.sqrt C) * h) ^ (r - 1) * δ := by
            apply mul_le_mul
            · apply mul_le_mul_of_nonneg_left
              · exact pow_le_pow_left₀ hmax0 (le_trans hmax hhi_le) _
              · positivity
            · exact hxd
            · exact abs_nonneg _
            · positivity
      _ ≤ B := by
            dsimp [B, δ, h]
            rw [mul_pow]
            cases r with
            | zero => simp
            | succ k =>
                have hpow : ((q : ℝ)⁻¹) ^ (k + 1 - 1) * ((q : ℝ) ^ 2)⁻¹
                    = ((q : ℝ)⁻¹) ^ (k + 1 + 1) := by
                  simp only [Nat.add_sub_cancel, inv_pow]
                  rw [← mul_inv, ← pow_add]
                calc
                  ((k + 1 : ℕ) : ℝ) * ((1 + Real.sqrt C) ^ (k + 1 - 1)
                        * ((q : ℝ)⁻¹) ^ (k + 1 - 1)) * (Real.sqrt C * ((q : ℝ) ^ 2)⁻¹)
                      = ((k + 1 : ℕ) : ℝ) * Real.sqrt C * (1 + Real.sqrt C) ^ (k + 1 - 1)
                          * (((q : ℝ)⁻¹) ^ (k + 1 - 1) * ((q : ℝ) ^ 2)⁻¹) := by ring
                  _ = ((k + 1 : ℕ) : ℝ) * Real.sqrt C * (1 + Real.sqrt C) ^ (k + 1 - 1)
                          * ((q : ℝ)⁻¹) ^ (k + 1 + 1) := by rw [hpow]
                  _ ≤ _ := le_rfl
  have hbound : |rowGaugeBadProb P μ H - rowGaugeBadProb P ν H|
      ≤ ((m + 1 : ℕ) : ℝ) * labelLawL1 μ ν * B := by
    apply abs_rowGaugeBadProb_sub_le_of_condProb_bound P hμ hν H (h ^ r) B
    intro t z
    obtain ⟨hL, hU⟩ := mixedRowGaugeCondProb_acyclic_bounds P
      (interpLaw_isLabelLaw hμ hν t.val) hlo0 hlo_hi
      (interpLaw_marginal_bounds hm hμ hC0 hq1 hdev t.val) t z hH
    have hL' := abs_le.mp (hpow_diff hlo0 hlo_hi hdiff_lo)
    have hU' := abs_le.mp (hpow_diff (le_trans hlo0 hlo_hi) le_rfl hdiff_hi)
    apply abs_le.mpr
    exact ⟨by linarith, by linarith⟩
  have hL1 := labelLawL1_constantRowLaw_le_two_mul_nonconstantRowMass hμ hm
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  calc
    |rowGaugeBadProb P μ H - rowGaugeBadProb P ν H|
        ≤ ((m + 1 : ℕ) : ℝ) * labelLawL1 μ ν * B := hbound
    _ ≤ ((m + 1 : ℕ) : ℝ) * (2 * nonconstantRowMass μ) * B := by
          apply mul_le_mul_of_nonneg_right _ hB0
          exact mul_le_mul_of_nonneg_left hL1 (by positivity)
    _ = 2 * ((m + 1 : ℕ) : ℝ) * (graphRank H : ℝ) * Real.sqrt C
          * (1 + Real.sqrt C) ^ (graphRank H - 1)
          * ((q : ℝ)⁻¹) ^ (graphRank H + 1)
          * nonconstantRowMass μ := by
          dsimp [B, r, h]; ring

/-- Combined bound for all subgraphs of rank `≥ 4` and all three-edge forests:
`∑_{T ∈ F} |p_μ(H_T) - p_{ν₀}(H_T)| ≤ C₁ · q⁻¹ · X₀ + C₂ · q⁻⁴ · R`. -/
theorem sum_abs_rank_ge_four_and_forest3_sub_nu0_le {m q : ℕ}
    {μ : (Fin m → Fin q) → ℝ} (hμ : IsLabelLaw μ) (hm : 0 < m)
    (hq1 : 1 ≤ q) {C : ℝ} (hC0 : 0 ≤ C)
    (E : Finset (Fin q)) (hE : E.Nonempty)
    (hEc : (Finset.univ \ E).Nonempty)
    (hdev : ∀ s : Fin m,
      coordinateMarginalDeviationSq μ s ≤ C * ((q : ℝ) ^ 4)⁻¹)
    {p r : Equiv.Perm (Fin q)} (hgood : GoodMatchingLaw p r)
    (hEdef : E = standardExceptional p)
    (P : Fin m → Equiv.Perm (Fin q))
    (hPfam : StandardTemplateFamily p P) :
    let H : Finset (Sym2 (Fin (m + 1))) → SimpleGraph (Fin (m + 1)) :=
      fun T => SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin (m + 1))))
    let v : Fin q → ℝ := groupAverageVector (averageLabelMarginal μ) E
    let F : Finset (Finset (Sym2 (Fin (m + 1)))) := by
      classical
      exact (allEdges (m + 1)).powerset.filter (fun T =>
        4 ≤ graphRank (H T) ∨ (T.card = 3 ∧ (H T).IsAcyclic))
    let K1 : ℝ := (2 : ℝ) ^ (allEdges (m + 1)).card
      * ((((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
            * (Real.sqrt C + 1) ^ (m + 1 - 2)) / (m : ℝ))
    let K2 : ℝ := (2 : ℝ) ^ (allEdges (m + 1)).card
      * (2 * ((m + 1 : ℕ) : ℝ) * (1 + Real.sqrt C) ^ (m + 1)
          * (1 + ((m + 1 : ℕ) : ℝ) * Real.sqrt C))
    (∑ T ∈ F, |rowGaugeBadProb P μ (H T) - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)|)
      ≤ K1 * (q : ℝ)⁻¹ * paperX0 μ E + K2 * ((q : ℝ)⁻¹) ^ 4 * nonconstantRowMass μ := by
  classical
  intro H v F K1 K2
  let w := averageLabelMarginal μ
  let A : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (m + 1)
    * (Real.sqrt C + 1) ^ (m + 1 - 2)
  let B : ℝ := 2 * ((m + 1 : ℕ) : ℝ) * (1 + Real.sqrt C) ^ (m + 1)
    * (1 + ((m + 1 : ℕ) : ℝ) * Real.sqrt C)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hinv_le_one : (q : ℝ)⁻¹ ≤ 1 := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    exact inv_le_one_of_one_le₀ this
  have hterm : ∀ T ∈ F,
      |rowGaugeBadProb P μ (H T) - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)|
        ≤ (A / (m : ℝ)) * (q : ℝ)⁻¹ * paperX0 μ E
          + B * ((q : ℝ)⁻¹) ^ 4 * nonconstantRowMass μ := by
    intro T hT
    have hTsub : T ⊆ allEdges (m + 1) := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hTcond := (Finset.mem_filter.mp hT).2
    have hr_le : graphRank (H T) ≤ m + 1 := by
      have h := graphRank_eq_vertexCard_sub_components_all (H := H T)
      omega
    have hEdge : (H T).edgeSet.Nonempty := by
      have hrpos : 0 < graphRank (H T) := by
        rcases hTcond with h4 | ⟨hc3, hac⟩
        · omega
        · rw [graphRank_eq_edgeSet_ncard_of_acyclic hac]
          rw [edgeSet_fromEdgeSet_of_subset_allEdges hTsub, Set.ncard_coe_finset, hc3]
          omega
      have hle := graphRank_le_edgeSet_ncard (H T)
      exact Set.nonempty_of_ncard_ne_zero (by omega)
    have hr2 : 2 ≤ graphRank (H T) := by
      rcases hTcond with h4 | ⟨hc3, hac⟩
      · omega
      · rw [graphRank_eq_edgeSet_ncard_of_acyclic hac,
          edgeSet_fromEdgeSet_of_subset_allEdges hTsub, Set.ncard_coe_finset, hc3]
        omega
    -- diagonal part: |p_ν(H T) - p_{ν₀}(H T)|
    have hdiag := rowGaugeBadProb_cyclic_comparison_X0 hμ hm hq1 hC0 E hE hEc hdev
      hgood hEdef P hPfam hEdge
    have hdiag' : |rowGaugeBadProb P (constantRowLaw (m := m) w) (H T)
        - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)|
        ≤ (A / (m : ℝ)) * (q : ℝ)⁻¹ * paperX0 μ E := by
      have hpow : ((q : ℝ)⁻¹) ^ (graphRank (H T) - 1) ≤ (q : ℝ)⁻¹ := by
        have h1 : 1 ≤ graphRank (H T) - 1 := by omega
        calc
          ((q : ℝ)⁻¹) ^ (graphRank (H T) - 1)
              ≤ ((q : ℝ)⁻¹) ^ 1 := pow_le_pow_of_le_one (by positivity) hinv_le_one h1
          _ = (q : ℝ)⁻¹ := pow_one _
      have hA0 : 0 ≤ A := by dsimp [A]; positivity
      have hX0 : 0 ≤ paperX0 μ E := paperX0_nonneg μ E
      have h1 : (m : ℝ) * |rowGaugeBadProb P (constantRowLaw (m := m) w) (H T)
            - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)|
          ≤ A * (q : ℝ)⁻¹ * paperX0 μ E :=
        le_trans hdiag (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow hA0) hX0)
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hmpos]
      simpa [mul_comm, mul_left_comm, mul_assoc] using h1
    -- μ vs ν part
    have hmu_nu : |rowGaugeBadProb P μ (H T)
        - rowGaugeBadProb P (constantRowLaw (m := m) w) (H T)|
        ≤ B * ((q : ℝ)⁻¹) ^ 4 * nonconstantRowMass μ := by
      have hbase1 : (1 : ℝ) ≤ 1 + Real.sqrt C := by linarith [Real.sqrt_nonneg C]
      have hR0 : 0 ≤ nonconstantRowMass μ := hμ.nonconstantRowMass_nonneg
      rcases hTcond with h4 | ⟨hc3, hac⟩
      · have hb := abs_rowGaugeBadProb_sub_constantRowLaw_le_rank hm hμ hC0 hq1 hdev P (H T)
        rw [mul_pow] at hb
        have hpow_q : ((q : ℝ)⁻¹) ^ (graphRank (H T)) ≤ ((q : ℝ)⁻¹) ^ 4 :=
          pow_le_pow_of_le_one (by positivity) hinv_le_one h4
        have hpow_C : (1 + Real.sqrt C) ^ (graphRank (H T)) ≤ (1 + Real.sqrt C) ^ (m + 1) :=
          pow_le_pow_right₀ hbase1 hr_le
        have h1 : (1 : ℝ) ≤ 1 + ((m + 1 : ℕ) : ℝ) * Real.sqrt C := by
          have : 0 ≤ ((m + 1 : ℕ) : ℝ) * Real.sqrt C := by positivity
          linarith
        have hcoef : 2 * ((m + 1 : ℕ) : ℝ) * ((1 + Real.sqrt C) ^ (graphRank (H T))
              * ((q : ℝ)⁻¹) ^ (graphRank (H T)))
            ≤ B * ((q : ℝ)⁻¹) ^ 4 := by
          dsimp [B]
          calc
            2 * ((m + 1 : ℕ) : ℝ) * ((1 + Real.sqrt C) ^ (graphRank (H T))
                  * ((q : ℝ)⁻¹) ^ (graphRank (H T)))
                = (2 * ((m + 1 : ℕ) : ℝ) * (1 + Real.sqrt C) ^ (graphRank (H T)) * 1)
                    * ((q : ℝ)⁻¹) ^ (graphRank (H T)) := by ring
            _ ≤ (2 * ((m + 1 : ℕ) : ℝ) * (1 + Real.sqrt C) ^ (m + 1)
                    * (1 + ((m + 1 : ℕ) : ℝ) * Real.sqrt C)) * ((q : ℝ)⁻¹) ^ 4 := by
                  apply mul_le_mul _ hpow_q (by positivity) (by positivity)
                  apply mul_le_mul _ h1 (by positivity) (by positivity)
                  exact mul_le_mul_of_nonneg_left hpow_C (by positivity)
        exact le_trans hb (mul_le_mul_of_nonneg_right hcoef hR0)
      · have hr3 : graphRank (H T) = 3 := by
          rw [graphRank_eq_edgeSet_ncard_of_acyclic hac,
            edgeSet_fromEdgeSet_of_subset_allEdges hTsub, Set.ncard_coe_finset, hc3]
        have hb := abs_rowGaugeBadProb_sub_constantRowLaw_le_acyclic hm hμ hC0 hq1 hdev P hac
        rw [hr3] at hb
        have hpow_C : (1 + Real.sqrt C) ^ (3 - 1) ≤ (1 + Real.sqrt C) ^ (m + 1) :=
          pow_le_pow_right₀ hbase1 (by omega)
        have h3m : (3 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ m + 1)
        have hcoef : 2 * ((m + 1 : ℕ) : ℝ) * (3 : ℝ) * Real.sqrt C
              * (1 + Real.sqrt C) ^ (3 - 1) * ((q : ℝ)⁻¹) ^ (3 + 1)
            ≤ B * ((q : ℝ)⁻¹) ^ 4 := by
          dsimp [B]
          have hq4 : ((q : ℝ)⁻¹) ^ (3 + 1) = ((q : ℝ)⁻¹) ^ 4 := rfl
          rw [hq4]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have h1 : (3 : ℝ) * Real.sqrt C ≤ 1 + ((m + 1 : ℕ) : ℝ) * Real.sqrt C := by
            have : (3 : ℝ) * Real.sqrt C ≤ ((m + 1 : ℕ) : ℝ) * Real.sqrt C :=
              mul_le_mul_of_nonneg_right h3m (Real.sqrt_nonneg C)
            linarith
          calc
            2 * ((m + 1 : ℕ) : ℝ) * (3 : ℝ) * Real.sqrt C * (1 + Real.sqrt C) ^ (3 - 1)
                = 2 * ((m + 1 : ℕ) : ℝ) * (1 + Real.sqrt C) ^ (3 - 1)
                    * ((3 : ℝ) * Real.sqrt C) := by ring
            _ ≤ 2 * ((m + 1 : ℕ) : ℝ) * (1 + Real.sqrt C) ^ (m + 1)
                    * (1 + ((m + 1 : ℕ) : ℝ) * Real.sqrt C) := by
                  apply mul_le_mul _ h1 (by positivity) (by positivity)
                  exact mul_le_mul_of_nonneg_left hpow_C (by positivity)
        exact le_trans hb (mul_le_mul_of_nonneg_right hcoef hR0)
    have htri : |rowGaugeBadProb P μ (H T)
          - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)|
        ≤ |rowGaugeBadProb P μ (H T) - rowGaugeBadProb P (constantRowLaw (m := m) w) (H T)|
          + |rowGaugeBadProb P (constantRowLaw (m := m) w) (H T)
              - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)| := by
      have := abs_add_le
        (rowGaugeBadProb P μ (H T) - rowGaugeBadProb P (constantRowLaw (m := m) w) (H T))
        (rowGaugeBadProb P (constantRowLaw (m := m) w) (H T)
          - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T))
      simpa using this
    linarith
  have hcard : (F.card : ℝ) ≤ (2 : ℝ) ^ (allEdges (m + 1)).card := by
    have hsub : F ⊆ (allEdges (m + 1)).powerset := Finset.filter_subset _ _
    have hc : F.card ≤ (allEdges (m + 1)).powerset.card := Finset.card_le_card hsub
    rw [Finset.card_powerset] at hc
    exact_mod_cast hc
  calc
    (∑ T ∈ F, |rowGaugeBadProb P μ (H T)
        - rowGaugeBadProb P (constantRowLaw (m := m) v) (H T)|)
        ≤ ∑ _T ∈ F, ((A / (m : ℝ)) * (q : ℝ)⁻¹ * paperX0 μ E
            + B * ((q : ℝ)⁻¹) ^ 4 * nonconstantRowMass μ) :=
          Finset.sum_le_sum hterm
    _ = (F.card : ℝ) * ((A / (m : ℝ)) * (q : ℝ)⁻¹ * paperX0 μ E
            + B * ((q : ℝ)⁻¹) ^ 4 * nonconstantRowMass μ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (allEdges (m + 1)).card
          * ((A / (m : ℝ)) * (q : ℝ)⁻¹ * paperX0 μ E
            + B * ((q : ℝ)⁻¹) ^ 4 * nonconstantRowMass μ) := by
          apply mul_le_mul_of_nonneg_right hcard
          have hX0 : 0 ≤ paperX0 μ E := paperX0_nonneg μ E
          have hR0 : 0 ≤ nonconstantRowMass μ := hμ.nonconstantRowMass_nonneg
          have hA0 : 0 ≤ A := by dsimp [A]; positivity
          have hB0 : 0 ≤ B := by dsimp [B]; positivity
          positivity
    _ = K1 * (q : ℝ)⁻¹ * paperX0 μ E + K2 * ((q : ℝ)⁻¹) ^ 4 * nonconstantRowMass μ := by
          dsimp [K1, K2, A, B]; ring

end UniformTuran
