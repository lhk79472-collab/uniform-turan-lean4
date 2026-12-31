import MathPaper.UniformTuran.Defects
import MathPaper.UniformTuran.Palette

/-!
# Weighted directed degrees and the weighted directed Turán inequality

This file develops the finite weighted digraph language used in Section 3 of
"Uniform Turán densities of graph suspensions".
-/

namespace UniformTuran

open Finset

section WeightedDigraph

variable {V : Type*} [Fintype V]

/-- Weighted out-degree of a vertex with respect to a probability law `ν`. -/
noncomputable def wOut (ν : V → ℝ) (arc : V → V → Prop) (x : V) : ℝ := by
  classical
  exact ∑ y : V, ν y * (if arc x y then (1 : ℝ) else 0)

/-- Weighted in-degree. -/
noncomputable def wIn (ν : V → ℝ) (arc : V → V → Prop) (x : V) : ℝ := by
  classical
  exact ∑ y : V, ν y * (if arc y x then (1 : ℝ) else 0)

/-- The directed defect `g⁺ = 1 - d⁺`. -/
noncomputable def gOut (ν : V → ℝ) (arc : V → V → Prop) (x : V) : ℝ :=
  1 - wOut ν arc x

/-- The directed defect `g⁻ = 1 - d⁻`. -/
noncomputable def gIn (ν : V → ℝ) (arc : V → V → Prop) (x : V) : ℝ :=
  1 - wIn ν arc x

/-- **Unweighted directed Turán inequality** (Lamaison--Wu, Lemma 6; external input).

For a loopless `T_{q+1}`-free digraph on `n ≥ 1` vertices,
`∑_v 1 / (n - max(d⁺(v), d⁻(v))) ≤ q`. -/
axiom directed_turan_unweighted {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (arc : Fin n → Fin n → Prop) [DecidableRel arc]
    (hloop : ∀ v, ¬ arc v v)
    (hT : ¬ ∃ f : Fin (q + 1) → Fin n, Function.Injective f ∧
      ∀ i j : Fin (q + 1), i < j → arc (f i) (f j)) :
    ∑ v : Fin n, ((n : ℝ) - max
      ((Finset.univ.filter (fun u => arc v u)).card : ℝ)
      ((Finset.univ.filter (fun u => arc u v)).card : ℝ))⁻¹ ≤ (q : ℝ)

/-- **Weighted directed Turán inequality** (equation \eqref{eq:CW} of the paper).

Proved from `directed_turan_unweighted` (Lamaison--Wu, Lemma 6) by cloning each
vertex in the positive support proportionally to its weight and approximating
real weights by rationals, as explained in Section 3.1 of the paper. -/
theorem directed_turan_weighted {ν : V → ℝ} (hν : IsProbability ν)
    {arc : V → V → Prop} {q : ℕ} (hq : 0 < q)
    (hloop : ∀ v, ¬ arc v v)
    (hT : ¬ ∃ f : Fin (q + 1) → V, Function.Injective f ∧
      ∀ i j : Fin (q + 1), i < j → arc (f i) (f j)) :
    ∑ v : V, ν v * (1 - max (wOut ν arc v) (wIn ν arc v))⁻¹ ≤ (q : ℝ) := by
  classical
  let S : Finset V := Finset.univ.filter (fun v => 0 < ν v)
  have hS_sum : ∑ v ∈ S, ν v = 1 := by
    rw [← hν.2]
    apply Finset.sum_subset (Finset.subset_univ S)
    intro v _ hv
    have hle : ν v ≤ 0 := by
      by_contra hpos; push Not at hpos
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩)
    exact le_antisymm hle (hν.1 v)
  have hS_ne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hS_sum
    norm_num at hS_sum
  have hD_ge : ∀ (μ : V → ℝ), IsProbability μ → ∀ v : V,
      μ v ≤ 1 - max (wOut μ arc v) (wIn μ arc v) := by
    intro μ hμ v
    have hle_out : wOut μ arc v ≤ 1 - μ v := by
      unfold wOut
      have h1 : (∑ y : V, μ y * if arc v y then (1 : ℝ) else 0)
          ≤ ∑ y ∈ Finset.univ.erase v, μ y := by
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ v)]
        simp only [hloop v, ite_false, mul_zero, add_zero]
        apply Finset.sum_le_sum; intro y _
        split_ifs <;> linarith [hμ.1 y]
      have h2 := Finset.sum_erase_add Finset.univ μ (Finset.mem_univ v)
      linarith [hμ.2]
    have hle_in : wIn μ arc v ≤ 1 - μ v := by
      unfold wIn
      have h1 : (∑ y : V, μ y * if arc y v then (1 : ℝ) else 0)
          ≤ ∑ y ∈ Finset.univ.erase v, μ y := by
        rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ v)]
        simp only [hloop v, ite_false, mul_zero, add_zero]
        apply Finset.sum_le_sum; intro y _
        split_ifs <;> linarith [hμ.1 y]
      have h2 := Finset.sum_erase_add Finset.univ μ (Finset.mem_univ v)
      linarith [hμ.2]
    linarith [max_le hle_out hle_in]
  -- Cloning inequality for positive integer weights on `S`.
  have hclone : ∀ (m : { v : V // v ∈ S } → ℕ), (∀ v, 1 ≤ m v) →
      let N : ℕ := ∑ v : { v : V // v ∈ S }, m v
      let νm : V → ℝ := fun v => if h : v ∈ S then (m ⟨v, h⟩ : ℝ) / (N : ℝ) else 0
      ∑ v ∈ S, νm v * (1 - max (wOut νm arc v) (wIn νm arc v))⁻¹ ≤ (q : ℝ) := by
    intro m hm N νm
    obtain ⟨v0, hv0⟩ := hS_ne
    have hN_pos_nat : 0 < N := by
      have h1 : m ⟨v0, hv0⟩ ≤ N :=
        Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ (⟨v0, hv0⟩ : { v : V // v ∈ S }))
      exact lt_of_lt_of_le (hm ⟨v0, hv0⟩) h1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
    let Clone : Type _ := Σ v : { v : V // v ∈ S }, Fin (m v)
    have hcard : Fintype.card Clone = N := by
      simp [Clone, N, Fintype.card_sigma, Fintype.card_fin]
    let e : Fin N ≃ Clone := (Fintype.equivFinOfCardEq hcard).symm
    let π : Fin N → V := fun z => (e z).1.1
    let arc' : Fin N → Fin N → Prop := fun x y => arc (π x) (π y)
    have hloop' : ∀ x : Fin N, ¬ arc' x x := fun x => hloop (π x)
    have hT' : ¬ ∃ f : Fin (q + 1) → Fin N, Function.Injective f ∧
        ∀ i j : Fin (q + 1), i < j → arc' (f i) (f j) := by
      rintro ⟨f, _, hf⟩
      apply hT
      refine ⟨fun i => π (f i), ?_, hf⟩
      intro i j hij
      change π (f i) = π (f j) at hij
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : arc (π (f i)) (π (f j)) := hf i j hlt; rw [hij] at h1; exact hloop _ h1
      · have h1 : arc (π (f j)) (π (f i)) := hf j i hgt; rw [hij] at h1; exact hloop _ h1
    have hraw := directed_turan_unweighted hN_pos_nat hq arc' hloop' hT'
    have hdeg_out : ∀ v : V,
        ((Finset.univ.filter (fun u : Fin N => arc v (π u))).card : ℝ)
          = (N : ℝ) * wOut νm arc v := by
      intro v
      have hcard_eq : (Finset.univ.filter (fun u : Fin N => arc v (π u))).card
          = ∑ w : { w : V // w ∈ S }, if arc v w.1 then m w else 0 := by
        calc (Finset.univ.filter (fun u : Fin N => arc v (π u))).card
            = (Finset.univ.filter (fun c : Clone => arc v c.1.1)).card := by
              refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
              · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
              · intro u1 _ u2 _ h; exact e.injective h
              · intro c hc; exact ⟨e.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simpa [π] using (Finset.mem_filter.mp hc).2⟩, e.apply_symm_apply c⟩
          _ = ∑ w : { w : V // w ∈ S },
                (Finset.univ.filter (fun c : Clone => arc v c.1.1 ∧ c.1 = w)).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext c; simp
              · intro w1 _ w2 _ hne
                exact Finset.disjoint_left.mpr fun c h1 h2 =>
                  hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
          _ = ∑ w : { w : V // w ∈ S }, if arc v w.1 then m w else 0 := by
              apply Finset.sum_congr rfl; intro w _
              by_cases ha : arc v w.1
              · rw [if_pos ha]
                have heq : (Finset.univ.filter (fun c : Clone => arc v c.1.1 ∧ c.1 = w)).card
                    = (Finset.univ : Finset (Fin (m w))).card := by
                  refine Finset.card_bij (fun c hc => Fin.cast (congrArg m (Finset.mem_filter.mp hc).2.2) c.2)
                    (fun _ _ => Finset.mem_univ _) ?_ ?_
                  · rintro ⟨w1, j1⟩ h1 ⟨w2, j2⟩ h2 hj
                    have hw1 : w1 = w := (Finset.mem_filter.mp h1).2.2
                    have hw2 : w2 = w := (Finset.mem_filter.mp h2).2.2
                    subst hw1; subst hw2
                    exact Sigma.ext rfl (by simpa using hj)
                  · intro j _
                    exact ⟨⟨w, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, rfl⟩, rfl⟩
                rw [heq, Finset.card_univ, Fintype.card_fin]
              · rw [if_neg ha, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro c _ ⟨h1, h2⟩; rw [h2] at h1; exact ha h1
      rw [hcard_eq, Nat.cast_sum]
      unfold wOut
      rw [Finset.mul_sum]
      have hsub_eq : (∑ w : V, (N : ℝ) * (νm w * if arc v w then (1 : ℝ) else 0))
          = ∑ w ∈ S, (N : ℝ) * (νm w * if arc v w then (1 : ℝ) else 0) := by
        symm; apply Finset.sum_subset (Finset.subset_univ S)
        intro w _ hw; simp [νm, hw]
      rw [hsub_eq]
      symm
      rw [← Finset.sum_coe_sort S]
      apply Finset.sum_congr rfl; intro w _
      simp only [νm, dite_eq_left w.2]
      by_cases ha : arc v w.1
      · simp [ha, mul_div_cancel₀ _ hN_pos.ne']
      · simp [ha]
    have hdeg_in : ∀ v : V,
        ((Finset.univ.filter (fun u : Fin N => arc (π u) v)).card : ℝ)
          = (N : ℝ) * wIn νm arc v := by
      intro v
      have hcard_eq : (Finset.univ.filter (fun u : Fin N => arc (π u) v)).card
          = ∑ w : { w : V // w ∈ S }, if arc w.1 v then m w else 0 := by
        calc (Finset.univ.filter (fun u : Fin N => arc (π u) v)).card
            = (Finset.univ.filter (fun c : Clone => arc c.1.1 v)).card := by
              refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
              · intro u hu; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩
              · intro u1 _ u2 _ h; exact e.injective h
              · intro c hc; exact ⟨e.symm c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                  simpa [π] using (Finset.mem_filter.mp hc).2⟩, e.apply_symm_apply c⟩
          _ = ∑ w : { w : V // w ∈ S },
                (Finset.univ.filter (fun c : Clone => arc c.1.1 v ∧ c.1 = w)).card := by
              rw [← Finset.card_biUnion]
              · congr 1; ext c; simp
              · intro w1 _ w2 _ hne
                exact Finset.disjoint_left.mpr fun c h1 h2 =>
                  hne ((Finset.mem_filter.mp h1).2.2.symm.trans (Finset.mem_filter.mp h2).2.2)
          _ = ∑ w : { w : V // w ∈ S }, if arc w.1 v then m w else 0 := by
              apply Finset.sum_congr rfl; intro w _
              by_cases ha : arc w.1 v
              · rw [if_pos ha]
                have heq : (Finset.univ.filter (fun c : Clone => arc c.1.1 v ∧ c.1 = w)).card
                    = (Finset.univ : Finset (Fin (m w))).card := by
                  refine Finset.card_bij (fun c hc => Fin.cast (congrArg m (Finset.mem_filter.mp hc).2.2) c.2)
                    (fun _ _ => Finset.mem_univ _) ?_ ?_
                  · rintro ⟨w1, j1⟩ h1 ⟨w2, j2⟩ h2 hj
                    have hw1 : w1 = w := (Finset.mem_filter.mp h1).2.2
                    have hw2 : w2 = w := (Finset.mem_filter.mp h2).2.2
                    subst hw1; subst hw2
                    exact Sigma.ext rfl (by simpa using hj)
                  · intro j _
                    exact ⟨⟨w, j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, rfl⟩, rfl⟩
                rw [heq, Finset.card_univ, Fintype.card_fin]
              · rw [if_neg ha, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                intro c _ ⟨h1, h2⟩; rw [h2] at h1; exact ha h1
      rw [hcard_eq, Nat.cast_sum]
      unfold wIn
      rw [Finset.mul_sum]
      have hsub_eq : (∑ w : V, (N : ℝ) * (νm w * if arc w v then (1 : ℝ) else 0))
          = ∑ w ∈ S, (N : ℝ) * (νm w * if arc w v then (1 : ℝ) else 0) := by
        symm; apply Finset.sum_subset (Finset.subset_univ S)
        intro w _ hw; simp [νm, hw]
      rw [hsub_eq]
      symm
      rw [← Finset.sum_coe_sort S]
      apply Finset.sum_congr rfl; intro w _
      simp only [νm, dif_pos w.2]
      by_cases ha : arc w.1 v
      · simp [ha, mul_div_cancel₀ _ hN_pos.ne']
      · simp [ha]
    -- Rewrite the sum over `Fin N` as the weighted sum over `S`.
    have hrew : (∑ x : Fin N, ((N : ℝ) - max
          ((Finset.univ.filter (fun u => arc' x u)).card : ℝ)
          ((Finset.univ.filter (fun u => arc' u x)).card : ℝ))⁻¹)
        = ∑ v ∈ S, νm v * (1 - max (wOut νm arc v) (wIn νm arc v))⁻¹ := by
      let term : V → ℝ := fun v => (N : ℝ)⁻¹ * (1 - max (wOut νm arc v) (wIn νm arc v))⁻¹
      have hpt : ∀ x : Fin N, ((N : ℝ) - max
          ((Finset.univ.filter (fun u => arc' x u)).card : ℝ)
          ((Finset.univ.filter (fun u => arc' u x)).card : ℝ))⁻¹ = term (π x) := by
        intro x
        change ((N : ℝ) - max
          ((Finset.univ.filter (fun u => arc (π x) (π u))).card : ℝ)
          ((Finset.univ.filter (fun u => arc (π u) (π x))).card : ℝ))⁻¹ = term (π x)
        rw [hdeg_out (π x), hdeg_in (π x), ← mul_max_of_nonneg _ _ hN_pos.le]
        dsimp [term]
        rw [show (N : ℝ) - (N : ℝ) * max (wOut νm arc (π x)) (wIn νm arc (π x))
            = (N : ℝ) * (1 - max (wOut νm arc (π x)) (wIn νm arc (π x))) by ring, mul_inv]
      rw [Finset.sum_congr rfl fun x _ => hpt x]
      calc (∑ x : Fin N, term (π x))
          = ∑ c : Clone, term c.1.1 := Fintype.sum_equiv e _ _ fun _ => rfl
        _ = ∑ w : { w : V // w ∈ S }, ∑ _j : Fin (m w), term w.1 := by
            rw [Fintype.sum_sigma]
        _ = ∑ w : { w : V // w ∈ S }, (m w : ℝ) * term w.1 := by
            apply Finset.sum_congr rfl; intro w _
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ w : { w : V // w ∈ S }, νm w.1 * (1 - max (wOut νm arc w.1) (wIn νm arc w.1))⁻¹ := by
            apply Finset.sum_congr rfl; intro w _
            simp only [νm, dif_pos w.2, term]; ring
        _ = ∑ v ∈ S, νm v * (1 - max (wOut νm arc v) (wIn νm arc v))⁻¹ := by
            rw [← Finset.sum_coe_sort S]
    rwa [← hrew]
  -- Rational approximation on the positive support `S`.
  have hsum_eq_S : (∑ v : V, ν v * (1 - max (wOut ν arc v) (wIn ν arc v))⁻¹)
      = ∑ v ∈ S, ν v * (1 - max (wOut ν arc v) (wIn ν arc v))⁻¹ := by
    symm; apply Finset.sum_subset (Finset.subset_univ S)
    intro v _ hv
    have h0 : ν v = 0 := le_antisymm (by
      by_contra hpos; push_neg at hpos
      exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩)) (hν.1 v)
    simp [h0]
  rw [hsum_eq_S]
  let δmin : ℝ := S.inf' hS_ne ν
  have hδmin_pos : 0 < δmin := (Finset.lt_inf'_iff hS_ne).mpr fun v hv => (Finset.mem_filter.mp hv).2
  have hδmin_le_D : ∀ v ∈ S, δmin ≤ 1 - max (wOut ν arc v) (wIn ν arc v) := fun v hv =>
    (Finset.inf'_le ν hv).trans (hD_ge ν hν v)
  have hν_le1 : ∀ v : V, ν v ≤ 1 := fun v =>
    (Finset.single_le_sum (fun u _ => hν.1 u) (Finset.mem_univ v)).trans_eq hν.2
  apply le_of_forall_pos_le_add
  intro ε hε
  let K : ℝ := (S.card : ℝ) + 1
  let CS : ℝ := (S.card : ℝ) * (2 / δmin ^ 2) * (K + (S.card : ℝ) * K)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hCS_nn : 0 ≤ CS := by dsimp [CS]; positivity
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (max (max 1 (2 * (S.card : ℝ) * K / δmin)) (CS / ε))
  have hM1 : (1 : ℝ) < (M : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hM_gt
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hM_half : 2 * (S.card : ℝ) * K / δmin < (M : ℝ) :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hM_gt
  have hM_eps : CS / ε < (M : ℝ) := lt_of_le_of_lt (le_max_right _ _) hM_gt
  let m : { v : V // v ∈ S } → ℕ := fun v => Nat.floor ((M : ℝ) * ν v.1) + 1
  have hm_pos : ∀ v, 1 ≤ m v := fun _ => Nat.succ_le_succ (Nat.zero_le _)
  let N : ℕ := ∑ v : { v : V // v ∈ S }, m v
  let νm : V → ℝ := fun v => if h : v ∈ S then (m ⟨v, h⟩ : ℝ) / (N : ℝ) else 0
  have hm_ge : ∀ v : { v : V // v ∈ S }, (M : ℝ) * ν v.1 ≤ (m v : ℝ) := fun v => by
    have := Nat.lt_floor_add_one ((M : ℝ) * ν v.1)
    dsimp [m]; push_cast; linarith
  have hm_le : ∀ v : { v : V // v ∈ S }, (m v : ℝ) ≤ (M : ℝ) * ν v.1 + 1 := fun v => by
    have := Nat.floor_le (mul_nonneg hMpos.le (hν.1 v.1))
    dsimp [m]; push_cast; linarith
  have hN_ge : (M : ℝ) ≤ (N : ℝ) := by
    have hsum : (∑ v : { v : V // v ∈ S }, (M : ℝ) * ν v.1) ≤ ∑ v : { v : V // v ∈ S }, (m v : ℝ) :=
      Finset.sum_le_sum fun v _ => hm_ge v
    rw [← Finset.mul_sum, Finset.sum_coe_sort S ν, hS_sum, mul_one] at hsum
    simpa [N, Nat.cast_sum] using hsum
  have hN_le : (N : ℝ) ≤ (M : ℝ) + (S.card : ℝ) := by
    have hsum : (∑ v : { v : V // v ∈ S }, (m v : ℝ)) ≤ ∑ v : { v : V // v ∈ S }, ((M : ℝ) * ν v.1 + 1) :=
      Finset.sum_le_sum fun v _ => hm_le v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_coe_sort S ν, hS_sum, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_one] at hsum
    simpa [N, Nat.cast_sum] using hsum
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hMpos hN_ge
  have hνm_nn : ∀ v, 0 ≤ νm v := fun v => by
    dsimp [νm]; split_ifs <;> positivity
  have hνm_le1 : ∀ v, νm v ≤ 1 := fun v => by
    dsimp [νm]; split_ifs with hv
    · rw [div_le_one hNpos]
      have h1 := Finset.single_le_sum (fun u _ => Nat.cast_nonneg (m u) : ∀ u ∈ Finset.univ, (0 : ℝ) ≤ (m u : ℝ))
        (Finset.mem_univ ⟨v, hv⟩)
      simpa [N, Nat.cast_sum] using h1
    · norm_num
  have hν_diff : ∀ v : V, |ν v - νm v| ≤ K / (M : ℝ) := fun v => by
    by_cases hv : v ∈ S
    · have heq : ν v - νm v = ((N : ℝ) * ν v - (m ⟨v, hv⟩ : ℝ)) / (N : ℝ) := by
        simp only [νm, dif_pos hv]; field_simp [hNpos.ne']
      have h1 : (M : ℝ) * ν v ≤ (N : ℝ) * ν v := mul_le_mul_of_nonneg_right hN_ge (hν.1 v)
      have h2 : (N : ℝ) * ν v ≤ (M : ℝ) * ν v + (S.card : ℝ) := by
        have := mul_le_mul_of_nonneg_right hN_le (hν.1 v)
        nlinarith [hν_le1 v, (Nat.cast_nonneg S.card : (0 : ℝ) ≤ S.card)]
      have habs : |(N : ℝ) * ν v - (m ⟨v, hv⟩ : ℝ)| ≤ K := by
        rw [abs_le]; dsimp [K]; constructor <;> linarith [hm_ge ⟨v, hv⟩, hm_le ⟨v, hv⟩]
      rw [heq, abs_div, abs_of_pos hNpos]
      calc |(N : ℝ) * ν v - (m ⟨v, hv⟩ : ℝ)| / (N : ℝ)
          ≤ K / (N : ℝ) := div_le_div_of_nonneg_right habs hNpos.le
        _ ≤ K / (M : ℝ) := div_le_div_of_nonneg_left hK_pos.le hMpos hN_ge
    · have h0 : ν v = 0 := le_antisymm (by
        by_contra hpos; push_neg at hpos
        exact hv (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩)) (hν.1 v)
      simp only [h0, νm, dif_neg hv, sub_self, abs_zero]; positivity
  have hD_diff : ∀ v : V,
      |(1 - max (wOut νm arc v) (wIn νm arc v)) - (1 - max (wOut ν arc v) (wIn ν arc v))|
        ≤ (S.card : ℝ) * K / (M : ℝ) := fun v => by
    have hwo : |wOut νm arc v - wOut ν arc v| ≤ (S.card : ℝ) * K / (M : ℝ) := by
      unfold wOut
      rw [← Finset.sum_sub_distrib]
      have hsub : (∑ y : V, (νm y * (if arc v y then (1 : ℝ) else 0) - ν y * (if arc v y then (1 : ℝ) else 0)))
          = ∑ y ∈ S, (νm y - ν y) * (if arc v y then (1 : ℝ) else 0) := by
        trans ∑ y : V, (νm y - ν y) * (if arc v y then (1 : ℝ) else 0)
        · apply Finset.sum_congr rfl; intro y _; ring
        symm; apply Finset.sum_subset (Finset.subset_univ S)
        intro y _ hy
        have h0 : ν y = 0 := le_antisymm (by
          by_contra hpos; push Not at hpos
          exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hpos⟩)) (hν.1 y)
        simp [νm, hy, h0]
      rw [hsub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ y ∈ S, |(νm y - ν y) * (if arc v y then (1 : ℝ) else 0)|
          ≤ ∑ _y ∈ S, K / (M : ℝ) := by
            apply Finset.sum_le_sum; intro y _
            split_ifs
            · rw [mul_one, abs_sub_comm]; exact hν_diff y
            · simp; positivity
        _ = (S.card : ℝ) * K / (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hwi : |wIn νm arc v - wIn ν arc v| ≤ (S.card : ℝ) * K / (M : ℝ) := by
      unfold wIn
      rw [← Finset.sum_sub_distrib]
      have hsub : (∑ y : V, (νm y * (if arc y v then (1 : ℝ) else 0) - ν y * (if arc y v then (1 : ℝ) else 0)))
          = ∑ y ∈ S, (νm y - ν y) * (if arc y v then (1 : ℝ) else 0) := by
        trans ∑ y : V, (νm y - ν y) * (if arc y v then (1 : ℝ) else 0)
        · apply Finset.sum_congr rfl; intro y _; ring
        symm; apply Finset.sum_subset (Finset.subset_univ S)
        intro y _ hy
        have h0 : ν y = 0 := le_antisymm (by
          by_contra hpos; push Not at hpos
          exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hpos⟩)) (hν.1 y)
        simp [νm, hy, h0]
      rw [hsub]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ y ∈ S, |(νm y - ν y) * (if arc y v then (1 : ℝ) else 0)|
          ≤ ∑ _y ∈ S, K / (M : ℝ) := by
            apply Finset.sum_le_sum; intro y _
            split_ifs
            · rw [mul_one, abs_sub_comm]; exact hν_diff y
            · simp; positivity
        _ = (S.card : ℝ) * K / (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [show (1 - max (wOut νm arc v) (wIn νm arc v)) - (1 - max (wOut ν arc v) (wIn ν arc v))
        = max (wOut ν arc v) (wIn ν arc v) - max (wOut νm arc v) (wIn νm arc v) by ring]
    rw [abs_le]
    have hwo' := abs_le.mp hwo
    have hwi' := abs_le.mp hwi
    constructor
    · have : max (wOut νm arc v) (wIn νm arc v)
          ≤ max (wOut ν arc v) (wIn ν arc v) + (S.card : ℝ) * K / (M : ℝ) :=
        max_le (by linarith [le_max_left (wOut ν arc v) (wIn ν arc v)])
          (by linarith [le_max_right (wOut ν arc v) (wIn ν arc v)])
      linarith
    · have : max (wOut ν arc v) (wIn ν arc v)
          ≤ max (wOut νm arc v) (wIn νm arc v) + (S.card : ℝ) * K / (M : ℝ) :=
        max_le (by linarith [le_max_left (wOut νm arc v) (wIn νm arc v)])
          (by linarith [le_max_right (wOut νm arc v) (wIn νm arc v)])
      linarith
  have hDm_ge : ∀ v ∈ S, δmin / 2 ≤ 1 - max (wOut νm arc v) (wIn νm arc v) := fun v hv => by
    have hsmall : (S.card : ℝ) * K / (M : ℝ) ≤ δmin / 2 := by
      have := (div_lt_iff₀ hδmin_pos).mp hM_half
      rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hd := (abs_le.mp (hD_diff v)).1
    linarith [hδmin_le_D v hv]
  have hsum_diff : (∑ v ∈ S, ν v * (1 - max (wOut ν arc v) (wIn ν arc v))⁻¹)
      - (∑ v ∈ S, νm v * (1 - max (wOut νm arc v) (wIn νm arc v))⁻¹) ≤ ε := by
    rw [← Finset.sum_sub_distrib]
    calc ∑ v ∈ S, (ν v * (1 - max (wOut ν arc v) (wIn ν arc v))⁻¹
            - νm v * (1 - max (wOut νm arc v) (wIn νm arc v))⁻¹)
        ≤ ∑ _v ∈ S, (2 / δmin ^ 2) * (K + (S.card : ℝ) * K) / (M : ℝ) := by
          apply Finset.sum_le_sum; intro v hv
          set D := 1 - max (wOut ν arc v) (wIn ν arc v)
          set Dm := 1 - max (wOut νm arc v) (wIn νm arc v)
          have hDpos : 0 < D := lt_of_lt_of_le hδmin_pos (hδmin_le_D v hv)
          have hDmpos : 0 < Dm := lt_of_lt_of_le (by linarith : 0 < δmin / 2) (hDm_ge v hv)
          have hD_le1 : D ≤ 1 := by
            have h0 : 0 ≤ wOut ν arc v := Finset.sum_nonneg fun y _ => by
              split_ifs <;> linarith [hν.1 y]
            linarith [le_max_left (wOut ν arc v) (wIn ν arc v)]
          have hDm_le1 : Dm ≤ 1 := by
            have h0 : 0 ≤ wOut νm arc v := Finset.sum_nonneg fun y _ => by
              split_ifs <;> linarith [hνm_nn y]
            linarith [le_max_left (wOut νm arc v) (wIn νm arc v)]
          have hrew : ν v * D⁻¹ - νm v * Dm⁻¹ = ((ν v - νm v) * Dm + νm v * (Dm - D)) / (D * Dm) := by
            field_simp [hDpos.ne', hDmpos.ne']; ring
          rw [hrew]
          have hnum : (ν v - νm v) * Dm + νm v * (Dm - D) ≤ (K + (S.card : ℝ) * K) / (M : ℝ) := by
            have h1 : (ν v - νm v) * Dm ≤ K / (M : ℝ) :=
              calc (ν v - νm v) * Dm
                  ≤ |ν v - νm v| * Dm := mul_le_mul_of_nonneg_right (le_abs_self _) hDmpos.le
                _ ≤ |ν v - νm v| * 1 := mul_le_mul_of_nonneg_left hDm_le1 (abs_nonneg _)
                _ = |ν v - νm v| := mul_one _
                _ ≤ K / (M : ℝ) := hν_diff v
            have h2 : νm v * (Dm - D) ≤ (S.card : ℝ) * K / (M : ℝ) :=
              calc νm v * (Dm - D)
                  ≤ νm v * |Dm - D| := mul_le_mul_of_nonneg_left (le_abs_self _) (hνm_nn v)
                _ ≤ 1 * |Dm - D| := mul_le_mul_of_nonneg_right (hνm_le1 v) (abs_nonneg _)
                _ = |Dm - D| := one_mul _
                _ ≤ (S.card : ℝ) * K / (M : ℝ) := hD_diff v
            rw [add_div]
            linarith
          have hden : δmin ^ 2 / 2 ≤ D * Dm := by
            have := mul_le_mul (hδmin_le_D v hv) (hDm_ge v hv) (by linarith : 0 ≤ δmin / 2) hDpos.le
            linarith
          calc ((ν v - νm v) * Dm + νm v * (Dm - D)) / (D * Dm)
              ≤ ((K + (S.card : ℝ) * K) / (M : ℝ)) / (D * Dm) :=
                div_le_div_of_nonneg_right hnum (mul_pos hDpos hDmpos).le
            _ ≤ ((K + (S.card : ℝ) * K) / (M : ℝ)) / (δmin ^ 2 / 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
            _ = (2 / δmin ^ 2) * (K + (S.card : ℝ) * K) / (M : ℝ) := by ring
      _ = CS / (M : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; dsimp [CS]; ring
      _ ≤ ε := by
          rw [div_le_iff₀ hMpos]
          have := (div_lt_iff₀ hε).mp hM_eps
          linarith
  linarith [hclone m hm_pos]

end WeightedDigraph


section CondWeight

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The bad event of an ordered pair `(i,j)` of positions. -/
abbrev BadEdge (R : PairRelations k γ) (i j : Fin k) (c : Fin k → γ) : Prop :=
  (c i, c j) ∉ R i j

/-- Probability of the bad event of the pair `(i,j)`. -/
noncomputable def delta (μ : γ → ℝ) (R : PairRelations k γ) (i j : Fin k) : ℝ := by
  classical
  exact eventProb μ (BadEdge R i j)

/-- Conditional bad probability `f_{ij}^v(a)` of the pair `(i,j)`. -/
noncomputable def fcond (μ : γ → ℝ) (R : PairRelations k γ) (i j : Fin k) (v : Fin k) (a : γ) : ℝ := by
  classical
  exact condProb μ (BadEdge R i j) v a

/-- The conditional weight at the right endpoint `j`. -/
lemma condWeight_bad_right (μ : γ → ℝ) (hμ : ∑ x, μ x = 1)
    (R : PairRelations k γ) {i j : Fin k} (hij : i ≠ j) (a : γ) :
    condWeight μ (BadEdge R i j) j a
      = ∑ x : γ, μ x * (if (x, a) ∈ R i j then (0 : ℝ) else 1) := by
  classical
  unfold condWeight
  rw [Finset.sum_filter]
  let g : Fin k → γ → ℝ := fun t =>
    if t = j then (fun y => if y = a then (1 : ℝ) else 0)
    else if t = i then (fun x => μ x * (if (x, a) ∈ R i j then (0 : ℝ) else 1))
    else μ
  have hpoint : ∀ c : Fin k → γ,
      (if c j = a then (∏ t ∈ Finset.univ.erase j, μ (c t)) *
          (if BadEdge R i j c then (1 : ℝ) else 0) else 0)
        = ∏ t : Fin k, g t (c t) := by
    intro c
    by_cases hca : c j = a
    · rw [if_pos hca]
      have hgj : g j (c j) = 1 := by simp [g, hca]
      have hgi : g i (c i) = μ (c i) * (if BadEdge R i j c then (1 : ℝ) else 0) := by
        simp only [g, if_neg hij, if_pos rfl]
        congr 1
        by_cases hm : (c i, a) ∈ R i j
        · have hm' : (c i, c j) ∈ R i j := by rwa [hca]
          simp [BadEdge, hm, hm']
        · have hm' : (c i, c j) ∉ R i j := by rwa [hca]
          simp [BadEdge, hm, hm']
      have hinner : (∏ t ∈ Finset.univ.erase j, μ (c t)) *
          (if BadEdge R i j c then (1 : ℝ) else 0)
          = ∏ t ∈ Finset.univ.erase j, g t (c t) := by
        rw [← Finset.mul_prod_erase (Finset.univ.erase j) (fun t => g t (c t))
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase j) (fun t => μ (c t))
          (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
        rw [hgi]
        have hrest : ∀ t ∈ (Finset.univ.erase j).erase i, g t (c t) = μ (c t) := by
          intro t ht
          have hti : t ≠ i := (Finset.mem_erase.mp ht).1
          have ht2 := (Finset.mem_erase.mp ht).2
          have htj : t ≠ j := (Finset.mem_erase.mp ht2).1
          simp [g, hti, htj]
        rw [Finset.prod_congr rfl hrest]
        ring
      calc
        (∏ t ∈ Finset.univ.erase j, μ (c t)) *
            (if BadEdge R i j c then (1 : ℝ) else 0)
            = ∏ t ∈ Finset.univ.erase j, g t (c t) := hinner
        _ = ∏ t : Fin k, g t (c t) := by
              rw [← Finset.mul_prod_erase Finset.univ (fun t => g t (c t)) (Finset.mem_univ j)]
              rw [hgj, one_mul]
    · rw [if_neg hca]
      have hgj0 : g j (c j) = 0 := by simp [g, hca]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ j) hgj0
  rw [Finset.sum_congr rfl (fun c _ => hpoint c)]
  have hprod := Finset.sum_prod_piFinset (s := (Finset.univ : Finset γ))
    (g := fun (t : Fin k) (x : γ) => g t x)
  rw [Fintype.piFinset_univ] at hprod
  rw [hprod]
  have hFj : (∑ x : γ, g j x) = 1 := by simp [g]
  have hFi : (∑ x : γ, g i x)
      = ∑ x : γ, μ x * (if (x, a) ∈ R i j then (0 : ℝ) else 1) := by
    apply Finset.sum_congr rfl
    intro x _
    simp [g, hij]
  have hFo : ∀ t : Fin k, t ≠ i → t ≠ j → (∑ x : γ, g t x) = 1 := by
    intro t hti htj
    simp [g, hti, htj, hμ]
  rw [← Finset.mul_prod_erase Finset.univ (fun t : Fin k => ∑ x : γ, g t x) (Finset.mem_univ j)]
  rw [hFj, one_mul]
  rw [← Finset.mul_prod_erase (Finset.univ.erase j) (fun t : Fin k => ∑ x : γ, g t x)
    (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)]
  rw [hFi]
  have hone : (∏ t ∈ (Finset.univ.erase j).erase i, (∑ x : γ, g t x)) = 1 := by
    apply Finset.prod_eq_one
    intro t ht
    have hti : t ≠ i := (Finset.mem_erase.mp ht).1
    have ht2 := (Finset.mem_erase.mp ht).2
    have htj : t ≠ j := (Finset.mem_erase.mp ht2).1
    exact hFo t hti htj
  rw [hone, mul_one]


/-- The conditional weight at the left endpoint `i`. -/
lemma condWeight_bad_left (μ : γ → ℝ) (hμ : ∑ x, μ x = 1)
    (R : PairRelations k γ) {i j : Fin k} (hij : i ≠ j) (a : γ) :
    condWeight μ (BadEdge R i j) i a
      = ∑ y : γ, μ y * (if (a, y) ∈ R i j then (0 : ℝ) else 1) := by
  classical
  unfold condWeight
  rw [Finset.sum_filter]
  let g : Fin k → γ → ℝ := fun t =>
    if t = i then (fun z => if z = a then (1 : ℝ) else 0)
    else if t = j then (fun y => μ y * (if (a, y) ∈ R i j then (0 : ℝ) else 1))
    else μ
  have hpoint : ∀ c : Fin k → γ,
      (if c i = a then (∏ t ∈ Finset.univ.erase i, μ (c t)) *
          (if BadEdge R i j c then (1 : ℝ) else 0) else 0)
        = ∏ t : Fin k, g t (c t) := by
    intro c
    by_cases hca : c i = a
    · rw [if_pos hca]
      have hgi : g i (c i) = 1 := by simp [g, hca]
      have hgj : g j (c j) = μ (c j) * (if BadEdge R i j c then (1 : ℝ) else 0) := by
        simp only [g, if_neg (Ne.symm hij), if_pos rfl]
        congr 1
        by_cases hm : (a, c j) ∈ R i j
        · have hm' : (c i, c j) ∈ R i j := by rwa [hca]
          simp [BadEdge, hm, hm']
        · have hm' : (c i, c j) ∉ R i j := by rwa [hca]
          simp [BadEdge, hm, hm']
      have hinner : (∏ t ∈ Finset.univ.erase i, μ (c t)) *
          (if BadEdge R i j c then (1 : ℝ) else 0)
          = ∏ t ∈ Finset.univ.erase i, g t (c t) := by
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun t => g t (c t))
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun t => μ (c t))
          (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
        rw [hgj]
        have hrest : ∀ t ∈ (Finset.univ.erase i).erase j, g t (c t) = μ (c t) := by
          intro t ht
          have htj : t ≠ j := (Finset.mem_erase.mp ht).1
          have ht2 := (Finset.mem_erase.mp ht).2
          have hti : t ≠ i := (Finset.mem_erase.mp ht2).1
          simp [g, hti, htj]
        rw [Finset.prod_congr rfl hrest]
        ring
      calc
        (∏ t ∈ Finset.univ.erase i, μ (c t)) *
            (if BadEdge R i j c then (1 : ℝ) else 0)
            = ∏ t ∈ Finset.univ.erase i, g t (c t) := hinner
        _ = ∏ t : Fin k, g t (c t) := by
              rw [← Finset.mul_prod_erase Finset.univ (fun t => g t (c t)) (Finset.mem_univ i)]
              rw [hgi, one_mul]
    · rw [if_neg hca]
      have hgi0 : g i (c i) = 0 := by simp [g, hca]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) hgi0
  rw [Finset.sum_congr rfl (fun c _ => hpoint c)]
  have hprod := Finset.sum_prod_piFinset (s := (Finset.univ : Finset γ))
    (g := fun (t : Fin k) (x : γ) => g t x)
  rw [Fintype.piFinset_univ] at hprod
  rw [hprod]
  have hFi : (∑ x : γ, g i x) = 1 := by simp [g]
  have hFj : (∑ x : γ, g j x)
      = ∑ y : γ, μ y * (if (a, y) ∈ R i j then (0 : ℝ) else 1) := by
    apply Finset.sum_congr rfl
    intro y _
    simp [g, hij.symm]
  have hFo : ∀ t : Fin k, t ≠ i → t ≠ j → (∑ x : γ, g t x) = 1 := by
    intro t hti htj
    simp [g, hti, htj, hμ]
  rw [← Finset.mul_prod_erase Finset.univ (fun t : Fin k => ∑ x : γ, g t x) (Finset.mem_univ i)]
  rw [hFi, one_mul]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i) (fun t : Fin k => ∑ x : γ, g t x)
    (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
  rw [hFj]
  have hone : (∏ t ∈ (Finset.univ.erase i).erase j, (∑ x : γ, g t x)) = 1 := by
    apply Finset.prod_eq_one
    intro t ht
    have htj : t ≠ j := (Finset.mem_erase.mp ht).1
    have ht2 := (Finset.mem_erase.mp ht).2
    have hti : t ≠ i := (Finset.mem_erase.mp ht2).1
    exact hFo t hti htj
  rw [hone, mul_one]

end CondWeight


section Layers

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- The arc relation inside a single layer. -/
lemma auxArc_same_layer (hk : 0 < k) (R : PairRelations k γ) (s : Fin (k - 1)) (x y : γ) :
    AuxArc hk R (s, x) (s, y) ↔ (y, x) ∈ R (layerPos hk s) (layerSuccPos hk s) := by
  unfold AuxArc
  simp

/-- Weighted out-degree of the colour `a` inside layer `s`. -/
noncomputable def layerOut (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ)
    (s : Fin (k - 1)) (a : γ) : ℝ := by
  classical
  exact ∑ b : γ, μ b * (if AuxArc hk R (s, a) (s, b) then (1 : ℝ) else 0)

/-- Weighted in-degree of the colour `a` inside layer `s`. -/
noncomputable def layerIn (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ)
    (s : Fin (k - 1)) (a : γ) : ℝ := by
  classical
  exact ∑ b : γ, μ b * (if AuxArc hk R (s, b) (s, a) then (1 : ℝ) else 0)

/-- Out-defect `g_s⁺(a) = 1 - d⁺(a)` inside layer `s`. -/
noncomputable def layerGOut (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ)
    (s : Fin (k - 1)) (a : γ) : ℝ :=
  1 - layerOut hk μ R s a

/-- In-defect `g_s⁻(a) = 1 - d⁻(a)` inside layer `s`. -/
noncomputable def layerGIn (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ)
    (s : Fin (k - 1)) (a : γ) : ℝ :=
  1 - layerIn hk μ R s a

lemma layerOut_eq (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ)
    (s : Fin (k - 1)) (a : γ) :
    layerOut hk μ R s a
      = ∑ b : γ, μ b * (if (b, a) ∈ R (layerPos hk s) (layerSuccPos hk s) then (1 : ℝ) else 0) := by
  unfold layerOut
  apply Finset.sum_congr rfl
  intro b _
  have h := auxArc_same_layer hk R s a b
  by_cases hb : (b, a) ∈ R (layerPos hk s) (layerSuccPos hk s)
  · rw [if_pos (h.mpr hb), if_pos hb]
  · rw [if_neg (fun h' => hb (h.mp h')), if_neg hb]

lemma layerIn_eq (hk : 0 < k) (μ : γ → ℝ) (R : PairRelations k γ)
    (s : Fin (k - 1)) (a : γ) :
    layerIn hk μ R s a
      = ∑ b : γ, μ b * (if (a, b) ∈ R (layerPos hk s) (layerSuccPos hk s) then (1 : ℝ) else 0) := by
  unfold layerIn
  apply Finset.sum_congr rfl
  intro b _
  have h := auxArc_same_layer hk R s b a
  by_cases hb : (a, b) ∈ R (layerPos hk s) (layerSuccPos hk s)
  · rw [if_pos (h.mpr hb), if_pos hb]
  · rw [if_neg (fun h' => hb (h.mp h')), if_neg hb]

lemma layerGOut_eq_sum (hk : 0 < k) (μ : γ → ℝ) (hμ : ∑ b, μ b = 1)
    (R : PairRelations k γ) (s : Fin (k - 1)) (a : γ) :
    layerGOut hk μ R s a
      = ∑ b : γ, μ b * (if (b, a) ∈ R (layerPos hk s) (layerSuccPos hk s) then (0 : ℝ) else 1) := by
  have hsum : (∑ b : γ, μ b) - (∑ b : γ, μ b *
      (if (b, a) ∈ R (layerPos hk s) (layerSuccPos hk s) then (1 : ℝ) else 0))
      = ∑ b : γ, μ b * (if (b, a) ∈ R (layerPos hk s) (layerSuccPos hk s) then (0 : ℝ) else 1) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : (b, a) ∈ R (layerPos hk s) (layerSuccPos hk s) <;> simp [hb]
  rw [layerGOut, layerOut_eq]
  nth_rewrite 1 [← hμ]
  exact hsum

lemma layerGIn_eq_sum (hk : 0 < k) (μ : γ → ℝ) (hμ : ∑ b, μ b = 1)
    (R : PairRelations k γ) (s : Fin (k - 1)) (a : γ) :
    layerGIn hk μ R s a
      = ∑ b : γ, μ b * (if (a, b) ∈ R (layerPos hk s) (layerSuccPos hk s) then (0 : ℝ) else 1) := by
  have hsum : (∑ b : γ, μ b) - (∑ b : γ, μ b *
      (if (a, b) ∈ R (layerPos hk s) (layerSuccPos hk s) then (1 : ℝ) else 0))
      = ∑ b : γ, μ b * (if (a, b) ∈ R (layerPos hk s) (layerSuccPos hk s) then (0 : ℝ) else 1) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : (a, b) ∈ R (layerPos hk s) (layerSuccPos hk s) <;> simp [hb]
  rw [layerGIn, layerIn_eq]
  nth_rewrite 1 [← hμ]
  exact hsum

end Layers


section LayerRelations

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma layerPos_ne_layerSucc (hk : 0 < k) (s : Fin (k - 1)) :
    layerPos hk s ≠ layerSuccPos hk s := by
  intro h
  have hv := congrArg Fin.val h
  simp [layerPos, layerSuccPos] at hv

/-- The conditional bad probability at the right endpoint of the edge
`(s, s+1)` equals `g_s⁺`. -/
lemma fcond_succ_right_eq (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (s : Fin (k - 1)) {a : γ} (ha : μ a ≠ 0) :
    fcond μ R (layerPos hk s) (layerSuccPos hk s) (layerSuccPos hk s) a
      = layerGOut hk μ R s a := by
  unfold fcond
  rw [condProb, if_neg ha]
  rw [condWeight_bad_right μ hμ.2 R (layerPos_ne_layerSucc hk s) a]
  exact (layerGOut_eq_sum hk μ hμ.2 R s a).symm

/-- The conditional bad probability at the left endpoint of the edge
`(s, s+1)` equals `g_s⁻`. -/
lemma fcond_succ_left_eq (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (s : Fin (k - 1)) {a : γ} (ha : μ a ≠ 0) :
    fcond μ R (layerPos hk s) (layerSuccPos hk s) (layerPos hk s) a
      = layerGIn hk μ R s a := by
  unfold fcond
  rw [condProb, if_neg ha]
  rw [condWeight_bad_left μ hμ.2 R (layerPos_ne_layerSucc hk s) a]
  exact (layerGIn_eq_sum hk μ hμ.2 R s a).symm

lemma expect_fcond_succ_right_eq (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (s : Fin (k - 1)) (h : ℝ) :
    expectColor μ (fun a => (fcond μ R (layerPos hk s) (layerSuccPos hk s)
        (layerSuccPos hk s) a - h) ^ 2)
      = expectColor μ (fun a => (layerGOut hk μ R s a - h) ^ 2) := by
  simp only [expectColor]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : μ a = 0
  · rw [ha]; ring
  · rw [fcond_succ_right_eq hk hμ R s ha]

lemma expect_fcond_succ_left_eq (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (s : Fin (k - 1)) (h : ℝ) :
    expectColor μ (fun a => (fcond μ R (layerPos hk s) (layerSuccPos hk s)
        (layerPos hk s) a - h) ^ 2)
      = expectColor μ (fun a => (layerGIn hk μ R s a - h) ^ 2) := by
  simp only [expectColor]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : μ a = 0
  · rw [ha]; ring
  · rw [fcond_succ_left_eq hk hμ R s ha]

/-- `δ_{s,s+1}` is the expectation of `g_s⁺` under `μ`. -/
lemma delta_succ_eq_expect_layerGOut (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (s : Fin (k - 1)) :
    delta μ R (layerPos hk s) (layerSuccPos hk s)
      = expectColor μ (fun a => layerGOut hk μ R s a) := by
  classical
  unfold delta
  rw [eventProb_eq_sum_mul_condProb _ (layerSuccPos hk s)]
  simp only [expectColor]
  apply Finset.sum_congr rfl
  intro a _
  change μ a * fcond μ R (layerPos hk s) (layerSuccPos hk s) (layerSuccPos hk s) a
      = μ a * layerGOut hk μ R s a
  by_cases ha : μ a = 0
  · simp [ha]
  · rw [fcond_succ_right_eq hk hμ R s ha]

/-- `δ_{s,s+1}` is the expectation of `g_s⁻` under `μ`. -/
lemma delta_succ_eq_expect_layerGIn (hk : 0 < k) {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (s : Fin (k - 1)) :
    delta μ R (layerPos hk s) (layerSuccPos hk s)
      = expectColor μ (fun a => layerGIn hk μ R s a) := by
  classical
  unfold delta
  rw [eventProb_eq_sum_mul_condProb _ (layerPos hk s)]
  simp only [expectColor]
  apply Finset.sum_congr rfl
  intro a _
  change μ a * fcond μ R (layerPos hk s) (layerSuccPos hk s) (layerPos hk s) a
      = μ a * layerGIn hk μ R s a
  by_cases ha : μ a = 0
  · simp [ha]
  · rw [fcond_succ_left_eq hk hμ R s ha]

end LayerRelations

end UniformTuran