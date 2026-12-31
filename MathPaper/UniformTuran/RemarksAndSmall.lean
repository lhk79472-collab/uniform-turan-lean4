import MathPaper.UniformTuran.Statements
import MathPaper.UniformTuran.AsymptoticLoss
import MathPaper.UniformTuran.SmallShared
import MathPaper.UniformTuran.Free
import MathPaper.UniformTuran.TFree
import MathPaper.UniformTuran.PairClosure
import MathPaper.UniformTuran.PaletteTheorem
import MathPaper.UniformTuran.EvenLowerBound

/-!
# Remarks and small-uniformity explicit formulas

Formalizes:
- **Remark 2.5 (`rem:small`)**:
  - `rem_small_q1`: `π_u^(k-2)(S_F^(k)) = 0` when `qOf F = 1` and `k ≥ 3`.
  - `rem_small_k3_pullback`: for `k = 3`, any `F.Colorable (q + 1)` reduces to `K_{q+1}`.
  - `rem_small_k3_lower`: for `k = 3`, `q ≥ 2`, `B_3(q) = 1 - 3/q + 3/q^2 ≤ π_u^(1)(S_F^(3))`.
- **Section 5 Remark**: cloning counterexample `P_ex = { (1, 0, 2, 0) }` on `k = 4`, `C = Fin 3`.
- **Section 9.1 (Small uniformities)**:
  - `sec9_1_Gk_one_formulas`: exact `G(1)` formulas for `k = 4, 5, 6` and gain coefficients `2, 30, 180`.
  - `sec9_1_k4_Psi`: `Ψ(y)` formula, `Ψ'(3/q) = -4/q^3`, strict improvement for every `q ≥ 5`,
    and explicit `q = 5` rational check `y = 72/125`.
  - `sec9_1_k5_quartic`: exact `W_5(x)` expansion and quartic stationary equation.
-/

namespace UniformTuran

open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-! ### Helper polynomials `P_0, P_1, P_2, P_3` -/

lemma Pj_zero (y : ℝ) : Pj 0 y = 1 := by
  have hs0 : Nat.stirlingSecond 0 0 = 1 := by decide
  unfold Pj; simp [hs0]

lemma Pj_one (y : ℝ) : Pj 1 y = y := by
  have hs0 : Nat.stirlingSecond 1 0 = 0 := by decide
  have hs1 : Nat.stirlingSecond 1 1 = 1 := by decide
  unfold Pj; simp [Finset.sum_range_succ, hs0, hs1]

lemma Pj_two (y : ℝ) : Pj 2 y = y ^ 2 - y := by
  have hs0 : Nat.stirlingSecond 2 0 = 0 := by decide
  have hs1 : Nat.stirlingSecond 2 1 = 1 := by decide
  have hs2 : Nat.stirlingSecond 2 2 = 1 := by decide
  unfold Pj; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, hs0, hs1, hs2]; push_cast; ring

lemma Pj_three (y : ℝ) : Pj 3 y = y ^ 3 - 3 * y ^ 2 + 3 * y := by
  have hs0 : Nat.stirlingSecond 3 0 = 0 := by decide
  have hs1 : Nat.stirlingSecond 3 1 = 1 := by decide
  have hs2 : Nat.stirlingSecond 3 2 = 3 := by decide
  have hs3 : Nat.stirlingSecond 3 3 = 1 := by decide
  unfold Pj; simp only [Finset.sum_range_succ, Finset.sum_range_zero, Finset.prod_range_succ,
    Finset.prod_range_zero, hs0, hs1, hs2, hs3]; push_cast; ring

lemma bk_three_eq (h : ℝ) (hh : h ≠ 0) :
    bk 3 h = 1 - 3 * h + 3 * h ^ 2 := by
  unfold bk; rw [Pj_three]; field_simp [hh]

private lemma mem_suspension_iff {β : Type*} [Fintype β] [DecidableEq β]
    {F : SimpleGraph β} {k : ℕ} {e : Finset (β ⊕ Fin (k - 2))} :
    e ∈ suspension F k ↔ ∃ u v : β, u ≠ v ∧ F.Adj u v ∧ e = suspensionEdge k u v := by
  simp [suspension]

/-! ### Section 1: Remark 2.5 (`rem:small`) -/

/-- **Remark 2.5 (`q = 1`)**: For every `k ≥ 3` and every finite simple graph `F` with
at least one edge and `qOf F = 1` (i.e. bipartite with an edge), `π_u^(k-2)(S_F^(k)) = 0`. -/
theorem rem_small_q1 {k : ℕ} (hk : 3 ≤ k)
    {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β)
    (hF : ∃ u v, F.Adj u v) (hq : qOf F = 1) :
    uniformTuránDensity k (suspension F k) = 0 := by
  obtain ⟨u0, v0, hAdj0⟩ := hF
  haveI : Nonempty β := ⟨u0⟩
  have hcol : F.Colorable 2 := by
    have hfin : F.chromaticNumber ≠ ⊤ := by
      have hle : F.chromaticNumber ≤ (Fintype.card β : ℕ∞) :=
        SimpleGraph.chromaticNumber_le_iff_colorable.mpr (by
          refine ⟨SimpleGraph.Coloring.mk (Fintype.equivFin β) ?_⟩
          intro u v huv hEq
          exact F.ne_of_adj huv ((Fintype.equivFin β).injective hEq))
      exact ne_top_of_le_ne_top (ENat.natCast_ne_top (Fintype.card β)) hle
    have ht : F.chromaticNumber.toNat = 2 := by
      have hge2 : 2 ≤ F.chromaticNumber.toNat := by
        by_contra hlt
        have hc1 : F.chromaticNumber ≤ (1 : ℕ∞) := by
          rw [← ENat.natCast_toNat hfin]; exact_mod_cast (by omega : F.chromaticNumber.toNat ≤ 1)
        obtain ⟨c⟩ := SimpleGraph.chromaticNumber_le_iff_colorable.mp hc1
        exact c.valid hAdj0 (Subsingleton.elim _ _)
      unfold qOf at hq; omega
    have hle : F.chromaticNumber ≤ (2 : ℕ∞) := by
      rw [← ENat.natCast_toNat hfin, ht]; rfl
    exact SimpleGraph.chromaticNumber_le_iff_colorable.mp hle
  rw [thm_palette hk (suspension F k) (suspension_isKUniform F k (by omega))]
  unfold paletteSup
  have hS : { r : ℝ | ∃ c : ℕ, 1 ≤ c ∧ ∃ P : Palette k (Fin c),
      ¬ Colourable P (suspension F k) ∧ r = P.density } ⊆ {0} := by
    rintro r ⟨c, hc, P, hadm, rfl⟩
    have hloop := auxLoopless_of_admissible (by omega : 0 < k) P F hadm
    have htf := auxTFree_of_admissible (by omega : 2 ≤ k) P F hadm hcol
    have hempty : P.allowed = ∅ := by
      ext w; simp only [Finset.notMem_empty, iff_false]
      intro hw
      let s0 : Fin (k - 1) := ⟨0, by omega⟩
      have harc : AuxArc (by omega : 0 < k) (projectionRelations P)
          (s0, w ⟨1, by omega⟩) (s0, w ⟨0, by omega⟩) := by
        unfold AuxArc projectionRelations projectionRelation
        simp only [le_refl, ↓reduceIte]
        exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
      by_cases heq : w ⟨0, by omega⟩ = w ⟨1, by omega⟩
      · rw [heq] at harc; exact hloop _ harc
      · apply htf
        refine ⟨fun t : Fin 2 => (s0, if t = 0 then w ⟨1, by omega⟩ else w ⟨0, by omega⟩), ?_, ?_⟩
        · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
        · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
    simp [Palette.density, hempty]
  have hne : { r : ℝ | ∃ c : ℕ, 1 ≤ c ∧ ∃ P : Palette k (Fin c),
      ¬ Colourable P (suspension F k) ∧ r = P.density }.Nonempty := by
    refine ⟨0, 1, le_rfl, ⟨∅⟩, ?_, by simp [Palette.density]⟩
    intro ⟨o, φ, hφ⟩
    have he_mem : suspensionEdge k u0 v0 ∈ suspension F k :=
      mem_suspension_iff.mpr ⟨u0, v0, F.ne_of_adj hAdj0, hAdj0, rfl⟩
    have he_card := suspension_isKUniform F k (by omega) _ he_mem
    have := hφ _ he_mem he_card
    simp at this
  have hEq : { r : ℝ | ∃ c : ℕ, 1 ≤ c ∧ ∃ P : Palette k (Fin c),
      ¬ Colourable P (suspension F k) ∧ r = P.density } = {0} := by
    apply Set.Subset.antisymm hS
    intro r hr; rw [Set.mem_singleton_iff] at hr; subst hr
    obtain ⟨x, hx⟩ := hne; have hx0 := hS hx; rw [Set.mem_singleton_iff] at hx0; rwa [← hx0]
  rw [hEq, csSup_singleton]

/-- **Remark 2.5 (`k = 3` pullback)**: Every 3-palette coloring `S_{K_{q+1}}^(3)` also colors
`S_F^(3)` whenever `F` is `(q+1)`-colorable; hence `π_u^(1)(S_F^(3)) ≤ π_u^(1)(S_{K_{q+1}}^(3))`. -/
theorem rem_small_k3_pullback {q : ℕ}
    {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β)
    (hF : ∃ u v, F.Adj u v) (hcol : F.Colorable (q + 1)) :
    (∀ (c : ℕ) (P : Palette 3 (Fin c)),
      Admissible P (suspension F 3) →
        Admissible P (suspension (⊤ : SimpleGraph (Fin (q + 1))) 3)) ∧
    uniformTuránDensity 3 (suspension F 3) ≤
      uniformTuránDensity 3 (suspension (⊤ : SimpleGraph (Fin (q + 1))) 3) := by
  have hpull : ∀ (c : ℕ) (P : Palette 3 (Fin c)),
      Admissible P (suspension F 3) →
        Admissible P (suspension (⊤ : SimpleGraph (Fin (q + 1))) 3) := by
    intro cN P hadm hK
    obtain ⟨col⟩ := hcol
    obtain ⟨o, φ, hφ⟩ := hK
    letI : LinearOrder (Fin (q + 1) ⊕ Fin 1) := o
    let mapV : β ⊕ Fin 1 → Fin (q + 1) ⊕ Fin 1 := Sum.map col id
    let tie : β ⊕ Fin 1 → Fin (Fintype.card β + 1) := fun z =>
      match z with
      | Sum.inl v => (Fintype.equivFin β v).succ
      | Sum.inr _ => 0
    -- Lift lexicographic order using `o` directly on the first coordinate (avoiding `Sum.instLTSum`).
    let ltKey : (β ⊕ Fin 1) → (β ⊕ Fin 1) → Prop := fun x y =>
      @LT.lt _ o.toLT (mapV x) (mapV y) ∨ (mapV x = mapV y ∧ tie x < tie y)
    have hkey_inj : ∀ a b, mapV a = mapV b → tie a = tie b → a = b := by
      intro a b h1 h2
      cases a with
      | inl va => cases b with
        | inl vb =>
          simp only [tie, Fin.succ_inj] at h2
          exact congrArg Sum.inl ((Fintype.equivFin β).injective h2)
        | inr ib => simp [tie] at h2
      | inr ia => cases b with
        | inl vb => exact absurd h2.symm (Fin.succ_ne_zero _)
        | inr ib => exact congrArg Sum.inr (Fin.ext (by omega : ia.val = ib.val))
    letI : DecidableRel ltKey := Classical.decRel _
    let o' : LinearOrder (β ⊕ Fin 1) :=
      { le := fun x y => ltKey x y ∨ x = y
        lt := ltKey
        le_refl := fun _ => Or.inr rfl
        le_trans := by
          intro a b c hab hbc
          rcases hab with (h1 | ⟨he1, ht1⟩) | rfl
          · rcases hbc with (h2 | ⟨he2, _⟩) | rfl
            · exact Or.inl (Or.inl (@lt_trans _ o.toPreorder _ _ _ h1 h2))
            · exact Or.inl (Or.inl (he2 ▸ h1))
            · exact Or.inl (Or.inl h1)
          · rcases hbc with (h2 | ⟨he2, ht2⟩) | rfl
            · exact Or.inl (Or.inl (he1.symm ▸ h2))
            · exact Or.inl (Or.inr ⟨he1.trans he2, lt_trans ht1 ht2⟩)
            · exact Or.inl (Or.inr ⟨he1, ht1⟩)
          · exact hbc
        lt_iff_le_not_ge := by
          intro a b; constructor
          · intro h; refine ⟨Or.inl h, ?_⟩
            rintro ((h2 | ⟨he2, ht2⟩) | rfl)
            · rcases h with h1 | ⟨he1, ht1⟩
              · exact @lt_asymm _ o.toPreorder _ _ h1 h2
              · exact @ne_of_lt _ o.toPreorder _ _ h2 he1.symm
            · rcases h with h1 | ⟨_, ht1⟩
              · exact @ne_of_lt _ o.toPreorder _ _ h1 he2.symm
              · exact lt_asymm ht1 ht2
            · rcases h with h1 | ⟨_, ht1⟩
              · exact @lt_irrefl _ o.toPreorder _ h1
              · exact lt_irrefl _ ht1
          · rintro ⟨h | rfl, hna⟩
            · exact h
            · exact absurd (Or.inr rfl) hna
        le_antisymm := by
          intro a b hab hba
          rcases hab with (h1 | ⟨he1, ht1⟩) | rfl
          · rcases hba with (h2 | ⟨he2, _⟩) | rfl
            · exact absurd h2 (@lt_asymm _ o.toPreorder _ _ h1)
            · exact absurd he2.symm (@ne_of_lt _ o.toPreorder _ _ h1)
            · rfl
          · rcases hba with (h2 | ⟨_, ht2⟩) | rfl
            · exact absurd he1.symm (@ne_of_lt _ o.toPreorder _ _ h2)
            · exact absurd ht2 (lt_asymm ht1)
            · rfl
          · rfl
        le_total := by
          intro a b
          rcases @lt_trichotomy _ o (mapV a) (mapV b) with h1 | he | h2
          · exact Or.inl (Or.inl (Or.inl h1))
          · rcases lt_trichotomy (tie a) (tie b) with ht1 | hte | ht2
            · exact Or.inl (Or.inl (Or.inr ⟨he, ht1⟩))
            · exact Or.inl (Or.inr (hkey_inj a b he hte))
            · exact Or.inr (Or.inl (Or.inr ⟨he.symm, ht2⟩))
          · exact Or.inr (Or.inl (Or.inl h2))
        toDecidableLE := Classical.decRel _ }
    let φ' : Finset (β ⊕ Fin 1) → Fin cN := fun f => φ (f.image mapV)
    apply hadm
    refine ⟨o', φ', ?_⟩
    intro e he_mem he_card
    obtain ⟨u, v, huv, hadj, rfl⟩ := mem_suspension_iff.mp he_mem
    have hc_ne : col u ≠ col v := col.valid hadj
    let e' : Finset (Fin (q + 1) ⊕ Fin 1) := suspensionEdge 3 (col u) (col v)
    have he'_mem : e' ∈ suspension (⊤ : SimpleGraph (Fin (q + 1))) 3 :=
      mem_suspension_iff.mpr ⟨col u, col v, hc_ne, hc_ne, rfl⟩
    have he'_card : e'.card = 3 := suspension_isKUniform _ 3 (by omega) _ he'_mem
    have hmap_e : (suspensionEdge 3 u v).image mapV = e' := by
      ext z; simp only [e', suspensionEdge, coreSet, mapV, Finset.mem_image, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨w, (⟨i, rfl⟩ | rfl | rfl), rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · rintro (⟨i, rfl⟩ | rfl | rfl)
        · exact ⟨Sum.inr i, Or.inl ⟨i, rfl⟩, rfl⟩
        · exact ⟨Sum.inl u, Or.inr (Or.inl rfl), rfl⟩
        · exact ⟨Sum.inl v, Or.inr (Or.inr rfl), rfl⟩
    have hstrict : ∀ x ∈ suspensionEdge 3 u v, ∀ y ∈ suspensionEdge 3 u v,
        @LT.lt _ o'.toLT x y → @LT.lt _ o.toLT (mapV x) (mapV y) := by
      intro x hx y hy hxy
      rcases hxy with h1 | ⟨heq, _⟩
      · exact h1
      · exfalso
        have hne_xy : x ≠ y := by rintro rfl; exact lt_irrefl _ (by assumption)
        simp only [suspensionEdge, coreSet, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
        rcases hx with ⟨i, rfl⟩ | rfl | rfl <;> rcases hy with ⟨j, rfl⟩ | rfl | rfl
        · exact hne_xy (congrArg Sum.inr (Fin.ext (by omega : i.val = j.val)))
        · simp [mapV] at heq
        · simp [mapV] at heq
        · simp [mapV] at heq
        · exact hne_xy rfl
        · simp [mapV] at heq; exact hc_ne heq
        · simp [mapV] at heq
        · simp [mapV] at heq; exact hc_ne heq.symm
        · exact hne_xy rfl
    let fEmb : Fin 3 → Fin (q + 1) ⊕ Fin 1 :=
      fun i => mapV (@Finset.orderEmbOfFin _ o' (suspensionEdge 3 u v) _ he_card i)
    have hfMono : ∀ ⦃i j : Fin 3⦄, i < j → @LT.lt _ o.toLT (fEmb i) (fEmb j) := fun i j hij =>
      hstrict _ (@Finset.orderEmbOfFin_mem _ o' (suspensionEdge 3 u v) _ he_card i)
        _ (@Finset.orderEmbOfFin_mem _ o' (suspensionEdge 3 u v) _ he_card j)
        ((@Finset.orderEmbOfFin _ o' (suspensionEdge 3 u v) _ he_card).strictMono hij)
    let emb : @OrderEmbedding (Fin 3) (Fin (q + 1) ⊕ Fin 1) _ o.toLE :=
      { toFun := fEmb
        inj' := fun i j hij => by
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · exact absurd hij (@ne_of_lt _ o.toPreorder _ _ (hfMono hlt))
          · rfl
          · exact absurd hij.symm (@ne_of_lt _ o.toPreorder _ _ (hfMono hgt))
        map_rel_iff' := fun {i j} => by
          constructor
          · intro hle
            by_contra hnot
            have hlt : j < i := lt_of_not_ge hnot
            exact @not_lt_of_ge _ o.toPreorder _ _ hle (hfMono hlt)
          · intro hle
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact @le_refl _ o.toPreorder _
            · exact @le_of_lt _ o.toPreorder _ _ (hfMono hlt) }
    have hrange : Set.range emb = (e' : Set (Fin (q + 1) ⊕ Fin 1)) := by
      rw [← hmap_e, Finset.coe_image,
        ← @Finset.range_orderEmbOfFin _ o' (suspensionEdge 3 u v) _ he_card]
      ext z; simp only [Set.mem_range, Set.mem_image, emb, fEmb, RelEmbedding.coe_mk]
      exact ⟨fun ⟨i, hi⟩ => ⟨_, ⟨i, rfl⟩, hi⟩, fun ⟨_, ⟨i, rfl⟩, hi⟩ => ⟨i, hi⟩⟩
    let gEmb := @Finset.orderEmbOfFin _ o e' _ he'_card
    have hf_in_g : ∀ i : Fin 3, ∃ j : Fin 3, fEmb i = gEmb j := fun i => by
      have hmem : emb i ∈ Set.range emb := ⟨i, rfl⟩
      rw [hrange, ← @Finset.range_orderEmbOfFin _ o e' _ he'_card] at hmem
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, hj.symm⟩
    have hg_in_f : ∀ j : Fin 3, ∃ i : Fin 3, gEmb j = fEmb i := fun j => by
      have hmem : gEmb j ∈ Set.range gEmb := ⟨j, rfl⟩
      rw [@Finset.range_orderEmbOfFin _ o e' _ he'_card, ← hrange] at hmem
      obtain ⟨i, hi⟩ := hmem
      exact ⟨i, hi.symm⟩
    have hf_le : ∀ {i j : Fin 3}, i ≤ j → @LE.le _ o.toLE (fEmb i) (fEmb j) := fun {i j} hle =>
      (eq_or_lt_of_le hle).elim (fun h => h ▸ @le_refl _ o.toPreorder _)
        (fun h => @le_of_lt _ o.toPreorder _ _ (hfMono h))
    have hg_le : ∀ {i j : Fin 3}, i ≤ j → @LE.le _ o.toLE (gEmb i) (gEmb j) := fun {_ _} hle =>
      gEmb.map_rel_iff.mpr hle
    have hfg0 : fEmb 0 = gEmb 0 := by
      obtain ⟨j, hj⟩ := hf_in_g 0
      obtain ⟨i, hi⟩ := hg_in_f 0
      have h1 : @LE.le _ o.toLE (gEmb 0) (fEmb 0) := by
        rw [hj]; exact hg_le (Fin.zero_le j)
      have h2 : @LE.le _ o.toLE (fEmb 0) (gEmb 0) := by
        rw [hi]; exact hf_le (Fin.zero_le i)
      exact @le_antisymm _ o.toPartialOrder _ _ h2 h1
    have hfg2 : fEmb 2 = gEmb 2 := by
      obtain ⟨j, hj⟩ := hf_in_g 2
      obtain ⟨i, hi⟩ := hg_in_f 2
      have h1 : @LE.le _ o.toLE (fEmb 2) (gEmb 2) := by
        rw [hj]; exact hg_le (Fin.le_last j)
      have h2 : @LE.le _ o.toLE (gEmb 2) (fEmb 2) := by
        rw [hi]; exact hf_le (Fin.le_last i)
      exact @le_antisymm _ o.toPartialOrder _ _ h1 h2
    have hfg1 : fEmb 1 = gEmb 1 := by
      obtain ⟨j, hj⟩ := hf_in_g 1
      fin_cases j
      · exfalso
        have hlt : @LT.lt _ o.toLT (fEmb 0) (fEmb 1) := hfMono (by decide)
        rw [hfg0, hj] at hlt
        exact @lt_irrefl _ o.toPreorder _ hlt
      · exact hj
      · exfalso
        have hlt : @LT.lt _ o.toLT (fEmb 1) (fEmb 2) := hfMono (by decide)
        rw [hfg2, hj] at hlt
        exact @lt_irrefl _ o.toPreorder _ hlt
    have hemb_eq : ∀ i : Fin 3,
        mapV (@Finset.orderEmbOfFin _ o' (suspensionEdge 3 u v) _ he_card i) =
        @Finset.orderEmbOfFin _ o e' _ he'_card i := by
      intro i; fin_cases i
      · exact hfg0
      · exact hfg1
      · exact hfg2
    have hinj : Set.InjOn mapV (suspensionEdge 3 u v : Set (β ⊕ Fin 1)) := by
      intro x hx y hy heq
      rcases @lt_trichotomy _ o' x y with hlt | rfl | hgt
      · exact absurd heq (@ne_of_lt _ o.toPreorder _ _ (hstrict x hx y hy hlt))
      · rfl
      · exact absurd heq.symm (@ne_of_lt _ o.toPreorder _ _ (hstrict y hy x hx hgt))
    have hword : (fun i : Fin 3 => φ' ((suspensionEdge 3 u v).erase
          (@Finset.orderEmbOfFin _ o' (suspensionEdge 3 u v) _ he_card i)))
        = (fun i : Fin 3 => φ (e'.erase (@Finset.orderEmbOfFin _ o e' _ he'_card i))) := by
      funext i; dsimp [φ']; congr 1
      rw [← hemb_eq i, ← hmap_e]
      ext z; simp only [Finset.mem_image, Finset.mem_erase]
      constructor
      · rintro ⟨w, ⟨hwne, hwm⟩, rfl⟩
        exact ⟨fun heq => hwne (hinj hwm (@Finset.orderEmbOfFin_mem _ o' (suspensionEdge 3 u v) _ he_card i) heq),
          ⟨w, hwm, rfl⟩⟩
      · rintro ⟨hzne, ⟨w, hwm, rfl⟩⟩
        exact ⟨w, ⟨fun hw => hzne (congrArg mapV hw), hwm⟩, rfl⟩
    rw [hword]
    exact hφ e' he'_mem he'_card
  refine ⟨hpull, ?_⟩
  rw [thm_palette (by omega) _ (suspension_isKUniform F 3 (by omega)),
    thm_palette (by omega) _ (suspension_isKUniform _ 3 (by omega))]
  apply csSup_le_csSup
  · refine ⟨1, ?_⟩
    rintro r ⟨c, hc, P, _, rfl⟩
    exact palette_density_le_one hc P
  · obtain ⟨u0, v0, hAdj0⟩ := hF
    refine ⟨0, 1, le_rfl, ⟨∅⟩, ?_, by simp [Palette.density]⟩
    intro ⟨_, _, hφ⟩
    have he_mem : suspensionEdge 3 u0 v0 ∈ suspension F 3 :=
      mem_suspension_iff.mpr ⟨u0, v0, F.ne_of_adj hAdj0, hAdj0, rfl⟩
    have := hφ _ he_mem (suspension_isKUniform F 3 (by omega) _ he_mem)
    simp at this
  · rintro r ⟨c, hc, P, hadm, rfl⟩
    exact ⟨c, hc, P, hpull c P hadm, rfl⟩

/-- **Remark 2.5 (`k = 3` lower bound)**: For every `q ≥ 2` and finite simple graph `F`
with at least one edge and `qOf F = q`, `B_3(q) = 1 - 3/q + 3/q^2 ≤ π_u^(1)(S_F^(3))`. -/
theorem rem_small_k3_lower {q : ℕ} (hq : 2 ≤ q)
    {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β)
    (_hF : ∃ u v, F.Adj u v) (hqF : qOf F = q) :
    Bk 3 q = 1 - 3 / (q : ℝ) + 3 / (q : ℝ) ^ 2 ∧
    Bk 3 q ≤ uniformTuránDensity 3 (suspension F 3) := by
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hqpos
  have hBk3 : Bk 3 q = 1 - 3 / (q : ℝ) + 3 / (q : ℝ) ^ 2 := by
    unfold Bk; rw [bk_three_eq (q : ℝ)⁻¹ (inv_ne_zero hqR.ne')]; field_simp [hqR.ne']
  let σ : Fin q → Fin q := fun x => ⟨(x.val + 1) % q, Nat.mod_lt _ hqpos⟩
  have hσ_ne : ∀ x : Fin q, σ x ≠ x := by
    intro x hx; have hv := congrArg Fin.val hx; dsimp [σ] at hv
    by_cases hlast : x.val + 1 < q
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : x.val + 1 = q := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hσ_inj : Function.Injective σ := by
    intro x y hxy; have hv := congrArg Fin.val hxy; dsimp [σ] at hv
    apply Fin.ext
    by_cases hx : x.val + 1 < q <;> by_cases hy : y.val + 1 < q
    · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hv; omega
    · rw [Nat.mod_eq_of_lt hx, show y.val + 1 = q by omega, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt hy, show x.val + 1 = q by omega, Nat.mod_self] at hv; omega
    · omega
  let lam : ℕ → Fin q → Fin q := fun s => if s = 0 then id else σ
  let P : Palette 3 (Fin q) := labelPalette 3 q lam
  have hP_adm : Admissible P (suspension F 3) := by
    intro ⟨o, φ, hφ⟩
    letI : LinearOrder (β ⊕ Fin 1) := o
    let a : β → Fin q := fun v => φ (coreSet β 3 ∪ {Sum.inl v})
    let s : β → ℕ := fun v => ((coreSet β 3).filter (fun z => z < Sum.inl v)).card
    let c : β → Fin q := fun v => lam (s v) (a v)
    have hcolor : F.Colorable q := by
      refine ⟨SimpleGraph.Coloring.mk c ?_⟩
      intro u v huv
      have hne_uv : (Sum.inl u : β ⊕ Fin 1) ≠ Sum.inl v := fun h => F.ne_of_adj huv (Sum.inl.inj h)
      have hstep : ∀ x y : β, F.Adj x y → (Sum.inl x : β ⊕ Fin 1) < Sum.inl y → c x ≠ c y := by
        intro x y hxy hlt
        let e : Finset (β ⊕ Fin 1) := suspensionEdge 3 x y
        have he_mem : e ∈ suspension F 3 :=
          mem_suspension_iff.mpr ⟨x, y, F.ne_of_adj hxy, hxy, rfl⟩
        have he_card : e.card = 3 := suspension_isKUniform F 3 (by omega) _ he_mem
        have hx_m : (Sum.inl x : β ⊕ Fin 1) ∈ e := by simp [e, suspensionEdge]
        have hy_m : (Sum.inl y : β ⊕ Fin 1) ∈ e := by simp [e, suspensionEdge]
        let i : Fin 3 := (e.orderIsoOfFin he_card).symm ⟨Sum.inl x, hx_m⟩
        let j : Fin 3 := (e.orderIsoOfFin he_card).symm ⟨Sum.inl y, hy_m⟩
        have hi : e.orderEmbOfFin he_card i = Sum.inl x :=
          congrArg Subtype.val ((e.orderIsoOfFin he_card).apply_symm_apply ⟨Sum.inl x, hx_m⟩)
        have hj : e.orderEmbOfFin he_card j = Sum.inl y :=
          congrArg Subtype.val ((e.orderIsoOfFin he_card).apply_symm_apply ⟨Sum.inl y, hy_m⟩)
        have hival : i.val = s x := by
          simpa [s, e] using index_val_suspensionEdge_left (k := 3) hlt he_card hi
        have hjval : j.val = s y + 1 := by
          simpa [s, e] using index_val_suspensionEdge_right (k := 3) hlt he_card hj
        have hsub : s x ≤ s y := Finset.card_le_card fun z hz =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, lt_trans (Finset.mem_filter.mp hz).2 hlt⟩
        have hij : i < j := by rw [Fin.lt_def, hival, hjval]; omega
        have hw := (mem_labelAllowed lam _).mp (hφ e he_mem he_card) i j hij
        have hwi : φ (e.erase (e.orderEmbOfFin he_card i)) = a y := by
          simp only [e]; rw [hi, erase_inl_left (F.ne_of_adj hxy)]
        have hwj : φ (e.erase (e.orderEmbOfFin he_card j)) = a x := by
          simp only [e]; rw [hj, erase_inl_right (F.ne_of_adj hxy)]
        rw [hwi, hwj, hjval, hival] at hw
        simpa [c, Nat.add_sub_cancel] using hw.symm
      rcases lt_or_gt_of_ne hne_uv with hlt | hgt
      · exact hstep u v huv hlt
      · exact (hstep v u huv.symm hgt).symm
    exact not_colorable_of_qOf_eq F hqpos hqF hcolor
  have hcard : (P.allowed.card : ℝ) = (q : ℝ) ^ 3 - 3 * (q : ℝ) ^ 2 + 3 * (q : ℝ) := by
    let E0 := Finset.univ.filter (fun w : Fin 3 → Fin q => w 0 = w 1)
    let E1 := Finset.univ.filter (fun w : Fin 3 → Fin q => w 1 = w 2)
    let E2 := Finset.univ.filter (fun w : Fin 3 → Fin q => σ (w 0) = w 2)
    have hcomp : P.allowed = Finset.univ \ (E0 ∪ E1 ∪ E2) := by
      ext w; simp only [P, labelPalette, mem_labelAllowed, Finset.mem_sdiff, Finset.mem_univ,
        true_and, Finset.mem_union, E0, E1, E2, Finset.mem_filter]
      constructor
      · intro h
        have h01 := h 0 1 (by decide)
        have h12 := h 1 2 (by decide)
        have h02 := h 0 2 (by decide)
        simp only [lam, Fin.val_zero, Fin.val_one, Fin.val_two, ↓reduceIte,
          show ¬(1 : ℕ) = 0 by omega, id_eq] at h01 h12 h02
        have h12' : w 1 ≠ w 2 := fun heq => h12 (congrArg σ heq)
        push Not; exact ⟨⟨h01, h12'⟩, h02⟩
      · intro h i j hij
        push Not at h
        fin_cases i <;> fin_cases j <;> simp_all [lam]
        exact fun heq => h.1.2 (hσ_inj heq)
    have hc0 : E0.card = q ^ 2 := by
      have : E0 = (Finset.univ : Finset (Fin q × Fin q)).image (fun p => ![p.1, p.1, p.2]) := by
        ext w; simp only [E0, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h; refine ⟨(w 0, w 2), ?_⟩; ext i; fin_cases i <;> simp [h]
        · rintro ⟨p, rfl⟩; simp
      rw [this, Finset.card_image_of_injOn]
      · simp [sq]
      · intro p1 _ p2 _ h; exact Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 2)
    have hc1 : E1.card = q ^ 2 := by
      have : E1 = (Finset.univ : Finset (Fin q × Fin q)).image (fun p => ![p.1, p.2, p.2]) := by
        ext w; simp only [E1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h; refine ⟨(w 0, w 1), ?_⟩; ext i; fin_cases i <;> simp [h]
        · rintro ⟨p, rfl⟩; simp
      rw [this, Finset.card_image_of_injOn]
      · simp [sq]
      · intro p1 _ p2 _ h; exact Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1)
    have hc2 : E2.card = q ^ 2 := by
      have : E2 = (Finset.univ : Finset (Fin q × Fin q)).image (fun p => ![p.1, p.2, σ p.1]) := by
        ext w; simp only [E2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro h; refine ⟨(w 0, w 1), ?_⟩; ext i; fin_cases i <;> simp [h]
        · rintro ⟨p, rfl⟩; simp
      rw [this, Finset.card_image_of_injOn]
      · simp [sq]
      · intro p1 _ p2 _ h; exact Prod.ext (by simpa using congrFun h 0) (by simpa using congrFun h 1)
    have h01 : (E0 ∩ E1).card = q := by
      have : E0 ∩ E1 = (Finset.univ : Finset (Fin q)).image (fun a => ![a, a, a]) := by
        ext w; simp only [Finset.mem_inter, E0, E1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨h0, h1⟩; refine ⟨w 0, ?_⟩; ext i; fin_cases i <;> simp [h0, h1.symm]
        · rintro ⟨a, rfl⟩; simp
      rw [this, Finset.card_image_of_injOn]
      · simp
      · intro a _ b _ h; simpa using congrFun h 0
    have h02 : (E0 ∩ E2).card = q := by
      have : E0 ∩ E2 = (Finset.univ : Finset (Fin q)).image (fun a => ![a, a, σ a]) := by
        ext w; simp only [Finset.mem_inter, E0, E2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨h0, h2⟩; refine ⟨w 0, ?_⟩; ext i
          fin_cases i
          · simp
          · simpa using congrArg Fin.val h0
          · simpa using congrArg Fin.val h2
        · rintro ⟨a, rfl⟩; simp
      rw [this, Finset.card_image_of_injOn]
      · simp
      · intro a _ b _ h; simpa using congrFun h 0
    have h12 : (E1 ∩ E2).card = q := by
      have : E1 ∩ E2 = (Finset.univ : Finset (Fin q)).image (fun a => ![a, σ a, σ a]) := by
        ext w; simp only [Finset.mem_inter, E1, E2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨w 0, ?_⟩; ext i
          fin_cases i
          · simp
          · simpa using congrArg Fin.val (h2.trans h1.symm)
          · simpa using congrArg Fin.val h2
        · rintro ⟨a, rfl⟩; simp
      rw [this, Finset.card_image_of_injOn]
      · simp
      · intro a _ b _ h; simpa using congrFun h 0
    have h012 : (E0 ∩ E1 ∩ E2).card = 0 := by
      refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
      simp only [Finset.mem_inter, E0, E1, E2, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hσ_ne (w 0) (hw.2.trans (hw.1.2.symm.trans hw.1.1.symm))
    have hu : (E0 ∪ E1 ∪ E2).card = 3 * q ^ 2 - 3 * q := by
      have hA := Finset.card_union_add_card_inter (E0 ∪ E1) E2
      have hB := Finset.card_union_add_card_inter E0 E1
      have hC : (E0 ∪ E1) ∩ E2 = (E0 ∩ E2) ∪ (E1 ∩ E2) := Finset.union_inter_distrib_right E0 E1 E2
      have hD := Finset.card_union_add_card_inter (E0 ∩ E2) (E1 ∩ E2)
      have hE : (E0 ∩ E2) ∩ (E1 ∩ E2) = E0 ∩ E1 ∩ E2 := by ext w; simp only [Finset.mem_inter]; tauto
      rw [hC] at hA; rw [hE, h012] at hD; rw [hc0, hc1, h01] at hB; rw [h02, h12] at hD; rw [hc2] at hA
      omega
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (E0 ∪ E1 ∪ E2))
    rw [← hcomp, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, hu] at hsd
    have hle1 : 3 * q ≤ 3 * q ^ 2 := by nlinarith
    have hle2 : 3 * q ^ 2 - 3 * q ≤ q ^ 3 := by
      have h3q : 3 * q ^ 2 ≤ q ^ 3 + 3 * q := by nlinarith
      omega
    have hnat : (P.allowed.card : ℤ) = (q : ℤ) ^ 3 - 3 * (q : ℤ) ^ 2 + 3 * (q : ℤ) := by
      have h1 : P.allowed.card + (3 * q ^ 2 - 3 * q) = q ^ 3 := hsd
      zify [hle1, hle2] at h1
      linarith
    exact_mod_cast hnat
  have hdens : P.density = Bk 3 q := by
    unfold Palette.density; rw [hcard, hBk3, Fintype.card_fin]; field_simp [hqR.ne']
  exact ⟨hBk3, hdens ▸ palette_density_le_uniformTuránDensity (by omega)
    (suspension_isKUniform F 3 (by omega)) (by omega) P hP_adm⟩

/-! ### Section 2: Section 5 Remark (cloning counterexample) -/

/-- The single-word palette `C = {0,1,2}`, `A = {(1,0,2,0)}` from the Remark at the end of
Section 5. -/
def sec5CounterPalette : Palette 4 (Fin 3) :=
  ⟨{![1, 0, 2, 0]}⟩

/-- Digraph cloning: replace the in- and out-neighbourhoods of `u` by those of `v`. -/
def cloneDigraph {V : Type*} [DecidableEq V] (D : V → V → Prop) (u v : V) : V → V → Prop :=
  fun x y =>
    if x = u ∧ y = u then D v v
    else if x = u then D v y
    else if y = u then D x v
    else D x y

/-- Recover pair relations `R_{i,j}` (`i < j`) from an auxiliary digraph on `Fin 3 × Fin 3`
using `eq:arcs`: `a^s → b^t ↔ (b, a) ∈ R_{s, t+1}` (for `s ≤ t`). -/
noncomputable def relOfAuxArc (D : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → Prop) : PairRelations 4 (Fin 3) :=
  fun i j =>
    if h : i < j then
      Finset.univ.filter fun p : Fin 3 × Fin 3 =>
        D (⟨i.val, by have := Fin.lt_def.mp h; omega⟩, p.2)
          (⟨j.val - 1, by have := Fin.lt_def.mp h; omega⟩, p.1)
    else ∅

/-- **Section 5 Remark (cloning counterexample)**:
For `k = 4`, `C = Fin 3`, and `A = { (1, 0, 2, 0) }`:
1. Its pair closure equals itself and its density is `1/81`.
2. The underlying undirected graph of `AuxArc` is acyclic (a forest of three paths:
   `(0,1)-(0,0)-(2,1)`, `(0,2)-(1,1)`, `(1,2)-(1,0)-(2,0)-(2,2)`).
3. States `0^1` and `1^1` are nonadjacent in `AuxArc`.
4. Replacing the in- and out-neighbourhoods of `0^1` by those of `1^1` empties `R_{1,2}`
   (and `GoodWord` count drops to `0`).
5. Replacing the in- and out-neighbourhoods of `1^1` by those of `0^1` empties `R_{0,2}`
   (and `GoodWord` count drops to `0`). -/
theorem rem_sec5_cloning_counterexample :
    let R := projectionRelations sec5CounterPalette
    let D := AuxArc (by omega : 0 < 4) R
    let u01 : Fin 3 × Fin 3 := (⟨1, by omega⟩, 0)
    let u11 : Fin 3 × Fin 3 := (⟨1, by omega⟩, 1)
    let G_under : SimpleGraph (Fin 3 × Fin 3) :=
      { Adj := fun x y => D x y ∨ D y x
        symm := ⟨fun _ _ h => h.elim Or.inr Or.inl⟩
        loopless := ⟨by
          intro ⟨s, c⟩ h
          have hd : D (s, c) (s, c) := h.elim id id
          simp only [D, AuxArc, R, sec5CounterPalette, projectionRelations, projectionRelation,
            le_refl, ↓reduceIte, Finset.image_singleton, Finset.mem_singleton,
            Prod.mk.injEq, layerPos, layerSuccPos] at hd
          fin_cases s <;> fin_cases c <;> simp at hd ⟩ }
    let R_0to1 := relOfAuxArc (cloneDigraph D u01 u11)
    let R_1to0 := relOfAuxArc (cloneDigraph D u11 u01)
    pairClosurePalette sec5CounterPalette = sec5CounterPalette ∧
    sec5CounterPalette.density = 1 / 81 ∧
    G_under.IsAcyclic ∧
    ¬ D u01 u11 ∧
    ¬ D u11 u01 ∧
    R_0to1 ⟨1, by omega⟩ ⟨2, by omega⟩ = ∅ ∧
    (Finset.univ.filter (GoodWord R_0to1)).card = 0 ∧
    R_1to0 ⟨0, by omega⟩ ⟨2, by omega⟩ = ∅ ∧
    (Finset.univ.filter (GoodWord R_1to0)).card = 0 := by
  intro R D u01 u11 G_under R_0to1 R_1to0
  have hpc : pairClosurePalette sec5CounterPalette = sec5CounterPalette := by
    have hall : (pairClosurePalette sec5CounterPalette).allowed = sec5CounterPalette.allowed := by
      ext w
      simp only [pairClosurePalette, pairClosure, sec5CounterPalette, projectionRelations,
        projectionRelation, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.image_singleton, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · intro h
        have h01 := h 0 1 (by decide)
        have h23 := h 2 3 (by decide)
        ext i; fin_cases i
        · exact congrArg Fin.val h01.1
        · exact congrArg Fin.val h01.2
        · exact congrArg Fin.val h23.1
        · exact congrArg Fin.val h23.2
      · rintro rfl i j _
        exact ⟨rfl, rfl⟩
    unfold pairClosurePalette sec5CounterPalette at hall ⊢
    congr 1
  have hdens : sec5CounterPalette.density = 1 / 81 := by
    unfold Palette.density sec5CounterPalette; norm_num
  have hD_iff : ∀ x y : Fin 3 × Fin 3, D x y ↔
      (x = (0, 0) ∧ y = (0, 1)) ∨ (x = (0, 0) ∧ y = (2, 1)) ∨ (x = (2, 1) ∧ y = (0, 0)) ∨
      (x = (0, 2) ∧ y = (1, 1)) ∨ (x = (1, 1) ∧ y = (0, 2)) ∨
      (x = (1, 2) ∧ y = (1, 0)) ∨ (x = (1, 0) ∧ y = (2, 0)) ∨ (x = (2, 0) ∧ y = (1, 0)) ∨
      (x = (2, 0) ∧ y = (2, 2)) := by
    intro ⟨s1, c1⟩ ⟨s2, c2⟩
    simp only [D, AuxArc, R, sec5CounterPalette, projectionRelations, projectionRelation,
      Finset.image_singleton, Finset.mem_singleton, Prod.mk.injEq, layerPos, layerSuccPos]
    fin_cases s1 <;> fin_cases c1 <;> fin_cases s2 <;> fin_cases c2 <;> decide
  have hacyc : G_under.IsAcyclic := by
    -- Root the three paths at `(0,0)`, `(0,2)`, `(1,0)` and orient every edge to a strict parent.
    let parent : Fin 3 × Fin 3 → Option (Fin 3 × Fin 3) := fun v =>
      match v with
      | (0, 1) => some (0, 0) | (2, 1) => some (0, 0)
      | (1, 1) => some (0, 2)
      | (1, 2) => some (1, 0) | (2, 0) => some (1, 0) | (2, 2) => some (2, 0)
      | _ => none
    let depth : Fin 3 × Fin 3 → ℕ := fun v =>
      match v with
      | (0, 0) => 0 | (0, 2) => 0 | (1, 0) => 0
      | (0, 1) => 1 | (2, 1) => 1 | (1, 1) => 1 | (1, 2) => 1 | (2, 0) => 1
      | (2, 2) => 2
      | _ => 0
    have hedge : ∀ x y : Fin 3 × Fin 3, G_under.Adj x y →
        parent x = some y ∨ parent y = some x := by
      intro x y h
      change D x y ∨ D y x at h
      rw [hD_iff, hD_iff] at h
      rcases h with h | h <;>
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hdp : ∀ x y : Fin 3 × Fin 3, parent x = some y → depth y < depth x := by
      intro ⟨s1, c1⟩ ⟨s2, c2⟩ h
      fin_cases s1 <;> fin_cases c1 <;> fin_cases s2 <;> fin_cases c2 <;> simp [parent, depth] at h ⊢
    -- On a cycle, pick a vertex of maximum depth; its two neighbors must both be its unique parent!
    intro v c hc
    have hL3 : 3 ≤ c.length := hc.three_le_length
    let idx := Finset.univ.filter (fun i : Fin c.length => True)
    have hne : idx.Nonempty := ⟨⟨0, by omega⟩, by simp [idx]⟩
    obtain ⟨m, _, hmax⟩ := Finset.exists_max_image idx (fun i => depth (c.getVert i.val)) hne
    have hprev_idx : (m.val + c.length - 1) % c.length < c.length := Nat.mod_lt _ (by omega)
    have hnext_idx : (m.val + 1) % c.length < c.length := Nat.mod_lt _ (by omega)
    have hstep_adj : ∀ i : ℕ, i < c.length → G_under.Adj (c.getVert i) (c.getVert ((i + 1) % c.length)) := by
      intro i hi
      by_cases hlast : i + 1 < c.length
      · rw [Nat.mod_eq_of_lt hlast]; exact c.adj_getVert_succ hi
      · have : i + 1 = c.length := by omega
        have heq_v : c.getVert ((i + 1) % c.length) = c.getVert (i + 1) := by
          rw [this, Nat.mod_self, c.getVert_zero, c.getVert_length]
        rw [heq_v]; exact c.adj_getVert_succ hi
    have hadj_next : G_under.Adj (c.getVert m.val) (c.getVert ((m.val + 1) % c.length)) :=
      hstep_adj m.val m.isLt
    have hadj_prev : G_under.Adj (c.getVert m.val) (c.getVert ((m.val + c.length - 1) % c.length)) := by
      have hs := hstep_adj ((m.val + c.length - 1) % c.length) hprev_idx
      have hmod : (((m.val + c.length - 1) % c.length) + 1) % c.length = m.val := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show m.val + c.length - 1 + 1 = m.val + c.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt m.isLt]
      rw [hmod] at hs; exact hs.symm
    have hle_next : depth (c.getVert ((m.val + 1) % c.length)) ≤ depth (c.getVert m.val) :=
      hmax ⟨(m.val + 1) % c.length, hnext_idx⟩ (by simp [idx])
    have hle_prev : depth (c.getVert ((m.val + c.length - 1) % c.length)) ≤ depth (c.getVert m.val) :=
      hmax ⟨(m.val + c.length - 1) % c.length, hprev_idx⟩ (by simp [idx])
    have hp_next : parent (c.getVert m.val) = some (c.getVert ((m.val + 1) % c.length)) :=
      (hedge _ _ hadj_next).elim id (fun h => absurd (hdp _ _ h) (by omega))
    have hp_prev : parent (c.getVert m.val) = some (c.getVert ((m.val + c.length - 1) % c.length)) :=
      (hedge _ _ hadj_prev).elim id (fun h => absurd (hdp _ _ h) (by omega))
    have hveq : c.getVert ((m.val + 1) % c.length) = c.getVert ((m.val + c.length - 1) % c.length) :=
      Option.some.inj (hp_next.symm.trans hp_prev)
    have hneq_idx : (m.val + 1) % c.length ≠ (m.val + c.length - 1) % c.length := by
      intro hEq
      by_cases hm0 : m.val = 0
      · rw [hm0, zero_add, Nat.mod_eq_of_lt (by omega : 1 < c.length),
          show 0 + c.length - 1 = c.length - 1 by omega,
          Nat.mod_eq_of_lt (by omega : c.length - 1 < c.length)] at hEq
        omega
      · by_cases hml : m.val + 1 < c.length
        · rw [Nat.mod_eq_of_lt hml,
            show m.val + c.length - 1 = (m.val - 1) + c.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m.val - 1 < c.length)] at hEq
          omega
        · have hm_eq : m.val + 1 = c.length := by omega
          rw [hm_eq, Nat.mod_self,
            show m.val + c.length - 1 = (m.val - 1) + c.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : m.val - 1 < c.length)] at hEq
          omega
    have hnodup : c.support.tail.Nodup := hc.support_nodup
    have hlen : c.support.tail.length = c.length := by simp
    have hget_t : ∀ i (hi : i < c.length),
        c.support.tail[i]'(by rw [hlen]; exact hi) = c.getVert (i + 1) := fun i hi => by
      rw [List.getElem_tail]
      exact (c.getVert_eq_support_getElem (by omega)).symm
    have hmap : ∀ i < c.length, c.getVert i =
        c.getVert (if i = 0 then c.length else i) := fun i _ => by
      split_ifs with h
      · subst h; rw [c.getVert_zero, c.getVert_length]
      · rfl
    have hneq_v : ∀ a b, a < c.length → b < c.length → a ≠ b → c.getVert a ≠ c.getVert b := by
      intro a b ha hb hab heq
      rw [hmap a ha, hmap b hb] at heq
      set a' := if a = 0 then c.length else a
      set b' := if b = 0 then c.length else b
      have ha1 : 1 ≤ a' ∧ a' ≤ c.length := by dsimp [a']; split_ifs <;> omega
      have hb1 : 1 ≤ b' ∧ b' ≤ c.length := by dsimp [b']; split_ifs <;> omega
      have hidx : (⟨a' - 1, by rw [hlen]; omega⟩ : Fin c.support.tail.length) =
          ⟨b' - 1, by rw [hlen]; omega⟩ := by
        apply (List.nodup_iff_injective_getElem.mp hnodup)
        change c.support.tail[a' - 1]'(by rw [hlen]; omega) =
          c.support.tail[b' - 1]'(by rw [hlen]; omega)
        rw [hget_t (a' - 1) (by omega), hget_t (b' - 1) (by omega),
          show a' - 1 + 1 = a' by omega, show b' - 1 + 1 = b' by omega]
        exact heq
      have hval : a' = b' := by have := congrArg Fin.val hidx; dsimp at this; omega
      dsimp [a', b'] at hval
      split_ifs at hval <;> omega
    exact hneq_v _ _ hnext_idx hprev_idx hneq_idx hveq
  have hna01 : ¬ D u01 u11 := by rw [hD_iff]; decide
  have hna10 : ¬ D u11 u01 := by rw [hD_iff]; decide
  have h01_empty : R_0to1 ⟨1, by omega⟩ ⟨2, by omega⟩ = ∅ := by
    ext ⟨a, b⟩
    simp only [R_0to1, relOfAuxArc, show (⟨1, by omega⟩ : Fin 4) < ⟨2, by omega⟩ by decide,
      ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    simp only [cloneDigraph, u01, u11, hD_iff]
    fin_cases a <;> fin_cases b <;> simp
  have h10_empty : R_1to0 ⟨0, by omega⟩ ⟨2, by omega⟩ = ∅ := by
    ext ⟨a, b⟩
    simp only [R_1to0, relOfAuxArc, show (⟨0, by omega⟩ : Fin 4) < ⟨2, by omega⟩ by decide,
      ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    simp only [cloneDigraph, u01, u11, hD_iff]
    fin_cases a <;> fin_cases b <;> simp
  have hgw01 : (Finset.univ.filter (GoodWord R_0to1)).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
    have h := (Finset.mem_filter.mp hw).2 ⟨1, by omega⟩ ⟨2, by omega⟩ (by decide)
    rw [h01_empty] at h; exact Finset.notMem_empty _ h
  have hgw10 : (Finset.univ.filter (GoodWord R_1to0)).card = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun w hw => ?_)
    have h := (Finset.mem_filter.mp hw).2 ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide)
    rw [h10_empty] at h; exact Finset.notMem_empty _ h
  exact ⟨hpc, hdens, hacyc, hna01, hna10, h01_empty, hgw01, h10_empty, hgw10⟩

/-! ### Section 3: Section 9.1 (Small uniformities) -/

/-- Exact `G(1)` formulas and first gain coefficients `3 A a_k^2` for `k = 4, 5, 6`. -/
theorem sec9_1_Gk_one_formulas :
    (∀ q : ℕ, 3 ≤ q → let h := (q : ℝ)⁻¹;
      Gk 4 q 1 = Bk 4 q - 3 * h ^ 4 ∧
      Gk 5 q 1 = Bk 5 q - 15 * h ^ 4 + 42 * h ^ 5 ∧
      Gk 6 q 1 = Bk 6 q - 45 * h ^ 4 + 297 * h ^ 5 - 519 * h ^ 6) ∧
    (3 * (Acoef 4 : ℝ) * ak 4 ^ 2 = 2 ∧
     3 * (Acoef 5 : ℝ) * ak 5 ^ 2 = 30 ∧
     3 * (Acoef 6 : ℝ) * ak 6 ^ 2 = 180) := by
  refine ⟨?_, ?_⟩
  · intro q hq h
    have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hh0 : h ≠ 0 := inv_ne_zero hqR.ne'
    have hden : (q : ℝ) - 3 + 3 * 1 = (q : ℝ) := by ring
    have h4 : Gk 4 q 1 = Bk 4 q - 3 * h ^ 4 := by
      unfold Gk Wk Bk
      rw [hden, bk_four_eq h hh0]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, exWeight]
      simp only [show (4 - 0 : ℕ) = 4 by rfl, show (4 - 1 : ℕ) = 3 by rfl,
        show (4 - 2 : ℕ) = 2 by rfl, show (4 - 3 : ℕ) = 1 by rfl,
        show (4 - 4 : ℕ) = 0 by rfl, Pj_zero, Pj_one, Pj_two, Pj_three, Pj_four]
      dsimp [h]; field_simp [hqR.ne']; norm_num [Nat.choose]; ring
    have h5 : Gk 5 q 1 = Bk 5 q - 15 * h ^ 4 + 42 * h ^ 5 := by
      unfold Gk Wk Bk
      rw [hden, bk_five_eq h hh0]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, exWeight]
      simp only [show (5 - 0 : ℕ) = 5 by rfl, show (5 - 1 : ℕ) = 4 by rfl,
        show (5 - 2 : ℕ) = 3 by rfl, show (5 - 3 : ℕ) = 2 by rfl,
        show (5 - 4 : ℕ) = 1 by rfl, show (5 - 5 : ℕ) = 0 by rfl,
        Pj_zero, Pj_one, Pj_two, Pj_three, Pj_four, Pj_five]
      dsimp [h]; field_simp [hqR.ne']; norm_num [Nat.choose]; ring
    have h6 : Gk 6 q 1 = Bk 6 q - 45 * h ^ 4 + 297 * h ^ 5 - 519 * h ^ 6 := by
      unfold Gk Wk Bk
      rw [hden, bk_six_eq h hh0]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, exWeight]
      simp only [show (6 - 0 : ℕ) = 6 by rfl, show (6 - 1 : ℕ) = 5 by rfl,
        show (6 - 2 : ℕ) = 4 by rfl, show (6 - 3 : ℕ) = 3 by rfl,
        show (6 - 4 : ℕ) = 2 by rfl, show (6 - 5 : ℕ) = 1 by rfl,
        show (6 - 6 : ℕ) = 0 by rfl,
        Pj_zero, Pj_one, Pj_two, Pj_three, Pj_four, Pj_five, Pj_six]
      dsimp [h]; field_simp [hqR.ne']; norm_num [Nat.choose]; ring
    exact ⟨h4, h5, h6⟩
  · norm_num [Acoef, ak]

/-- The reparametrized density function `Ψ(y)` in uniformity four (`n = q - 3`, `y = 3x / (n + 3x)`). -/
noncomputable def Psi_k4 (n y : ℝ) : ℝ :=
  bk 4 n⁻¹ * (1 - y) ^ 4 + 4 * bk 3 n⁻¹ * y * (1 - y) ^ 3 +
    4 * (1 - n⁻¹) * y ^ 2 * (1 - y) ^ 2 + (4 / 3 : ℝ) * y ^ 3 * (1 - y) +
    (4 / 27 : ℝ) * y ^ 4

/-- **Section 9.1 (`k = 4` exact reparametrization `Ψ(y)`)**:
- `G_4(x) = Ψ_4(q - 3, 3x / (q - 3 + 3x))`,
- `Ψ_4'(3/q) = -4 / q^3`,
- for every `q ≥ 5`, reducing `x` below `1` strictly improves `G_4(x)`,
- at `q = 5`, `y = 72/125` gives `569493361 / 1953125000 > 182 / 625 = Ψ_4(2, 3/5)`. -/
theorem sec9_1_k4_Psi :
    (∀ q : ℕ, 4 ≤ q → ∀ x : ℝ, 0 ≤ x →
      let n := (q : ℝ) - 3
      let y := 3 * x / (n + 3 * x)
      Gk 4 q x = Psi_k4 n y) ∧
    (∀ q : ℕ, 4 ≤ q →
      deriv (Psi_k4 ((q : ℝ) - 3)) (3 / (q : ℝ)) = -4 / (q : ℝ) ^ 3) ∧
    (∀ q : ℕ, 5 ≤ q →
      ∃ y ∈ Set.Ioo (0 : ℝ) (3 / (q : ℝ)),
        Psi_k4 ((q : ℝ) - 3) (3 / (q : ℝ)) < Psi_k4 ((q : ℝ) - 3) y) ∧
    (Psi_k4 2 (72 / 125) = 569493361 / 1953125000 ∧
     Psi_k4 2 (3 / 5) = 182 / 625 ∧
     (182 / 625 : ℝ) < 569493361 / 1953125000) := by
  have hPsi_eq : ∀ q : ℕ, 4 ≤ q → ∀ x : ℝ, 0 ≤ x →
      Gk 4 q x = Psi_k4 ((q : ℝ) - 3) (3 * x / ((q : ℝ) - 3 + 3 * x)) := by
    intro q hq x hx
    have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    set n : ℝ := (q : ℝ) - 3
    have hn : 0 < n := by dsimp [n]; linarith
    have hd : 0 < n + 3 * x := by linarith
    have h1my : 1 - 3 * x / (n + 3 * x) = n / (n + 3 * x) := by
      field_simp [hd.ne']; ring
    unfold Gk Wk Psi_k4
    rw [show (q : ℝ) - 3 = n from rfl, h1my,
        bk_four_eq n⁻¹ (inv_ne_zero hn.ne'), bk_three_eq n⁻¹ (inv_ne_zero hn.ne')]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, exWeight]
    simp only [show (4 - 0 : ℕ) = 4 by rfl, show (4 - 1 : ℕ) = 3 by rfl,
      show (4 - 2 : ℕ) = 2 by rfl, show (4 - 3 : ℕ) = 1 by rfl,
      show (4 - 4 : ℕ) = 0 by rfl, Pj_zero, Pj_one, Pj_two, Pj_three, Pj_four]
    norm_num [Nat.choose]
    field_simp [hn.ne', hd.ne']; ring
  have hderiv : ∀ q : ℕ, 4 ≤ q →
      deriv (Psi_k4 ((q : ℝ) - 3)) (3 / (q : ℝ)) = -4 / (q : ℝ) ^ 3 := by
    intro q hq
    have hq4 : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
    set n : ℝ := (q : ℝ) - 3
    have hn : n ≠ 0 := by dsimp [n]; linarith
    set y0 : ℝ := 3 / (q : ℝ)
    have h1my0 : 1 - y0 = n / (q : ℝ) := by dsimp [y0, n]; field_simp [hq0.ne']
    have hHas : HasDerivAt (Psi_k4 n)
        (-4 * bk 4 n⁻¹ * (1 - y0) ^ 3
          + 4 * bk 3 n⁻¹ * ((1 - y0) ^ 3 - 3 * y0 * (1 - y0) ^ 2)
          + 4 * (1 - n⁻¹) * (2 * y0 * (1 - y0) ^ 2 - 2 * y0 ^ 2 * (1 - y0))
          + (4 / 3 : ℝ) * (3 * y0 ^ 2 * (1 - y0) - y0 ^ 3)
          + (16 / 27 : ℝ) * y0 ^ 3) y0 := by
      unfold Psi_k4
      have h1my : HasDerivAt (fun y : ℝ => 1 - y) (-1) y0 :=
        (hasDerivAt_const y0 1).sub (hasDerivAt_id y0) |>.congr_deriv (by ring)
      have t1 : HasDerivAt (fun y => bk 4 n⁻¹ * (1 - y) ^ 4)
          (-4 * bk 4 n⁻¹ * (1 - y0) ^ 3) y0 :=
        ((h1my.pow 4).const_mul _).congr_deriv (by ring)
      have t2 : HasDerivAt (fun y => 4 * bk 3 n⁻¹ * y * (1 - y) ^ 3)
          (4 * bk 3 n⁻¹ * ((1 - y0) ^ 3 - 3 * y0 * (1 - y0) ^ 2)) y0 :=
        (((hasDerivAt_id y0).const_mul (4 * bk 3 n⁻¹)).mul (h1my.pow 3)).congr_deriv (by
          dsimp only [id, Pi.pow_apply]; ring)
      have t3 : HasDerivAt (fun y => 4 * (1 - n⁻¹) * y ^ 2 * (1 - y) ^ 2)
          (4 * (1 - n⁻¹) * (2 * y0 * (1 - y0) ^ 2 - 2 * y0 ^ 2 * (1 - y0))) y0 :=
        (((hasDerivAt_pow 2 y0).const_mul (4 * (1 - n⁻¹))).mul (h1my.pow 2)).congr_deriv (by
          dsimp only [Pi.pow_apply]; ring)
      have t4 : HasDerivAt (fun y => (4 / 3 : ℝ) * y ^ 3 * (1 - y))
          ((4 / 3 : ℝ) * (3 * y0 ^ 2 * (1 - y0) - y0 ^ 3)) y0 :=
        (((hasDerivAt_pow 3 y0).const_mul (4 / 3 : ℝ)).mul h1my).congr_deriv (by ring)
      have t5 : HasDerivAt (fun y => (4 / 27 : ℝ) * y ^ 4)
          ((16 / 27 : ℝ) * y0 ^ 3) y0 :=
        ((hasDerivAt_pow 4 y0).const_mul (4 / 27 : ℝ)).congr_deriv (by ring)
      exact (((t1.add t2).add t3).add t4).add t5
    rw [hHas.deriv, h1my0, bk_four_eq n⁻¹ (inv_ne_zero hn), bk_three_eq n⁻¹ (inv_ne_zero hn)]
    have hq_eq : (q : ℝ) = n + 3 := by dsimp [n]; ring
    dsimp [y0]; rw [hq_eq]
    have hnp3 : n + 3 ≠ 0 := by linarith
    field_simp [hn, hnp3]; ring
  have himp : ∀ q : ℕ, 5 ≤ q →
      ∃ y ∈ Set.Ioo (0 : ℝ) (3 / (q : ℝ)),
        Psi_k4 ((q : ℝ) - 3) (3 / (q : ℝ)) < Psi_k4 ((q : ℝ) - 3) y := by
    intro q hq
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    set n : ℝ := (q : ℝ) - 3
    set y0 : ℝ := 3 / (q : ℝ)
    have hy0_pos : 0 < y0 := div_pos (by norm_num) hq0
    have hd_neg : deriv (Psi_k4 n) y0 < 0 := by
      rw [hderiv q (by omega)]; exact div_neg_of_neg_of_pos (by norm_num) (pow_pos hq0 3)
    have hdiff : DifferentiableAt ℝ (Psi_k4 n) y0 := by
      unfold Psi_k4; fun_prop
    have hts : Tendsto (fun t : ℝ => t⁻¹ * (Psi_k4 n (y0 + t) - Psi_k4 n y0))
        (𝓝[<] 0) (𝓝 (deriv (Psi_k4 n) y0)) :=
      hdiff.hasDerivAt.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 (fun _ ht => ne_of_lt ht))
    have hneg_ev : ∀ᶠ t in 𝓝[<] (0 : ℝ), t⁻¹ * (Psi_k4 n (y0 + t) - Psi_k4 n y0) < 0 :=
      hts.eventually (gt_mem_nhds hd_neg)
    have hgt_ev : ∀ᶠ t in 𝓝[<] (0 : ℝ), -y0 < t :=
      nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith))
    have hlt_ev : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
    obtain ⟨t, ⟨ht1, ht2⟩, ht3⟩ := ((hneg_ev.and hgt_ev).and hlt_ev).exists
    refine ⟨y0 + t, ⟨by linarith, by linarith⟩, ?_⟩
    have hpos : 0 < Psi_k4 n (y0 + t) - Psi_k4 n y0 := by
      by_contra hle; push Not at hle
      have : 0 ≤ t⁻¹ * (Psi_k4 n (y0 + t) - Psi_k4 n y0) :=
        mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr ht3.le) hle
      linarith
    linarith
  have hq5 : Psi_k4 2 (72 / 125) = 569493361 / 1953125000 ∧
      Psi_k4 2 (3 / 5) = 182 / 625 ∧
      (182 / 625 : ℝ) < 569493361 / 1953125000 := by
    refine ⟨?_, ?_, by norm_num⟩
    · unfold Psi_k4
      rw [bk_four_eq (2 : ℝ)⁻¹ (by norm_num), bk_three_eq (2 : ℝ)⁻¹ (by norm_num)]
      norm_num
    · unfold Psi_k4
      rw [bk_four_eq (2 : ℝ)⁻¹ (by norm_num), bk_three_eq (2 : ℝ)⁻¹ (by norm_num)]
      norm_num
  exact ⟨hPsi_eq, hderiv, himp, hq5⟩

/-- **Section 9.1 (`k = 5` explicit `W_5(x)` and quartic stationary equation)**. -/
theorem sec9_1_k5_quartic (q : ℕ) (x : ℝ) :
    let n := (q : ℝ) - 3
    Wk 5 q x = Pj 5 n + 15 * x * Pj 4 n + 60 * x ^ 2 * Pj 3 n +
        90 * x ^ 3 * Pj 2 n + 60 * n * x ^ 4 + 15 * x ^ 5 ∧
    (n + 3 * x) * deriv (Wk 5 q) x - 15 * Wk 5 q x =
      -15 * n * (7 * x ^ 4 + (20 * (q : ℝ) - 96) * x ^ 3 +
        (18 * (q : ℝ) ^ 2 - 198 * (q : ℝ) + 540) * x ^ 2 +
        (4 * (q : ℝ) ^ 3 - 84 * (q : ℝ) ^ 2 + 552 * (q : ℝ) - 1164) * x -
        4 * (q : ℝ) ^ 3 + 66 * (q : ℝ) ^ 2 - 370 * (q : ℝ) + 699) := by
  intro n
  have hW : ∀ z : ℝ, Wk 5 q z = Pj 5 n + 15 * z * Pj 4 n + 60 * z ^ 2 * Pj 3 n +
      90 * z ^ 3 * Pj 2 n + 60 * n * z ^ 4 + 15 * z ^ 5 := by
    intro z; unfold Wk
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, exWeight]
    simp only [show (5 - 0 : ℕ) = 5 by rfl, show (5 - 1 : ℕ) = 4 by rfl,
      show (5 - 2 : ℕ) = 3 by rfl, show (5 - 3 : ℕ) = 2 by rfl,
      show (5 - 4 : ℕ) = 1 by rfl, show (5 - 5 : ℕ) = 0 by rfl, Pj_zero, Pj_one]
    norm_num [Nat.choose]; dsimp [n]; ring
  refine ⟨hW x, ?_⟩
  let f : ℝ → ℝ := fun z => Pj 5 n + 15 * z * Pj 4 n + 60 * z ^ 2 * Pj 3 n +
      90 * z ^ 3 * Pj 2 n + 60 * n * z ^ 4 + 15 * z ^ 5
  have hf_eq : Wk 5 q = f := funext hW
  rw [hf_eq]
  have hd : HasDerivAt f
      (15 * Pj 4 n + 120 * x * Pj 3 n + 270 * x ^ 2 * Pj 2 n +
        240 * n * x ^ 3 + 75 * x ^ 4) x := by
    dsimp [f]
    have t0 : HasDerivAt (fun _ : ℝ => Pj 5 n) 0 x := hasDerivAt_const x _
    have t1 : HasDerivAt (fun z => 15 * z * Pj 4 n) (15 * Pj 4 n) x :=
      ((hasDerivAt_id x).const_mul 15).mul_const (Pj 4 n) |>.congr_deriv (by ring)
    have t2 : HasDerivAt (fun z => 60 * z ^ 2 * Pj 3 n) (120 * x * Pj 3 n) x :=
      ((hasDerivAt_pow 2 x).const_mul 60).mul_const (Pj 3 n) |>.congr_deriv (by ring)
    have t3 : HasDerivAt (fun z => 90 * z ^ 3 * Pj 2 n) (270 * x ^ 2 * Pj 2 n) x :=
      ((hasDerivAt_pow 3 x).const_mul 90).mul_const (Pj 2 n) |>.congr_deriv (by ring)
    have t4 : HasDerivAt (fun z => 60 * n * z ^ 4) (240 * n * x ^ 3) x :=
      ((hasDerivAt_pow 4 x).const_mul (60 * n)).congr_deriv (by ring)
    have t5 : HasDerivAt (fun z => 15 * z ^ 5) (75 * x ^ 4) x :=
      ((hasDerivAt_pow 5 x).const_mul 15).congr_deriv (by ring)
    exact (((((t0.add t1).add t2).add t3).add t4).add t5).congr_deriv (by ring)
  rw [hd.deriv]
  dsimp [f]
  rw [Pj_five, Pj_four, Pj_three, Pj_two]
  dsimp [n]; ring

end UniformTuran
