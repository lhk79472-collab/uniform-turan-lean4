import MathPaper.UniformTuran.WeightedDigraph

/-!
# The weighted Furedi partition inequality (Section 5, eq. (furedi))

This file proves the main weighted digraph partition inequality used in
Section 5 of the paper: a loopless vertex-weighted `T_{r+1}`-free digraph
has an `r`-partition whose internal arc mass `I` satisfies
`e + I ≤ (1 - 1/r) w^2`.
-/

namespace UniformTuran

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Weighted Furedi partition inequality for loopless `T_{r+1}`-free
digraphs supported on `S`. -/
theorem weighted_partition_bound :
    ∀ (r : ℕ), 1 ≤ r → ∀ (arc : V → V → Prop) (ν : V → ℝ),
      (∀ x, 0 ≤ ν x) → ∀ (S : Finset V),
      (∀ x ∉ S, ν x = 0) →
      (∀ x ∈ S, ¬ arc x x) →
      TFreeOn arc S (r + 1) →
      ∃ p : V → Fin r,
        arcMass arc ν + partInternalMass arc ν p
          ≤ (1 - (1 : ℝ) / (r : ℝ)) * (∑ x ∈ S, ν x) ^ 2 := by
  classical
  intro r
  induction r with
  | zero =>
      intro hr
      omega
  | succ r ih =>
      intro hr arc ν hν S hsupp hloop htf
      by_cases hr0 : r = 0
      · subst r
        refine ⟨fun _ => (0 : Fin 1), ?_⟩
        have harc : arcMass arc ν = 0 :=
          arcMass_eq_zero_of_TFreeOn_two hloop htf hsupp
        have hIeq : partInternalMass arc ν (fun _ : V => (0 : Fin 1)) = arcMass arc ν := by
          unfold partInternalMass arcMass
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          simp
        rw [hIeq, harc]
        norm_num
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        by_cases hS : S.Nonempty
        · obtain ⟨v, hvS, hvmax⟩ := Finset.exists_max_image S
            (fun x => max (weightedOutDeg arc ν x) (weightedInDeg arc ν x)) hS
          let U : Finset V :=
            if weightedOutDeg arc ν v ≥ weightedInDeg arc ν v
            then outNbr arc S v else inNbr arc S v
          let u : ℝ := ∑ x ∈ U, ν x
          let w : ℝ := ∑ x ∈ S, ν x
          let Z : Finset V := S \ U
          have hUsub : U ⊆ S := by
            intro x hx
            dsimp [U] at hx
            split_ifs at hx with hge
            · simpa [outNbr] using (Finset.mem_filter.mp hx).1
            · simpa [inNbr] using (Finset.mem_filter.mp hx).1
          have hweightU : u
              = max (weightedOutDeg arc ν v) (weightedInDeg arc ν v) := by
            by_cases hge : weightedOutDeg arc ν v ≥ weightedInDeg arc ν v
            · have hUout : U = outNbr arc S v := by simp [U, hge]
              rw [show u = ∑ x ∈ U, ν x from rfl, hUout,
                ← weightedOutDeg_eq_sum_outNbr arc ν S hsupp v]
              exact (max_eq_left hge).symm
            · have hle : weightedOutDeg arc ν v ≤ weightedInDeg arc ν v := le_of_not_ge hge
              have hUin : U = inNbr arc S v := by simp [U, hge]
              rw [show u = ∑ x ∈ U, ν x from rfl, hUin,
                ← weightedInDeg_eq_sum_inNbr arc ν S hsupp v]
              exact (max_eq_right hle).symm
          have hdegbound : ∀ x ∈ S,
              weightedOutDeg arc ν x ≤ u ∧ weightedInDeg arc ν x ≤ u := by
            intro x hx
            have hxle := hvmax x hx
            have hle : max (weightedOutDeg arc ν x) (weightedInDeg arc ν x) ≤ u := by
              rwa [hweightU]
            exact ⟨le_trans (le_max_left _ _) hle, le_trans (le_max_right _ _) hle⟩
          have htfU : TFreeOn arc U (r + 1) := by
            by_cases hge : weightedOutDeg arc ν v ≥ weightedInDeg arc ν v
            · have hUout : U = outNbr arc S v := by simp [U, hge]
              rw [hUout]
              simpa [outNbr] using TFreeOn.outNbr htf hvS hloop
            · have hUin : U = inNbr arc S v := by simp [U, hge]
              rw [hUin]
              simpa [inNbr] using TFreeOn.inNbr htf hvS hloop
          have hloopU : ∀ x ∈ U, ¬ arc x x :=
            fun x hx => hloop x (hUsub hx)
          let νU : V → ℝ := fun x => if x ∈ U then ν x else 0
          have hνU : ∀ x, 0 ≤ νU x := by
            intro x
            by_cases hx : x ∈ U
            · simp [νU, hx, hν x]
            · simp [νU, hx]
          have hsuppU : ∀ x ∉ U, νU x = 0 := by
            intro x hx
            simp [νU, hx]
          have hr1' : 1 ≤ r := hr1
          obtain ⟨pU, hpU⟩ := ih hr1' arc νU hνU U hsuppU hloopU htfU
          have hνUsum : (∑ x ∈ U, νU x) = u := by
            dsimp [u]
            apply Finset.sum_congr rfl
            intro x hx
            simp [νU, hx]
          have hEU : arcMass arc νU = arcMassOn U arc ν :=
            arcMass_restrict_eq_arcMassOn U arc ν
          have hIU : partInternalMass arc νU pU = partInternalMassOn U arc ν pU :=
            partInternalMass_restrict_eq_partInternalMassOn U arc ν pU
          have hIHu : arcMassOn U arc ν + partInternalMassOn U arc ν pU
              ≤ (1 - (1 : ℝ) / (r : ℝ)) * u ^ 2 := by
            rw [hEU, hIU, hνUsum] at hpU
            exact hpU
          have hZweight : (∑ x ∈ Z, ν x) = w - u := by
            have hsp := Finset.sum_sdiff (s₁ := U) (s₂ := S) hUsub (f := ν)
            have hsplit : ∑ x ∈ S, ν x = ∑ x ∈ U, ν x + ∑ x ∈ Z, ν x := by
              dsimp [Z]
              rw [← hsp, add_comm]
            dsimp [w, u]
            linarith
          have hDegLe :
              (∑ x ∈ Z, ν x * (weightedOutDeg arc ν x + weightedInDeg arc ν x))
                ≤ 2 * u * (w - u) := by
            have hpt : ∀ x ∈ Z,
                ν x * (weightedOutDeg arc ν x + weightedInDeg arc ν x)
                  ≤ ν x * (2 * u) := by
              intro x hxZ
              have hxS : x ∈ S := by
                have := hxZ
                dsimp [Z] at this
                exact (Finset.mem_sdiff.mp this).1
              have hb := hdegbound x hxS
              exact mul_le_mul_of_nonneg_left (by linarith) (hν x)
            calc
              (∑ x ∈ Z, ν x * (weightedOutDeg arc ν x + weightedInDeg arc ν x))
                  ≤ ∑ x ∈ Z, ν x * (2 * u) := Finset.sum_le_sum hpt
              _ = (∑ x ∈ Z, ν x) * (2 * u) := by rw [Finset.sum_mul]
              _ = 2 * u * (w - u) := by rw [hZweight]; ring
          have hdecomp := arcMass_add_internalMass_extendPart_eq (ν := ν)
            hUsub (Z := Z) rfl hsupp pU arc
          have hAlgebra :
              (1 - (1 : ℝ) / (r : ℝ)) * u ^ 2 + 2 * u * (w - u)
                ≤ (1 - (1 : ℝ) / ((r + 1 : ℕ) : ℝ)) * w ^ 2 := by
            have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
            have hident :
                (1 - (1 : ℝ) / ((r + 1 : ℕ) : ℝ)) * w ^ 2
                  - ((1 - (1 : ℝ) / (r : ℝ)) * u ^ 2 + 2 * u * (w - u))
                = (1 / ((r : ℝ) * ((r : ℝ) + 1))) *
                    (((r : ℝ) + 1) * u - (r : ℝ) * w) ^ 2 := by
              field_simp [ne_of_gt hrpos]
              push_cast
              ring
            have hnonneg : 0 ≤ (1 / ((r : ℝ) * ((r : ℝ) + 1))) *
                (((r : ℝ) + 1) * u - (r : ℝ) * w) ^ 2 := by
              positivity
            linarith
          refine ⟨extendPart U pU, ?_⟩
          calc
            arcMass arc ν + partInternalMass arc ν (extendPart U pU)
                = (arcMassOn U arc ν + partInternalMassOn U arc ν pU)
                    + ∑ x ∈ Z, ν x *
                        (weightedOutDeg arc ν x + weightedInDeg arc ν x) := hdecomp
            _ ≤ (1 - (1 : ℝ) / (r : ℝ)) * u ^ 2 + 2 * u * (w - u) :=
                add_le_add hIHu hDegLe
            _ ≤ (1 - (1 : ℝ) / ((r + 1 : ℕ) : ℝ)) * w ^ 2 := hAlgebra
        · have hEmp : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
          have hν0 : ∀ x, ν x = 0 := by
            intro x
            by_cases hx : x ∈ S
            · simp [hEmp] at hx
            · exact hsupp x hx
          refine ⟨fun _ => (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)), ?_⟩
          have hνzero : ν = fun _ => (0 : ℝ) := by
            funext x
            exact hν0 x
          rw [hνzero]
          simp [arcMass, partInternalMass]

/-- A partition of `V` is arc-free if no arc has both endpoints in one part. -/
def PartIsArcFree (arc : V → V → Prop) {κ : Type*} (p : V → κ) : Prop :=
  ∀ x y : V, p x = p y → ¬ arc x y

lemma partInternalMass_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    (arc : V → V → Prop) (ν : V → ℝ) (p : V → κ)
    (hν : ∀ x, 0 ≤ ν x) :
    0 ≤ partInternalMass arc ν p := by
  classical
  unfold partInternalMass
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  by_cases h : arc x y ∧ p x = p y
  · simp [h, mul_nonneg (hν x) (hν y)]
  · simp [h]

/-- If the arc mass is at least `1 - 1/r - δ` (with total support weight `1`),
then the weighted Furedi inequality gives an `r`-partition whose internal
arc mass is at most `δ`. -/
lemma exists_partition_internalMass_le {r : ℕ} (hr : 1 ≤ r)
    (arc : V → V → Prop) (ν : V → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (S : Finset V) (hsupp : ∀ x ∉ S, ν x = 0)
    (hloop : ∀ x ∈ S, ¬ arc x x) (htf : TFreeOn arc S (r + 1))
    (hw : (∑ x ∈ S, ν x) = 1) {δ : ℝ}
    (hδ : 1 - (1 : ℝ) / (r : ℝ) - δ ≤ arcMass arc ν) :
    ∃ p : V → Fin r, partInternalMass arc ν p ≤ δ := by
  obtain ⟨p, hp⟩ := weighted_partition_bound r hr arc ν hν S hsupp hloop htf
  refine ⟨p, ?_⟩
  rw [hw] at hp
  norm_num at hp
  rw [one_div] at hδ
  linarith

noncomputable def crossMass {κ : Type*} [Fintype κ] [DecidableEq κ]
    (arc : V → V → Prop) (ν : V → ℝ) (p : V → κ) : ℝ := by
  classical
  exact ∑ x : V, ∑ y : V, if p x ≠ p y ∧ arc x y then ν x * ν y else 0

noncomputable def missingCrossMass {κ : Type*} [Fintype κ] [DecidableEq κ]
    (arc : V → V → Prop) (ν : V → ℝ) (p : V → κ) : ℝ := by
  classical
  exact ∑ x : V, ∑ y : V, if p x ≠ p y ∧ ¬ arc x y then ν x * ν y else 0

lemma arcMass_eq_partInternalMass_add_crossMass {κ : Type*} [Fintype κ] [DecidableEq κ]
    (arc : V → V → Prop) (ν : V → ℝ) (p : V → κ) :
    arcMass arc ν = partInternalMass arc ν p + crossMass arc ν p := by
  classical
  unfold arcMass partInternalMass crossMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases ha : arc x y
  · by_cases hp : p x = p y <;> simp [ha, hp]
  · simp [ha]

noncomputable def partWeight {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ν : V → ℝ) (p : V → κ) (a : κ) : ℝ := by
  classical
  exact ∑ x : V, if p x = a then ν x else 0

lemma sum_samePart_eq_sum_partWeight_sq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ν : V → ℝ) (p : V → κ) :
    (∑ x : V, ∑ y : V, if p x = p y then ν x * ν y else 0)
      = ∑ a : κ, (partWeight ν p a) ^ 2 := by
  classical
  symm
  calc
    ∑ a : κ, (partWeight ν p a) ^ 2
        = ∑ a : κ, ∑ i : V, ∑ j : V,
            (if p i = a then ν i else 0) * (if p j = a then ν j else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          unfold partWeight
          rw [sq, Finset.sum_mul_sum]
    _ = ∑ i : V, ∑ a : κ, ∑ j : V,
            (if p i = a then ν i else 0) * (if p j = a then ν j else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ i : V, ∑ j : V, ∑ a : κ,
            (if p i = a then ν i else 0) * (if p j = a then ν j else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
    _ = ∑ x : V, ∑ y : V, if p x = p y then ν x * ν y else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_congr rfl
          intro y _
          by_cases hxy : p x = p y
          · have hsum : (∑ a : κ, (if p x = a then ν x else 0) *
                (if p y = a then ν y else 0)) = ν x * ν y := by
              rw [Fintype.sum_eq_single (p x)]
              · simp [hxy]
              · intro a ha
                have hxa : p x ≠ a := fun h => ha h.symm
                have hya : p y ≠ a := by rw [← hxy]; exact hxa
                simp [hxa, hya]
            rw [hsum, if_pos hxy]
          · have hsum : (∑ a : κ, (if p x = a then ν x else 0) *
                (if p y = a then ν y else 0)) = 0 := by
              apply Fintype.sum_eq_zero
              intro a
              by_cases hx : p x = a
              · have hy : ¬ p y = a := by
                  intro hy; exact hxy (hx.trans hy.symm)
                simp [hx, hy]
              · simp [hx]
            rw [hsum, if_neg hxy]

lemma missingCrossMass_add_crossMass {κ : Type*} [Fintype κ] [DecidableEq κ]
    (arc : V → V → Prop) (ν : V → ℝ) (p : V → κ) :
    missingCrossMass arc ν p + crossMass arc ν p
      = ∑ x : V, ∑ y : V, if p x ≠ p y then ν x * ν y else 0 := by
  classical
  unfold missingCrossMass crossMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hp : p x ≠ p y
  · by_cases ha : arc x y <;> simp [hp, ha]
  · simp [hp]

lemma totalCrossMass_eq_sq_sub_partWeight_sq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ν : V → ℝ) (p : V → κ) :
    (∑ x : V, ∑ y : V, if p x ≠ p y then ν x * ν y else 0)
      = (∑ x : V, ν x) ^ 2 - ∑ a : κ, (partWeight ν p a) ^ 2 := by
  classical
  have hsplit : (∑ x : V, ∑ y : V, ν x * ν y)
      = (∑ x : V, ∑ y : V, if p x = p y then ν x * ν y else 0)
        + ∑ x : V, ∑ y : V, if p x ≠ p y then ν x * ν y else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hp : p x = p y <;> simp [hp]
  have hsq : (∑ x : V, ν x) ^ 2 = ∑ x : V, ∑ y : V, ν x * ν y := by
    rw [sq, Finset.sum_mul_sum]
  rw [sum_samePart_eq_sum_partWeight_sq ν p] at hsplit
  linarith

lemma missingCrossMass_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    (arc : V → V → Prop) (ν : V → ℝ) (p : V → κ) :
    missingCrossMass arc ν p
      = (∑ x : V, ν x) ^ 2 - (∑ a : κ, (partWeight ν p a) ^ 2)
          - (arcMass arc ν - partInternalMass arc ν p) := by
  classical
  have hA := arcMass_eq_partInternalMass_add_crossMass arc ν p
  have hM := missingCrossMass_add_crossMass arc ν p
  have hT := totalCrossMass_eq_sq_sub_partWeight_sq ν p
  linarith

lemma sum_partWeight_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ν : V → ℝ) (p : V → κ) :
    (∑ a : κ, partWeight ν p a) = ∑ x : V, ν x := by
  classical
  unfold partWeight
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.sum_eq_single (p x)]
  · simp
  · intro a ha
    have h : p x ≠ a := fun h => ha h.symm
    simp [h]

lemma sum_partWeight_sq_ge {κ : Type*} [Fintype κ] [DecidableEq κ]
    (ν : V → ℝ) (p : V → κ) (hr : 1 ≤ Fintype.card κ) :
    (∑ x : V, ν x) ^ 2 / (Fintype.card κ : ℝ)
      ≤ ∑ a : κ, (partWeight ν p a) ^ 2 := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
    (Finset.univ : Finset κ) (fun _ : κ => (1 : ℝ)) (fun a => partWeight ν p a)
  have hsumW := sum_partWeight_eq_sum ν p
  have hmul : (∑ x : V, ν x) ^ 2
      ≤ (Fintype.card κ : ℝ) * ∑ a : κ, (partWeight ν p a) ^ 2 := by
    rw [← hsumW]
    simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hcs
  have hpos : (0 : ℝ) < (Fintype.card κ : ℝ) := by exact_mod_cast hr
  rw [div_le_iff₀ hpos]
  simpa [mul_comm] using hmul

lemma missingCrossMass_le_internalMass_add_deficit {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hr : 1 ≤ Fintype.card κ) (arc : V → V → Prop) (ν : V → ℝ) (p : V → κ)
    (hw : (∑ x : V, ν x) = 1)
    (hF : arcMass arc ν + partInternalMass arc ν p
      ≤ 1 - (1 : ℝ) / (Fintype.card κ : ℝ)) :
    missingCrossMass arc ν p
      ≤ partInternalMass arc ν p
          + (1 - (1 : ℝ) / (Fintype.card κ : ℝ) - arcMass arc ν) := by
  classical
  have hsq := sum_partWeight_sq_ge ν p hr
  have hm := missingCrossMass_eq arc ν p
  rw [hw] at hsq hm
  norm_num at hsq hm
  rw [one_div] at hF
  rw [one_div]
  rw [hm]
  linarith

lemma exists_partition_missingCrossMass_le {r : ℕ} (hr : 1 ≤ r)
    (arc : V → V → Prop) (ν : V → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (S : Finset V) (hsupp : ∀ x ∉ S, ν x = 0)
    (hloop : ∀ x ∈ S, ¬ arc x x) (htf : TFreeOn arc S (r + 1))
    (hw : (∑ x ∈ S, ν x) = 1) {δ : ℝ}
    (hδ : 1 - (1 : ℝ) / (r : ℝ) - δ ≤ arcMass arc ν) :
    ∃ p : V → Fin r, missingCrossMass arc ν p ≤ 2 * δ := by
  classical
  have hwV : (∑ x : V, ν x) = 1 := by
    rw [← hw]
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro x _ hx
    simp [hsupp x hx]
  obtain ⟨p, hp⟩ := weighted_partition_bound r hr arc ν hν S hsupp hloop htf
  have hF : arcMass arc ν + partInternalMass arc ν p
      ≤ 1 - (1 : ℝ) / (Fintype.card (Fin r) : ℝ) := by
    simpa [hw, Fintype.card_fin] using hp
  have hI : partInternalMass arc ν p ≤ δ := by
    rw [hw] at hp
    norm_num at hp
    rw [one_div] at hδ
    linarith
  have hmiss := missingCrossMass_le_internalMass_add_deficit (κ := Fin r)
    (by simpa using hr) arc ν p hwV hF
  rw [Fintype.card_fin, one_div] at hmiss
  rw [one_div] at hδ
  refine ⟨p, ?_⟩
  have hStep : 1 - (r : ℝ)⁻¹ - arcMass arc ν ≤ δ := by linarith
  calc
    missingCrossMass arc ν p
        ≤ partInternalMass arc ν p + (1 - (r : ℝ)⁻¹ - arcMass arc ν) := hmiss
    _ ≤ δ + δ := add_le_add hI hStep
    _ = 2 * δ := by ring

end UniformTuran
