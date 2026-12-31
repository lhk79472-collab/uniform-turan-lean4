import MathPaper.UniformTuran.WeightedPartition

/-!
# Weighted selection and the union-bound argument for Section 5

We formalize the finite probabilistic selection argument used in Section 5:
if from each part `a` one chooses a candidate `x_a` with probability
proportional to its weight, then the probability that a missing cross arc is
selected is bounded by the missing-cross-mass divided by the product of the
candidate masses.  If all candidate masses are at least `t > 0` and the
missing cross mass is strictly smaller than `t^2`, a successful selection
exists.
-/

namespace UniformTuran

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : Type*} [Fintype A] [DecidableEq A]

attribute [local instance] Classical.propDecidable

/-- Splitting a function `A → V` into its values at two distinct coordinates
and the remaining coordinates. -/
private noncomputable def splitInv (a b : A) (t : V × V × ({c : A // c ≠ a ∧ c ≠ b} → V)) :
    A → V := by
  classical
  rcases t with ⟨x, y, g⟩
  exact fun c =>
    if hca : c = a then x
    else if hcb : c = b then y
    else g ⟨c, hca, hcb⟩

noncomputable def splitAtTwoEquiv (a b : A) (hab : a ≠ b) :
    (A → V) ≃ V × V × ({c : A // c ≠ a ∧ c ≠ b} → V) where
  toFun f := (f a, f b, fun c => f c.1)
  invFun := splitInv a b
  left_inv f := by
    funext c
    by_cases hca : c = a
    · simp [splitInv, hca]
    · have hba : b ≠ a := fun h => hab h.symm
      by_cases hcb : c = b
      · simp [splitInv, hca, hcb, hba]
      · simp [splitInv, hca, hcb]
  right_inv t := by
    rcases t with ⟨x, y, g⟩
    apply Prod.ext
    · simp [splitInv]
    · apply Prod.ext
      · simp [splitInv, hab.symm]
      · funext c
        simp [splitInv, c.2.1, c.2.2]

set_option maxHeartbeats 4000000 in
lemma sum_bad_mul_prod_eq (bad : V → V → Prop) (g : A → V → ℝ) {a b : A} (hab : a ≠ b) :
    (∑ f : A → V,
        (if bad (f a) (f b) then (1 : ℝ) else 0) * ∏ c : A, g c (f c))
      = (∑ x : V, ∑ y : V, if bad x y then g a x * g b y else 0) *
        (∏ c ∈ Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ b), ∑ x : V, g c x) := by
  classical
  let hFintype : Fintype {c : A // c ≠ a ∧ c ≠ b} := Fintype.ofFinite _
  letI := hFintype
  let B : Finset A := Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ b)
  let e := splitAtTwoEquiv (V := V) a b hab
  have hfilter : (Finset.univ : Finset A) \ ({a, b} : Finset A) = B := by
    ext c
    simp [B]
  have hprod_split : ∀ f : A → V,
      (∏ c : A, g c (f c))
        = g a (f a) * g b (f b)
            * ∏ c : {c : A // c ≠ a ∧ c ≠ b}, g c.1 (f c.1) := by
    intro f
    have hsub : ({a, b} : Finset A) ⊆ (Finset.univ : Finset A) := by simp
    have hprod := Finset.prod_sdiff hsub (f := fun c : A => g c (f c))
    rw [Finset.prod_pair hab] at hprod
    have hsubtype := Finset.prod_subtype
      (p := fun c : A => c ≠ a ∧ c ≠ b) (F := hFintype) B
      (by intro c; simp [B])
      (fun c : A => g c (f c))
    have hB : B = (Finset.univ : Finset A) \ {a, b} := hfilter.symm
    rw [hB] at hsubtype
    rw [← hprod]
    rw [← hsubtype]
    ring
  let G : V × V × ({c : A // c ≠ a ∧ c ≠ b} → V) → ℝ := fun t =>
    (if bad t.1 t.2.1 then (1 : ℝ) else 0) *
      (g a t.1 * g b t.2.1
        * ∏ c : {c : A // c ≠ a ∧ c ≠ b}, g c.1 (t.2.2 c))
  have hchange :
      (∑ f : A → V,
          (if bad (f a) (f b) then (1 : ℝ) else 0) * ∏ c : A, g c (f c))
        = ∑ t : V × V × ({c : A // c ≠ a ∧ c ≠ b} → V), G t := by
    apply Fintype.sum_equiv e
      (fun f : A → V =>
        (if bad (f a) (f b) then (1 : ℝ) else 0) * ∏ c : A, g c (f c)) G
    intro f
    simp [e, splitAtTwoEquiv, G, hprod_split f]
  rw [hchange]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  simp only [G]
  have hsumx2 : ∀ x x1 : V,
      (∑ x2 : ({c : A // c ≠ a ∧ c ≠ b} → V),
          (if bad x x1 then (1 : ℝ) else 0) *
            (g a x * g b x1
              * ∏ c : {c : A // c ≠ a ∧ c ≠ b}, g c.1 (x2 c)))
        = (if bad x x1 then g a x * g b x1 else 0)
            * ∏ c : {c : A // c ≠ a ∧ c ≠ b}, ∑ z : V, g c.1 z := by
    intro x x1
    by_cases hb : bad x x1
    · simp only [hb, if_true, one_mul]
      rw [← Finset.mul_sum, Fintype.prod_sum]
    · simp [hb]
  simp_rw [hsumx2]
  have hprod_sub : (∏ c : {c : A // c ≠ a ∧ c ≠ b}, ∑ z : V, g c.1 z)
      = ∏ c ∈ Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ b), ∑ z : V, g c z := by
    exact (Finset.prod_subtype (p := fun c : A => c ≠ a ∧ c ≠ b)
      (F := hFintype)
      (Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ b))
      (by intro c; simp) (fun c : A => ∑ z : V, g c z)).symm
  rw [← hprod_sub]
  simp_rw [Finset.sum_mul]

lemma sum_pair_ite_mem (f : V → V → ℝ) (A B : Finset V) :
    (∑ x : V, ∑ y : V, (if x ∈ A ∧ y ∈ B then f x y else 0))
      = ∑ x ∈ A, ∑ y ∈ B, f x y := by
  calc
    (∑ x : V, ∑ y : V, (if x ∈ A ∧ y ∈ B then f x y else 0))
        = ∑ x : V, if x ∈ A then (∑ y : V, if y ∈ B then f x y else 0) else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases hx : x ∈ A
          · simp [hx]
          · simp [hx]
    _ = ∑ x ∈ A, ∑ y : V, if y ∈ B then f x y else 0 := by
          rw [Finset.sum_ite_mem]
          simp
    _ = ∑ x ∈ A, ∑ y ∈ B, f x y := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.sum_ite_mem]
          simp

set_option maxHeartbeats 4000000 in
theorem weighted_selection_union_bound
    (arc : V → V → Prop) (ν : V → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (U : A → Finset V)
    (hno : ∀ f : A → V, (∀ a, f a ∈ U a) →
      ∃ a b : A, a ≠ b ∧ ¬ arc (f a) (f b)) :
    (∏ a : A, ∑ x ∈ U a, ν x)
      ≤ ∑ a : A, ∑ b : A,
          if a ≠ b then
            (∑ x ∈ U a, ∑ y ∈ U b,
                if ¬ arc x y then ν x * ν y else 0)
              * ∏ c ∈ Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ b),
                  ∑ x ∈ U c, ν x
          else 0 := by
  let g : A → V → ℝ := fun c x => if x ∈ U c then ν x else 0
  let W : (A → V) → ℝ := fun f => ∏ c : A, g c (f c)
  have hUproj : ∀ c : A, (∑ x : V, g c x) = ∑ x ∈ U c, ν x := by
    intro c
    simp [g]
  have hsumW : (∑ f : A → V, W f) = ∏ a : A, ∑ x : V, g a x := by
    simpa [W] using (Fintype.prod_sum (f := fun a x => g a x)).symm
  have hWnonneg : ∀ f : A → V, 0 ≤ W f := by
    intro f
    exact Finset.prod_nonneg (by intro a _; by_cases h : f a ∈ U a <;> simp [g, h, hν])
  have hpoint : ∀ f : A → V, W f ≤ ∑ a : A, ∑ b : A,
      if a ≠ b ∧ ¬ arc (f a) (f b) then W f else 0 := by
    intro f
    by_cases hf : ∀ a, f a ∈ U a
    · obtain ⟨a, b, hne, hbad⟩ := hno f hf
      have hterm : (if a ≠ b ∧ ¬ arc (f a) (f b) then W f else 0) = W f := by
        simp [hne, hbad]
      have hinner_nonneg : ∀ b' : A, 0 ≤
          (if a ≠ b' ∧ ¬ arc (f a) (f b') then W f else 0) := by
        intro b'
        by_cases h : a ≠ b' ∧ ¬ arc (f a) (f b')
        · simp [h]
          exact hWnonneg f
        · simp [h]
      have h1 : (if a ≠ b ∧ ¬ arc (f a) (f b) then W f else 0)
          ≤ ∑ b' : A, (if a ≠ b' ∧ ¬ arc (f a) (f b') then W f else 0) :=
        Finset.single_le_sum (fun b' _ => hinner_nonneg b') (Finset.mem_univ b)
      have h2 : (∑ b' : A, (if a ≠ b' ∧ ¬ arc (f a) (f b') then W f else 0))
          ≤ ∑ a' : A, ∑ b' : A,
              (if a' ≠ b' ∧ ¬ arc (f a') (f b') then W f else 0) := by
        exact Finset.single_le_sum
          (f := fun a' : A => ∑ b' : A,
            (if a' ≠ b' ∧ ¬ arc (f a') (f b') then W f else 0))
          (fun a' _ => Finset.sum_nonneg (fun b' _ => by
            by_cases h : a' ≠ b' ∧ ¬ arc (f a') (f b')
            · simp [h]
              exact hWnonneg f
            · simp [h]))
          (Finset.mem_univ a)
      exact (le_of_eq hterm.symm).trans (h1.trans h2)
    · have hW0 : W f = 0 := by
        push_neg at hf
        obtain ⟨a, ha⟩ := hf
        exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [g, ha])
      rw [hW0]
      apply Finset.sum_nonneg
      intro a _
      apply Finset.sum_nonneg
      intro b _
      by_cases h : a ≠ b ∧ ¬ arc (f a) (f b) <;> simp [h]
  calc
    (∏ a : A, ∑ x ∈ U a, ν x)
        = ∏ a : A, ∑ x : V, g a x := by
          apply Finset.prod_congr rfl
          intro a _
          exact (hUproj a).symm
    _ = ∑ f : A → V, W f := hsumW.symm
    _ ≤ ∑ f : A → V, ∑ a : A, ∑ b : A,
          if a ≠ b ∧ ¬ arc (f a) (f b) then W f else 0 :=
        Finset.sum_le_sum (fun f _ => hpoint f)
    _ = ∑ a : A, ∑ b : A, ∑ f : A → V,
          if a ≠ b ∧ ¬ arc (f a) (f b) then W f else 0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro a _
        rw [Finset.sum_comm]
    _ = ∑ a : A, ∑ b : A,
          if a ≠ b then
            (∑ x ∈ U a, ∑ y ∈ U b,
                if ¬ arc x y then ν x * ν y else 0)
              * ∏ c ∈ Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ b),
                  ∑ x ∈ U c, ν x
          else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        by_cases hab : a = b
        · subst b
          simp
        · have hne : a ≠ b := hab
          rw [if_pos hne]
          have hfac := sum_bad_mul_prod_eq (bad := fun x y => ¬ arc x y) g hne
          have hleft : (∑ f : A → V,
              if a ≠ b ∧ ¬ arc (f a) (f b) then W f else 0)
              = ∑ f : A → V, (if ¬ arc (f a) (f b) then (1 : ℝ) else 0)
                  * ∏ c : A, g c (f c) := by
            apply Finset.sum_congr rfl
            intro f _
            simp [W, hne, mul_comm]
          rw [hleft]
          convert hfac.trans ?_ using 2
          · split_ifs <;> simp
          ·
            have hA : (∑ x : V, ∑ y : V,
                  if ¬ arc x y then g a x * g b y else 0)
                = ∑ x ∈ U a, ∑ y ∈ U b,
                    if ¬ arc x y then ν x * ν y else 0 := by
              calc
                (∑ x : V, ∑ y : V,
                    if ¬ arc x y then g a x * g b y else 0)
                    = ∑ x : V, ∑ y : V,
                        if x ∈ U a ∧ y ∈ U b
                          then (if ¬ arc x y then ν x * ν y else 0)
                          else 0 := by
                      apply Finset.sum_congr rfl
                      intro x _
                      apply Finset.sum_congr rfl
                      intro y _
                      by_cases hx : x ∈ U a <;> by_cases hy : y ∈ U b <;>
                        by_cases ha : arc x y <;> simp [g, hx, hy, ha]
                _ = ∑ x ∈ U a, ∑ y ∈ U b,
                        if ¬ arc x y then ν x * ν y else 0 := by
                      exact sum_pair_ite_mem
                        (fun x y => if ¬ arc x y then ν x * ν y else 0) (U a) (U b)
            have hB : (∏ c ∈ Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ b),
                  ∑ x : V, g c x)
                = ∏ c ∈ Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ b),
                    ∑ x ∈ U c, ν x := by
              apply Finset.prod_congr rfl
              intro c _
              exact hUproj c
            convert congrArg₂ (· * ·) hA hB using 2
            apply Finset.sum_congr rfl
            intro x _
            apply Finset.sum_congr rfl
            intro y _
            by_cases h : ¬ arc x y <;> simp [h]
noncomputable def selectionBadMass (arc : V → V → Prop) (ν : V → ℝ)
    (U : A → Finset V) (a b : A) : ℝ := by
  classical
  exact ∑ x ∈ U a, ∑ y ∈ U b, if ¬ arc x y then ν x * ν y else 0

lemma selectionBadMass_nonneg (arc : V → V → Prop) (ν : V → ℝ)
    (U : A → Finset V) (hν : ∀ x, 0 ≤ ν x) (a b : A) :
    0 ≤ selectionBadMass arc ν U a b := by
  classical
  unfold selectionBadMass
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  by_cases h : ¬ arc x y
  · simp [h, mul_nonneg (hν x) (hν y)]
  · simp [h]

lemma prod_filter_mul_mul_eq (f : A → ℝ) {a b : A} (hab : a ≠ b) :
    (∏ c ∈ Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ b), f c) * (f a * f b)
      = ∏ c : A, f c := by
  classical
  let B : Finset A := Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ b)
  have hB : B = (Finset.univ : Finset A) \ {a, b} := by
    ext c
    simp [B]
  have hsub : ({a, b} : Finset A) ⊆ (Finset.univ : Finset A) := by simp
  have hprod := Finset.prod_sdiff hsub (f := f)
  rw [Finset.prod_pair hab] at hprod
  rw [← hB] at hprod
  exact hprod

set_option maxHeartbeats 4000000 in
theorem exists_good_selection_of_badmass_lt
    (arc : V → V → Prop) (ν : V → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (U : A → Finset V) {t : ℝ} (ht : 0 < t)
    (hbt : ∀ a : A, t ≤ ∑ x ∈ U a, ν x)
    (hB : (∑ a : A, ∑ b : A,
        if a ≠ b then selectionBadMass arc ν U a b else 0) < t ^ 2) :
    ∃ f : A → V, (∀ a : A, f a ∈ U a) ∧
      ∀ a b : A, a ≠ b → arc (f a) (f b) := by
  classical
  by_contra hgood
  have hno : ∀ f : A → V, (∀ a : A, f a ∈ U a) →
      ∃ a b : A, a ≠ b ∧ ¬ arc (f a) (f b) := by
    intro f hf
    by_contra hnot
    apply hgood
    refine ⟨f, hf, ?_⟩
    intro a b hab
    by_contra hbad
    exact hnot ⟨a, b, hab, hbad⟩
  let b : A → ℝ := fun a => ∑ x ∈ U a, ν x
  let P : ℝ := ∏ a : A, b a
  let RHS : ℝ := ∑ a : A, ∑ bb : A,
      if a ≠ bb then selectionBadMass arc ν U a bb *
        ∏ c ∈ Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ bb), b c
      else 0
  let Btot : ℝ := ∑ a : A, ∑ bb : A,
      if a ≠ bb then selectionBadMass arc ν U a bb else 0
  have hbpos : ∀ a : A, 0 < b a := fun a => lt_of_lt_of_le ht (hbt a)
  have hPpos : 0 < P := Finset.prod_pos (fun a _ => hbpos a)
  have hU := weighted_selection_union_bound arc ν hν U hno
  have hPle : P ≤ RHS := by
    simpa [P, RHS, b, selectionBadMass] using hU
  have hscale : t ^ 2 * RHS ≤ Btot * P := by
    dsimp [RHS, Btot]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a _
    apply Finset.sum_le_sum
    intro bb _
    by_cases hab : a = bb
    · subst bb
      simp
    · have hne : a ≠ bb := hab
      have hPab_nonneg : 0 ≤
          ∏ c ∈ Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ bb), b c := by
        apply Finset.prod_nonneg
        intro c _
        exact le_of_lt (hbpos c)
      have hbb : t ^ 2 ≤ b a * b bb := by nlinarith [hbt a, hbt bb, ht]
      have hprod := prod_filter_mul_mul_eq (f := b) hne
      have hstep : t ^ 2 *
            (∏ c ∈ Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ bb), b c)
            ≤ P := by
        calc
          t ^ 2 * (∏ c ∈ Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ bb), b c)
              ≤ (b a * b bb) *
                  (∏ c ∈ Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ bb), b c) :=
                mul_le_mul_of_nonneg_right hbb hPab_nonneg
          _ = P := by
                dsimp [P]
                rw [← hprod]
                ring
      have hterm : t ^ 2 * (selectionBadMass arc ν U a bb *
            ∏ c ∈ Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ bb), b c)
            ≤ selectionBadMass arc ν U a bb * P := by
        calc
          t ^ 2 * (selectionBadMass arc ν U a bb *
              ∏ c ∈ Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ bb), b c)
              = selectionBadMass arc ν U a bb *
                  (t ^ 2 *
                    ∏ c ∈ Finset.univ.filter (fun c : A => c ≠ a ∧ c ≠ bb), b c) := by ring
          _ ≤ selectionBadMass arc ν U a bb * P :=
                mul_le_mul_of_nonneg_left hstep
                  (selectionBadMass_nonneg arc ν U hν a bb)
      simpa [hne] using hterm
  have hB' : Btot < t ^ 2 := by simpa [Btot, selectionBadMass] using hB
  have ht2pos : 0 < t ^ 2 := by positivity
  have h1 : t ^ 2 * P ≤ t ^ 2 * RHS :=
    mul_le_mul_of_nonneg_left hPle (le_of_lt ht2pos)
  have h3 : Btot * P < t ^ 2 * P :=
    mul_lt_mul_of_pos_right hB' hPpos
  linarith

noncomputable def bidirNbr (arc : V → V → Prop) (part : V → Fin q) (S : Finset V)
    (v : V) (a : Fin q) : Finset V := by
  classical
  exact S.filter (fun x => part x = a ∧ arc v x ∧ arc x v)

lemma bidirNbr_subset {q : ℕ} (arc : V → V → Prop) (part : V → Fin q)
    (S : Finset V) (v : V) (a : Fin q) :
    bidirNbr arc part S v a ⊆ S := by
  intro x hx
  exact (Finset.mem_filter.mp hx).1

set_option maxHeartbeats 4000000 in
theorem not_all_large_bidirNbr {q : ℕ} (arc : V → V → Prop) (ν : V → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (S : Finset V) (part : V → Fin q) (v : V) (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (q + 1))
    {t : ℝ} (ht : 0 < t)
    (hbt : ∀ a : Fin q, t ≤ ∑ x ∈ bidirNbr arc part S v a, ν x)
    (hB : (∑ a : Fin q, ∑ b : Fin q,
        if a ≠ b then selectionBadMass arc ν (bidirNbr arc part S v) a b else 0)
          < t ^ 2) :
    False := by
  classical
  let U : Fin q → Finset V := bidirNbr arc part S v
  obtain ⟨f, hfmem, hgood⟩ :=
    exists_good_selection_of_badmass_lt arc ν hν U ht hbt hB
  have hpart : ∀ a : Fin q, part (f a) = a := by
    intro a
    exact (Finset.mem_filter.mp (hfmem a)).2.1
  have hout : ∀ a : Fin q, arc v (f a) := by
    intro a
    exact (Finset.mem_filter.mp (hfmem a)).2.2.1
  have hback : ∀ a : Fin q, arc (f a) v := by
    intro a
    exact (Finset.mem_filter.mp (hfmem a)).2.2.2
  have hfv : ∀ a : Fin q, f a ≠ v := by
    intro a h
    have hvv : arc v v := by simpa [h] using hout a
    exact hloop v hv hvv
  let g : Fin (q + 1) → V := Fin.snoc f v
  have hginj : Function.Injective g := by
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases with
        | last => rfl
        | cast b =>
            exfalso
            apply hfv b
            have hb : v = f b := by simpa [g] using hij
            exact hb.symm
    | cast a =>
        cases j using Fin.lastCases with
        | last =>
            exfalso
            apply hfv a
            simpa [g] using hij
        | cast b =>
            have hfab : f a = f b := by simpa [g] using hij
            have hab : a = b := by
              have := congrArg part hfab
              simpa [hpart a, hpart b] using this
            exact congrArg Fin.castSucc hab
  have hgmem : ∀ i : Fin (q + 1), g i ∈ S := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa [g] using hv
    | cast a =>
        simpa [g] using (Finset.mem_filter.mp (hfmem a)).1
  have htrans : ∀ i j : Fin (q + 1), i < j → arc (g i) (g j) := by
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases with
        | last => simp at hij
        | cast b =>
            exfalso
            simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hij
            omega
    | cast a =>
        cases j using Fin.lastCases with
        | last => simpa [g] using hback a
        | cast b =>
            have hne : a ≠ b := by
              intro h
              subst b
              exact (lt_irrefl _ hij)
            simpa [g] using hgood a b hne
  exact (hT g hginj hgmem) htrans

theorem exists_small_bidirNbr {q : ℕ} (arc : V → V → Prop) (ν : V → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (S : Finset V) (part : V → Fin q) (v : V) (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (q + 1))
    {t : ℝ} (ht : 0 < t)
    (hB : (∑ a : Fin q, ∑ b : Fin q,
        if a ≠ b then selectionBadMass arc ν (bidirNbr arc part S v) a b else 0)
          < t ^ 2) :
    ∃ a : Fin q, (∑ x ∈ bidirNbr arc part S v a, ν x) < t := by
  by_contra hsmall
  apply not_all_large_bidirNbr arc ν hν S part v hv hloop hT ht _ hB
  intro a
  by_contra hlt
  exact hsmall ⟨a, lt_of_not_ge hlt⟩

noncomputable def partCell {q : ℕ} (part : V → Fin q) (a : Fin q) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => part x = a)

lemma missingCrossMass_eq_sum_partCell {q : ℕ} (arc : V → V → Prop)
    (ν : V → ℝ) (part : V → Fin q) :
    missingCrossMass arc ν part
      = ∑ a : Fin q, ∑ b : Fin q,
          if a ≠ b then
            ∑ x ∈ partCell part a, ∑ y ∈ partCell part b,
              if ¬ arc x y then ν x * ν y else 0
          else 0 := by
  classical
  unfold missingCrossMass
  calc
    (∑ x : V, ∑ y : V, if part x ≠ part y ∧ ¬ arc x y then ν x * ν y else 0)
        = ∑ a : Fin q,
            ∑ x ∈ partCell part a, ∑ y : V,
              if part x ≠ part y ∧ ¬ arc x y then ν x * ν y else 0 := by
          rw [← Finset.sum_fiberwise (Finset.univ : Finset V) part
            (fun x => ∑ y : V,
              if part x ≠ part y ∧ ¬ arc x y then ν x * ν y else 0)]
          simp [partCell]
    _ = ∑ a : Fin q, ∑ b : Fin q,
          if a ≠ b then
            ∑ x ∈ partCell part a, ∑ y ∈ partCell part b,
              if ¬ arc x y then ν x * ν y else 0
          else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          calc
            (∑ x ∈ partCell part a, ∑ y : V,
                if part x ≠ part y ∧ ¬ arc x y then ν x * ν y else 0)
                = ∑ x ∈ partCell part a, ∑ b : Fin q, ∑ y ∈ partCell part b,
                    if a ≠ b then (if ¬ arc x y then ν x * ν y else 0) else 0 := by
                  apply Finset.sum_congr rfl
                  intro x hx
                  have hpx : part x = a := (Finset.mem_filter.mp hx).2
                  rw [← Finset.sum_fiberwise (Finset.univ : Finset V) part
                    (fun y => if part x ≠ part y ∧ ¬ arc x y then ν x * ν y else 0)]
                  apply Finset.sum_congr rfl
                  intro b _
                  apply Finset.sum_congr rfl
                  intro y hy
                  have hpy : part y = b := (Finset.mem_filter.mp hy).2
                  by_cases hab : a = b
                  · simp [hpx, hpy, hab]
                  · by_cases harc : arc x y <;> simp [hpx, hpy, hab, harc]
            _ = ∑ b : Fin q, ∑ x ∈ partCell part a, ∑ y ∈ partCell part b,
                    if a ≠ b then (if ¬ arc x y then ν x * ν y else 0) else 0 := by
                  rw [Finset.sum_comm]
            _ = ∑ b : Fin q,
                  if a ≠ b then
                    ∑ x ∈ partCell part a, ∑ y ∈ partCell part b,
                      if ¬ arc x y then ν x * ν y else 0
                  else 0 := by
                  apply Finset.sum_congr rfl
                  intro b _
                  by_cases hab : a = b
                  · subst b
                    simp
                  · simp [hab]

lemma selectionBadMass_sum_le_missingCrossMass {q : ℕ} (arc : V → V → Prop)
    (ν : V → ℝ) (hν : ∀ x, 0 ≤ ν x) (part : V → Fin q)
    (U : Fin q → Finset V) (hU : ∀ a : Fin q, U a ⊆ partCell part a) :
    (∑ a : Fin q, ∑ b : Fin q,
        if a ≠ b then selectionBadMass arc ν U a b else 0)
      ≤ missingCrossMass arc ν part := by
  classical
  rw [missingCrossMass_eq_sum_partCell arc ν part]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  by_cases hab : a = b
  · subst b
    simp
  · have hne : a ≠ b := hab
    simp only [if_pos hne]
    unfold selectionBadMass
    have hle1 : (∑ x ∈ U a, ∑ y ∈ U b,
          if ¬ arc x y then ν x * ν y else 0)
        ≤ ∑ x ∈ U a, ∑ y ∈ partCell part b,
            if ¬ arc x y then ν x * ν y else 0 := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum_of_subset_of_nonneg (hU b)
      intro y _ _
      by_cases h : ¬ arc x y
      · simp [h, mul_nonneg (hν x) (hν y)]
      · simp [h]
    have hle2 : (∑ x ∈ U a, ∑ y ∈ partCell part b,
          if ¬ arc x y then ν x * ν y else 0)
        ≤ ∑ x ∈ partCell part a, ∑ y ∈ partCell part b,
            if ¬ arc x y then ν x * ν y else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (hU a)
      intro x _ _
      apply Finset.sum_nonneg
      intro y _
      by_cases h : ¬ arc x y
      · simp [h, mul_nonneg (hν x) (hν y)]
      · simp [h]
    exact hle1.trans hle2

theorem exists_small_bidirNbr_of_missingCrossMass_lt {q : ℕ}
    (arc : V → V → Prop) (ν : V → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (S : Finset V) (part : V → Fin q) (v : V) (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (q + 1))
    {t : ℝ} (ht : 0 < t)
    (hmiss : missingCrossMass arc ν part < t ^ 2) :
    ∃ a : Fin q, (∑ x ∈ bidirNbr arc part S v a, ν x) < t := by
  classical
  have hUsub : ∀ a : Fin q, bidirNbr arc part S v a ⊆ partCell part a := by
    intro a x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    exact (Finset.mem_filter.mp hx).2.1
  have hsum := selectionBadMass_sum_le_missingCrossMass arc ν hν part
    (bidirNbr arc part S v) hUsub
  have hB : (∑ a : Fin q, ∑ b : Fin q,
      if a ≠ b then selectionBadMass arc ν (bidirNbr arc part S v) a b else 0)
        < t ^ 2 := lt_of_le_of_lt hsum hmiss
  exact exists_small_bidirNbr arc ν hν S part v hv hloop hT ht hB

noncomputable def outPartNbr {q : ℕ} (arc : V → V → Prop) (part : V → Fin q)
    (S : Finset V) (v : V) (a : Fin q) : Finset V := by
  classical
  exact S.filter (fun x => part x = a ∧ arc v x)

noncomputable def inPartNbr {q : ℕ} (arc : V → V → Prop) (part : V → Fin q)
    (S : Finset V) (v : V) (a : Fin q) : Finset V := by
  classical
  exact S.filter (fun x => part x = a ∧ arc x v)

lemma outPartNbr_subset_cell {q : ℕ} (arc : V → V → Prop) (part : V → Fin q)
    (S : Finset V) (v : V) (a : Fin q) :
    outPartNbr arc part S v a ⊆ partCell part a := by
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
  exact (Finset.mem_filter.mp hx).2.1

lemma inPartNbr_subset_cell {q : ℕ} (arc : V → V → Prop) (part : V → Fin q)
    (S : Finset V) (v : V) (a : Fin q) :
    inPartNbr arc part S v a ⊆ partCell part a := by
  intro x hx
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
  exact (Finset.mem_filter.mp hx).2.1

set_option maxHeartbeats 4000000 in
theorem not_all_large_outPartNbr {q : ℕ} (arc : V → V → Prop) (ν : V → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (S : Finset V) (part : V → Fin q) (v : V) (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (q + 1))
    {t : ℝ} (ht : 0 < t)
    (hbt : ∀ a : Fin q, t ≤ ∑ x ∈ outPartNbr arc part S v a, ν x)
    (hB : (∑ a : Fin q, ∑ b : Fin q,
        if a ≠ b then selectionBadMass arc ν (outPartNbr arc part S v) a b else 0)
          < t ^ 2) :
    False := by
  classical
  let U : Fin q → Finset V := outPartNbr arc part S v
  obtain ⟨f, hfmem, hgood⟩ :=
    exists_good_selection_of_badmass_lt arc ν hν U ht hbt hB
  have hpart : ∀ a : Fin q, part (f a) = a := by
    intro a
    exact (Finset.mem_filter.mp (hfmem a)).2.1
  have hout : ∀ a : Fin q, arc v (f a) := by
    intro a
    exact (Finset.mem_filter.mp (hfmem a)).2.2
  have hfv : ∀ a : Fin q, f a ≠ v := by
    intro a h
    have hvv : arc v v := by simpa [h] using hout a
    exact hloop v hv hvv
  let g : Fin (q + 1) → V := Fin.cons v f
  have hginj : Function.Injective g := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ b =>
            exfalso
            apply hfv b
            have hb : v = f b := by simpa [g] using hij
            exact hb.symm
    | succ a =>
        cases j using Fin.cases with
        | zero =>
            exfalso
            apply hfv a
            simpa [g] using hij
        | succ b =>
            have hfab : f a = f b := by simpa [g] using hij
            have hab : a = b := by
              have := congrArg part hfab
              simpa [hpart a, hpart b] using this
            exact congrArg Fin.succ hab
  have hgmem : ∀ i : Fin (q + 1), g i ∈ S := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [g] using hv
    | succ a =>
        simpa [g] using (Finset.mem_filter.mp (hfmem a)).1
  have htrans : ∀ i j : Fin (q + 1), i < j → arc (g i) (g j) := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ b => simpa [g] using hout b
    | succ a =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ b =>
            have hne : a ≠ b := by
              intro h
              subst b
              exact (lt_irrefl _ hij)
            simpa [g] using hgood a b hne
  exact (hT g hginj hgmem) htrans

set_option maxHeartbeats 4000000 in
theorem not_all_large_inPartNbr {q : ℕ} (arc : V → V → Prop) (ν : V → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (S : Finset V) (part : V → Fin q) (v : V) (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (q + 1))
    {t : ℝ} (ht : 0 < t)
    (hbt : ∀ a : Fin q, t ≤ ∑ x ∈ inPartNbr arc part S v a, ν x)
    (hB : (∑ a : Fin q, ∑ b : Fin q,
        if a ≠ b then selectionBadMass arc ν (inPartNbr arc part S v) a b else 0)
          < t ^ 2) :
    False := by
  classical
  let U : Fin q → Finset V := inPartNbr arc part S v
  obtain ⟨f, hfmem, hgood⟩ :=
    exists_good_selection_of_badmass_lt arc ν hν U ht hbt hB
  have hpart : ∀ a : Fin q, part (f a) = a := by
    intro a
    exact (Finset.mem_filter.mp (hfmem a)).2.1
  have hin : ∀ a : Fin q, arc (f a) v := by
    intro a
    exact (Finset.mem_filter.mp (hfmem a)).2.2
  have hfv : ∀ a : Fin q, f a ≠ v := by
    intro a h
    have hvv : arc v v := by simpa [h] using hin a
    exact hloop v hv hvv
  let g : Fin (q + 1) → V := Fin.snoc f v
  have hginj : Function.Injective g := by
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases with
        | last => rfl
        | cast b =>
            exfalso
            apply hfv b
            have hb : v = f b := by simpa [g] using hij
            exact hb.symm
    | cast a =>
        cases j using Fin.lastCases with
        | last =>
            exfalso
            apply hfv a
            simpa [g] using hij
        | cast b =>
            have hfab : f a = f b := by simpa [g] using hij
            have hab : a = b := by
              have := congrArg part hfab
              simpa [hpart a, hpart b] using this
            exact congrArg Fin.castSucc hab
  have hgmem : ∀ i : Fin (q + 1), g i ∈ S := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa [g] using hv
    | cast a =>
        simpa [g] using (Finset.mem_filter.mp (hfmem a)).1
  have htrans : ∀ i j : Fin (q + 1), i < j → arc (g i) (g j) := by
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases with
        | last => simp at hij
        | cast b =>
            exfalso
            simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hij
            omega
    | cast a =>
        cases j using Fin.lastCases with
        | last => simpa [g] using hin a
        | cast b =>
            have hne : a ≠ b := by
              intro h
              subst b
              exact (lt_irrefl _ hij)
            simpa [g] using hgood a b hne
  exact (hT g hginj hgmem) htrans

theorem exists_small_outPartNbr_of_missingCrossMass_lt {q : ℕ}
    (arc : V → V → Prop) (ν : V → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (S : Finset V) (part : V → Fin q) (v : V) (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (q + 1))
    {t : ℝ} (ht : 0 < t)
    (hmiss : missingCrossMass arc ν part < t ^ 2) :
    ∃ a : Fin q, (∑ x ∈ outPartNbr arc part S v a, ν x) < t := by
  classical
  have hsum := selectionBadMass_sum_le_missingCrossMass arc ν hν part
    (outPartNbr arc part S v) (fun a => outPartNbr_subset_cell arc part S v a)
  have hB : (∑ a : Fin q, ∑ b : Fin q,
      if a ≠ b then selectionBadMass arc ν (outPartNbr arc part S v) a b else 0)
        < t ^ 2 := lt_of_le_of_lt hsum hmiss
  by_contra hsmall
  apply not_all_large_outPartNbr arc ν hν S part v hv hloop hT ht _ hB
  intro a
  by_contra hlt
  exact hsmall ⟨a, lt_of_not_ge hlt⟩

theorem exists_small_inPartNbr_of_missingCrossMass_lt {q : ℕ}
    (arc : V → V → Prop) (ν : V → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (S : Finset V) (part : V → Fin q) (v : V) (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (q + 1))
    {t : ℝ} (ht : 0 < t)
    (hmiss : missingCrossMass arc ν part < t ^ 2) :
    ∃ a : Fin q, (∑ x ∈ inPartNbr arc part S v a, ν x) < t := by
  classical
  have hsum := selectionBadMass_sum_le_missingCrossMass arc ν hν part
    (inPartNbr arc part S v) (fun a => inPartNbr_subset_cell arc part S v a)
  have hB : (∑ a : Fin q, ∑ b : Fin q,
      if a ≠ b then selectionBadMass arc ν (inPartNbr arc part S v) a b else 0)
        < t ^ 2 := lt_of_le_of_lt hsum hmiss
  by_contra hsmall
  apply not_all_large_inPartNbr arc ν hν S part v hv hloop hT ht _ hB
  intro a
  by_contra hlt
  exact hsmall ⟨a, lt_of_not_ge hlt⟩

set_option maxHeartbeats 5000000 in
theorem not_all_large_mixedNbr {q : ℕ} (arc : V → V → Prop) (ν : V → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (S : Finset V) (part : V → Fin (q + 2)) (v : V) (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (q + 3))
    (U : Fin (q + 2) → Finset V) (hUS : ∀ a, U a ⊆ S)
    (hUsub : ∀ a, U a ⊆ partCell part a)
    (hUin : ∀ x ∈ U 0, arc x v)
    (hUout : ∀ x ∈ U 1, arc v x)
    (hUboth : ∀ a : Fin (q + 2), a ≠ 0 → a ≠ 1 →
      ∀ x ∈ U a, arc v x ∧ arc x v)
    {t : ℝ} (ht : 0 < t)
    (hbt : ∀ a : Fin (q + 2), t ≤ ∑ x ∈ U a, ν x)
    (hB : (∑ a : Fin (q + 2), ∑ b : Fin (q + 2),
        if a ≠ b then selectionBadMass arc ν U a b else 0) < t ^ 2) :
    False := by
  classical
  obtain ⟨f, hfmem, hgood⟩ :=
    exists_good_selection_of_badmass_lt arc ν hν U ht hbt hB
  have hpart : ∀ a : Fin (q + 2), part (f a) = a := by
    intro a
    exact (Finset.mem_filter.mp (hUsub a (hfmem a))).2
  have hfinj : Function.Injective f := by
    intro a b hab
    have h := congrArg part hab
    simpa [hpart a, hpart b] using h
  have hIn0 : arc (f 0) v := hUin (f 0) (hfmem 0)
  have hOut1 : arc v (f 1) := hUout (f 1) (hfmem 1)
  have hfv : ∀ a : Fin (q + 2), f a ≠ v := by
    intro a h
    by_cases ha0 : a = 0
    · subst a
      exact hloop v hv (by simpa [h] using hIn0)
    · by_cases ha1 : a = 1
      · subst a
        exact hloop v hv (by simpa [h] using hOut1)
      · have harc := (hUboth a ha0 ha1 (f a) (hfmem a)).1
        rw [h] at harc
        exact hloop v hv harc
  let g : Fin (q + 3) → V := Fin.insertNth (1 : Fin (q + 3)) v f
  have hg1 : g 1 = v := Fin.insertNth_apply_same _ _ _
  have hgsucc : ∀ a : Fin (q + 2),
      g ((1 : Fin (q + 3)).succAbove a) = f a :=
    fun a => Fin.insertNth_apply_succAbove _ _ _ a
  have hzero : (1 : Fin (q + 3)).succAbove (0 : Fin (q + 2)) = 0 := by
    have h := Fin.succAbove_of_castSucc_lt (1 : Fin (q + 3)) (0 : Fin (q + 2)) (by simp)
    simpa using h
  have hginj : Function.Injective g := by
    intro i j hij
    by_cases hi : i = 1
    · subst i
      by_cases hj : j = 1
      · exact hj.symm
      · exfalso
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hj
        have hfb : f b = v := by
          calc f b = g ((1 : Fin (q + 3)).succAbove b) := (hgsucc b).symm
            _ = g j := by rw [hb]
            _ = g 1 := hij.symm
            _ = v := hg1
        exact hfv b hfb
    · by_cases hj : j = 1
      · exfalso
        subst j
        obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi
        have hfa : f a = v := by
          calc f a = g ((1 : Fin (q + 3)).succAbove a) := (hgsucc a).symm
            _ = g i := by rw [ha]
            _ = g 1 := hij
            _ = v := hg1
        exact hfv a hfa
      · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hj
        have hfab : f a = f b := by
          calc f a = g ((1 : Fin (q + 3)).succAbove a) := (hgsucc a).symm
            _ = g i := by rw [ha]
            _ = g j := hij
            _ = g ((1 : Fin (q + 3)).succAbove b) := by rw [hb]
            _ = f b := hgsucc b
        have hab : a = b := hfinj hfab
        rw [← ha, ← hb, hab]
  have hgmem : ∀ i : Fin (q + 3), g i ∈ S := by
    intro i
    by_cases hi : i = 1
    · subst i
      simpa [hg1] using hv
    · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi
      rw [← ha, hgsucc a]
      exact hUS a (hfmem a)
  have htrans : ∀ i j : Fin (q + 3), i < j → arc (g i) (g j) := by
    intro i j hij
    by_cases hi : i = 1
    · subst i
      have hj1 : j ≠ 1 := by omega
      obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hj1
      have hb0 : b ≠ 0 := by
        intro hb0
        have hjb : j = 0 := by rw [← hb, hb0]; simp [hzero]
        have hlt : (1 : Fin (q + 3)).val < j.val :=
          (Fin.lt_def).mp hij
        rw [hjb] at hlt
        simpa using hlt
      by_cases hbeq : b = 1
      · have hbj : j = 2 := by
          rw [← hb, hbeq]
          have h2 : (1 : Fin (q + 3)).succAbove (1 : Fin (q + 2)) = 2 := by
            simp [Fin.succAbove]
          exact h2
        -- use hOut1
        have : g j = f 1 := by rw [← hb]; simpa [hbeq] using hgsucc (1 : Fin (q + 2))
        rw [hg1, this]
        exact hOut1
      · have hbj : g j = f b := by rw [← hb]; exact hgsucc b
        rw [hg1, hbj]
        exact (hUboth b hb0 hbeq (f b) (hfmem b)).1
    · by_cases hj : j = 1
      · have hi0 : i = 0 := by
          have hlt : i.val < j.val := (Fin.lt_def).mp hij
          rw [hj] at hlt
          have hlt' : i.val < 1 := by simpa using hlt
          exact Fin.ext (Nat.lt_one_iff.mp hlt')
        have hgi : g i = f 0 := by
          rw [hi0]
          rw [← hzero]
          exact hgsucc 0
        rw [hgi, hj, hg1]
        exact hIn0
      · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi
        obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq hj
        have hgi : g i = f a := by rw [← ha]; exact hgsucc a
        have hgj : g j = f b := by rw [← hb]; exact hgsucc b
        rw [hgi, hgj]
        apply hgood
        intro hab
        have hij_eq : i = j := by rw [← ha, ← hb, hab]
        rw [hij_eq] at hij
        exact (lt_irrefl _ hij)
  exact (hT g hginj hgmem) htrans

lemma exists_finEquiv_two {q : ℕ} (a0 a1 : Fin (q + 2)) (hne : a0 ≠ a1) :
    ∃ e : Fin (q + 2) ≃ Fin (q + 2), e 0 = a0 ∧ e 1 = a1 := by
  classical
  let σ : Fin (q + 2) ≃ Fin (q + 2) := Equiv.swap 0 a0
  have hσ0 : σ 0 = a0 := Equiv.swap_apply_left _ _
  let b : Fin (q + 2) := σ 1
  have hb_a0 : b ≠ a0 := by
    intro h
    have h1 : σ 1 = σ 0 := by rw [hσ0]; exact h
    have h10 : (1 : Fin (q + 2)) = 0 := (Equiv.injective σ) h1
    have hval := congrArg Fin.val h10
    simp at hval
  let τ : Fin (q + 2) ≃ Fin (q + 2) := Equiv.swap b a1
  have hτa0 : τ a0 = a0 := by
    apply Equiv.swap_apply_of_ne_of_ne
    · exact hb_a0.symm
    · exact hne
  have hτb : τ b = a1 := Equiv.swap_apply_left _ _
  refine ⟨σ.trans τ, ?_, ?_⟩
  · simp [Equiv.trans_apply, hσ0, hτa0]
  · simp [Equiv.trans_apply, b, hτb]

set_option maxHeartbeats 5000000 in
theorem not_all_large_mixedNbr_at {q : ℕ} (arc : V → V → Prop) (ν : V → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (S : Finset V) (part : V → Fin (q + 2)) (v : V) (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (q + 3))
    (U : Fin (q + 2) → Finset V) (hUS : ∀ a, U a ⊆ S)
    (hUsub : ∀ a, U a ⊆ partCell part a)
    {a0 a1 : Fin (q + 2)} (hne : a0 ≠ a1)
    (hUin : ∀ x ∈ U a0, arc x v)
    (hUout : ∀ x ∈ U a1, arc v x)
    (hUboth : ∀ a : Fin (q + 2), a ≠ a0 → a ≠ a1 →
      ∀ x ∈ U a, arc v x ∧ arc x v)
    {t : ℝ} (ht : 0 < t)
    (hbt : ∀ a : Fin (q + 2), t ≤ ∑ x ∈ U a, ν x)
    (hB : (∑ a : Fin (q + 2), ∑ b : Fin (q + 2),
        if a ≠ b then selectionBadMass arc ν U a b else 0) < t ^ 2) :
    False := by
  classical
  obtain ⟨e, he0, he1⟩ := exists_finEquiv_two a0 a1 hne
  let part' : V → Fin (q + 2) := fun x => e.symm (part x)
  let U' : Fin (q + 2) → Finset V := fun a => U (e a)
  have hUS' : ∀ a, U' a ⊆ S := fun a => hUS (e a)
  have hUsub' : ∀ a, U' a ⊆ partCell part' a := by
    intro a x hx
    have hxcell := hUsub (e a) hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    have hpx : part x = e a := (Finset.mem_filter.mp hxcell).2
    simp [part', hpx]
  have hUin' : ∀ x ∈ U' 0, arc x v := by
    intro x hx
    exact hUin x (by simpa [U', he0] using hx)
  have hUout' : ∀ x ∈ U' 1, arc v x := by
    intro x hx
    exact hUout x (by simpa [U', he1] using hx)
  have hUboth' : ∀ a : Fin (q + 2), a ≠ 0 → a ≠ 1 →
      ∀ x ∈ U' a, arc v x ∧ arc x v := by
    intro a ha0 ha1 x hx
    have hne0 : e a ≠ a0 := by
      intro h
      apply ha0
      exact e.injective (h.trans he0.symm)
    have hne1 : e a ≠ a1 := by
      intro h
      apply ha1
      exact e.injective (h.trans he1.symm)
    exact hUboth (e a) hne0 hne1 x hx
  have hbt' : ∀ a : Fin (q + 2), t ≤ ∑ x ∈ U' a, ν x :=
    fun a => hbt (e a)
  let F : Fin (q + 2) → Fin (q + 2) → ℝ := fun a b =>
    if a ≠ b then selectionBadMass arc ν U a b else 0
  have hB' : (∑ a : Fin (q + 2), ∑ b : Fin (q + 2),
      if a ≠ b then selectionBadMass arc ν U' a b else 0) < t ^ 2 := by
    have hEq : (∑ a : Fin (q + 2), ∑ b : Fin (q + 2),
        if a ≠ b then selectionBadMass arc ν U' a b else 0)
          = ∑ a : Fin (q + 2), ∑ b : Fin (q + 2), F a b := by
      have hstep : ∀ a b : Fin (q + 2),
          (if a ≠ b then selectionBadMass arc ν U' a b else 0)
            = F (e a) (e b) := by
        intro a b
        dsimp [F, U']
        by_cases h : a = b
        · subst b
          simp
        · have hne : e a ≠ e b := fun hh => h (e.injective hh)
          simpa [selectionBadMass, h, hne]
      have h1 : (∑ a : Fin (q + 2), ∑ b : Fin (q + 2), F (e a) (e b))
          = ∑ a : Fin (q + 2), ∑ b : Fin (q + 2), F a (e b) := by
        apply Fintype.sum_equiv e
          (fun a => ∑ b : Fin (q + 2), F (e a) (e b))
          (fun a => ∑ b : Fin (q + 2), F a (e b))
        intro a
        rfl
      have h2 : (∑ a : Fin (q + 2), ∑ b : Fin (q + 2), F a (e b))
          = ∑ a : Fin (q + 2), ∑ b : Fin (q + 2), F a b := by
        apply Finset.sum_congr rfl
        intro a _
        exact Fintype.sum_equiv e
          (fun b : Fin (q + 2) => F a (e b))
          (fun b : Fin (q + 2) => F a b) (fun b => rfl)
      calc
        (∑ a : Fin (q + 2), ∑ b : Fin (q + 2),
            if a ≠ b then selectionBadMass arc ν U' a b else 0)
            = ∑ a : Fin (q + 2), ∑ b : Fin (q + 2), F (e a) (e b) := by
              apply Finset.sum_congr rfl
              intro a _
              apply Finset.sum_congr rfl
              intro b _
              exact hstep a b
        _ = ∑ a : Fin (q + 2), ∑ b : Fin (q + 2), F a b := h1.trans h2
    rw [hEq]
    exact hB
  exact not_all_large_mixedNbr arc ν hν S part' v hv hloop hT U' hUS'
    hUsub' hUin' hUout' hUboth' ht hbt' hB'

theorem not_all_large_mixedNbr_at_of_missingCrossMass_lt {q : ℕ}
    (arc : V → V → Prop) (ν : V → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (S : Finset V) (part : V → Fin (q + 2)) (v : V) (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (q + 3))
    (U : Fin (q + 2) → Finset V) (hUS : ∀ a, U a ⊆ S)
    (hUsub : ∀ a, U a ⊆ partCell part a)
    {a0 a1 : Fin (q + 2)} (hne : a0 ≠ a1)
    (hUin : ∀ x ∈ U a0, arc x v)
    (hUout : ∀ x ∈ U a1, arc v x)
    (hUboth : ∀ a : Fin (q + 2), a ≠ a0 → a ≠ a1 →
      ∀ x ∈ U a, arc v x ∧ arc x v)
    {t : ℝ} (ht : 0 < t)
    (hbt : ∀ a : Fin (q + 2), t ≤ ∑ x ∈ U a, ν x)
    (hmiss : missingCrossMass arc ν part < t ^ 2) :
    False := by
  have hsum := selectionBadMass_sum_le_missingCrossMass arc ν hν part U hUsub
  exact not_all_large_mixedNbr_at arc ν hν S part v hv hloop hT U hUS hUsub hne
    hUin hUout hUboth ht hbt (lt_of_le_of_lt hsum hmiss)

set_option maxHeartbeats 4000000 in
theorem exists_partition_with_small_partNbr {r : ℕ} (hr : 1 ≤ r)
    (arc : V → V → Prop) (ν : V → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (S : Finset V) (hsupp : ∀ x ∉ S, ν x = 0)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (r + 1))
    (hw : (∑ x ∈ S, ν x) = 1) {δ t : ℝ} (ht : 0 < t)
    (hδ : 1 - (1 : ℝ) / (r : ℝ) - δ ≤ arcMass arc ν)
    (h2δ : 2 * δ < t ^ 2) :
    ∃ p : V → Fin r,
      partInternalMass arc ν p ≤ δ ∧
      missingCrossMass arc ν p ≤ 2 * δ ∧
      (∀ v ∈ S, ∃ a : Fin r,
        (∑ x ∈ bidirNbr arc p S v a, ν x) < t) ∧
      (∀ v ∈ S, ∃ a : Fin r,
        (∑ x ∈ outPartNbr arc p S v a, ν x) < t) ∧
      (∀ v ∈ S, ∃ a : Fin r,
        (∑ x ∈ inPartNbr arc p S v a, ν x) < t) := by
  classical
  have hwV : (∑ x : V, ν x) = 1 := by
    rw [← hw]
    symm
    apply Finset.sum_subset (Finset.subset_univ S)
    intro x _ hx
    simp [hsupp x hx]
  obtain ⟨p, hp0⟩ := weighted_partition_bound r hr arc ν hν S hsupp hloop hT
  have hF : arcMass arc ν + partInternalMass arc ν p
      ≤ 1 - (1 : ℝ) / (Fintype.card (Fin r) : ℝ) := by
    simpa [hw, Fintype.card_fin] using hp0
  have hI : partInternalMass arc ν p ≤ δ := by
    rw [hw] at hp0
    norm_num at hp0
    rw [one_div] at hδ
    linarith
  have hmiss := missingCrossMass_le_internalMass_add_deficit (κ := Fin r)
    (by simpa using hr) arc ν p hwV hF
  rw [Fintype.card_fin, one_div] at hmiss
  rw [one_div] at hδ
  have hStep : 1 - (r : ℝ)⁻¹ - arcMass arc ν ≤ δ := by linarith
  have hmiss2 : missingCrossMass arc ν p ≤ 2 * δ := by
    calc
      missingCrossMass arc ν p
          ≤ partInternalMass arc ν p + (1 - (r : ℝ)⁻¹ - arcMass arc ν) := hmiss
      _ ≤ δ + δ := add_le_add hI hStep
      _ = 2 * δ := by ring
  have hmisslt : missingCrossMass arc ν p < t ^ 2 := lt_of_le_of_lt hmiss2 h2δ
  refine ⟨p, hI, hmiss2, ?_, ?_, ?_⟩
  · intro v hv
    exact exists_small_bidirNbr_of_missingCrossMass_lt arc ν hν S p v hv
      hloop hT ht hmisslt
  · intro v hv
    exact exists_small_outPartNbr_of_missingCrossMass_lt arc ν hν S p v hv
      hloop hT ht hmisslt
  · intro v hv
    exact exists_small_inPartNbr_of_missingCrossMass_lt arc ν hν S p v hv
      hloop hT ht hmisslt

noncomputable def commonBidir {q : ℕ} (arc : V → V → Prop) (part : V → Fin q)
    (S : Finset V) (x y : V) (b : Fin q) : Finset V := by
  classical
  exact S.filter (fun z => part z = b ∧ arc x z ∧ arc z x ∧ arc y z ∧ arc z y)

lemma commonBidir_subset {q : ℕ} (arc : V → V → Prop) (part : V → Fin q)
    (S : Finset V) (x y : V) (b : Fin q) :
    commonBidir arc part S x y b ⊆ S := by
  intro z hz
  exact (Finset.mem_filter.mp hz).1

lemma commonBidir_subset_cell {q : ℕ} (arc : V → V → Prop) (part : V → Fin q)
    (S : Finset V) (x y : V) (b : Fin q) :
    commonBidir arc part S x y b ⊆ partCell part b := by
  intro z hz
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩
  exact (Finset.mem_filter.mp hz).2.1

lemma sum_comp_le_sum_of_injective {A B : Type*} [Fintype A] [Fintype B]
    (s : A → B) (hs : Function.Injective s) (G : B → B → ℝ)
    (hG : ∀ a b, 0 ≤ G a b) :
    (∑ x : A, ∑ y : A, G (s x) (s y)) ≤ ∑ a : B, ∑ b : B, G a b := by
  classical
  have hinner : ∀ x : A, (∑ y : A, G (s x) (s y)) ≤ ∑ b : B, G (s x) b := by
    intro x
    calc
      (∑ y : A, G (s x) (s y))
          = ∑ b ∈ (Finset.univ.image s), G (s x) b := by
            rw [Finset.sum_image]
            intro y _ z _ h
            exact hs h
      _ ≤ ∑ b : B, G (s x) b :=
            Finset.sum_le_sum_of_subset_of_nonneg (by simp) (by intro b _ _; exact hG _ b)
  calc
    (∑ x : A, ∑ y : A, G (s x) (s y))
        ≤ ∑ x : A, ∑ b : B, G (s x) b :=
          Finset.sum_le_sum (fun x _ => hinner x)
    _ = ∑ b ∈ (Finset.univ.image s), ∑ c : B, G b c := by
          rw [Finset.sum_image]
          intro x _ y _ h
          exact hs h
    _ ≤ ∑ b : B, ∑ c : B, G b c :=
          Finset.sum_le_sum_of_subset_of_nonneg (by simp)
            (by intro b _ _; exact Finset.sum_nonneg (fun c _ => hG b c))

theorem commonBidir_selectionBadMass_lt {r : ℕ} (arc : V → V → Prop) (ν : V → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (S : Finset V) (part : V → Fin (r + 1)) (x y : V)
    (a : Fin (r + 1)) {t : ℝ}
    (hmiss : missingCrossMass arc ν part < t ^ 2) :
    (∑ i : Fin r, ∑ j : Fin r,
        if i ≠ j then
          selectionBadMass arc ν
            (fun i : Fin r => commonBidir arc part S x y (a.succAbove i)) i j
        else 0) < t ^ 2 := by
  classical
  let Vb : Fin (r + 1) → Finset V := fun b => commonBidir arc part S x y b
  let U : Fin r → Finset V := fun i => Vb (a.succAbove i)
  have hsumV := selectionBadMass_sum_le_missingCrossMass arc ν hν part Vb
    (fun b => commonBidir_subset_cell arc part S x y b)
  let G : Fin (r + 1) → Fin (r + 1) → ℝ := fun b c =>
    if b ≠ c then selectionBadMass arc ν Vb b c else 0
  have hG : ∀ b c, 0 ≤ G b c := by
    intro b c
    dsimp [G]
    by_cases h : b = c
    · simp [h]
    · simp [h, selectionBadMass_nonneg arc ν Vb hν b c]
  have hcomp := sum_comp_le_sum_of_injective (Fin.succAbove a)
    (Fin.succAbove_right_injective) G hG
  have hleft : (∑ i : Fin r, ∑ j : Fin r,
      if i ≠ j then selectionBadMass arc ν U i j else 0)
      = ∑ i : Fin r, ∑ j : Fin r, G (a.succAbove i) (a.succAbove j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : i = j
    · subst j; simp [G]
    · have hne : a.succAbove i ≠ a.succAbove j :=
        fun hh => h (Fin.succAbove_right_injective hh)
      simp [G, U, Vb, selectionBadMass, h, hne]
  calc
    (∑ i : Fin r, ∑ j : Fin r,
        if i ≠ j then selectionBadMass arc ν
          (fun i : Fin r => commonBidir arc part S x y (a.succAbove i)) i j
        else 0)
        = ∑ i : Fin r, ∑ j : Fin r,
            if i ≠ j then selectionBadMass arc ν U i j else 0 := rfl
    _ = ∑ i : Fin r, ∑ j : Fin r, G (a.succAbove i) (a.succAbove j) := hleft
    _ ≤ ∑ b : Fin (r + 1), ∑ c : Fin (r + 1), G b c := hcomp
    _ = (∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
          if b ≠ c then selectionBadMass arc ν Vb b c else 0) := rfl
    _ ≤ missingCrossMass arc ν part := hsumV
    _ < t ^ 2 := hmiss

set_option maxHeartbeats 6000000 in
theorem not_arc_same_part_of_commonBidir {r : ℕ} (arc : V → V → Prop) (ν : V → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (S : Finset V) (part : V → Fin (r + 1))
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (r + 2))
    {t : ℝ} (ht : 0 < t) (hmiss : missingCrossMass arc ν part < t ^ 2)
    {a : Fin (r + 1)} {x y : V} (hxS : x ∈ S) (hyS : y ∈ S)
    (hxy : arc x y)
    (hcommon : ∀ i : Fin r,
      t ≤ ∑ z ∈ commonBidir arc part S x y (a.succAbove i), ν z) :
    False := by
  classical
  let U : Fin r → Finset V := fun i => commonBidir arc part S x y (a.succAbove i)
  have hB := commonBidir_selectionBadMass_lt arc ν hν S part x y a hmiss
  obtain ⟨f, hfmem, hgood⟩ :=
    exists_good_selection_of_badmass_lt arc ν hν U ht hcommon hB
  have hpart : ∀ i : Fin r, part (f i) = a.succAbove i := by
    intro i
    exact (Finset.mem_filter.mp (hfmem i)).2.1
  have hxz : ∀ i : Fin r, arc x (f i) := by
    intro i
    exact (Finset.mem_filter.mp (hfmem i)).2.2.1
  have hzx : ∀ i : Fin r, arc (f i) x := by
    intro i
    exact (Finset.mem_filter.mp (hfmem i)).2.2.2.1
  have hyz : ∀ i : Fin r, arc y (f i) := by
    intro i
    exact (Finset.mem_filter.mp (hfmem i)).2.2.2.2.1
  have hzy : ∀ i : Fin r, arc (f i) y := by
    intro i
    exact (Finset.mem_filter.mp (hfmem i)).2.2.2.2.2
  have hfS : ∀ i : Fin r, f i ∈ S := by
    intro i
    exact commonBidir_subset arc part S x y (a.succAbove i) (hfmem i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hp := congrArg part hij
    have hsucc : a.succAbove i = a.succAbove j := by simpa [hpart i, hpart j] using hp
    exact Fin.succAbove_right_injective hsucc
  have hfvx : ∀ i : Fin r, f i ≠ x := by
    intro i h
    exact hloop x hxS (by simpa [h] using hxz i)
  have hfvy : ∀ i : Fin r, f i ≠ y := by
    intro i h
    exact hloop y hyS (by simpa [h] using hyz i)
  have hxyne : x ≠ y := by
    intro h
    exact hloop x hxS (by simpa [h] using hxy)
  let g1 : Fin (r + 1) → V := Fin.snoc f x
  let g : Fin (r + 2) → V := Fin.snoc g1 y
  have hg1cast : ∀ i : Fin r, g1 i.castSucc = f i := by intro i; simp [g1]
  have hg1last : g1 (Fin.last r) = x := by simp [g1]
  have hgcast : ∀ i : Fin (r + 1), g i.castSucc = g1 i := by intro i; simp [g]
  have hglast : g (Fin.last (r + 1)) = y := by simp [g]
  have hg1inj : Function.Injective g1 := by
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases with
        | last => rfl
        | cast b =>
            exfalso
            have hb : x = f b := by simpa [g1] using hij
            exact hfvx b hb.symm
    | cast a =>
        cases j using Fin.lastCases with
        | last =>
            exfalso
            have hb : f a = x := by simpa [g1] using hij
            exact hfvx a hb
        | cast b =>
            have hfab : f a = f b := by simpa [g1] using hij
            exact congrArg Fin.castSucc (hf_inj hfab)
  have hginj : Function.Injective g := by
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases with
        | last => rfl
        | cast b =>
            exfalso
            have hb : y = g1 b := by simpa [g] using hij
            have hb' : g1 b = y := hb.symm
            cases b using Fin.lastCases with
            | last =>
                rw [hg1last] at hb'
                exact hxyne hb'
            | cast c =>
                rw [hg1cast c] at hb'
                exact hfvy c hb'
    | cast a =>
        cases j using Fin.lastCases with
        | last =>
            exfalso
            have hb : g1 a = y := by simpa [g] using hij
            cases a using Fin.lastCases with
            | last =>
                rw [hg1last] at hb
                exact hxyne hb
            | cast c =>
                rw [hg1cast c] at hb
                exact hfvy c hb
        | cast b =>
            have hgab : g1 a = g1 b := by simpa [g] using hij
            exact congrArg Fin.castSucc (hg1inj hgab)
  have hgmem : ∀ i : Fin (r + 2), g i ∈ S := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa [hglast] using hyS
    | cast a =>
        rw [hgcast a]
        cases a using Fin.lastCases with
        | last => simpa [hg1last] using hxS
        | cast c => rw [hg1cast c]; exact hfS c
  have htrans1 : ∀ i j : Fin (r + 1), i < j → arc (g1 i) (g1 j) := by
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases with
        | last => simp at hij
        | cast b =>
            exfalso
            simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hij
            omega
    | cast a =>
        cases j using Fin.lastCases with
        | last => simpa [g1] using hzx a
        | cast b =>
            have hne : a ≠ b := by
              intro h
              subst b
              exact (lt_irrefl _ hij)
            simpa [g1] using hgood a b hne
  have htrans : ∀ i j : Fin (r + 2), i < j → arc (g i) (g j) := by
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases with
        | last => simp at hij
        | cast b =>
            exfalso
            simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hij
            omega
    | cast a =>
        cases j using Fin.lastCases with
        | last =>
            rw [hgcast a, hglast]
            cases a using Fin.lastCases with
            | last =>
                rw [hg1last]
                exact hxy
            | cast c =>
                rw [hg1cast c]
                exact hzy c
        | cast b =>
            have hij' : a < b := by simpa using hij
            simpa [hgcast a, hgcast b] using htrans1 a b hij'
  exact (hT g hginj hgmem) htrans

def PartIsArcFreeOn {κ : Type*} (arc : V → V → Prop) (S : Finset V)
    (p : V → κ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, p x = p y → ¬ arc x y

theorem arcFree_of_commonBidir {r : ℕ} (arc : V → V → Prop) (ν : V → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (S : Finset V) (part : V → Fin (r + 1))
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (r + 2))
    {t : ℝ} (ht : 0 < t) (hmiss : missingCrossMass arc ν part < t ^ 2)
    (hcommon : ∀ x ∈ S, ∀ y ∈ S, part x = part y → arc x y →
      ∀ i : Fin r,
        t ≤ ∑ z ∈ commonBidir arc part S x y ((part x).succAbove i), ν z) :
    PartIsArcFreeOn arc S part := by
  intro x hx y hy hxy harc
  exact not_arc_same_part_of_commonBidir arc ν hν S part hloop hT ht hmiss
    hx hy harc (hcommon x hx y hy hxy harc)

theorem not_arc_same_rpart_of_commonBidir {r : ℕ} (arc : V → V → Prop) (ν : V → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (S : Finset V)
    (part rpart : V → Fin (r + 1))
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (r + 2))
    {t : ℝ} (ht : 0 < t) (hmiss : missingCrossMass arc ν part < t ^ 2)
    {a : Fin (r + 1)} {x y : V} (hxS : x ∈ S) (hyS : y ∈ S)
    (hpx : rpart x = a) (hpy : rpart y = a) (hxy : arc x y)
    (hcommon : ∀ i : Fin r,
      t ≤ ∑ z ∈ commonBidir arc part S x y (a.succAbove i), ν z) :
    False :=
  not_arc_same_part_of_commonBidir arc ν hν S part hloop hT ht hmiss hxS hyS hxy hcommon

theorem arcFree_of_commonBidir_rpart {r : ℕ} (arc : V → V → Prop) (ν : V → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (S : Finset V)
    (part rpart : V → Fin (r + 1))
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (r + 2))
    {t : ℝ} (ht : 0 < t) (hmiss : missingCrossMass arc ν part < t ^ 2)
    (hcommon : ∀ x ∈ S, ∀ y ∈ S, rpart x = rpart y → arc x y →
      ∀ i : Fin r,
        t ≤ ∑ z ∈ commonBidir arc part S x y ((rpart x).succAbove i), ν z) :
    PartIsArcFreeOn arc S rpart := by
  intro x hx y hy hxy harc
  exact not_arc_same_rpart_of_commonBidir arc ν hν S part rpart hloop hT ht hmiss
    hx hy rfl hxy.symm harc (hcommon x hx y hy hxy harc)

theorem exceptional_parts_eq_of_lower_bounds {r : ℕ}
    (arc : V → V → Prop) (ν : V → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (S : Finset V) (part : V → Fin (r + 2)) (v : V) (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (r + 3))
    {t : ℝ} (ht : 0 < t) (hmiss : missingCrossMass arc ν part < t ^ 2)
    {a0 a1 : Fin (r + 2)}
    (hout0 : (∑ x ∈ outPartNbr arc part S v a0, ν x) < t)
    (hin0 : t ≤ (∑ x ∈ inPartNbr arc part S v a0, ν x))
    (hin1 : (∑ x ∈ inPartNbr arc part S v a1, ν x) < t)
    (hout1 : t ≤ (∑ x ∈ outPartNbr arc part S v a1, ν x))
    (hboth : ∀ b : Fin (r + 2), b ≠ a0 → b ≠ a1 →
      t ≤ (∑ x ∈ bidirNbr arc part S v b, ν x))
    (hne : a0 ≠ a1) : False := by
  classical
  let U : Fin (r + 2) → Finset V := fun b =>
    if b = a0 then inPartNbr arc part S v b
    else if b = a1 then outPartNbr arc part S v b
    else bidirNbr arc part S v b
  have hU0eq : U a0 = inPartNbr arc part S v a0 := by simp [U]
  have hU1eq : U a1 = outPartNbr arc part S v a1 := by
    have h10 : a1 ≠ a0 := fun h => hne h.symm
    simp [U, h10]
  have hUsub0 : inPartNbr arc part S v a0 ⊆ partCell part a0 :=
    inPartNbr_subset_cell arc part S v a0
  have hUsub1 : outPartNbr arc part S v a1 ⊆ partCell part a1 :=
    outPartNbr_subset_cell arc part S v a1
  have hbidcell : ∀ b : Fin (r + 2), bidirNbr arc part S v b ⊆ partCell part b := by
    intro b x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩
    exact (Finset.mem_filter.mp hx).2.1
  have hUS : ∀ b, U b ⊆ S := by
    intro b
    by_cases h0 : b = a0
    · subst b
      rw [hU0eq]
      intro x hx
      exact (Finset.mem_filter.mp hx).1
    · by_cases h1 : b = a1
      · subst b
        rw [hU1eq]
        intro x hx
        exact (Finset.mem_filter.mp hx).1
      · have hUb : U b = bidirNbr arc part S v b := by simp [U, h0, h1]
        rw [hUb]
        exact bidirNbr_subset arc part S v b
  have hUsub : ∀ b, U b ⊆ partCell part b := by
    intro b
    by_cases h0 : b = a0
    · subst b
      rw [hU0eq]
      exact hUsub0
    · by_cases h1 : b = a1
      · subst b
        rw [hU1eq]
        exact hUsub1
      · have hUb : U b = bidirNbr arc part S v b := by simp [U, h0, h1]
        rw [hUb]
        exact hbidcell b
  have hUin : ∀ x ∈ U a0, arc x v := by
    intro x hx
    rw [hU0eq] at hx
    exact (Finset.mem_filter.mp hx).2.2
  have hUout : ∀ x ∈ U a1, arc v x := by
    intro x hx
    rw [hU1eq] at hx
    exact (Finset.mem_filter.mp hx).2.2
  have hUboth : ∀ b : Fin (r + 2), b ≠ a0 → b ≠ a1 →
      ∀ x ∈ U b, arc v x ∧ arc x v := by
    intro b hb0 hb1 x hx
    have hx' : x ∈ bidirNbr arc part S v b := by simpa [U, hb0, hb1] using hx
    exact ⟨(Finset.mem_filter.mp hx').2.2.1, (Finset.mem_filter.mp hx').2.2.2⟩
  have hbt : ∀ b : Fin (r + 2), t ≤ ∑ x ∈ U b, ν x := by
    intro b
    by_cases h0 : b = a0
    · subst b
      rw [hU0eq]
      exact hin0
    · by_cases h1 : b = a1
      · subst b
        rw [hU1eq]
        exact hout1
      · have hUeq : U b = bidirNbr arc part S v b := by simp [U, h0, h1]
        rw [hUeq]
        exact hboth b h0 h1
  exact not_all_large_mixedNbr_at_of_missingCrossMass_lt arc ν hν S part v hv
    hloop hT U hUS hUsub hne hUin hUout hUboth ht hbt hmiss

set_option maxHeartbeats 4000000 in
theorem not_all_large_outSet {r : ℕ} (arc : V → V → Prop) (ν : V → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (S : Finset V) (part : V → Fin (r + 1)) (v : V) (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (r + 2))
    (U : Fin (r + 1) → Finset V)
    (hUS : ∀ a, U a ⊆ S) (hUsub : ∀ a, U a ⊆ partCell part a)
    (hUout : ∀ a, ∀ x ∈ U a, arc v x)
    {t : ℝ} (ht : 0 < t)
    (hbt : ∀ a : Fin (r + 1), t ≤ ∑ x ∈ U a, ν x)
    (hB : (∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        if a ≠ b then selectionBadMass arc ν U a b else 0) < t ^ 2) :
    False := by
  classical
  obtain ⟨f, hfmem, hgood⟩ :=
    exists_good_selection_of_badmass_lt arc ν hν U ht hbt hB
  have hpart : ∀ a : Fin (r + 1), part (f a) = a := by
    intro a
    have hcell : f a ∈ Finset.univ.filter (fun x => part x = a) := by
      simpa [partCell] using hUsub a (hfmem a)
    exact (Finset.mem_filter.mp hcell).2
  have hfin : ∀ a : Fin (r + 1), f a ≠ v := by
    intro a h
    have hv' : v ∈ S := hv
    exact hloop v hv (by simpa [h] using hUout a (f a) (hfmem a))
  let g : Fin (r + 2) → V := Fin.cons v f
  have hginj : Function.Injective g := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ b =>
            exfalso
            apply hfin b
            have hb : v = f b := by simpa [g] using hij
            exact hb.symm
    | succ a =>
        cases j using Fin.cases with
        | zero =>
            exfalso
            apply hfin a
            simpa [g] using hij
        | succ b =>
            have hfab : f a = f b := by simpa [g] using hij
            have hab : a = b := by
              have := congrArg part hfab
              simpa [hpart a, hpart b] using this
            exact congrArg Fin.succ hab
  have hgmem : ∀ i : Fin (r + 2), g i ∈ S := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [g] using hv
    | succ a => simpa [g] using hUS a (hfmem a)
  have htrans : ∀ i j : Fin (r + 2), i < j → arc (g i) (g j) := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ b => simpa [g] using hUout b (f b) (hfmem b)
    | succ a =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ b =>
            have hne : a ≠ b := by
              intro h
              subst b
              exact (lt_irrefl _ hij)
            simpa [g] using hgood a b hne
  exact (hT g hginj hgmem) htrans

set_option maxHeartbeats 4000000 in
theorem not_all_large_outSet_q {q : ℕ} (hq : 0 < q) (arc : V → V → Prop) (ν : V → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (S : Finset V) (part : V → Fin q) (v : V) (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (q + 1))
    (U : Fin q → Finset V) (hUS : ∀ a, U a ⊆ S) (hUsub : ∀ a, U a ⊆ partCell part a)
    (hUout : ∀ a, ∀ x ∈ U a, arc v x) {t : ℝ} (ht : 0 < t)
    (hbt : ∀ a : Fin q, t ≤ ∑ x ∈ U a, ν x)
    (hB : (∑ a : Fin q, ∑ b : Fin q,
        if a ≠ b then selectionBadMass arc ν U a b else 0) < t ^ 2) :
    False := by
  classical
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
  exact not_all_large_outSet arc ν hν S part v hv hloop hT U hUS hUsub hUout ht hbt hB

set_option maxHeartbeats 4000000 in
theorem not_all_large_inSet {q : ℕ} (arc : V → V → Prop) (ν : V → ℝ)
    (hν : ∀ x, 0 ≤ ν x) (S : Finset V) (part : V → Fin q) (v : V) (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (q + 1))
    (U : Fin q → Finset V) (hUS : ∀ a, U a ⊆ S) (hUsub : ∀ a, U a ⊆ partCell part a)
    (hUin : ∀ a, ∀ x ∈ U a, arc x v) {t : ℝ} (ht : 0 < t)
    (hbt : ∀ a : Fin q, t ≤ ∑ x ∈ U a, ν x)
    (hB : (∑ a : Fin q, ∑ b : Fin q,
        if a ≠ b then selectionBadMass arc ν U a b else 0) < t ^ 2) :
    False := by
  classical
  obtain ⟨f, hfmem, hgood⟩ :=
    exists_good_selection_of_badmass_lt arc ν hν U ht hbt hB
  have hpart : ∀ a : Fin q, part (f a) = a := by
    intro a
    have hcell : f a ∈ Finset.univ.filter (fun x => part x = a) := by
      simpa [partCell] using hUsub a (hfmem a)
    exact (Finset.mem_filter.mp hcell).2
  have hin : ∀ a : Fin q, arc (f a) v := by
    intro a
    exact hUin a (f a) (hfmem a)
  have hfv : ∀ a : Fin q, f a ≠ v := by
    intro a h
    have hvv : arc v v := by simpa [h] using hin a
    exact hloop v hv hvv
  let g : Fin (q + 1) → V := Fin.snoc f v
  have hginj : Function.Injective g := by
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases with
        | last => rfl
        | cast b =>
            exfalso
            apply hfv b
            have hb : v = f b := by simpa [g] using hij
            exact hb.symm
    | cast a =>
        cases j using Fin.lastCases with
        | last =>
            exfalso
            apply hfv a
            simpa [g] using hij
        | cast b =>
            have hfab : f a = f b := by simpa [g] using hij
            have hab : a = b := by
              have := congrArg part hfab
              simpa [hpart a, hpart b] using this
            exact congrArg Fin.castSucc hab
  have hgmem : ∀ i : Fin (q + 1), g i ∈ S := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa [g] using hv
    | cast a => simpa [g] using hUS a (hfmem a)
  have htrans : ∀ i j : Fin (q + 1), i < j → arc (g i) (g j) := by
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases with
        | last => simp at hij
        | cast b =>
            exfalso
            simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hij
            omega
    | cast a =>
        cases j using Fin.lastCases with
        | last => simpa [g] using hin a
        | cast b =>
            have hne : a ≠ b := by
              intro h
              subst b
              exact (lt_irrefl _ hij)
            simpa [g] using hgood a b hne
  exact (hT g hginj hgmem) htrans

set_option maxHeartbeats 4000000 in
theorem exceptional_parts_eq_of_lower_bounds_q {q : ℕ} (hq : 0 < q)
    (arc : V → V → Prop) (ν : V → ℝ) (hν : ∀ x, 0 ≤ ν x)
    (S : Finset V) (part : V → Fin q) (v : V) (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) (hT : TFreeOn arc S (q + 1))
    {t : ℝ} (ht : 0 < t) (hmiss : missingCrossMass arc ν part < t ^ 2)
    {a0 a1 : Fin q}
    (hout0 : (∑ x ∈ outPartNbr arc part S v a0, ν x) < t)
    (hin0 : t ≤ (∑ x ∈ inPartNbr arc part S v a0, ν x))
    (hin1 : (∑ x ∈ inPartNbr arc part S v a1, ν x) < t)
    (hout1 : t ≤ (∑ x ∈ outPartNbr arc part S v a1, ν x))
    (hboth : ∀ b : Fin q, b ≠ a0 → b ≠ a1 →
      t ≤ (∑ x ∈ bidirNbr arc part S v b, ν x))
    (hne : a0 ≠ a1) : False := by
  classical
  obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hq)
  cases q' with
  | zero =>
      exact absurd (Subsingleton.elim a0 a1) hne
  | succ q'' =>
      exact exceptional_parts_eq_of_lower_bounds (r := q'') arc ν hν S part v hv
        hloop hT ht hmiss hout0 hin0 hin1 hout1 hboth hne

end UniformTuran
