import MathPaper.UniformTuran.Palette
import MathPaper.UniformTuran.Defects

/-!
# Weighted digraphs and the Furedi-type partition inequality

This file begins Section 5 of the paper.  We work with a loopless
vertex-weighted digraph (`arc` and weight `ν`).  `TFreeOn arc S r`
says that the sub-digraph induced on `S` contains no transitive tournament
on `r` vertices.
-/

namespace UniformTuran

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

/-- Weighted arc mass of a digraph: `∑_{x,y: arc x y} ν x · ν y`. -/
noncomputable def arcMass (arc : V → V → Prop) (ν : V → ℝ) : ℝ := by
  classical
  exact ∑ x : V, ∑ y : V, if arc x y then ν x * ν y else 0

/-- Weighted out-degree. -/
noncomputable def weightedOutDeg (arc : V → V → Prop) (ν : V → ℝ) (x : V) : ℝ := by
  classical
  exact ∑ y : V, if arc x y then ν y else 0

/-- Weighted in-degree. -/
noncomputable def weightedInDeg (arc : V → V → Prop) (ν : V → ℝ) (x : V) : ℝ := by
  classical
  exact ∑ y : V, if arc y x then ν y else 0

/-- Internal arc mass of a partition `p : V → κ` (arcs whose endpoints get
the same part). -/
noncomputable def partInternalMass {κ : Type*} [Fintype κ] [DecidableEq κ]
    (arc : V → V → Prop) (ν : V → ℝ) (p : V → κ) : ℝ := by
  classical
  exact ∑ x : V, ∑ y : V, if arc x y ∧ p x = p y then ν x * ν y else 0

/-- `TFreeOn arc S r`: no transitive tournament `T_r` entirely inside `S`. -/
def TFreeOn (arc : V → V → Prop) (S : Finset V) (r : ℕ) : Prop :=
  ∀ f : Fin r → V, Function.Injective f → (∀ i, f i ∈ S) →
    ¬ (∀ i j : Fin r, i < j → arc (f i) (f j))

lemma arcMass_eq_sum_mul_outDeg (arc : V → V → Prop) (ν : V → ℝ) :
    arcMass arc ν = ∑ x : V, ν x * weightedOutDeg arc ν x := by
  classical
  unfold arcMass weightedOutDeg
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : arc x y <;> simp [h]

lemma arcMass_eq_sum_mul_inDeg (arc : V → V → Prop) (ν : V → ℝ) :
    arcMass arc ν = ∑ x : V, ν x * weightedInDeg arc ν x := by
  classical
  unfold arcMass weightedInDeg
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : arc y x <;> simp [h, mul_comm]

lemma arcMass_nonneg {arc : V → V → Prop} {ν : V → ℝ} (hν : ∀ x, 0 ≤ ν x) :
    0 ≤ arcMass arc ν := by
  classical
  unfold arcMass
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  by_cases h : arc x y <;> simp [h, mul_nonneg (hν x) (hν y)]

lemma arcMass_eq_zero_of_TFreeOn_two {arc : V → V → Prop} {S : Finset V} {ν : V → ℝ}
    (hloop : ∀ x ∈ S, ¬ arc x x) (htf : TFreeOn arc S 2)
    (hsupp : ∀ x ∉ S, ν x = 0) :
    arcMass arc ν = 0 := by
  classical
  unfold arcMass
  apply Finset.sum_eq_zero
  intro x _
  apply Finset.sum_eq_zero
  intro y _
  by_cases hxy : arc x y
  · by_cases hxS : x ∈ S
    · by_cases hyS : y ∈ S
      · exfalso
        have hne : x ≠ y := by
          intro h
          subst y
          exact hloop x hxS hxy
        let f : Fin 2 → V := fun i => if i = 0 then x else y
        have hinj : Function.Injective f := by
          intro i j hij
          fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
          · exact absurd hij hne
          · exact absurd hij.symm hne
        have hmem : ∀ i, f i ∈ S := by
          intro i
          fin_cases i <;> simp [f, hxS, hyS]
        have hnot := htf f hinj hmem
        apply hnot
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
        exact hxy
      · simp [hxy, hsupp y hyS]
    · simp [hxy, hsupp x hxS]
  · simp [hxy]

lemma TFreeOn.outNbr {r : ℕ} {arc : V → V → Prop} {S : Finset V}
    (htf : TFreeOn arc S (r + 1)) {v : V} (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) :
    TFreeOn arc (S.filter (fun y => arc v y)) r := by
  classical
  intro f hfinj hfmem htrans
  let g : Fin (r + 1) → V := Fin.cons v f
  have hg0 : g 0 = v := by simp [g]
  have hgs : ∀ i : Fin r, g i.succ = f i := by intro i; simp [g]
  have hfv : ∀ i : Fin r, f i ≠ v := by
    intro i h
    have hfi := (Finset.mem_filter.mp (hfmem i)).2
    rw [h] at hfi
    exact hloop v hv hfi
  have hginj : Function.Injective g := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j' =>
            exfalso
            apply hfv j'
            exact (hgs j').symm.trans (hij.symm.trans hg0)
    | succ i' =>
        cases j using Fin.cases with
        | zero =>
            exfalso
            apply hfv i'
            exact (hgs i').symm.trans (hij.trans hg0)
        | succ j' =>
            have : f i' = f j' := by simpa [g] using hij
            exact congrArg Fin.succ (hfinj this)
  apply htf g hginj
  · intro i
    cases i using Fin.cases with
    | zero => simpa [g] using hv
    | succ i' => exact (Finset.mem_filter.mp (hfmem i')).1
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j' =>
            exact (Finset.mem_filter.mp (hfmem j')).2
    | succ i' =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j' =>
            have hij' : i' < j' := by simpa using hij
            simpa [g] using htrans i' j' hij'

lemma TFreeOn.inNbr {r : ℕ} {arc : V → V → Prop} {S : Finset V}
    (htf : TFreeOn arc S (r + 1)) {v : V} (hv : v ∈ S)
    (hloop : ∀ x ∈ S, ¬ arc x x) :
    TFreeOn arc (S.filter (fun y => arc y v)) r := by
  classical
  intro f hfinj hfmem htrans
  let g : Fin (r + 1) → V := Fin.snoc f v
  have hgcast : ∀ i : Fin r, g i.castSucc = f i := by intro i; simp [g]
  have hglast : g (Fin.last r) = v := by simp [g]
  have hfv : ∀ i : Fin r, f i ≠ v := by
    intro i h
    have hfi := (Finset.mem_filter.mp (hfmem i)).2
    rw [h] at hfi
    exact hloop v hv hfi
  have hginj : Function.Injective g := by
    intro i j hij
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases with
        | last => rfl
        | cast j' =>
            exfalso
            apply hfv j'
            exact (hgcast j').symm.trans (hij.symm.trans hglast)
    | cast i' =>
        cases j using Fin.lastCases with
        | last =>
            exfalso
            apply hfv i'
            exact (hgcast i').symm.trans (hij.trans hglast)
        | cast j' =>
            have : f i' = f j' := by simpa [hgcast] using hij
            exact congrArg Fin.castSucc (hfinj this)
  apply htf g hginj
  · intro i
    cases i using Fin.lastCases with
    | last => simpa [g] using hv
    | cast i' => simpa [hgcast i'] using (Finset.mem_filter.mp (hfmem i')).1
  · intro i j hij
    cases i using Fin.lastCases with
    | last =>
        cases j using Fin.lastCases with
        | last => simp at hij
        | cast j' =>
            exfalso
            simp only [Fin.lt_def, Fin.val_last, Fin.val_castSucc] at hij
            omega
    | cast i' =>
        cases j using Fin.lastCases with
        | last => simpa [hgcast i', hglast] using (Finset.mem_filter.mp (hfmem i')).2
        | cast j' =>
            have hij' : i' < j' := by simpa using hij
            simpa [hgcast i', hgcast j'] using htrans i' j' hij'
noncomputable def outNbr (arc : V → V → Prop) (S : Finset V) (v : V) : Finset V := by
  classical
  exact S.filter (fun y => arc v y)

noncomputable def inNbr (arc : V → V → Prop) (S : Finset V) (v : V) : Finset V := by
  classical
  exact S.filter (fun y => arc y v)

lemma weightedOutDeg_eq_sum_outNbr (arc : V → V → Prop) (ν : V → ℝ)
    (S : Finset V) (hsupp : ∀ x ∉ S, ν x = 0) (v : V) :
    weightedOutDeg arc ν v = ∑ x ∈ outNbr arc S v, ν x := by
  classical
  unfold weightedOutDeg outNbr
  symm
  calc
    ∑ x ∈ S.filter (fun y => arc v y), ν x
        = ∑ x ∈ S, if arc v x then ν x else 0 := by rw [Finset.sum_filter]
    _ = ∑ x : V, if arc v x then ν x else 0 := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro x _ hx
      simp [hsupp x hx]

lemma weightedInDeg_eq_sum_inNbr (arc : V → V → Prop) (ν : V → ℝ)
    (S : Finset V) (hsupp : ∀ x ∉ S, ν x = 0) (v : V) :
    weightedInDeg arc ν v = ∑ x ∈ inNbr arc S v, ν x := by
  classical
  unfold weightedInDeg inNbr
  symm
  calc
    ∑ x ∈ S.filter (fun y => arc y v), ν x
        = ∑ x ∈ S, if arc x v then ν x else 0 := by rw [Finset.sum_filter]
    _ = ∑ x : V, if arc x v then ν x else 0 := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro x _ hx
      simp [hsupp x hx]
lemma arcMass_eq_sum_restrict (arc : V → V → Prop) (ν : V → ℝ) (S : Finset V)
    (hsupp : ∀ x ∉ S, ν x = 0) :
    arcMass arc ν = ∑ x ∈ S, ∑ y ∈ S, if arc x y then ν x * ν y else 0 := by
  classical
  unfold arcMass
  symm
  calc
    ∑ x ∈ S, ∑ y ∈ S, (if arc x y then ν x * ν y else 0)
        = ∑ x ∈ S, ∑ y : V, (if arc x y then ν x * ν y else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_subset (Finset.subset_univ S)
          intro y _ hy
          simp [hsupp y hy]
    _ = ∑ x : V, ∑ y : V, (if arc x y then ν x * ν y else 0) := by
          apply Finset.sum_subset (Finset.subset_univ S)
          intro x _ hx
          apply Finset.sum_eq_zero
          intro y _
          simp [hsupp x hx]

lemma partInternalMass_eq_sum_restrict {κ : Type*} [Fintype κ] [DecidableEq κ]
    (arc : V → V → Prop) (ν : V → ℝ) (p : V → κ) (S : Finset V)
    (hsupp : ∀ x ∉ S, ν x = 0) :
    partInternalMass arc ν p =
      ∑ x ∈ S, ∑ y ∈ S, if arc x y ∧ p x = p y then ν x * ν y else 0 := by
  classical
  unfold partInternalMass
  symm
  calc
    ∑ x ∈ S, ∑ y ∈ S, (if arc x y ∧ p x = p y then ν x * ν y else 0)
        = ∑ x ∈ S, ∑ y : V, (if arc x y ∧ p x = p y then ν x * ν y else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          apply Finset.sum_subset (Finset.subset_univ S)
          intro y _ hy
          simp [hsupp y hy]
    _ = ∑ x : V, ∑ y : V, (if arc x y ∧ p x = p y then ν x * ν y else 0) := by
          apply Finset.sum_subset (Finset.subset_univ S)
          intro x _ hx
          apply Finset.sum_eq_zero
          intro y _
          simp [hsupp x hx]

noncomputable def arcMassOn (A : Finset V) (arc : V → V → Prop) (ν : V → ℝ) : ℝ := by
  classical
  exact ∑ x ∈ A, ∑ y ∈ A, if arc x y then ν x * ν y else 0

noncomputable def partInternalMassOn {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Finset V) (arc : V → V → Prop) (ν : V → ℝ) (p : V → κ) : ℝ := by
  classical
  exact ∑ x ∈ A, ∑ y ∈ A, if arc x y ∧ p x = p y then ν x * ν y else 0
lemma arcMassOn_split {U Z S : Finset V} (hUS : U ⊆ S) (hZ : Z = S \ U)
    (arc : V → V → Prop) (ν : V → ℝ) :
    arcMassOn S arc ν
      = arcMassOn U arc ν + arcMassOn Z arc ν
        + (∑ x ∈ Z, ∑ y ∈ U, if arc x y then ν x * ν y else 0)
        + (∑ x ∈ U, ∑ y ∈ Z, if arc x y then ν x * ν y else 0) := by
  classical
  have hUnion : U ∪ Z = S := by rw [hZ]; exact Finset.union_sdiff_of_subset hUS
  have hdisj : Disjoint U Z := by rw [hZ]; exact Finset.disjoint_sdiff
  rw [← hUnion]
  unfold arcMassOn
  simp only [Finset.sum_union hdisj]
  simp only [Finset.sum_add_distrib]
  ring

lemma weightedDegree_sum_on_sdiff {U Z S : Finset V} (hUS : U ⊆ S) (hZ : Z = S \ U)
    (hsupp : ∀ x ∉ S, ν x = 0) (arc : V → V → Prop) :
    (∑ x ∈ Z, ν x * (weightedOutDeg arc ν x + weightedInDeg arc ν x))
      = 2 * arcMassOn Z arc ν
        + (∑ x ∈ Z, ∑ y ∈ U, if arc x y then ν x * ν y else 0)
        + (∑ x ∈ U, ∑ y ∈ Z, if arc x y then ν x * ν y else 0) := by
  classical
  let f : V → V → ℝ := fun x y => if arc x y then ν x * ν y else 0
  have hsplitS : ∀ g : V → ℝ, ∑ x ∈ S, g x = ∑ x ∈ U, g x + ∑ x ∈ Z, g x := by
    intro g
    have h := Finset.sum_sdiff (s₁ := U) (s₂ := S) hUS (f := g)
    rw [← hZ] at h
    rw [← h]
    rw [add_comm]
  have hstep : ∀ x ∈ Z,
      ν x * (weightedOutDeg arc ν x + weightedInDeg arc ν x)
        = (∑ y ∈ S, f x y) + (∑ y ∈ S, f y x) := by
    intro x hx
    have hxS : x ∈ S := by
      have := hx
      rw [hZ] at this
      exact (Finset.mem_sdiff.mp this).1
    have hout : weightedOutDeg arc ν x = ∑ y ∈ S, if arc x y then ν y else 0 := by
      rw [weightedOutDeg_eq_sum_outNbr arc ν S hsupp x, outNbr, Finset.sum_filter]
    have hin : weightedInDeg arc ν x = ∑ y ∈ S, if arc y x then ν y else 0 := by
      rw [weightedInDeg_eq_sum_inNbr arc ν S hsupp x, inNbr, Finset.sum_filter]
    rw [hout, hin, mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro y _
      by_cases h : arc x y <;> simp [f, h]
    · apply Finset.sum_congr rfl
      intro y _
      by_cases h : arc y x <;> simp [f, h, mul_comm]
  have hcommZ : (∑ x ∈ Z, ∑ y ∈ Z, f y x) = arcMassOn Z arc ν := by
    unfold arcMassOn
    rw [Finset.sum_comm]
  have hBcomm : (∑ x ∈ Z, ∑ y ∈ U, f y x) = ∑ x ∈ U, ∑ y ∈ Z, f x y := by
    rw [Finset.sum_comm]
  have hZmass : (∑ x ∈ Z, ∑ y ∈ Z, f x y) = arcMassOn Z arc ν := rfl
  calc
    (∑ x ∈ Z, ν x * (weightedOutDeg arc ν x + weightedInDeg arc ν x))
        = ∑ x ∈ Z, ((∑ y ∈ S, f x y) + (∑ y ∈ S, f y x)) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact hstep x hx
    _ = (∑ x ∈ Z, ∑ y ∈ S, f x y) + (∑ x ∈ Z, ∑ y ∈ S, f y x) := by
          rw [Finset.sum_add_distrib]
    _ = (∑ x ∈ Z, ((∑ y ∈ U, f x y) + ∑ y ∈ Z, f x y))
          + (∑ x ∈ Z, ((∑ y ∈ U, f y x) + ∑ y ∈ Z, f y x)) := by
          simp_rw [hsplitS]
    _ = (∑ x ∈ Z, ∑ y ∈ U, f x y) + (∑ x ∈ Z, ∑ y ∈ Z, f x y)
          + ((∑ x ∈ Z, ∑ y ∈ U, f y x) + ∑ x ∈ Z, ∑ y ∈ Z, f y x) := by
          simp only [Finset.sum_add_distrib]
    _ = (∑ x ∈ Z, ∑ y ∈ U, f x y) + (∑ x ∈ Z, ∑ y ∈ Z, f x y)
          + ((∑ x ∈ U, ∑ y ∈ Z, f x y) + ∑ x ∈ Z, ∑ y ∈ Z, f y x) := by
          rw [hBcomm]
    _ = 2 * arcMassOn Z arc ν
          + (∑ x ∈ Z, ∑ y ∈ U, f x y)
          + (∑ x ∈ U, ∑ y ∈ Z, f x y) := by
          rw [hcommZ, hZmass]
          ring

noncomputable def extendPart (U : Finset V) {r : ℕ} (p : V → Fin r) : V → Fin (r + 1) := by
  classical
  exact fun x => if x ∈ U then Fin.castSucc (p x) else Fin.last r

lemma partInternalMass_extendPart_eq {U Z S : Finset V} (hUS : U ⊆ S) (hZ : Z = S \ U)
    (hsupp : ∀ x ∉ S, ν x = 0) {r : ℕ} (p : V → Fin r)
    (arc : V → V → Prop) :
    partInternalMass arc ν (extendPart U p)
      = partInternalMassOn U arc ν p + arcMassOn Z arc ν := by
  classical
  let p' : V → Fin (r + 1) := extendPart U p
  let F : V → V → ℝ := fun x y =>
    if arc x y ∧ p' x = p' y then ν x * ν y else 0
  have hUnion : U ∪ Z = S := by rw [hZ]; exact Finset.union_sdiff_of_subset hUS
  have hdisj : Disjoint U Z := by rw [hZ]; exact Finset.disjoint_sdiff
  have hUZ : (∑ x ∈ U, ∑ y ∈ Z, F x y) = 0 := by
    apply Finset.sum_eq_zero
    intro x hxU
    apply Finset.sum_eq_zero
    intro y hyZ
    have hyS : y ∈ S := by
      have := hyZ; rw [hZ] at this; exact (Finset.mem_sdiff.mp this).1
    have hyU : y ∉ U := by
      have := hyZ; rw [hZ] at this; exact (Finset.mem_sdiff.mp this).2
    have hne : p' x ≠ p' y := by
      simp [p', extendPart, hxU, hyU, Fin.castSucc_ne_last]
    simp [F, hne]
  have hZU : (∑ x ∈ Z, ∑ y ∈ U, F x y) = 0 := by
    apply Finset.sum_eq_zero
    intro x hxZ
    apply Finset.sum_eq_zero
    intro y hyU
    have hxU : x ∉ U := by
      have := hxZ; rw [hZ] at this; exact (Finset.mem_sdiff.mp this).2
    have hne : p' x ≠ p' y := by
      simp [p', extendPart, hxU, hyU, (Fin.castSucc_ne_last (p y)).symm]
    simp [F, hne]
  have hUU : (∑ x ∈ U, ∑ y ∈ U, F x y) = partInternalMassOn U arc ν p := by
    unfold partInternalMassOn
    apply Finset.sum_congr rfl
    intro x hxU
    apply Finset.sum_congr rfl
    intro y hyU
    by_cases ha : arc x y
    · by_cases hp : p x = p y
      · have heq : p' x = p' y := by simp [p', extendPart, hxU, hyU, hp]
        simp [F, ha, hp, heq]
      · have hne : p' x ≠ p' y := by
          intro h
          exact hp (Fin.castSucc_injective r (by simpa [p', extendPart, hxU, hyU] using h))
        simp [F, ha, hp, hne]
    · simp [F, ha]
  have hZZ : (∑ x ∈ Z, ∑ y ∈ Z, F x y) = arcMassOn Z arc ν := by
    unfold arcMassOn
    apply Finset.sum_congr rfl
    intro x hxZ
    apply Finset.sum_congr rfl
    intro y hyZ
    have hxU : x ∉ U := by
      have := hxZ; rw [hZ] at this; exact (Finset.mem_sdiff.mp this).2
    have hyU : y ∉ U := by
      have := hyZ; rw [hZ] at this; exact (Finset.mem_sdiff.mp this).2
    have heq : p' x = p' y := by simp [p', extendPart, hxU, hyU]
    simp [F, heq]
  calc
    partInternalMass arc ν p'
        = ∑ x ∈ S, ∑ y ∈ S, F x y := partInternalMass_eq_sum_restrict arc ν p' S hsupp
    _ = (∑ x ∈ U, ∑ y ∈ U, F x y) + (∑ x ∈ U, ∑ y ∈ Z, F x y)
          + (∑ x ∈ Z, ∑ y ∈ U, F x y) + (∑ x ∈ Z, ∑ y ∈ Z, F x y) := by
          rw [← hUnion]
          simp only [Finset.sum_union hdisj, Finset.sum_add_distrib]
          ring
    _ = partInternalMassOn U arc ν p + arcMassOn Z arc ν := by
          rw [hUU, hUZ, hZU, hZZ]
          ring

lemma arcMass_add_internalMass_extendPart_eq {U Z S : Finset V} (hUS : U ⊆ S)
    (hZ : Z = S \ U) (hsupp : ∀ x ∉ S, ν x = 0) {r : ℕ} (p : V → Fin r)
    (arc : V → V → Prop) :
    arcMass arc ν + partInternalMass arc ν (extendPart U p)
      = (arcMassOn U arc ν + partInternalMassOn U arc ν p)
        + ∑ x ∈ Z, ν x * (weightedOutDeg arc ν x + weightedInDeg arc ν x) := by
  classical
  have hE : arcMass arc ν = arcMassOn S arc ν := by
    simpa [arcMassOn] using arcMass_eq_sum_restrict arc ν S hsupp
  have hI := partInternalMass_extendPart_eq (ν := ν) hUS hZ hsupp p arc
  have hS := arcMassOn_split (arc := arc) (ν := ν) hUS hZ
  have hD := weightedDegree_sum_on_sdiff (ν := ν) hUS hZ hsupp arc
  rw [hE, hI, hS, hD]
  ring

lemma arcMass_restrict_eq_arcMassOn (U : Finset V) (arc : V → V → Prop) (ν : V → ℝ) :
    arcMass arc (fun x => if x ∈ U then ν x else 0) = arcMassOn U arc ν := by
  classical
  rw [arcMass_eq_sum_restrict arc (fun x => if x ∈ U then ν x else 0) U]
  · unfold arcMassOn
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    simp [hx, hy]
  · intro x hx
    simp [hx]

lemma partInternalMass_restrict_eq_partInternalMassOn {κ : Type*} [Fintype κ] [DecidableEq κ]
    (U : Finset V) (arc : V → V → Prop) (ν : V → ℝ) (p : V → κ) :
    partInternalMass arc (fun x => if x ∈ U then ν x else 0) p
      = partInternalMassOn U arc ν p := by
  classical
  rw [partInternalMass_eq_sum_restrict arc (fun x => if x ∈ U then ν x else 0) p U]
  · unfold partInternalMassOn
    apply Finset.sum_congr rfl
    intro x hx
    apply Finset.sum_congr rfl
    intro y hy
    simp [hx, hy]
  · intro x hx
    simp [hx]

end UniformTuran
