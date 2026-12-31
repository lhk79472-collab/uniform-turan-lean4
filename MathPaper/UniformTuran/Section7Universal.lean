import MathPaper.UniformTuran.Section7Matching

/-!
# The universal four-position inequality

This file collects the permutation-matrix calculations needed for
`lem:universal`.  In particular it records the marginals of a matching
array as permutation matrices.
-/

namespace UniformTuran

open Finset

variable {q : ℕ}

noncomputable def relabel3 (α β γ : Equiv.Perm (Fin q))
    (L : Fin q → Fin q → Fin q → ℝ) : Fin q → Fin q → Fin q → ℝ :=
  fun x y z => L (α x) (β y) (γ z)

lemma isCoupling_relabel3 {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (α β γ : Equiv.Perm (Fin q)) :
    IsCoupling (relabel3 α β γ L) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z
    exact hL.1 (α x) (β y) (γ z)
  · intro x
    unfold relabel3
    calc
      (∑ y : Fin q, ∑ z : Fin q, L (α x) (β y) (γ z))
          = ∑ y : Fin q, ∑ z : Fin q, L (α x) y (γ z) := by
            rw [Equiv.sum_comp β (fun y => ∑ z : Fin q, L (α x) y (γ z))]
      _ = ∑ y : Fin q, ∑ z : Fin q, L (α x) y z := by
            apply Finset.sum_congr rfl
            intro y _
            rw [Equiv.sum_comp γ (fun z => L (α x) y z)]
      _ = 1 := hL.2.1 (α x)
  · intro y
    unfold relabel3
    calc
      (∑ x : Fin q, ∑ z : Fin q, L (α x) (β y) (γ z))
          = ∑ x : Fin q, ∑ z : Fin q, L x (β y) (γ z) := by
            rw [Equiv.sum_comp α (fun x => ∑ z : Fin q, L x (β y) (γ z))]
      _ = ∑ x : Fin q, ∑ z : Fin q, L x (β y) z := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Equiv.sum_comp γ (fun z => L x (β y) z)]
      _ = 1 := hL.2.2.1 (β y)
  · intro z
    unfold relabel3
    calc
      (∑ x : Fin q, ∑ y : Fin q, L (α x) (β y) (γ z))
          = ∑ x : Fin q, ∑ y : Fin q, L x (β y) (γ z) := by
            rw [Equiv.sum_comp α (fun x => ∑ y : Fin q, L x (β y) (γ z))]
      _ = ∑ x : Fin q, ∑ y : Fin q, L x y (γ z) := by
            apply Finset.sum_congr rfl
            intro x _
            rw [Equiv.sum_comp β (fun y => L x y (γ z))]
      _ = 1 := hL.2.2.2 (γ z)

lemma irreducible_relabel3 {L : Fin q → Fin q → Fin q → ℝ}
    (hI : Irreducible L) (α β γ : Equiv.Perm (Fin q)) :
    Irreducible (relabel3 α β γ L) := by
  classical
  intro hM
  rcases hM with ⟨f, g, hf, hg, hpos⟩
  let F : Equiv.Perm (Fin q) := Equiv.ofBijective f hf
  let G : Equiv.Perm (Fin q) := Equiv.ofBijective g hg
  let hf' : Equiv.Perm (Fin q) := β * F * α⁻¹
  let hg' : Equiv.Perm (Fin q) := γ * G * α⁻¹
  apply hI
  refine ⟨hf', hg', hf'.bijective, hg'.bijective, ?_⟩
  intro X
  let x : Fin q := α.symm X
  have hX : α x = X := by simp [x]
  have h := hpos x
  have hF : F x = f x := rfl
  have hG : G x = g x := rfl
  simpa [relabel3, hf', hg', hX, hF, hG, x] using h

lemma margXY_relabel3 (L : Fin q → Fin q → Fin q → ℝ)
    (α β γ : Equiv.Perm (Fin q)) :
    margXY (relabel3 α β γ L)
      = fun x y => margXY L (α x) (β y) := by
  funext x y
  unfold margXY relabel3
  rw [Equiv.sum_comp γ (fun z : Fin q => L (α x) (β y) z)]

lemma margXZ_relabel3 (L : Fin q → Fin q → Fin q → ℝ)
    (α β γ : Equiv.Perm (Fin q)) :
    margXZ (relabel3 α β γ L)
      = fun x z => margXZ L (α x) (γ z) := by
  funext x z
  unfold margXZ relabel3
  rw [Equiv.sum_comp β (fun y : Fin q => L (α x) y (γ z))]

lemma margYZ_relabel3 (L : Fin q → Fin q → Fin q → ℝ)
    (α β γ : Equiv.Perm (Fin q)) :
    margYZ (relabel3 α β γ L)
      = fun y z => margYZ L (β y) (γ z) := by
  funext y z
  unfold margYZ relabel3
  rw [Equiv.sum_comp α (fun x : Fin q => L x (β y) (γ z))]

lemma frobSq_margXY_relabel3 (L : Fin q → Fin q → Fin q → ℝ)
    (α β γ : Equiv.Perm (Fin q)) :
    frobSq (margXY (relabel3 α β γ L)) = frobSq (margXY L) := by
  rw [frobSq, margXY_relabel3, frobSq]
  rw [Equiv.sum_comp α (fun x => ∑ y : Fin q, (margXY L x (β y)) ^ 2)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Equiv.sum_comp β (fun y => (margXY L x y) ^ 2)]

lemma frobSq_margXZ_relabel3 (L : Fin q → Fin q → Fin q → ℝ)
    (α β γ : Equiv.Perm (Fin q)) :
    frobSq (margXZ (relabel3 α β γ L)) = frobSq (margXZ L) := by
  rw [frobSq, margXZ_relabel3, frobSq]
  rw [Equiv.sum_comp α (fun x => ∑ z : Fin q, (margXZ L x (γ z)) ^ 2)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Equiv.sum_comp γ (fun z => (margXZ L x z) ^ 2)]

lemma frobSq_margYZ_relabel3 (L : Fin q → Fin q → Fin q → ℝ)
    (α β γ : Equiv.Perm (Fin q)) :
    frobSq (margYZ (relabel3 α β γ L)) = frobSq (margYZ L) := by
  rw [frobSq, margYZ_relabel3, frobSq]
  rw [Equiv.sum_comp β (fun y => ∑ z : Fin q, (margYZ L y (γ z)) ^ 2)]
  apply Finset.sum_congr rfl
  intro y _
  rw [Equiv.sum_comp γ (fun z => (margYZ L y z) ^ 2)]

lemma frobDefect_relabel3 (L : Fin q → Fin q → Fin q → ℝ)
    (α β γ : Equiv.Perm (Fin q)) :
    frobDefect (margXY (relabel3 α β γ L)) = frobDefect (margXY L)
    ∧ frobDefect (margXZ (relabel3 α β γ L)) = frobDefect (margXZ L)
    ∧ frobDefect (margYZ (relabel3 α β γ L)) = frobDefect (margYZ L) := by
  unfold frobDefect
  rw [frobSq_margXY_relabel3, frobSq_margXZ_relabel3, frobSq_margYZ_relabel3]
  exact ⟨rfl, rfl, rfl⟩

lemma frobSq_transpose (U : Fin q → Fin q → ℝ) :
    frobSq (fun x y => U y x) = frobSq U := by
  unfold frobSq
  rw [Finset.sum_comm]

lemma frobDefect_transpose (U : Fin q → Fin q → ℝ) :
    frobDefect (fun x y => U y x) = frobDefect U := by
  unfold frobDefect
  rw [frobSq_transpose]

lemma l1Dist_relabel3 (L M : Fin q → Fin q → Fin q → ℝ)
    (α β γ : Equiv.Perm (Fin q)) :
    l1Dist (relabel3 α β γ L) (relabel3 α β γ M) = l1Dist L M := by
  unfold l1Dist relabel3
  rw [Equiv.sum_comp α
    (fun x => ∑ y : Fin q, ∑ z : Fin q,
      |L x (β y) (γ z) - M x (β y) (γ z)|)]
  apply Finset.sum_congr rfl
  intro x _
  rw [Equiv.sum_comp β
    (fun y => ∑ z : Fin q, |L x y (γ z) - M x y (γ z)|)]
  apply Finset.sum_congr rfl
  intro y _
  rw [Equiv.sum_comp γ (fun z => |L x y z - M x y z|)]

noncomputable def trace2 (U P : Fin q → Fin q → ℝ) : ℝ :=
  ∑ a : Fin q, ∑ b : Fin q, U a b * P b a

lemma trace4_eq_trace2_matMul (U0 U1 U2 U3 : Fin q → Fin q → ℝ) :
    trace4 U0 U1 U2 U3 = trace2 U0 (matMul (matMul U1 U2) U3) := by
  classical
  unfold trace4 trace2 matMul
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
        U0 a b * U1 b c * U2 c d * U3 d a)
        = ∑ a : Fin q, ∑ b : Fin q, ∑ d : Fin q, ∑ c : Fin q,
            U0 a b * U1 b c * U2 c d * U3 d a := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          exact Finset.sum_comm
    _ = ∑ a : Fin q, ∑ b : Fin q,
          U0 a b * (∑ d : Fin q, (∑ c : Fin q, U1 b c * U2 c d) * U3 d a) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d _
          rw [Finset.sum_mul]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro c _
          ring

noncomputable def pairFailureCharge
    (L : Fin q → Fin q → Fin q → ℝ) (σ1 σ2 σ3 : Equiv.Perm (Fin q)) : ℝ :=
  ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
    L x y z * (((if y = σ2 x then (0 : ℕ) else 1)
      + (if z = σ3 y then (0 : ℕ) else 1)
      + (if z = σ1 x then (0 : ℕ) else 1) : ℕ) : ℝ)

lemma charge_relabel_eq_pairFailureCharge
    (L : Fin q → Fin q → Fin q → ℝ)
    (σ1 σ2 σ3 : Equiv.Perm (Fin q)) :
    charge (relabel3 (Equiv.refl (Fin q)) σ2 (σ3 * σ2) L)
      (σ2⁻¹ * σ3⁻¹ * σ1)
      = pairFailureCharge L σ1 σ2 σ3 := by
  classical
  unfold charge relabel3 pairFailureCharge
  simp only [Equiv.refl_apply]
  have hreindex :
      (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x (σ2 y) ((σ3 * σ2) z)
          * (violation (σ2⁻¹ * σ3⁻¹ * σ1) x y z : ℝ))
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z
          * (violation (σ2⁻¹ * σ3⁻¹ * σ1) x (σ2.symm y)
              (((σ3 * σ2).symm z)) : ℝ) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← Equiv.sum_comp σ2.symm (fun y : Fin q => ∑ z : Fin q,
      L x (σ2 y) ((σ3 * σ2) z)
        * (violation (σ2⁻¹ * σ3⁻¹ * σ1) x y z : ℝ))]
    simp only [Equiv.apply_symm_apply]
    apply Finset.sum_congr rfl
    intro y _
    have hc : ∀ z : Fin q,
        (σ3 * σ2).symm ((σ3 * σ2) z) = z := fun z =>
      Equiv.symm_apply_apply (σ3 * σ2) z
    calc
      (∑ z : Fin q, L x y ((σ3 * σ2) z)
          * (violation (σ2⁻¹ * σ3⁻¹ * σ1) x (σ2.symm y) z : ℝ))
          = ∑ z : Fin q, (fun Z : Fin q => L x y Z
              * (violation (σ2⁻¹ * σ3⁻¹ * σ1) x (σ2.symm y)
                ((σ3 * σ2).symm Z) : ℝ)) ((σ3 * σ2) z) := by
              apply Finset.sum_congr rfl
              intro z _
              beta_reduce
              rw [hc z]
      _ = ∑ Z : Fin q, L x y Z
          * (violation (σ2⁻¹ * σ3⁻¹ * σ1) x (σ2.symm y)
            ((σ3 * σ2).symm Z) : ℝ) := by
          simpa using Equiv.sum_comp (σ3 * σ2)
            (fun Z : Fin q => L x y Z
              * (violation (σ2⁻¹ * σ3⁻¹ * σ1) x (σ2.symm y)
                ((σ3 * σ2).symm Z) : ℝ))
  rw [hreindex]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  unfold violation
  have h1 : x = σ2.symm y ↔ y = σ2 x := by
    constructor
    · intro h
      have h' := congrArg σ2 h
      simpa using h'.symm
    · intro h
      rw [h]
      simp
  have h2 : σ2.symm y = (σ3 * σ2).symm z ↔ z = σ3 y := by
    constructor
    · intro h
      have h' := congrArg σ2 h
      have hcomp : σ2 * (σ3 * σ2).symm = σ3.symm := by
        change σ2 * (σ3 * σ2)⁻¹ = σ3⁻¹
        group
      have h'2 : y = σ2 ((σ3 * σ2).symm z) := by simpa using h'
      have h'' : y = σ3.symm z := by
        calc
          y = σ2 ((σ3 * σ2).symm z) := h'2
          _ = (σ2 * (σ3 * σ2).symm) z := rfl
          _ = σ3.symm z := by rw [hcomp]
      have hzy := congrArg σ3 h''
      simpa using hzy.symm
    · intro h
      rw [h]
      change σ2.symm y = ((σ3 * σ2).symm * σ3) y
      rw [show (σ3 * σ2).symm * σ3 = σ2.symm by
        change (σ3 * σ2)⁻¹ * σ3 = σ2⁻¹
        group]
  have h3 : (σ3 * σ2).symm z = (σ2⁻¹ * σ3⁻¹ * σ1) x ↔ z = σ1 x := by
    constructor
    · intro h
      have h' := congrArg σ2 h
      have hcomp2 : σ2 * (σ3 * σ2).symm = σ3.symm := by
        change σ2 * (σ3 * σ2)⁻¹ = σ3⁻¹
        group
      have hcomp3 : σ2 * (σ2⁻¹ * σ3⁻¹ * σ1) = σ3.symm * σ1 := by
        change σ2 * (σ2⁻¹ * σ3⁻¹ * σ1) = σ3⁻¹ * σ1
        group
      have h'' : σ3.symm z = σ3.symm (σ1 x) := by
        calc
          σ3.symm z = (σ2 * (σ3 * σ2).symm) z := by rw [hcomp2]
          _ = σ2 ((σ3 * σ2).symm z) := rfl
          _ = σ2 ((σ2⁻¹ * σ3⁻¹ * σ1) x) := by rw [h]
          _ = (σ2 * (σ2⁻¹ * σ3⁻¹ * σ1)) x := rfl
          _ = (σ3.symm * σ1) x := by rw [hcomp3]
          _ = σ3.symm (σ1 x) := rfl
      have hzy := congrArg σ3 h''
      simpa using hzy
    · intro h
      rw [h]
      change (σ3 * σ2).symm (σ1 x) = ((σ2⁻¹ * σ3⁻¹ * σ1)) x
      rw [show (σ3 * σ2).symm = σ2⁻¹ * σ3⁻¹ by
        change (σ3 * σ2)⁻¹ = σ2⁻¹ * σ3⁻¹
        group]
      rfl
  simp only [h1, h2, h3]

theorem pairFailureCharge_ge_three {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (hI : Irreducible L)
    (σ1 σ2 σ3 : Equiv.Perm (Fin q)) :
    3 ≤ pairFailureCharge L σ1 σ2 σ3 := by
  let R : Fin q → Fin q → Fin q → ℝ :=
    relabel3 (Equiv.refl (Fin q)) σ2 (σ3 * σ2) L
  have hR : IsCoupling R :=
    isCoupling_relabel3 hL (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  have hRI : Irreducible R :=
    irreducible_relabel3 hI (Equiv.refl (Fin q)) σ2 (σ3 * σ2)
  let σ' : Equiv.Perm (Fin q) := σ2⁻¹ * σ3⁻¹ * σ1
  have hch := charge_ge_three_of_irreducible hR σ' hRI
  rwa [charge_relabel_eq_pairFailureCharge] at hch

lemma trace2_weighted_sum
    (U : Fin q → Fin q → ℝ) (w : Equiv.Perm (Fin q) → ℝ) :
    trace2 U (fun a b => ∑ σ : Equiv.Perm (Fin q), w σ * permMatrix σ a b)
      = ∑ σ : Equiv.Perm (Fin q), w σ * trace2 U (permMatrix σ) := by
  classical
  unfold trace2
  calc
    (∑ a : Fin q, ∑ b : Fin q,
        U a b * ∑ σ : Equiv.Perm (Fin q), w σ * permMatrix σ b a)
        = ∑ a : Fin q, ∑ b : Fin q, ∑ σ : Equiv.Perm (Fin q),
            U a b * (w σ * permMatrix σ b a) := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [Finset.mul_sum]
    _ = ∑ a : Fin q, ∑ σ : Equiv.Perm (Fin q), ∑ b : Fin q,
          U a b * (w σ * permMatrix σ b a) := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin q), ∑ a : Fin q, ∑ b : Fin q,
          U a b * (w σ * permMatrix σ b a) := Finset.sum_comm
    _ = ∑ σ : Equiv.Perm (Fin q), w σ *
          (∑ a : Fin q, ∑ b : Fin q, U a b * permMatrix σ b a) := by
          apply Finset.sum_congr rfl
          intro σ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro b _
          ring

lemma total_mass_eq {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) :
    ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, L x y z = (q : ℝ) := by
  calc
    (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q, L x y z)
        = ∑ x : Fin q, (1 : ℝ) := by
          apply Finset.sum_congr rfl
          intro x _
          exact hL.2.1 x
    _ = (q : ℝ) := by simp

noncomputable def failZX (L : Fin q → Fin q → Fin q → ℝ)
    (σ : Equiv.Perm (Fin q)) : ℝ :=
  ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
    L x y z * ((if z = σ x then (0 : ℕ) else 1 : ℕ) : ℝ)

noncomputable def failYX (L : Fin q → Fin q → Fin q → ℝ)
    (σ : Equiv.Perm (Fin q)) : ℝ :=
  ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
    L x y z * ((if y = σ x then (0 : ℕ) else 1 : ℕ) : ℝ)

noncomputable def failZY (L : Fin q → Fin q → Fin q → ℝ)
    (σ : Equiv.Perm (Fin q)) : ℝ :=
  ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
    L x y z * ((if z = σ y then (0 : ℕ) else 1 : ℕ) : ℝ)

lemma pairFailureCharge_eq_fails (L : Fin q → Fin q → Fin q → ℝ)
    (σ1 σ2 σ3 : Equiv.Perm (Fin q)) :
    pairFailureCharge L σ1 σ2 σ3
      = failZX L σ1 + failYX L σ2 + failZY L σ3 := by
  unfold pairFailureCharge failZX failYX failZY
  simp_rw [Nat.cast_add]
  simp_rw [mul_add]
  simp_rw [Finset.sum_add_distrib]
  ring

lemma marginAt_zero_three_one (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    marginAt L 0 3 1 = fun a b => margXZ (L 0) b a := by
  simp [marginAt, coordIndex, localMarg]

lemma marginAt_zero_two_one (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    marginAt L 0 2 1 = fun a b => margXY (L 0) b a := by
  simp [marginAt, coordIndex, localMarg]

lemma marginAt_zero_three_two (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    marginAt L 0 3 2 = fun a b => margYZ (L 0) b a := by
  simp [marginAt, coordIndex, localMarg]

lemma marginAt_one_zero_two (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    marginAt L 1 0 2 = margXY (L 1) := by
  simp [marginAt, coordIndex, localMarg]

lemma marginAt_one_zero_three (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    marginAt L 1 0 3 = margXZ (L 1) := by
  simp [marginAt, coordIndex, localMarg]

lemma marginAt_one_two_three (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    marginAt L 1 2 3 = margYZ (L 1) := by
  simp [marginAt, coordIndex, localMarg]

lemma marginAt_two_one_three (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    marginAt L 2 1 3 = margYZ (L 2) := by
  simp [marginAt, coordIndex, localMarg]

lemma marginAt_two_three_zero (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    marginAt L 2 3 0 = fun a b => margXZ (L 2) b a := by
  simp [marginAt, coordIndex, localMarg]

lemma marginAt_two_zero_one (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    marginAt L 2 0 1 = margXY (L 2) := by
  simp [marginAt, coordIndex, localMarg]

lemma marginAt_three_two_zero (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    marginAt L 3 2 0 = fun a b => margXZ (L 3) b a := by
  simp [marginAt, coordIndex, localMarg]

lemma marginAt_three_one_two (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    marginAt L 3 1 2 = margYZ (L 3) := by
  simp [marginAt, coordIndex, localMarg]

lemma marginAt_three_one_zero (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) :
    marginAt L 3 1 0 = fun a b => margXY (L 3) b a := by
  simp [marginAt, coordIndex, localMarg]

lemma trace2_marginAt_zero_three_one
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) (σ : Equiv.Perm (Fin q)) :
    trace2 (marginAt L 0 3 1) (permMatrix σ)
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L 0 x y z * (if σ x = z then (1 : ℝ) else 0) := by
  rw [marginAt_zero_three_one]
  unfold trace2 margXZ permMatrix
  simp_rw [Finset.sum_mul]
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ y : Fin q,
        L 0 b y a * (if σ b = a then (1 : ℝ) else 0))
        = ∑ b : Fin q, ∑ a : Fin q, ∑ y : Fin q,
            L 0 b y a * (if σ b = a then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ b : Fin q, ∑ y : Fin q, ∑ a : Fin q,
            L 0 b y a * (if σ b = a then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro b _
          exact Finset.sum_comm

lemma trace2_marginAt_zero_two_one
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) (σ : Equiv.Perm (Fin q)) :
    trace2 (marginAt L 0 2 1) (permMatrix σ)
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L 0 x y z * (if σ x = y then (1 : ℝ) else 0) := by
  rw [marginAt_zero_two_one]
  unfold trace2 margXY permMatrix
  simp_rw [Finset.sum_mul]
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ z : Fin q,
        L 0 b a z * (if σ b = a then (1 : ℝ) else 0))
        = ∑ b : Fin q, ∑ a : Fin q, ∑ z : Fin q,
            L 0 b a z * (if σ b = a then (1 : ℝ) else 0) := Finset.sum_comm

lemma trace2_marginAt_zero_three_two
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) (σ : Equiv.Perm (Fin q)) :
    trace2 (marginAt L 0 3 2) (permMatrix σ)
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L 0 x y z * (if σ y = z then (1 : ℝ) else 0) := by
  rw [marginAt_zero_three_two]
  unfold trace2 margYZ permMatrix
  simp_rw [Finset.sum_mul]
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ x : Fin q,
        L 0 x b a * (if σ b = a then (1 : ℝ) else 0))
        = ∑ a : Fin q, ∑ x : Fin q, ∑ b : Fin q,
            L 0 x b a * (if σ b = a then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
    _ = ∑ x : Fin q, ∑ a : Fin q, ∑ b : Fin q,
            L 0 x b a * (if σ b = a then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ x : Fin q, ∑ b : Fin q, ∑ a : Fin q,
            L 0 x b a * (if σ b = a then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          exact Finset.sum_comm

lemma q_sub_indicator_sum {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    (P : Fin q → Fin q → Fin q → Prop) [∀ x y z : Fin q, Decidable (P x y z)] :
    (q : ℝ) - (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L x y z * (if P x y z then (1 : ℝ) else 0))
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L x y z * (if P x y z then (0 : ℝ) else 1) := by
  have htot := total_mass_eq hL
  rw [← htot]
  simp_rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  by_cases h : P x y z <;> simp [h]

lemma q_sub_trace2_zero_three_one
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) (hL : IsCoupling (L 0))
    (σ : Equiv.Perm (Fin q)) :
    (q : ℝ) - trace2 (marginAt L 0 3 1) (permMatrix σ) = failZX (L 0) σ := by
  rw [trace2_marginAt_zero_three_one]
  have ht : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L 0 x y z * (if σ x = z then (1 : ℝ) else 0))
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L 0 x y z * (if z = σ x then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : z = σ x
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (fun hh : σ x = z => h hh.symm), if_neg h]
  rw [ht]
  have h := q_sub_indicator_sum hL (fun x _ z => z = σ x)
  rw [h]
  unfold failZX
  push_cast
  rfl

lemma q_sub_trace2_zero_two_one
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) (hL : IsCoupling (L 0))
    (σ : Equiv.Perm (Fin q)) :
    (q : ℝ) - trace2 (marginAt L 0 2 1) (permMatrix σ) = failYX (L 0) σ := by
  rw [trace2_marginAt_zero_two_one]
  have ht : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L 0 x y z * (if σ x = y then (1 : ℝ) else 0))
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L 0 x y z * (if y = σ x then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : y = σ x
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (fun hh : σ x = y => h hh.symm), if_neg h]
  rw [ht]
  have h := q_sub_indicator_sum hL (fun x y _ => y = σ x)
  rw [h]
  unfold failYX
  push_cast
  rfl

lemma q_sub_trace2_zero_three_two
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) (hL : IsCoupling (L 0))
    (σ : Equiv.Perm (Fin q)) :
    (q : ℝ) - trace2 (marginAt L 0 3 2) (permMatrix σ) = failZY (L 0) σ := by
  rw [trace2_marginAt_zero_three_two]
  have ht : (∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
      L 0 x y z * (if σ y = z then (1 : ℝ) else 0))
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
        L 0 x y z * (if z = σ y then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro z _
    by_cases h : z = σ y
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (fun hh : σ y = z => h hh.symm), if_neg h]
  rw [ht]
  have h := q_sub_indicator_sum hL (fun _ y z => z = σ y)
  rw [h]
  unfold failZY
  push_cast
  rfl

lemma trace2_margXY (L : Fin q → Fin q → Fin q → ℝ) (σ : Equiv.Perm (Fin q)) :
    trace2 (margXY L) (permMatrix σ)
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if σ y = x then (1 : ℝ) else 0) := by
  unfold trace2 margXY permMatrix
  simp_rw [Finset.sum_mul]

lemma trace2_margXZ (L : Fin q → Fin q → Fin q → ℝ) (σ : Equiv.Perm (Fin q)) :
    trace2 (margXZ L) (permMatrix σ)
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if σ z = x then (1 : ℝ) else 0) := by
  unfold trace2 margXZ permMatrix
  simp_rw [Finset.sum_mul]
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ y : Fin q,
        L a y b * (if σ b = a then (1 : ℝ) else 0))
        = ∑ a : Fin q, ∑ y : Fin q, ∑ b : Fin q,
            L a y b * (if σ b = a then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm

lemma trace2_margYZ (L : Fin q → Fin q → Fin q → ℝ) (σ : Equiv.Perm (Fin q)) :
    trace2 (margYZ L) (permMatrix σ)
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if σ z = y then (1 : ℝ) else 0) := by
  unfold trace2 margYZ permMatrix
  simp_rw [Finset.sum_mul]
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ x : Fin q,
        L x a b * (if σ b = a then (1 : ℝ) else 0))
        = ∑ a : Fin q, ∑ x : Fin q, ∑ b : Fin q,
            L x a b * (if σ b = a then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro a _
          exact Finset.sum_comm
    _ = ∑ x : Fin q, ∑ a : Fin q, ∑ b : Fin q,
            L x a b * (if σ b = a then (1 : ℝ) else 0) := Finset.sum_comm

lemma q_sub_trace2_margXY {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q)) :
    (q : ℝ) - trace2 (margXY L) (permMatrix σ) = failYX L σ⁻¹ := by
  rw [trace2_margXY]
  have h := q_sub_indicator_sum hL (fun x y _ => σ y = x)
  rw [h]
  unfold failYX
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  by_cases hxy : σ y = x
  · have hyx : y = (σ⁻¹ : Equiv.Perm (Fin q)) x := by
      have h' := congrArg (fun t => (σ⁻¹ : Equiv.Perm (Fin q)) t) hxy
      simpa using h'
    rw [if_pos hxy, if_pos hyx]
    norm_num
  · have hyx : y ≠ (σ⁻¹ : Equiv.Perm (Fin q)) x := by
      intro h'
      apply hxy
      have h'' := congrArg σ h'
      simpa using h''
    rw [if_neg hxy, if_neg hyx]
    norm_num

lemma q_sub_trace2_margXZ {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q)) :
    (q : ℝ) - trace2 (margXZ L) (permMatrix σ) = failZX L σ⁻¹ := by
  rw [trace2_margXZ]
  have h := q_sub_indicator_sum hL (fun x _ z => σ z = x)
  rw [h]
  unfold failZX
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  by_cases hxz : σ z = x
  · have hzx : z = (σ⁻¹ : Equiv.Perm (Fin q)) x := by
      have h' := congrArg (fun t => (σ⁻¹ : Equiv.Perm (Fin q)) t) hxz
      simpa using h'
    rw [if_pos hxz, if_pos hzx]
    norm_num
  · have hzx : z ≠ (σ⁻¹ : Equiv.Perm (Fin q)) x := by
      intro h'
      apply hxz
      have h'' := congrArg σ h'
      simpa using h''
    rw [if_neg hxz, if_neg hzx]
    norm_num

lemma q_sub_trace2_margYZ {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q)) :
    (q : ℝ) - trace2 (margYZ L) (permMatrix σ) = failZY L σ⁻¹ := by
  rw [trace2_margYZ]
  have h := q_sub_indicator_sum hL (fun _ y z => σ z = y)
  rw [h]
  unfold failZY
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  by_cases hyz : σ z = y
  · have hzy : z = (σ⁻¹ : Equiv.Perm (Fin q)) y := by
      have h' := congrArg (fun t => (σ⁻¹ : Equiv.Perm (Fin q)) t) hyz
      simpa using h'
    rw [if_pos hyz, if_pos hzy]
    norm_num
  · have hzy : z ≠ (σ⁻¹ : Equiv.Perm (Fin q)) y := by
      intro h'
      apply hyz
      have h'' := congrArg σ h'
      simpa using h''
    rw [if_neg hyz, if_neg hzy]
    norm_num

lemma trace2_transpose_margXY (L : Fin q → Fin q → Fin q → ℝ)
    (σ : Equiv.Perm (Fin q)) :
    trace2 (fun a b => margXY L b a) (permMatrix σ)
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if σ x = y then (1 : ℝ) else 0) := by
  unfold trace2 margXY permMatrix
  simp_rw [Finset.sum_mul]
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ z : Fin q,
        L b a z * (if σ b = a then (1 : ℝ) else 0))
        = ∑ b : Fin q, ∑ a : Fin q, ∑ z : Fin q,
            L b a z * (if σ b = a then (1 : ℝ) else 0) := Finset.sum_comm

lemma trace2_transpose_margXZ (L : Fin q → Fin q → Fin q → ℝ)
    (σ : Equiv.Perm (Fin q)) :
    trace2 (fun a b => margXZ L b a) (permMatrix σ)
      = ∑ x : Fin q, ∑ y : Fin q, ∑ z : Fin q,
          L x y z * (if σ x = z then (1 : ℝ) else 0) := by
  unfold trace2 margXZ permMatrix
  simp_rw [Finset.sum_mul]
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ y : Fin q,
        L b y a * (if σ b = a then (1 : ℝ) else 0))
        = ∑ b : Fin q, ∑ a : Fin q, ∑ y : Fin q,
            L b y a * (if σ b = a then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ b : Fin q, ∑ y : Fin q, ∑ a : Fin q,
            L b y a * (if σ b = a then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro b _
          exact Finset.sum_comm

lemma q_sub_trace2_transpose_margXY {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q)) :
    (q : ℝ) - trace2 (fun a b => margXY L b a) (permMatrix σ) = failYX L σ := by
  rw [trace2_transpose_margXY]
  have h := q_sub_indicator_sum hL (fun x y _ => σ x = y)
  rw [h]
  unfold failYX
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  by_cases hxy : σ x = y
  · have hyx : y = σ x := hxy.symm
    rw [if_pos hxy, if_pos hyx]
    norm_num
  · have hyx : y ≠ σ x := fun hh => hxy hh.symm
    rw [if_neg hxy, if_neg hyx]
    norm_num

lemma q_sub_trace2_transpose_margXZ {L : Fin q → Fin q → Fin q → ℝ}
    (hL : IsCoupling L) (σ : Equiv.Perm (Fin q)) :
    (q : ℝ) - trace2 (fun a b => margXZ L b a) (permMatrix σ) = failZX L σ := by
  rw [trace2_transpose_margXZ]
  have h := q_sub_indicator_sum hL (fun x _ z => σ x = z)
  rw [h]
  unfold failZX
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro z _
  by_cases hxz : σ x = z
  · have hzx : z = σ x := hxz.symm
    rw [if_pos hxz, if_pos hzx]
    norm_num
  · have hzx : z ≠ σ x := fun hh => hxz hh.symm
    rw [if_neg hxz, if_neg hzx]
    norm_num

lemma exists_birkhoff_trace4_avg
    (U0 U1 U2 U3 : Fin q → Fin q → ℝ)
    (hP : IsCoupling2 (matMul (matMul U1 U2) U3)) :
    ∃ w : Equiv.Perm (Fin q) → ℝ,
      (∀ σ : Equiv.Perm (Fin q), 0 ≤ w σ) ∧
      (∑ σ : Equiv.Perm (Fin q), w σ) = 1 ∧
      (q : ℝ) - trace4 U0 U1 U2 U3
        = ∑ σ : Equiv.Perm (Fin q),
            w σ * ((q : ℝ) - trace2 U0 (permMatrix σ)) := by
  classical
  rcases exists_convex_sum_permMatrix_of_isCoupling2 hP with ⟨w, hw0, hwsum, heq⟩
  refine ⟨w, hw0, hwsum, ?_⟩
  have hPeq : matMul (matMul U1 U2) U3
      = fun a b => ∑ σ : Equiv.Perm (Fin q), w σ * permMatrix σ a b := by
    funext a b
    exact heq a b
  have htr : trace4 U0 U1 U2 U3
      = ∑ σ : Equiv.Perm (Fin q), w σ * trace2 U0 (permMatrix σ) := by
    rw [trace4_eq_trace2_matMul, hPeq, trace2_weighted_sum]
  rw [htr]
  calc
    (q : ℝ) - ∑ σ : Equiv.Perm (Fin q), w σ * trace2 U0 (permMatrix σ)
        = (q : ℝ) * (∑ σ : Equiv.Perm (Fin q), w σ)
            - ∑ σ : Equiv.Perm (Fin q), w σ * trace2 U0 (permMatrix σ) := by
          rw [hwsum, mul_one]
    _ = ∑ σ : Equiv.Perm (Fin q),
          (q * w σ - w σ * trace2 U0 (permMatrix σ)) := by
          rw [Finset.mul_sum, Finset.sum_sub_distrib]
    _ = ∑ σ : Equiv.Perm (Fin q),
          w σ * (q - trace2 U0 (permMatrix σ)) := by
          apply Finset.sum_congr rfl
          intro σ _
          ring

lemma weighted_average_ge_three {ι : Type*} [Fintype ι]
    (w g : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hg : ∀ i, 3 ≤ g i) :
    3 ≤ ∑ i, w i * g i := by
  calc
    (3 : ℝ) = 3 * (∑ i, w i) := by rw [hw1, mul_one]
    _ = ∑ i, 3 * w i := by rw [Finset.mul_sum]
    _ = ∑ i, w i * 3 := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ ≤ ∑ i, w i * g i := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (hg i) (hw0 i)

lemma weighted_average_ge {ι : Type*} [Fintype ι]
    (w g : ι → ℝ) (hw0 : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (b : ℝ) (hg : ∀ i, b ≤ g i) :
    b ≤ ∑ i, w i * g i := by
  calc
    b = b * (∑ i, w i) := by rw [hw1, mul_one]
    _ = ∑ i, b * w i := by rw [Finset.mul_sum]
    _ = ∑ i, w i * b := by
          apply Finset.sum_congr rfl
          intro i _
          ring
    _ ≤ ∑ i, w i * g i := by
          apply Finset.sum_le_sum
          intro i _
          exact mul_le_mul_of_nonneg_left (hg i) (hw0 i)

lemma weighted_three_sum_ge_three
    {ι1 ι2 ι3 : Type*} [Fintype ι1] [Fintype ι2] [Fintype ι3]
    (w1 : ι1 → ℝ) (w2 : ι2 → ℝ) (w3 : ι3 → ℝ)
    (g1 : ι1 → ℝ) (g2 : ι2 → ℝ) (g3 : ι3 → ℝ)
    (hw10 : ∀ i, 0 ≤ w1 i) (hw20 : ∀ i, 0 ≤ w2 i) (hw30 : ∀ i, 0 ≤ w3 i)
    (hw1 : ∑ i, w1 i = 1) (hw2 : ∑ i, w2 i = 1) (hw3 : ∑ i, w3 i = 1)
    (hpoint : ∀ a b c, 3 ≤ g1 a + g2 b + g3 c) :
    3 ≤ (∑ a, w1 a * g1 a) + (∑ b, w2 b * g2 b) + (∑ c, w3 c * g3 c) := by
  classical
  let W : ι1 × ι2 × ι3 → ℝ := fun p => w1 p.1 * w2 p.2.1 * w3 p.2.2
  let G : ι1 × ι2 × ι3 → ℝ := fun p => g1 p.1 + g2 p.2.1 + g3 p.2.2
  have hW0 : ∀ p, 0 ≤ W p := by
    intro p
    dsimp [W]
    exact mul_nonneg (mul_nonneg (hw10 p.1) (hw20 p.2.1)) (hw30 p.2.2)
  have hWsum : ∑ p : ι1 × ι2 × ι3, W p = 1 := by
    dsimp [W]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [hw3]
    simp_rw [mul_one]
    simp_rw [← Finset.mul_sum]
    rw [hw2]
    simp_rw [mul_one]
    rw [hw1]
  have hG : ∀ p, 3 ≤ G p := by
    intro p
    dsimp [G]
    exact hpoint p.1 p.2.1 p.2.2
  have hmain := weighted_average_ge_three W G hW0 hWsum hG
  have hExp : (∑ p : ι1 × ι2 × ι3, W p * G p)
      = (∑ a : ι1, ∑ b : ι2, ∑ c : ι3, w1 a * w2 b * w3 c * g1 a)
        + (∑ a : ι1, ∑ b : ι2, ∑ c : ι3, w1 a * w2 b * w3 c * g2 b)
        + (∑ a : ι1, ∑ b : ι2, ∑ c : ι3, w1 a * w2 b * w3 c * g3 c) := by
    dsimp [W, G]
    simp_rw [Fintype.sum_prod_type]
    simp_rw [mul_add, Finset.sum_add_distrib]
  have hF1 : (∑ a : ι1, ∑ b : ι2, ∑ c : ι3, w1 a * w2 b * w3 c * g1 a)
      = (∑ a, w1 a * g1 a) * (∑ b, w2 b) * (∑ c, w3 c) := by
    symm
    calc
      ((∑ a, w1 a * g1 a) * (∑ b, w2 b)) * (∑ c, w3 c)
          = (∑ a, ∑ b, (w1 a * g1 a) * w2 b) * (∑ c, w3 c) := by
              rw [Fintype.sum_mul_sum]
      _ = ∑ a, ∑ c, (∑ b, (w1 a * g1 a) * w2 b) * w3 c := by
              rw [Fintype.sum_mul_sum]
      _ = ∑ a, ∑ c, ∑ b, ((w1 a * g1 a) * w2 b) * w3 c := by
              simp_rw [Finset.sum_mul]
      _ = ∑ a, ∑ b, ∑ c, ((w1 a * g1 a) * w2 b) * w3 c := by
              apply Finset.sum_congr rfl
              intro a _
              exact Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, w1 a * w2 b * w3 c * g1 a := by
              apply Finset.sum_congr rfl
              intro a _
              apply Finset.sum_congr rfl
              intro b _
              apply Finset.sum_congr rfl
              intro c _
              ring
  have hF2 : (∑ a : ι1, ∑ b : ι2, ∑ c : ι3, w1 a * w2 b * w3 c * g2 b)
      = (∑ a, w1 a) * (∑ b, w2 b * g2 b) * (∑ c, w3 c) := by
    symm
    calc
      ((∑ a, w1 a) * (∑ b, w2 b * g2 b)) * (∑ c, w3 c)
          = (∑ a, ∑ b, w1 a * (w2 b * g2 b)) * (∑ c, w3 c) := by
              rw [Fintype.sum_mul_sum]
      _ = ∑ a, ∑ c, (∑ b, w1 a * (w2 b * g2 b)) * w3 c := by
              rw [Fintype.sum_mul_sum]
      _ = ∑ a, ∑ c, ∑ b, (w1 a * (w2 b * g2 b)) * w3 c := by
              simp_rw [Finset.sum_mul]
      _ = ∑ a, ∑ b, ∑ c, (w1 a * (w2 b * g2 b)) * w3 c := by
              apply Finset.sum_congr rfl
              intro a _
              exact Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, w1 a * w2 b * w3 c * g2 b := by
              apply Finset.sum_congr rfl
              intro a _
              apply Finset.sum_congr rfl
              intro b _
              apply Finset.sum_congr rfl
              intro c _
              ring
  have hF3 : (∑ a : ι1, ∑ b : ι2, ∑ c : ι3, w1 a * w2 b * w3 c * g3 c)
      = (∑ a, w1 a) * (∑ b, w2 b) * (∑ c, w3 c * g3 c) := by
    symm
    calc
      ((∑ a, w1 a) * (∑ b, w2 b)) * (∑ c, w3 c * g3 c)
          = (∑ a, ∑ b, w1 a * w2 b) * (∑ c, w3 c * g3 c) := by
              rw [Fintype.sum_mul_sum]
      _ = ∑ a, ∑ c, (∑ b, w1 a * w2 b) * (w3 c * g3 c) := by
              rw [Fintype.sum_mul_sum]
      _ = ∑ a, ∑ c, ∑ b, (w1 a * w2 b) * (w3 c * g3 c) := by
              simp_rw [Finset.sum_mul]
      _ = ∑ a, ∑ b, ∑ c, (w1 a * w2 b) * (w3 c * g3 c) := by
              apply Finset.sum_congr rfl
              intro a _
              exact Finset.sum_comm
      _ = ∑ a, ∑ b, ∑ c, w1 a * w2 b * w3 c * g3 c := by
              apply Finset.sum_congr rfl
              intro a _
              apply Finset.sum_congr rfl
              intro b _
              apply Finset.sum_congr rfl
              intro c _
              ring
  rw [hExp, hF1, hF2, hF3, hw1, hw2, hw3] at hmain
  simpa using hmain

lemma windowL_ge_three_of_irreducible_zero
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (hL : ∀ v : Fin 4, IsCoupling (L v)) (hI0 : Irreducible (L 0)) :
    3 ≤ windowL L := by
  classical
  let A0 := marginAt L 0 3 1
  let A1 := marginAt L 1 0 2
  let A2 := marginAt L 2 1 3
  let A3 := marginAt L 3 2 0
  let B0 := marginAt L 0 2 1
  let B1 := marginAt L 1 0 3
  let B3 := marginAt L 3 1 2
  let B2 := marginAt L 2 3 0
  let C0 := marginAt L 0 3 2
  let C2 := marginAt L 2 0 1
  let C1 := marginAt L 1 2 3
  let C3 := marginAt L 3 1 0
  have hA1c : IsCoupling2 A1 := by
    dsimp [A1]
    exact marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 2)
      (by decide) (by decide) (by decide)
  have hA2c : IsCoupling2 A2 := by
    dsimp [A2]
    exact marginAt_isCoupling2 hL (v := 2) (pred := 1) (succ := 3)
      (by decide) (by decide) (by decide)
  have hA3c : IsCoupling2 A3 := by
    dsimp [A3]
    exact marginAt_isCoupling2 hL (v := 3) (pred := 2) (succ := 0)
      (by decide) (by decide) (by decide)
  obtain ⟨wA, hwA0, hwAsum, hAeq⟩ :=
    exists_birkhoff_trace4_avg A0 A1 A2 A3
      (isCoupling2_matMul (isCoupling2_matMul hA1c hA2c) hA3c)
  have hAfail : (q : ℝ) - trace4 A0 A1 A2 A3
      = ∑ σ : Equiv.Perm (Fin q), wA σ * failZX (L 0) σ := by
    rw [hAeq]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ := by simpa [A0] using q_sub_trace2_zero_three_one L (hL 0) σ
    rw [hσ]
  have hB1c : IsCoupling2 B1 := by
    dsimp [B1]
    exact marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 3)
      (by decide) (by decide) (by decide)
  have hB3c : IsCoupling2 B3 := by
    dsimp [B3]
    exact marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 2)
      (by decide) (by decide) (by decide)
  have hB2c : IsCoupling2 B2 := by
    dsimp [B2]
    exact marginAt_isCoupling2 hL (v := 2) (pred := 3) (succ := 0)
      (by decide) (by decide) (by decide)
  obtain ⟨wB, hwB0, hwBsum, hBeq⟩ :=
    exists_birkhoff_trace4_avg B0 B1 B3 B2
      (isCoupling2_matMul (isCoupling2_matMul hB1c hB3c) hB2c)
  have hBfail : (q : ℝ) - trace4 B0 B1 B3 B2
      = ∑ σ : Equiv.Perm (Fin q), wB σ * failYX (L 0) σ := by
    rw [hBeq]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ := by simpa [B0] using q_sub_trace2_zero_two_one L (hL 0) σ
    rw [hσ]
  have hC2c : IsCoupling2 C2 := by
    dsimp [C2]
    exact marginAt_isCoupling2 hL (v := 2) (pred := 0) (succ := 1)
      (by decide) (by decide) (by decide)
  have hC1c : IsCoupling2 C1 := by
    dsimp [C1]
    exact marginAt_isCoupling2 hL (v := 1) (pred := 2) (succ := 3)
      (by decide) (by decide) (by decide)
  have hC3c : IsCoupling2 C3 := by
    dsimp [C3]
    exact marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 0)
      (by decide) (by decide) (by decide)
  obtain ⟨wC, hwC0, hwCsum, hCeq⟩ :=
    exists_birkhoff_trace4_avg C0 C2 C1 C3
      (isCoupling2_matMul (isCoupling2_matMul hC2c hC1c) hC3c)
  have hCfail : (q : ℝ) - trace4 C0 C2 C1 C3
      = ∑ σ : Equiv.Perm (Fin q), wC σ * failZY (L 0) σ := by
    rw [hCeq]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ := by simpa [C0] using q_sub_trace2_zero_three_two L (hL 0) σ
    rw [hσ]
  have hWdecomp : windowL L
      = ((q : ℝ) - trace4 A0 A1 A2 A3)
        + ((q : ℝ) - trace4 B0 B1 B3 B2)
        + ((q : ℝ) - trace4 C0 C2 C1 C3) := by
    simp [windowL, quadOriented, A0, A1, A2, A3, B0, B1, B3, B2, C0, C2, C1, C3]
  have hWeq : windowL L
      = (∑ σ : Equiv.Perm (Fin q), wA σ * failZX (L 0) σ)
        + (∑ σ : Equiv.Perm (Fin q), wB σ * failYX (L 0) σ)
        + (∑ σ : Equiv.Perm (Fin q), wC σ * failZY (L 0) σ) := by
    rw [hWdecomp, hAfail, hBfail, hCfail]
  have hpoint : ∀ a b c : Equiv.Perm (Fin q),
      3 ≤ failZX (L 0) a + failYX (L 0) b + failZY (L 0) c := by
    intro a b c
    have hpc := pairFailureCharge_ge_three (hL 0) hI0 a b c
    rwa [pairFailureCharge_eq_fails] at hpc
  have hbound := weighted_three_sum_ge_three wA wB wC
    (failZX (L 0)) (failYX (L 0)) (failZY (L 0))
    hwA0 hwB0 hwC0 hwAsum hwBsum hwCsum hpoint
  rwa [hWeq]

lemma windowL_ge_three_of_irreducible_one
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (hL : ∀ v : Fin 4, IsCoupling (L v)) (hI1 : Irreducible (L 1)) :
    3 ≤ windowL L := by
  classical
  let A0 := marginAt L 0 3 1
  let A1 := marginAt L 1 0 2
  let A2 := marginAt L 2 1 3
  let A3 := marginAt L 3 2 0
  let B0 := marginAt L 0 2 1
  let B1 := marginAt L 1 0 3
  let B3 := marginAt L 3 1 2
  let B2 := marginAt L 2 3 0
  let C0 := marginAt L 0 3 2
  let C2 := marginAt L 2 0 1
  let C1 := marginAt L 1 2 3
  let C3 := marginAt L 3 1 0
  have hA2c : IsCoupling2 A2 := by
    dsimp [A2]
    exact marginAt_isCoupling2 hL (v := 2) (pred := 1) (succ := 3)
      (by decide) (by decide) (by decide)
  have hA3c : IsCoupling2 A3 := by
    dsimp [A3]
    exact marginAt_isCoupling2 hL (v := 3) (pred := 2) (succ := 0)
      (by decide) (by decide) (by decide)
  have hA0c : IsCoupling2 A0 := by
    dsimp [A0]
    exact marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 1)
      (by decide) (by decide) (by decide)
  have hArot : trace4 A0 A1 A2 A3 = trace4 A1 A2 A3 A0 :=
    trace4_rotate_left _ _ _ _
  obtain ⟨wA, hwA0, hwAsum, hAeq⟩ :=
    exists_birkhoff_trace4_avg A1 A2 A3 A0
      (isCoupling2_matMul (isCoupling2_matMul hA2c hA3c) hA0c)
  have hAfail : (q : ℝ) - trace4 A1 A2 A3 A0
      = ∑ σ : Equiv.Perm (Fin q), wA σ * failYX (L 1) σ⁻¹ := by
    rw [hAeq]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ : (q : ℝ) - trace2 A1 (permMatrix σ) = failYX (L 1) σ⁻¹ := by
      dsimp [A1]
      rw [marginAt_one_zero_two]
      exact q_sub_trace2_margXY (hL 1) σ
    rw [hσ]
  have hB3c : IsCoupling2 B3 := by
    dsimp [B3]
    exact marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 2)
      (by decide) (by decide) (by decide)
  have hB2c : IsCoupling2 B2 := by
    dsimp [B2]
    exact marginAt_isCoupling2 hL (v := 2) (pred := 3) (succ := 0)
      (by decide) (by decide) (by decide)
  have hB0c : IsCoupling2 B0 := by
    dsimp [B0]
    exact marginAt_isCoupling2 hL (v := 0) (pred := 2) (succ := 1)
      (by decide) (by decide) (by decide)
  have hBrot : trace4 B0 B1 B3 B2 = trace4 B1 B3 B2 B0 :=
    trace4_rotate_left _ _ _ _
  obtain ⟨wB, hwB0, hwBsum, hBeq⟩ :=
    exists_birkhoff_trace4_avg B1 B3 B2 B0
      (isCoupling2_matMul (isCoupling2_matMul hB3c hB2c) hB0c)
  have hBfail : (q : ℝ) - trace4 B1 B3 B2 B0
      = ∑ σ : Equiv.Perm (Fin q), wB σ * failZX (L 1) σ⁻¹ := by
    rw [hBeq]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ : (q : ℝ) - trace2 B1 (permMatrix σ) = failZX (L 1) σ⁻¹ := by
      dsimp [B1]
      rw [marginAt_one_zero_three]
      exact q_sub_trace2_margXZ (hL 1) σ
    rw [hσ]
  have hC3c : IsCoupling2 C3 := by
    dsimp [C3]
    exact marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 0)
      (by decide) (by decide) (by decide)
  have hC0c : IsCoupling2 C0 := by
    dsimp [C0]
    exact marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 2)
      (by decide) (by decide) (by decide)
  have hC2c : IsCoupling2 C2 := by
    dsimp [C2]
    exact marginAt_isCoupling2 hL (v := 2) (pred := 0) (succ := 1)
      (by decide) (by decide) (by decide)
  have hCrot : trace4 C0 C2 C1 C3 = trace4 C1 C3 C0 C2 := by
    rw [trace4_rotate_left, trace4_rotate_left]
  obtain ⟨wC, hwC0, hwCsum, hCeq⟩ :=
    exists_birkhoff_trace4_avg C1 C3 C0 C2
      (isCoupling2_matMul (isCoupling2_matMul hC3c hC0c) hC2c)
  have hCfail : (q : ℝ) - trace4 C1 C3 C0 C2
      = ∑ σ : Equiv.Perm (Fin q), wC σ * failZY (L 1) σ⁻¹ := by
    rw [hCeq]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ : (q : ℝ) - trace2 C1 (permMatrix σ) = failZY (L 1) σ⁻¹ := by
      dsimp [C1]
      rw [marginAt_one_two_three]
      exact q_sub_trace2_margYZ (hL 1) σ
    rw [hσ]
  have hWdecomp : windowL L
      = ((q : ℝ) - trace4 A1 A2 A3 A0)
        + ((q : ℝ) - trace4 B1 B3 B2 B0)
        + ((q : ℝ) - trace4 C1 C3 C0 C2) := by
    rw [show windowL L
      = ((q : ℝ) - trace4 A0 A1 A2 A3)
        + ((q : ℝ) - trace4 B0 B1 B3 B2)
        + ((q : ℝ) - trace4 C0 C2 C1 C3) by
      simp [windowL, quadOriented, A0, A1, A2, A3, B0, B1, B3, B2, C0, C2, C1, C3]]
    rw [hArot, hBrot, hCrot]
  have hWeq : windowL L
      = (∑ σ : Equiv.Perm (Fin q), wA σ * failYX (L 1) σ⁻¹)
        + (∑ σ : Equiv.Perm (Fin q), wB σ * failZX (L 1) σ⁻¹)
        + (∑ σ : Equiv.Perm (Fin q), wC σ * failZY (L 1) σ⁻¹) := by
    rw [hWdecomp, hAfail, hBfail, hCfail]
  have hpoint : ∀ a b c : Equiv.Perm (Fin q),
      3 ≤ failYX (L 1) a⁻¹ + failZX (L 1) b⁻¹ + failZY (L 1) c⁻¹ := by
    intro a b c
    have hpc := pairFailureCharge_ge_three (hL 1) hI1 b⁻¹ a⁻¹ c⁻¹
    rw [pairFailureCharge_eq_fails] at hpc
    linarith
  have hbound := weighted_three_sum_ge_three wA wB wC
    (fun σ : Equiv.Perm (Fin q) => failYX (L 1) σ⁻¹)
    (fun σ : Equiv.Perm (Fin q) => failZX (L 1) σ⁻¹)
    (fun σ : Equiv.Perm (Fin q) => failZY (L 1) σ⁻¹)
    hwA0 hwB0 hwC0 hwAsum hwBsum hwCsum hpoint
  rwa [hWeq]

lemma windowL_ge_three_of_irreducible_two
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (hL : ∀ v : Fin 4, IsCoupling (L v)) (hI2 : Irreducible (L 2)) :
    3 ≤ windowL L := by
  classical
  let A0 := marginAt L 0 3 1
  let A1 := marginAt L 1 0 2
  let A2 := marginAt L 2 1 3
  let A3 := marginAt L 3 2 0
  let B0 := marginAt L 0 2 1
  let B1 := marginAt L 1 0 3
  let B3 := marginAt L 3 1 2
  let B2 := marginAt L 2 3 0
  let C0 := marginAt L 0 3 2
  let C2 := marginAt L 2 0 1
  let C1 := marginAt L 1 2 3
  let C3 := marginAt L 3 1 0
  have hA3c : IsCoupling2 A3 := by
    dsimp [A3]
    exact marginAt_isCoupling2 hL (v := 3) (pred := 2) (succ := 0)
      (by decide) (by decide) (by decide)
  have hA0c : IsCoupling2 A0 := by
    dsimp [A0]
    exact marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 1)
      (by decide) (by decide) (by decide)
  have hA1c : IsCoupling2 A1 := by
    dsimp [A1]
    exact marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 2)
      (by decide) (by decide) (by decide)
  have hArot : trace4 A0 A1 A2 A3 = trace4 A2 A3 A0 A1 := by
    rw [trace4_rotate_left, trace4_rotate_left]
  obtain ⟨wA, hwA0, hwAsum, hAeq⟩ :=
    exists_birkhoff_trace4_avg A2 A3 A0 A1
      (isCoupling2_matMul (isCoupling2_matMul hA3c hA0c) hA1c)
  have hAfail : (q : ℝ) - trace4 A2 A3 A0 A1
      = ∑ σ : Equiv.Perm (Fin q), wA σ * failZY (L 2) σ⁻¹ := by
    rw [hAeq]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ : (q : ℝ) - trace2 A2 (permMatrix σ) = failZY (L 2) σ⁻¹ := by
      dsimp [A2]
      rw [marginAt_two_one_three]
      exact q_sub_trace2_margYZ (hL 2) σ
    rw [hσ]
  have hB0c : IsCoupling2 B0 := by
    dsimp [B0]
    exact marginAt_isCoupling2 hL (v := 0) (pred := 2) (succ := 1)
      (by decide) (by decide) (by decide)
  have hB1c : IsCoupling2 B1 := by
    dsimp [B1]
    exact marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 3)
      (by decide) (by decide) (by decide)
  have hB3c : IsCoupling2 B3 := by
    dsimp [B3]
    exact marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 2)
      (by decide) (by decide) (by decide)
  have hBrot : trace4 B0 B1 B3 B2 = trace4 B2 B0 B1 B3 := by
    rw [trace4_rotate_left, trace4_rotate_left, trace4_rotate_left]
  obtain ⟨wB, hwB0, hwBsum, hBeq⟩ :=
    exists_birkhoff_trace4_avg B2 B0 B1 B3
      (isCoupling2_matMul (isCoupling2_matMul hB0c hB1c) hB3c)
  have hBfail : (q : ℝ) - trace4 B2 B0 B1 B3
      = ∑ σ : Equiv.Perm (Fin q), wB σ * failZX (L 2) σ := by
    rw [hBeq]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ : (q : ℝ) - trace2 B2 (permMatrix σ) = failZX (L 2) σ := by
      dsimp [B2]
      rw [marginAt_two_three_zero]
      exact q_sub_trace2_transpose_margXZ (hL 2) σ
    rw [hσ]
  have hC1c : IsCoupling2 C1 := by
    dsimp [C1]
    exact marginAt_isCoupling2 hL (v := 1) (pred := 2) (succ := 3)
      (by decide) (by decide) (by decide)
  have hC3c : IsCoupling2 C3 := by
    dsimp [C3]
    exact marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 0)
      (by decide) (by decide) (by decide)
  have hC0c : IsCoupling2 C0 := by
    dsimp [C0]
    exact marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 2)
      (by decide) (by decide) (by decide)
  have hCrot : trace4 C0 C2 C1 C3 = trace4 C2 C1 C3 C0 :=
    trace4_rotate_left _ _ _ _
  obtain ⟨wC, hwC0, hwCsum, hCeq⟩ :=
    exists_birkhoff_trace4_avg C2 C1 C3 C0
      (isCoupling2_matMul (isCoupling2_matMul hC1c hC3c) hC0c)
  have hCfail : (q : ℝ) - trace4 C2 C1 C3 C0
      = ∑ σ : Equiv.Perm (Fin q), wC σ * failYX (L 2) σ⁻¹ := by
    rw [hCeq]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ : (q : ℝ) - trace2 C2 (permMatrix σ) = failYX (L 2) σ⁻¹ := by
      dsimp [C2]
      rw [marginAt_two_zero_one]
      exact q_sub_trace2_margXY (hL 2) σ
    rw [hσ]
  have hWdecomp : windowL L
      = ((q : ℝ) - trace4 A2 A3 A0 A1)
        + ((q : ℝ) - trace4 B2 B0 B1 B3)
        + ((q : ℝ) - trace4 C2 C1 C3 C0) := by
    rw [show windowL L
      = ((q : ℝ) - trace4 A0 A1 A2 A3)
        + ((q : ℝ) - trace4 B0 B1 B3 B2)
        + ((q : ℝ) - trace4 C0 C2 C1 C3) by
      simp [windowL, quadOriented, A0, A1, A2, A3, B0, B1, B3, B2, C0, C2, C1, C3]]
    rw [hArot, hBrot, hCrot]
  have hWeq : windowL L
      = (∑ σ : Equiv.Perm (Fin q), wA σ * failZY (L 2) σ⁻¹)
        + (∑ σ : Equiv.Perm (Fin q), wB σ * failZX (L 2) σ)
        + (∑ σ : Equiv.Perm (Fin q), wC σ * failYX (L 2) σ⁻¹) := by
    rw [hWdecomp, hAfail, hBfail, hCfail]
  have hpoint : ∀ a b c : Equiv.Perm (Fin q),
      3 ≤ failZY (L 2) a⁻¹ + failZX (L 2) b + failYX (L 2) c⁻¹ := by
    intro a b c
    have hpc := pairFailureCharge_ge_three (hL 2) hI2 b c⁻¹ a⁻¹
    rw [pairFailureCharge_eq_fails] at hpc
    linarith
  have hbound := weighted_three_sum_ge_three wA wB wC
    (fun σ : Equiv.Perm (Fin q) => failZY (L 2) σ⁻¹)
    (failZX (L 2))
    (fun σ : Equiv.Perm (Fin q) => failYX (L 2) σ⁻¹)
    hwA0 hwB0 hwC0 hwAsum hwBsum hwCsum hpoint
  rwa [hWeq]

lemma windowL_ge_three_of_irreducible_three
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (hL : ∀ v : Fin 4, IsCoupling (L v)) (hI3 : Irreducible (L 3)) :
    3 ≤ windowL L := by
  classical
  let A0 := marginAt L 0 3 1
  let A1 := marginAt L 1 0 2
  let A2 := marginAt L 2 1 3
  let A3 := marginAt L 3 2 0
  let B0 := marginAt L 0 2 1
  let B1 := marginAt L 1 0 3
  let B3 := marginAt L 3 1 2
  let B2 := marginAt L 2 3 0
  let C0 := marginAt L 0 3 2
  let C2 := marginAt L 2 0 1
  let C1 := marginAt L 1 2 3
  let C3 := marginAt L 3 1 0
  have hA0c : IsCoupling2 A0 := by
    dsimp [A0]
    exact marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 1)
      (by decide) (by decide) (by decide)
  have hA1c : IsCoupling2 A1 := by
    dsimp [A1]
    exact marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 2)
      (by decide) (by decide) (by decide)
  have hA2c : IsCoupling2 A2 := by
    dsimp [A2]
    exact marginAt_isCoupling2 hL (v := 2) (pred := 1) (succ := 3)
      (by decide) (by decide) (by decide)
  have hArot : trace4 A0 A1 A2 A3 = trace4 A3 A0 A1 A2 := by
    rw [trace4_rotate_left, trace4_rotate_left, trace4_rotate_left]
  obtain ⟨wA, hwA0, hwAsum, hAeq⟩ :=
    exists_birkhoff_trace4_avg A3 A0 A1 A2
      (isCoupling2_matMul (isCoupling2_matMul hA0c hA1c) hA2c)
  have hAfail : (q : ℝ) - trace4 A3 A0 A1 A2
      = ∑ σ : Equiv.Perm (Fin q), wA σ * failZX (L 3) σ := by
    rw [hAeq]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ : (q : ℝ) - trace2 A3 (permMatrix σ) = failZX (L 3) σ := by
      dsimp [A3]
      rw [marginAt_three_two_zero]
      exact q_sub_trace2_transpose_margXZ (hL 3) σ
    rw [hσ]
  have hB2c : IsCoupling2 B2 := by
    dsimp [B2]
    exact marginAt_isCoupling2 hL (v := 2) (pred := 3) (succ := 0)
      (by decide) (by decide) (by decide)
  have hB0c : IsCoupling2 B0 := by
    dsimp [B0]
    exact marginAt_isCoupling2 hL (v := 0) (pred := 2) (succ := 1)
      (by decide) (by decide) (by decide)
  have hB1c : IsCoupling2 B1 := by
    dsimp [B1]
    exact marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 3)
      (by decide) (by decide) (by decide)
  have hBrot : trace4 B0 B1 B3 B2 = trace4 B3 B2 B0 B1 := by
    rw [trace4_rotate_left, trace4_rotate_left]
  obtain ⟨wB, hwB0, hwBsum, hBeq⟩ :=
    exists_birkhoff_trace4_avg B3 B2 B0 B1
      (isCoupling2_matMul (isCoupling2_matMul hB2c hB0c) hB1c)
  have hBfail : (q : ℝ) - trace4 B3 B2 B0 B1
      = ∑ σ : Equiv.Perm (Fin q), wB σ * failZY (L 3) σ⁻¹ := by
    rw [hBeq]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ : (q : ℝ) - trace2 B3 (permMatrix σ) = failZY (L 3) σ⁻¹ := by
      dsimp [B3]
      rw [marginAt_three_one_two]
      exact q_sub_trace2_margYZ (hL 3) σ
    rw [hσ]
  have hC0c : IsCoupling2 C0 := by
    dsimp [C0]
    exact marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 2)
      (by decide) (by decide) (by decide)
  have hC2c : IsCoupling2 C2 := by
    dsimp [C2]
    exact marginAt_isCoupling2 hL (v := 2) (pred := 0) (succ := 1)
      (by decide) (by decide) (by decide)
  have hC1c : IsCoupling2 C1 := by
    dsimp [C1]
    exact marginAt_isCoupling2 hL (v := 1) (pred := 2) (succ := 3)
      (by decide) (by decide) (by decide)
  have hCrot : trace4 C0 C2 C1 C3 = trace4 C3 C0 C2 C1 := by
    rw [trace4_rotate_left, trace4_rotate_left, trace4_rotate_left]
  obtain ⟨wC, hwC0, hwCsum, hCeq⟩ :=
    exists_birkhoff_trace4_avg C3 C0 C2 C1
      (isCoupling2_matMul (isCoupling2_matMul hC0c hC2c) hC1c)
  have hCfail : (q : ℝ) - trace4 C3 C0 C2 C1
      = ∑ σ : Equiv.Perm (Fin q), wC σ * failYX (L 3) σ := by
    rw [hCeq]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ : (q : ℝ) - trace2 C3 (permMatrix σ) = failYX (L 3) σ := by
      dsimp [C3]
      rw [marginAt_three_one_zero]
      exact q_sub_trace2_transpose_margXY (hL 3) σ
    rw [hσ]
  have hWdecomp : windowL L
      = ((q : ℝ) - trace4 A3 A0 A1 A2)
        + ((q : ℝ) - trace4 B3 B2 B0 B1)
        + ((q : ℝ) - trace4 C3 C0 C2 C1) := by
    rw [show windowL L
      = ((q : ℝ) - trace4 A0 A1 A2 A3)
        + ((q : ℝ) - trace4 B0 B1 B3 B2)
        + ((q : ℝ) - trace4 C0 C2 C1 C3) by
      simp [windowL, quadOriented, A0, A1, A2, A3, B0, B1, B3, B2, C0, C2, C1, C3]]
    rw [hArot, hBrot, hCrot]
  have hWeq : windowL L
      = (∑ σ : Equiv.Perm (Fin q), wA σ * failZX (L 3) σ)
        + (∑ σ : Equiv.Perm (Fin q), wB σ * failZY (L 3) σ⁻¹)
        + (∑ σ : Equiv.Perm (Fin q), wC σ * failYX (L 3) σ) := by
    rw [hWdecomp, hAfail, hBfail, hCfail]
  have hpoint : ∀ a b c : Equiv.Perm (Fin q),
      3 ≤ failZX (L 3) a + failZY (L 3) b⁻¹ + failYX (L 3) c := by
    intro a b c
    have hpc := pairFailureCharge_ge_three (hL 3) hI3 a c b⁻¹
    rw [pairFailureCharge_eq_fails] at hpc
    linarith
  have hbound := weighted_three_sum_ge_three wA wB wC
    (failZX (L 3))
    (fun σ : Equiv.Perm (Fin q) => failZY (L 3) σ⁻¹)
    (failYX (L 3))
    hwA0 hwB0 hwC0 hwAsum hwBsum hwCsum hpoint
  rwa [hWeq]

lemma windowL_ge_three_of_exists_irreducible
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (hL : ∀ v : Fin 4, IsCoupling (L v))
    (hex : ∃ v : Fin 4, Irreducible (L v)) :
    3 ≤ windowL L := by
  rcases hex with ⟨v, hv⟩
  fin_cases v
  · exact windowL_ge_three_of_irreducible_zero L hL hv
  · exact windowL_ge_three_of_irreducible_one L hL hv
  · exact windowL_ge_three_of_irreducible_two L hL hv
  · exact windowL_ge_three_of_irreducible_three L hL hv

lemma affine_finset_convex_ge {ι : Type*}
    (f : (Fin q → Fin q → Fin q → ℝ) → ℝ)
    (hf : ∀ (t s : ℝ) (A B : Fin q → Fin q → Fin q → ℝ), t + s = 1 →
      f (fun x y z => t * A x y z + s * B x y z) = t * f A + s * f B)
    (S : Finset ι) (w : ι → ℝ) (A : ι → Fin q → Fin q → Fin q → ℝ)
    (hw0 : ∀ i ∈ S, 0 ≤ w i) (hw1 : ∑ i ∈ S, w i = 1)
    (hA : ∀ i ∈ S, 3 ≤ f (A i)) :
    3 ≤ f (fun x y z => ∑ i ∈ S, w i * A i x y z) := by
  classical
  have main : ∀ (T : Finset ι) (w : ι → ℝ),
      (∀ i ∈ T, 0 ≤ w i) → (∑ i ∈ T, w i = 1) →
      (∀ i ∈ T, 3 ≤ f (A i)) →
      3 ≤ f (fun x y z => ∑ i ∈ T, w i * A i x y z) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
        intro w hw0 hw1 hA
        simp at hw1
    | insert a s ha ih =>
        intro w hw0 hw1 hA
        rw [Finset.sum_insert ha] at hw1
        have hwa0 : 0 ≤ w a := hw0 a (by simp)
        have hws0 : ∀ i ∈ s, 0 ≤ w i := fun i hi => hw0 i (by simp [hi])
        have hwsum_nonneg : 0 ≤ ∑ i ∈ s, w i :=
          Finset.sum_nonneg hws0
        have hws_sum : w a + (∑ i ∈ s, w i) = 1 := hw1
        by_cases hwa : w a = 1
        · have hsum0 : (∑ i ∈ s, w i) = 0 := by linarith
          have hzero : ∀ i ∈ s, w i = 0 := by
            intro i hi
            have hwi_le : w i ≤ ∑ j ∈ s, w j :=
              Finset.single_le_sum (fun j hj => hws0 j hj) hi
            linarith [hws0 i hi]
          have hfun : (fun x y z => ∑ i ∈ insert a s, w i * A i x y z)
              = A a := by
            funext x y z
            rw [Finset.sum_insert ha]
            have hzeroA : (∑ i ∈ s, w i * A i x y z) = 0 := by
              apply Finset.sum_eq_zero
              intro i hi
              rw [hzero i hi, zero_mul]
            simp [hwa, hzeroA]
          rw [hfun]
          exact hA a (by simp)
        · have hwa_lt : w a < 1 := lt_of_le_of_ne (by linarith) hwa
          let W : ℝ := 1 - w a
          have hWpos : 0 < W := by dsimp [W]; linarith
          have hWsum : (∑ i ∈ s, w i) = W := by dsimp [W]; linarith
          let w' : ι → ℝ := fun i => w i / W
          have hw'0 : ∀ i ∈ s, 0 ≤ w' i := by
            intro i hi
            exact div_nonneg (hws0 i hi) (le_of_lt hWpos)
          have hw'1 : (∑ i ∈ s, w' i) = 1 := by
            dsimp [w']
            rw [← Finset.sum_div, hWsum]
            exact div_self hWpos.ne'
          have hbound_s := ih w' hw'0 hw'1 (fun i hi => hA i (by simp [hi]))
          let B : Fin q → Fin q → Fin q → ℝ :=
            fun x y z => ∑ i ∈ s, w' i * A i x y z
          have hB : 3 ≤ f B := hbound_s
          have hcomb : (fun x y z => ∑ i ∈ insert a s, w i * A i x y z)
              = fun x y z => w a * A a x y z + W * B x y z := by
            funext x y z
            rw [Finset.sum_insert ha]
            congr 1
            dsimp [B, w']
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            have hWi : W ≠ 0 := hWpos.ne'
            field_simp [hWi]
          calc
            3 = w a * 3 + W * 3 := by
              have hsum_one : w a + W = 1 := by dsimp [W]; ring
              calc
                3 = (w a + W) * 3 := by rw [hsum_one]; ring
                _ = w a * 3 + W * 3 := by ring
            _ ≤ w a * f (A a) + W * f B := by
              gcongr
              · exact hA a (by simp)
            _ = f (fun x y z => w a * A a x y z + W * B x y z) := by
              rw [hf (w a) W (A a) B (by dsimp [W]; ring)]
            _ = f (fun x y z => ∑ i ∈ insert a s, w i * A i x y z) := by
              rw [← hcomb]
  exact main S w hw0 hw1 hA

def AtomicM (M : Fin q → Fin q → Fin q → ℝ) : Prop :=
  (∃ p r : Equiv.Perm (Fin q), M = matchingArray p r)
    ∨ (IsCoupling M ∧ Irreducible M)

noncomputable def fixedCount (π : Equiv.Perm (Fin q)) : ℕ :=
  (Finset.univ.filter (fun x : Fin q => π x = x)).card

noncomputable def movedCount (π : Equiv.Perm (Fin q)) : ℕ :=
  (Finset.univ.filter (fun x : Fin q => π x ≠ x)).card

lemma fixedCount_add_movedCount (π : Equiv.Perm (Fin q)) :
    fixedCount π + movedCount π = q := by
  classical
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin q))) (p := fun x : Fin q => π x = x)
  simpa [fixedCount, movedCount, ne_eq] using h

lemma movedCount_ne_one (π : Equiv.Perm (Fin q)) : movedCount π ≠ 1 := by
  classical
  intro h
  rcases Finset.card_eq_one.mp h with ⟨x, hxeq⟩
  have hxm : x ∈ (Finset.univ.filter (fun y : Fin q => π y ≠ y)) := by
    rw [hxeq]
    simp
  have hx : π x ≠ x := (Finset.mem_filter.mp hxm).2
  let y : Fin q := π x
  have hyx : y ≠ x := hx
  have hym : y ∈ (Finset.univ.filter (fun z : Fin q => π z ≠ z)) := by
    apply Finset.mem_filter.mpr
    constructor
    · simp
    · intro hyy
      apply hyx
      apply π.injective
      simpa [y] using hyy
  have hy : y ∈ ({x} : Finset (Fin q)) := by
    rw [← hxeq]
    exact hym
  simp at hy
  exact hyx hy

lemma movedCount_eq_supportFinset_card (π : Equiv.Perm (Fin q)) :
    movedCount π = π.supportFinset.card := by
  unfold movedCount
  congr 1

lemma movedCount_conj (σ τ : Equiv.Perm (Fin q)) :
    movedCount (σ * τ * σ⁻¹) = movedCount τ := by
  rw [movedCount_eq_supportFinset_card, movedCount_eq_supportFinset_card]
  exact Equiv.Perm.card_supportFinset_conj

lemma movedCount_inv (τ : Equiv.Perm (Fin q)) :
    movedCount τ⁻¹ = movedCount τ := by
  have hsup : (τ⁻¹).supportFinset = τ.supportFinset := by
    simpa using Equiv.Perm.supportFinset_inv τ
  calc
    movedCount τ⁻¹ = (τ⁻¹).supportFinset.card :=
      movedCount_eq_supportFinset_card _
    _ = τ.supportFinset.card := by rw [hsup]
    _ = movedCount τ := (movedCount_eq_supportFinset_card τ).symm

lemma eq_of_mul_inv_eq_one {G : Type*} [Group G] {x y : G}
    (h : x * y⁻¹ = 1) : x = y := by
  calc
    x = x * 1 := by group
    _ = x * (y⁻¹ * y) := by group
    _ = (x * y⁻¹) * y := by group
    _ = 1 * y := by rw [h]
    _ = y := by group

lemma multiset_exists_odd_of_sum_odd (s : Multiset ℕ) (h : Odd s.sum) :
    ∃ n ∈ s, Odd n := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
      by_cases ha : Odd a
      · exact ⟨a, by simp, ha⟩
      · have hae : Even a := Nat.not_odd_iff_even.mp ha
        obtain ⟨k, hk⟩ := hae
        rw [Multiset.sum_cons, hk] at h
        obtain ⟨m, hm⟩ := h
        have hsodd : Odd s.sum := ⟨m - k, by omega⟩
        rcases ih hsodd with ⟨n, hn, hno⟩
        exact ⟨n, by simp [hn], hno⟩

lemma odd_derangement_square_moved_ge_three
    {π : Equiv.Perm (Fin q)} (hqodd : Odd q) (hfix : fixedCount π = 0) :
    3 ≤ movedCount (π ^ 2) := by
  classical
  have hmovedq : movedCount π = q := by
    have h := fixedCount_add_movedCount π
    omega
  have hsum : π.cycleType.sum = q := by
    rw [π.sum_cycleType, ← movedCount_eq_supportFinset_card, hmovedq]
  have hoddSum : Odd π.cycleType.sum := by simpa [hsum] using hqodd
  rcases multiset_exists_odd_of_sum_odd π.cycleType hoddSum with ⟨n, hnmem, hnodd⟩
  have hn2 := Equiv.Perm.two_le_of_mem_cycleType (σ := π) hnmem
  have hn3 : 3 ≤ n := by
    rcases hnodd with ⟨k, hk⟩
    omega
  rcases Equiv.Perm.mem_cycleType_iff.mp hnmem with ⟨c, τ, hσ, hdisj, hc, hcard⟩
  have hτfix : ∀ x ∈ c.supportFinset, τ x = x := by
    intro x hx
    have hnot : x ∉ τ.supportFinset := by
      have hd := hdisj.disjoint_supportFinset
      rw [Finset.disjoint_left] at hd
      exact hd hx
    exact (not_ne_iff.mp (by simpa [Equiv.Perm.mem_supportFinset_iff] using hnot))
  have hc2supp : (c ^ 2).supportFinset = c.supportFinset := by
    apply hc.supportFinset_pow_of_pos_of_lt_orderOf (n := 2)
    · norm_num
    · rw [hc.orderOf, hcard]
      omega
  have hcomm : Commute c τ := hdisj.commute
  have hσ2 : (π ^ 2) = c ^ 2 * τ ^ 2 := by
    rw [hσ]
    have hcomm' : τ * c = c * τ := hcomm.symm
    calc
      (c * τ) ^ 2 = c * (τ * c) * τ := by simp [pow_two, mul_assoc]
      _ = c * (c * τ) * τ := by rw [hcomm']
      _ = c ^ 2 * τ ^ 2 := by simp [pow_two, mul_assoc]
  have hsub : c.supportFinset ⊆ (π ^ 2).supportFinset := by
    intro x hxc
    have hc2xne : (c ^ 2) x ≠ x := by
      have hx2 : x ∈ (c ^ 2).supportFinset := by simpa [hc2supp] using hxc
      exact (Equiv.Perm.mem_supportFinset_iff).mp hx2
    have hτ2x : (τ ^ 2) x = x := by
      rw [pow_two, Equiv.Perm.mul_apply, hτfix x hxc, hτfix x hxc]
    have hπ2x : (π ^ 2) x = (c ^ 2) x := by
      rw [hσ2, Equiv.Perm.mul_apply, hτ2x]
    rw [Equiv.Perm.mem_supportFinset_iff, hπ2x]
    exact hc2xne
  have hcardle : c.supportFinset.card ≤ (π ^ 2).supportFinset.card :=
    Finset.card_le_card hsub
  rw [movedCount_eq_supportFinset_card]
  calc
    3 ≤ n := hn3
    _ = c.supportFinset.card := hcard.symm
    _ ≤ (π ^ 2).supportFinset.card := hcardle
    _ = movedCount (π ^ 2) := (movedCount_eq_supportFinset_card (π ^ 2)).symm

lemma matching_cycle_case12
    (a b c d e f g h : Equiv.Perm (Fin q))
    (hpi1 : h⁻¹ * (f * e⁻¹) * c * b⁻¹ = 1)
    (hpi2 : f⁻¹ * (h * g⁻¹) * d * a⁻¹ = 1)
    (hqodd : Odd q) (hfix : fixedCount (e⁻¹ * c * a⁻¹) = 0) :
    3 ≤ movedCount (g⁻¹ * (d * c⁻¹) * e * a * b⁻¹) := by
  classical
  have hh : h = f * e⁻¹ * c * b⁻¹ := by
    calc
      h = h * 1 := by group
      _ = h * (h⁻¹ * (f * e⁻¹) * c * b⁻¹) := by rw [hpi1]
      _ = f * e⁻¹ * c * b⁻¹ := by group
  have h2' : e⁻¹ * c * b⁻¹ * g⁻¹ * d * a⁻¹ = 1 := by
    have h2 := hpi2
    rw [hh] at h2
    simpa [mul_assoc] using h2
  have hRL : (d * a⁻¹) * (e⁻¹ * c * b⁻¹) * g⁻¹ = 1 := by
    calc
      (d * a⁻¹) * (e⁻¹ * c * b⁻¹) * g⁻¹
          = (d * a⁻¹) * (e⁻¹ * c * b⁻¹ * g⁻¹ * d * a⁻¹) * (d * a⁻¹)⁻¹ := by
              group
      _ = (d * a⁻¹) * 1 * (d * a⁻¹)⁻¹ := by rw [h2']
      _ = 1 := by group
  have hg : g = (d * a⁻¹) * (e⁻¹ * c * b⁻¹) := by
    exact (eq_of_mul_inv_eq_one hRL).symm
  let t : Equiv.Perm (Fin q) := e⁻¹ * c * a⁻¹
  have hpi3eq : g⁻¹ * (d * c⁻¹) * e * a * b⁻¹
      = (b * a⁻¹) * (t * t)⁻¹ * (b * a⁻¹)⁻¹ := by
    rw [hg]
    dsimp [t]
    group
  have hthree : 3 ≤ movedCount (t * t) := by
    simpa [t, pow_two] using odd_derangement_square_moved_ge_three (π := t) hqodd hfix
  calc
    3 ≤ movedCount (t * t) := hthree
    _ = movedCount ((t * t)⁻¹) := (movedCount_inv (t * t)).symm
    _ = movedCount ((b * a⁻¹) * (t * t)⁻¹ * (b * a⁻¹)⁻¹) := by
          rw [movedCount_conj]
    _ = movedCount (g⁻¹ * (d * c⁻¹) * e * a * b⁻¹) := by rw [hpi3eq]

lemma matching_cycle_case13
    (a b c d e f g h : Equiv.Perm (Fin q))
    (hpi1 : h⁻¹ * (f * e⁻¹) * c * b⁻¹ = 1)
    (hpi3 : g⁻¹ * (d * c⁻¹) * e * a * b⁻¹ = 1)
    (hqodd : Odd q) (hfix : fixedCount (e⁻¹ * c * a⁻¹) = 0) :
    3 ≤ movedCount (f⁻¹ * (h * g⁻¹) * d * a⁻¹) := by
  classical
  have hh : h = f * e⁻¹ * c * b⁻¹ := by
    calc
      h = h * 1 := by group
      _ = h * (h⁻¹ * (f * e⁻¹) * c * b⁻¹) := by rw [hpi1]
      _ = f * e⁻¹ * c * b⁻¹ := by group
  have hg : g = d * c⁻¹ * e * a * b⁻¹ := by
    calc
      g = g * 1 := by group
      _ = g * (g⁻¹ * (d * c⁻¹) * e * a * b⁻¹) := by rw [hpi3]
      _ = d * c⁻¹ * e * a * b⁻¹ := by group
  let t : Equiv.Perm (Fin q) := e⁻¹ * c * a⁻¹
  have hpi2eq : f⁻¹ * (h * g⁻¹) * d * a⁻¹ = t * t := by
    rw [hh, hg]
    dsimp [t]
    group
  have hthree : 3 ≤ movedCount (t * t) := by
    simpa [t, pow_two] using odd_derangement_square_moved_ge_three (π := t) hqodd hfix
  calc
    3 ≤ movedCount (t * t) := hthree
    _ = movedCount (f⁻¹ * (h * g⁻¹) * d * a⁻¹) := by rw [hpi2eq]

lemma matching_cycle_case23
    (a b c d e f g h : Equiv.Perm (Fin q))
    (hpi2 : f⁻¹ * (h * g⁻¹) * d * a⁻¹ = 1)
    (hpi3 : g⁻¹ * (d * c⁻¹) * e * a * b⁻¹ = 1)
    (hqodd : Odd q) (hfix : fixedCount (e⁻¹ * c * a⁻¹) = 0) :
    3 ≤ movedCount (h⁻¹ * (f * e⁻¹) * c * b⁻¹) := by
  classical
  have hg : g = d * c⁻¹ * e * a * b⁻¹ := by
    calc
      g = g * 1 := by group
      _ = g * (g⁻¹ * (d * c⁻¹) * e * a * b⁻¹) := by rw [hpi3]
      _ = d * c⁻¹ * e * a * b⁻¹ := by group
  have hh2 : h = f * a * d⁻¹ * g := by
    calc
      h = f * (f⁻¹ * h) := by group
      _ = f * ((f⁻¹ * (h * g⁻¹) * d * a⁻¹) * (a * d⁻¹ * g)) := by group
      _ = f * (1 * (a * d⁻¹ * g)) := by rw [hpi2]
      _ = f * a * d⁻¹ * g := by group
  have hh : h = f * a * c⁻¹ * e * a * b⁻¹ := by
    rw [hh2, hg]
    group
  let t : Equiv.Perm (Fin q) := e⁻¹ * c * a⁻¹
  have hpi1eq : h⁻¹ * (f * e⁻¹) * c * b⁻¹
      = (b * a⁻¹) * (t * t) * (b * a⁻¹)⁻¹ := by
    rw [hh]
    dsimp [t]
    group
  have hthree : 3 ≤ movedCount (t * t) := by
    simpa [t, pow_two] using odd_derangement_square_moved_ge_three (π := t) hqodd hfix
  calc
    3 ≤ movedCount (t * t) := hthree
    _ = movedCount ((b * a⁻¹) * (t * t) * (b * a⁻¹)⁻¹) := by
          rw [movedCount_conj]
    _ = movedCount (h⁻¹ * (f * e⁻¹) * c * b⁻¹) := by rw [hpi1eq]

lemma q_sub_fixedCount_eq_movedCount (π : Equiv.Perm (Fin q)) :
    (q : ℝ) - (fixedCount π : ℝ) = (movedCount π : ℝ) := by
  have h := fixedCount_add_movedCount π
  have hcast : (fixedCount π : ℝ) + (movedCount π : ℝ) = (q : ℝ) := by
    exact_mod_cast h
  linarith

lemma eq_one_of_movedCount_eq_zero {π : Equiv.Perm (Fin q)}
    (h : movedCount π = 0) : π = 1 := by
  have hsupp : π.supportFinset = ∅ := by
    apply Finset.card_eq_zero.mp
    rwa [← movedCount_eq_supportFinset_card]
  exact Equiv.Perm.supportFinset_eq_empty_iff.mp hsupp

lemma margXY_matchingArray (p r : Equiv.Perm (Fin q)) :
    margXY (matchingArray p r) = permMatrix p := by
  funext x y
  unfold margXY matchingArray permMatrix
  have hinner : (∑ z : Fin q, (if y = p x ∧ z = r x then (1 : ℝ) else 0))
      = if p x = y then 1 else 0 := by
    by_cases hy : p x = y
    · rw [← hy]
      simp
    · have hy' : y ≠ p x := fun hh => hy hh.symm
      simp [hy, hy']
  simpa [margXY, matchingArray, permMatrix] using hinner

lemma margXZ_matchingArray (p r : Equiv.Perm (Fin q)) :
    margXZ (matchingArray p r) = permMatrix r := by
  funext x z
  unfold margXZ matchingArray permMatrix
  have hinner : (∑ y : Fin q, (if y = p x ∧ z = r x then (1 : ℝ) else 0))
      = if r x = z then 1 else 0 := by
    by_cases hz : r x = z
    · rw [← hz]
      simp
    · have hz' : z ≠ r x := fun hh => hz hh.symm
      simp [hz, hz']
  simpa [margXZ, matchingArray, permMatrix] using hinner

lemma margYZ_matchingArray (p r : Equiv.Perm (Fin q)) :
    margYZ (matchingArray p r) = permMatrix (r * p.symm) := by
  funext y z
  unfold margYZ matchingArray permMatrix
  rw [Finset.sum_eq_single (p.symm y)]
  · have hp : p (p.symm y) = y := p.apply_symm_apply y
    by_cases hz : r (p.symm y) = z
    · rw [← hz]
      simp [hp]
    · have hz' : z ≠ r (p.symm y) := fun hh => hz hh.symm
      simp [hp, hz, hz']
  · intro x _ hx
    have hne : p x ≠ y := by
      intro hpx
      apply hx
      apply p.injective
      calc
        p x = y := hpx
        _ = p (p.symm y) := (p.apply_symm_apply y).symm
    have hy' : y ≠ p x := fun hh => hne hh.symm
    simp [hy']
  · intro h
    exact (h (Finset.mem_univ _)).elim

lemma permMatrix_transpose_eq (π : Equiv.Perm (Fin q)) :
    (fun a b : Fin q => permMatrix π b a) = permMatrix π.symm := by
  funext a b
  unfold permMatrix
  by_cases hab : π b = a
  · have h : π.symm a = b := by
      rw [← hab]
      simp
    rw [if_pos hab, if_pos h]
  · have h : π.symm a ≠ b := by
      intro hh
      apply hab
      have := congrArg π hh
      simpa using this.symm
    rw [if_neg hab, if_neg h]

lemma localMarg_matchingArray_01 (p r : Equiv.Perm (Fin q)) :
    localMarg (matchingArray p r) 0 1 = permMatrix p := by
  simp [localMarg, margXY_matchingArray]

lemma localMarg_matchingArray_10 (p r : Equiv.Perm (Fin q)) :
    localMarg (matchingArray p r) 1 0 = permMatrix p.symm := by
  simp [localMarg]
  rw [margXY_matchingArray]
  exact permMatrix_transpose_eq p

lemma localMarg_matchingArray_02 (p r : Equiv.Perm (Fin q)) :
    localMarg (matchingArray p r) 0 2 = permMatrix r := by
  simp [localMarg, margXZ_matchingArray]

lemma localMarg_matchingArray_20 (p r : Equiv.Perm (Fin q)) :
    localMarg (matchingArray p r) 2 0 = permMatrix r.symm := by
  simp [localMarg]
  rw [margXZ_matchingArray]
  exact permMatrix_transpose_eq r

lemma localMarg_matchingArray_12 (p r : Equiv.Perm (Fin q)) :
    localMarg (matchingArray p r) 1 2 = permMatrix (r * p.symm) := by
  simp [localMarg, margYZ_matchingArray]

lemma localMarg_matchingArray_21 (p r : Equiv.Perm (Fin q)) :
    localMarg (matchingArray p r) 2 1 = permMatrix (p * r.symm) := by
  simp [localMarg]
  rw [margYZ_matchingArray]
  rw [permMatrix_transpose_eq (r * p.symm)]
  congr 1

lemma trace3_permMatrix (p1 p2 p3 : Equiv.Perm (Fin q)) :
    trace3 (permMatrix p1) (permMatrix p2) (permMatrix p3)
      = (fixedCount (p3 * p2 * p1) : ℝ) := by
  classical
  unfold trace3 permMatrix
  simp_rw [mul_assoc]
  simp_rw [← Finset.mul_sum]
  have hc : ∀ a b : Fin q,
      (∑ c : Fin q, (if p2 b = c then (1 : ℝ) else 0)
          * (if p3 c = a then (1 : ℝ) else 0))
        = if p3 (p2 b) = a then 1 else 0 := by
    intro a b
    rw [Finset.sum_eq_single (p2 b)]
    · simp
    · intro c _ hc
      have hne : p2 b ≠ c := fun h => hc h.symm
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  simp_rw [hc]
  have hb : ∀ a : Fin q,
      (∑ b : Fin q, (if p1 a = b then (1 : ℝ) else 0)
          * (if p3 (p2 b) = a then (1 : ℝ) else 0))
        = if p3 (p2 (p1 a)) = a then 1 else 0 := by
    intro a
    rw [Finset.sum_eq_single (p1 a)]
    · simp
    · intro b _ hb
      have hne : p1 a ≠ b := fun h => hb h.symm
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  simp_rw [hb]
  rw [fixedCount, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : p3 (p2 (p1 x)) = x <;> simp [hx]

lemma trace4_permMatrix (p1 p2 p3 p4 : Equiv.Perm (Fin q)) :
    trace4 (permMatrix p1) (permMatrix p2) (permMatrix p3) (permMatrix p4)
      = (fixedCount (p4 * p3 * p2 * p1) : ℝ) := by
  classical
  unfold trace4 permMatrix
  simp_rw [mul_assoc]
  simp_rw [← Finset.mul_sum]
  have hc1 : ∀ a c : Fin q,
      (∑ d : Fin q, (if p3 c = d then (1 : ℝ) else 0)
          * (if p4 d = a then (1 : ℝ) else 0))
        = if p4 (p3 c) = a then 1 else 0 := by
    intro a c
    rw [Finset.sum_eq_single (p3 c)]
    · simp
    · intro d _ hd
      have hne : p3 c ≠ d := fun h => hd h.symm
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  simp_rw [hc1]
  have hc2 : ∀ a b : Fin q,
      (∑ c : Fin q, (if p2 b = c then (1 : ℝ) else 0)
          * (if p4 (p3 c) = a then (1 : ℝ) else 0))
        = if p4 (p3 (p2 b)) = a then 1 else 0 := by
    intro a b
    rw [Finset.sum_eq_single (p2 b)]
    · simp
    · intro c _ hc
      have hne : p2 b ≠ c := fun h => hc h.symm
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  simp_rw [hc2]
  have hc3 : ∀ a : Fin q,
      (∑ b : Fin q, (if p1 a = b then (1 : ℝ) else 0)
          * (if p4 (p3 (p2 b)) = a then (1 : ℝ) else 0))
        = if p4 (p3 (p2 (p1 a))) = a then 1 else 0 := by
    intro a
    rw [Finset.sum_eq_single (p1 a)]
    · simp
    · intro b _ hb
      have hne : p1 a ≠ b := fun h => hb h.symm
      simp [hne]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  simp_rw [hc3]
  rw [fixedCount, Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : p4 (p3 (p2 (p1 x))) = x <;> simp [hx]

lemma q_sub_trace4_permMatrix (p1 p2 p3 p4 : Equiv.Perm (Fin q)) :
    (q : ℝ) - trace4 (permMatrix p1) (permMatrix p2) (permMatrix p3) (permMatrix p4)
      = (movedCount (p4 * p3 * p2 * p1) : ℝ) := by
  rw [trace4_permMatrix]
  have h := fixedCount_add_movedCount (p4 * p3 * p2 * p1)
  have hcast : (fixedCount (p4 * p3 * p2 * p1) : ℝ)
      + (movedCount (p4 * p3 * p2 * p1) : ℝ) = (q : ℝ) := by
    exact_mod_cast h
  linarith

lemma triOriented_fourTuple_matching_012
    (p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q)) :
    triOriented (fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)) 0 1 2
      = (fixedCount (p2.symm * p1 * p0.symm) : ℝ) := by
  classical
  have h0 : marginAt (fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)) 0 2 1
      = permMatrix p0.symm := by
    simp [marginAt, fourTuple, coordIndex, localMarg]
    rw [margXY_matchingArray]
    exact permMatrix_transpose_eq p0
  have h1 : marginAt (fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)) 1 0 2
      = permMatrix p1 := by
    simp [marginAt, fourTuple, coordIndex, localMarg]
    exact margXY_matchingArray p1 r1
  have h2 : marginAt (fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)) 2 1 0
      = permMatrix p2.symm := by
    simp [marginAt, fourTuple, coordIndex, localMarg]
    rw [margXY_matchingArray]
    exact permMatrix_transpose_eq p2
  unfold triOriented
  rw [h0, h1, h2, trace3_permMatrix]

lemma triOriented_fourTuple_matching_013
    (p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q)) :
    triOriented (fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)) 0 1 3
      = (fixedCount (p3.symm * r1 * r0.symm) : ℝ) := by
  classical
  let F := fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)
  have h0 : marginAt F 0 3 1 = permMatrix r0.symm := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    rw [margXZ_matchingArray]
    exact permMatrix_transpose_eq r0
  have h1 : marginAt F 1 0 3 = permMatrix r1 := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    exact margXZ_matchingArray p1 r1
  have h3 : marginAt F 3 1 0 = permMatrix p3.symm := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    rw [margXY_matchingArray]
    exact permMatrix_transpose_eq p3
  unfold triOriented
  rw [h0, h1, h3, trace3_permMatrix]

lemma triOriented_fourTuple_matching_023
    (p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q)) :
    triOriented (fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)) 0 2 3
      = (fixedCount (r3.symm * r2 * (p0 * r0.symm)) : ℝ) := by
  classical
  let F := fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)
  have h0 : marginAt F 0 3 2 = permMatrix (p0 * r0.symm) := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    exact localMarg_matchingArray_21 p0 r0
  have h2 : marginAt F 2 0 3 = permMatrix r2 := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    exact margXZ_matchingArray p2 r2
  have h3 : marginAt F 3 2 0 = permMatrix r3.symm := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    rw [margXZ_matchingArray]
    exact permMatrix_transpose_eq r3
  unfold triOriented
  rw [h0, h2, h3, trace3_permMatrix]

lemma triOriented_fourTuple_matching_123
    (p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q)) :
    triOriented (fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)) 1 2 3
      = (fixedCount ((p3 * r3.symm) * (r2 * p2.symm) * (p1 * r1.symm)) : ℝ) := by
  classical
  let F := fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)
  have h1 : marginAt F 1 3 2 = permMatrix (p1 * r1.symm) := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    exact localMarg_matchingArray_21 p1 r1
  have h2 : marginAt F 2 1 3 = permMatrix (r2 * p2.symm) := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    exact localMarg_matchingArray_12 p2 r2
  have h3 : marginAt F 3 2 1 = permMatrix (p3 * r3.symm) := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    exact localMarg_matchingArray_21 p3 r3
  unfold triOriented
  rw [h1, h2, h3, trace3_permMatrix]

lemma quadOriented_fourTuple_matching_0123
    (p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q)) :
    quadOriented (fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)) 0 1 2 3
      = (fixedCount (r3.symm * (r2 * p2.symm) * p1 * r0.symm) : ℝ) := by
  classical
  let F := fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)
  have h0 : marginAt F 0 3 1 = permMatrix r0.symm := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    rw [margXZ_matchingArray]
    exact permMatrix_transpose_eq r0
  have h1 : marginAt F 1 0 2 = permMatrix p1 := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    exact margXY_matchingArray p1 r1
  have h2 : marginAt F 2 1 3 = permMatrix (r2 * p2.symm) := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    exact localMarg_matchingArray_12 p2 r2
  have h3 : marginAt F 3 2 0 = permMatrix r3.symm := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    rw [margXZ_matchingArray]
    exact permMatrix_transpose_eq r3
  unfold quadOriented
  rw [h0, h1, h2, h3, trace4_permMatrix]

lemma quadOriented_fourTuple_matching_0132
    (p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q)) :
    quadOriented (fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)) 0 1 3 2
      = (fixedCount (r2.symm * (r3 * p3.symm) * r1 * p0.symm) : ℝ) := by
  classical
  let F := fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)
  have h0 : marginAt F 0 2 1 = permMatrix p0.symm := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    rw [margXY_matchingArray]
    exact permMatrix_transpose_eq p0
  have h1 : marginAt F 1 0 3 = permMatrix r1 := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    exact margXZ_matchingArray p1 r1
  have h3 : marginAt F 3 1 2 = permMatrix (r3 * p3.symm) := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    exact localMarg_matchingArray_12 p3 r3
  have h2 : marginAt F 2 3 0 = permMatrix r2.symm := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    rw [margXZ_matchingArray]
    exact permMatrix_transpose_eq r2
  unfold quadOriented
  rw [h0, h1, h3, h2, trace4_permMatrix]

lemma quadOriented_fourTuple_matching_0213
    (p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q)) :
    quadOriented (fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)) 0 2 1 3
      = (fixedCount (p3.symm * (r1 * p1.symm) * p2 * (p0 * r0.symm)) : ℝ) := by
  classical
  let F := fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)
  have h0 : marginAt F 0 3 2 = permMatrix (p0 * r0.symm) := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    exact localMarg_matchingArray_21 p0 r0
  have h2 : marginAt F 2 0 1 = permMatrix p2 := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    exact margXY_matchingArray p2 r2
  have h1 : marginAt F 1 2 3 = permMatrix (r1 * p1.symm) := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    exact localMarg_matchingArray_12 p1 r1
  have h3 : marginAt F 3 1 0 = permMatrix p3.symm := by
    simp [F, marginAt, fourTuple, coordIndex, localMarg]
    rw [margXY_matchingArray]
    exact permMatrix_transpose_eq p3
  unfold quadOriented
  rw [h0, h2, h1, h3, trace4_permMatrix]

lemma windowT_fourTuple_matching
    (p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q)) :
    windowT (fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3))
      = (fixedCount (p2.symm * p1 * p0.symm) : ℝ)
        + (fixedCount (p3.symm * r1 * r0.symm) : ℝ)
        + (fixedCount (r3.symm * r2 * (p0 * r0.symm)) : ℝ)
        + (fixedCount ((p3 * r3.symm) * (r2 * p2.symm) * (p1 * r1.symm)) : ℝ) := by
  unfold windowT
  rw [triOriented_fourTuple_matching_012, triOriented_fourTuple_matching_013,
    triOriented_fourTuple_matching_023, triOriented_fourTuple_matching_123]

lemma windowL_fourTuple_matching
    (p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q)) :
    windowL (fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3))
      = ((q : ℝ) - (fixedCount (r3.symm * (r2 * p2.symm) * p1 * r0.symm) : ℝ))
        + ((q : ℝ) - (fixedCount (r2.symm * (r3 * p3.symm) * r1 * p0.symm) : ℝ))
        + ((q : ℝ) - (fixedCount (p3.symm * (r1 * p1.symm) * p2 * (p0 * r0.symm)) : ℝ)) := by
  unfold windowL
  rw [quadOriented_fourTuple_matching_0123, quadOriented_fourTuple_matching_0132,
    quadOriented_fourTuple_matching_0213]

lemma windowFunctional_fourTuple_matching_ge_three
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    (p0 r0 p1 r1 p2 r2 p3 r3 : Equiv.Perm (Fin q)) :
    3 ≤ windowFunctional (fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
      (matchingArray p2 r2) (matchingArray p3 r3)) := by
  classical
  let F := fourTuple (matchingArray p0 r0) (matchingArray p1 r1)
    (matchingArray p2 r2) (matchingArray p3 r3)
  let pi1 : Equiv.Perm (Fin q) := r3⁻¹ * (r2 * p2⁻¹) * p1 * r0⁻¹
  let pi2 : Equiv.Perm (Fin q) := r2⁻¹ * (r3 * p3⁻¹) * r1 * p0⁻¹
  let pi3 : Equiv.Perm (Fin q) := p3⁻¹ * (r1 * p1⁻¹) * p2 * (p0 * r0⁻¹)
  let tau1 : Equiv.Perm (Fin q) := p2⁻¹ * p1 * p0⁻¹
  let tau2 : Equiv.Perm (Fin q) := p3⁻¹ * r1 * r0⁻¹
  let tau3 : Equiv.Perm (Fin q) := r3⁻¹ * r2 * (p0 * r0⁻¹)
  let tau4 : Equiv.Perm (Fin q) := (p3 * r3⁻¹) * (r2 * p2⁻¹) * (p1 * r1⁻¹)
  let m1 := movedCount pi1
  let m2 := movedCount pi2
  let m3 := movedCount pi3
  let f1 := fixedCount tau1
  let f2 := fixedCount tau2
  let f3 := fixedCount tau3
  let f4 := fixedCount tau4
  have hW : windowFunctional F
      = (m1 : ℝ) + (m2 : ℝ) + (m3 : ℝ)
        + 3 * ((f1 : ℝ) + (f2 : ℝ) + (f3 : ℝ) + (f4 : ℝ)) := by
    rw [windowFunctional, windowL_fourTuple_matching, windowT_fourTuple_matching]
    dsimp [F, pi1, pi2, pi3, tau1, tau2, tau3, tau4, m1, m2, m3, f1, f2, f3, f4]
    simp_rw [q_sub_fixedCount_eq_movedCount]
    simp_rw [show ∀ π : Equiv.Perm (Fin q),
      (π.symm : Equiv.Perm (Fin q)) = π⁻¹ by intro π; rfl]
  by_contra hcontra
  have hlt : windowFunctional F < 3 := lt_of_not_ge hcontra
  have hfixedZeroSum : f1 + f2 + f3 + f4 = 0 := by
    by_contra hne
    have hpos : 1 ≤ f1 + f2 + f3 + f4 := by omega
    have hcast : (1 : ℝ) ≤ (f1 : ℝ) + (f2 : ℝ) + (f3 : ℝ) + (f4 : ℝ) := by
      exact_mod_cast hpos
    have hmoved0 : 0 ≤ (m1 : ℝ) + (m2 : ℝ) + (m3 : ℝ) := by positivity
    nlinarith [hW, hlt, hcast, hmoved0]
  have hf1 : f1 = 0 := by omega
  have hf2 : f2 = 0 := by omega
  have hf3 : f3 = 0 := by omega
  have hf4 : f4 = 0 := by omega
  have hmovedLtReal : (m1 : ℝ) + (m2 : ℝ) + (m3 : ℝ) < 3 := by
    rw [hW] at hlt
    rw [hf1, hf2, hf3, hf4] at hlt
    norm_num at hlt ⊢
    linarith
  have hmovedLt : m1 + m2 + m3 < 3 := by
    have hcast : ((m1 + m2 + m3 : ℕ) : ℝ) < 3 := by
      push_cast
      linarith
    exact_mod_cast hcast
  have hmne1 : m1 ≠ 1 := movedCount_ne_one pi1
  have hmne2 : m2 ≠ 1 := movedCount_ne_one pi2
  have hmne3 : m3 ≠ 1 := movedCount_ne_one pi3
  have hpair : (m1 = 0 ∧ m2 = 0) ∨ (m1 = 0 ∧ m3 = 0) ∨ (m2 = 0 ∧ m3 = 0) := by
    omega
  rcases hpair with ⟨hm1, hm2⟩ | ⟨hm1, hm3⟩ | ⟨hm2, hm3⟩
  · have hid1 : pi1 = 1 := eq_one_of_movedCount_eq_zero hm1
    have hid2 : pi2 = 1 := eq_one_of_movedCount_eq_zero hm2
    have hcase := matching_cycle_case12 p0 r0 p1 r1 p2 r2 p3 r3
      (by simpa [pi1] using hid1) (by simpa [pi2] using hid2) hqodd hf1
    have hm3' : 3 ≤ m3 := by simpa [m3, pi3, mul_assoc] using hcase
    omega
  · have hid1 : pi1 = 1 := eq_one_of_movedCount_eq_zero hm1
    have hid3 : pi3 = 1 := eq_one_of_movedCount_eq_zero hm3
    have hcase := matching_cycle_case13 p0 r0 p1 r1 p2 r2 p3 r3
      (by simpa [pi1] using hid1) (by simpa [pi3, mul_assoc] using hid3) hqodd hf1
    have hm2' : 3 ≤ m2 := by simpa [m2, pi2] using hcase
    omega
  · have hid2 : pi2 = 1 := eq_one_of_movedCount_eq_zero hm2
    have hid3 : pi3 = 1 := eq_one_of_movedCount_eq_zero hm3
    have hcase := matching_cycle_case23 p0 r0 p1 r1 p2 r2 p3 r3
      (by simpa [pi2] using hid2) (by simpa [pi3, mul_assoc] using hid3) hqodd hf1
    have hm1' : 3 ≤ m1 := by simpa [m1, pi1] using hcase
    omega

lemma windowFunctional_ge_three_of_all_atomic
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (hL : ∀ v : Fin 4, IsCoupling (L v))
    (hAtom : ∀ v : Fin 4, AtomicM (L v)) :
    3 ≤ windowFunctional L := by
  classical
  by_cases hex : ∃ v : Fin 4, IsCoupling (L v) ∧ Irreducible (L v)
  · rcases hex with ⟨v, hvC, hvI⟩
    have hWl : 3 ≤ windowL L :=
      windowL_ge_three_of_exists_irreducible L hL ⟨v, hvI⟩
    have hT : 0 ≤ windowT L := windowT_nonneg hL
    unfold windowFunctional
    linarith
  · have hchoice : ∀ v : Fin 4, ∃ p r : Equiv.Perm (Fin q),
        L v = matchingArray p r := by
        intro v
        rcases hAtom v with h | ⟨hC, hI⟩
        · exact h
        · exact (hex ⟨v, hC, hI⟩).elim
    choose p hp using hchoice
    choose r hr using hp
    let F : Fin 4 → Fin q → Fin q → Fin q → ℝ :=
      fourTuple (matchingArray (p 0) (r 0)) (matchingArray (p 1) (r 1))
        (matchingArray (p 2) (r 2)) (matchingArray (p 3) (r 3))
    have hLF : L = F := by
      funext v
      fin_cases v
      · simpa [F, fourTuple] using hr 0
      · simpa [F, fourTuple] using hr 1
      · simpa [F, fourTuple] using hr 2
      · simpa [F, fourTuple] using hr 3
    rw [hLF]
    exact windowFunctional_fourTuple_matching_ge_three hqodd hq5
      (p 0) (r 0) (p 1) (r 1) (p 2) (r 2) (p 3) (r 3)

lemma universal_step (k : Fin 4)
    (hprev : ∀ L : Fin 4 → Fin q → Fin q → Fin q → ℝ,
      (∀ i : Fin 4, IsCoupling (L i)) →
      (∀ i : Fin 4, k.val ≤ i.val → AtomicM (L i)) →
      3 ≤ windowFunctional L)
    (hq5 : 5 ≤ q) :
    ∀ L : Fin 4 → Fin q → Fin q → Fin q → ℝ,
      (∀ i : Fin 4, IsCoupling (L i)) →
      (∀ i : Fin 4, k.val + 1 ≤ i.val → AtomicM (L i)) →
      3 ≤ windowFunctional L := by
  classical
  intro L hL hAtom
  let f : (Fin q → Fin q → Fin q → ℝ) → ℝ :=
    fun X => windowFunctional (Function.update L k X)
  have hf : ∀ (t s : ℝ) (A B : Fin q → Fin q → Fin q → ℝ), t + s = 1 →
      f (fun x y z => t * A x y z + s * B x y z) = t * f A + s * f B := by
    intro t s A B hts
    exact windowFunctional_update_affine L k t s A B hts
  have hqpos : 0 < q := by omega
  have hLkEq : IsEqualMarginal (L k) 1 :=
    (isCoupling_iff_isEqualMarginal_one).mp (hL k)
  obtain ⟨w, r, I, hw0, hr0, hsum, hI, heq⟩ :=
    exists_matching_decomposition hqpos hLkEq (by norm_num)
  have hA_match : ∀ p : Equiv.Perm (Fin q) × Equiv.Perm (Fin q),
      3 ≤ f (matchingArray p.1 p.2) := by
    intro p
    let Lp : Fin 4 → Fin q → Fin q → Fin q → ℝ :=
      Function.update L k (matchingArray p.1 p.2)
    have hCLp : ∀ i : Fin 4, IsCoupling (Lp i) := by
      intro i
      by_cases hi : i = k
      · subst i
        simpa [Lp] using matchingArray_isCoupling p.1 p.2
      · simpa [Lp, Function.update_of_ne hi] using hL i
    have hALp : ∀ i : Fin 4, k.val ≤ i.val → AtomicM (Lp i) := by
      intro i hik
      by_cases hi : i = k
      · subst i
        left
        exact ⟨p.1, p.2, by simp [Lp]⟩
      · have hvalne : i.val ≠ k.val := by
          intro hv
          exact hi (Fin.ext hv)
        have hik' : k.val + 1 ≤ i.val := by omega
        simpa [Lp, Function.update_of_ne hi] using hAtom i hik'
    exact hprev Lp hCLp hALp
  have hA_I (hr : 0 < r) : 3 ≤ f I := by
    let LI : Fin 4 → Fin q → Fin q → Fin q → ℝ := Function.update L k I
    have hCI : IsCoupling I := (hI hr).1
    have hIi : Irreducible I := (hI hr).2
    have hCLI : ∀ i : Fin 4, IsCoupling (LI i) := by
      intro i
      by_cases hi : i = k
      · subst i
        simpa [LI] using hCI
      · simpa [LI, Function.update_of_ne hi] using hL i
    have hALI : ∀ i : Fin 4, k.val ≤ i.val → AtomicM (LI i) := by
      intro i hik
      by_cases hi : i = k
      · subst i
        right
        exact ⟨by simp [LI, hCI], by simp [LI, hIi]⟩
      · have hvalne : i.val ≠ k.val := by
          intro hv
          exact hi (Fin.ext hv)
        have hik' : k.val + 1 ≤ i.val := by omega
        simpa [LI, Function.update_of_ne hi] using hAtom i hik'
    exact hprev LI hCLI hALI
  by_cases hr : 0 < r
  · let Idx := (Equiv.Perm (Fin q) × Equiv.Perm (Fin q)) ⊕ Unit
    let W : Idx → ℝ := fun i =>
      match i with
      | Sum.inl p => w p
      | Sum.inr _ => r
    let A : Idx → Fin q → Fin q → Fin q → ℝ := fun i =>
      match i with
      | Sum.inl p => matchingArray p.1 p.2
      | Sum.inr _ => I
    have hW0 : ∀ i, 0 ≤ W i := by
      intro i
      cases i with
      | inl p => exact hw0 p
      | inr u => exact le_of_lt hr
    have hW1 : (∑ i : Idx, W i) = 1 := by
      dsimp [Idx, W]
      rw [Fintype.sum_sum_type]
      simp [hsum]
    have hAidx : ∀ i : Idx, 3 ≤ f (A i) := by
      intro i
      cases i with
      | inl p => exact hA_match p
      | inr u => exact hA_I hr
    have hge := affine_finset_convex_ge f hf Finset.univ W A
      (fun i _ => hW0 i) hW1 (fun i _ => hAidx i)
    have hwfun : (fun x y z => ∑ i ∈ Finset.univ, W i * A i x y z) = L k := by
      funext x y z
      rw [heq x y z]
      dsimp [Idx, W, A]
      rw [Fintype.sum_sum_type]
      simp
    rw [hwfun] at hge
    simpa [f, Function.update_eq_self] using hge

  · have hr0eq : r = 0 := by
      have : 0 ≤ r := hr0
      linarith
    let Idx := Equiv.Perm (Fin q) × Equiv.Perm (Fin q)
    let A : Idx → Fin q → Fin q → Fin q → ℝ := fun p => matchingArray p.1 p.2
    have hW1 : (∑ p : Idx, w p) = 1 := by
      have hh := hsum
      rw [hr0eq, add_zero] at hh
      exact hh
    have hAidx : ∀ i : Idx, 3 ≤ f (A i) := by
      intro p
      exact hA_match p
    have hge := affine_finset_convex_ge f hf Finset.univ w A
      (fun i _ => hw0 i) hW1 (fun i _ => hAidx i)
    have hwfun : (fun x y z => ∑ i ∈ Finset.univ, w i * A i x y z) = L k := by
      funext x y z
      rw [heq x y z]
      simp [Idx, A, hr0eq]
    rw [hwfun] at hge
    simpa [f, Function.update_eq_self] using hge



theorem universal_windowFunctional_ge_three
    (hqodd : Odd q) (hq5 : 5 ≤ q)
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (hL : ∀ v : Fin 4, IsCoupling (L v)) :
    3 ≤ windowFunctional L := by
  classical
  have h0 : ∀ L : Fin 4 → Fin q → Fin q → Fin q → ℝ,
      (∀ i : Fin 4, IsCoupling (L i)) →
      (∀ i : Fin 4, (0 : Fin 4).val ≤ i.val → AtomicM (L i)) →
      3 ≤ windowFunctional L := by
    intro L hL hAtom
    exact windowFunctional_ge_three_of_all_atomic hqodd hq5 L hL
      (fun i => hAtom i (Nat.zero_le _))
  have h1 := universal_step (k := (0 : Fin 4)) h0 hq5
  have h2 := universal_step (k := (1 : Fin 4)) h1 hq5
  have h3 := universal_step (k := (2 : Fin 4)) h2 hq5
  have h4 := universal_step (k := (3 : Fin 4)) h3 hq5
  exact h4 L hL (by
    intro i hi
    omega)

lemma exists_triple_lt_of_weighted_three_sum_lt
    {ι1 ι2 ι3 : Type*} [Fintype ι1] [Fintype ι2] [Fintype ι3]
    (w1 : ι1 → ℝ) (w2 : ι2 → ℝ) (w3 : ι3 → ℝ)
    (g1 : ι1 → ℝ) (g2 : ι2 → ℝ) (g3 : ι3 → ℝ)
    (hw10 : ∀ i, 0 ≤ w1 i) (hw20 : ∀ i, 0 ≤ w2 i) (hw30 : ∀ i, 0 ≤ w3 i)
    (hw1 : ∑ i, w1 i = 1) (hw2 : ∑ i, w2 i = 1) (hw3 : ∑ i, w3 i = 1)
    (δ : ℝ)
    (hE : (∑ a, w1 a * g1 a) + (∑ b, w2 b * g2 b) + (∑ c, w3 c * g3 c) < 3 + δ) :
    ∃ a b c, g1 a + g2 b + g3 c < 3 + δ := by
  classical
  by_contra h
  push_neg at h
  let h1 : ι1 → ℝ := fun a => g1 a - δ / 3
  let h2 : ι2 → ℝ := fun b => g2 b - δ / 3
  let h3 : ι3 → ℝ := fun c => g3 c - δ / 3
  have hpt : ∀ a b c, 3 ≤ h1 a + h2 b + h3 c := by
    intro a b c
    have := h a b c
    dsimp [h1, h2, h3]
    linarith
  have hlow := weighted_three_sum_ge_three w1 w2 w3 h1 h2 h3
    hw10 hw20 hw30 hw1 hw2 hw3 hpt
  have hshift1 : (∑ a, w1 a * h1 a) = (∑ a, w1 a * g1 a) - δ / 3 := by
    dsimp [h1]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    simp_rw [mul_comm _ (δ / 3)]
    rw [← Finset.mul_sum, hw1]
    ring
  have hshift2 : (∑ b, w2 b * h2 b) = (∑ b, w2 b * g2 b) - δ / 3 := by
    dsimp [h2]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    simp_rw [mul_comm _ (δ / 3)]
    rw [← Finset.mul_sum, hw2]
    ring
  have hshift3 : (∑ c, w3 c * h3 c) = (∑ c, w3 c * g3 c) - δ / 3 := by
    dsimp [h3]
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    simp_rw [mul_comm _ (δ / 3)]
    rw [← Finset.mul_sum, hw3]
    ring
  rw [hshift1, hshift2, hshift3] at hlow
  linarith


lemma exists_triple_le_of_weighted_three_sum_eq
    {ι1 ι2 ι3 : Type*} [Fintype ι1] [Fintype ι2] [Fintype ι3]
    [Nonempty ι1] [Nonempty ι2] [Nonempty ι3]
    (w1 : ι1 → ℝ) (w2 : ι2 → ℝ) (w3 : ι3 → ℝ)
    (g1 : ι1 → ℝ) (g2 : ι2 → ℝ) (g3 : ι3 → ℝ)
    (hw10 : ∀ i, 0 ≤ w1 i) (hw20 : ∀ i, 0 ≤ w2 i) (hw30 : ∀ i, 0 ≤ w3 i)
    (hw1 : ∑ i, w1 i = 1) (hw2 : ∑ i, w2 i = 1) (hw3 : ∑ i, w3 i = 1)
    (E : ℝ)
    (hE : (∑ a, w1 a * g1 a) + (∑ b, w2 b * g2 b) + (∑ c, w3 c * g3 c) = E) :
    ∃ a b c, g1 a + g2 b + g3 c ≤ E := by
  classical
  by_contra h
  push_neg at h
  let f : ι1 × ι2 × ι3 → ℝ := fun p => g1 p.1 + g2 p.2.1 + g3 p.2.2
  obtain ⟨p0, hp0mem, hmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (ι1 × ι2 × ι3)) f Finset.univ_nonempty
  have hmE : E < f p0 := by
    dsimp [f]
    exact h p0.1 p0.2.1 p0.2.2
  let d : ℝ := (f p0 - E) / 3
  have hdpos : 0 < d := by dsimp [d]; linarith
  let g1' : ι1 → ℝ := fun a => (g1 a - E / 3) / d
  let g2' : ι2 → ℝ := fun b => (g2 b - E / 3) / d
  let g3' : ι3 → ℝ := fun c => (g3 c - E / 3) / d
  have hpt : ∀ a b c, 3 ≤ g1' a + g2' b + g3' c := by
    intro a b c
    have hle : f p0 ≤ f (a, b, c) := by
      exact hmin (a, b, c) (Finset.mem_univ _)
    dsimp [f] at hle
    dsimp [g1', g2', g3', d]
    field_simp [hdpos.ne']
    linarith
  have hlow := weighted_three_sum_ge_three w1 w2 w3 g1' g2' g3'
    hw10 hw20 hw30 hw1 hw2 hw3 hpt
  have hs1 : (∑ a, w1 a * g1' a) = ((∑ a, w1 a * g1 a) - E / 3) / d := by
    dsimp [g1']
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    congr 1
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    simp_rw [mul_comm _ (E / 3)]
    rw [← Finset.mul_sum, hw1]
    ring
  have hs2 : (∑ b, w2 b * g2' b) = ((∑ b, w2 b * g2 b) - E / 3) / d := by
    dsimp [g2']
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    congr 1
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    simp_rw [mul_comm _ (E / 3)]
    rw [← Finset.mul_sum, hw2]
    ring
  have hs3 : (∑ c, w3 c * g3' c) = ((∑ c, w3 c * g3 c) - E / 3) / d := by
    dsimp [g3']
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    congr 1
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
    congr 1
    simp_rw [mul_comm _ (E / 3)]
    rw [← Finset.mul_sum, hw3]
    ring
  rw [hs1, hs2, hs3] at hlow
  have hzero : ((∑ a, w1 a * g1 a) - E / 3) / d
      + ((∑ b, w2 b * g2 b) - E / 3) / d
      + ((∑ c, w3 c * g3 c) - E / 3) / d = 0 := by
    have hE' := hE
    field_simp [hdpos.ne']
    linarith
  linarith

lemma exists_pairFailureCharge_le_windowL_of_irreducible_zero
    (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (hL : ∀ v : Fin 4, IsCoupling (L v)) (hI0 : Irreducible (L 0)) :
    ∃ a b c : Equiv.Perm (Fin q), pairFailureCharge (L 0) a b c ≤ windowL L := by
  classical
  let A0 := marginAt L 0 3 1
  let A1 := marginAt L 1 0 2
  let A2 := marginAt L 2 1 3
  let A3 := marginAt L 3 2 0
  let B0 := marginAt L 0 2 1
  let B1 := marginAt L 1 0 3
  let B3 := marginAt L 3 1 2
  let B2 := marginAt L 2 3 0
  let C0 := marginAt L 0 3 2
  let C2 := marginAt L 2 0 1
  let C1 := marginAt L 1 2 3
  let C3 := marginAt L 3 1 0
  have hA1c : IsCoupling2 A1 := by
    dsimp [A1]
    exact marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 2)
      (by decide) (by decide) (by decide)
  have hA2c : IsCoupling2 A2 := by
    dsimp [A2]
    exact marginAt_isCoupling2 hL (v := 2) (pred := 1) (succ := 3)
      (by decide) (by decide) (by decide)
  have hA3c : IsCoupling2 A3 := by
    dsimp [A3]
    exact marginAt_isCoupling2 hL (v := 3) (pred := 2) (succ := 0)
      (by decide) (by decide) (by decide)
  obtain ⟨wA, hwA0, hwAsum, hAeq⟩ :=
    exists_birkhoff_trace4_avg A0 A1 A2 A3
      (isCoupling2_matMul (isCoupling2_matMul hA1c hA2c) hA3c)
  have hAfail : (q : ℝ) - trace4 A0 A1 A2 A3
      = ∑ σ : Equiv.Perm (Fin q), wA σ * failZX (L 0) σ := by
    rw [hAeq]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ := by simpa [A0] using q_sub_trace2_zero_three_one L (hL 0) σ
    rw [hσ]
  have hB1c : IsCoupling2 B1 := by
    dsimp [B1]
    exact marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 3)
      (by decide) (by decide) (by decide)
  have hB3c : IsCoupling2 B3 := by
    dsimp [B3]
    exact marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 2)
      (by decide) (by decide) (by decide)
  have hB2c : IsCoupling2 B2 := by
    dsimp [B2]
    exact marginAt_isCoupling2 hL (v := 2) (pred := 3) (succ := 0)
      (by decide) (by decide) (by decide)
  obtain ⟨wB, hwB0, hwBsum, hBeq⟩ :=
    exists_birkhoff_trace4_avg B0 B1 B3 B2
      (isCoupling2_matMul (isCoupling2_matMul hB1c hB3c) hB2c)
  have hBfail : (q : ℝ) - trace4 B0 B1 B3 B2
      = ∑ σ : Equiv.Perm (Fin q), wB σ * failYX (L 0) σ := by
    rw [hBeq]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ := by simpa [B0] using q_sub_trace2_zero_two_one L (hL 0) σ
    rw [hσ]
  have hC2c : IsCoupling2 C2 := by
    dsimp [C2]
    exact marginAt_isCoupling2 hL (v := 2) (pred := 0) (succ := 1)
      (by decide) (by decide) (by decide)
  have hC1c : IsCoupling2 C1 := by
    dsimp [C1]
    exact marginAt_isCoupling2 hL (v := 1) (pred := 2) (succ := 3)
      (by decide) (by decide) (by decide)
  have hC3c : IsCoupling2 C3 := by
    dsimp [C3]
    exact marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 0)
      (by decide) (by decide) (by decide)
  obtain ⟨wC, hwC0, hwCsum, hCeq⟩ :=
    exists_birkhoff_trace4_avg C0 C2 C1 C3
      (isCoupling2_matMul (isCoupling2_matMul hC2c hC1c) hC3c)
  have hCfail : (q : ℝ) - trace4 C0 C2 C1 C3
      = ∑ σ : Equiv.Perm (Fin q), wC σ * failZY (L 0) σ := by
    rw [hCeq]
    apply Finset.sum_congr rfl
    intro σ _
    have hσ := by simpa [C0] using q_sub_trace2_zero_three_two L (hL 0) σ
    rw [hσ]
  have hWdecomp : windowL L
      = ((q : ℝ) - trace4 A0 A1 A2 A3)
        + ((q : ℝ) - trace4 B0 B1 B3 B2)
        + ((q : ℝ) - trace4 C0 C2 C1 C3) := by
    simp [windowL, quadOriented, A0, A1, A2, A3, B0, B1, B3, B2, C0, C2, C1, C3]
  have hWeq : windowL L
      = (∑ σ : Equiv.Perm (Fin q), wA σ * failZX (L 0) σ)
        + (∑ σ : Equiv.Perm (Fin q), wB σ * failYX (L 0) σ)
        + (∑ σ : Equiv.Perm (Fin q), wC σ * failZY (L 0) σ) := by
    rw [hWdecomp, hAfail, hBfail, hCfail]
  have hEeq : (∑ σ : Equiv.Perm (Fin q), wA σ * failZX (L 0) σ)
        + (∑ σ : Equiv.Perm (Fin q), wB σ * failYX (L 0) σ)
        + (∑ σ : Equiv.Perm (Fin q), wC σ * failZY (L 0) σ) = windowL L := hWeq.symm
  haveI : Nonempty (Equiv.Perm (Fin q)) := ⟨1⟩
  obtain ⟨a, b, c, hle⟩ := exists_triple_le_of_weighted_three_sum_eq
    wA wB wC (failZX (L 0)) (failYX (L 0)) (failZY (L 0))
    hwA0 hwB0 hwC0 hwAsum hwBsum hwCsum (windowL L) hEeq
  refine ⟨a, b, c, ?_⟩
  rw [pairFailureCharge_eq_fails]
  exact hle
end UniformTuran
