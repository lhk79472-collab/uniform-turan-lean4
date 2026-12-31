import MathPaper.UniformTuran.Section7Traces

/-!
# Local two-dimensional marginals at four positions

At a vertex of a four-set, the three incident edges are put in the
increasing order of the other endpoints.  `localMarg L i j` is the
two-dimensional marginal of a three-dimensional coupling `L` on the
coordinates `i,j` (in that order).
-/

namespace UniformTuran

open Finset

variable {q : ℕ}

noncomputable def fourTuple (L0 L1 L2 L3 : Fin q → Fin q → Fin q → ℝ) :
    Fin 4 → Fin q → Fin q → Fin q → ℝ :=
  fun v => if v = 0 then L0 else if v = 1 then L1 else if v = 2 then L2 else L3

def neighborAt (v : Fin 4) (k : Fin 3) : Fin 4 :=
  if k.val < v.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

def coordIndex (v w : Fin 4) (hw : w ≠ v) : Fin 3 :=
  if hlt : w.val < v.val then ⟨w.val, by omega⟩
  else ⟨w.val - 1, by omega⟩

lemma neighborAt_coordIndex (v w : Fin 4) (hw : w ≠ v) :
    neighborAt v (coordIndex v w hw) = w := by
  unfold neighborAt coordIndex
  by_cases hlt : w.val < v.val
  · simp [hlt]
  · have hgt : v.val < w.val := by
      have hne : w.val ≠ v.val := fun h => hw (Fin.ext h)
      omega
    have hsub : ¬ (w.val - 1 < v.val) := by omega
    simp [hlt, hsub]
    apply Fin.ext
    simp
    omega

noncomputable def localMarg (L : Fin q → Fin q → Fin q → ℝ) (i j : Fin 3) :
    Fin q → Fin q → ℝ :=
  if i = 0 ∧ j = 1 then margXY L
  else if i = 1 ∧ j = 0 then fun a b => margXY L b a
  else if i = 0 ∧ j = 2 then margXZ L
  else if i = 2 ∧ j = 0 then fun a b => margXZ L b a
  else if i = 1 ∧ j = 2 then margYZ L
  else if i = 2 ∧ j = 1 then fun a b => margYZ L b a
  else 0

lemma localMarg_linear (t s : ℝ) (L1 L2 : Fin q → Fin q → Fin q → ℝ)
    (i j : Fin 3) :
    localMarg (fun x y z => t * L1 x y z + s * L2 x y z) i j
      = fun a b => t * localMarg L1 i j a b + s * localMarg L2 i j a b := by
  funext a b
  fin_cases i <;> fin_cases j <;>
    simp [localMarg, margXY, margXZ, margYZ, Finset.mul_sum,
      Finset.sum_add_distrib, mul_add, add_mul]
  all_goals ring_nf

lemma margXY_isCoupling2 {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) :
    IsCoupling2 (margXY L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    unfold margXY
    exact Finset.sum_nonneg (fun z _ => hL.1 a b z)
  · intro a
    unfold margXY
    exact hL.2.1 a
  · intro b
    unfold margXY
    exact hL.2.2.1 b

lemma margXZ_isCoupling2 {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) :
    IsCoupling2 (margXZ L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    unfold margXZ
    exact Finset.sum_nonneg (fun y _ => hL.1 a y b)
  · intro a
    unfold margXZ
    calc
      (∑ z : Fin q, ∑ y : Fin q, L a y z)
          = ∑ y : Fin q, ∑ z : Fin q, L a y z := Finset.sum_comm
      _ = 1 := hL.2.1 a
  · intro b
    unfold margXZ
    exact hL.2.2.2 b

lemma margYZ_isCoupling2 {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L) :
    IsCoupling2 (margYZ L) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    unfold margYZ
    exact Finset.sum_nonneg (fun x _ => hL.1 x a b)
  · intro a
    unfold margYZ
    calc
      (∑ b : Fin q, ∑ x : Fin q, L x a b)
          = ∑ x : Fin q, ∑ b : Fin q, L x a b := Finset.sum_comm
      _ = 1 := hL.2.2.1 a
  · intro b
    unfold margYZ
    calc
      (∑ a : Fin q, ∑ x : Fin q, L x a b)
          = ∑ x : Fin q, ∑ a : Fin q, L x a b := Finset.sum_comm
      _ = 1 := hL.2.2.2 b

lemma localMarg_isCoupling2 {L : Fin q → Fin q → Fin q → ℝ} (hL : IsCoupling L)
    {i j : Fin 3} (hij : i ≠ j) : IsCoupling2 (localMarg L i j) := by
  classical
  fin_cases i <;> fin_cases j
  all_goals
    try (exfalso; exact hij rfl)
  all_goals
    dsimp [localMarg]
  · exact margXY_isCoupling2 hL
  · exact margXZ_isCoupling2 hL
  · exact isCoupling2_transpose (margXY_isCoupling2 hL)
  · exact margYZ_isCoupling2 hL
  · exact isCoupling2_transpose (margXZ_isCoupling2 hL)
  · exact isCoupling2_transpose (margYZ_isCoupling2 hL)

noncomputable def marginAt (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (v pred succ : Fin 4) : Fin q → Fin q → ℝ :=
  if h1 : pred ≠ v then
    if h2 : succ ≠ v then
      localMarg (L v) (coordIndex v pred h1) (coordIndex v succ h2)
    else 0
  else 0

lemma marginAt_linear_const (v pred succ : Fin 4) (t s : ℝ)
    (A B : Fin q → Fin q → Fin q → ℝ) :
    (∀ a b : Fin q,
      marginAt (fun _ : Fin 4 => fun x y z => t * A x y z + s * B x y z)
          v pred succ a b
        = t * marginAt (fun _ : Fin 4 => A) v pred succ a b
          + s * marginAt (fun _ : Fin 4 => B) v pred succ a b) := by
  intro a b
  unfold marginAt
  by_cases h1 : pred ≠ v
  · by_cases h2 : succ ≠ v
    · simp only [dif_pos h1, dif_pos h2]
      rw [localMarg_linear]
    · simp [h1, h2]
  · simp [h1]

lemma marginAt_update_self (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (v pred succ : Fin 4) (A : Fin q → Fin q → Fin q → ℝ) :
    marginAt (Function.update L v A) v pred succ = marginAt (fun _ : Fin 4 => A) v pred succ := by
  unfold marginAt
  simp

lemma marginAt_update_of_ne (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    {v u : Fin 4} (huv : u ≠ v) (A : Fin q → Fin q → Fin q → ℝ)
    (pred succ : Fin 4) :
    marginAt (Function.update L v A) u pred succ = marginAt L u pred succ := by
  unfold marginAt
  simp [Function.update_of_ne huv]

noncomputable def triOriented (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (a b c : Fin 4) : ℝ :=
  trace3 (marginAt L a c b) (marginAt L b a c) (marginAt L c b a)

noncomputable def quadOriented (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (a b c d : Fin 4) : ℝ :=
  trace4 (marginAt L a d b) (marginAt L b a c)
    (marginAt L c b d) (marginAt L d c a)

lemma triOriented_cyclic (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (a b c : Fin 4) :
    triOriented L a b c = triOriented L b c a := by
  unfold triOriented
  exact trace3_rotate_left _ _ _

lemma quadOriented_cyclic (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (a b c d : Fin 4) :
    quadOriented L a b c d = quadOriented L b c d a := by
  unfold quadOriented
  exact trace4_rotate_left _ _ _ _

lemma triOriented_update_first (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (a b c : Fin 4) (t s : ℝ) (A B : Fin q → Fin q → Fin q → ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hts : t + s = 1) :
    triOriented (Function.update L a (fun x y z => t * A x y z + s * B x y z)) a b c
      = t * triOriented (Function.update L a A) a b c
        + s * triOriented (Function.update L a B) a b c := by
  classical
  let A0 : Fin q → Fin q → ℝ := marginAt (fun _ : Fin 4 => A) a c b
  let B0 : Fin q → Fin q → ℝ := marginAt (fun _ : Fin 4 => B) a c b
  let M : Fin q → Fin q → ℝ := marginAt L b a c
  let N : Fin q → Fin q → ℝ := marginAt L c b a
  have hUA : triOriented (Function.update L a A) a b c = trace3 A0 M N := by
    unfold triOriented
    rw [marginAt_update_self L a c b A]
    rw [marginAt_update_of_ne (L := L) (v := a) (u := b) (A := A) hab.symm a c]
    rw [marginAt_update_of_ne (L := L) (v := a) (u := c) (A := A) hac.symm b a]
  have hUB : triOriented (Function.update L a B) a b c = trace3 B0 M N := by
    unfold triOriented
    rw [marginAt_update_self L a c b B]
    rw [marginAt_update_of_ne (L := L) (v := a) (u := b) (A := B) hab.symm a c]
    rw [marginAt_update_of_ne (L := L) (v := a) (u := c) (A := B) hac.symm b a]
  have hU1 : marginAt
      (Function.update L a (fun x y z => t * A x y z + s * B x y z)) a c b
      = fun x y => t * A0 x y + s * B0 x y := by
    funext x y
    rw [marginAt_update_self L a c b]
    exact marginAt_linear_const a c b t s A B x y
  have hU2 : marginAt
      (Function.update L a (fun x y z => t * A x y z + s * B x y z)) b a c = M := by
    rw [marginAt_update_of_ne (L := L) (v := a) (u := b)
      (A := fun x y z => t * A x y z + s * B x y z) hab.symm a c]
  have hU3 : marginAt
      (Function.update L a (fun x y z => t * A x y z + s * B x y z)) c b a = N := by
    rw [marginAt_update_of_ne (L := L) (v := a) (u := c)
      (A := fun x y z => t * A x y z + s * B x y z) hac.symm b a]
  change trace3
      (marginAt (Function.update L a (fun x y z => t * A x y z + s * B x y z)) a c b)
      (marginAt (Function.update L a (fun x y z => t * A x y z + s * B x y z)) b a c)
      (marginAt (Function.update L a (fun x y z => t * A x y z + s * B x y z)) c b a)
    = t * triOriented (Function.update L a A) a b c
      + s * triOriented (Function.update L a B) a b c
  rw [hU1, hU2, hU3]
  rw [trace3_linear_first t s A0 B0 M N]
  rw [hUA, hUB]

lemma triOriented_update_affine (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (v a b c : Fin 4) (t s : ℝ) (A B : Fin q → Fin q → Fin q → ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hts : t + s = 1) :
    triOriented (Function.update L v (fun x y z => t * A x y z + s * B x y z)) a b c
      = t * triOriented (Function.update L v A) a b c
        + s * triOriented (Function.update L v B) a b c := by
  classical
  by_cases hva : v = a
  · subst v
    exact triOriented_update_first L a b c t s A B hab hac hbc hts
  · by_cases hvb : v = b
    · subst v
      calc
        triOriented (Function.update L b (fun x y z => t * A x y z + s * B x y z)) a b c
            = triOriented (Function.update L b (fun x y z => t * A x y z + s * B x y z))
                b c a := triOriented_cyclic _ _ _ _
        _ = t * triOriented (Function.update L b A) b c a
              + s * triOriented (Function.update L b B) b c a :=
              triOriented_update_first L b c a t s A B hbc hab.symm hac.symm hts
        _ = t * triOriented (Function.update L b A) a b c
              + s * triOriented (Function.update L b B) a b c := by
              rw [← triOriented_cyclic (L := Function.update L b A) a b c,
                ← triOriented_cyclic (L := Function.update L b B) a b c]
    · by_cases hvc : v = c
      · subst v
        calc
          triOriented (Function.update L c (fun x y z => t * A x y z + s * B x y z)) a b c
              = triOriented (Function.update L c (fun x y z => t * A x y z + s * B x y z))
                  c a b := (triOriented_cyclic _ c a b).symm
          _ = t * triOriented (Function.update L c A) c a b
                + s * triOriented (Function.update L c B) c a b :=
                triOriented_update_first L c a b t s A B hac.symm hbc.symm hab hts
          _ = t * triOriented (Function.update L c A) a b c
                + s * triOriented (Function.update L c B) a b c := by
                rw [triOriented_cyclic (L := Function.update L c A) c a b,
                  triOriented_cyclic (L := Function.update L c B) c a b]
      · have hav : a ≠ v := Ne.symm hva
        have hbv : b ≠ v := Ne.symm hvb
        have hcv : c ≠ v := Ne.symm hvc
        have hU : triOriented
            (Function.update L v (fun x y z => t * A x y z + s * B x y z)) a b c
            = triOriented L a b c := by
          unfold triOriented
          rw [marginAt_update_of_ne (L := L) (v := v) (u := a)
              (A := fun x y z => t * A x y z + s * B x y z) hav c b]
          rw [marginAt_update_of_ne (L := L) (v := v) (u := b)
              (A := fun x y z => t * A x y z + s * B x y z) hbv a c]
          rw [marginAt_update_of_ne (L := L) (v := v) (u := c)
              (A := fun x y z => t * A x y z + s * B x y z) hcv b a]
        have hUA : triOriented (Function.update L v A) a b c = triOriented L a b c := by
          unfold triOriented
          rw [marginAt_update_of_ne (L := L) (v := v) (u := a) (A := A) hav c b]
          rw [marginAt_update_of_ne (L := L) (v := v) (u := b) (A := A) hbv a c]
          rw [marginAt_update_of_ne (L := L) (v := v) (u := c) (A := A) hcv b a]
        have hUB : triOriented (Function.update L v B) a b c = triOriented L a b c := by
          unfold triOriented
          rw [marginAt_update_of_ne (L := L) (v := v) (u := a) (A := B) hav c b]
          rw [marginAt_update_of_ne (L := L) (v := v) (u := b) (A := B) hbv a c]
          rw [marginAt_update_of_ne (L := L) (v := v) (u := c) (A := B) hcv b a]
        rw [hU, hUA, hUB, ← add_mul, hts, one_mul]

noncomputable def windowT (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) : ℝ :=
  triOriented L 0 1 2 + triOriented L 0 1 3
    + triOriented L 0 2 3 + triOriented L 1 2 3

noncomputable def windowL (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) : ℝ :=
  ((q : ℝ) - quadOriented L 0 1 2 3)
    + ((q : ℝ) - quadOriented L 0 1 3 2)
    + ((q : ℝ) - quadOriented L 0 2 1 3)

lemma windowT_update_affine (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (v : Fin 4) (t s : ℝ) (A B : Fin q → Fin q → Fin q → ℝ) (hts : t + s = 1) :
    windowT (Function.update L v (fun x y z => t * A x y z + s * B x y z))
      = t * windowT (Function.update L v A)
        + s * windowT (Function.update L v B) := by
  classical
  have h1 := triOriented_update_affine L v 0 1 2 t s A B
    (by decide) (by decide) (by decide) hts
  have h2 := triOriented_update_affine L v 0 1 3 t s A B
    (by decide) (by decide) (by decide) hts
  have h3 := triOriented_update_affine L v 0 2 3 t s A B
    (by decide) (by decide) (by decide) hts
  have h4 := triOriented_update_affine L v 1 2 3 t s A B
    (by decide) (by decide) (by decide) hts
  unfold windowT
  rw [h1, h2, h3, h4]
  ring

lemma quadOriented_update_first (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (a b c d : Fin 4) (t s : ℝ) (A B : Fin q → Fin q → Fin q → ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hts : t + s = 1) :
    quadOriented (Function.update L a (fun x y z => t * A x y z + s * B x y z)) a b c d
      = t * quadOriented (Function.update L a A) a b c d
        + s * quadOriented (Function.update L a B) a b c d := by
  classical
  let A0 : Fin q → Fin q → ℝ := marginAt (fun _ : Fin 4 => A) a d b
  let B0 : Fin q → Fin q → ℝ := marginAt (fun _ : Fin 4 => B) a d b
  let M : Fin q → Fin q → ℝ := marginAt L b a c
  let N : Fin q → Fin q → ℝ := marginAt L c b d
  let P : Fin q → Fin q → ℝ := marginAt L d c a
  have hUA : quadOriented (Function.update L a A) a b c d = trace4 A0 M N P := by
    unfold quadOriented
    rw [marginAt_update_self L a d b A]
    rw [marginAt_update_of_ne (L := L) (v := a) (u := b) (A := A) hab.symm a c]
    rw [marginAt_update_of_ne (L := L) (v := a) (u := c) (A := A) hac.symm b d]
    rw [marginAt_update_of_ne (L := L) (v := a) (u := d) (A := A) had.symm c a]
  have hUB : quadOriented (Function.update L a B) a b c d = trace4 B0 M N P := by
    unfold quadOriented
    rw [marginAt_update_self L a d b B]
    rw [marginAt_update_of_ne (L := L) (v := a) (u := b) (A := B) hab.symm a c]
    rw [marginAt_update_of_ne (L := L) (v := a) (u := c) (A := B) hac.symm b d]
    rw [marginAt_update_of_ne (L := L) (v := a) (u := d) (A := B) had.symm c a]
  have hU1 : marginAt
      (Function.update L a (fun x y z => t * A x y z + s * B x y z)) a d b
      = fun x y => t * A0 x y + s * B0 x y := by
    funext x y
    rw [marginAt_update_self L a d b]
    exact marginAt_linear_const a d b t s A B x y
  have hU2 : marginAt
      (Function.update L a (fun x y z => t * A x y z + s * B x y z)) b a c = M := by
    rw [marginAt_update_of_ne (L := L) (v := a) (u := b)
      (A := fun x y z => t * A x y z + s * B x y z) hab.symm a c]
  have hU3 : marginAt
      (Function.update L a (fun x y z => t * A x y z + s * B x y z)) c b d = N := by
    rw [marginAt_update_of_ne (L := L) (v := a) (u := c)
      (A := fun x y z => t * A x y z + s * B x y z) hac.symm b d]
  have hU4 : marginAt
      (Function.update L a (fun x y z => t * A x y z + s * B x y z)) d c a = P := by
    rw [marginAt_update_of_ne (L := L) (v := a) (u := d)
      (A := fun x y z => t * A x y z + s * B x y z) had.symm c a]
  change trace4
      (marginAt (Function.update L a (fun x y z => t * A x y z + s * B x y z)) a d b)
      (marginAt (Function.update L a (fun x y z => t * A x y z + s * B x y z)) b a c)
      (marginAt (Function.update L a (fun x y z => t * A x y z + s * B x y z)) c b d)
      (marginAt (Function.update L a (fun x y z => t * A x y z + s * B x y z)) d c a)
    = t * quadOriented (Function.update L a A) a b c d
      + s * quadOriented (Function.update L a B) a b c d
  rw [hU1, hU2, hU3, hU4]
  rw [trace4_linear_first t s A0 B0 M N P]
  rw [hUA, hUB]

lemma quadOriented_update_affine (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (v a b c d : Fin 4) (t s : ℝ) (A B : Fin q → Fin q → Fin q → ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (hts : t + s = 1) :
    quadOriented (Function.update L v (fun x y z => t * A x y z + s * B x y z)) a b c d
      = t * quadOriented (Function.update L v A) a b c d
        + s * quadOriented (Function.update L v B) a b c d := by
  classical
  by_cases hva : v = a
  · subst v
    exact quadOriented_update_first L a b c d t s A B hab hac had hts
  · by_cases hvb : v = b
    · subst v
      calc
        quadOriented (Function.update L b (fun x y z => t * A x y z + s * B x y z))
            a b c d
            = quadOriented (Function.update L b (fun x y z => t * A x y z + s * B x y z))
                b c d a := quadOriented_cyclic _ _ _ _ _
        _ = t * quadOriented (Function.update L b A) b c d a
              + s * quadOriented (Function.update L b B) b c d a :=
              quadOriented_update_first L b c d a t s A B hbc hbd hab.symm hts
        _ = t * quadOriented (Function.update L b A) a b c d
              + s * quadOriented (Function.update L b B) a b c d := by
              rw [← quadOriented_cyclic (L := Function.update L b A) a b c d,
                ← quadOriented_cyclic (L := Function.update L b B) a b c d]
    · by_cases hvc : v = c
      · subst v
        calc
          quadOriented (Function.update L c (fun x y z => t * A x y z + s * B x y z))
              a b c d
              = quadOriented (Function.update L c (fun x y z => t * A x y z + s * B x y z))
                  c d a b := by
                rw [quadOriented_cyclic _ a b c d, quadOriented_cyclic _ b c d a]
          _ = t * quadOriented (Function.update L c A) c d a b
                + s * quadOriented (Function.update L c B) c d a b :=
                quadOriented_update_first L c d a b t s A B hcd hac.symm hbc.symm hts
          _ = t * quadOriented (Function.update L c A) a b c d
                + s * quadOriented (Function.update L c B) a b c d := by
                rw [← quadOriented_cyclic (L := Function.update L c A) b c d a,
                  ← quadOriented_cyclic (L := Function.update L c A) a b c d,
                  ← quadOriented_cyclic (L := Function.update L c B) b c d a,
                  ← quadOriented_cyclic (L := Function.update L c B) a b c d]
      · by_cases hvd : v = d
        · subst v
          calc
            quadOriented (Function.update L d (fun x y z => t * A x y z + s * B x y z))
                a b c d
                = quadOriented (Function.update L d (fun x y z => t * A x y z + s * B x y z))
                    d a b c := by
                  rw [quadOriented_cyclic _ a b c d, quadOriented_cyclic _ b c d a,
                    quadOriented_cyclic _ c d a b]
            _ = t * quadOriented (Function.update L d A) d a b c
                  + s * quadOriented (Function.update L d B) d a b c :=
                  quadOriented_update_first L d a b c t s A B had.symm hbd.symm hcd.symm hts
            _ = t * quadOriented (Function.update L d A) a b c d
                  + s * quadOriented (Function.update L d B) a b c d := by
                  rw [← quadOriented_cyclic (L := Function.update L d A) c d a b,
                    ← quadOriented_cyclic (L := Function.update L d A) b c d a,
                    ← quadOriented_cyclic (L := Function.update L d A) a b c d,
                    ← quadOriented_cyclic (L := Function.update L d B) c d a b,
                    ← quadOriented_cyclic (L := Function.update L d B) b c d a,
                    ← quadOriented_cyclic (L := Function.update L d B) a b c d]
        · have hav : a ≠ v := Ne.symm hva
          have hbv : b ≠ v := Ne.symm hvb
          have hcv : c ≠ v := Ne.symm hvc
          have hdv : d ≠ v := Ne.symm hvd
          have hU : quadOriented
              (Function.update L v (fun x y z => t * A x y z + s * B x y z)) a b c d
              = quadOriented L a b c d := by
            unfold quadOriented
            rw [marginAt_update_of_ne (L := L) (v := v) (u := a)
                (A := fun x y z => t * A x y z + s * B x y z) hav d b]
            rw [marginAt_update_of_ne (L := L) (v := v) (u := b)
                (A := fun x y z => t * A x y z + s * B x y z) hbv a c]
            rw [marginAt_update_of_ne (L := L) (v := v) (u := c)
                (A := fun x y z => t * A x y z + s * B x y z) hcv b d]
            rw [marginAt_update_of_ne (L := L) (v := v) (u := d)
                (A := fun x y z => t * A x y z + s * B x y z) hdv c a]
          have hUA : quadOriented (Function.update L v A) a b c d = quadOriented L a b c d := by
            unfold quadOriented
            rw [marginAt_update_of_ne (L := L) (v := v) (u := a) (A := A) hav d b]
            rw [marginAt_update_of_ne (L := L) (v := v) (u := b) (A := A) hbv a c]
            rw [marginAt_update_of_ne (L := L) (v := v) (u := c) (A := A) hcv b d]
            rw [marginAt_update_of_ne (L := L) (v := v) (u := d) (A := A) hdv c a]
          have hUB : quadOriented (Function.update L v B) a b c d = quadOriented L a b c d := by
            unfold quadOriented
            rw [marginAt_update_of_ne (L := L) (v := v) (u := a) (A := B) hav d b]
            rw [marginAt_update_of_ne (L := L) (v := v) (u := b) (A := B) hbv a c]
            rw [marginAt_update_of_ne (L := L) (v := v) (u := c) (A := B) hcv b d]
            rw [marginAt_update_of_ne (L := L) (v := v) (u := d) (A := B) hdv c a]
          rw [hU, hUA, hUB, ← add_mul, hts, one_mul]

lemma windowL_update_affine (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (v : Fin 4) (t s : ℝ) (A B : Fin q → Fin q → Fin q → ℝ) (hts : t + s = 1) :
    windowL (Function.update L v (fun x y z => t * A x y z + s * B x y z))
      = t * windowL (Function.update L v A)
        + s * windowL (Function.update L v B) := by
  classical
  have h1 := quadOriented_update_affine L v 0 1 2 3 t s A B
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hts
  have h2 := quadOriented_update_affine L v 0 1 3 2 t s A B
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hts
  have h3 := quadOriented_update_affine L v 0 2 1 3 t s A B
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hts
  unfold windowL
  rw [h1, h2, h3]
  ring_nf
  nlinarith [hts]

noncomputable def windowFunctional (L : Fin 4 → Fin q → Fin q → Fin q → ℝ) : ℝ :=
  windowL L + 3 * windowT L

lemma windowFunctional_update_affine (L : Fin 4 → Fin q → Fin q → Fin q → ℝ)
    (v : Fin 4) (t s : ℝ) (A B : Fin q → Fin q → Fin q → ℝ) (hts : t + s = 1) :
    windowFunctional (Function.update L v (fun x y z => t * A x y z + s * B x y z))
      = t * windowFunctional (Function.update L v A)
        + s * windowFunctional (Function.update L v B) := by
  unfold windowFunctional
  rw [windowL_update_affine L v t s A B hts,
    windowT_update_affine L v t s A B hts]
  ring

lemma marginAt_isCoupling2 {L : Fin 4 → Fin q → Fin q → Fin q → ℝ}
    (hL : ∀ v : Fin 4, IsCoupling (L v)) {v pred succ : Fin 4}
    (hpv : pred ≠ v) (hsv : succ ≠ v) (hps : pred ≠ succ) :
    IsCoupling2 (marginAt L v pred succ) := by
  classical
  unfold marginAt
  rw [dif_pos hpv, dif_pos hsv]
  apply localMarg_isCoupling2 (hL v)
  intro hcoord
  apply hps
  have hinj := congrArg (neighborAt v) hcoord
  simpa [neighborAt_coordIndex v pred hpv,
    neighborAt_coordIndex v succ hsv] using hinj

lemma frobDefect_nonneg_of_isCoupling2 {U : Fin q → Fin q → ℝ}
    (hU : IsCoupling2 U) : 0 ≤ frobDefect U := by
  have h := matrixDefect2_nonneg hU
  simpa [frobDefect, frobSq, matrixDefect2] using h

lemma windowT_nonneg {L : Fin 4 → Fin q → Fin q → Fin q → ℝ}
    (hL : ∀ v : Fin 4, IsCoupling (L v)) : 0 ≤ windowT L := by
  classical
  unfold windowT triOriented
  have h012 : 0 ≤ trace3 (marginAt L 0 2 1) (marginAt L 1 0 2) (marginAt L 2 1 0) := by
    apply trace3_nonneg <;>
      exact (marginAt_isCoupling2 hL (by decide) (by decide) (by decide)).1
  have h013 : 0 ≤ trace3 (marginAt L 0 3 1) (marginAt L 1 0 3) (marginAt L 3 1 0) := by
    apply trace3_nonneg <;>
      exact (marginAt_isCoupling2 hL (by decide) (by decide) (by decide)).1
  have h023 : 0 ≤ trace3 (marginAt L 0 3 2) (marginAt L 2 0 3) (marginAt L 3 2 0) := by
    apply trace3_nonneg <;>
      exact (marginAt_isCoupling2 hL (by decide) (by decide) (by decide)).1
  have h123 : 0 ≤ trace3 (marginAt L 1 3 2) (marginAt L 2 1 3) (marginAt L 3 2 1) := by
    apply trace3_nonneg <;>
      exact (marginAt_isCoupling2 hL (by decide) (by decide) (by decide)).1
  linarith

lemma windowL_nonneg {L : Fin 4 → Fin q → Fin q → Fin q → ℝ}
    (hL : ∀ v : Fin 4, IsCoupling (L v)) : 0 ≤ windowL L := by
  classical
  unfold windowL
  have hq0123 : 0 ≤ (q : ℝ) - quadOriented L 0 1 2 3 := by
    unfold quadOriented
    have hU := marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 1)
      (by decide) (by decide) (by decide)
    have hV := marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 2)
      (by decide) (by decide) (by decide)
    have hW := marginAt_isCoupling2 hL (v := 2) (pred := 1) (succ := 3)
      (by decide) (by decide) (by decide)
    have hX := marginAt_isCoupling2 hL (v := 3) (pred := 2) (succ := 0)
      (by decide) (by decide) (by decide)
    have hd := (trace4_defect_ge_half_all_pairs hU hV hW hX).1
    have hdu := frobDefect_nonneg_of_isCoupling2 hU
    have hdv := frobDefect_nonneg_of_isCoupling2 hV
    linarith
  have hq0132 : 0 ≤ (q : ℝ) - quadOriented L 0 1 3 2 := by
    unfold quadOriented
    have hU := marginAt_isCoupling2 hL (v := 0) (pred := 2) (succ := 1)
      (by decide) (by decide) (by decide)
    have hV := marginAt_isCoupling2 hL (v := 1) (pred := 0) (succ := 3)
      (by decide) (by decide) (by decide)
    have hW := marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 2)
      (by decide) (by decide) (by decide)
    have hX := marginAt_isCoupling2 hL (v := 2) (pred := 3) (succ := 0)
      (by decide) (by decide) (by decide)
    have hd := (trace4_defect_ge_half_all_pairs hU hV hW hX).1
    have hdu := frobDefect_nonneg_of_isCoupling2 hU
    have hdv := frobDefect_nonneg_of_isCoupling2 hV
    linarith
  have hq0213 : 0 ≤ (q : ℝ) - quadOriented L 0 2 1 3 := by
    unfold quadOriented
    have hU := marginAt_isCoupling2 hL (v := 0) (pred := 3) (succ := 2)
      (by decide) (by decide) (by decide)
    have hV := marginAt_isCoupling2 hL (v := 2) (pred := 0) (succ := 1)
      (by decide) (by decide) (by decide)
    have hW := marginAt_isCoupling2 hL (v := 1) (pred := 2) (succ := 3)
      (by decide) (by decide) (by decide)
    have hX := marginAt_isCoupling2 hL (v := 3) (pred := 1) (succ := 0)
      (by decide) (by decide) (by decide)
    have hd := (trace4_defect_ge_half_all_pairs hU hV hW hX).1
    have hdu := frobDefect_nonneg_of_isCoupling2 hU
    have hdv := frobDefect_nonneg_of_isCoupling2 hV
    linarith
  linarith

end UniformTuran
