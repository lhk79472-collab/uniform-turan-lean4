import MathPaper.UniformTuran.Section6NearEquality
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Convex.Birkhoff

/-!
# Section 7: two-dimensional couplings and cycle traces

This file starts the formalization of `sec:windows` / `sec:local`.
We use the explicit cycle-sum form of matrix traces:
`trace3 U V W = tr (U V W)` and `trace4 U V W X = tr (U V W X)`.
-/

namespace UniformTuran

open Finset

variable {q : ℕ}

/-- A two-dimensional coupling (doubly stochastic matrix). -/
def IsCoupling2 (U : Fin q → Fin q → ℝ) : Prop :=
  (∀ a b, 0 ≤ U a b)
    ∧ (∀ a, (∑ b : Fin q, U a b) = 1)
    ∧ (∀ b, (∑ a : Fin q, U a b) = 1)

noncomputable def trace3 (U V W : Fin q → Fin q → ℝ) : ℝ :=
  ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, U a b * V b c * W c a

noncomputable def trace4 (U V W X : Fin q → Fin q → ℝ) : ℝ :=
  ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
    U a b * V b c * W c d * X d a

noncomputable def matrixDefect2 (U : Fin q → Fin q → ℝ) : ℝ :=
  (q : ℝ) - ∑ a : Fin q, ∑ b : Fin q, U a b ^ 2

lemma trace3_nonneg {U V W : Fin q → Fin q → ℝ}
    (hU : ∀ a b, 0 ≤ U a b) (hV : ∀ a b, 0 ≤ V a b) (hW : ∀ a b, 0 ≤ W a b) :
    0 ≤ trace3 U V W := by
  unfold trace3
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  apply Finset.sum_nonneg
  intro c _
  exact mul_nonneg (mul_nonneg (hU a b) (hV b c)) (hW c a)

lemma trace3_linear_first (t s : ℝ) (A B V W : Fin q → Fin q → ℝ) :
    trace3 (fun a b => t * A a b + s * B a b) V W
      = t * trace3 A V W + s * trace3 B V W := by
  unfold trace3
  have hpoint : ∀ a b c : Fin q,
      (t * A a b + s * B a b) * V b c * W c a
        = t * (A a b * V b c * W c a) + s * (B a b * V b c * W c a) := by
    intro a b c
    ring
  simp_rw [hpoint, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]

lemma trace3_linear_second (t s : ℝ) (U V1 V2 W : Fin q → Fin q → ℝ) :
    trace3 U (fun b c => t * V1 b c + s * V2 b c) W
      = t * trace3 U V1 W + s * trace3 U V2 W := by
  unfold trace3
  have hpoint : ∀ a b c : Fin q,
      U a b * (t * V1 b c + s * V2 b c) * W c a
        = t * (U a b * V1 b c * W c a) + s * (U a b * V2 b c * W c a) := by
    intro a b c
    ring
  simp_rw [hpoint, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]

lemma trace3_linear_third (t s : ℝ) (U V W1 W2 : Fin q → Fin q → ℝ) :
    trace3 U V (fun c a => t * W1 c a + s * W2 c a)
      = t * trace3 U V W1 + s * trace3 U V W2 := by
  unfold trace3
  have hpoint : ∀ a b c : Fin q,
      U a b * V b c * (t * W1 c a + s * W2 c a)
        = t * (U a b * V b c * W1 c a) + s * (U a b * V b c * W2 c a) := by
    intro a b c
    ring
  simp_rw [hpoint, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]

lemma sum_rotate3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c)
      = ∑ b : β, ∑ c : γ, ∑ a : α, f a b c := by
  classical
  calc
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c)
        = ∑ b : β, ∑ a : α, ∑ c : γ, f a b c := Finset.sum_comm
    _ = ∑ b : β, ∑ c : γ, ∑ a : α, f a b c := by
          apply Finset.sum_congr rfl
          intro b _
          exact Finset.sum_comm

lemma trace3_rotate_left (U V W : Fin q → Fin q → ℝ) :
    trace3 U V W = trace3 V W U := by
  unfold trace3
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, U a b * V b c * W c a)
        = ∑ b : Fin q, ∑ c : Fin q, ∑ a : Fin q, U a b * V b c * W c a :=
          sum_rotate3 (fun a b c : Fin q => U a b * V b c * W c a)
    _ = ∑ b : Fin q, ∑ c : Fin q, ∑ a : Fin q, V b c * W c a * U a b := by
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro c _
          apply Finset.sum_congr rfl
          intro a _
          ring

lemma trace4_nonneg {U V W X : Fin q → Fin q → ℝ}
    (hU : ∀ a b, 0 ≤ U a b) (hV : ∀ a b, 0 ≤ V a b)
    (hW : ∀ a b, 0 ≤ W a b) (hX : ∀ a b, 0 ≤ X a b) :
    0 ≤ trace4 U V W X := by
  unfold trace4
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  apply Finset.sum_nonneg
  intro c _
  apply Finset.sum_nonneg
  intro d _
  exact mul_nonneg (mul_nonneg (mul_nonneg (hU a b) (hV b c)) (hW c d)) (hX d a)

lemma trace4_linear_first (t s : ℝ) (A B V W X : Fin q → Fin q → ℝ) :
    trace4 (fun a b => t * A a b + s * B a b) V W X
      = t * trace4 A V W X + s * trace4 B V W X := by
  unfold trace4
  have hpoint : ∀ a b c d : Fin q,
      (t * A a b + s * B a b) * V b c * W c d * X d a
        = t * (A a b * V b c * W c d * X d a)
          + s * (B a b * V b c * W c d * X d a) := by
    intro a b c d
    ring
  simp_rw [hpoint, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]

lemma trace4_linear_second (t s : ℝ) (U V1 V2 W X : Fin q → Fin q → ℝ) :
    trace4 U (fun b c => t * V1 b c + s * V2 b c) W X
      = t * trace4 U V1 W X + s * trace4 U V2 W X := by
  unfold trace4
  have hpoint : ∀ a b c d : Fin q,
      U a b * (t * V1 b c + s * V2 b c) * W c d * X d a
        = t * (U a b * V1 b c * W c d * X d a)
          + s * (U a b * V2 b c * W c d * X d a) := by
    intro a b c d
    ring
  simp_rw [hpoint, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]

lemma trace4_linear_third (t s : ℝ) (U V W1 W2 X : Fin q → Fin q → ℝ) :
    trace4 U V (fun c d => t * W1 c d + s * W2 c d) X
      = t * trace4 U V W1 X + s * trace4 U V W2 X := by
  unfold trace4
  have hpoint : ∀ a b c d : Fin q,
      U a b * V b c * (t * W1 c d + s * W2 c d) * X d a
        = t * (U a b * V b c * W1 c d * X d a)
          + s * (U a b * V b c * W2 c d * X d a) := by
    intro a b c d
    ring
  simp_rw [hpoint, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]

lemma trace4_linear_fourth (t s : ℝ) (U V W X1 X2 : Fin q → Fin q → ℝ) :
    trace4 U V W (fun d a => t * X1 d a + s * X2 d a)
      = t * trace4 U V W X1 + s * trace4 U V W X2 := by
  unfold trace4
  have hpoint : ∀ a b c d : Fin q,
      U a b * V b c * W c d * (t * X1 d a + s * X2 d a)
        = t * (U a b * V b c * W c d * X1 d a)
          + s * (U a b * V b c * W c d * X2 d a) := by
    intro a b c d
    ring
  simp_rw [hpoint, Finset.sum_add_distrib]
  simp_rw [← Finset.mul_sum]

lemma matrixDefect2_nonneg {U : Fin q → Fin q → ℝ}
    (hU : IsCoupling2 U) : 0 ≤ matrixDefect2 U := by
  unfold matrixDefect2
  have hsq : (∑ a : Fin q, ∑ b : Fin q, U a b ^ 2) ≤ (q : ℝ) := by
    calc
      (∑ a : Fin q, ∑ b : Fin q, U a b ^ 2)
          ≤ (∑ a : Fin q, ∑ b : Fin q, U a b) := by
            apply Finset.sum_le_sum
            intro a _
            apply Finset.sum_le_sum
            intro b _
            have h01 : U a b ≤ 1 := by
              have hle : U a b ≤ ∑ b' : Fin q, U a b' :=
                Finset.single_le_sum (f := fun b' : Fin q => U a b')
                  (fun b' _ => hU.1 a b') (Finset.mem_univ b)
              rw [hU.2.1 a] at hle
              exact hle
            nlinarith [hU.1 a b]
      _ = (q : ℝ) := by
        calc
          (∑ a : Fin q, ∑ b : Fin q, U a b) = ∑ a : Fin q, (1 : ℝ) := by
            apply Finset.sum_congr rfl
            intro a _
            exact hU.2.1 a
          _ = (q : ℝ) := by simp
  linarith

noncomputable def matMul (U V : Fin q → Fin q → ℝ) : Fin q → Fin q → ℝ :=
  fun a b => ∑ c : Fin q, U a c * V c b

lemma isCoupling2_matMul {U V : Fin q → Fin q → ℝ}
    (hU : IsCoupling2 U) (hV : IsCoupling2 V) :
    IsCoupling2 (matMul U V) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    unfold matMul
    exact Finset.sum_nonneg (fun c _ => mul_nonneg (hU.1 a c) (hV.1 c b))
  · intro a
    unfold matMul
    calc
      (∑ b : Fin q, ∑ c : Fin q, U a c * V c b)
          = ∑ c : Fin q, ∑ b : Fin q, U a c * V c b := Finset.sum_comm
      _ = ∑ c : Fin q, U a c * ∑ b : Fin q, V c b := by
            apply Finset.sum_congr rfl
            intro c _
            rw [Finset.mul_sum]
      _ = ∑ c : Fin q, U a c := by
            apply Finset.sum_congr rfl
            intro c _
            rw [hV.2.1 c, mul_one]
      _ = 1 := hU.2.1 a
  · intro b
    unfold matMul
    calc
      (∑ a : Fin q, ∑ c : Fin q, U a c * V c b)
          = ∑ c : Fin q, ∑ a : Fin q, U a c * V c b := Finset.sum_comm
      _ = ∑ c : Fin q, (∑ a : Fin q, U a c) * V c b := by
            apply Finset.sum_congr rfl
            intro c _
            rw [Finset.sum_mul]
      _ = ∑ c : Fin q, V c b := by
            apply Finset.sum_congr rfl
            intro c _
            rw [hU.2.2 c, one_mul]
      _ = 1 := hV.2.2 b

noncomputable def matTranspose (U : Fin q → Fin q → ℝ) : Fin q → Fin q → ℝ :=
  fun a b => U b a

lemma isCoupling2_transpose {U : Fin q → Fin q → ℝ} (hU : IsCoupling2 U) :
    IsCoupling2 (matTranspose U) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    exact hU.1 b a
  · intro a
    exact hU.2.2 a
  · intro b
    exact hU.2.1 b

lemma frobSq_matTranspose (U : Fin q → Fin q → ℝ) :
    frobSq (matTranspose U) = frobSq U := by
  unfold frobSq matTranspose
  rw [Finset.sum_comm]

lemma matTranspose_matMul (U V : Fin q → Fin q → ℝ) :
    matTranspose (matMul U V)
      = matMul (matTranspose V) (matTranspose U) := by
  funext a b
  unfold matTranspose matMul
  apply Finset.sum_congr rfl
  intro c _
  ring

lemma weighted_sq_sum_le {w t : Fin q → ℝ} (hw : ∀ i : Fin q, 0 ≤ w i) :
    (∑ i : Fin q, w i * t i) ^ 2
      ≤ (∑ i : Fin q, w i) * (∑ i : Fin q, w i * t i ^ 2) := by
  classical
  have h1 : (∑ i : Fin q, Real.sqrt (w i) * (Real.sqrt (w i) * t i))
      = ∑ i : Fin q, w i * t i := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      Real.sqrt (w i) * (Real.sqrt (w i) * t i) = (Real.sqrt (w i)) ^ 2 * t i := by ring
      _ = w i * t i := by rw [Real.sq_sqrt (hw i)]
  have h2 : (∑ i : Fin q, (Real.sqrt (w i)) ^ 2) = ∑ i : Fin q, w i := by
    apply Finset.sum_congr rfl
    intro i _
    exact Real.sq_sqrt (hw i)
  have h3 : (∑ i : Fin q, (Real.sqrt (w i) * t i) ^ 2)
      = ∑ i : Fin q, w i * t i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have hcs := sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin q)))
    (fun i : Fin q => Real.sqrt (w i))
    (fun i : Fin q => Real.sqrt (w i) * t i)
  rw [h1, h2, h3] at hcs
  exact hcs

lemma sum_comm3 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c)
      = ∑ c : γ, ∑ b : β, ∑ a : α, f a b c := by
  classical
  calc
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c)
        = ∑ b : β, ∑ a : α, ∑ c : γ, f a b c := Finset.sum_comm
    _ = ∑ b : β, ∑ c : γ, ∑ a : α, f a b c := by
          apply Finset.sum_congr rfl
          intro b _
          exact Finset.sum_comm
    _ = ∑ c : γ, ∑ b : β, ∑ a : α, f a b c := Finset.sum_comm

lemma frobSq_matMul_le_left {M T : Fin q → Fin q → ℝ} (hM : IsCoupling2 M) :
    frobSq (matMul M T) ≤ frobSq T := by
  classical
  unfold frobSq matMul
  calc
    (∑ a : Fin q, ∑ b : Fin q, (∑ c : Fin q, M a c * T c b) ^ 2)
        ≤ ∑ a : Fin q, ∑ b : Fin q,
            ((∑ c : Fin q, M a c) * (∑ c : Fin q, M a c * T c b ^ 2)) := by
          apply Finset.sum_le_sum
          intro a _
          apply Finset.sum_le_sum
          intro b _
          exact weighted_sq_sum_le (fun c => hM.1 a c)
    _ = ∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, M a c * T c b ^ 2 := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          rw [hM.2.1 a, one_mul]
    _ = ∑ c : Fin q, ∑ b : Fin q, ∑ a : Fin q, M a c * T c b ^ 2 := by
          exact sum_comm3 (fun a b c : Fin q => M a c * T c b ^ 2)
    _ = ∑ c : Fin q, ∑ b : Fin q, T c b ^ 2 := by
          apply Finset.sum_congr rfl
          intro c _
          apply Finset.sum_congr rfl
          intro b _
          rw [← Finset.sum_mul, hM.2.2 c, one_mul]
    _ = ∑ c : Fin q, ∑ b : Fin q, T c b ^ 2 := rfl

lemma frobSq_matMul_le_right {U V : Fin q → Fin q → ℝ}
    (hV : IsCoupling2 V) : frobSq (matMul U V) ≤ frobSq U := by
  have h := frobSq_matMul_le_left (M := matTranspose V) (T := matTranspose U)
    (isCoupling2_transpose hV)
  rw [← matTranspose_matMul, frobSq_matTranspose, frobSq_matTranspose] at h
  exact h

lemma trace4_le_half_frobSq {U V W X : Fin q → Fin q → ℝ}
    (hV : IsCoupling2 V) (hW : IsCoupling2 W) :
    trace4 U V W X ≤ (frobSq U + frobSq X) / 2 := by
  classical
  let H : Fin q → Fin q → ℝ := matMul V (matMul W X)
  have htrace : trace4 U V W X = ∑ a : Fin q, ∑ b : Fin q, U a b * H b a := by
    unfold trace4 H matMul
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hcs : 2 * trace4 U V W X ≤ frobSq U + frobSq H := by
    rw [htrace]
    unfold frobSq
    calc
      2 * (∑ a : Fin q, ∑ b : Fin q, U a b * H b a)
          = ∑ a : Fin q, ∑ b : Fin q, 2 * (U a b * H b a) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
      _ ≤ ∑ a : Fin q, ∑ b : Fin q, (U a b ^ 2 + H b a ^ 2) := by
            apply Finset.sum_le_sum
            intro a _
            apply Finset.sum_le_sum
            intro b _
            nlinarith [sq_nonneg (U a b - H b a)]
      _ = (∑ a : Fin q, ∑ b : Fin q, U a b ^ 2)
            + (∑ a : Fin q, ∑ b : Fin q, H b a ^ 2) := by
            simp_rw [Finset.sum_add_distrib]
      _ = frobSq U + frobSq H := by
            unfold frobSq
            rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q)))
              (t := (Finset.univ : Finset (Fin q)))
              (f := fun a b : Fin q => H b a ^ 2)]
  have hHle : frobSq H ≤ frobSq X := by
    have h1 : frobSq H ≤ frobSq (matMul W X) := by
      change frobSq (matMul V (matMul W X)) ≤ frobSq (matMul W X)
      exact frobSq_matMul_le_left hV
    have h2 : frobSq (matMul W X) ≤ frobSq X := frobSq_matMul_le_left hW
    linarith
  linarith

lemma trace4_defect_ge_half {U V W X : Fin q → Fin q → ℝ}
    (hV : IsCoupling2 V) (hW : IsCoupling2 W) :
    ((q : ℝ) - trace4 U V W X)
      ≥ (frobDefect U + frobDefect X) / 2 := by
  have h := trace4_le_half_frobSq (U := U) (V := V) (W := W) (X := X) hV hW
  unfold frobDefect
  linarith

lemma trace4_rotate_left (U V W X : Fin q → Fin q → ℝ) :
    trace4 U V W X = trace4 V W X U := by
  classical
  unfold trace4
  calc
    (∑ a : Fin q, ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q,
        U a b * V b c * W c d * X d a)
        = ∑ b : Fin q, ∑ c : Fin q, ∑ a : Fin q, ∑ d : Fin q,
            U a b * V b c * W c d * X d a := by
          exact sum_rotate3 (fun a b c : Fin q =>
            ∑ d : Fin q, U a b * V b c * W c d * X d a)
    _ = ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q, ∑ a : Fin q,
            U a b * V b c * W c d * X d a := by
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro c _
          exact Finset.sum_comm
    _ = ∑ b : Fin q, ∑ c : Fin q, ∑ d : Fin q, ∑ a : Fin q,
          V b c * W c d * X d a * U a b := by
          apply Finset.sum_congr rfl
          intro b _
          apply Finset.sum_congr rfl
          intro c _
          apply Finset.sum_congr rfl
          intro d _
          apply Finset.sum_congr rfl
          intro a _
          ring

lemma trace4_rotate_right (U V W X : Fin q → Fin q → ℝ) :
    trace4 U V W X = trace4 X U V W := by
  rw [trace4_rotate_left U V W X, trace4_rotate_left V W X U,
    trace4_rotate_left W X U V]

lemma trace4_defect_ge_half_adjacent {U V W X : Fin q → Fin q → ℝ}
    (hU : IsCoupling2 U) (hV : IsCoupling2 V) (hW : IsCoupling2 W)
    (hX : IsCoupling2 X) :
    ((q : ℝ) - trace4 U V W X) ≥ (frobDefect U + frobDefect V) / 2
      ∧ ((q : ℝ) - trace4 U V W X) ≥ (frobDefect V + frobDefect W) / 2
      ∧ ((q : ℝ) - trace4 U V W X) ≥ (frobDefect W + frobDefect X) / 2
      ∧ ((q : ℝ) - trace4 U V W X) ≥ (frobDefect X + frobDefect U) / 2 := by
  have h1 := trace4_defect_ge_half (U := V) (V := W) (W := X) (X := U) hW hX
  have h2 := trace4_defect_ge_half (U := W) (V := X) (W := U) (X := V) hX hU
  have h3 := trace4_defect_ge_half (U := X) (V := U) (W := V) (X := W) hU hV
  have h4 := trace4_defect_ge_half (U := U) (V := V) (W := W) (X := X) hV hW
  have r1 := trace4_rotate_left U V W X
  have r2 := trace4_rotate_left V W X U
  have r3 := trace4_rotate_left W X U V
  rw [← r1] at h1
  rw [← r2] at h2
  rw [← r1] at h2
  rw [← r3] at h3
  rw [← r2] at h3
  rw [← r1] at h3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma trace4_le_half_opposite_frobSq {U V W X : Fin q → Fin q → ℝ}
    (hV : IsCoupling2 V) (hX : IsCoupling2 X) :
    trace4 U V W X ≤ (frobSq U + frobSq W) / 2 := by
  classical
  let A : Fin q → Fin q → ℝ := matMul U V
  let B : Fin q → Fin q → ℝ := matMul W X
  have htr : trace4 U V W X = ∑ a : Fin q, ∑ c : Fin q, A a c * B c a := by
    unfold trace4 A B matMul
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm] -- b and c
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hcs : 2 * trace4 U V W X ≤ frobSq A + frobSq B := by
    rw [htr]
    unfold frobSq
    calc
      2 * (∑ a : Fin q, ∑ c : Fin q, A a c * B c a)
          = ∑ a : Fin q, ∑ c : Fin q, 2 * (A a c * B c a) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            rw [Finset.mul_sum]
      _ ≤ ∑ a : Fin q, ∑ c : Fin q, (A a c ^ 2 + B c a ^ 2) := by
            apply Finset.sum_le_sum
            intro a _
            apply Finset.sum_le_sum
            intro c _
            nlinarith [sq_nonneg (A a c - B c a)]
      _ = (∑ a : Fin q, ∑ c : Fin q, A a c ^ 2)
            + (∑ a : Fin q, ∑ c : Fin q, B c a ^ 2) := by
            simp_rw [Finset.sum_add_distrib]
      _ = frobSq A + frobSq B := by
            unfold frobSq
            rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q)))
              (t := (Finset.univ : Finset (Fin q)))
              (f := fun a c : Fin q => B c a ^ 2)]
  have hA : frobSq A ≤ frobSq U := frobSq_matMul_le_right (U := U) (V := V) hV
  have hB : frobSq B ≤ frobSq W := frobSq_matMul_le_right (U := W) (V := X) hX
  linarith

lemma trace4_defect_ge_half_opposite {U V W X : Fin q → Fin q → ℝ}
    (hV : IsCoupling2 V) (hX : IsCoupling2 X) :
    ((q : ℝ) - trace4 U V W X) ≥ (frobDefect U + frobDefect W) / 2 := by
  have h := trace4_le_half_opposite_frobSq (U := U) (V := V) (W := W) (X := X) hV hX
  unfold frobDefect
  linarith

lemma trace4_defect_ge_half_all_pairs {U V W X : Fin q → Fin q → ℝ}
    (hU : IsCoupling2 U) (hV : IsCoupling2 V) (hW : IsCoupling2 W)
    (hX : IsCoupling2 X) :
    ((q : ℝ) - trace4 U V W X) ≥ (frobDefect U + frobDefect V) / 2
      ∧ ((q : ℝ) - trace4 U V W X) ≥ (frobDefect U + frobDefect W) / 2
      ∧ ((q : ℝ) - trace4 U V W X) ≥ (frobDefect U + frobDefect X) / 2
      ∧ ((q : ℝ) - trace4 U V W X) ≥ (frobDefect V + frobDefect W) / 2
      ∧ ((q : ℝ) - trace4 U V W X) ≥ (frobDefect V + frobDefect X) / 2
      ∧ ((q : ℝ) - trace4 U V W X) ≥ (frobDefect W + frobDefect X) / 2 := by
  have hadj := trace4_defect_ge_half_adjacent hU hV hW hX
  have hUW := trace4_defect_ge_half_opposite (U := U) (V := V) (W := W) (X := X) hV hX
  have hVX := trace4_defect_ge_half_opposite (U := V) (V := W) (W := X) (X := U) hW hU
  rw [← trace4_rotate_left U V W X] at hVX
  exact ⟨hadj.1, hUW, by linarith [hadj.2.2.2], hadj.2.1, hVX, hadj.2.2.1⟩

noncomputable def permMatrix (π : Equiv.Perm (Fin q)) : Fin q → Fin q → ℝ :=
  fun a b => if π a = b then 1 else 0

lemma permMatrix_isCoupling2 (π : Equiv.Perm (Fin q)) :
    IsCoupling2 (permMatrix π) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    unfold permMatrix
    split_ifs <;> norm_num
  · intro a
    unfold permMatrix
    simp
  · intro b
    unfold permMatrix
    have hfun : ∀ a : Fin q,
        (if π a = b then (1 : ℝ) else 0)
          = (if a = π.symm b then (1 : ℝ) else 0) := by
      intro a
      by_cases h : a = π.symm b
      · subst a
        simp
      · have hne : π a ≠ b := by
          intro he
          apply h
          exact (Equiv.apply_eq_iff_eq_symm_apply π).mp he
        simp [h, hne]
    simp_rw [hfun]
    simp

lemma frobSq_permMatrix (π : Equiv.Perm (Fin q)) :
    frobSq (permMatrix π) = (q : ℝ) := by
  classical
  unfold frobSq permMatrix
  have hinner : ∀ a : Fin q,
      (∑ b : Fin q, (if π a = b then (1 : ℝ) else 0) ^ 2) = 1 := by
    intro a
    simp
  simp_rw [hinner]
  simp

lemma matrixDefect2_permMatrix (π : Equiv.Perm (Fin q)) :
    matrixDefect2 (permMatrix π) = 0 := by
  change (q : ℝ) - frobSq (permMatrix π) = 0
  rw [frobSq_permMatrix]
  ring

lemma exists_convex_sum_permMatrix_of_isCoupling2
    {U : Fin q → Fin q → ℝ} (hU : IsCoupling2 U) :
    ∃ w : Equiv.Perm (Fin q) → ℝ,
      (∀ σ : Equiv.Perm (Fin q), 0 ≤ w σ)
        ∧ (∑ σ : Equiv.Perm (Fin q), w σ) = 1
        ∧ ∀ a b : Fin q, U a b = ∑ σ : Equiv.Perm (Fin q), w σ * permMatrix σ a b := by
  classical
  have hmem : (Matrix.of U : Matrix (Fin q) (Fin q) ℝ) ∈
      doublyStochastic ℝ (Fin q) := by
    rw [mem_doublyStochastic_iff_sum]
    exact ⟨hU.1, hU.2.1, hU.2.2⟩
  rcases exists_eq_sum_perm_of_mem_doublyStochastic hmem with ⟨w, hw0, hwsum, heq⟩
  refine ⟨w, hw0, hwsum, ?_⟩
  intro a b
  calc
    U a b = (Matrix.of U : Matrix (Fin q) (Fin q) ℝ) a b := rfl
    _ = (∑ σ : Equiv.Perm (Fin q), w σ • Equiv.Perm.permMatrix ℝ σ) a b :=
          (congrFun (congrFun heq a) b).symm
    _ = ∑ σ : Equiv.Perm (Fin q), w σ * permMatrix σ a b := by
          simp [Matrix.sum_apply, Matrix.smul_apply, permMatrix, Equiv.Perm.permMatrix,
            Equiv.toPEquiv_apply]

end UniformTuran
