import MathPaper.UniformTuran.StatementDefs
import MathPaper.UniformTuran.TheoremMain
import MathPaper.UniformTuran.TheoremGeneral
import MathPaper.UniformTuran.TheoremGeneralSmall

/-!
# Main theorem statements (proved, zero `sorry`)

The main theorem is `thm_main` (Theorem 1.1 of the paper); `thm_general`
(Theorem 1.3) gives explicit thresholds for the upper bound and its
`k = 4, 5, 6` refinements are `thm_general_small`.
-/

namespace UniformTuran

open Finset

/-- **Theorem 1.1** (`thm:main` of the paper).

For every integer `k ≥ 4` there is `q₀(k)` such that for every finite simple graph
`F` with at least one edge and `q = χ(F) - 1 ≥ q₀(k)`:
the uniform Turán density is `B_k(q)` for even `q`, and for odd `q` it equals
`G(x_*)`, where `x_*` is the unique maximizer of `G` on `[0,∞)` and the unique
root in `[1/2, 3/2]` of the stationary equation. -/
theorem thm_main (k : ℕ) (hk : 4 ≤ k) :
    ∃ q0 : ℕ, ∀ {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
      (∃ u v : β, F.Adj u v) → q0 ≤ qOf F →
        (Even (qOf F) → uniformTuránDensity k (suspension F k) = Bk k (qOf F)) ∧
        (Odd (qOf F) →
          ∃ xstar : ℝ,
            IsOddMaximizer k (qOf F) xstar ∧
            xstar ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) ∧
            stationaryEquation k (qOf F) xstar ∧
            uniformTuránDensity k (suspension F k) = Gk k (qOf F) xstar ∧
            (∀ x : ℝ, x ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) →
              stationaryEquation k (qOf F) x → x = xstar) ∧
            (∀ x : ℝ, 0 ≤ x → Gk k (qOf F) x = Gk k (qOf F) xstar → x = xstar)) :=
  thm_main_holds k hk

/-- **Theorem 1.3** (`thm:general` of the paper), the part with the explicit
threshold `Q_k` that works for every `k ≥ 4`. -/
theorem thm_general (k : ℕ) (hk : 4 ≤ k) :
    ∀ {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
      (∃ u v : β, F.Adj u v) → Qk k ≤ qOf F →
        uniformTuránDensity k (suspension F k) ≤ Bk k (qOf F) ∧
        (Even (qOf F) → uniformTuránDensity k (suspension F k) = Bk k (qOf F)) :=
  thm_general_holds k hk

/-- **Theorem 1.3**, the improved explicit ranges `k = 4, 5, 6`. -/
theorem thm_general_small (k : ℕ) (hk : k = 4 ∨ k = 5 ∨ k = 6) :
    ∀ {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
      (∃ u v : β, F.Adj u v) → explicitThreshold k ≤ qOf F →
        uniformTuránDensity k (suspension F k) ≤ Bk k (qOf F) ∧
        (Even (qOf F) → uniformTuránDensity k (suspension F k) = Bk k (qOf F)) :=
  thm_general_small_holds k hk

end UniformTuran
