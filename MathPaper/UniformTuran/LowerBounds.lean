import MathPaper.UniformTuran.EvenConstruction
import MathPaper.UniformTuran.OddConstruction

/-!
# The lower-bound half of Theorem 1.1

Combines the unconditional even lower bound (`even_lower_bound_chromatic`)
with the odd lower bound (`odd_lower_bound_of_odd`).
-/

namespace UniformTuran

/-- **Lower bounds for Theorem 1.1.**  For `k ≥ 4`, `q₀(k) = 2k + 3` already
suffices for both parities:
- for even `q = χ(F) - 1 ≥ q₀`, `B_k(q)` is a lower bound;
- for odd `q`, every value `G_k(q, x)` with `x ≥ 0` is a lower bound. -/
theorem main_lower_bound (k : ℕ) (hk : 4 ≤ k) :
    ∃ q0 : ℕ, ∀ {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
      (∃ u v : β, F.Adj u v) → q0 ≤ qOf F →
        (Even (qOf F) → Bk k (qOf F) ≤ uniformTuránDensity k (suspension F k)) ∧
        (Odd (qOf F) → ∀ x : ℝ, 0 ≤ x →
          Gk k (qOf F) x ≤ uniformTuránDensity k (suspension F k)) := by
  refine ⟨2 * k + 3, ?_⟩
  intro β _ _ F _ hq
  have hqpos : 0 < qOf F := by omega
  constructor
  · intro hEven
    exact even_lower_bound_chromatic hk F hqpos hEven (by omega)
  · intro hOdd x hx
    exact odd_lower_bound_of_odd hk hOdd (by omega) x hx F
      (not_colorable_of_qOf_eq F hqpos rfl)

end UniformTuran