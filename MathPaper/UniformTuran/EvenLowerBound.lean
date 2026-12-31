import MathPaper.UniformTuran.CountingRecurrence
import MathPaper.UniformTuran.PaletteTheorem

/-!
# Lower bound for the even construction

Combines the counting theorem with the palette-theorem lower-bound interface.
-/

namespace UniformTuran

open Finset

/-- For an even `q`, any fixed-point-free involution `p` on `Fin q` produces an
admissible palette of density `B_k(q)`; hence `B_k(q)` is a lower bound for
the uniform Turán density. -/
theorem even_lower_bound {k q : ℕ} (hk : 4 ≤ k) {p : Fin q → Fin q}
    (hp : Function.Involutive p) (hpf : ∀ x, p x ≠ x) (hkq : 2 * k ≤ q) (hqpos : 0 < q)
    {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β)
    (hcolor : ¬ F.Colorable q) :
    Bk k q ≤ uniformTuránDensity k (suspension F k) := by
  have h := labelPalette_density_le_uniformTuránDensity hk (by omega)
    (fun s => p^[s]) F hcolor
  rw [density_labelAllowed_eq_Bk hp hpf hkq hqpos] at h
  exact h

end UniformTuran