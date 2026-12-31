import MathPaper.UniformTuran.SmallK4
import MathPaper.UniformTuran.SmallK5
import MathPaper.UniformTuran.SmallK6

/-!
# Theorem 1.3 (`thm:general`), small `k = 4, 5, 6` explicit ranges

Combines the refined bounds `admissible_palette_density_le_Bk_4` (`q ≥ 1300`),
`admissible_palette_density_le_Bk_5` (`q ≥ 8400`), and
`admissible_palette_density_le_Bk_6` (`q ≥ 150000`) with `thm_palette` and
`even_lower_bound_chromatic` to prove `thm_general_small_holds`.
-/

namespace UniformTuran

/-- **Theorem 1.3**, the improved explicit ranges `k = 4, 5, 6`. -/
theorem thm_general_small_holds (k : ℕ) (hk : k = 4 ∨ k = 5 ∨ k = 6) :
    ∀ {β : Type*} [Fintype β] [DecidableEq β] (F : SimpleGraph β),
      (∃ u v : β, F.Adj u v) → explicitThreshold k ≤ qOf F →
        uniformTuránDensity k (suspension F k) ≤ Bk k (qOf F) ∧
        (Even (qOf F) → uniformTuránDensity k (suspension F k) = Bk k (qOf F)) := by
  intro β _ _ F hedge hqT
  haveI : Nonempty β := by
    rcases hedge with ⟨u0, _, _⟩
    exact ⟨u0⟩
  have hcol : F.Colorable (qOf F + 1) := colorable_qOf_succ F hedge
  rcases hk with rfl | rfl | rfl
  · have hq : 1300 ≤ qOf F := by simpa [explicitThreshold] using hqT
    have hupper : uniformTuránDensity 4 (suspension F 4) ≤ Bk 4 (qOf F) := by
      rw [thm_palette (by omega : 3 ≤ 4) (suspension F 4)
        (suspension_isKUniform F 4 (by omega : 2 ≤ 4))]
      unfold paletteSup
      apply csSup_le
      · refine ⟨(⟨∅⟩ : Palette 4 (Fin 1)).density, 1, le_rfl, ⟨∅⟩,
          emptyPalette_admissible (by omega : 2 ≤ 4) F hedge, rfl⟩
      · rintro r ⟨c, hc, P, hP, rfl⟩
        exact admissible_palette_density_le_Bk_4 hq F hcol hc P hP
    exact ⟨hupper, fun hEven =>
      le_antisymm hupper (even_lower_bound_chromatic (by omega : 4 ≤ 4) F (by omega) hEven (by omega))⟩
  · have hq : 8400 ≤ qOf F := by simpa [explicitThreshold] using hqT
    have hupper : uniformTuránDensity 5 (suspension F 5) ≤ Bk 5 (qOf F) := by
      rw [thm_palette (by omega : 3 ≤ 5) (suspension F 5)
        (suspension_isKUniform F 5 (by omega : 2 ≤ 5))]
      unfold paletteSup
      apply csSup_le
      · refine ⟨(⟨∅⟩ : Palette 5 (Fin 1)).density, 1, le_rfl, ⟨∅⟩,
          emptyPalette_admissible (by omega : 2 ≤ 5) F hedge, rfl⟩
      · rintro r ⟨c, hc, P, hP, rfl⟩
        exact admissible_palette_density_le_Bk_5 hq F hcol hc P hP
    exact ⟨hupper, fun hEven =>
      le_antisymm hupper (even_lower_bound_chromatic (by omega : 4 ≤ 5) F (by omega) hEven (by omega))⟩
  · have hq : 150000 ≤ qOf F := by simpa [explicitThreshold] using hqT
    have hupper : uniformTuránDensity 6 (suspension F 6) ≤ Bk 6 (qOf F) := by
      rw [thm_palette (by omega : 3 ≤ 6) (suspension F 6)
        (suspension_isKUniform F 6 (by omega : 2 ≤ 6))]
      unfold paletteSup
      apply csSup_le
      · refine ⟨(⟨∅⟩ : Palette 6 (Fin 1)).density, 1, le_rfl, ⟨∅⟩,
          emptyPalette_admissible (by omega : 2 ≤ 6) F hedge, rfl⟩
      · rintro r ⟨c, hc, P, hP, rfl⟩
        exact admissible_palette_density_le_Bk_6 hq F hcol hc P hP
    exact ⟨hupper, fun hEven =>
      le_antisymm hupper (even_lower_bound_chromatic (by omega : 4 ≤ 6) F (by omega) hEven (by omega))⟩

end UniformTuran
