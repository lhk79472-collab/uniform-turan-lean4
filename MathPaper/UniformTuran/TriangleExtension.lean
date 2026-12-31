import MathPaper.UniformTuran.CoreExtensionMain
import MathPaper.UniformTuran.ClosureNumbers

/-!
# Triangle core extension

The triangle case of `lem:odd-reduction`: any graph containing a triangle
on a vertex set `S` of size three costs at most a factor `M^(r-2)`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

/-- A graph containing a fixed triangle on `S` has its event bounded by the
triangle event times `M ^ (graphRank G + 1 - |S|)`. -/
theorem triangle_core_extension [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ}
    {G : SimpleGraph (Fin k)} {S : Finset (Fin k)} (hcard : S.card = 3)
    (hgeometry : ∀ i j, i ∈ S → j ∈ S → i ≠ j → G.Adj i j)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M)
    {E : (Fin k → γ) → Prop} [DecidablePred E] (hE : IndepOfSet S E) :
    eventProb μ (fun c => GraphEvent R G c ∧ E c)
      ≤ M ^ (graphRank G + 1 - S.card) *
          eventProb μ (fun c => GraphEvent R (cliqueOn S) c ∧ E c) := by
  classical
  have hS : S.Nonempty := Finset.card_pos.mp (by omega)
  have hJG : cliqueOn S ≤ G := by
    intro i j hij
    exact hgeometry i j hij.2.1 hij.2.2 hij.1
  have hconn : ∀ i ∈ S, ∀ j ∈ S, (cliqueOn S).Reachable i j := by
    intro i hi j hj
    by_cases hij : i = j
    · subst j
      exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨SimpleGraph.Walk.cons (by simp [cliqueOn_adj, hij, hi, hj])
        SimpleGraph.Walk.nil⟩
  have hJ : ∀ i j, (cliqueOn S).Adj i j → i ∈ S ∧ j ∈ S := by
    intro i j h
    rw [cliqueOn_adj] at h
    exact ⟨h.2.1, h.2.2⟩
  exact core_extension hμ hJ hconn hS hJG hM0 hM hE

theorem pGraph_triangle_core_extension [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ}
    {G : SimpleGraph (Fin k)} {S : Finset (Fin k)} (hcard : S.card = 3)
    (hgeometry : ∀ i j, i ∈ S → j ∈ S → i ≠ j → G.Adj i j)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    pGraph μ R G ≤ M ^ (graphRank G + 1 - S.card) *
        pGraph μ R (cliqueOn S) := by
  classical
  have hE : IndepOfSet S (fun _ : Fin k → γ => True) := by
    intro c d hcd
    constructor <;> intro _ <;> trivial
  have h := triangle_core_extension hμ hcard hgeometry hM0 hM hE
  simpa [pGraph] using h

theorem pGraph_le_tau_of_contains_triangle [Nonempty γ]
    {μ : γ → ℝ} (hμ : IsProbability μ) {R : PairRelations k γ}
    {G : SimpleGraph (Fin k)} {S : Finset (Fin k)} (hcard : S.card = 3)
    (hgeometry : ∀ i j, i ∈ S → j ∈ S → i ≠ j → G.Adj i j)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (i j v : Fin k), i < j → (v = i ∨ v = j) → ∀ a : γ,
      μ a ≠ 0 → fcond μ R i j v a ≤ M) :
    pGraph μ R G ≤ M ^ (graphRank G + 1 - S.card) * tau μ R := by
  classical
  have h := pGraph_triangle_core_extension (k := k) (γ := γ)
    hμ hcard hgeometry hM0 hM
  have hmem : S ∈ triangles k := by simp [triangles, hcard]
  have hSle : pGraph μ R (cliqueOn S) ≤ tau μ R := by
    unfold tau
    exact Finset.single_le_sum (f := fun T : Finset (Fin k) =>
        pGraph μ R (cliqueOn T)) (fun T _ => pGraph_nonneg hμ.1 R _) hmem
  have hpow : 0 ≤ M ^ (graphRank G + 1 - S.card) := pow_nonneg hM0 _
  exact h.trans (mul_le_mul_of_nonneg_left hSle hpow)
end UniformTuran
