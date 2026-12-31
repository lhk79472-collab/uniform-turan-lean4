import MathPaper.UniformTuran.ForestTwoBoundary
import MathPaper.UniformTuran.ForestTwoLeaf
import MathPaper.UniformTuran.ForestPathKernel
import MathPaper.UniformTuran.ForestTaylorRemainderBound
import MathPaper.UniformTuran.ForestTaylorCoeff

/-!
# Kernel applied to the constant function one

`kernelApplyLeft ... 1` is the right conditional residual `fcond(...,j) - h`
(on positive mass colours), and `kernelApplyRight ... 1` is the left residual
`fcond(...,i) - h`.  Hence their squared L² norms are the two summands of
`edgeVe`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma kernelApplyLeft_one_eq_fcond {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) {i j : Fin k} (hij : i < j)
    {y : γ} (hy : μ y ≠ 0) :
    kernelApplyLeft μ R h i j (fun _ => 1) y
      = fcond μ R i j j y - h := by
  classical
  have hcw := condWeight_bad_right μ hμ.2 R (ne_of_lt hij) y
  have hfc : fcond μ R i j j y = condWeight μ (BadEdge R i j) j y := by
    unfold fcond condProb
    rw [if_neg hy]
  rw [hfc, hcw]
  unfold kernelApplyLeft
  have h1 : (∑ x : γ, μ x * (badSlice R i j x y - h) * 1)
      = ∑ x : γ, μ x * (if (x, y) ∈ R i j then (0 : ℝ) else 1) - h := by
    calc
      (∑ x : γ, μ x * (badSlice R i j x y - h) * 1)
          = ∑ x : γ, (μ x * (if (x, y) ∈ R i j then (0 : ℝ) else 1)
              - μ x * h) := by
            apply Finset.sum_congr rfl
            intro x _
            unfold badSlice
            ring
      _ = (∑ x : γ, μ x * (if (x, y) ∈ R i j then (0 : ℝ) else 1))
            - ∑ x : γ, μ x * h := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ x : γ, μ x * (if (x, y) ∈ R i j then (0 : ℝ) else 1)) - h := by
            rw [← Finset.sum_mul, hμ.2, one_mul]
  exact h1

lemma kernelApplyRight_one_eq_fcond {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) {i j : Fin k} (hij : i < j)
    {x : γ} (hx : μ x ≠ 0) :
    kernelApplyRight μ R h i j (fun _ => 1) x
      = fcond μ R i j i x - h := by
  classical
  have hcw := condWeight_bad_left μ hμ.2 R (ne_of_lt hij) x
  have hfc : fcond μ R i j i x = condWeight μ (BadEdge R i j) i x := by
    unfold fcond condProb
    rw [if_neg hx]
  rw [hfc, hcw]
  unfold kernelApplyRight
  have h1 : (∑ y : γ, μ y * (badSlice R i j x y - h) * 1)
      = ∑ y : γ, μ y * (if (x, y) ∈ R i j then (0 : ℝ) else 1) - h := by
    calc
      (∑ y : γ, μ y * (badSlice R i j x y - h) * 1)
          = ∑ y : γ, (μ y * (if (x, y) ∈ R i j then (0 : ℝ) else 1)
              - μ y * h) := by
            apply Finset.sum_congr rfl
            intro y _
            unfold badSlice
            ring
      _ = (∑ y : γ, μ y * (if (x, y) ∈ R i j then (0 : ℝ) else 1))
            - ∑ y : γ, μ y * h := by
            rw [Finset.sum_sub_distrib]
      _ = (∑ y : γ, μ y * (if (x, y) ∈ R i j then (0 : ℝ) else 1)) - h := by
            rw [← Finset.sum_mul, hμ.2, one_mul]
  exact h1

lemma expectColor_kernelApplyLeft_one_sq_eq {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) {i j : Fin k} (hij : i < j) :
    expectColor μ (fun y => (kernelApplyLeft μ R h i j (fun _ => 1) y) ^ 2)
      = expectColor μ (fun y => (fcond μ R i j j y - h) ^ 2) := by
  classical
  unfold expectColor
  apply Finset.sum_congr rfl
  intro y _
  change μ y * (kernelApplyLeft μ R h i j (fun _ => 1) y) ^ 2
    = μ y * (fcond μ R i j j y - h) ^ 2
  by_cases hy : μ y = 0
  · simp [hy]
  · rw [kernelApplyLeft_one_eq_fcond hμ R h hij hy]

lemma expectColor_kernelApplyRight_one_sq_eq {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) {i j : Fin k} (hij : i < j) :
    expectColor μ (fun x => (kernelApplyRight μ R h i j (fun _ => 1) x) ^ 2)
      = expectColor μ (fun x => (fcond μ R i j i x - h) ^ 2) := by
  classical
  unfold expectColor
  apply Finset.sum_congr rfl
  intro x _
  change μ x * (kernelApplyRight μ R h i j (fun _ => 1) x) ^ 2
    = μ x * (fcond μ R i j i x - h) ^ 2
  by_cases hx : μ x = 0
  · simp [hx]
  · rw [kernelApplyRight_one_eq_fcond hμ R h hij hx]

lemma expectColor_kernelApplyLeft_one_sq_le_edgeVe {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) (h : ℝ) {i j : Fin k}
    (hij : i < j) :
    expectColor μ (fun y => (kernelApplyLeft μ R h i j (fun _ => 1) y) ^ 2)
      ≤ edgeVe μ R h s(i, j) := by
  rw [expectColor_kernelApplyLeft_one_sq_eq hμ R h hij, edgeVe_mk_of_lt hij]
  unfold Ve
  have hnonneg : 0 ≤ expectColor μ (fun a => (fcond μ R i j i a - h) ^ 2) := by
    unfold expectColor
    exact Finset.sum_nonneg
      (fun a _ => mul_nonneg (hμ.1 a) (sq_nonneg _))
  linarith

lemma expectColor_kernelApplyRight_one_sq_le_edgeVe {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) (h : ℝ) {i j : Fin k}
    (hij : i < j) :
    expectColor μ (fun x => (kernelApplyRight μ R h i j (fun _ => 1) x) ^ 2)
      ≤ edgeVe μ R h s(i, j) := by
  rw [expectColor_kernelApplyRight_one_sq_eq hμ R h hij, edgeVe_mk_of_lt hij]
  unfold Ve
  have hnonneg : 0 ≤ expectColor μ (fun a => (fcond μ R i j j a - h) ^ 2) := by
    unfold expectColor
    exact Finset.sum_nonneg
      (fun a _ => mul_nonneg (hμ.1 a) (sq_nonneg _))
  linarith

noncomputable def leafResidual (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ)
    (x w : Fin k) : γ → ℝ :=
  if hxw : x < w then kernelApplyLeft μ R h x w (fun _ => 1)
  else kernelApplyRight μ R h w x (fun _ => 1)

lemma expectColor_leafResidual_sq_le {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) {x w : Fin k} (hne : x ≠ w) :
    expectColor μ (fun t => (leafResidual μ R h x w t) ^ 2)
      ≤ edgeVe μ R h s(x, w) := by
  classical
  by_cases hlt : x < w
  · simp only [leafResidual, hlt, dif_pos]
    exact expectColor_kernelApplyLeft_one_sq_le_edgeVe hμ R h hlt
  · have hwl : w < x := by omega
    have hEq : leafResidual μ R h x w
        = kernelApplyRight μ R h w x (fun _ => 1) := by
      simp [leafResidual, hlt]
    rw [hEq]
    have hc := expectColor_kernelApplyRight_one_sq_le_edgeVe hμ R h hwl
    simpa [Sym2.eq_swap] using hc
lemma condition_leaf_moment_eq_residual [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) (h : ℝ) {x w : Fin k}
    (hne : x ≠ w) {F : (Fin k → γ) → ℝ} (hF : IndepOfCoordFun x F) :
    expectWord μ (fun c => edgeZ R h s(x, w) c * F c)
      = expectWord μ (fun c => leafResidual μ R h x w (c w) * F c) := by
  classical
  by_cases hlt : x < w
  · have hc := expectWord_centeredBad_mul_indep_left_weighted
      (hμ := hμ) (R := R) hlt (h := h) (F := F) hF (fun _ => 1)
    have hL : (fun c : Fin k → γ => edgeZ R h s(x, w) c * F c)
        = (fun c => centeredBad R x w h c * (fun _ : γ => (1 : ℝ)) (c x) * F c) := by
      funext c
      rw [edgeZ_mk_of_lt hlt]
      ring
    rw [hL, hc]
    have hR : leafResidual μ R h x w = kernelApplyLeft μ R h x w (fun _ => 1) := by
      simp [leafResidual, hlt]
    rw [hR]
  · have hwl : w < x := by omega
    have hc := expectWord_centeredBad_mul_indep_right_weighted
      (hμ := hμ) (R := R) hwl (h := h) (F := F) hF (fun _ => 1)
    have hL : (fun c : Fin k → γ => edgeZ R h s(x, w) c * F c)
        = (fun c => centeredBad R w x h c * (fun _ : γ => (1 : ℝ)) (c x) * F c) := by
      funext c
      rw [edgeZ_mk_of_gt hwl]
      ring
    rw [hL, hc]
    have hR : leafResidual μ R h x w = kernelApplyRight μ R h w x (fun _ => 1) := by
      simp [leafResidual, hlt]
    rw [hR]
lemma graphEdgeFinset_deleteEdges_singleton (H : SimpleGraph (Fin k))
    (e : Sym2 (Fin k)) :
    graphEdgeFinset (H.deleteEdges {e}) = (graphEdgeFinset H).erase e := by
  classical
  ext f
  rw [mem_graphEdgeFinset, Finset.mem_erase, mem_graphEdgeFinset]
  constructor
  · intro hf
    rw [SimpleGraph.edgeSet_deleteEdges] at hf
    exact ⟨by simpa using hf.2, hf.1⟩
  · rintro ⟨hne, hf⟩
    rw [SimpleGraph.edgeSet_deleteEdges]
    exact ⟨hf, by simpa using hne⟩

lemma not_mem_of_leaf_ne {H : SimpleGraph (Fin k)} {x w : Fin k}
    (hxw : H.Adj x w) (huniq : ∀ z, H.Adj x z → z = w) {f : Sym2 (Fin k)}
    (hf : f ∈ H.edgeSet) (hfne : f ≠ s(x, w)) : x ∉ f := by
  classical
  induction f using Sym2.ind with
  | _ a b =>
    have hadj : H.Adj a b := by
      simpa [SimpleGraph.mem_edgeSet] using hf
    intro hxf
    have hcase : x = a ∨ x = b := by
      simpa [Sym2.mem_iff] using hxf
    rcases hcase with hxa | hxb
    · subst a
      have hbw : b = w := huniq b hadj
      subst b
      exact hfne rfl
    · subst b
      have haw : a = w := huniq a hadj.symm
      subst a
      exact hfne (by rw [← Sym2.eq_swap])
set_option maxHeartbeats 1000000 in
lemma centeredForestMoment_eq_two_leafResidual [Nonempty γ] {μ : γ → ℝ}
    (hμ : IsProbability μ) (R : PairRelations k γ) (h : ℝ)
    {H : SimpleGraph (Fin k)} {x wx y wy : Fin k}
    (hxw : H.Adj x wx) (huniqx : ∀ z, H.Adj x z → z = wx)
    (hyw : H.Adj y wy) (huniqy : ∀ z, H.Adj y z → z = wy)
    (hdist : s(x, wx) ≠ s(y, wy)) :
    centeredForestMoment μ R h (graphEdgeFinset H)
      = expectWord μ (fun c =>
          leafResidual μ R h x wx (c wx) *
            leafResidual μ R h y wy (c wy) *
            ∏ f ∈ graphEdgeFinset
              ((H.deleteEdges {s(x, wx)}).deleteEdges {s(y, wy)}),
              edgeZ R h f c) := by
  classical
  let e1 : Sym2 (Fin k) := s(x, wx)
  let e2 : Sym2 (Fin k) := s(y, wy)
  let H1 : SimpleGraph (Fin k) := H.deleteEdges {e1}
  let H2 : SimpleGraph (Fin k) := H1.deleteEdges {e2}
  have he1S : e1 ∈ graphEdgeFinset H := by
    rw [mem_graphEdgeFinset]
    simpa [e1, SimpleGraph.mem_edgeSet] using hxw
  have he2S : e2 ∈ graphEdgeFinset H := by
    rw [mem_graphEdgeFinset]
    simpa [e2, SimpleGraph.mem_edgeSet] using hyw
  have hS1 : graphEdgeFinset H1 = (graphEdgeFinset H).erase e1 := by
    dsimp [H1]
    exact graphEdgeFinset_deleteEdges_singleton H e1
  have hS2 : graphEdgeFinset H2 = (graphEdgeFinset H1).erase e2 := by
    dsimp [H2]
    exact graphEdgeFinset_deleteEdges_singleton H1 e2
  have hS2_merge : graphEdgeFinset H2 =
      graphEdgeFinset (H.deleteEdges {s(y, wy), s(x, wx)}) := by
    ext f
    simp [graphEdgeFinset, H2, H1, e1, e2, SimpleGraph.edgeSet_deleteEdges]
  have hSsplit : graphEdgeFinset H = insert e1 (graphEdgeFinset H1) := by
    rw [hS1]
    exact (Finset.insert_erase he1S).symm
  have he2S1 : e2 ∈ graphEdgeFinset H1 := by
    rw [hS1, Finset.mem_erase]
    exact ⟨Ne.symm hdist, he2S⟩
  have hS1split : graphEdgeFinset H1 = insert e2 (graphEdgeFinset H2) := by
    rw [hS2]
    exact (Finset.insert_erase he2S1).symm
  let F1 : (Fin k → γ) → ℝ := fun c =>
    ∏ f ∈ graphEdgeFinset H1, edgeZ R h f c
  let F2 : (Fin k → γ) → ℝ := fun c =>
    ∏ f ∈ graphEdgeFinset H2, edgeZ R h f c
  have hx_not : ∀ f ∈ graphEdgeFinset H1, x ∉ f := by
    intro f hf
    rw [hS1, Finset.mem_erase] at hf
    have hfH : f ∈ H.edgeSet := mem_graphEdgeFinset.mp hf.2
    exact not_mem_of_leaf_ne hxw huniqx hfH (by simpa [e1] using hf.1)
  have hF1_indep : IndepOfCoordFun x F1 := by
    intro r b b'
    dsimp [F1]
    apply Finset.prod_congr rfl
    intro f hf
    exact edgeZ_splitCoord_eq_of_not_mem (hx_not f hf) r b b'
  have hprod1 : (fun c : Fin k → γ =>
      ∏ f ∈ graphEdgeFinset H, edgeZ R h f c)
      = (fun c => edgeZ R h e1 c * F1 c) := by
    funext c
    rw [hSsplit]
    have hnot1 : e1 ∉ graphEdgeFinset H1 := by
      rw [hS1]
      simp
    rw [Finset.prod_insert hnot1]
  have hpart1 : centeredForestMoment μ R h (graphEdgeFinset H)
      = expectWord μ (fun c => leafResidual μ R h x wx (c wx) * F1 c) := by
    unfold centeredForestMoment
    rw [hprod1]
    exact condition_leaf_moment_eq_residual hμ R h (H.ne_of_adj hxw) hF1_indep
  have hprod2 : (fun c : Fin k → γ => F1 c)
      = (fun c => edgeZ R h e2 c * F2 c) := by
    funext c
    dsimp [F1, F2]
    rw [hS1split]
    have hnot2 : e2 ∉ graphEdgeFinset H2 := by
      rw [hS2]
      simp
    rw [Finset.prod_insert hnot2]
  have hwxy : wx ≠ y := by
    intro hwx
    have hxy : H.Adj x y := by simpa [hwx] using hxw
    have hxwy : x = wy := huniqy x hxy.symm
    apply hdist
    rw [hwx]
    have : s(y, wy) = s(x, y) := by
      rw [hxwy, Sym2.eq_swap]
    exact this.symm
  have hy_not : ∀ f ∈ graphEdgeFinset H2, y ∉ f := by
    intro f hf
    rw [hS2, Finset.mem_erase] at hf
    have hf1 : f ∈ graphEdgeFinset H1 := hf.2
    rw [hS1, Finset.mem_erase] at hf1
    have hfH : f ∈ H.edgeSet := mem_graphEdgeFinset.mp hf1.2
    exact not_mem_of_leaf_ne hyw huniqy hfH (by simpa [e2] using hf.1)
  have hK1_indep : IndepOfCoordFun y (fun c => leafResidual μ R h x wx (c wx)) := by
    intro r b b'
    simp [splitCoord, hwxy]
  have hF2_indep : IndepOfCoordFun y F2 := by
    intro r b b'
    dsimp [F2]
    apply Finset.prod_congr rfl
    intro f hf
    exact edgeZ_splitCoord_eq_of_not_mem (hy_not f hf) r b b'
  let G : (Fin k → γ) → ℝ := fun c =>
    leafResidual μ R h x wx (c wx) * F2 c
  have hG_indep : IndepOfCoordFun y G := by
    intro r b b'
    dsimp [G]
    have h1 : leafResidual μ R h x wx ((splitCoord y (r, b)) wx)
        = leafResidual μ R h x wx ((splitCoord y (r, b')) wx) :=
      hK1_indep r b b'
    have h2 : F2 (splitCoord y (r, b)) = F2 (splitCoord y (r, b')) :=
      hF2_indep r b b'
    rw [h1, h2]
  have hpart1b : expectWord μ (fun c =>
        leafResidual μ R h x wx (c wx) * F1 c)
      = expectWord μ (fun c => edgeZ R h e2 c * G c) := by
    have hfun : (fun c : Fin k → γ =>
        leafResidual μ R h x wx (c wx) * F1 c)
        = (fun c => edgeZ R h e2 c * G c) := by
      funext c
      rw [show F1 c = edgeZ R h e2 c * F2 c from congrFun hprod2 c]
      dsimp [G]
      ring
    rw [hfun]
  have hpart2 := condition_leaf_moment_eq_residual
    (hμ := hμ) (R := R) (h := h) (H.ne_of_adj hyw) (F := G) hG_indep
  have hfinal : (fun c : Fin k → γ =>
        leafResidual μ R h y wy (c wy) * G c)
      = (fun c =>
          leafResidual μ R h x wx (c wx) *
            leafResidual μ R h y wy (c wy) *
            ∏ f ∈ graphEdgeFinset H2, edgeZ R h f c) := by
    funext c
    dsimp [G, F2]
    ring
  calc
    centeredForestMoment μ R h (graphEdgeFinset H)
        = expectWord μ (fun c => leafResidual μ R h x wx (c wx) * F1 c) := hpart1
    _ = expectWord μ (fun c => edgeZ R h e2 c * G c) := hpart1b
    _ = expectWord μ (fun c => leafResidual μ R h y wy (c wy) * G c) := hpart2
    _ = expectWord μ (fun c =>
          leafResidual μ R h x wx (c wx) *
            leafResidual μ R h y wy (c wy) *
            ∏ f ∈ graphEdgeFinset H2, edgeZ R h f c) := by rw [hfinal]
set_option maxHeartbeats 1000000 in
theorem centeredForestMoment_le [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M)
    {H : SimpleGraph (Fin k)} (hHa : H.IsAcyclic) (hcard : 2 ≤ H.edgeSet.ncard) :
    |centeredForestMoment μ R h (graphEdgeFinset H)|
      ≤ (1 / 2) * (2 * M) ^ (H.edgeSet.ncard - 2) *
          ∑ e ∈ graphEdgeFinset H, edgeVe μ R h e := by
  classical
  obtain ⟨x, wx, y, wy, hxw, huniqx, hyw, huniqy, hdist⟩ :=
    exists_two_leaves_distinct_edges hHa hcard
  let e1 : Sym2 (Fin k) := s(x, wx)
  let e2 : Sym2 (Fin k) := s(y, wy)
  let H1 : SimpleGraph (Fin k) := H.deleteEdges {e1}
  let H2 : SimpleGraph (Fin k) := H1.deleteEdges {e2}
  have hH1a : H1.IsAcyclic :=
    SimpleGraph.IsAcyclic.anti (SimpleGraph.deleteEdges_le {e1}) hHa
  have hH2a : H2.IsAcyclic :=
    SimpleGraph.IsAcyclic.anti (SimpleGraph.deleteEdges_le {e2}) hH1a
  have he1S : e1 ∈ graphEdgeFinset H := by
    rw [mem_graphEdgeFinset]
    simpa [e1, SimpleGraph.mem_edgeSet] using hxw
  have he2S : e2 ∈ graphEdgeFinset H := by
    rw [mem_graphEdgeFinset]
    simpa [e2, SimpleGraph.mem_edgeSet] using hyw
  have hS1 : graphEdgeFinset H1 = (graphEdgeFinset H).erase e1 := by
    dsimp [H1]
    exact graphEdgeFinset_deleteEdges_singleton H e1
  have hS2 : graphEdgeFinset H2 = (graphEdgeFinset H1).erase e2 := by
    dsimp [H2]
    exact graphEdgeFinset_deleteEdges_singleton H1 e2
  have hS2_merge : graphEdgeFinset H2 =
      graphEdgeFinset (H.deleteEdges {s(y, wy), s(x, wx)}) := by
    ext f
    simp [graphEdgeFinset, H2, H1, e1, e2, SimpleGraph.edgeSet_deleteEdges]
  have he2S1 : e2 ∈ graphEdgeFinset H1 := by
    rw [hS1, Finset.mem_erase]
    exact ⟨Ne.symm hdist, he2S⟩
  have hcard1 : (graphEdgeFinset H1).card = (graphEdgeFinset H).card - 1 := by
    rw [hS1, Finset.card_erase_of_mem he1S]
  have hcard2card : (graphEdgeFinset H2).card = (graphEdgeFinset H1).card - 1 := by
    rw [hS2, Finset.card_erase_of_mem he2S1]
  have hcard2 : H2.edgeSet.ncard = H.edgeSet.ncard - 2 := by
    rw [← graphEdgeFinset_card H2, hcard2card, hcard1, graphEdgeFinset_card H]
    omega
  have hcond := centeredForestMoment_eq_two_leafResidual (μ := μ) hμ R h hxw huniqx
    hyw huniqy hdist
  let K1 : γ → ℝ := leafResidual μ R h x wx
  let K2 : γ → ℝ := leafResidual μ R h y wy
  let S : Finset (Sym2 (Fin k)) := graphEdgeFinset H
  let S2 : Finset (Sym2 (Fin k)) := graphEdgeFinset H2
  have htwo := two_boundary_forest_moment_le (μ := μ) hμ R (h := h) hM0 hh0 hh1 hhM hM
    hH2a wx wy K1 K2
  have htwo' : |expectWord μ (fun c => K1 (c wx) * K2 (c wy) *
      ∏ f ∈ S2, edgeZ R h f c)|
      ≤ (2 * M) ^ (H.edgeSet.ncard - 2) *
          Real.sqrt (expectColor μ (fun t => (K1 t) ^ 2)) *
          Real.sqrt (expectColor μ (fun t => (K2 t) ^ 2)) := by
    have ht := htwo
    rw [hcard2] at ht
    simpa [K1, K2, S2, H2, e1, e2] using ht
  have hcond' : centeredForestMoment μ R h (graphEdgeFinset H)
      = expectWord μ (fun c => K1 (c wx) * K2 (c wy) *
          ∏ f ∈ S2, edgeZ R h f c) := by
    simpa [K1, K2, S2, hS2_merge] using hcond
  have hK1nonneg : 0 ≤ expectColor μ (fun t => (K1 t) ^ 2) := by
    unfold expectColor
    exact Finset.sum_nonneg (fun t _ => mul_nonneg (hμ.1 t) (sq_nonneg _))
  have hK2nonneg : 0 ≤ expectColor μ (fun t => (K2 t) ^ 2) := by
    unfold expectColor
    exact Finset.sum_nonneg (fun t _ => mul_nonneg (hμ.1 t) (sq_nonneg _))
  have hA_le : expectColor μ (fun t => (K1 t) ^ 2) ≤ edgeVe μ R h e1 := by
    simpa [K1, e1] using expectColor_leafResidual_sq_le hμ R h (H.ne_of_adj hxw)
  have hB_le : expectColor μ (fun t => (K2 t) ^ 2) ≤ edgeVe μ R h e2 := by
    simpa [K2, e2] using expectColor_leafResidual_sq_le hμ R h (H.ne_of_adj hyw)
  let A : ℝ := Real.sqrt (expectColor μ (fun t => (K1 t) ^ 2))
  let B : ℝ := Real.sqrt (expectColor μ (fun t => (K2 t) ^ 2))
  have hA2 : A ^ 2 ≤ edgeVe μ R h e1 := by
    dsimp [A]
    rw [Real.sq_sqrt hK1nonneg]
    exact hA_le
  have hB2 : B ^ 2 ≤ edgeVe μ R h e2 := by
    dsimp [B]
    rw [Real.sq_sqrt hK2nonneg]
    exact hB_le
  have hAB : A * B ≤ (A ^ 2 + B ^ 2) / 2 := by
    nlinarith [sq_nonneg (A - B)]
  have hpairle : (∑ e ∈ ({e1, e2} : Finset (Sym2 (Fin k))), edgeVe μ R h e)
      ≤ ∑ e ∈ S, edgeVe μ R h e := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact he1S
      · rw [Finset.mem_singleton] at he
        subst e
        exact he2S
    · intro e _ _
      exact edgeVe_nonneg hμ R h e
  have hpair_sum : (∑ e ∈ ({e1, e2} : Finset (Sym2 (Fin k))), edgeVe μ R h e)
      = edgeVe μ R h e1 + edgeVe μ R h e2 := by
    rw [Finset.sum_pair]
    exact hdist
  have hpow_nonneg : 0 ≤ (2 * M) ^ (H.edgeSet.ncard - 2) :=
    pow_nonneg (mul_nonneg (by norm_num) hM0) _
  calc
    |centeredForestMoment μ R h (graphEdgeFinset H)|
        = |expectWord μ (fun c => K1 (c wx) * K2 (c wy) *
            ∏ f ∈ S2, edgeZ R h f c)| := by rw [hcond']
    _ ≤ (2 * M) ^ (H.edgeSet.ncard - 2) * A * B := htwo'
    _ ≤ (2 * M) ^ (H.edgeSet.ncard - 2) * ((A ^ 2 + B ^ 2) / 2) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hAB hpow_nonneg
    _ ≤ (2 * M) ^ (H.edgeSet.ncard - 2) *
          ((edgeVe μ R h e1 + edgeVe μ R h e2) / 2) := by
          apply mul_le_mul_of_nonneg_left _ hpow_nonneg
          linarith [hA2, hB2]
    _ ≤ (2 * M) ^ (H.edgeSet.ncard - 2) *
          ((∑ e ∈ S, edgeVe μ R h e) / 2) := by
          apply mul_le_mul_of_nonneg_left _ hpow_nonneg
          have := hpair_sum
          linarith [hpairle]
    _ = (1 / 2) * (2 * M) ^ (H.edgeSet.ncard - 2) *
          ∑ e ∈ S, edgeVe μ R h e := by ring
theorem centeredForestMoment_le_subset [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M)
    {H : SimpleGraph (Fin k)} (hHa : H.IsAcyclic) {u : Finset (Sym2 (Fin k))}
    (hu : u ⊆ graphEdgeFinset H) (hucard : 2 ≤ u.card) :
    |centeredForestMoment μ R h u|
      ≤ (1 / 2) * (2 * M) ^ (u.card - 2) *
          ∑ e ∈ u, edgeVe μ R h e := by
  classical
  let G : SimpleGraph (Fin k) := SimpleGraph.fromEdgeSet (u : Set (Sym2 (Fin k)))
  have hGu : graphEdgeFinset G = u := by
    ext f
    induction f using Sym2.ind with
    | _ a b =>
      by_cases hab : a = b
      · subst hab
        have hnot : s(a, a) ∉ graphEdgeFinset H := by
          rw [mem_graphEdgeFinset]
          intro h
          exact (H.not_isDiag_of_mem_edgeSet h) (by simp [Sym2.IsDiag])
        have hnotu : s(a, a) ∉ u := fun h => hnot (hu h)
        simp [graphEdgeFinset, G, SimpleGraph.fromEdgeSet_adj, hnotu]
      · simp [graphEdgeFinset, G, SimpleGraph.fromEdgeSet_adj, hab]
  have hGH : G ≤ H := by
    intro a b hab
    have hmem : s(a, b) ∈ u := by
      have : s(a, b) ∈ graphEdgeFinset G := by
        rw [mem_graphEdgeFinset]
        simpa [SimpleGraph.mem_edgeSet] using hab
      simpa [hGu] using this
    exact (SimpleGraph.mem_edgeSet H).mp ((mem_graphEdgeFinset).mp (hu hmem))
  have hGa : G.IsAcyclic := SimpleGraph.IsAcyclic.anti hGH hHa
  have hGcard : G.edgeSet.ncard = u.card := by
    rw [← graphEdgeFinset_card G, hGu]
  have h := centeredForestMoment_le (μ := μ) hμ R hM0 hh0 hh1 hhM hM hGa
    (by omega)
  rw [hGu, hGcard] at h
  exact h

set_option maxHeartbeats 1000000 in
theorem forest_taylor [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1) (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M)
    {H : SimpleGraph (Fin k)} (hHa : H.IsAcyclic)
    (hcard : 2 ≤ (graphEdgeFinset H).card) :
    |pGraph μ R H - h ^ (graphEdgeFinset H).card -
        h ^ ((graphEdgeFinset H).card - 1) *
          (∑ e ∈ graphEdgeFinset H, edgeDelta μ R h e)|
      ≤ cr (graphEdgeFinset H).card *
          M ^ ((graphEdgeFinset H).card - 2) *
          ∑ e ∈ graphEdgeFinset H, edgeVe μ R h e := by
  apply forest_taylor_of_centered_cr hμ R h H hM0 hh0 hhM _ hcard
  intro u hu hucard
  exact centeredForestMoment_le_subset hμ R hM0 hh0 hh1 hhM hM hHa hu hucard
end UniformTuran
