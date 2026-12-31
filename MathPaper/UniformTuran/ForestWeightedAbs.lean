import MathPaper.UniformTuran.ForestPathOperator
import MathPaper.UniformTuran.ForestAbsLeaf
import MathPaper.UniformTuran.CoreExtension

/-!
# Weighted absolute forest moment bound

For a forest `H`, a vertex `v` and a nonnegative boundary function `φ`,
inserting `φ(C_v)` into the absolute product moment costs exactly the
unweighted expectation `E φ`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

set_option maxHeartbeats 1000000 in
lemma abs_weighted_forest_moment_le [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M)
    {H : SimpleGraph (Fin k)} (hHa : H.IsAcyclic) (v : Fin k)
    {φ : γ → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    expectWord μ (fun c => φ (c v) *
        ∏ e ∈ graphEdgeFinset H, |edgeZ R h e c|)
      ≤ (2 * M) ^ H.edgeSet.ncard * expectColor μ φ := by
  classical
  have hmain : ∀ n, ∀ H : SimpleGraph (Fin k), H.IsAcyclic →
      H.edgeSet.ncard = n → ∀ v : Fin k, ∀ φ : γ → ℝ, (∀ x, 0 ≤ φ x) →
      expectWord μ (fun c => φ (c v) *
          ∏ e ∈ graphEdgeFinset H, |edgeZ R h e c|)
        ≤ (2 * M) ^ n * expectColor μ φ := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hHa hcard v φ hφ
      by_cases hn : n = 0
      · have hzero : H.edgeSet.ncard = 0 := by omega
        have hsetempty : H.edgeSet = ∅ := (Set.ncard_eq_zero).mp hzero
        have hSempty : graphEdgeFinset H = ∅ := by
          ext e
          simp [graphEdgeFinset, hsetempty]
        have hfun : (fun c : Fin k → γ => φ (c v) *
            ∏ e ∈ graphEdgeFinset H, |edgeZ R h e c|)
            = (fun c => φ (c v)) := by
          funext c
          rw [hSempty]
          simp
        rw [hfun, expectWord_same_coord hμ v φ]
        rw [hn]
        simp
      · have hnpos : 0 < n := by omega
        have hne : H.edgeSet.Nonempty := by
          by_contra h
          have hempty : H.edgeSet = ∅ := Set.not_nonempty_iff_eq_empty.mp h
          have : H.edgeSet.ncard = 0 := by rw [hempty]; simp
          omega
        obtain ⟨x, y, hxy, hxleaf, hyleaf⟩ :=
          exists_two_leaves_of_isAcyclic hHa hne
        obtain ⟨wx, hxw, huniqx⟩ := hxleaf
        obtain ⟨wy, hyw, huniqy⟩ := hyleaf
        have hchoice : ∃ l w : Fin k, l ≠ v ∧ H.Adj l w ∧
            ∀ z, H.Adj l z → z = w := by
          by_cases hxv : x = v
          · exact ⟨y, wy, by intro h; exact hxy (by rw [hxv, h]), hyw, huniqy⟩
          · exact ⟨x, wx, hxv, hxw, huniqx⟩
        obtain ⟨l, w, hlv, hlw, hluniq⟩ := hchoice
        let e : Sym2 (Fin k) := s(l, w)
        have he : e ∈ H.edgeSet := by
          simpa [SimpleGraph.mem_edgeSet, e] using hlw
        let H' : SimpleGraph (Fin k) := H.deleteEdges {e}
        have hH'a : H'.IsAcyclic :=
          SimpleGraph.IsAcyclic.anti (SimpleGraph.deleteEdges_le {e}) hHa
        have hH'card : H'.edgeSet.ncard = n - 1 := by
          have hsd : H'.edgeSet = H.edgeSet \ ({e} : Set (Sym2 (Fin k))) := by
            dsimp [H']
            rw [SimpleGraph.edgeSet_deleteEdges]
          have hcalc := Set.ncard_sdiff (s := ({e} : Set (Sym2 (Fin k))))
            (t := H.edgeSet) (by simpa using he)
          have hsingle : ({e} : Set (Sym2 (Fin k))).ncard = 1 := by simp
          rw [hsd, hcalc, hsingle, hcard]
        have hih := ih (n - 1) (by omega) H' hH'a hH'card v φ hφ
        have hFinset : graphEdgeFinset H = insert e (graphEdgeFinset H') := by
          ext f
          rw [Finset.mem_insert, mem_graphEdgeFinset, mem_graphEdgeFinset]
          constructor
          · intro hf
            by_cases hfe : f = e
            · exact Or.inl hfe
            · right
              dsimp [H']
              rw [SimpleGraph.edgeSet_deleteEdges]
              exact ⟨hf, by simpa using hfe⟩
          · intro hf
            rcases hf with rfl | hf
            · exact he
            · dsimp [H'] at hf
              rw [SimpleGraph.edgeSet_deleteEdges] at hf
              exact hf.1
        have hprodpoint : ∀ c : Fin k → γ,
            (∏ f ∈ graphEdgeFinset H, |edgeZ R h f c|)
              = |edgeZ R h e c| *
                  ∏ f ∈ graphEdgeFinset H', |edgeZ R h f c| := by
          intro c
          rw [hFinset]
          have hnot : e ∉ graphEdgeFinset H' := by
            rw [mem_graphEdgeFinset]
            simp [H']
          rw [Finset.prod_insert hnot]
        have heq : expectWord μ (fun c => φ (c v) *
              ∏ f ∈ graphEdgeFinset H, |edgeZ R h f c|)
            = expectWord μ (fun c => φ (c v) *
                (|edgeZ R h e c| *
                  ∏ f ∈ graphEdgeFinset H', |edgeZ R h f c|)) := by
          unfold expectWord
          apply Finset.sum_congr rfl
          intro c _
          change wordWeight μ c * (φ (c v) *
              ∏ f ∈ graphEdgeFinset H, |edgeZ R h f c|)
            = wordWeight μ c * (φ (c v) *
                (|edgeZ R h e c| *
                  ∏ f ∈ graphEdgeFinset H', |edgeZ R h f c|))
          rw [hprodpoint c]
        let F : (Fin k → γ) → ℝ := fun c => φ (c v) *
          ∏ f ∈ graphEdgeFinset H', |edgeZ R h f c|
        have hF_nonneg : ∀ c, 0 ≤ F c := by
          intro c
          apply mul_nonneg (hφ _)
          exact Finset.prod_nonneg (fun f _ => abs_nonneg _)
        have hinc : ∀ f ∈ graphEdgeFinset H', l ∉ f := by
          intro f hf hlf
          rw [mem_graphEdgeFinset] at hf
          have hfH : f ∈ H.edgeSet := by
            dsimp [H'] at hf
            rw [SimpleGraph.edgeSet_deleteEdges] at hf
            exact hf.1
          have hfne : f ≠ e := by
            dsimp [H'] at hf
            rw [SimpleGraph.edgeSet_deleteEdges] at hf
            simpa using hf.2
          induction f using Sym2.ind with
          | _ a b =>
            have hadj : H.Adj a b := by
              simpa [SimpleGraph.mem_edgeSet] using hfH
            have hmeml : l = a ∨ l = b := by
              simpa [Sym2.mem_iff] using hlf
            rcases hmeml with hla | hlb
            · subst a
              have hbw : b = w := hluniq b hadj
              subst b
              exact hfne rfl
            · subst b
              have haw : a = w := hluniq a hadj.symm
              subst a
              exact hfne (by rw [← Sym2.eq_swap])
        have hind_edges : IndepOfCoordFun l
            (fun c => ∏ f ∈ graphEdgeFinset H', |edgeZ R h f c|) :=
          prod_abs_edgeZ_indepOfCoordFun (R := R) (h := h) hinc
        have hindφ : IndepOfCoordFun l (fun c => φ (c v)) := by
          intro r b b'
          have hnevl : v ≠ l := hlv.symm
          simp [splitCoord, hnevl]
        have hindF : IndepOfCoordFun l F := by
          intro r b b'
          dsimp [F]
          have h1 : (∏ f ∈ graphEdgeFinset H',
              |edgeZ R h f (splitCoord l (r, b))|)
              = ∏ f ∈ graphEdgeFinset H',
                  |edgeZ R h f (splitCoord l (r, b'))| :=
            hind_edges r b b'
          have h2 : φ ((splitCoord l (r, b)) v)
              = φ ((splitCoord l (r, b')) v) := hindφ r b b'
          rw [h2, h1]
        have hface : expectWord μ (fun c => |edgeZ R h e c| * F c)
            ≤ 2 * M * expectWord μ F := by
          by_cases hlt : l < w
          · have hle := expectWord_abs_centeredBad_mul_indep_left
              (hμ := hμ) (R := R) (i := l) (j := w) hlt hM0 hh0 hh1 hhM hM
              (F := F) hindF hF_nonneg
            have hEq : (fun c : Fin k → γ => |edgeZ R h e c| * F c)
                = (fun c => |centeredBad R l w h c| * F c) := by
              funext c
              rw [show e = s(l, w) from rfl, edgeZ_mk_of_lt hlt]
            rw [hEq]
            exact hle
          · have hlw' : w < l := by
              have hne' : l ≠ w := H.ne_of_adj hlw
              omega
            have hle := expectWord_abs_centeredBad_mul_indep_right
              (hμ := hμ) (R := R) (i := w) (j := l) hlw' hM0 hh0 hh1 hhM hM
              (F := F) hindF hF_nonneg
            have hEq : (fun c : Fin k → γ => |edgeZ R h e c| * F c)
                = (fun c => |centeredBad R w l h c| * F c) := by
              funext c
              rw [show e = s(l, w) from rfl, edgeZ_mk_of_gt hlw']
            rw [hEq]
            exact hle
        have hrewrite : expectWord μ (fun c => φ (c v) *
              ∏ f ∈ graphEdgeFinset H, |edgeZ R h f c|)
            = expectWord μ (fun c => |edgeZ R h e c| * F c) := by
          rw [heq]
          unfold expectWord
          apply Finset.sum_congr rfl
          intro c _
          dsimp [F]
          ring
        calc
          expectWord μ (fun c => φ (c v) *
              ∏ f ∈ graphEdgeFinset H, |edgeZ R h f c|)
              = expectWord μ (fun c => |edgeZ R h e c| * F c) := hrewrite
          _ ≤ 2 * M * expectWord μ F := hface
          _ ≤ 2 * M * ((2 * M) ^ (n - 1) * expectColor μ φ) := by
                exact mul_le_mul_of_nonneg_left hih
                  (mul_nonneg (by norm_num) hM0)
          _ = (2 * M) ^ n * expectColor μ φ := by
                have hpow : (2 * M) ^ n = 2 * M * (2 * M) ^ (n - 1) := by
                  conv_lhs => rw [show n = (n - 1) + 1 by omega]
                  rw [pow_succ]
                  ring
                rw [hpow]
                ring
  exact hmain H.edgeSet.ncard H hHa rfl v φ hφ

end UniformTuran
