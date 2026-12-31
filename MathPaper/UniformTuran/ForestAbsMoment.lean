import MathPaper.UniformTuran.ForestAbsLeaf
import MathPaper.UniformTuran.CoreExtension

/-!
# Absolute centered-forest product bound

By repeatedly peeling a leaf and applying the absolute leaf integration
bound, for every forest `J`:
`E ∏_{e∈J} |Z_e| ≤ (2M)^{|E(J)|}`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma graphEdgeFinset_card (H : SimpleGraph (Fin k)) :
    (graphEdgeFinset H).card = H.edgeSet.ncard := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e
  simp [graphEdgeFinset]

lemma edgeZ_congr_of_eq_on {R : PairRelations k γ} {h : ℝ} {e : Sym2 (Fin k)}
    {c c' : Fin k → γ} (hagree : ∀ v ∈ e, c v = c' v) :
    edgeZ R h e c = edgeZ R h e c' := by
  classical
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i < j
    · simp [edgeZ, hij, centeredBad, BadEdge, hagree i (by simp), hagree j (by simp)]
    · by_cases hji : j < i
      · simp [edgeZ, hij, hji, centeredBad, BadEdge, hagree i (by simp), hagree j (by simp)]
      · have heq : i = j := by omega
        subst heq
        simp [edgeZ, centeredBad, BadEdge, hagree i (by simp)]

lemma edgeZ_splitCoord_eq_of_not_mem {R : PairRelations k γ} {h : ℝ}
    {x : Fin k} {e : Sym2 (Fin k)} (hx : x ∉ e)
    (r : {t : Fin k // t ≠ x} → γ) (b b' : γ) :
    edgeZ R h e (splitCoord x (r, b)) = edgeZ R h e (splitCoord x (r, b')) := by
  classical
  apply edgeZ_congr_of_eq_on
  intro v hv
  have hvx : v ≠ x := fun h => hx (h ▸ hv)
  simp [splitCoord, hvx]

lemma prod_abs_edgeZ_indepOfCoordFun {R : PairRelations k γ} {h : ℝ}
    {x : Fin k} {S : Finset (Sym2 (Fin k))} (hS : ∀ e ∈ S, x ∉ e) :
    IndepOfCoordFun x (fun c => ∏ e ∈ S, |edgeZ R h e c|) := by
  intro r b b'
  apply Finset.prod_congr rfl
  intro e he
  rw [edgeZ_splitCoord_eq_of_not_mem (hS e he) r b b']

set_option maxHeartbeats 1000000 in
lemma abs_centeredForestMoment_le [Nonempty γ] {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) {M h : ℝ} (hM0 : 0 ≤ M) (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hhM : h ≤ M)
    (hM : ∀ (a b v : Fin k), a < b → (v = a ∨ v = b) → ∀ x : γ,
      μ x ≠ 0 → fcond μ R a b v x ≤ M)
    {H : SimpleGraph (Fin k)} (hHa : H.IsAcyclic) :
    expectWord μ (fun c => ∏ e ∈ graphEdgeFinset H, |edgeZ R h e c|)
      ≤ (2 * M) ^ H.edgeSet.ncard := by
  classical
  have hmain : ∀ n, ∀ H : SimpleGraph (Fin k), H.IsAcyclic →
      H.edgeSet.ncard = n →
      expectWord μ (fun c => ∏ e ∈ graphEdgeFinset H, |edgeZ R h e c|)
        ≤ (2 * M) ^ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hHa hcard
      by_cases hn : n = 0
      · have hzero : H.edgeSet.ncard = 0 := by omega
        have hsetempty : H.edgeSet = ∅ := (Set.ncard_eq_zero).mp hzero
        have hSempty : graphEdgeFinset H = ∅ := by
          ext e
          simp [graphEdgeFinset, hsetempty]
        have hprod : (fun c : Fin k → γ =>
            ∏ e ∈ graphEdgeFinset H, |edgeZ R h e c|) = (fun _ => (1 : ℝ)) := by
          funext c
          rw [hSempty]
          simp
        rw [hprod, expectWord_const _ hμ 1, hn]
        simp
      · have hnpos : 0 < n := by omega
        have hne : H.edgeSet.Nonempty := by
          by_contra h
          have hempty : H.edgeSet = ∅ := Set.not_nonempty_iff_eq_empty.mp h
          have : H.edgeSet.ncard = 0 := by rw [hempty]; simp
          omega
        obtain ⟨x, y, hxy, hxleaf, hyleaf⟩ :=
          exists_two_leaves_of_isAcyclic hHa hne
        obtain ⟨w, hxw, huniq⟩ := hxleaf
        let e : Sym2 (Fin k) := s(x, w)
        have he : e ∈ H.edgeSet := by
          simpa [SimpleGraph.mem_edgeSet, e] using hxw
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
        have hih := ih (n - 1) (by omega) H' hH'a hH'card
        have hFinset : graphEdgeFinset H = insert e (graphEdgeFinset H') := by
          ext f
          rw [Finset.mem_insert, mem_graphEdgeFinset, mem_graphEdgeFinset]
          constructor
          · intro hf
            by_cases hfe : f = e
            · exact Or.inl hfe
            · right
              have h1 : f ∈ H'.edgeSet := by
                dsimp [H']
                rw [SimpleGraph.edgeSet_deleteEdges]
                exact ⟨hf, by simpa using hfe⟩
              exact h1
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
        let F : (Fin k → γ) → ℝ := fun c =>
          ∏ f ∈ graphEdgeFinset H', |edgeZ R h f c|
        have hleft : expectWord μ (fun c =>
            ∏ f ∈ graphEdgeFinset H, |edgeZ R h f c|)
            = expectWord μ (fun c => |edgeZ R h e c| * F c) := by
          unfold expectWord
          apply Finset.sum_congr rfl
          intro c _
          change wordWeight μ c *
              (∏ f ∈ graphEdgeFinset H, |edgeZ R h f c|)
            = wordWeight μ c * (|edgeZ R h e c| * F c)
          rw [hprodpoint c]
        have hinc : ∀ f ∈ graphEdgeFinset H', x ∉ f := by
          intro f hf hxf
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
            have hmemx : x = a ∨ x = b := by
              simpa [Sym2.mem_iff] using hxf
            rcases hmemx with hxa | hxb
            · subst a
              have hbw : b = w := huniq b hadj
              subst b
              exact hfne rfl
            · subst b
              have haw : a = w := huniq a hadj.symm
              subst a
              exact hfne (by rw [← Sym2.eq_swap])
        have hind : IndepOfCoordFun x F :=
          prod_abs_edgeZ_indepOfCoordFun (R := R) (h := h) hinc
        have hF0 : ∀ c, 0 ≤ F c := by
          intro c
          apply Finset.prod_nonneg
          intro f _
          exact abs_nonneg _
        have hface : expectWord μ (fun c => |edgeZ R h e c| * F c)
            ≤ 2 * M * expectWord μ F := by
          by_cases hxwlt : x < w
          · have hle := expectWord_abs_centeredBad_mul_indep_left
              (hμ := hμ) (R := R) (i := x) (j := w) hxwlt hM0 hh0 hh1 hhM hM
              (F := F) hind hF0
            have hEq : (fun c : Fin k → γ => |edgeZ R h e c| * F c)
                = (fun c => |centeredBad R x w h c| * F c) := by
              funext c
              rw [show e = s(x, w) from rfl, edgeZ_mk_of_lt hxwlt]
            rw [hEq]
            exact hle
          · have hxne : x ≠ w := H.ne_of_adj hxw
            have hwx : w < x := by omega
            have hle := expectWord_abs_centeredBad_mul_indep_right
              (hμ := hμ) (R := R) (i := w) (j := x) hwx hM0 hh0 hh1 hhM hM
              (F := F) hind hF0
            have hEq : (fun c : Fin k → γ => |edgeZ R h e c| * F c)
                = (fun c => |centeredBad R w x h c| * F c) := by
              funext c
              rw [show e = s(x, w) from rfl, edgeZ_mk_of_gt hwx]
            rw [hEq]
            exact hle
        calc
          expectWord μ (fun c => ∏ f ∈ graphEdgeFinset H, |edgeZ R h f c|)
              = expectWord μ (fun c => |edgeZ R h e c| * F c) := hleft
          _ ≤ 2 * M * expectWord μ F := hface
          _ ≤ 2 * M * (2 * M) ^ (n - 1) := by
                exact mul_le_mul_of_nonneg_left hih
                  (mul_nonneg (by norm_num) hM0)
          _ = (2 * M) ^ n := by
                have hpow : (2 * M) ^ n = 2 * M * (2 * M) ^ (n - 1) := by
                  conv_lhs => rw [show n = (n - 1) + 1 by omega]
                  rw [pow_succ]
                  ring
                exact hpow.symm
  exact hmain H.edgeSet.ncard H hHa rfl

end UniformTuran
