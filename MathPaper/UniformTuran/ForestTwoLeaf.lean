import MathPaper.UniformTuran.ForestAbsMoment

/-!
# Two leaves with distinct incident edges

Every forest with at least two edges has two leaves whose incident edges
are different.  This is the leaf-pair selection used in the centered forest
moment bound.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ}

lemma exists_two_leaves_distinct_edges {H : SimpleGraph (Fin k)}
    (hHa : H.IsAcyclic) (hcard : 2 ≤ H.edgeSet.ncard) :
    ∃ (x wx y wy : Fin k),
      H.Adj x wx ∧ (∀ z, H.Adj x z → z = wx) ∧
      H.Adj y wy ∧ (∀ z, H.Adj y z → z = wy) ∧
      s(x, wx) ≠ s(y, wy) := by
  classical
  have hne : H.edgeSet.Nonempty := by
    by_contra h
    have hempty : H.edgeSet = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have : H.edgeSet.ncard = 0 := by rw [hempty]; simp
    omega
  obtain ⟨x, y, hxy, hxleaf, hyleaf⟩ := exists_two_leaves_of_isAcyclic hHa hne
  obtain ⟨wx, hxw, huniqx⟩ := hxleaf
  obtain ⟨wy, hyw, huniqy⟩ := hyleaf
  by_cases hedges : s(x, wx) ≠ s(y, wy)
  · exact ⟨x, wx, y, wy, hxw, huniqx, hyw, huniqy, hedges⟩
  · have heq : s(x, wx) = s(y, wy) := not_ne_iff.mp hedges
    have hadjxy : H.Adj x y := by
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1 hxy
      · have hwy : wx = y := h2
        simpa [hwy] using hxw
    have hexy : s(x, wx) = s(x, y) := by
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact absurd h1 hxy
      · rw [h2]
    let e : Sym2 (Fin k) := s(x, wx)
    have he_mem : e ∈ H.edgeSet := by
      simpa [SimpleGraph.mem_edgeSet, e] using hxw
    let H1 : SimpleGraph (Fin k) := H.deleteEdges {e}
    have hH1a : H1.IsAcyclic :=
      SimpleGraph.IsAcyclic.anti (SimpleGraph.deleteEdges_le {e}) hHa
    have hH1card : H1.edgeSet.ncard = H.edgeSet.ncard - 1 := by
      have hsd : H1.edgeSet = H.edgeSet \ ({e} : Set (Sym2 (Fin k))) := by
        dsimp [H1]
        rw [SimpleGraph.edgeSet_deleteEdges]
      have hcalc := Set.ncard_sdiff (s := ({e} : Set (Sym2 (Fin k))))
        (t := H.edgeSet) (by simpa using he_mem)
      have hsingle : ({e} : Set (Sym2 (Fin k))).ncard = 1 := by simp
      rw [hsd, hcalc, hsingle]
    have hne1 : H1.edgeSet.Nonempty := by
      by_contra h
      have hempty : H1.edgeSet = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      have : H1.edgeSet.ncard = 0 := by rw [hempty]; simp
      omega
    obtain ⟨z, w, hzw, hzleaf, hwleaf⟩ :=
      exists_two_leaves_of_isAcyclic hH1a hne1
    obtain ⟨wz, hzwz, huniqwz⟩ := hzleaf
    have hzx : z ≠ x := by
      intro hzx
      subst z
      have huH : H.Adj x wz := (SimpleGraph.deleteEdges_le {e}) hzwz
      have hwx : wz = wx := huniqx wz huH
      subst wz
      have hmem : e ∈ H1.edgeSet := by
        simpa [e, SimpleGraph.mem_edgeSet] using hzwz
      have hnot : e ∉ H1.edgeSet := by simp [H1]
      exact hnot hmem
    have hzy : z ≠ y := by
      intro hzy
      subst z
      have huH : H.Adj y wz := (SimpleGraph.deleteEdges_le {e}) hzwz
      have hwy : wz = wy := huniqy wz huH
      subst wz
      have hmem : e ∈ H1.edgeSet := by
        simpa [e, heq, SimpleGraph.mem_edgeSet] using hzwz
      have hnot : e ∉ H1.edgeSet := by simp [H1]
      exact hnot hmem
    have hznot_e : z ∉ e := by
      change z ∉ s(x, wx)
      rw [hexy]
      simp [hzx, hzy]
    have hzleafH : H.Adj z wz ∧ ∀ u, H.Adj z u → u = wz := by
      constructor
      · exact (SimpleGraph.deleteEdges_le {e}) hzwz
      · intro u hu
        by_cases hse : s(z, u) = e
        · have hzmem : z ∈ e := by
            rw [← hse]
            simp
          exact False.elim (hznot_e hzmem)
        · have hmem : s(z, u) ∈ H1.edgeSet := by
            dsimp [H1]
            rw [SimpleGraph.edgeSet_deleteEdges]
            exact ⟨(SimpleGraph.mem_edgeSet H).mpr hu, by simpa using hse⟩
          have h1adj : H1.Adj z u := (SimpleGraph.mem_edgeSet H1).mp hmem
          exact huniqwz u h1adj
    have hdiff : s(x, wx) ≠ s(z, wz) := by
      intro hxz
      have hzmem : z ∈ e := by
        change z ∈ s(x, wx)
        rw [hxz]
        simp
      exact hznot_e hzmem
    exact ⟨x, wx, z, wz, hxw, huniqx, hzleafH.1, hzleafH.2, hdiff⟩

end UniformTuran
