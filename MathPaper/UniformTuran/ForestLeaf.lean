import MathPaper.UniformTuran.LeafIntegral

/-!
# Leaves of finite forests

Every finite acyclic graph with at least one edge has a vertex of degree one.
This is the graph-theoretic leaf fact needed to turn forests into valid
peeling lists for `core_extension_rooted`.
-/

namespace UniformTuran

open Finset

section ForestLeaf

variable {k : ℕ}

/-- A finite acyclic graph with an edge has a vertex of degree one. -/
lemma exists_leaf_of_isAcyclic {H : SimpleGraph (Fin k)} (hH : H.IsAcyclic)
    (hne : H.edgeSet.Nonempty) :
    ∃ (x y : Fin k), x ≠ y ∧ H.Adj x y ∧ ∀ z : Fin k, H.Adj x z → z = y := by
  classical
  obtain ⟨e, he⟩ := hne
  induction e using Sym2.ind with
  | _ a b =>
      have hab : H.Adj a b := by simpa using he
      have hneab : a ≠ b := hab.ne
      let C : H.ConnectedComponent := H.connectedComponentMk a
      let Gc : SimpleGraph C := C.toSimpleGraph
      have htree : Gc.IsTree := hH.isTree_connectedComponent C
      haveI : Nontrivial C :=
        ⟨⟨⟨a, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩,
            ⟨b, by
              change H.connectedComponentMk b = H.connectedComponentMk a
              exact (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
                (G := H) hab).symm⟩,
            by
              intro h
              exact hneab (congrArg Subtype.val h)⟩⟩
      obtain ⟨x, hxdeg⟩ := htree.exists_vert_degree_one_of_nontrivial
      obtain ⟨y, hxy, hyuniq⟩ :=
        (SimpleGraph.degree_eq_one_iff_existsUnique_adj).mp hxdeg
      have hxH : H.Adj x.val y.val :=
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj C x.2 y.2).mp hxy
      refine ⟨x.val, y.val, hxH.ne, hxH, ?_⟩
      intro z hxz
      have hzC : z ∈ C := by
        have h1 : H.connectedComponentMk z = H.connectedComponentMk x.val :=
          (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
            (G := H) hxz).symm
        exact h1.trans x.2
      have hxz' : Gc.Adj x ⟨z, hzC⟩ :=
        (SimpleGraph.ConnectedComponent.toSimpleGraph_adj C x.2 hzC).mpr hxz
      have hy := hyuniq ⟨z, hzC⟩ hxz'
      exact congrArg Subtype.val hy

end ForestLeaf

end UniformTuran
