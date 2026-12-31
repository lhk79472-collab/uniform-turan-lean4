import MathPaper.UniformTuran.ForestTaylorExpansion

/-!
# Forest Taylor estimate from the centered forest moment bound

Assuming the centered forest moment estimate, we expand `pGraph` over edge
subsets and sum the error terms.  The constants come from the binomial
identity `c_r = 1/2 ∑_{s=2}^r 2^{s-2} C(r-1,s-1)`.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma sum_powerset_sdiff (s : Finset (Sym2 (Fin k))) (F : Finset (Sym2 (Fin k)) → ℝ) :
    (∑ t ∈ s.powerset, F (s \ t)) = ∑ u ∈ s.powerset, F u := by
  classical
  apply Finset.sum_bij (fun t _ => s \ t)
  · intro t _
    exact Finset.mem_powerset.mpr (Finset.sdiff_subset)
  · intro t1 ht1 t2 ht2 h
    have h1 : t1 ⊆ s := Finset.mem_powerset.mp ht1
    have h2 : t2 ⊆ s := Finset.mem_powerset.mp ht2
    have e1 : s \ (s \ t1) = t1 := Finset.sdiff_sdiff_eq_self h1
    have e2 : s \ (s \ t2) = t2 := Finset.sdiff_sdiff_eq_self h2
    calc t1 = s \ (s \ t1) := e1.symm
      _ = s \ (s \ t2) := by rw [h]
      _ = t2 := e2
  · intro u hu
    exact ⟨s \ u, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hu)⟩
  · intro t _; rfl

lemma pGraph_eq_sum_centeredForestMoment_compl (μ : γ → ℝ) (R : PairRelations k γ)
    (h : ℝ) (H : SimpleGraph (Fin k)) :
    pGraph μ R H =
      ∑ u ∈ (graphEdgeFinset H).powerset,
        h ^ ((graphEdgeFinset H).card - u.card) *
          centeredForestMoment μ R h u := by
  classical
  let S := graphEdgeFinset H
  rw [pGraph_eq_sum_centeredForestMoment]
  calc
    (∑ t ∈ S.powerset, h ^ t.card * centeredForestMoment μ R h (S \ t))
        = ∑ u ∈ S.powerset,
            h ^ (S.card - u.card) * centeredForestMoment μ R h u := by
          apply Finset.sum_bij (fun t _ => S \ t)
          · intro t _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
          · intro t1 ht1 t2 ht2 h
            have h1 : t1 ⊆ S := Finset.mem_powerset.mp ht1
            have h2 : t2 ⊆ S := Finset.mem_powerset.mp ht2
            calc t1 = S \ (S \ t1) := (Finset.sdiff_sdiff_eq_self h1).symm
              _ = S \ (S \ t2) := by rw [h]
              _ = t2 := Finset.sdiff_sdiff_eq_self h2
          · intro u hu
            exact ⟨S \ u, Finset.mem_powerset.mpr Finset.sdiff_subset,
              Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hu)⟩
          · intro t ht
            have hsub : t ⊆ S := Finset.mem_powerset.mp ht
            have hcard : (S \ t).card = S.card - t.card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
            rw [hcard]
            congr 1
            have hle : t.card ≤ S.card := Finset.card_le_card hsub
            rw [Nat.sub_sub_self hle]

/-- The first centered moment indexed by an unordered edge. -/
noncomputable def edgeDelta (μ : γ → ℝ) (R : PairRelations k γ) (h : ℝ)
    (e : Sym2 (Fin k)) : ℝ :=
  Sym2.lift ⟨fun i j => if i < j then Delta μ R h i j else Delta μ R h j i, by
    intro i j
    by_cases hij : i < j
    · have hji : ¬ j < i := by omega
      simp [hij, hji]
    · by_cases hji : j < i
      · simp [hij, hji]
      · have heq : i = j := by omega
        subst heq
        simp⟩ e

lemma edgeDelta_mk_of_lt {μ : γ → ℝ} {R : PairRelations k γ} {h : ℝ}
    {i j : Fin k} (hij : i < j) : edgeDelta μ R h s(i, j) = Delta μ R h i j := by
  simp [edgeDelta, hij]

lemma centeredForestMoment_empty {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) :
    centeredForestMoment μ R h ∅ = 1 := by
  classical
  unfold centeredForestMoment
  have hfun : (fun c : Fin k → γ => ∏ e ∈ (∅ : Finset (Sym2 (Fin k))),
      edgeZ R h e c) = (fun _ => (1 : ℝ)) := by
    funext c
    simp
  rw [hfun, expectWord_const _ hμ 1]

lemma centeredForestMoment_singleton_of_lt {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) {i j : Fin k} (hij : i < j) :
    centeredForestMoment μ R h {s(i, j)} = Delta μ R h i j := by
  classical
  unfold centeredForestMoment
  have hfun : (fun c : Fin k → γ =>
      ∏ e ∈ ({s(i, j)} : Finset (Sym2 (Fin k))), edgeZ R h e c)
      = centeredBad R i j h := by
    funext c
    simp [edgeZ_mk_of_lt hij]
  rw [hfun]
  exact expectWord_centeredBad hμ R i j h

lemma centeredForestMoment_singleton {μ : γ → ℝ} (hμ : IsProbability μ)
    (R : PairRelations k γ) (h : ℝ) (e : Sym2 (Fin k)) :
    centeredForestMoment μ R h {e} = edgeDelta μ R h e := by
  classical
  induction e using Sym2.ind with
  | _ i j =>
    by_cases hij : i < j
    · rw [edgeDelta_mk_of_lt hij, centeredForestMoment_singleton_of_lt hμ R h hij]
    · by_cases hji : j < i
      · rw [show s(i, j) = s(j, i) from Sym2.eq_swap,
          edgeDelta_mk_of_lt hji, centeredForestMoment_singleton_of_lt hμ R h hji]
      · have heq : i = j := by omega
        subst heq
        have hdiag : centeredForestMoment μ R h {s(i, i)} = Delta μ R h i i := by
          unfold centeredForestMoment
          have hfun : (fun c : Fin k → γ =>
              ∏ e ∈ ({s(i, i)} : Finset (Sym2 (Fin k))), edgeZ R h e c)
              = centeredBad R i i h := by
            funext c
            simp [edgeZ]
          rw [hfun]
          exact expectWord_centeredBad hμ R i i h
        rw [hdiag]
        simp [edgeDelta]

lemma sum_powersetCard_one (S : Finset (Sym2 (Fin k)))
    (F : Finset (Sym2 (Fin k)) → ℝ) :
    (∑ u ∈ S.powersetCard 1, F u) = ∑ e ∈ S, F {e} := by
  classical
  rw [Finset.powersetCard_one]
  rw [Finset.sum_map]
  rfl
