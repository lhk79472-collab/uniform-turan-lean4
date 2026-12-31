import MathPaper.UniformTuran.ForestTaylorBound

/-!
# Counting powerset members containing a fixed edge

`card_powersetCard_filter_mem` is the incidence count behind the
`binom(r-1,s-1)` coefficient in the forest Taylor estimate.
-/

namespace UniformTuran

open Finset

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {γ : Type*} [Fintype γ] [DecidableEq γ]

lemma card_powersetCard_filter_mem {S : Finset (Sym2 (Fin k))} {e : Sym2 (Fin k)}
    (he : e ∈ S) {s : ℕ} (hs : 2 ≤ s) :
    ((S.powersetCard s).filter (fun u => e ∈ u)).card = (S.erase e).card.choose (s - 1) := by
  classical
  rw [← Finset.card_powersetCard (s - 1) (S.erase e)]
  let A : Finset (Finset (Sym2 (Fin k))) :=
    (S.powersetCard s).filter (fun u => e ∈ u)
  let B : Finset (Finset (Sym2 (Fin k))) :=
    (S.erase e).powersetCard (s - 1)
  change A.card = B.card
  apply Finset.card_nbij (fun u => u.erase e)
  · intro u hu
    have huA : u ∈ (S.powersetCard s).filter (fun u => e ∈ u) := by simpa [A] using hu
    have hmem := Finset.mem_filter.mp huA
    have hsub := (Finset.mem_powersetCard.mp hmem.1).1
    have hcard := (Finset.mem_powersetCard.mp hmem.1).2
    have hemem := hmem.2
    simp only [B, Finset.mem_coe, Finset.mem_powersetCard]
    constructor
    · exact Finset.erase_subset_erase e hsub
    · rw [Finset.card_erase_of_mem hemem, hcard]
  · intro u hu v hv huv
    have huA : u ∈ (S.powersetCard s).filter (fun u => e ∈ u) := by simpa [A] using hu
    have hvA : v ∈ (S.powersetCard s).filter (fun u => e ∈ u) := by simpa [A] using hv
    have huE : e ∈ u := (Finset.mem_filter.mp huA).2
    have hvE : e ∈ v := (Finset.mem_filter.mp hvA).2
    change u.erase e = v.erase e at huv
    have h1 : insert e (u.erase e) = u := Finset.insert_erase huE
    have h2 : insert e (v.erase e) = v := Finset.insert_erase hvE
    rw [← h1, ← h2, huv]
  · intro w hw
    have hwB : w ∈ (S.erase e).powersetCard (s - 1) := by simpa [B] using hw
    have hwpc := Finset.mem_powersetCard.mp hwB
    have hwsub := hwpc.1
    have hwcard := hwpc.2
    have hne : e ∉ w := by
      intro hem
      exact (Finset.mem_erase.mp (hwsub hem)).1 rfl
    refine ⟨insert e w, ?_, ?_⟩
    · change insert e w ∈ A
      have hsubS : insert e w ⊆ S := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxw
        · exact he
        · exact (Finset.mem_erase.mp (hwsub hxw)).2
      simp [A, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨hsubS, ?_⟩
      rw [Finset.card_insert_of_notMem hne, hwcard]
      omega
    · exact Finset.erase_insert hne

end UniformTuran
