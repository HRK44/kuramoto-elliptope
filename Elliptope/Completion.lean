import Elliptope.Rank
import Elliptope.Attraction
import Elliptope.Unique
import Elliptope.Lift

/-!
# Unique completion and the planar reduction

Any completion of an attracting point is a local maximum. If two completions
have the same visible entries, their midpoint is also a completion. Its rank
bound forces the two matrices to agree, even if the original completions
were singular. This gives strictness on the full correlation set.
-/

open Filter Topology

namespace Elliptope

variable {I : Type} [Fintype I] [Nontrivial I] {A C D x : I → I → ℝ}

theorem completion_eq (hA : DenseGraph A)
    (ha : Attracts (elliptope A) score (mask A C))
    (hc : C ∈ Corr I) (hd : D ∈ Corr I) (he : mask A D = mask A C) : D = C := by
  let M := (1/2 : ℝ) • D + (1/2 : ℝ) • C
  have hm : M ∈ Corr I := convex_corr I hd hc (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have hmask : mask A M = mask A C := by
    unfold M
    rw [mask_combo, he, ← add_smul]
    norm_num
  have h := (attracts_iff hA).mp ha
  rw [← hmask] at h
  have hp := planar_of_local hA hm (local_of_mask hA hm h)
  apply unique_of_planar hA hd hc he
  have em : (fun i j => (D i j + C i j) / 2) = M := by
    ext i j
    simp [M]
    ring
  exact em.symm ▸ hp

/-- Uniqueness is among *all* positive semidefinite unit-diagonal completions. -/
theorem attractor_completion (hA : DenseGraph A) (ha : Attracts (elliptope A) score x) :
    ∃ C ∈ Corr I, mask A C = x ∧ (Matrix.of C).rank ≤ 2 ∧
      ∀ D ∈ Corr I, mask A D = x → D = C := by
  obtain ⟨C,hc,rfl⟩ := ha.1.1
  exact ⟨C, hc, rfl, planar_rank (planar_of_local hA hc
    (local_of_mask hA hc ((attracts_iff hA).mp ha))), fun _ => completion_eq hA ha hc⟩

theorem attracts_iff_planar (hA : DenseGraph A) :
    Attracts (elliptope A) score x ↔
      ∃ C, StrictMaxOn (Planar I) (value A) C ∧ mask A C = x := by
  constructor
  · intro ha
    obtain ⟨C,hc,rfl⟩ := ha.1.1
    have hs := (attracts_iff hA).mp ha
    have hp := planar_of_local hA hc (local_of_mask hA hc hs)
    obtain ⟨_,r,hr,hm⟩ := strict_of_mask hA hc hs (fun _ => completion_eq hA ha hc)
    exact ⟨C, ⟨hp, r, hr, fun D hd => hm D (planar_corr hd)⟩, rfl⟩
  · rintro ⟨C,h,rfl⟩
    exact (attracts_iff hA).mpr (lift_strict hA (h.corr_of_planar hA)).1

end Elliptope
