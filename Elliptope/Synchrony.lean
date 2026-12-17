import Elliptope.PhaseTopology
import Elliptope.Unique

/-!
# The synchronized orbit

A zero energy configuration has equal phases modulo full turns on each
edge. A common neighbor propagates this equality to every pair of vertices.
-/

open Real
namespace Elliptope

variable {I : Type} [Fintype I] {A : I → I → ℝ}

/-- Every configuration outside the synchronized orbit has positive energy. -/
theorem phaseEnergy_pos_of_nonsync (hA : DenseGraph A) (φ : I → ℝ)
    (hne : phaseGram φ ≠ phaseGram (0 : I → ℝ)) :
    0 < phaseEnergy A (phaseGram φ) := by
  have nn (i j : I) : 0 ≤ A i j * (1 - cos (φ i - φ j)) :=
    mul_nonneg (hA.nn i j) (sub_nonneg.mpr (cos_le_one _))
  by_contra! h
  have edge (i j : I) (he : A i j = 1) : cos (φ i - φ j) = 1 := by
    have row (k : I) : 0 ≤ ∑ l, A k l * (1 - cos (φ k - φ l)) :=
      Finset.sum_nonneg fun l _ => nn k l
    have hterm : A i j * (1 - cos (φ i - φ j)) ≤ 0 :=
      (Finset.single_le_sum (fun k _ => nn i k) (Finset.mem_univ j)).trans
        ((Finset.single_le_sum (fun k _ => row k) (Finset.mem_univ i)).trans h)
    rw [he, one_mul] at hterm
    exact le_antisymm (cos_le_one _) (sub_nonpos.mp hterm)
  apply hne
  funext i j
  obtain ⟨k, hik, hjk⟩ := hA.common_neighbor i j
  obtain ⟨n, hn⟩ := (cos_eq_one_iff _).mp (edge j k hjk)
  simp only [phaseGram, Pi.zero_apply, sub_self, cos_zero]
  rw [← sub_sub_sub_cancel_right (φ i) (φ j) (φ k), ← hn, cos_sub_int_mul_two_pi, edge i k hik]

/-- Synchrony is a strict energy minimum modulo rotations and reflections. -/
theorem sync_strict [Nonempty I] (hA : DenseGraph A) :
    StrictMaxOn (Planar I) (fun D => -phaseEnergy A D) (phaseGram (0 : I → ℝ)) := by
  apply (strict_phase_iff A _).mpr
  refine ⟨1, zero_lt_one, fun φ _ hne => ?_⟩
  have hz : phaseEnergy A (phaseGram (0 : I → ℝ)) = 0 := by
    simp [phaseEnergy, phaseGram]
  rw [hz]
  exact phaseEnergy_pos_of_nonsync hA φ hne

end Elliptope
