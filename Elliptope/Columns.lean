import Elliptope.Basic
import Elliptope.Transverse

/-! The number of nonzero columns in an orthogonal factor equals the rank
of its Gram matrix. In particular a planar Gram matrix has support in
two coordinate directions of every orthogonal factor. -/
open Matrix
noncomputable section
namespace Elliptope
variable {I : Type} [Fintype I]

def colMass (X : I → I → ℝ) (k : I) := ∑ i, X i k * X i k

lemma colMass_nonneg (X : I → I → ℝ) (k : I) : 0 ≤ colMass X k :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma entry_of_mass_zero {X : I → I → ℝ} {k : I} (hk : colMass X k = 0)
    (i : I) : X i k = 0 := by
  have h := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun j => X j k * X j k) (fun _ _ => mul_self_nonneg _)).mp hk i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp h

lemma orth_rank {X : I → I → ℝ} (hX : Orth X) :
    (Matrix.of (gramOf X)).rank = Fintype.card {k // colMass X k ≠ 0} := by
  classical
  have e : (Matrix.of X)ᴴ * Matrix.of X = diagonal (colMass X) := by
    ext k l
    by_cases hkl : k = l
    · subst l; simp [Matrix.mul_apply, colMass]
    · simp [Matrix.mul_apply, hkl, hX k l hkl]
  rw [gram_mat, rank_self_mul_conjTranspose, ← rank_conjTranspose_mul_self, e, rank_diagonal]

lemma two_columns_of_card [Nontrivial I] {X : I → I → ℝ}
    (h : Fintype.card {k // colMass X k ≠ 0} ≤ 2) :
    ∃ k l : I, k ≠ l ∧ planeGram X k l = gramOf X := by
  classical
  rw [Fintype.card_subtype] at h
  have h2 : 2 ≤ (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    exact Fintype.one_lt_card
  obtain ⟨s, hs, _, hcard⟩ :=
    Finset.exists_subsuperset_card_eq (Finset.subset_univ _) h h2
  obtain ⟨k,l,hkl,rfl⟩ := Finset.card_eq_two.mp hcard
  refine ⟨k,l,hkl,?_⟩
  funext i j
  have hsum : (∑ a ∈ ({k,l} : Finset I), X i a * X j a) = X i ⬝ᵥ X j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a ha hn
    have hz : colMass X a = 0 := by
      by_contra hh
      exact hn (hs (Finset.mem_filter.mpr ⟨ha,hh⟩))
    rw [entry_of_mass_zero hz i, zero_mul]
  simpa [gramOf, planeGram, hkl] using hsum

lemma two_columns [Nontrivial I] {X : I → I → ℝ} (horth : Orth X)
    (hp : gramOf X ∈ Planar I) : ∃ k l : I, k ≠ l ∧ planeGram X k l = gramOf X := by
  classical
  obtain ⟨Y, _, hY⟩ := hp
  have h := gram_rank_le Y
  rw [hY, orth_rank horth, Fintype.card_fin] at h
  exact two_columns_of_card h

lemma planar_rank {C : I → I → ℝ} (hp : C ∈ Planar I) :
    (Matrix.of C).rank ≤ 2 := by
  obtain ⟨X,_,rfl⟩ := hp
  simpa using gram_rank_le X

lemma planar_corr {C : I → I → ℝ} (hp : C ∈ Planar I) : C ∈ Corr I := by
  obtain ⟨X,hX,rfl⟩ := hp
  exact gram_corr hX

end Elliptope
