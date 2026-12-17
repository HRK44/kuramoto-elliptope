import Elliptope.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Uniqueness of a completion with planar midpoint

Section 9 uses only the following property of the two proposed completions:
their midpoint has a Gram representation in the plane. A spanning edge fixes
the entries on its endpoints, and positive semidefiniteness transfers every
linear relation on the planar rows to both completions.
-/

open Matrix
noncomputable section

namespace Elliptope

variable {I : Type} [Fintype I] {A C D : I → I → ℝ}

/-- Any two closed neighborhoods meet under the degree hypothesis. -/
lemma DenseGraph.common_neighbor (hA : DenseGraph A) (i j : I) :
    ∃ k, A i k = 1 ∧ A j k = 1 := by
  by_contra h
  have hk (k : I) : A i k + A j k ≤ 1 := by
    rcases hA.binary i k with hi | hi
    · simpa [hi] using hA.le j k
    rcases hA.binary j k with hj | hj
    · simp [hi, hj]
    exact (h ⟨k, hi, hj⟩).elim
  have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ => hk k
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  haveI : Nonempty I := ⟨i⟩
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  linarith [hA.degree i, hA.degree j]

namespace Completion

private def det (x y : Fin 2 → ℝ) := x 0 * y 1 - x 1 * y 0

private lemma span_pair (x y : Fin 2 → ℝ) (h : det x y ≠ 0) (z : Fin 2 → ℝ) :
    ∃ a b : ℝ, z = a • x + b • y := by
  refine ⟨det z y / det x y, det x z / det x y, ?_⟩
  funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  unfold det
  fin_cases k <;> simp <;> ring

private lemma along_line (x y : Fin 2 → ℝ) (hy : y ⬝ᵥ y = 1) (h : det x y = 0) :
    x = (x ⬝ᵥ y) • y := by
  unfold det at h
  funext k
  simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Fin.sum_univ_two] at hy ⊢
  fin_cases k <;> simp
  · linear_combination y 1 * h - x 0 * hy
  · linear_combination -y 0 * h - x 1 * hy

/-- If no edge spans a plane, a common neighbor witnesses that any two rows
are collinear. In that case the loop at a single vertex suffices. -/
private lemma spanning_edge [Nonempty I] (hA : DenseGraph A)
    {X : I → Fin 2 → ℝ} (hX : X ∈ Frames I (Fin 2)) :
    ∃ u v, A u v = 1 ∧ ∀ i, ∃ a b : ℝ, X i = a • X u + b • X v := by
  by_cases h : ∃ u v, A u v = 1 ∧ det (X u) (X v) ≠ 0
  · obtain ⟨u, v, he, hd⟩ := h
    exact ⟨u, v, he, fun i => span_pair _ _ hd (X i)⟩
  have along (i j : I) (he : A i j = 1) : X i = (X i ⬝ᵥ X j) • X j :=
    along_line (X i) (X j) (hX j) (by
      by_contra hd
      exact h ⟨i, j, he, hd⟩)
  obtain ⟨u⟩ := ‹Nonempty I›
  refine ⟨u, u, hA.diag u, fun i => ?_⟩
  obtain ⟨k, hik, huk⟩ := hA.common_neighbor i u
  refine ⟨(X i ⬝ᵥ X k) * (X k ⬝ᵥ X u), 0, ?_⟩
  rw [zero_smul, add_zero, MulAction.mul_smul, ← along k u ((hA.symm k u).trans huk), ← along i k hik]

/-- A positive semidefinite sum has the intersection of the two kernels. -/
private lemma kernel_sum (hc : C ∈ Corr I) (hd : D ∈ Corr I) (z : I → ℝ)
    (hz : ∀ i, C i ⬝ᵥ z + D i ⬝ᵥ z = 0) :
    Matrix.of C *ᵥ z = 0 ∧ Matrix.of D *ᵥ z = 0 := by
  have hz' : Matrix.of C *ᵥ z + Matrix.of D *ᵥ z = 0 := funext hz
  have h := congrArg (fun y => star z ⬝ᵥ y) hz'
  simp only [dotProduct_add, dotProduct_zero] at h
  rw [← hc.1.dotProduct_mulVec_zero_iff, ← hd.1.dotProduct_mulVec_zero_iff]
  constructor <;> linarith [hc.1.2 z, hd.1.2 z]

private lemma extend_row (hc : C ∈ Corr I) (hd : D ∈ Corr I)
    {X : I → Fin 2 → ℝ} (hX : gramOf X = fun i j => (C i j + D i j) / 2)
    {u v : I} (hspan : ∀ i, ∃ a b : ℝ, X i = a • X u + b • X v)
    (j : I) (hu : C j u = D j u) (hv : C j v = D j v) (i : I) :
    C j i = D j i := by
  classical
  obtain ⟨a, b, hi⟩ := hspan i
  let z : I → ℝ := (Pi.single i 1 : I → ℝ) - (Pi.single u a : I → ℝ) - (Pi.single v b : I → ℝ)
  have dot (w : I → ℝ) : w ⬝ᵥ z = w i - a * w u - b * w v := by
    simp only [z, dotProduct_sub, dotProduct_single]
    ring
  have mid (k l : I) : X k ⬝ᵥ X l = (C k l + D k l) / 2 :=
    congrFun (congrFun hX k) l
  have hzero (k : I) : C k ⬝ᵥ z + D k ⬝ᵥ z = 0 := by
    have rel : X k ⬝ᵥ X i = a * (X k ⬝ᵥ X u) + b * (X k ⬝ᵥ X v) := by
      rw [hi, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    rw [mid, mid, mid] at rel
    rw [dot, dot]
    linarith
  obtain ⟨hc', hd'⟩ := kernel_sum hc hd z hzero
  have h₁ : C j ⬝ᵥ z = 0 := congrFun hc' j
  have h₂ : D j ⬝ᵥ z = 0 := congrFun hd' j
  rw [dot, hu, hv] at h₁
  rw [dot] at h₂
  linarith

end Completion

open Completion

/-- Any two correlation matrices agreeing on the graph and having a planar
midpoint coincide. The planar midpoint may have rank one. -/
theorem unique_of_planar [Nonempty I] (hA : DenseGraph A) (hc : C ∈ Corr I)
    (hd : D ∈ Corr I) (heq : mask A C = mask A D)
    (hmid : (fun i j => (C i j + D i j) / 2) ∈ Planar I) : C = D := by
  obtain ⟨X, hX, hmid⟩ := hmid
  obtain ⟨u, v, he, hspan⟩ := spanning_edge hA hX
  have edge (i j : I) (h : A i j = 1) : C i j = D i j := by
    simpa [mask, h] using congrFun (congrFun heq i) j
  have extend := extend_row hc hd hmid hspan
  have hu := extend u (edge u u (hA.diag u)) (edge u v he)
  have hv := extend v (edge v u ((hA.symm v u).trans he)) (edge v v (hA.diag v))
  have flip (i j : I) (h : C i j = D i j) : C j i = D j i := by
    have h₁ : C i j = C j i := by simpa using hc.1.1.apply j i
    have h₂ : D i j = D j i := by simpa using hd.1.1.apply j i
    exact h₁.symm.trans (h.trans h₂)
  exact funext fun i => funext (extend i (flip _ _ (hu i)) (flip _ _ (hv i)))

end Elliptope
