import Elliptope.Edges
import Elliptope.Classification
import Elliptope.Density

/-!
# Kuramoto energy on undirected edges

The energy summed over ordered pairs and the usual sum over undirected
edges differ by a factor of two. Their strict minima modulo rotations,
reflections and whole turns agree for every simple graph.
-/

noncomputable section
namespace Elliptope

variable {I : Type} [Fintype I] {A : I → I → ℝ}

theorem DenseGraph.simpleOn (hA : DenseGraph A) : SimpleOn A :=
  ⟨hA.binary, hA.symm, hA.diag⟩

variable [LinearOrder I]

/-- The homogeneous Kuramoto energy, counting each undirected edge once. -/
def kuramoto (A : I → I → ℝ) (θ : I → ℝ) : ℝ :=
  ∑ e : Edge A, (1 - Real.cos (θ e.val.1 - θ e.val.2))

/-- A strict local minimum modulo the circle symmetries. -/
def StrictMinimum (A : I → I → ℝ) (θ : I → ℝ) : Prop :=
  ∃ ε > 0, ∀ φ : I → ℝ, dist φ θ < ε → ¬ SameOrbit φ θ → kuramoto A θ < kuramoto A φ

/-- The diagonal contributes zero and reversing an edge preserves its energy. -/
theorem phaseEnergy_eq_twice (hA : SimpleOn A) (θ : I → ℝ) :
    phaseEnergy A (phaseGram θ) = 2 * kuramoto A θ := by
  let t := fun i j => if i < j ∧ A i j = 1 then 1 - Real.cos (θ i - θ j) else 0
  have hsum : ∑ i, ∑ j, t i j = kuramoto A θ := by
    rw [← Fintype.sum_prod_type' t]
    let p := fun q : I × I => q.1 < q.2 ∧ A q.1 q.2 = 1
    let f := fun q : I × I => 1 - Real.cos (θ q.1 - θ q.2)
    exact (Finset.sum_filter (s := Finset.univ) p f).symm.trans
      (Finset.sum_subtype (Finset.univ.filter p) (p := p) (by simp) f)
  have hsplit (i j : I) : A i j * (1 - phaseGram θ i j) = t i j + t j i := by
    unfold phaseGram
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases hA.binary i j with he | he <;> simp [t, hij, not_lt_of_ge hij.le, he]
    · simp [t]
    · rw [hA.symm i j, ← Real.cos_neg (θ i - θ j), neg_sub]
      rcases hA.binary j i with he | he <;> simp [t, hji, not_lt_of_ge hji.le, he]
  simp only [phaseEnergy, hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => t j i), hsum, two_mul]

/-- The same radius witnesses strictness in either energy convention. -/
theorem strictMinimum_iff (hA : SimpleOn A) {θ : I → ℝ} :
    StrictMinimum A θ ↔ StrictPhase A θ := by
  simp only [StrictMinimum, StrictPhase, phaseEnergy_eq_twice hA,
    mul_lt_mul_iff_right₀ (zero_lt_two : (0 : ℝ) < 2)]

end Elliptope
