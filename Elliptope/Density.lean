import Elliptope.Basic

/-!
# Minimum degree and the looped mask

The diagonal ones in a graph mask each add one to the corresponding row sum.
The density in Corollary 2 removes that contribution before dividing by `n - 1`.
-/

namespace Elliptope

variable {I : Type}

/-- A simple undirected graph encoded by adjacency plus the identity. -/
structure SimpleOn (A : I → I → ℝ) : Prop where
  binary : ∀ i j, A i j = 0 ∨ A i j = 1
  symm : ∀ i j, A i j = A j i
  diag : ∀ i, A i i = 1

/-- The usual minimum-degree ratio `δ / (n - 1)` for a graph with mask `A`. -/
noncomputable def density [Fintype I] [Nonempty I] (A : I → I → ℝ) : ℝ :=
  (Finset.univ.inf' Finset.univ_nonempty (fun i => ∑ j, A i j) - 1) /
    ((Fintype.card I : ℝ) - 1)

variable [Fintype I] [Nontrivial I] {A : I → I → ℝ}

/-- A density bound holds exactly when it holds at each vertex. -/
theorem le_density_iff {d : ℝ} :
    d ≤ density A ↔ ∀ i, d * ((Fintype.card I : ℝ) - 1) ≤ (∑ j, A i j) - 1 := by
  have hn : 1 < (Fintype.card I : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := I))
  rw [density, le_div_iff₀ (sub_pos.mpr hn), le_sub_iff_add_le, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, forall_true_left, le_sub_iff_add_le]

/-- The minimum-degree hypothesis of Corollary 2 implies the row-sum
hypothesis used in the classification theorem. -/
theorem SimpleOn.dense (hA : SimpleOn A) (h : 11 / 16 ≤ density A) : DenseGraph A := by
  refine ⟨hA.binary, hA.symm, hA.diag, fun i => ?_⟩
  linarith only [le_density_iff.mp h i]

end Elliptope
