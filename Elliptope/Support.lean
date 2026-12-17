import Elliptope.Basic
import Elliptope.Iteration
import Elliptope.Variation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Stationarity of fixed points

A fixed point maximizes a linear functional on the graph elliptope. Its derivative
along the normalized row path gives the stationarity relation, even when the
squared norm has no local maximum.
-/

open Filter Topology

namespace Elliptope

variable {I J : Type} [Fintype I] [Fintype J] {A : I → I → ℝ}

private theorem varyRow_deriv (x v : J → ℝ) (k : J) :
    HasDerivAt (fun s => varyRow x v s k) (v k) 0 := by
  have hid := hasDerivAt_id' (0 : ℝ)
  have hd := (((hid.fun_pow 2).mul_const (v ⬝ᵥ v)).const_add 1).sqrt (by simp)
  have ht := (hd.fun_inv (by simp)).fun_mul ((hid.mul_const (v k)).const_add (x k))
  simpa [varyRow] using ht

private theorem dotPath_deriv (x y v w : J → ℝ) :
    HasDerivAt (fun s => varyRow x v s ⬝ᵥ varyRow y w s) (v ⬝ᵥ y + x ⬝ᵥ w) 0 := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun k _ => ?_
  simpa [varyRow] using (varyRow_deriv x v k).fun_mul (varyRow_deriv y w k)

/-- Every fixed point of the support iteration is stationary on each Gram factor. -/
theorem support_first {X : I → J → ℝ} (hA : DenseGraph A) (hX : X ∈ Frames I J)
    (hfix : IsStep (elliptope A) score (mask A (gramOf X)) (mask A (gramOf X)))
    (v : I → J → ℝ) (hv : ∀ i, v i ⬝ᵥ X i = 0) :
    (∑ i, ∑ j, A i j * (2 * (X i ⬝ᵥ X j) * (v i ⬝ᵥ X j + X i ⬝ᵥ v j))) = 0 := by
  let Y : ℝ → I → J → ℝ := fun s i => varyRow (X i) (v i) s
  have hy (s : ℝ) : Y s ∈ Frames I J := fun i => varyRow_unit (hX i) (hv i) s
  have hy0 : Y 0 = X := by ext i k; simp [Y, varyRow]
  let F := fun s => score (mask A (gramOf X)) (mask A (gramOf (Y s)))
  have hm : IsLocalMax F 0 := by
    refine Eventually.of_forall fun s => ?_
    change F s ≤ F 0
    unfold F
    rw [hy0]
    exact hfix.2 _ ⟨_, gram_corr (hy s), rfl⟩
  have hd : HasDerivAt F
      (∑ i, ∑ j, A i j * ((X i ⬝ᵥ X j) * (v i ⬝ᵥ X j + X i ⬝ᵥ v j))) 0 := by
    unfold F score mask gramOf Y
    refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
    have hdij := ((dotPath_deriv (X i) (X j) (v i) (v j)).const_mul (A i j)).const_mul
      (A i j * (X i ⬝ᵥ X j))
    rcases hA.binary i j with e|e <;> simpa [e] using hdij
  have hz := congrArg (fun a : ℝ => 2 * a) (hm.hasDerivAt_eq_zero hd)
  simp only [Finset.mul_sum, mul_zero] at hz
  refine Eq.trans ?_ hz
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

end Elliptope
