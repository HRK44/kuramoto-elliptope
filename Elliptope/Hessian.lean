import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Collective second variations

Section 4 of the graph elliptope argument. We use the symmetric matrices
`Eₖₗ + Eₗₖ` indexed by **ordered** pairs. Their sum of squared matrix
coefficients is four times the sum for a Frobenius-orthonormal basis.
This avoids choosing an ordering of the coordinates or normalizing by √2.
-/

namespace Elliptope

variable {J : Type*} [Fintype J] [DecidableEq J]

namespace Collective

/-- Apply the symmetric matrix indexed by the ordered pair `p`. -/
private noncomputable def act (p : J × J) (x : J → ℝ) : J → ℝ :=
  Pi.single p.1 (x p.2) + Pi.single p.2 (x p.1)

private lemma symmetric (p : J × J) (x y : J → ℝ) :
    x ⬝ᵥ act p y = act p x ⬝ᵥ y := by
  simp only [act, dotProduct_add, add_dotProduct, dotProduct_single, single_dotProduct]
  ring

/-- The completeness identity for the symmetric directions. -/
private lemma completeness (x y z w : J → ℝ) :
    ∑ p : J × J, (act p x ⬝ᵥ y) * (act p z ⬝ᵥ w) =
      2 * ((x ⬝ᵥ z) * (y ⬝ᵥ w) + (x ⬝ᵥ w) * (y ⬝ᵥ z)) := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ k, ∑ l, ((x k * z k) * (y l * w l) + (x k * w k) * (y l * z l) +
        ((x l * z l) * (y k * w k) + (x l * w l) * (y k * z k))) := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [act, add_dotProduct, single_dotProduct]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, dotProduct]
      ring

/-- Trace the completeness identity against the coordinate vectors. -/
private lemma trace (x y : J → ℝ) :
    ∑ p : J × J, act p x ⬝ᵥ act p y =
      2 * ((Fintype.card J : ℝ) + 1) * (x ⬝ᵥ y) := by
  calc
    _ = ∑ k, ∑ p : J × J,
        (act p x ⬝ᵥ Pi.single k 1) * (act p y ⬝ᵥ Pi.single k 1) := by
      simp only [dotProduct_single_one]
      exact Finset.sum_comm
    _ = _ := by
      simp only [completeness]
      simp only [dotProduct_single_one, single_one_dotProduct, Pi.single_eq_same,
        mul_one, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      unfold dotProduct
      ring

/-- Project the matrix action onto the tangent plane of the sphere at `x`. -/
private noncomputable def shift (p : J × J) (x : J → ℝ) : J → ℝ :=
  act p x - (act p x ⬝ᵥ x) • x

private lemma tangent (p : J × J) (x : J → ℝ) (hx : x ⬝ᵥ x = 1) :
    shift p x ⬝ᵥ x = 0 := by
  simp [shift, hx]

private lemma sum_shift_dot (x y : J → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    ∑ p : J × J, shift p x ⬝ᵥ shift p y =
      2 * ((Fintype.card J : ℝ) - 3) * (x ⬝ᵥ y) + 4 * (x ⬝ᵥ y) ^ 3 := by
  calc
    _ = ∑ p : J × J, (act p x ⬝ᵥ act p y -
        (act p x ⬝ᵥ x) * (act p y ⬝ᵥ x) -
        (act p x ⬝ᵥ y) * (act p y ⬝ᵥ y) +
        (x ⬝ᵥ y) * ((act p x ⬝ᵥ x) * (act p y ⬝ᵥ y))) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [shift, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, dotProduct_comm x (act p y)]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        trace, completeness, hx, hy]
      ring

private lemma sum_shift_sq (x y : J → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    ∑ p : J × J, (shift p x ⬝ᵥ y + x ⬝ᵥ shift p y) ^ 2 =
      8 * (1 - (x ⬝ᵥ y) ^ 2) ^ 2 := by
  calc
    _ = ∑ p : J × J, (4 * ((act p x ⬝ᵥ y) * (act p x ⬝ᵥ y)) -
        4 * (x ⬝ᵥ y) * ((act p x ⬝ᵥ y) * (act p x ⬝ᵥ x) +
          (act p x ⬝ᵥ y) * (act p y ⬝ᵥ y)) +
        (x ⬝ᵥ y) ^ 2 * ((act p x ⬝ᵥ x) * (act p x ⬝ᵥ x) +
          (act p y ⬝ᵥ y) * (act p y ⬝ᵥ y) +
          2 * ((act p x ⬝ᵥ x) * (act p y ⬝ᵥ y)))) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [shift, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, symmetric]
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        completeness, hx, hy, dotProduct_comm y x]
      ring

/-- The dependence on the dimension cancels for each individual ordered pair. -/
private lemma sum_coeff (x y : J → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    ∑ p : J × J, ((shift p x ⬝ᵥ y + x ⬝ᵥ shift p y) ^ 2 +
      2 * (x ⬝ᵥ y) * (shift p x ⬝ᵥ shift p y) -
      (x ⬝ᵥ y) ^ 2 * (shift p x ⬝ᵥ shift p x + shift p y ⬝ᵥ shift p y)) =
      8 * ((1 - (x ⬝ᵥ y) ^ 2) * (1 - 2 * (x ⬝ᵥ y) ^ 2)) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_shift_sq x y hx hy, sum_shift_dot x y hx hy,
    sum_shift_dot x x hx hx, sum_shift_dot y y hy hy, hx, hy]
  ring

end Collective

open Collective

/-- At a second-order maximum of the weighted squared correlations, the
collective tangent directions give the graph inequality in §4. No assumption
on the signs of the weights or on the dimension of the span is needed. -/
theorem collective_hessian {I : Type*} [Fintype I] (A : I → I → ℝ) (X : I → J → ℝ)
    (hX : ∀ i, X i ⬝ᵥ X i = 1)
    (hh : ∀ v : I → J → ℝ, (∀ i, v i ⬝ᵥ X i = 0) →
      ∑ i, ∑ j, A i j * ((v i ⬝ᵥ X j + X i ⬝ᵥ v j) ^ 2 +
        2 * (X i ⬝ᵥ X j) * (v i ⬝ᵥ v j) -
        (X i ⬝ᵥ X j) ^ 2 * (v i ⬝ᵥ v i + v j ⬝ᵥ v j)) ≤ 0) :
    ∑ i, ∑ j, A i j * ((1 - (X i ⬝ᵥ X j) ^ 2) * (1 - 2 * (X i ⬝ᵥ X j) ^ 2)) ≤ 0 := by
  let q (p : J × J) (i j : I) := A i j *
    ((shift p (X i) ⬝ᵥ X j + X i ⬝ᵥ shift p (X j)) ^ 2 +
      2 * (X i ⬝ᵥ X j) * (shift p (X i) ⬝ᵥ shift p (X j)) -
      (X i ⬝ᵥ X j) ^ 2 * (shift p (X i) ⬝ᵥ shift p (X i) + shift p (X j) ⬝ᵥ shift p (X j)))
  have edge (i j : I) : ∑ p, q p i j =
      8 * (A i j * ((1 - (X i ⬝ᵥ X j) ^ 2) * (1 - 2 * (X i ⬝ᵥ X j) ^ 2))) := by
    unfold q
    rw [← Finset.mul_sum, sum_coeff _ _ (hX i) (hX j)]
    ring
  have h : (8 : ℝ) *
      (∑ i, ∑ j, A i j * ((1 - (X i ⬝ᵥ X j) ^ 2) * (1 - 2 * (X i ⬝ᵥ X j) ^ 2))) ≤ 0 := by
    calc
      _ = ∑ i, ∑ j, ∑ p, q p i j := by simp only [edge, Finset.mul_sum]
      _ = ∑ i, ∑ p, ∑ j, q p i j := Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ p, ∑ i, ∑ j, q p i j := Finset.sum_comm
      _ ≤ 0 := Finset.sum_nonpos fun p _ => hh (fun i => shift p (X i))
        (fun i => tangent p (X i) (hX i))
  linarith

end Elliptope
