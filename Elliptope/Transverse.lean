import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Comparison with a planar projection

A finite perturbation argument for §8. When the columns are orthogonal,
the two distinguished coordinates and the residual directions have zero
total cross term in each row. The missing entries and the squared residual
can be estimated directly, giving a strict comparison without a Taylor
expansion.
-/

namespace Elliptope

variable {I J : Type*}

/-- The Gram entries after projection to the two designated coordinates. -/
noncomputable def planeGram (X : I → J → ℝ) (k l : J) (i j : I) : ℝ :=
  X i k * X j k + X i l * X j l

/-- For unit rows, the square of the distance from the designated plane. -/
noncomputable def offPlaneSq (X : I → J → ℝ) (k l : J) (i : I) : ℝ :=
  1 - planeGram X k l i i

namespace Transverse

variable [Fintype J] [DecidableEq J]

private noncomputable def residual (X : I → J → ℝ) (k l : J) (i j : I) : ℝ :=
  ∑ a ∈ (Finset.univ.erase k).erase l, X i a * X j a

private lemma split (X : I → J → ℝ) (k l : J) (hkl : k ≠ l) (i j : I) :
    X i ⬝ᵥ X j = planeGram X k l i j + residual X k l i j := by
  unfold dotProduct planeGram residual
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩)]
  ring

private lemma diagonal (X : I → J → ℝ) (k l : J) (hkl : k ≠ l)
    (hX : ∀ i, X i ⬝ᵥ X i = 1) (i : I) :
    offPlaneSq X k l i = residual X k l i i := by
  unfold offPlaneSq
  linarith only [split X k l hkl i i, hX i]

private lemma residual_bound (X : I → J → ℝ) (k l : J) (i j : I) :
    |2 * residual X k l i j| ≤ residual X k l i i + residual X k l j j := by
  unfold residual
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, abs_le, ← Finset.sum_neg_distrib]
  constructor
  · exact Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (X i a + X j a)]
  · exact Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (X i a - X j a)]

omit [Fintype J] [DecidableEq J] in
private lemma plane_bound (X : I → J → ℝ) (k l : J) (i j : I)
    (hi : 0 ≤ offPlaneSq X k l i) (hj : 0 ≤ offPlaneSq X k l j) :
    |planeGram X k l i j| ≤ 1 := by
  unfold offPlaneSq planeGram at *
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (X i k + X j k), sq_nonneg (X i l + X j l)]
  · nlinarith [sq_nonneg (X i k - X j k), sq_nonneg (X i l - X j l)]

variable [Fintype I]

private lemma cross_zero (X : I → J → ℝ) (k l : J)
    (horth : ∀ a b, a ≠ b → (∑ i, X i a * X i b) = 0) (i : I) :
    ∑ j, planeGram X k l i j * residual X k l i j = 0 := by
  have ann (a : J) (ha : a = k ∨ a = l) :
      ∑ j, X j a * residual X k l i j = 0 := by
    simp only [residual, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b hb => ?_
    obtain ⟨hbl, hbk⟩ := Finset.mem_erase.mp hb
    have hab : a ≠ b := by
      rcases ha with rfl | rfl
      · exact (Finset.mem_erase.mp hbk).1.symm
      · exact hbl.symm
    simp_rw [mul_left_comm (X _ a) (X i b)]
    rw [← Finset.mul_sum, horth a b hab, mul_zero]
  simp only [planeGram, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    ann k (Or.inl rfl), ann l (Or.inr rfl), mul_zero, add_zero]

/-- The normalization gain dominates the product of the sum of squared heights
with the original planar squared correlation. -/
private lemma normalization (x y b g : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1 / 128) (hy' : y ≤ 1 / 128)
    (hg : b ^ 2 = (1 - x) * (1 - y) * g ^ 2) :
    (x + y) * b ^ 2 ≤ g ^ 2 - b ^ 2 := by
  have h1 : 0 ≤ 1 - x := by linarith
  have h2 : 0 ≤ 1 - y := by linarith
  have h : 0 ≤ (x ^ 2 * (1 - y) + y ^ 2 * (1 - x) + x * y) * g ^ 2 := by positivity
  rw [hg]
  linarith only [h]

/-- Separate the cross term that vanishes on summation. The price of the
remaining terms is a coefficient linear in the sum of squared heights. -/
private lemma pair_bound (x y b z g a : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ 1 / 128) (hy' : y ≤ 1 / 128) (h0 : 0 ≤ a) (h1 : a ≤ 1)
    (hb : |b| ≤ 1) (hz : |2 * z| ≤ x + y)
    (hg : b ^ 2 = (1 - x) * (1 - y) * g ^ 2) :
    a * (b + z) ^ 2 ≤ a * g ^ 2 + 2 * (b * z) +
      (1 - a - a * b ^ 2 + 1 / 256) * (x + y) := by
  have hcross : -(x + y) ≤ 2 * (b * z) := by
    apply (abs_le.mp _).1
    rw [mul_left_comm, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hb).trans hz
  have hsq : z ^ 2 ≤ 1 / 256 * (x + y) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hz
    have hzu : |z| ≤ 1 / 128 := by linarith
    linarith only [hz, sq_abs z, mul_le_mul_of_nonneg_left hzu (abs_nonneg z)]
  linarith only [mul_le_mul_of_nonneg_left hcross (sub_nonneg.mpr h1),
    mul_le_mul_of_nonneg_left (normalization x y b g hx hy hx' hy' hg) h0,
    mul_le_mul_of_nonneg_right h1 (sq_nonneg z), hsq]

private lemma weighted_neg (W : I → I → ℝ) (d : I → ℝ)
    (hs : ∀ i j, W i j = W j i) (hrow : ∀ i, ∑ j, W i j < 0)
    (hd : ∀ i, 0 ≤ d i) (hpos : ∃ i, 0 < d i) :
    ∑ i, ∑ j, W i j * (d i + d j) < 0 := by
  have hdiag : ∑ i, ∑ j, W i j * d i < 0 := by
    simp only [← Finset.sum_mul]
    obtain ⟨i, hi⟩ := hpos
    exact Finset.sum_neg' (fun j _ => mul_nonpos_of_nonpos_of_nonneg (hrow j).le (hd j))
      ⟨i, Finset.mem_univ _, mul_neg_of_neg_of_pos (hrow i) hi⟩
  have hswap : ∑ i, ∑ j, W i j * d j = ∑ i, ∑ j, W i j * d i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hs]
  simp only [mul_add, Finset.sum_add_distrib, hswap]
  exact add_neg hdiag hdiag

end Transverse

open Transverse

/-- A strict finite comparison for §8. The two chosen columns describe a
plane and `g` gives the correlations of the normalized planar projections.
Any positive squared height forces the full objective below the planar one.
The row and height bounds hold throughout a neighborhood of a planar maximum
with planar row scores at least `(11/32) * n`. -/
theorem transverse [Fintype I] [Fintype J] [DecidableEq J]
    (A : I → I → ℝ) (X : I → J → ℝ) (k l : J) (g : I → I → ℝ)
    (hkl : k ≠ l) (hX : ∀ i, X i ⬝ᵥ X i = 1)
    (horth : ∀ a b, a ≠ b → (∑ i, X i a * X i b) = 0)
    (hs : ∀ i j, A i j = A j i) (h0 : ∀ i j, 0 ≤ A i j) (h1 : ∀ i j, A i j ≤ 1)
    (hd : ∀ i, 11 / 16 * (Fintype.card I : ℝ) ≤ ∑ j, A i j)
    (hsmall : ∀ i, offPlaneSq X k l i ≤ 1 / 128)
    (hb : ∀ i, 21 / 64 * (Fintype.card I : ℝ) ≤ ∑ j, A i j * (planeGram X k l i j) ^ 2)
    (hg : ∀ i j, (planeGram X k l i j) ^ 2 =
      (1 - offPlaneSq X k l i) * (1 - offPlaneSq X k l j) * (g i j) ^ 2)
    (hpos : ∃ i, 0 < offPlaneSq X k l i) :
    (∑ i, ∑ j, A i j * (X i ⬝ᵥ X j) ^ 2) < ∑ i, ∑ j, A i j * (g i j) ^ 2 := by
  let d := offPlaneSq X k l
  let B := planeGram X k l
  let Z := residual X k l
  let W (i j : I) := 1 - A i j - A i j * (B i j) ^ 2 + 1 / 256
  have hd0 (i : I) : 0 ≤ d i := by
    unfold d
    rw [diagonal X k l hkl hX]
    exact Finset.sum_nonneg fun a _ => mul_self_nonneg _
  have hWsym (i j : I) : W i j = W j i := by
    unfold W B planeGram
    rw [hs]
    ring
  have hWrow (i : I) : ∑ j, W i j < 0 := by
    haveI : Nonempty I := ⟨i⟩
    have hn : 0 < (Fintype.card I : ℝ) := by positivity
    simp only [W, B, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    linarith only [hd i, hb i, hn]
  calc
    _ ≤ ∑ i, ∑ j, (A i j * (g i j) ^ 2 + 2 * (B i j * Z i j) + W i j * (d i + d j)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [split X k l hkl i j]
      refine pair_bound (d i) (d j) (B i j) (Z i j) (g i j) (A i j)
        (hd0 i) (hd0 j) (hsmall i) (hsmall j) (h0 i j) (h1 i j)
        (plane_bound X k l i j (hd0 i) (hd0 j)) ?_ (hg i j)
      unfold d
      rw [diagonal X k l hkl hX, diagonal X k l hkl hX]
      exact residual_bound X k l i j
    _ = (∑ i, ∑ j, A i j * (g i j) ^ 2) + ∑ i, ∑ j, W i j * (d i + d j) := by
      simp only [B, Z, Finset.sum_add_distrib, ← Finset.mul_sum,
        cross_zero X k l horth, mul_zero, add_zero]
    _ < _ := add_lt_of_neg_right _ (weighted_neg W d hWsym hWrow hd0 hpos)

/-- If there is no positive height, projection preserves every correlation. -/
theorem planeGram_eq_of_no_height [Fintype J] [DecidableEq J]
    (X : I → J → ℝ) (k l : J) (hkl : k ≠ l) (hX : ∀ i, X i ⬝ᵥ X i = 1)
    (h : ¬ ∃ i, 0 < offPlaneSq X k l i) :
    planeGram X k l = fun i j => X i ⬝ᵥ X j := by
  have hd (i : I) : residual X k l i i ≤ 0 := by
    rw [← diagonal X k l hkl hX]
    exact not_lt.mp fun hi => h ⟨i, hi⟩
  funext i j
  have hz := abs_nonpos_iff.mp ((residual_bound X k l i j).trans (add_nonpos (hd i) (hd j)))
  rw [split X k l hkl i j]
  linarith only [hz]

end Elliptope
