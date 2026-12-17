import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The fourth moment of a real spherical configuration

We subtract the traces from each fourth tensor power and take the squared norm
of the sum of the residuals. All tensors below are functions on quadruples.
The inequalities in §§4–5 of the paper use ordered pairs, including the diagonal.
-/

noncomputable section

namespace Elliptope
namespace Moment

variable {I J : Type*}

private abbrev Quad (J : Type*) := J × J × J × J

private def fourth (x : J → ℝ) : Quad J → ℝ :=
  fun ⟨a, b, c, d⟩ => x a * x b * x c * x d

private def s12 : Equiv.Perm (Quad J) :=
  Function.Involutive.toPerm (fun ⟨a, b, c, d⟩ => (b, a, c, d)) (fun _ => rfl)

private def s23 : Equiv.Perm (Quad J) :=
  Function.Involutive.toPerm (fun ⟨a, b, c, d⟩ => (a, c, b, d)) (fun _ => rfl)

private def s34 : Equiv.Perm (Quad J) :=
  Function.Involutive.toPerm (fun ⟨a, b, c, d⟩ => (a, b, d, c)) (fun _ => rfl)

private def Symmetric (T : Quad J → ℝ) : Prop :=
  T ∘ s12 = T ∧ T ∘ s23 = T ∧ T ∘ s34 = T

private lemma fourth_symm (x : J → ℝ) : Symmetric (fourth x) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext ⟨a, b, c, d⟩ <;>
    simp [Function.comp, fourth, s12, s23, s34, Function.Involutive.toPerm,
      mul_comm, mul_left_comm]

variable [DecidableEq J]

private def slot (D : J → J → ℝ) : Quad J → ℝ :=
  fun ⟨a, b, c, d⟩ => if a = b then D c d else 0

/-- The six placements of the identity matrix. The factor 1/6 is in the input. -/
private def project (D : J → J → ℝ) : Quad J → ℝ :=
  fun ⟨a, b, c, d⟩ =>
    slot D (a, b, c, d) + slot D (a, c, b, d) + slot D (a, d, b, c) +
    slot D (b, c, a, d) + slot D (b, d, a, c) + slot D (c, d, a, b)

private lemma project_symm (D : J → J → ℝ) (hD : ∀ a b, D a b = D b a) :
    Symmetric (project D) := by
  refine ⟨?_, ?_, ?_⟩ <;> funext ⟨a, b, c, d⟩ <;>
    simp [Function.comp, project, slot, s12, s23, s34, Function.Involutive.toPerm,
      hD, eq_comm, add_comm, add_left_comm]

variable [Fintype J]

private lemma dot_project (T : Quad J → ℝ) (h : Symmetric T) (D : J → J → ℝ) :
    T ⬝ᵥ project D = 6 * (T ⬝ᵥ slot D) := by
  have keep (e : Equiv.Perm (Quad J)) (he : T ∘ e = T) (V : Quad J → ℝ) :
      T ⬝ᵥ (V ∘ e) = T ⬝ᵥ V := by
    simpa only [he] using comp_equiv_dotProduct_comp_equiv T V e
  let V := slot D
  change T ⬝ᵥ (V + (V ∘ s23) + ((V ∘ s23) ∘ s34) + ((V ∘ s23) ∘ s12) +
      (((V ∘ s23) ∘ s12) ∘ s34) + ((((V ∘ s23) ∘ s12) ∘ s34) ∘ s23)) = 6 * (T ⬝ᵥ V)
  simp only [dotProduct_add, keep s12 h.1, keep s23 h.2.1, keep s34 h.2.2]
  ring

private def partialTrace (T : Quad J → ℝ) (c d : J) := ∑ a, T (a, a, c, d)

private lemma dot_slot (T : Quad J → ℝ) (D : J → J → ℝ) :
    T ⬝ᵥ slot D = ∑ c, ∑ d, partialTrace T c d * D c d := by
  simp only [dotProduct, Fintype.sum_prod_type, slot, partialTrace, Finset.sum_mul]
  simp_rw [mul_ite, mul_zero, ← Finset.ite_sum_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma trace_project (D : J → J → ℝ) (hD : ∀ a b, D a b = D b a) (c d : J) :
    partialTrace (project D) c d =
      ((Fintype.card J : ℝ) + 4) * D c d + (if c = d then ∑ a, D a a else 0) := by
  simp [partialTrace, project, slot, Finset.sum_add_distrib]
  rw [hD d c]
  ring

omit [DecidableEq J] in
private lemma trace_fourth (x : J → ℝ) (hx : x ⬝ᵥ x = 1) (c d : J) :
    partialTrace (fourth x) c d = x c * x d := by
  unfold dotProduct at hx
  simp only [partialTrace, fourth, ← Finset.sum_mul, hx, one_mul]

omit [DecidableEq J] in
private lemma dot_fourth (x y : J → ℝ) :
    fourth x ⬝ᵥ fourth y = (x ⬝ᵥ y)^4 := by
  rw [show 4 = 2 + 2 from rfl, pow_add, sq]
  simp only [dotProduct, Fintype.sum_prod_type, fourth, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  ring

/-- The matrix D/6 from §5, here for a single unit row. -/
private def correction (x : J → ℝ) (a b : J) : ℝ :=
  let r : ℝ := Fintype.card J
  (x a * x b - (if a = b then 1 else 0) / (2 * (r + 2))) / (r + 4)

private lemma correction_symm (x : J → ℝ) (a b : J) :
    correction x a b = correction x b a := by
  simp [correction, eq_comm, mul_comm]

private lemma trace_correction (x : J → ℝ) (hx : x ⬝ᵥ x = 1) :
    ∑ a, correction x a a = 1 / (2 * ((Fintype.card J : ℝ) + 2)) := by
  unfold dotProduct at hx
  simp [correction, ← Finset.sum_div, Finset.sum_sub_distrib, hx]
  field_simp
  ring

private def harmonic (x : J → ℝ) : Quad J → ℝ :=
  fourth x - project (correction x)

private lemma harmonic_symm (x : J → ℝ) : Symmetric (harmonic x) := by
  obtain ⟨h₁, h₂, h₃⟩ := fourth_symm x
  obtain ⟨g₁, g₂, g₃⟩ := project_symm (correction x) (correction_symm x)
  exact ⟨congrArg₂ (· - ·) h₁ g₁, congrArg₂ (· - ·) h₂ g₂, congrArg₂ (· - ·) h₃ g₃⟩

private lemma trace_harmonic (x : J → ℝ) (hx : x ⬝ᵥ x = 1) (c d : J) :
    partialTrace (harmonic x) c d = 0 := by
  simp only [harmonic, partialTrace, Pi.sub_apply, Finset.sum_sub_distrib]
  change partialTrace (fourth x) c d - partialTrace (project (correction x)) c d = 0
  rw [trace_fourth x hx, trace_project _ (correction_symm x), trace_correction x hx]
  by_cases h : c = d <;> simp only [correction, h, if_true, if_false] <;> field_simp <;> ring

private lemma harmonic_orthogonal (x : J → ℝ) (hx : x ⬝ᵥ x = 1) (D : J → J → ℝ) :
    harmonic x ⬝ᵥ project D = 0 := by
  rw [dot_project _ (harmonic_symm x), dot_slot]
  simp [trace_harmonic x hx]

private lemma dot_correction (x y : J → ℝ) (hx : x ⬝ᵥ x = 1) :
    fourth x ⬝ᵥ project (correction y) =
      6 / ((Fintype.card J : ℝ) + 4) * (x ⬝ᵥ y)^2 -
      3 / (((Fintype.card J : ℝ) + 2) * (Fintype.card J + 4)) := by
  have hxy : ∑ c, ∑ d, x c * x d * (y c * y d) = (x ⬝ᵥ y)^2 := by
    simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    ring
  rw [dot_project _ (fourth_symm x), dot_slot]
  simp only [trace_fourth x hx, correction, ← mul_div_assoc, mul_sub, ← Finset.sum_div,
    Finset.sum_sub_distrib, hxy, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  unfold dotProduct at hx
  rw [hx]
  field_simp
  ring

private lemma dot_harmonic (x y : J → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    harmonic x ⬝ᵥ harmonic y =
      (x ⬝ᵥ y)^4 - 6 / ((Fintype.card J : ℝ) + 4) * (x ⬝ᵥ y)^2 +
      3 / (((Fintype.card J : ℝ) + 2) * (Fintype.card J + 4)) := by
  calc
    _ = harmonic x ⬝ᵥ fourth y := by
      rw [show harmonic y = fourth y - project (correction y) from rfl,
        dotProduct_sub, harmonic_orthogonal x hx, sub_zero]
    _ = _ := by
      rw [harmonic, sub_dotProduct, dot_fourth, dotProduct_comm (project _),
        dot_correction _ _ hy, dotProduct_comm y x]
      ring

end Moment
open Moment

variable {I J : Type*} [Fintype I] [Fintype J]

/-- The fourth-moment bound of §5, with the common denominator |I|² removed. -/
theorem fourth_moment (X : I → J → ℝ) (hX : ∀ i, X i ⬝ᵥ X i = 1) :
    (∑ i, ∑ j, (X i ⬝ᵥ X j)^4) ≥
      6 / ((Fintype.card J : ℝ) + 4) * (∑ i, ∑ j, (X i ⬝ᵥ X j)^2) -
      3 / (((Fintype.card J : ℝ) + 2) * (Fintype.card J + 4)) * (Fintype.card I : ℝ)^2 := by
  classical
  have kernel (i j : I) := dot_harmonic (X i) (X j) (hX i) (hX j)
  have h : 0 ≤ (∑ i, harmonic (X i)) ⬝ᵥ (∑ i, harmonic (X i)) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [sum_dotProduct] at h
  simp only [dotProduct_sum, kernel, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

private lemma missing_pair (x y : J → ℝ) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1)
    (a : ℝ) (ha : a ≤ 1) :
    a - a * (x ⬝ᵥ y)^2 - 2 * (x ⬝ᵥ y)^2 + 2 * (x ⬝ᵥ y)^4 ≤
      a * ((1 - (x ⬝ᵥ y)^2) * (1 - 2 * (x ⬝ᵥ y)^2)) := by
  have hxy : (x ⬝ᵥ y)^2 ≤ 1 := by
    unfold dotProduct at *
    simpa only [sq, hx, hy, one_mul] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (x ⬝ᵥ y)))
    (sub_nonneg.mpr hxy)]

/-- The normalized lower bound (6), using the conclusion of the collective
Hessian test. The weights can be real and need not be symmetric. -/
theorem collective_lower_bound [Nonempty I] (A : I → I → ℝ) (X : I → J → ℝ)
    (hX : ∀ i, X i ⬝ᵥ X i = 1)
    (hA : ∀ i j, A i j ≤ 1)
    (hd : ∀ i, 11 / 16 * (Fintype.card I : ℝ) ≤ ∑ j, A i j)
    (hf : ∑ i, ∑ j, A i j * ((1 - (X i ⬝ᵥ X j)^2) * (1 - 2 * (X i ⬝ᵥ X j)^2)) ≤ 0) :
    11 / 16 - 6 / (((Fintype.card J : ℝ) + 2) * (Fintype.card J + 4)) -
      2 * ((Fintype.card J : ℝ) - 2) / (Fintype.card J + 4) *
        ((∑ i, ∑ j, (X i ⬝ᵥ X j)^2) / (Fintype.card I : ℝ)^2) ≤
      (∑ i, ∑ j, A i j * (X i ⬝ᵥ X j)^2) / (Fintype.card I : ℝ)^2 := by
  have h := (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
      missing_pair (X i) (X j) (hX i) (hX j) (A i j) (hA i j)).trans hf
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h
  have hd' := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hd i
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hd'
  have hn : 0 < (Fintype.card I : ℝ)^2 := by positivity
  apply (le_div_iff₀ hn).mpr
  let n : ℝ := Fintype.card I
  let r : ℝ := Fintype.card J
  let p := ∑ i, ∑ j, (X i ⬝ᵥ X j)^2
  calc
    _ = 11 / 16 * n^2 - 2 * p +
        2 * (6 / (r + 4) * p - 3 / ((r + 2) * (r + 4)) * n^2) := by
      change (11 / 16 - 6 / ((r + 2) * (r + 4)) - 2 * (r - 2) / (r + 4) * (p / n^2)) * n^2 = _
      have hr : 0 ≤ r := Nat.cast_nonneg _
      have hn' : 0 < n := by unfold n; positivity
      field_simp
      ring
    _ ≤ _ := by
      unfold n r p
      linarith [fourth_moment X hX]

end Elliptope
