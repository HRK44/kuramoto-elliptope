import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First and second variations on a product of spheres

For a tangent field `v` at a unit configuration `X`, normalize the rows of `X + s • v`.
After squaring each inner product the square roots disappear. An exact expansion with
a continuous remainder then gives both necessary conditions at a local maximum.
The argument works for any real weights on ordered pairs, including loops.
-/

open Filter Topology

namespace Elliptope
noncomputable section

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Read off the first two coefficients of a variation at a local maximum. -/
private theorem variationSigns (a : ℝ) (b : ℝ → ℝ) (hb : ContinuousAt b 0)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), s * (a + s * b s) ≤ 0) :
    a = 0 ∧ b 0 ≤ 0 := by
  have hd : Tendsto (fun s => a + s * b s) (𝓝 0) (𝓝 a) := by
    simpa using (tendsto_const_nhds (x := a)).add (tendsto_id.mul hb.tendsto)
  have hr : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hl : ∀ᶠ s in 𝓝[<] (0 : ℝ), s < 0 := self_mem_nhdsWithin
  have ha : a = 0 := by
    apply le_antisymm
    · apply le_of_tendsto (hd.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
      filter_upwards [h.filter_mono nhdsWithin_le_nhds, hr] with s hs hpos
      exact nonpos_of_mul_nonpos_right hs hpos
    · apply ge_of_tendsto (hd.mono_left (nhdsWithin_le_nhds (s := Set.Iio 0)))
      filter_upwards [h.filter_mono nhdsWithin_le_nhds, hl] with s hs hneg
      exact nonneg_of_mul_nonpos_right hs hneg
  refine ⟨ha, le_of_tendsto (hb.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))) ?_⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, hr] with s hs hpos
  rw [ha, zero_add] at hs
  exact nonpos_of_mul_nonpos_right (nonpos_of_mul_nonpos_right hs hpos) hpos

private theorem rowDenom_pos (v : J → ℝ) (s : ℝ) : 0 < 1 + s ^ 2 * (v ⬝ᵥ v) :=
  add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (sq_nonneg s) (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)))

/-- Row of the normalized perturbation associated to a tangent velocity. -/
def varyRow (x v : J → ℝ) (s : ℝ) : J → ℝ :=
  (Real.sqrt (1 + s ^ 2 * (v ⬝ᵥ v)))⁻¹ • (x + s • v)

private theorem varyRow_dot (x y v w : J → ℝ) (s : ℝ) :
    varyRow x v s ⬝ᵥ varyRow y w s =
      (Real.sqrt (1 + s ^ 2 * (v ⬝ᵥ v)))⁻¹ *
      ((Real.sqrt (1 + s ^ 2 * (w ⬝ᵥ w)))⁻¹ *
        (x ⬝ᵥ y + s * (v ⬝ᵥ y + x ⬝ᵥ w) + s ^ 2 * (v ⬝ᵥ w))) := by
  simp only [varyRow, smul_dotProduct, dotProduct_smul, add_dotProduct, dotProduct_add, smul_eq_mul]
  ring

theorem varyRow_unit {x v : J → ℝ} (hx : x ⬝ᵥ x = 1) (hv : v ⬝ᵥ x = 0)
    (s : ℝ) : varyRow x v s ⬝ᵥ varyRow x v s = 1 := by
  rw [varyRow_dot, hx, dotProduct_comm x v, hv, add_zero, mul_zero, add_zero,
    ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt (rowDenom_pos v s).le,
    inv_mul_cancel₀ (rowDenom_pos v s).ne']

private theorem varyRow_continuous (x v : J → ℝ) : Continuous (varyRow x v) := by
  unfold varyRow
  apply Continuous.smul
  · exact Continuous.inv₀ (by fun_prop) fun s => Real.sqrt_ne_zero'.mpr (rowDenom_pos v s)
  · fun_prop

/-- Continuous coefficient of `s²` after subtracting the constant and linear terms.
Here `t, l, q` are the coefficients of the inner product before normalization and
`u, w` are the squared lengths of the velocities. -/
private def edgeRemainder (t l q u w s : ℝ) : ℝ :=
  ((l + s * q) ^ 2 + 2 * t * q - (t ^ 2 + s * (2 * t * l)) * (u + w + s ^ 2 * u * w)) /
    ((1 + s ^ 2 * u) * (1 + s ^ 2 * w))

private theorem expandEdge (t l q u w s : ℝ) (hu : 0 < 1 + s ^ 2 * u)
    (hw : 0 < 1 + s ^ 2 * w) :
    ((Real.sqrt (1 + s ^ 2 * u))⁻¹ *
      ((Real.sqrt (1 + s ^ 2 * w))⁻¹ * (t + s * l + s ^ 2 * q))) ^ 2 =
      t ^ 2 + s * (2 * t * l + s * edgeRemainder t l q u w s) := by
  rw [mul_pow, inv_pow, Real.sq_sqrt hu.le, mul_pow, inv_pow, Real.sq_sqrt hw.le]
  unfold edgeRemainder
  field_simp
  ring

private def pairRemainder (X v : I → J → ℝ) (i j : I) : ℝ → ℝ :=
  edgeRemainder (X i ⬝ᵥ X j) (v i ⬝ᵥ X j + X i ⬝ᵥ v j) (v i ⬝ᵥ v j)
    (v i ⬝ᵥ v i) (v j ⬝ᵥ v j)

omit [Fintype I] in
private theorem pairRemainder_continuous (X v : I → J → ℝ) (i j : I) :
    Continuous (pairRemainder X v i j) := by
  unfold pairRemainder edgeRemainder
  exact Continuous.div (by fun_prop) (by fun_prop)
    fun s => (mul_pos (rowDenom_pos (v i) s) (rowDenom_pos (v j) s)).ne'

private theorem weightedExpansion (X v : I → J → ℝ) (A : I → I → ℝ) (s : ℝ) :
    (∑ i, ∑ j, A i j * (varyRow (X i) (v i) s ⬝ᵥ varyRow (X j) (v j) s) ^ 2) =
    (∑ i, ∑ j, A i j * (X i ⬝ᵥ X j) ^ 2) +
      s * ((∑ i, ∑ j, A i j * (2 * (X i ⬝ᵥ X j) * (v i ⬝ᵥ X j + X i ⬝ᵥ v j))) +
        s * (∑ i, ∑ j, A i j * pairRemainder X v i j s)) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [varyRow_dot, expandEdge _ _ _ _ _ s (rowDenom_pos (v i) s) (rowDenom_pos (v j) s)]
  unfold pairRemainder
  ring

variable {A : I → I → ℝ} {X : I → J → ℝ}
  (h : IsLocalMaxOn (fun Y : I → J → ℝ => ∑ i, ∑ j, A i j * (Y i ⬝ᵥ Y j) ^ 2)
    {Y | ∀ i, Y i ⬝ᵥ Y i = 1} X)
  (unit : ∀ i, X i ⬝ᵥ X i = 1)

include h unit

private theorem variations (v : I → J → ℝ) (hv : ∀ i, v i ⬝ᵥ X i = 0) :
    (∑ i, ∑ j, A i j * (2 * (X i ⬝ᵥ X j) * (v i ⬝ᵥ X j + X i ⬝ᵥ v j))) = 0 ∧
    (∑ i, ∑ j, A i j * pairRemainder X v i j 0) ≤ 0 := by
  have ht : Tendsto (fun s i => varyRow (X i) (v i) s) (𝓝 0)
      (𝓝[{Y | ∀ i, Y i ⬝ᵥ Y i = 1}] X) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun s i =>
      varyRow_unit (unit i) (hv i) s⟩
    have hc : Continuous (fun s i => varyRow (X i) (v i) s) :=
      continuous_pi fun i => varyRow_continuous (X i) (v i)
    simpa [varyRow] using hc.tendsto 0
  apply variationSigns _ (fun s => ∑ i, ∑ j, A i j * pairRemainder X v i j s)
  · exact (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      continuous_const.mul (pairRemainder_continuous X v i j)).continuousAt
  · have hm : ∀ᶠ s in 𝓝 (0 : ℝ),
        (∑ i, ∑ j, A i j * (varyRow (X i) (v i) s ⬝ᵥ varyRow (X j) (v j) s) ^ 2)
          ≤ ∑ i, ∑ j, A i j * (X i ⬝ᵥ X j) ^ 2 :=
      ht.eventually h
    filter_upwards [hm] with s hs
    rwa [weightedExpansion, add_le_iff_nonpos_right] at hs

/-- First-order stationarity in any tangent direction. -/
theorem firstVariation (v : I → J → ℝ) (hv : ∀ i, v i ⬝ᵥ X i = 0) :
    (∑ i, ∑ j, A i j * (2 * (X i ⬝ᵥ X j) * (v i ⬝ᵥ X j + X i ⬝ᵥ v j))) = 0 :=
  (variations h unit v hv).1

/-- The coefficient of the squared step is nonpositive in any tangent direction
(§4, before averaging over symmetric matrices). -/
theorem secondVariation (v : I → J → ℝ) (hv : ∀ i, v i ⬝ᵥ X i = 0) :
    (∑ i, ∑ j, A i j * ((v i ⬝ᵥ X j + X i ⬝ᵥ v j) ^ 2 +
      2 * (X i ⬝ᵥ X j) * (v i ⬝ᵥ v j) -
      (X i ⬝ᵥ X j) ^ 2 * (v i ⬝ᵥ v i + v j ⬝ᵥ v j))) ≤ 0 := by
  simpa [pairRemainder, edgeRemainder] using (variations h unit v hv).2

/-! ## Single-row consequences (§3) -/

omit h unit in
private theorem sumRowCol [DecidableEq I] (i : I) (f : I → ℝ) :
    (∑ k, ∑ l, ((if k = i then f l else 0) + (if l = i then f k else 0))) =
    2 * ∑ j, f j := by
  simp [Finset.sum_add_distrib, Finset.sum_ite_irrel, two_mul]

variable (symm : ∀ i j, A i j = A j i)
include symm

private theorem tangentStationary (i : I) (z : J → ℝ) (hz : z ⬝ᵥ X i = 0) :
    (∑ j, A i j * (X i ⬝ᵥ X j) * (z ⬝ᵥ X j)) = 0 := by
  classical
  let v : I → J → ℝ := fun k => if k = i then z else 0
  have hv : ∀ k, v k ⬝ᵥ X k = 0 := by
    intro k
    by_cases hk : k = i <;> simp [v, hk, hz]
  let f := fun j => A i j * (X i ⬝ᵥ X j) * (z ⬝ᵥ X j)
  suffices 2 * (2 * ∑ j, f j) = 0 from
    (mul_eq_zero.mp ((mul_eq_zero.mp this).resolve_left two_ne_zero)).resolve_left two_ne_zero
  rw [← sumRowCol i f, Finset.mul_sum]
  refine Eq.trans ?_ (firstVariation h unit v hv)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hk : k = i
  · subst k
    by_cases hl : l = i <;> simp [v, f, hl, hz, dotProduct_comm (X i) z]
    ring
  · by_cases hl : l = i
    · subst l
      simp [v, f, hk, symm k i, dotProduct_comm (X k) (X i), dotProduct_comm (X k) z]
      ring
    · simp [v, hk, hl]

/-- Each row is an eigenvector of the weighted sum of its neighbors' projections.
The equality is tested against an arbitrary vector `y`. -/
theorem rowStationary (i : I) (y : J → ℝ) :
    (∑ j, A i j * (X i ⬝ᵥ X j) * (y ⬝ᵥ X j)) =
      (∑ j, A i j * (X i ⬝ᵥ X j) ^ 2) * (y ⬝ᵥ X i) := by
  let z := y - (y ⬝ᵥ X i) • X i
  have hz : z ⬝ᵥ X i = 0 := by simp [z, sub_dotProduct, smul_dotProduct, unit]
  apply sub_eq_zero.mp
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (tangentStationary h unit symm i z hz)
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [z, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

variable (nonneg : ∀ i j, 0 ≤ A i j)
include nonneg

private theorem tangentRayleigh (i : I) (z : J → ℝ) (hz : z ⬝ᵥ X i = 0) :
    (∑ j, A i j * (z ⬝ᵥ X j) ^ 2) ≤ (∑ j, A i j * (X i ⬝ᵥ X j) ^ 2) * (z ⬝ᵥ z) := by
  classical
  let v : I → J → ℝ := fun k => if k = i then z else 0
  have hv : ∀ k, v k ⬝ᵥ X k = 0 := by
    intro k
    by_cases hk : k = i <;> simp [v, hk, hz]
  let f := fun j => A i j * (z ⬝ᵥ X j) ^ 2 - A i j * (X i ⬝ᵥ X j) ^ 2 * (z ⬝ᵥ z)
  rw [Finset.sum_mul, ← sub_nonpos, ← Finset.sum_sub_distrib]
  suffices 2 * (∑ j, f j) ≤ 0 from nonpos_of_mul_nonpos_right this two_pos
  rw [← sumRowCol i f]
  refine le_trans ?_ (secondVariation h unit v hv)
  refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
  by_cases hk : k = i
  · subst k
    by_cases hl : l = i
    · subst l
      -- The loop is constant along the path. Its contribution to the desired
      -- Rayleigh difference is nonpositive, so it can be included.
      simp only [v, f, if_true, hz, dotProduct_comm (X i) z, unit]
      have hn : 0 ≤ z ⬝ᵥ z := Finset.sum_nonneg fun j _ => mul_self_nonneg (z j)
      have ha := nonneg i i
      ring_nf
      exact neg_nonpos.mpr (by positivity)
    · apply le_of_eq
      simp [v, f, hl]
      ring
  · by_cases hl : l = i
    · subst l
      apply le_of_eq
      simp [v, f, hk, symm k i, dotProduct_comm (X k) (X i), dotProduct_comm (X k) z]
      ring
    · simp [v, hk, hl]

/-- The neighbor projection sum lies between the row's eigenvalue times its
own projection and the same eigenvalue times the identity. Both bounds use
unnormalized sums, so they also apply with the common averaging factor removed. -/
theorem rowRayleighBounds (i : I) (y : J → ℝ) :
    (∑ j, A i j * (y ⬝ᵥ X j) ^ 2) ≤ (∑ j, A i j * (X i ⬝ᵥ X j) ^ 2) * (y ⬝ᵥ y) ∧
    (∑ j, A i j * (X i ⬝ᵥ X j) ^ 2) * (y ⬝ᵥ X i) ^ 2 ≤ ∑ j, A i j * (y ⬝ᵥ X j) ^ 2 := by
  let z := y - (y ⬝ᵥ X i) • X i
  have hz : z ⬝ᵥ X i = 0 := by simp [z, sub_dotProduct, smul_dotProduct, unit]
  have hzsq : z ⬝ᵥ z = y ⬝ᵥ y - (y ⬝ᵥ X i) ^ 2 := by
    simp only [z, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, dotProduct_comm (X i) y, unit]
    ring
  have hdiff : (∑ j, A i j * (y ⬝ᵥ X j) ^ 2) -
      (∑ j, A i j * (X i ⬝ᵥ X j) ^ 2) * (y ⬝ᵥ X i) ^ 2 =
      ∑ j, A i j * (z ⬝ᵥ X j) ^ 2 := by
    rw [← add_zero (∑ j, A i j * (z ⬝ᵥ X j) ^ 2),
      ← mul_zero (2 * (y ⬝ᵥ X i)), ← tangentStationary h unit symm i z hz,
      Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [z, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  constructor
  · have htan := tangentRayleigh h unit symm nonneg i z hz
    rwa [← hdiff, hzsq, mul_sub, sub_le_sub_iff_right] at htan
  · rw [← sub_nonneg, hdiff]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (nonneg i j) (sq_nonneg _)

/-- Summing the upper Rayleigh inequality over the coordinate basis gives the
trace bound of §3, including its planar specialization (§8). -/
theorem rowTraceBound (i : I) :
    (∑ j, A i j) ≤ (Fintype.card J : ℝ) * (∑ j, A i j * (X i ⬝ᵥ X j) ^ 2) := by
  classical
  have hb (k : J) : (∑ j, A i j * (X j k) ^ 2) ≤ ∑ j, A i j * (X i ⬝ᵥ X j) ^ 2 := by
    simpa [single_dotProduct] using (rowRayleighBounds h unit symm nonneg i (Pi.single k 1)).1
  have hs := Finset.sum_le_sum (s := Finset.univ) fun k _ => hb k
  rw [Finset.sum_comm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  refine le_trans (le_of_eq ?_) hs
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  have hu : (∑ k, X j k ^ 2) = 1 := by simpa only [dotProduct, sq] using unit j
  rw [hu, mul_one]

end
end Elliptope
