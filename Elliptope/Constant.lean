import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The algebraic constant in Corollary 2

Dividing the octic by the square of its argument gives a strictly increasing
function on the positive half-line. Exact rational signs at two endpoints then
isolate the root and yield an enclosure of the threshold to 36 decimal places.
-/

namespace Elliptope
noncomputable section

/-- The defining polynomial in §11. -/
def octic (q : ℝ) : ℝ :=
  9 * q ^ 8 + 72 * q ^ 7 + 288 * q ^ 6 + 448 * q ^ 5 + 470 * q ^ 4 +
    88 * q ^ 3 - 208 * q ^ 2 - 128 * q - 15

/-- The threshold as a function of the positive root. -/
def constant (q : ℝ) : ℝ := (4 + 2 * q) / (7 + q)

private def reduced (q : ℝ) : ℝ :=
  9 * q ^ 6 + 72 * q ^ 5 + 288 * q ^ 4 + 448 * q ^ 3 + 470 * q ^ 2 +
    88 * q - 208 - 128 * q⁻¹ - 15 * (q⁻¹) ^ 2

private theorem reduced_mono : StrictMonoOn reduced (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have hpow := pow_le_pow_left₀ hx.le hxy.le
  have hi : y⁻¹ < x⁻¹ := (inv_lt_inv₀ hy hx).mpr hxy
  have hi2 := pow_le_pow_left₀ (inv_pos.mpr hy).le hi.le 2
  unfold reduced
  linarith only [hpow 6, hpow 5, hpow 4, hpow 3, hpow 2, hxy, hi, hi2]

private theorem reduced_zero {q : ℝ} (hq : 0 < q) (h : octic q = 0) : reduced q = 0 := by
  have hdiv : reduced q = octic q / q ^ 2 := by
    unfold reduced octic
    field_simp
  rw [hdiv, h, zero_div]

private theorem root_in_interval :
    ∃ q : ℝ, q ∈ Set.Ioo
      0.650569166944798802611664537182491260 0.650569166944798802611664537182491261 ∧
      octic q = 0 := by
  have hc : Continuous octic := by unfold octic; fun_prop
  apply intermediate_value_Ioo (by norm_num) hc.continuousOn
  constructor <;> norm_num [octic]

/-- The polynomial in Corollary 2 has exactly one positive real root. -/
theorem existsUnique_octic : ∃! q : ℝ, 0 < q ∧ octic q = 0 := by
  obtain ⟨q, ⟨hl, _⟩, h⟩ := root_in_interval
  have hq : 0 < q := lt_trans (by norm_num) hl
  refine ⟨q, ⟨hq, h⟩, ?_⟩
  rintro x ⟨hx, hx0⟩
  exact reduced_mono.injOn hx hq ((reduced_zero hx hx0).trans (reduced_zero hq h).symm)

/-- Exact rational bounds for the positive root. -/
theorem octic_bounds {q : ℝ} (hq : 0 < q) (h : octic q = 0) :
    0.650569166944798802611664537182491260 < q ∧ q < 0.650569166944798802611664537182491261 := by
  obtain ⟨x, hx, hx0⟩ := root_in_interval
  have hxpos : 0 < x := lt_trans (by norm_num) hx.1
  rw [existsUnique_octic.unique ⟨hq, h⟩ ⟨hxpos, hx0⟩]
  exact hx

/-- Decimal literals here denote exact rationals in the reals. -/
theorem constant_bounds {q : ℝ} (hq : 0 < q) (h : octic q = 0) :
    0.692907706369586363651332687948269763 < constant q ∧
      constant q < 0.692907706369586363651332687948269764 := by
  obtain ⟨hl, hu⟩ := octic_bounds hq h
  have hd : 0 < 7 + q := by positivity
  unfold constant
  rw [lt_div_iff₀ hd, div_lt_iff₀ hd]
  constructor
  · linarith only [hl]
  · linarith only [hu]

/-- The threshold lies strictly above the density needed for the rank bound. -/
theorem constant_gt {q : ℝ} (hq : 0 < q) (h : octic q = 0) : 11 / 16 < constant q :=
  lt_trans (by norm_num) (constant_bounds hq h).1

end
end Elliptope
